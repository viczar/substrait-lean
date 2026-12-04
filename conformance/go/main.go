// Differential conformance runner: substrait-lean corpus -> substrait-go.
package main

import (
	"encoding/json"
	"fmt"
	"os"
	"slices"
	"sort"
	"strings"

	"github.com/substrait-io/substrait-go/encoding/substraitproto"
	"github.com/substrait-io/substrait-go/v9/extensions"
	"github.com/substrait-io/substrait-go/v9/types"
	proto "github.com/substrait-io/substrait-protobuf/go/substraitpb"
	"google.golang.org/protobuf/encoding/protojson"
)

type Corpus struct {
	RelationCases []RelCase `json:"relationCases"`
	DecimalCases  []DecCase `json:"decimalCases"`
}

type RelCase struct {
	Name           string          `json:"name"`
	Valid          bool            `json:"valid"`
	ExpectedSchema []string        `json:"expectedSchema"`
	Plan           json.RawMessage `json:"plan"`
}

type DecCase struct {
	Op        string `json:"op"`
	P1        int32  `json:"p1"`
	S1        int32  `json:"s1"`
	P2        int32  `json:"p2"`
	S2        int32  `json:"s2"`
	P         int32  `json:"p"`
	S         int32  `json:"s"`
	ExpectedP int32  `json:"expectedP"`
	ExpectedS int32  `json:"expectedS"`
}

func tyShort(t types.Type) string {
	q := ""
	if t.GetNullability() == types.NullabilityNullable {
		q = "?"
	}
	switch v := t.(type) {
	case *types.BooleanType:
		return "bool" + q
	case *types.Int8Type:
		return "i8" + q
	case *types.Int16Type:
		return "i16" + q
	case *types.Int32Type:
		return "i32" + q
	case *types.Int64Type:
		return "i64" + q
	case *types.StringType:
		return "string" + q
	case *types.DateType:
		return "date" + q
	case *types.DecimalType:
		return fmt.Sprintf("dec%s<%d,%d>", q, v.Precision, v.Scale)
	case *types.VarCharType:
		return fmt.Sprintf("varchar%s<%d>", q, v.Length)
	default:
		return t.String()
	}
}

func main() {
	corpusPath := "../corpus.json"
	if len(os.Args) > 1 {
		corpusPath = os.Args[1]
	}
	raw, err := os.ReadFile(corpusPath)
	if err != nil {
		fmt.Fprintf(os.Stderr, "read corpus: %v\n", err)
		os.Exit(2)
	}
	var corpus Corpus
	if err := json.Unmarshal(raw, &corpus); err != nil {
		fmt.Fprintf(os.Stderr, "unmarshal corpus: %v\n", err)
		os.Exit(2)
	}

	coll := extensions.GetDefaultCollectionWithNoError()
	passed, failed := 0, 0
	buckets := map[string][]string{}
	recordFail := func(bucket, detail string) {
		failed++
		buckets[bucket] = append(buckets[bucket], detail)
	}

	fmt.Printf("=== substrait-go (%s) ===\n", corpusPath)
	for _, c := range corpus.RelationCases {
		func() {
			defer func() {
				if r := recover(); r != nil {
					kind := c.Name
					if idx := strings.Index(c.Name, "invalid_"); idx >= 0 {
						kind = c.Name[idx+8:]
					}
					recordFail(fmt.Sprintf("PANIC:%s", kind), fmt.Sprintf("%s: panic: %v", c.Name, r))
				}
			}()
			var pb proto.Plan
			if err := protojson.Unmarshal(c.Plan, &pb); err != nil {
				recordFail("protojson_error", fmt.Sprintf("%s: %v", c.Name, err))
				return
			}
			p, err := substraitproto.PlanFromProto(&pb, coll)
			if err != nil {
				if !c.Valid {
					passed++
				} else {
					msg := err.Error()
					key := msg
					if len(key) > 75 {
						key = key[:75]
					}
					recordFail("decode_err:"+key, fmt.Sprintf("%s: %v", c.Name, err))
				}
				return
			}
			rec := p.Relations()[0].Root().Input().RecordType()
			actual := make([]string, 0, len(rec.Types()))
			for _, t := range rec.Types() {
				actual = append(actual, tyShort(t))
			}
			if !c.Valid {
				kind := c.Name
				if idx := strings.Index(c.Name, "invalid_"); idx >= 0 {
					kind = c.Name[idx+8:]
				}
				recordFail("accepted_invalid:"+kind, fmt.Sprintf("%s: expected INVALID, got %v", c.Name, actual))
			} else if !slices.Equal(actual, c.ExpectedSchema) {
				recordFail("schema_mismatch", fmt.Sprintf("%s: expected %v, got %v", c.Name, c.ExpectedSchema, actual))
			} else {
				passed++
			}
		}()
	}
	reg := extensions.NewSet()
	for _, c := range corpus.DecimalCases {
		var urn, sig string
		var args []types.Type
		var label string
		switch c.Op {
		case "add", "subtract", "multiply", "divide", "modulus":
			urn = "extension:io.substrait:functions_arithmetic_decimal"
			sig = c.Op + ":dec_dec"
			args = []types.Type{
				&types.DecimalType{Precision: c.P1, Scale: c.S1, Nullability: types.NullabilityRequired},
				&types.DecimalType{Precision: c.P2, Scale: c.S2, Nullability: types.NullabilityRequired},
			}
			label = fmt.Sprintf("%s(%d,%d; %d,%d)", c.Op, c.P1, c.S1, c.P2, c.S2)
		case "ceil", "floor":
			urn = "extension:io.substrait:functions_rounding_decimal"
			sig = c.Op + ":dec"
			args = []types.Type{
				&types.DecimalType{Precision: c.P, Scale: c.S, Nullability: types.NullabilityRequired},
			}
			label = fmt.Sprintf("%s(%d,%d)", c.Op, c.P, c.S)
		case "round":
			urn = "extension:io.substrait:functions_rounding_decimal"
			sig = "round:dec_i32"
			args = []types.Type{
				&types.DecimalType{Precision: c.P, Scale: c.S, Nullability: types.NullabilityRequired},
				&types.Int32Type{Nullability: types.NullabilityRequired},
			}
			label = fmt.Sprintf("%s(%d,%d)", c.Op, c.P, c.S)
		}
		fn, ok := coll.GetScalarFunc(extensions.FunctionID{URN: urn, Name: sig})
		if !ok {
			recordFail("dec_not_found:"+sig, label)
			continue
		}
		outTy, err := fn.ResolveType(args, reg)
		if err != nil {
			recordFail("dec_err:"+c.Op, fmt.Sprintf("%s: %v", label, err))
			continue
		}
		dec, ok := outTy.(*types.DecimalType)
		if !ok {
			recordFail("dec_not_decimal:"+c.Op, fmt.Sprintf("%s: got %T", label, outTy))
			continue
		}
		if dec.Precision != c.ExpectedP || dec.Scale != c.ExpectedS {
			recordFail("dec_mismatch:"+c.Op, fmt.Sprintf("%s: expected (%d,%d), got (%d,%d)", label, c.ExpectedP, c.ExpectedS, dec.Precision, dec.Scale))
		} else {
			passed++
		}
	}

	keys := make([]string, 0, len(buckets))
	for k := range buckets {
		keys = append(keys, k)
	}
	sort.Slice(keys, func(i, j int) bool { return len(buckets[keys[i]]) > len(buckets[keys[j]]) })
	for _, k := range keys {
		items := buckets[k]
		fmt.Printf("  [%3d x] %s\n", len(items), k)
		for i := 0; i < len(items) && i < 2; i++ {
			fmt.Printf("          e.g. %s\n", items[i])
		}
	}
	fmt.Printf("substrait-go summary: %d passed, %d failed\n", passed, failed)
	if failed > 0 {
		os.Exit(1)
	}
}
