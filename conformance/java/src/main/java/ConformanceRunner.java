// SPDX-License-Identifier: Apache-2.0

import com.fasterxml.jackson.databind.JsonNode;
import com.fasterxml.jackson.databind.ObjectMapper;
import com.google.protobuf.util.JsonFormat;
import io.substrait.extension.DefaultExtensionCatalog;
import io.substrait.extension.SimpleExtension;
import io.substrait.plan.Plan;
import io.substrait.plan.ProtoPlanConverter;
import io.substrait.type.Type;
import io.substrait.type.TypeCreator;
import io.substrait.type.TypeVisitor;
import java.io.File;
import java.util.ArrayList;
import java.util.LinkedHashMap;
import java.util.List;
import java.util.Map;
import java.util.stream.Collectors;

public final class ConformanceRunner {
  private static final TypeVisitor<String, RuntimeException> SHORT_NAME =
      new TypeVisitor.TypeThrowsVisitor<>("unsupported type") {
        private String q(Type t) {
          return t.nullable() ? "?" : "";
        }

        @Override
        public String visit(Type.Bool t) {
          return "bool" + q(t);
        }

        @Override
        public String visit(Type.I8 t) {
          return "i8" + q(t);
        }

        @Override
        public String visit(Type.I16 t) {
          return "i16" + q(t);
        }

        @Override
        public String visit(Type.I32 t) {
          return "i32" + q(t);
        }

        @Override
        public String visit(Type.I64 t) {
          return "i64" + q(t);
        }

        @Override
        public String visit(Type.Str t) {
          return "string" + q(t);
        }

        @Override
        public String visit(Type.Date t) {
          return "date" + q(t);
        }

        @Override
        public String visit(Type.VarChar t) {
          return "varchar" + q(t) + "<" + t.length() + ">";
        }

        @Override
        public String visit(Type.Decimal t) {
          return "dec" + q(t) + "<" + t.precision() + "," + t.scale() + ">";
        }

        @Override
        public String visit(Type.Struct t) {
          String inner =
              t.fields().stream()
                  .map(f -> f.accept(this))
                  .collect(Collectors.joining(","));
          return "struct" + q(t) + "<" + inner + ">";
        }

        @Override
        public String visit(Type.ListType t) {
          return "list" + q(t) + "<" + t.elementType().accept(this) + ">";
        }
      };

  private static String tyShort(Type t) {
    return t.accept(SHORT_NAME);
  }

  public static void main(String[] args) throws Exception {
    String corpusPath = args.length > 0 ? args[0] : "../corpus.json";
    ObjectMapper mapper = new ObjectMapper();
    JsonNode root = mapper.readTree(new File(corpusPath));
    String source = root.path("source").asText(corpusPath);

    ProtoPlanConverter converter = new ProtoPlanConverter();
    JsonFormat.Parser protoParser = JsonFormat.parser();

    int passed = 0;
    int failed = 0;
    Map<String, List<String>> buckets = new LinkedHashMap<>();

    System.out.println("=== substrait-java (" + source + ") ===");
    for (JsonNode c : root.path("relationCases")) {
      String name = c.get("name").asText();
      boolean valid = c.get("valid").asBoolean();
      List<String> expected = null;
      if (valid && c.has("expectedSchema") && c.get("expectedSchema").isArray()) {
        expected = new ArrayList<>();
        for (JsonNode item : c.get("expectedSchema")) {
          expected.add(item.asText());
        }
      }
      try {
        io.substrait.proto.Plan.Builder builder = io.substrait.proto.Plan.newBuilder();
        protoParser.merge(mapper.writeValueAsString(c.get("plan")), builder);
        Plan plan = converter.from(builder.build());
        Type.Struct rec = plan.getRoots().get(0).getInput().getRecordType();
        List<String> actual =
            rec.fields().stream().map(ConformanceRunner::tyShort).collect(Collectors.toList());
        if (!valid) {
          String kind = invalidKind(name);
          failed++;
          buckets
              .computeIfAbsent("accepted invalid:" + kind, k -> new ArrayList<>())
              .add(name + ": expected INVALID, got " + actual);
        } else if (!actual.equals(expected)) {
          failed++;
          buckets
              .computeIfAbsent("schema mismatch", k -> new ArrayList<>())
              .add(name + ": expected " + expected + ", got " + actual);
        } else {
          passed++;
        }
      } catch (Throwable ex) {
        if (!valid) {
          passed++;
        } else {
          failed++;
          String msg = ex.getClass().getSimpleName() + ": " + ex.getMessage();
          if (msg.length() > 80) {
            msg = msg.substring(0, 80);
          }
          buckets
              .computeIfAbsent("error:" + msg, k -> new ArrayList<>())
              .add(name + ": " + ex.getClass().getSimpleName() + ": " + ex.getMessage());
        }
      }
    }

    SimpleExtension.ExtensionCollection catalog = DefaultExtensionCatalog.DEFAULT_COLLECTION;
    for (JsonNode c : root.path("decimalCases")) {
      String op = c.get("op").asText();
      String urn;
      String sig;
      List<Type> fnArgs;
      String label;
      if (op.equals("add")
          || op.equals("subtract")
          || op.equals("multiply")
          || op.equals("divide")
          || op.equals("modulus")) {
        int p1 = c.get("p1").asInt();
        int s1 = c.get("s1").asInt();
        int p2 = c.get("p2").asInt();
        int s2 = c.get("s2").asInt();
        urn = DefaultExtensionCatalog.FUNCTIONS_ARITHMETIC_DECIMAL;
        sig = op + ":dec_dec";
        fnArgs =
            List.of(
                TypeCreator.REQUIRED.decimal(p1, s1), TypeCreator.REQUIRED.decimal(p2, s2));
        label = String.format("%s(<%d,%d>,<%d,%d>)", op, p1, s1, p2, s2);
      } else if (op.equals("round")) {
        int p = c.get("p").asInt();
        int s = c.get("s").asInt();
        urn = DefaultExtensionCatalog.FUNCTIONS_ROUNDING_DECIMAL;
        sig = "round:dec_i32";
        fnArgs = List.of(TypeCreator.REQUIRED.decimal(p, s), TypeCreator.REQUIRED.I32);
        label = String.format("round(<%d,%d>,i32)", p, s);
      } else {
        int p = c.get("p").asInt();
        int s = c.get("s").asInt();
        urn = DefaultExtensionCatalog.FUNCTIONS_ROUNDING_DECIMAL;
        sig = op + ":dec";
        fnArgs = List.of(TypeCreator.REQUIRED.decimal(p, s));
        label = String.format("%s(<%d,%d>)", op, p, s);
      }
      int expP = c.get("expectedP").asInt();
      int expS = c.get("expectedS").asInt();
      try {
        SimpleExtension.ScalarFunctionVariant fn =
            catalog.getScalarFunction(SimpleExtension.FunctionAnchor.of(urn, sig));
        Type res = fn.resolveType(fnArgs);
        if (!(res instanceof Type.Decimal dec)
            || dec.precision() != expP
            || dec.scale() != expS) {
          failed++;
          buckets
              .computeIfAbsent("decimal mismatch:" + op, k -> new ArrayList<>())
              .add(
                  label
                      + ": expected dec<"
                      + expP
                      + ","
                      + expS
                      + ">, got "
                      + tyShort(res));
        } else {
          passed++;
        }
      } catch (Throwable ex) {
        failed++;
        buckets
            .computeIfAbsent("decimal err:" + op, k -> new ArrayList<>())
            .add(label + ": " + ex.getClass().getSimpleName() + ": " + ex.getMessage());
      }
    }

    buckets.entrySet().stream()
        .sorted((a, b) -> Integer.compare(b.getValue().size(), a.getValue().size()))
        .forEach(
            e -> {
              System.out.printf("  [%3d x] %s%n", e.getValue().size(), e.getKey());
              for (int i = 0; i < Math.min(2, e.getValue().size()); i++) {
                System.out.println("          e.g. " + e.getValue().get(i));
              }
            });
    System.out.printf("substrait-java summary: %d passed, %d failed%n", passed, failed);
    if (failed > 0) {
      System.exit(1);
    }
  }

  private static String invalidKind(String name) {
    int idx = name.indexOf("invalid");
    return idx >= 0 ? name.substring(idx) : name;
  }
}
