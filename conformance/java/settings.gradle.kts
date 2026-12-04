plugins {
  id("org.gradle.toolchains.foojay-resolver-convention") version "1.0.0"
}

rootProject.name = "substrait-lean-java-conformance"

// Pass -PsubstraitJavaDir=../../../substrait-java to test a local checkout.
val localDir = providers.gradleProperty("substraitJavaDir").orNull
if (localDir != null) {
  includeBuild(localDir)
}
