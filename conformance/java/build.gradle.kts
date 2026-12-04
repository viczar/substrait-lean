plugins {
  java
  application
}

repositories {
  mavenCentral()
}

java {
  toolchain {
    languageVersion.set(JavaLanguageVersion.of(21))
  }
}

dependencies {
  implementation("io.substrait:core:0.108.0")
  implementation("com.google.protobuf:protobuf-java-util:4.36.2")
  implementation("com.fasterxml.jackson.core:jackson-databind:2.22.4")
}

application {
  mainClass.set("ConformanceRunner")
}
