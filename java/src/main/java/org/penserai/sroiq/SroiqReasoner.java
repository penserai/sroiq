package org.penserai.sroiq;

import com.google.gson.Gson;
import com.google.gson.JsonArray;
import com.google.gson.JsonElement;
import com.google.gson.JsonObject;
import com.google.gson.JsonParser;
import com.google.gson.reflect.TypeToken;
import java.lang.reflect.Type;
import java.nio.file.Path;
import java.util.ArrayList;
import java.util.Collections;
import java.util.LinkedHashMap;
import java.util.List;
import java.util.Map;
import java.util.Objects;
import java.util.Optional;
import java.util.concurrent.atomic.AtomicBoolean;

/**
 * In-process JNI adapter for the **SROIQ** OWL 2 DL reasoner.
 *
 * <p>Always use inside a {@code try}-with-resources block so native Rust memory
 * is deterministically freed when reasoning completes:
 *
 * <pre>{@code
 * try (SroiqReasoner reasoner = SroiqReasoner.fromFile(Path.of("family.ofn"))) {
 *     ClassificationResult hierarchy = reasoner.classify();
 *     System.out.println(hierarchy.isSubclass("http://example.org/family#Dog",
 *                                             "http://example.org/family#Animal"));
 * }
 * }</pre>
 */
public final class SroiqReasoner implements AutoCloseable {
    private static final Gson GSON = new Gson();
    private static final Type STRING_LIST_TYPE = new TypeToken<List<String>>() {}.getType();
    private static final Type NESTED_STRING_LIST_TYPE = new TypeToken<List<List<String>>>() {}.getType();

    private final long handle;
    private final AtomicBoolean closed = new AtomicBoolean(false);

    static {
        SroiqNativeLoader.ensureLoaded();
    }

    private SroiqReasoner(long handle) {
        if (handle == 0L) {
            throw new IllegalStateException("native sroiq-jni returned null reasoner handle");
        }
        this.handle = handle;
    }

    /** Return the native {@code sroiq-jni} crate version. */
    public static String version() {
        return nativeVersion();
    }

    /** Stream-load an OWL 2 ontology from disk ({@code .ofn}, {@code .owx}, {@code .owl}, {@code .rdf}, {@code .ttl}). */
    public static SroiqReasoner fromFile(Path path) {
        Objects.requireNonNull(path, "path");
        return new SroiqReasoner(nativeCreateFromFile(path.toAbsolutePath().toString()));
    }

    /** Parse an OWL 2 Functional Syntax (OFN) ontology from a string. */
    public static SroiqReasoner fromOfn(String ofn) {
        Objects.requireNonNull(ofn, "ofn");
        return new SroiqReasoner(nativeCreateFromString(ofn, "ofn"));
    }

    /** Parse an OWL/XML ontology from a string. */
    public static SroiqReasoner fromOwlXml(String owlXml) {
        Objects.requireNonNull(owlXml, "owlXml");
        return new SroiqReasoner(nativeCreateFromString(owlXml, "owx"));
    }

    /** Parse a Turtle ontology from a string. */
    public static SroiqReasoner fromTurtle(String turtle) {
        Objects.requireNonNull(turtle, "turtle");
        return new SroiqReasoner(nativeCreateFromString(turtle, "ttl"));
    }

    /** Parse an RDF/XML ontology from a string. */
    public static SroiqReasoner fromRdfXml(String rdfXml) {
        Objects.requireNonNull(rdfXml, "rdfXml");
        return new SroiqReasoner(nativeCreateFromString(rdfXml, "rdfxml"));
    }

    private long activeHandle() {
        if (closed.get()) {
            throw new IllegalStateException("SroiqReasoner has already been closed");
        }
        return handle;
    }

    /** Check whether the loaded ontology is consistent. */
    public boolean isConsistent() {
        return nativeIsConsistent(activeHandle());
    }

    /** Classify the ontology and return its closed named-class hierarchy. */
    public ClassificationResult classify() {
        String json = nativeClassifyJson(activeHandle());
        JsonObject obj = JsonParser.parseString(json).getAsJsonObject();
        return new ClassificationResult(
                obj.get("consistent").getAsBoolean(),
                obj.get("consistency").getAsString(),
                GSON.fromJson(obj.get("classes"), STRING_LIST_TYPE),
                GSON.fromJson(obj.get("direct_subsumptions"), NESTED_STRING_LIST_TYPE),
                GSON.fromJson(obj.get("equivalence_classes"), NESTED_STRING_LIST_TYPE),
                GSON.fromJson(obj.get("unsatisfiable"), STRING_LIST_TYPE));
    }

    /** Realize all named individuals to their most-specific named classes. */
    public RealizationResult realize() {
        String json = nativeRealizeJson(activeHandle());
        JsonObject obj = JsonParser.parseString(json).getAsJsonObject();
        return new RealizationResult(
                obj.get("consistent").getAsBoolean(),
                GSON.fromJson(obj.get("assertions"), NESTED_STRING_LIST_TYPE));
    }

    /** Check whether {@code subIri ⊑ supIri} is entailed under full OWL 2 DL. */
    public boolean isSubclass(String subIri, String supIri) {
        Objects.requireNonNull(subIri, "subIri");
        Objects.requireNonNull(supIri, "supIri");
        return nativeIsSubclass(activeHandle(), subIri, supIri);
    }

    /** Return all inferred named instances of {@code classIri}. */
    public List<String> instances(String classIri) {
        return instances(classIri, false);
    }

    /** Return named instances of {@code classIri} (direct-only when {@code direct} is {@code true}). */
    public List<String> instances(String classIri, boolean direct) {
        Objects.requireNonNull(classIri, "classIri");
        String json = nativeInstancesJson(activeHandle(), classIri, direct);
        List<String> list = GSON.fromJson(json, STRING_LIST_TYPE);
        return Collections.unmodifiableList(list);
    }

    /** Evaluate a SPARQL 1.1 {@code SELECT} query under full OWL 2 DL entailment. */
    public List<Map<String, String>> querySelect(String sparql) {
        Objects.requireNonNull(sparql, "sparql");
        JsonObject obj = JsonParser.parseString(nativeQueryJson(activeHandle(), sparql)).getAsJsonObject();
        String kind = obj.get("kind").getAsString();
        if (!"solutions".equals(kind)) {
            throw new IllegalArgumentException("Expected SELECT query returning solutions, got kind=" + kind);
        }
        JsonArray arr = obj.getAsJsonArray("rows");
        List<Map<String, String>> rows = new ArrayList<>(arr.size());
        for (JsonElement elem : arr) {
            JsonObject rowObj = elem.getAsJsonObject();
            Map<String, String> row = new LinkedHashMap<>();
            for (Map.Entry<String, JsonElement> entry : rowObj.entrySet()) {
                row.put(entry.getKey(), entry.getValue().getAsString());
            }
            rows.add(Collections.unmodifiableMap(row));
        }
        return Collections.unmodifiableList(rows);
    }

    /** Evaluate a SPARQL 1.1 {@code ASK} query under full OWL 2 DL entailment. */
    public boolean queryAsk(String sparql) {
        Objects.requireNonNull(sparql, "sparql");
        JsonObject obj = JsonParser.parseString(nativeQueryJson(activeHandle(), sparql)).getAsJsonObject();
        String kind = obj.get("kind").getAsString();
        if (!"boolean".equals(kind)) {
            throw new IllegalArgumentException("Expected ASK query returning boolean, got kind=" + kind);
        }
        return obj.get("value").getAsBoolean();
    }

    /** Compute one minimal justification for {@code subIri ⊑ supIri}. */
    public List<List<String>> justifySubsumption(String subIri, String supIri) {
        return justifySubsumption(subIri, supIri, false);
    }

    /** Compute minimal justification(s) for {@code subIri ⊑ supIri}. */
    public List<List<String>> justifySubsumption(String subIri, String supIri, boolean findAll) {
        Objects.requireNonNull(subIri, "subIri");
        Objects.requireNonNull(supIri, "supIri");
        String json = nativeJustifySubsumptionJson(activeHandle(), subIri, supIri, findAll);
        List<List<String>> sets = GSON.fromJson(json, NESTED_STRING_LIST_TYPE);
        return Collections.unmodifiableList(sets);
    }

    /** Export a zero-{@code sorry} Lean 4 proof of {@code subIri ⊑ supIri}. */
    public Optional<String> exportLean4Subsumption(String subIri, String supIri, String theoremName) {
        Objects.requireNonNull(subIri, "subIri");
        Objects.requireNonNull(supIri, "supIri");
        Objects.requireNonNull(theoremName, "theoremName");
        return Optional.ofNullable(nativeExportLean4Subsumption(activeHandle(), subIri, supIri, theoremName));
    }

    /** Export a zero-{@code sorry} Lean 4 proof of {@code classIri(individualIri)}. */
    public Optional<String> exportLean4ClassAssertion(String individualIri, String classIri, String theoremName) {
        Objects.requireNonNull(individualIri, "individualIri");
        Objects.requireNonNull(classIri, "classIri");
        Objects.requireNonNull(theoremName, "theoremName");
        return Optional.ofNullable(nativeExportLean4ClassAssertion(activeHandle(), individualIri, classIri, theoremName));
    }

    /** Export a zero-{@code sorry} Lean 4 inconsistency certificate ({@code : False}). */
    public Optional<String> exportLean4Inconsistency(String theoremName) {
        Objects.requireNonNull(theoremName, "theoremName");
        return Optional.ofNullable(nativeExportLean4Inconsistency(activeHandle(), theoremName));
    }

    @Override
    public void close() {
        if (closed.compareAndSet(false, true)) {
            nativeDestroy(handle);
        }
    }

    private static native String nativeVersion();
    private static native long nativeCreateFromFile(String path);
    private static native long nativeCreateFromString(String content, String format);
    private static native void nativeDestroy(long handle);
    private static native boolean nativeIsConsistent(long handle);
    private static native String nativeClassifyJson(long handle);
    private static native String nativeRealizeJson(long handle);
    private static native boolean nativeIsSubclass(long handle, String subIri, String supIri);
    private static native String nativeInstancesJson(long handle, String classIri, boolean direct);
    private static native String nativeQueryJson(long handle, String sparql);
    private static native String nativeJustifySubsumptionJson(
            long handle, String subIri, String supIri, boolean findAll);
    private static native String nativeExportLean4Subsumption(
            long handle, String subIri, String supIri, String theoremName);
    private static native String nativeExportLean4ClassAssertion(
            long handle, String individualIri, String classIri, String theoremName);
    private static native String nativeExportLean4Inconsistency(long handle, String theoremName);
}
