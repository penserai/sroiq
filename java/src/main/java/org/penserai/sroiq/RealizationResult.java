package org.penserai.sroiq;

import java.util.ArrayList;
import java.util.Collections;
import java.util.LinkedHashMap;
import java.util.List;
import java.util.Map;
import java.util.Set;
import java.util.TreeSet;

/** Immutable realization result returned by {@link SroiqReasoner#realize()}. */
public final class RealizationResult {
    private final boolean consistent;
    private final List<List<String>> assertions;
    private final Map<String, List<String>> typesByIndividual;
    private final Map<String, List<String>> directInstancesByClass;

    RealizationResult(boolean consistent, List<List<String>> assertions) {
        this.consistent = consistent;
        List<List<String>> copy = new ArrayList<>(assertions.size());
        Map<String, Set<String>> byInd = new LinkedHashMap<>();
        Map<String, Set<String>> byCls = new LinkedHashMap<>();
        for (List<String> pair : assertions) {
            copy.add(List.copyOf(pair));
            if (pair.size() == 2) {
                String ind = pair.get(0);
                String cls = pair.get(1);
                byInd.computeIfAbsent(ind, k -> new TreeSet<>()).add(cls);
                byCls.computeIfAbsent(cls, k -> new TreeSet<>()).add(ind);
            }
        }
        this.assertions = Collections.unmodifiableList(copy);
        this.typesByIndividual = freezeMap(byInd);
        this.directInstancesByClass = freezeMap(byCls);
    }

    private static Map<String, List<String>> freezeMap(Map<String, Set<String>> src) {
        Map<String, List<String>> out = new LinkedHashMap<>(src.size());
        for (Map.Entry<String, Set<String>> e : src.entrySet()) {
            out.put(e.getKey(), List.copyOf(e.getValue()));
        }
        return Collections.unmodifiableMap(out);
    }

    public boolean isConsistent() {
        return consistent;
    }

    /** Direct realized assertions as 2-element {@code [individualIri, classIri]} lists. */
    public List<List<String>> getAssertions() {
        return assertions;
    }

    public List<String> getDirectTypes(String individualIri) {
        return typesByIndividual.getOrDefault(individualIri, List.of());
    }

    public List<String> getDirectInstances(String classIri) {
        return directInstancesByClass.getOrDefault(classIri, List.of());
    }

    @Override
    public String toString() {
        return "RealizationResult{consistent=" + consistent + ", assertions=" + assertions.size() + "}";
    }
}
