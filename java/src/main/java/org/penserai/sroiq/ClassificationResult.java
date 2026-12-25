package org.penserai.sroiq;

import java.util.ArrayDeque;
import java.util.ArrayList;
import java.util.Collections;
import java.util.Deque;
import java.util.LinkedHashMap;
import java.util.LinkedHashSet;
import java.util.List;
import java.util.Map;
import java.util.Set;
import java.util.TreeSet;

/** Immutable classified class hierarchy returned by {@link SroiqReasoner#classify()}. */
public final class ClassificationResult {
    private final boolean consistent;
    private final String consistency;
    private final List<String> classes;
    private final List<List<String>> directSubsumptions;
    private final List<List<String>> equivalenceClasses;
    private final List<String> unsatisfiable;
    private final Map<String, Set<String>> directSupers;
    private final Map<String, Set<String>> directSubs;
    private final Map<String, Set<String>> equivalents;
    private final Set<String> unsatSet;

    ClassificationResult(
            boolean consistent,
            String consistency,
            List<String> classes,
            List<List<String>> directSubsumptions,
            List<List<String>> equivalenceClasses,
            List<String> unsatisfiable) {
        this.consistent = consistent;
        this.consistency = consistency;
        this.classes = List.copyOf(classes);
        this.directSubsumptions = copyNested(directSubsumptions);
        this.equivalenceClasses = copyNested(equivalenceClasses);
        this.unsatisfiable = List.copyOf(unsatisfiable);
        this.unsatSet = new LinkedHashSet<>(this.unsatisfiable);

        Map<String, Set<String>> supers = new LinkedHashMap<>();
        Map<String, Set<String>> subs = new LinkedHashMap<>();
        for (List<String> pair : this.directSubsumptions) {
            if (pair.size() == 2) {
                String sub = pair.get(0);
                String sup = pair.get(1);
                supers.computeIfAbsent(sub, k -> new TreeSet<>()).add(sup);
                subs.computeIfAbsent(sup, k -> new TreeSet<>()).add(sub);
            }
        }
        this.directSupers = supers;
        this.directSubs = subs;

        Map<String, Set<String>> eqs = new LinkedHashMap<>();
        for (List<String> group : this.equivalenceClasses) {
            Set<String> set = new TreeSet<>(group);
            for (String iri : group) {
                eqs.put(iri, set);
            }
        }
        this.equivalents = eqs;
    }

    private static List<List<String>> copyNested(List<List<String>> nested) {
        List<List<String>> out = new ArrayList<>(nested.size());
        for (List<String> item : nested) {
            out.add(List.copyOf(item));
        }
        return Collections.unmodifiableList(out);
    }

    public boolean isConsistent() {
        return consistent;
    }

    public String getConsistency() {
        return consistency;
    }

    public List<String> getClasses() {
        return classes;
    }

    /** Direct subsumption edges as 2-element {@code [subIri, supIri]} lists. */
    public List<List<String>> getDirectSubsumptions() {
        return directSubsumptions;
    }

    public List<List<String>> getEquivalenceClasses() {
        return equivalenceClasses;
    }

    public List<String> getUnsatisfiable() {
        return unsatisfiable;
    }

    public List<String> getDirectSuperclasses(String classIri) {
        Set<String> s = directSupers.get(classIri);
        return s == null ? List.of() : new ArrayList<>(s);
    }

    public List<String> getSuperclasses(String classIri) {
        if (unsatSet.contains(classIri)) {
            List<String> all = new ArrayList<>();
            for (String c : classes) {
                if (!c.equals(classIri)) {
                    all.add(c);
                }
            }
            return all;
        }
        return new ArrayList<>(reachable(classIri, directSupers));
    }

    public List<String> getSubclasses(String classIri) {
        Set<String> out = reachable(classIri, directSubs);
        for (String u : unsatSet) {
            if (!u.equals(classIri)) {
                out.add(u);
            }
        }
        return new ArrayList<>(out);
    }

    public boolean isSubclass(String subIri, String supIri) {
        if (subIri.equals(supIri) || unsatSet.contains(subIri)) {
            return true;
        }
        return reachable(subIri, directSupers).contains(supIri);
    }

    private Set<String> reachable(String start, Map<String, Set<String>> edges) {
        Set<String> visited = new TreeSet<>();
        Deque<String> queue = new ArrayDeque<>();
        enqueue(start, start, visited, queue, edges);
        while (!queue.isEmpty()) {
            String cur = queue.removeFirst();
            enqueue(start, cur, visited, queue, edges);
        }
        return visited;
    }

    private void enqueue(
            String origin,
            String node,
            Set<String> visited,
            Deque<String> queue,
            Map<String, Set<String>> edges) {
        Set<String> eq = equivalents.get(node);
        if (eq != null) {
            for (String e : eq) {
                if (!e.equals(origin) && visited.add(e)) {
                    queue.addLast(e);
                }
            }
        }
        Set<String> nexts = edges.get(node);
        if (nexts != null) {
            for (String n : nexts) {
                if (!n.equals(origin) && visited.add(n)) {
                    queue.addLast(n);
                }
            }
        }
    }

    @Override
    public String toString() {
        return "ClassificationResult{consistency='" + consistency
                + "', classes=" + classes.size()
                + ", directSubsumptions=" + directSubsumptions.size()
                + ", unsatisfiable=" + unsatisfiable.size() + "}";
    }
}
