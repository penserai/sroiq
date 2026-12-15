# sroiq tableau unsoundness: InterCondylarFemoralNotch ⊑ MirrorImaged (GALEN)

**Status: FIXED (2026-06-02).** Root cause was the role-automata leaking a
transitive super-role's loop into sub-role automata. Fix: keep the shared NFA
loop-free and splice each `Trans(T)` loop into role `R`'s automaton only when
`T ⊑* R` (`automata.rs` `record_transitive` + `loops_for`; `dfa.rs` build).
Validated: the `transitive_super_role_does_not_leak_to_sibling_subroles` unit
test passes; ET no longer derives the false `InterCondylar` edges (unsound 2→0)
with NO new incompleteness; 79 rbox + 479 tableau + 31+31 conformance +
et_matches_matrix all green; GALEN ET now SOUND vs Konclude/HermiT; shif still
28007; coupled shif∪ET = Konclude exactly (sound + complete). History below.

## The bug

sroiq's SROIQ tableau (both `ClassifyAlgo::Matrix` and `EnhancedTraversal`)
derives, on GALEN:

- `InterCondylarFemoralNotch ⊑ ExactlyPairedBodyStructure`
- `InterCondylarFemoralNotch ⊑ MirrorImagedBodyStructure`

Both are **FALSE** — confirmed by **Konclude AND HermiT** (two independent
sound+complete reasoners; see `galen-shif-konclude` / the HermiT run). The
`shif` consequence classifier correctly does **not** derive them. So this is a
genuine unsoundness in the core tableau (it concludes `A ⊓ ¬B` UNSAT when it is
in fact SAT), not a fast-path issue.

This is the edge the pseudo-merge fix `ee4064e` was written to *preserve*
("functional roles → unmergeable, proven necessary by InterCondylar ⊑
MirrorImaged being dropped when relaxed"). That premise was wrong: the edge is
false, so `ee4064e` made the pseudo-merge conservatively *match a buggy tableau*.
The relaxed pseudo-merge actually gave the correct answer. Once the tableau is
fixed, revisit whether `ee4064e` can be relaxed.

## Reproduction (8% of GALEN, self-contained)

`cargo run --release -p sroiq-bench --bin galen_unsound_repro` extracts the
locality module for `{InterCondylarFemoralNotch, MirrorImagedBodyStructure,
ExactlyPairedBodyStructure}` — **385 axioms** (vs GALEN's 4735) — and shows:

```
InterCondylar ⊑ MirrorImaged : tableau(ET)=true  shif=false
InterCondylar ⊑ ExactlyPaired : tableau(ET)=true  shif=false
```

i.e. the bug reproduces on the module. (Module is subsumption-preserving for the
signature, so this is faithful.) It dumps the module to `/tmp/ic_module.txt`.

## Why it's a clear soundness bug (not a hard-DL subtlety)

`MirrorImaged`/`ExactlyPaired` are **not** real qualified cardinality — they are
`BodyStructure ⊓ ∃isPairedOrUnpaired.{mirrorImaged|exactlyPaired}` where the
fillers are plain **value concepts**. So the subsumption is an **EL/Horn-SHIF
shape** question — which is exactly why `shif` (sound EL completion + the
inverse/functional rules) gets it right. A *tableau* over-deriving an EL-shape
subsumption is unambiguously wrong.

## Suspect mechanism

Relevant axioms (GALEN):
- `InterCondylarFemoralNotch ≡ Notch ⊓ ∃isSpecificSolidDivisionOf.(BodySpace ⊓
  ∃isSpaceBoundedBy.LateralFemoralCondyle ⊓ ∃isSpaceBoundedBy.MedialFemoralCondyle)`
- `MirrorImagedBodyStructure ≡ BodyStructure ⊓ ∃isPairedOrUnpaired.mirrorImaged`
- Pairing-propagation GCI: `(BodyStructure ⊓ ∃hasIntrinsicAbnormalityStatus.normal
  ⊓ ∃isSolidDivisionOf.(BodyStructure ⊓ normal ⊓ ∃isPairedOrUnpaired.mirrorImaged))
  ⊑ ∃isPairedOrUnpaired.mirrorImaged`
- `isPairedOrUnpaired` is **functional**, `⊑ StructuralPositionModifier`, inverse
  `isPairedOrUnpairedOf`.
- `isSpecificSolidDivisionOf ⊑ isSolidDivisionOf`, **functional**, inverse
  `hasSpecificSolidDivision`; `isSolidDivisionOf ⊑ IsDivisionOf`,
  `hasSolidDivision` transitive.

The over-derivation almost certainly comes from the tableau's handling of
**functional roles + GCI propagation + inverse edges** wrongly forcing
`∃isPairedOrUnpaired.mirrorImaged` onto InterCondylar (a clash with the
`∀isPairedOrUnpaired.¬mirrorImaged` disjunct of `¬MirrorImaged`). The functional
`isPairedOrUnpaired` + inverse edges are the prime suspects (cf. the `shif`
back-edge merge, where exactly this functional-inverse interaction is the subtle
part — but there it's done soundly and directionally).

## Minimal repro (29 axioms) — `galen-unsound-minimize`

Delta-debugged from 385 → **29 axioms** (all required; removing any kills the
derivation). Name-resolved:

```
InterCondylarFemoralNotch ≡ Notch ⊓ ∃isSpecificSolidDivisionOf.(BodySpace ⊓
    ∃isSpaceBoundedBy.LateralFemoralCondyle ⊓ ∃isSpaceBoundedBy.MedialFemoralCondyle)
MedialFemoralCondyle ≡ Condyle ⊓ ∃hasMedialLateralSelector.medial ⊓ ∃isSpecificSolidDivisionOf.Femur
MirrorImagedBodyStructure ≡ BodyStructure ⊓ ∃isPairedOrUnpaired.mirrorImaged
BodyPart ⊑ BodyStructure ;  BodyPart ⊑ ∃hasIntrinsicAbnormalityStatus.normal
Femur ⊑ LongBone ;  LongBone ⊑ Bone ;  LongBone ⊑ ∃isPairedOrUnpaired.mirrorImaged
Notch ⊑ NAMEDSurfaceBoneDivisions ⊑ NAMEDBoneDivisions ⊑ NAMEDInternalBodySubPart ⊑ BodyPart
Bone ⊑ SkeletalStructure ⊑ NAMEDInternalBodyPart ⊑ BodyPart
(BodyStructure ⊓ ∃hasIntrinsicAbnormalityStatus.normal ⊓
   ∃isSolidDivisionOf.(BodyStructure ⊓ ∃hasIntrinsicAbnormalityStatus.normal ⊓
   ∃isPairedOrUnpaired.mirrorImaged)) ⊑ ∃isPairedOrUnpaired.mirrorImaged       [propagation GCI]
isSpecificSolidDivisionOf ⊑ isSolidDivisionOf ⊑ IsDivisionOf ⊑ InverseStructuralPartitiveAttribute
isSpaceBoundedBy ⊑ InverseContainmentAttribute ⊑ InverseDelimitingAttribute ⊑ InverseStructuralAttribute
InverseStructuralAttribute ≡ StructuralAttribute⁻ ;  StructuralPartitiveAttribute ≡ InverseStructuralPartitiveAttribute⁻
StructuralAttribute ⊑ ConstructiveAttribute ;  StructuralPartitiveAttribute ⊑ PartitiveAttribute ⊑ ConstructiveAttribute
trans(ConstructiveAttribute) ;  func(hasIntrinsicAbnormalityStatus)
```

## Root cause (diagnosed)

`MedialFemoralCondyle` is *legitimately* mirrorImaged (it `isSpecificSolidDivisionOf`
the mirrorImaged `Femur`, so the propagation GCI fires soundly on it). The bug is
that the tableau propagates mirrorImaged **further**, across the `isSpaceBoundedBy`
edge, to the `BodySpace` and thence to `InterCondylar` — which is unsound, because
the GCI is keyed on `isSolidDivisionOf`, NOT `isSpaceBoundedBy`.

The enabler: **both** `isSolidDivisionOf` and `isSpaceBoundedBy` are (via their
inverses) sub-roles of the **transitive** `ConstructiveAttribute`. So the tableau
builds a transitive `ConstructiveAttribute` chain `InterCondylar → BodySpace →
MedialFemoralCondyle`, and the GCI / ∀-propagation respects the **transitive
super-role** rather than the **exact sub-role** that the GCI requires. That is the
classic transitive-super-role pitfall: a constraint that should travel only along
`isSolidDivisionOf` leaks along the transitive super-role `ConstructiveAttribute`,
hence across `isSpaceBoundedBy`. The suspect code is the role-automata (`RoleDfas`)
/ ∀-propagation for GCIs over a transitive super-role with non-transitive
sub-roles, and/or GCI absorption of the nested-∃ LHS.

## Root cause — CONFIRMED at the role-automata layer

The `∀hasSolidDivision.C` propagation uses the role NFA (`sroiq-rbox`
`automata.rs`). That NFA is **unsound for a non-transitive role with a transitive
super-role that has other (sibling) sub-roles**. Confirmed by the `#[ignore]`d
unit test `automata::tests::transitive_super_role_does_not_leak_to_sibling_subroles`
— with just three axioms `hSD ⊑ Cons`, `bs ⊑ Cons`, `Trans(Cons)`:

- `accepts(Cons, [hSD, bs, hSD])` = **true** (correct — `Cons` is transitive and
  each step ⊑ `Cons`).
- `accepts(hSD, [hSD, bs, hSD])` = **true** (WRONG — that chain entails only a
  `Cons`-edge, not a `hSD`-edge).

**The leak path in the shared NFA** (`s_X`/`a_X` = start/accept of role `X`):
```
s_hSD →[hSD]→ a_hSD →ε(a_sub→a_super)→ a_Cons →ε(Trans loop a→s)→ s_Cons
       →ε(s_super→s_sub)→ s_bs →[bs]→ a_bs →ε→ a_Cons →ε(loop)→ s_Cons
       →ε→ s_hSD →[hSD]→ a_hSD   = ACCEPT
```
i.e. the inclusion edge `a_sub → a_super` lets a sub-role's automaton reach the
transitive super-role's ε-loop (`a_super → s_super`), and `s_super → s_sub'`
lets it drop into **sibling** sub-roles between steps. So `∀hSD.C` propagates `C`
along `hSD ∘ bs ∘ hSD` paths — across the `boundsSpace` (`bs`) edge — which is
exactly how mirrorImaged leaks from `MedialFemoralCondyle` to `BodySpace` to
`InterCondylarFemoralNotch` on GALEN.

A `∀R.C` automaton must accept only chains `w` with `w ⊑* R` (composing to an
`R`-edge). `[hSD, bs, hSD] ⊑* Cons` but `⋢* hSD`, so `hSD`'s automaton must reject
it. The current construction's shared transitive loop on the super-role violates
this for sub-roles.

## The fix (DONE)

Keep the shared NFA **loop-free**, record each `Trans(T)` ε-loop separately
(`RoleAutomata.trans_loops`), and splice it into role `R`'s automaton — both for
`accepts` and for the per-role DFA determinisation (`dfa.rs` `build`) — **only
when `T ⊑* R`** (tested by "the loop-free NFA accepts the single chain `[T]` from
`R`'s endpoints", i.e. a `T`-edge is an `R`-edge so `T⁺ ⊑ R`). A transitive
super-role of `R` is thus excluded, so its loop can no longer be reached from a
sub-role's accept state and bounce through sibling sub-roles. This keeps the
correct behaviour (a transitive role's automaton, and its super-roles', still
accept the repetitions — `transitive_inclusion_super_role_inherits_repetition`
still passes) while removing the leak. cf. Horrocks–Sattler automata for SHIQ.

**Validation:** `transitive_super_role_does_not_leak_to_sibling_subroles` passes;
ET on GALEN no longer derives `InterCondylar ⊑ {ExactlyPaired,MirrorImaged}`
(unsound 2→0) with ET incompleteness unchanged at 3 (its pre-existing core gaps,
covered by shif); 79 rbox + 479 tableau + 31+31 conformance + et_matches_matrix
green; coupled `shif ∪ ET` now equals Konclude exactly (28007, sound + complete).

## Next steps

1. Delta-debug `/tmp/ic_module.txt` (385 axioms) to a minimal axiom set that
   still produces the false subsumption (greedy/ddmin with an ET-derives-it
   predicate; the module is small, so ET is fast).
2. Trace the tableau (RUST_LOG on the `InterCondylar ⊓ ¬MirrorImaged` sat check)
   to the spurious clash; identify the unsound rule (functional / inverse / GCI
   absorption / ∀-propagation).
3. Fix; re-validate: the false edges gone, the minimal repro matches
   Konclude/HermiT, full conformance + tableau suites green, GALEN ET now matches
   Konclude/HermiT (shif already does). Then revisit relaxing `ee4064e`.
