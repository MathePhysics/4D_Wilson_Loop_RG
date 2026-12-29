module

public import CoreLean.WilsonLoop.Core.EvaluationPairs
public import CoreLean.WilsonLoop.Core.L1Dist
public import CoreLean.WilsonLoop.Core.SpaceStabilityBridge

/-!
# Transport of the explicit conditions to upstream's sequences of domains

Our explicit conditions of Core `def:evaluation-pairs` (`Continuum Limit Drafts/BALABAN_CORE.tex`)
live on `Finset`s of fine sites of a cube system, upstream's (`ExplicitConditions`, `LayerGauges`)
on sets of the continuum torus of a `SeqDom`, for configurations and forms of a lattice of the same
size.  This file transports the notions they read along an equality of the sizes of the lattices
and through the closed unions of the cells (`Scales.toTorus`); `Core/ExplicitConditionsBridge.lean`
then proves that the two formalisations agree.

## Main statements

* `CoreLean.WilsonLoop.hasGaugeOn_cast_iff`, `CoreLean.WilsonLoop.CoverBox.isClassCube_cast_iff`:
  the gauges on the boxes and the cubes of the classes along a transport of the lattice.
* `CoreLean.WilsonLoop.holderBoundOn_iff_cast`: our Hölder bound is upstream's pointwise form of
  `eq:holder`, along a transport of the lattice.
* `CoreLean.WilsonLoop.DomainSeq.pairBox_subset_toTorus_iff`: upstream's box of a pair of sites
  lies in the closed union of the cells of `X` if and only if the sites of our box hull lie in `X`;
  `CoreLean.WilsonLoop.DomainSeq.holderBoundOn_iff_holderTerm_le`: our Hölder bound on `X` is a
  bound of the terms of upstream's `eq:holder` over the pairs whose box lies in the closed union of
  the cells of `X`.
* `CoreLean.WilsonLoop.DomainSeq.inLayer_toTorus_iff`: upstream's layers of the closed unions of
  the cells are ours (`layerOf`).

## Implementation notes

Upstream's layers (`InLayer`) do not ask the site to lie in `X`; the conditions ask it through the
plaquettes, bonds and boxes of `X`, so that `DomainSeq.inLayer_toTorus_iff` is stated for the sites
of `X`.

## References

* Core `def:evaluation-pairs`, `def:pair-space-layers`, `def:local-divergence-form`, `eq:holder`,
  `eq:layer-factor`.
-/

@[expose] public section

open Finset

open scoped Pointwise Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

variable {N : ℕ}

namespace WilsonLoop

open Lattices SeqDom SequenceAverages SequenceOperators RetainedSmallField Transports LatticePaths
  Blocks

/-! ### Transport along an equality of the sizes -/

section Transport

variable {n n' : ℕ}

/-- The displacement of two transported sites is that of the sites. -/
theorem displacement_cast (h : n = n') (x x' : Site n) :
    displacement (x.cast h) (x'.cast h) = displacement x x' := by
  subst h
  rfl

/-- The sites `0 + z` of two lattices of the same size correspond. -/
theorem ofs_zero_eq_cast (h : n = n') (z : Fin 4 → ℤ) :
    ofs (0 : Site n') z = (ofs (0 : Site n) z).cast h := by
  subst h
  rfl

/-- A transported bond is upstream's bond of a set whose fine sites are the transported `X` if and
only if it is a bond of `X`. -/
theorem cast_mem_bondsOf_fineSet_iff [NeZero n] {S' : SeqDom} {h : n = SequenceAverages.N0 S'}
    {X : Finset (Site n)} {X' : Set (Tor (ellT S'.L S'.mT))}
    (hX : fineSet S' X' = Site.cast h '' (X : Set (Site n))) {μ : Fin 4} {x : Site n} :
    x.cast h ∈ bondsOf (fineSet S' X') μ ↔ (μ, x) ∈ bondsIn X := by
  rw [hX]
  exact (cast_mem_bondsOf_image_cast h).trans mem_bondsOf_coe_iff

/-- **A gauge on a set of the covering space is one of the transported configuration.** -/
theorem hasGaugeOn_cast_iff [NeZero n'] (h : n = n') {G : GaugeGroup N} {a : ℝ} {U : Config N n}
    {D : Set (Fin 4 → ℤ)} {s r : ℝ} : HasGaugeOn G a (U.cast h) D s r ↔ HasGaugeOn G a U D s r := by
  subst h
  rfl

/-- **The cubes of the classes of transported sequences of domains are those of the sequences.** -/
theorem CoverBox.isClassCube_cast_iff [NeZero n] [NeZero n'] (h : n = n') {Ω : ℕ → Finset (Site n)}
    {Ω' : ℕ → Finset (Site n')} (hΩ : ∀ l, (Ω' l : Set (Site n')) = Site.cast h '' (Ω l : Set _))
    (B : CoverBox) (σ m : ℕ) : B.IsClassCube σ Ω' m ↔ B.IsClassCube σ Ω m := by
  subst h
  have hid : Site.cast (rfl : n = n) = id := funext Site.cast_rfl
  have : Ω' = Ω := funext fun l ↦ Finset.coe_injective (by rw [hΩ l, hid, Set.image_id])
  rw [this]

/-- **Our Hölder bound is upstream's pointwise form of `eq:holder`, along a transport of the
lattice** (Core `def:local-divergence-form`): for components `f i` with cells `O i ∋ 0`, our bound
`c` of the Hölder seminorm on `X` with the first sites in `T`, at the scale `L^j`, holds if and only
if, for every pair of distinct sites `x ∈ T`, `x'` whose box hull of the cells lies in `X`, with
`|x - x'|₁ ≤ L^j`, and every shortest path `γ` of the transported lattice from `x` to `x'`, the term
`(|x - x'|₁/L^j)^{-β} ‖Ad_{U(γ)} g_i(x') - g_i(x)‖` of the transported components `g` is at most
`c`. -/
theorem holderBoundOn_iff_cast [NeZero n] [NeZero n'] (h : n = n') {V : Config N n}
    {X T : Finset (Site n)} {L j : ℕ} (hL : 0 < L) {ι : Type*} {O : ι → Set (Fin 4 → ℤ)}
    (hO : ∀ i, (0 : Fin 4 → ℤ) ∈ O i)
    {f : ι → Form0 N n} {g : ι → Form0 N n'} (hg : ∀ i x, g i (x.cast h) = f i x) {c β : ℝ} :
    HolderBoundOn V X T (L ^ j) O f c β ↔
      ∀ i (x x' : Site n) (γ : List (Bond n')), x ∈ T →
        (∀ z ∈ boxHull (O i ∪ (displacement x x' +ᵥ O i)), ofs x z ∈ X) → x ≠ x' →
        d1 x x' ≤ L ^ j → IsShortest (x.cast h) (x'.cast h) γ →
        ((d1 x x' : ℝ) / (L : ℝ) ^ j) ^ (-β) *
          ‖Ad ((V.cast h).hol γ) (g i (x'.cast h)) - g i (x.cast h)‖ ≤ c := by
  subst h
  simp only [Site.cast_rfl] at hg
  simp only [Site.cast_rfl, Config.cast_rfl, hg]
  constructor
  · intro hH i x x' γ hx hX hne hd hγ
    have hx' : x' ∈ X := by
      have hδ : displacement x x' ∈ displacement x x' +ᵥ O i := ⟨0, hO i, by simp⟩
      simpa using hX _ (subset_boxHull _ (Or.inr hδ))
    rw [term_le_iff hne hL, mul_comm]
    have := hH i x x' γ hx hx' hγ (d1_pos hne) hd hX
    push_cast at this
    exact this
  · intro hH i x x' γ hx _ hγ h0 hd hX
    have hne : x ≠ x' := fun e ↦ by subst e; simp [d1_self] at h0
    have := (term_le_iff hne hL _ _).1 (hH i x x' γ hx hX hne hd hγ)
    push_cast
    rwa [mul_comm]

end Transport

/-! ### The closed unions of the cells -/

section Torus

variable {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R] (D : DomainSeq S e he R)

/-- A transported site lies in the closed union of the cells of `Y` if and only if it lies in
`Y`. -/
theorem DomainSeq.ef_cast_mem_toTorus_iff {Y : Finset (Site S.size)} {x : Site S.size} :
    D.toSeqDom.ef (x.cast D.size_eq_N0) ∈ S.toTorus Y ↔ x ∈ Y := by
  exact (Set.ext_iff.1 (D.ef_preimage_toTorus Y) _).trans Site.cast_mem_image_cast

/-- **Upstream's sites of the closed union of the cells of `Y` are the transported `Y`.** -/
theorem DomainSeq.coe_sitesOf_toTorus (Y : Finset (Site S.size)) :
    (sitesOf D.toSeqDom (S.toTorus Y) : Set (Site (SequenceAverages.N0 D.toSeqDom))) =
      Site.cast D.size_eq_N0 '' (Y : Set (Site S.size)) := by
  rw [← D.ef_preimage_toTorus]
  ext y
  simp only [sitesOf, Finset.coe_filter, Finset.mem_univ, true_and]
  exact Iff.rfl

/-- **Upstream's box of a pair of sites lies in the closed union of the cells of `X` if and only if
the sites of our box hull lie in `X`** (Core `def:local-divergence-form`): the converse of
`DomainSeq.pairBox_subset_toTorus`. -/
theorem DomainSeq.pairBox_subset_toTorus_iff {X : Finset (Site S.size)} {O : Finset (Fin 4 → ℤ)}
    (hO : O.Nonempty) {x x' : Site S.size} :
    pairBox D.toSeqDom O hO (x.cast D.size_eq_N0) (x'.cast D.size_eq_N0) ⊆ S.toTorus X ↔
      ∀ z ∈ boxHull ((O : Set (Fin 4 → ℤ)) ∪ (displacement x x' +ᵥ (O : Set (Fin 4 → ℤ)))),
        ofs x z ∈ X := by
  refine ⟨fun hB z hz ↦ ?_, D.pairBox_subset_toTorus hO⟩
  rw [← displacement_cast D.size_eq_N0] at hz
  have := (Set.ext_iff.1 (D.ef_preimage_toTorus X) _).1
    (ofs_mem_fineSet_of_pairBox_subset hO hB hz)
  rwa [← Site.cast_ofs, Site.cast_mem_image_cast] at this

/-- The first site of a pair whose box lies in the closed union of the cells of `X` lies in `X`, if
the cell contains the offset `0`. -/
theorem DomainSeq.mem_of_pairBox_subset_toTorus {X : Finset (Site S.size)}
    {O : Finset (Fin 4 → ℤ)} (hO : (0 : Fin 4 → ℤ) ∈ O) {x x' : Site S.size}
    (hB : pairBox D.toSeqDom O ⟨0, hO⟩ (x.cast D.size_eq_N0) (x'.cast D.size_eq_N0) ⊆
      S.toTorus X) : x ∈ X := by
  simpa [ofs_zero] using (D.pairBox_subset_toTorus_iff ⟨0, hO⟩).1 hB 0
    (subset_boxHull _ (Or.inl hO))

/-- **Our Hölder bound is upstream's `eq:holder` on the closed union of the cells** (Core
`eq:holder`, `def:local-divergence-form`): for components `f l` with cells `O l ∋ 0`, a number `c`
bounds our Hölder seminorm on `X` with the first sites in `T`, at the scale `L^i`, if and only if
it bounds every term of `eq:holder` of the transported components `g` over the pairs of sites
`x ∈ T`, `x'` whose box lies in the closed union of the cells of `X`. -/
theorem DomainSeq.holderBoundOn_iff_holderTerm_le {V : Config N S.size}
    {X T : Finset (Site S.size)} {i : ℕ} {ι : Type*} {O : ι → Finset (Fin 4 → ℤ)}
    (hO : ∀ l, (0 : Fin 4 → ℤ) ∈ O l) {f : ι → Form0 N S.size}
    {g : ι → Form0 N (SequenceAverages.N0 D.toSeqDom)}
    (hg : ∀ l x, g l (x.cast D.size_eq_N0) = f l x) {c β : ℝ} :
    HolderBoundOn V X T (S.L ^ i) (fun l ↦ (O l : Set (Fin 4 → ℤ))) f c β ↔
      ∀ l (x x' : Site S.size) (γ : List (Bond (SequenceAverages.N0 D.toSeqDom))), x ∈ T →
        pairBox D.toSeqDom (O l) ⟨0, hO l⟩ (x.cast D.size_eq_N0) (x'.cast D.size_eq_N0) ⊆
          S.toTorus X → x.cast D.size_eq_N0 ≠ x'.cast D.size_eq_N0 →
        d1 (x.cast D.size_eq_N0) (x'.cast D.size_eq_N0) ≤ D.toSeqDom.L ^ i →
        IsShortest (x.cast D.size_eq_N0) (x'.cast D.size_eq_N0) γ →
        ((d1 (x.cast D.size_eq_N0) (x'.cast D.size_eq_N0) : ℝ) / (D.toSeqDom.L : ℝ) ^ i) ^ (-β) *
          ‖Ad ((V.cast D.size_eq_N0).hol γ) (g l (x'.cast D.size_eq_N0)) -
            g l (x.cast D.size_eq_N0)‖ ≤ c := by
  refine (holderBoundOn_iff_cast D.size_eq_N0 D.toSeqDom.Lpos hO hg).trans <|
    forall_congr' fun l ↦ forall_congr' fun x ↦ forall_congr' fun x' ↦
    forall_congr' fun γ ↦ forall_congr' fun _ ↦ imp_congr (D.pairBox_subset_toTorus_iff _).symm <|
    imp_congr (Site.cast_injective D.size_eq_N0).ne_iff.symm ?_
  simp only [d1_cast]

/-- **Our Hölder bound gives the terms of upstream's `eq:holder` on the closed union of the
cells**: the direction `→` of `DomainSeq.holderBoundOn_iff_holderTerm_le`, at one pair. -/
theorem DomainSeq.holderTerm_le_of_holderBoundOn {V : Config N S.size}
    {X T : Finset (Site S.size)} {i : ℕ} {ι : Type*} {O : ι → Finset (Fin 4 → ℤ)}
    (hO : ∀ l, (0 : Fin 4 → ℤ) ∈ O l) {f : ι → Form0 N S.size}
    {g : ι → Form0 N (SequenceAverages.N0 D.toSeqDom)}
    (hg : ∀ l x, g l (x.cast D.size_eq_N0) = f l x) {c β : ℝ}
    (h : HolderBoundOn V X T (S.L ^ i) (fun l ↦ (O l : Set (Fin 4 → ℤ))) f c β) (l : ι)
    {x x' : Site S.size} {γ : List (Bond (SequenceAverages.N0 D.toSeqDom))}
    (hB : pairBox D.toSeqDom (O l) ⟨0, hO l⟩ (x.cast D.size_eq_N0) (x'.cast D.size_eq_N0) ⊆
      S.toTorus X) (hx : x ∈ T) (hne : x.cast D.size_eq_N0 ≠ x'.cast D.size_eq_N0)
    (hd : d1 (x.cast D.size_eq_N0) (x'.cast D.size_eq_N0) ≤ D.toSeqDom.L ^ i)
    (hγ : IsShortest (x.cast D.size_eq_N0) (x'.cast D.size_eq_N0) γ) :
    ((d1 (x.cast D.size_eq_N0) (x'.cast D.size_eq_N0) : ℝ) / (D.toSeqDom.L : ℝ) ^ i) ^ (-β) *
      ‖Ad ((V.cast D.size_eq_N0).hol γ) (g l (x'.cast D.size_eq_N0)) -
        g l (x.cast D.size_eq_N0)‖ ≤ c :=
  (D.holderBoundOn_iff_holderTerm_le hO hg).1 h l x x' γ hx hB hne hd hγ

/-- **Upstream's layers of the closed unions of the cells are ours** (Core `eq:layer-factor`): a
site of `X` lies in upstream's layer `i ≤ j` of the sequence `Ω_l` read up to the index `j` if and
only if it lies in our layer `X_i` (`layerOf`). -/
theorem DomainSeq.inLayer_toTorus_iff {Ω : ℕ → Finset (Site S.size)} {j i : ℕ}
    {X : Finset (Site S.size)} {x : Site S.size} (hx : x ∈ X) :
    InLayer D.toSeqDom (fun l ↦ S.toTorus (Ω l)) j i (x.cast D.size_eq_N0) ↔
      i ≤ j ∧ x ∈ layerOf Ω j X i := by
  constructor
  · rintro ⟨hij, hm, hn⟩
    replace hm := D.ef_cast_mem_toTorus_iff.1 hm
    refine ⟨hij, ?_⟩
    rcases hij.lt_or_eq with hlt | rfl
    · rw [layerOf_of_lt Ω X hlt]
      exact mem_inter.2 ⟨hx, mem_sdiff.2 ⟨hm, fun h ↦ hn hlt (D.ef_cast_mem_toTorus_iff.2 h)⟩⟩
    · rw [layerOf_self]
      exact mem_inter.2 ⟨hx, hm⟩
  · rintro ⟨hij, hl⟩
    refine ⟨hij, D.ef_cast_mem_toTorus_iff.2 (mem_inter.1 (layerOf_subset_inter Ω X hij hl)).2,
      fun hlt ↦ ?_⟩
    rw [layerOf_of_lt Ω X hlt] at hl
    exact fun h ↦ (mem_sdiff.1 (mem_inter.1 hl).2).2 (D.ef_cast_mem_toTorus_iff.1 h)

end Torus

end WilsonLoop

end CoreLean
