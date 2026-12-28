module

public import CoreLean.WilsonLoop.Core.CubeSystemSeqDom
public import CoreLean.WilsonLoop.Core.LabelNoLargeFields
public import CoreLean.WilsonLoop.Core.LocalRegularTerms
public import CoreLean.WilsonLoop.Core.TorusProblemBridge

@[expose] public section

/-!
# The background of the term without large-field regions

Core (`BALABAN_CORE.tex`), proof of `lem:collected-terms`(iii): for the label with `Ω_j = Λ_j = 𝕋` for all `j ≤ n` the background is a minimal
configuration of the sequence `𝖲_n` for the field `V_n` (`Label.NoLargeFields.minimalField_background`).

The sequence of domains of the label and the sequence `fullSeq` of the torus of the cube system differ in the number `R` of the separation only, on which
the minimal configurations do not depend (`isMinimal_torus_iff`).
-/

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SequenceAverages MultiscaleAverages RetainedGauge RetainedVariational RetainedSmallField SequenceIndex

variable {N : ℕ} {G : GaugeGroup N} {C : CubeSystem} {n : ℕ} {ℓ : Label C n}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- The sequence `Ω_1 = ⋯ = Ω_j = 𝕋` with another number of the separation. -/
def fullSeqSep (S : SeqDom) (j : ℕ) (hj : j ≤ S.k) (r : ℕ) (hr : 1 ≤ r) : SeqDom :=
  { fullSeq S j hj with
    R := r
    one_le_R := hr
    sep := fun i _ _ h1 h2 => by
      obtain ⟨y, hy⟩ := h2
      have h3 : i + 1 ≤ j := by
        by_contra h
        have h4 : y ∈ (if i + 1 ≤ j then univ else ∅ : Set _) := hy
        rw [ite_eq_right h] at h4
        exact h4
      obtain ⟨x, hx⟩ := h1
      exact absurd (show x ∈ (if i ≤ j then univ else ∅ : Set _) by rw [ite_eq_left (by omega : i ≤ j)]; exact mem_univ x) hx }

/-- **The data given by one field `V` on the lattice of the scale of the bonds**, for every sequence of domains (`1` on the layers whose lattice has another
size). -/
def blockData {m : ℕ} (V : GField G m) (S : SeqDom) (c : LBond S) : Matˣ :=
  if h : nn (hS S) S.mT S.k c.scale = m then ((V c.1.2.2 ((crd S c.scale c.1.2.1).cast h) : G.carrier) : Matˣ) else 1

/-- **The minimal configurations do not depend on the separation.** -/
theorem minimalField_fullSeqSep_iff [NeZero N] {S : SeqDom} {j : ℕ} {hj : j ≤ S.k} {r : ℕ} {hr : 1 ≤ r} {S' : SeqDom} (hSep : S' = fullSeqSep S j hj r hr)
    {hG : G.LieInput} {a : ℝ} {m m' : ℕ} (V : GField G m') {U : Config N m} (e : m = SequenceAverages.N0 S) (e' : m = SequenceAverages.N0 S') :
    MinimalField S' hG a (blockData V S') (U.cast e') ↔ MinimalField (fullSeq S j hj) hG a (blockData V (fullSeq S j hj)) (U.cast e) := by
  subst hSep
  exact Iff.rfl

/-- **The minimal configurations of the torus sequence of a cube system** for data with `V_n = V` are the minimal configurations of `fullSeq` for the data
which `V` gives. -/
theorem isMinimal_torus_iff [CompactSpace G.carrier] [NeZero N] {r : ℝ} (hr : G.IsLogRadius r) {R : ℕ} [NeZero R] {D : DomainSeq C.toScales C.eM C.eM_le_mT R}
    (hn : n ≤ C.k) (hD : ∀ j, D.Ω j = if j ≤ n then Finset.univ else ∅) (hRM : 2 * C.L ≤ R * C.L ^ C.eM) (hG : G.LieInput) {a : ℝ} (ha : 0 ≤ a)
    (hc : a ≤ regAvgSmallConst G r C.L) (V : Data G C.toScales) (U : GField G C.size) :
    IsMinimal hr D Finset.univ hG a V (SupportField.restrict Finset.univ U) ↔
      MinimalField (fullSeq C.seqDom n hn) hG a (blockData (V n) (fullSeq C.seqDom n hn)) (U.toConfig.cast C.size_eq_N0) := by
  have hSep : D.toSeqDom = fullSeqSep C.seqDom n hn R NeZero.one_le := by
    have hΩ : (fun j => C.toScales.toTorus (D.Ω j)) = fun i => if i ≤ n then univ else ∅ := funext fun i => by
      rw [hD i]
      split_ifs
      · exact Scales.toTorus_univ
      · exact Scales.toTorus_empty
    unfold fullSeqSep fullSeq DomainSeq.toSeqDom
    congr 1
  have hscale : ∀ c : LBond D.toSeqDom, c.scale = n := fun c => by
    obtain ⟨⟨i, y, μ⟩, -, -, h₁, h₂, -⟩ := c
    have hΩ : ∀ i, D.toSeqDom.Ω i = if i ≤ n then univ else ∅ := fun i => by rw [hSep]; rfl
    change i = n
    change y ∈ D.toSeqDom.Ω i ∨ _ ∈ D.toSeqDom.Ω i at h₁
    change y ∉ D.toSeqDom.Ω (i + 1) at h₂
    rw [hΩ] at h₁ h₂
    split_ifs at h₁ h₂ <;> simp_all
    omega
  have hV : V.toLayer D = blockData (V n) D.toSeqDom := funext fun c => by
    have h1 : ∀ (i : ℕ) (hi : i = n) (μ : Fin 4) (y : Site (C.cellNum i)), V i μ y = V n μ (y.cast (congrArg C.cellNum hi)) := by
      rintro i rfl μ y; rfl
    have h2 : nn (hS D.toSeqDom) D.toSeqDom.mT D.toSeqDom.k c.scale = C.cellNum n :=
      (DomainSeq.cellNum_eq_nn D c.2.1).symm.trans (congrArg C.cellNum (hscale c))
    rw [blockData, dite_eq_left h2]
    show ((V c.scale c.1.2.2 (D.lbondSite c) : G.carrier) : Matˣ) = _
    rw [h1 c.scale (hscale c)]
    exact congrArg (fun z => ((V n c.1.2.2 z : G.carrier) : Matˣ)) (Site.cast_cast _ _ (crd D.toSeqDom c.scale c.1.2.1))
  rw [isMinimal_restrict_univ_iff hr hRM hG ha hc, hV]
  exact minimalField_fullSeqSep_iff hSep _ C.size_eq_N0 D.size_eq_N0

namespace Label.NoLargeFields

variable (h : ℓ.NoLargeFields)
include h

/-- Without large-field regions the support `W⁺` is the torus. -/
theorem supportPlus_eq_univ : ℓ.supportPlus = Finset.univ := by
  rcases Nat.eq_zero_or_pos n with h0 | h1
  · exact ℓ.supportPlus_of_ord_eq_zero h0
  · have h2 : (C.pi 1 (Nat.le_trans h1 ℓ.ord_le)).inner (ℓ.Ω 1) = Finset.univ := by
      ext c
      simp only [CubeGrid.mem_inner, h.Ω_eq_univ h1, Finset.subset_univ, Finset.mem_univ]
    rw [ℓ.supportPlus_of_one_le h1, h2, Finset.eq_univ_of_forall fun c => Cubes.subset_enlargeIter 2 _ (Finset.mem_univ c), CubeGrid.unionSites_univ]

/-- **The background of a label without large-field regions** is a minimal configuration of the sequence `Ω_1 = ⋯ = Ω_n = 𝕋` for the field `V_n`. -/
theorem minimalField_background [CompactSpace G.carrier] [NeZero N] {r : ℝ} (hr : G.IsLogRadius r) (hRM : 2 * C.L ≤ 27 * C.L ^ C.eM) (hG : G.LieInput)
    {a : ℝ} (ha : 0 ≤ a) (hc : a ≤ regAvgSmallConst G r C.L) {V : Data G C.toScales} {U : SupportField G ℓ.supportPlus}
    (hU : IsMinimal hr ℓ.toDomainSeq ℓ.supportPlus hG a V U) (B : GField G C.size) :
    MinimalField (fullSeq C.seqDom n ℓ.ord_le) hG a (blockData (V n) (fullSeq C.seqDom n ℓ.ord_le)) ((U.extend B).toConfig.cast C.size_eq_N0) := by
  have hW := h.supportPlus_eq_univ
  refine (isMinimal_torus_iff hr ℓ.ord_le (D := ℓ.toDomainSeq) (fun j => ?_) hRM hG ha hc V (U.extend B)).1 ?_
  · split_ifs with hj
    · exact h.Ω_eq_univ hj
    · exact ℓ.Ω_of_lt j (not_le.1 hj)
  · generalize ℓ.supportPlus = W at hW U hU
    subst hW
    rw [SupportField.restrict_extend]
    exact hU

end Label.NoLargeFields

end CoreLean.WilsonLoop
