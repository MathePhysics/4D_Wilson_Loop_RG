module

public import CoreLean.WilsonLoop.Core.DensityTermGood
public import CoreLean.WilsonLoop.Core.StepBoundaryPart

@[expose] public section

/-!
# The old terms of a density in the exponent of a step

Core, the proof of `prop:inner-exponent`, the hypothesis (e), with `prop:boundary-potentials`. The identity which writes the boundary part and the relic part of the exponent by potentials
(`isExponentPart_boundaryPart`) uses of a term its shape, its support, and the blocks at the bonds of its boundary field (`BoundaryLink`). The terms on the support `W` of the label have these properties.

* `CoreTerm.IsDensityTerm.boundaryLink`: the properties, for the terms on the support of the label.
* `CoreTerm.cutAction`: the term with the action on the support of the label; `CoreTerm.IsDensityTerm.boundaryPart_cutAction`, `relicPart_cutAction`: the parts of the exponent are the same.
-/

open Set Filter

open scoped Classical Matrix Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean.WilsonLoop

open RetainedUnit Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge RetainedVariational MultiscaleAverages
  LatticePaths RelativeAverage WalkLocal PairConcrete WalkFamilies WalkBridge RetainedSmallField SequenceOperators BlockFormDirichlet BlockFormDirichlet.LayerBump
open Cubes CubeGrid Blocks

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {C : CubeSystem} {n : ℕ}

namespace CoreTerm

/-- **The term with the action on the support of the label**: every boundary and relic term is read at the pairs on `X^♮ ∩ W`. -/
def cutAction (t : CoreTerm C G n) : CoreTerm C G n := { t with action := t.action.cut t.label.support }

section Parts

variable {t : CoreTerm C G n} {c : DensityConstants C G} {Dc : DensityCouplings N C} {Sp : DensitySpaces N C}

/-- The boundary part of the exponent is not changed. -/
theorem IsDensityTerm.boundaryPart_cutAction (h : t.IsDensityTerm c Dc Sp) {a : ℂ} {hG : G.LieInput} (U : Config N C.size) (F : ScaleForms N C.size) (p : t.Pending) (h' : ScaleForms N C.size) :
    t.cutAction.action.boundaryPart t.label a hG U F p h' = t.action.boundaryPart t.label a hG U F p h' :=
  TermAction.boundaryPart_cut _ h.boundary_readsOn U F p h'

/-- The relic part of the exponent is not changed. -/
theorem IsDensityTerm.relicPart_cutAction (h : t.IsDensityTerm c Dc Sp) {a : ℂ} {hG : G.LieInput} (U : Config N C.size) (F : ScaleForms N C.size) (p : t.Pending) (h' : ScaleForms N C.size) :
    t.cutAction.action.relicPart t.label a hG U F p h' = t.action.relicPart t.label a hG U F p h' :=
  TermAction.relicPart_cut _ h.relic_readsOn U F p h'

end Parts

variable {R₀ : ℕ} [NeZero R₀] {t : CoreTerm C G n} {c : DensityConstants C G} {D : DomainSeq C.toScales C.eM C.eM_le_mT R₀} {hn1 : n + 1 ≤ C.k}
  {Dc : DensityCouplings N C} {Sp : DensitySpaces N C} {lam : ℝ} {Ωb : ℕ → Finset (Site (SequenceAverages.N0 D.toSeqDom))}
  {i : FinerIdx (S := D.toSeqDom) (Nat.le_of_succ_le hn1) ⊕ {r // r ∈ t.label.relics}}

/-- **What the identity of the exponent uses of an old term** (`BoundaryLink`), for the term on the support `W` of the label: the form is read at the bonds in the set `X_τ` of the term, and the sites of
`W` lie in the support `Z` of the background. -/
theorem IsDensityTerm.boundaryLink (h : t.IsDensityTerm c Dc Sp) (hM : (C.L + 9) * C.M₂ ≤ C.M) (hT : oldSeq D.toSeqDom n = t.label.toDomainSeq.toSeqDom) {hL : 15 ≤ C.L} {hR : 11 ≤ C.R (n + 1)}
    {hΩ : DistGE (8 * (C.M * C.R (n + 1) * C.L ^ (n + 1))) (D.Ω (n + 1)) (t.label.Z n)} (hi : i ∈ TermAction.bdSet t.label D (Nat.le_of_succ_le hn1))
    {Z : Set (Site (SequenceAverages.N0 D.toSeqDom))} (hZ : ∀ z ∈ t.label.support, (z.cast D.size_eq_N0 : Site (SequenceAverages.N0 D.toSeqDom)) ∈ Z) :
    BoundaryLink (oldSeq D.toSeqDom n) G Z ((t.action.cut t.label.support).bdFam t.label D (Nat.le_of_succ_le hn1) i) (t.action.bdIdx t.label D (Nat.le_of_succ_le hn1) i).2
      (bondsSet D.toSeqDom (h.bdTerm hn1 hL hR hΩ i).dom) (t.oldTerm c D (Nat.le_of_succ_le hn1) lam Ωb i).geo (t.oldTerm c D (Nat.le_of_succ_le hn1) lam Ωb i).Sd := by
  obtain ⟨lam', hlam, hsh⟩ := h.cutFam_hasShapeAt Ωb hi
  -- the sites of the blocks of the term
  have hdom : ∀ y ∈ blockSet (oldSeq D.toSeqDom n) (t.oldTerm c D (Nat.le_of_succ_le hn1) lam Ωb i).𝔅, D.toSeqDom.ef y ∈ (h.bdTerm hn1 hL hR hΩ i).dom := fun y hy => by
    obtain ⟨x, rfl⟩ := exists_cast_eq D y
    exact h.mem_bdTerm_dom hi hy
  have hsup : ∀ y ∈ ((t.action.cut t.label.support).bdFam t.label D (Nat.le_of_succ_le hn1) i).support (t.action.bdIdx t.label D (Nat.le_of_succ_le hn1) i).2,
      y ∈ blockSet (oldSeq D.toSeqDom n) (t.oldTerm c D (Nat.le_of_succ_le hn1) lam Ωb i).𝔅 := oldTerm_support_blocks (hn1 := hn1) (c := c) (lam := lam) (Ωb := Ωb)
  refine ⟨?_, hsh.interiorLocal, fun x hx => ?_, fun μ x h1 h2 => ⟨hdom _ (hsup _ h1), hdom _ (hsup _ h2)⟩, fun x hx p hp μ z h1 h2 => ?_, fun l μ x hx => ?_⟩
  · obtain ⟨𝒟, 𝔘, adm, anchors, hB, -, hX, -, -, had⟩ := hsh.shape
    refine ⟨𝒟, 𝔘, _, _, adm, hB, hX, had ▸ fun q _ y _ _ => anchorBound_one ?_⟩
    exact mul_nonneg (mul_nonneg (by rcases hlam with e | e <;> rw [e] <;> norm_num) (mul_nonneg C.anchorConst_pos.le (c.collection.ρ₂_pos q.1).le)) (by positivity)
  · obtain ⟨y, rfl⟩ := exists_cast_eq D x
    exact hZ y ((mem_oldTerm_support (c := c) (lam := lam) (Ωb := Ωb) y).1 hx).2
  · have hp' : p ∈ (t.oldTerm c D (Nat.le_of_succ_le hn1) lam Ωb i).𝔅 := ⟨x, hx, hp⟩
    exact ⟨hdom _ (mem_blockSet hp' h1), hdom _ (mem_blockSet hp' h2)⟩
  · obtain ⟨k1, p₁, p₂, k2, k3, k4, k5⟩ := h.oldTerm_bondBlocks (hn1 := hn1) (hL := hL) (hR := hR) (hΩ := hΩ) (lam := lam) (Ωb := Ωb) hM hT hi l.2 hx
    have k6 : ∀ z ∈ twoBlocks (oldSeq D.toSeqDom n) p₁ p₂, z ∈ blockSet (oldSeq D.toSeqDom n) (t.oldTerm c D (Nat.le_of_succ_le hn1) lam Ωb i).𝔅 := fun z hz =>
      hz.elim (mem_blockSet k3) (mem_blockSet k4)
    refine ⟨hx.2.1, k1, p₁, p₂, k2, fun z hz => ?_, fun ν z h1 h2 => ⟨hdom _ (k6 _ h1), hdom _ (k6 _ h2)⟩⟩
    obtain ⟨y, rfl⟩ := exists_cast_eq D z
    exact hZ y (k5 y hz).1

end CoreTerm

end CoreLean.WilsonLoop

end
