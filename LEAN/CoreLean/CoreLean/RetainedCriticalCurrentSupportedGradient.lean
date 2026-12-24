module

public import CoreLean.RetainedCriticalCurrentSupportedRows

@[expose] public section

/-! The gradient term of a retained test field uses only supported plaquettes. -/

namespace CoreLean.RetainedVariational

open Lattices SeqDom SequenceAverages SequenceIndex LatticePaths
  BlockFormDirichlet LayerBump SFBounds BlockHolonomies
open scoped Classical Matrix.Norms.L2Operator

noncomputable section

variable (S : SeqDom) {N : ℕ} [NeZero N] {G : GaugeGroup N}
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Cfg" => Config N (SequenceAverages.N0 S)
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

private theorem currentRow_ladder (hRM : 4 * S.L ≤ S.R * S.L ^ S.mM)
    {W : Set Fine} {U : Cfg} (hW : CriticalCurrentSupport S W U)
    (c : LBond S) (hc : c ∈ retainedLayerBonds S (S.ef '' W)) (hj : c.scale ≠ 0)
    {i κ : Fin 4} {x : Fine} (hx : coefficient S c i x ≠ 0)
    (hx' : coefficient S c i (x + unit _ κ) ≠ 0) :
    LadderIn (W ∩ S.toDomSeq.Ω (c.scale - 1)) (unit _ κ)
      (stair x (displacement S c x) (beforeDirection κ) 0) := by
  let P := beforeDirection κ
  let T : List (Fin 4) := ([3, 2, 1, 0] : List (Fin 4)).drop (4 - κ.val)
  let m := displacement S c x
  let m' := displacement S c (x + unit _ κ)
  have ht : P ++ κ :: T = [3, 2, 1, 0] := by fin_cases κ <;> rfl
  have hk : κ ∉ P := by fin_cases κ <;> decide
  have hm : ∀ j ∈ P, m' j = m j := by
    intro j hjP
    have hne : j ≠ κ := fun e => hk (e ▸ hjP)
    change displacement S c (x + unit _ κ) j = displacement S c x j
    rw [displacement_add_unit S c x κ (displacement_bound S c hj hx κ)]
    simp [hne]
  have hshift : stair (x + unit _ κ) m' P 0 =
      (stair x m P 0).map (Bond.shift · (unit _ κ)) := by
    rw [stair_congr _ P _ hm]
    exact stair_add_base x (unit _ κ) m P 0
  have hpath {y : Fine} {d : Bond (SequenceAverages.N0 S)}
      (hd : d ∈ stair y (displacement S c y) P 0) : d ∈ transportPath S c y := by
    change d ∈ stair y (displacement S c y) [3, 2, 1, 0] 0
    rw [← ht, stair_append]
    exact List.mem_append_left _ hd
  have hregion {y : Fine} (hy : y ∈ Xc S c.scale (initialFine S c) c.val.2.2) :
      y ∈ W ∩ S.toDomSeq.Ω (c.scale - 1) :=
    ⟨currentRow_support_mem S hW c hc hy, rowBox_mem_prev S hRM c (Xc_subset_rowBox S c hy)⟩
  intro d hd
  have h₀ := currentRow_transport_mem S c (coefficient_mem_currentRow S c hj hx) (hpath hd)
  have hd' : d.shift (unit _ κ) ∈ stair (x + unit _ κ) m' P 0 := by
    rw [hshift]
    exact List.mem_map.mpr ⟨d, hd, rfl⟩
  have h₁ := currentRow_transport_mem S c (coefficient_mem_currentRow S c hj hx') (hpath hd')
  refine ⟨hregion h₀.1, hregion h₀.2, hregion h₁.1, hregion ?_⟩
  rw [← Bond.shift_plus]
  exact h₁.2

/-- Supported plaquette control yields the differentiated bump estimate with
the physical scale factor of the retained row. -/
theorem supportedGradient_bound (hRM : 4 * S.L ≤ S.R * S.L ^ S.mM)
    {W : Set Fine} (U : Cfg) (hU : LatticeKappa.IsGField G U)
    (hW : CriticalCurrentSupport S W U)
    {εp : ℝ} (hε : 0 ≤ εp) (hsmall : 18 * Real.sqrt N * (S.L : ℝ) ^ 2 * εp ≤ 1)
    (hP : ∀ j ≤ S.k, PlaqBoundHS U (W ∩ S.toDomSeq.Ω j)
      (εp * (a0 S / sp S.L S.k j) ^ 2))
    (c : LBond S) (hc : c ∈ retainedLayerBonds S (S.ef '' W))
    (i κ : Fin 4) (x : Fine) (Z : Mat) :
    hs (gradientTerm S U c i κ x Z) ≤ 2 * 1280 * c.ac⁻¹ * hs Z := by
  apply gradientTerm_bound_of_strip S U hU hε hsmall c i κ x Z
  intro hj hx hx'
  exact transport_strip_small_of_ladder S U (fun i z => G.unitary _ (hU i z)) hε c hj hx κ
    (hP _ ((Nat.sub_le _ _).trans c.property.1))
    (currentRow_ladder S hRM hW c hc hj hx hx')

/-- The squared gradient bound for test data supported on the retained layer
bonds uses only plaquettes of the support. -/
theorem supported_field_gradient_bound (hRM : 4 * S.L ≤ S.R * S.L ^ S.mM)
    {W : Set Fine} (U : Cfg) (hU : LatticeKappa.IsGField G U) (hW : CriticalCurrentSupport S W U)
    {εp : ℝ} (hε : 0 ≤ εp) (hSmall : 18 * Real.sqrt N * (S.L : ℝ)^2 * εp ≤ 1)
    (hP : ∀ j ≤ S.k, PlaqBoundHS U (W ∩ S.toDomSeq.Ω j) (εp * (a0 S / sp S.L S.k j)^2))
    (ν : LBond S → Mat) (hν : ∀ c ∉ retainedLayerBonds S (S.ef '' W), ν c = 0) :
    (∑ κ : Fin 4, ∑ i : Fin 4, ∑ x : Fine, a0 S ^ 4 *
        hs2 (Dfw (a0 S : ℂ) U κ (field S U ν i) x)) ≤
      128 * (1280 : ℝ)^2 * ∑ c, c.ac ^ 2 * hs2 (ν c) := by
  refine field_gradient_bound_of_terms S U ν fun c i κ x => ?_
  by_cases hc : c ∈ retainedLayerBonds S (S.ef '' W)
  · exact supportedGradient_bound S hRM U hU hW hε hSmall hP c hc i κ x (ν c)
  · simp [gradientTerm, hν c hc, Ad, Dfw, CoreLean.SupportCont.hs_zero]

end

end CoreLean.RetainedVariational
