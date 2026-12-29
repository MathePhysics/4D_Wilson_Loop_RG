module

public import CoreLean.RetainedLandauOperatorsFinal
public import CoreLean.WilsonLoop.Core.BoxFreeBonds
public import CoreLean.WilsonLoop.Core.BoxWeight
public import CoreLean.WilsonLoop.Core.FreeDataHessian
public import CoreLean.WilsonLoop.Core.MinimiserRegime

/-!
# The Hessian of the box at a pure gauge

The proof of Core `prop:box-denominator` ("The exponent") bounds the second derivative of the
exponent below by the bracket `𝖰₀(δ)` of `eq:data-expansion` at a pure gauge, for the variations
`δ` which vanish on the gauge tree `G_r`: `𝖰₀(δ) ≥ ‖dδ‖₂² ≥ (4ℓ⁵)⁻¹ ‖δ‖₂²` with `ℓ = 1600 M`.

## Main statements

* `CubeSystem.IsFreeDataRegion.tree_hessian_pure_gauge`: the bound at a region of
  `prop:free-data`, in the coordinates of any symmetry of the lattice, on any wide domain with the
  Landau inverses.
* `CubeSystem.IsFreeDataRegion.tree_hessian_pure_gauge_inner`: the bound on the inner domain of
  the support, with the numbers of `thm:landau-operators`.
* `MinimiserConstants.exists_eventually_box_hessian_pure_gauge`: the bound for the box `Λ_X` of a
  small and old component, with the numbers chosen in the order of the Core.

## Implementation notes

* **The gauge.** `CubeSystem.IsFreeDataRegion.free_hessian_pure_gauge_inner` is not the case of the
  box: it assumes that the variation vanishes on all the bonds which enter the box in the direction
  `0`. On `G_r` only one of them, the joining bond from `x⁻ - e₀` to the corner `x⁻`, is prescribed.
  It is essential: without it the gradient of the indicator of the box vanishes on the tree and has
  no circulation. The two cases share the step `𝖰₀(δ) ≥ ‖dδ'‖₂²`
  (`CubeSystem.IsFreeDataRegion.exists_curvatureEnergy_le_dataActionBracket`).
* **The scale.** The box has at most `100 M = ℓ/16` points on a side, as the crossing version of
  `lem:axial-poincare` asks.
* **The numbers.** The inner domain is formed at a block size `L^m` with a setback `R₁`, which the
  expansion of the action fixes (`thm:support`). They only have to be beyond the threshold `M₀` of
  `thm:landau-operators`; the block size `M_c` is large in terms of `m`, `R₁` and the numbers `K`
  of `thm:minimiser` (`eq:layer-condition`). No lower bound on `K` is needed for this step.

## References

Core, `prop:box-denominator` (the exponent), `lem:free-hessian` (the pure gauge),
`lem:axial-poincare` (second assertion), `def:box-background`(ii), `eq:data-expansion`,
`eq:layer-condition`.
-/

@[expose] public section

open Finset

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks RetainedUnit GaugeGroup RelativeAverage Lattices SequenceIndex BlockFormDirichlet
  WalkLocal RetainedVariational

variable {N : ℕ} {G : GaugeGroup N} {n : ℕ} [NeZero N] [CompactSpace G.carrier]
  [ConnectedSpace G.carrier]

namespace CubeSystem.IsFreeDataRegion

variable {C : CubeSystem} {hn : n ≤ C.k} {Z Λ : Finset (Site C.size)}

/-- **The Hessian at a pure gauge for the variations which vanish on the gauge tree** (Core
`prop:box-denominator`, the exponent). At `(1^u, 0)`, `u` arbitrary, the real part of the bracket
of `eq:data-expansion` is at least `(4ℓ⁵)⁻¹ ‖δ‖₂²`, `ℓ = 1600 M`, for `δ` supported on the bonds
with an end in `Λ` and zero on the gauge tree of `Λ` in the coordinates of `r`.
The tree contains the joining bond, which is essential. The bound for the variations which vanish
on all the entry bonds, `free_hessian_pure_gauge`, is not the case of the box. The norm is the
unweighted sum on the bonds, with `δ` extended by zero. -/
theorem tree_hessian_pure_gauge {ΩD : Set (Tor (ellT C.L C.mT))}
    (h : C.IsFreeDataRegion n hn Z Λ) (P : CubeTestParams C G)
    (hL : 28 ≤ C.L) (hMc : P.eMc ≤ C.eM₂) (hM₁ : P.M₁ ≤ C.L ^ P.eMc)
    (hRM : 2 * C.L ≤ 27 * C.L ^ P.eMc) (h1 : 1 ≤ n)
    (hw : (P.freeSeq n hn Z).toSeqDom.IsWide ΩD)
    (hT : TrivLandau P.hG (P.freeSeq n hn Z).toSeqDom ΩD)
    {u : Site (SequenceAverages.N0 (P.freeSeq n hn Z).toSeqDom) → (Matrix (Fin N) (Fin N) ℂ)ˣ}
    (hu : ∀ x, u x ∈ G.carrier) (r : LatticeSymm (C.cellNum n))
    {δ : Fin 4 × Site (C.cellNum n) → LieSpace P.hG}
    (hs : ∀ b, δ b ≠ 0 → b ∈ C.bondsMeeting n hn Λ)
    (ht : ∀ b ∈ gaugeTree r ((C.cells n hn).pointsIn Λ), δ b = 0) :
    (4 * (1600 * (C.M : ℝ)) ^ 5)⁻¹ * ∑ b, ‖δ b‖ ^ 2 ≤
      ((P.freeSeq n hn Z).dataActionBracket P.hG ΩD (oneC.gauge u) 0 n δ).re := by
  obtain ⟨δ', hδ, hle⟩ :=
    h.exists_curvatureEnergy_le_dataActionBracket P hL hMc hM₁ hRM h1 hw hT hu hs
  have hz (b) : δ' b = 0 ↔ δ b = 0 := by rw [← norm_eq_zero, hδ, norm_eq_zero]
  have hM : 0 < C.M := pow_pos C.L_pos _
  have hp := h.axial_poincare_box_of_crossing r (B := δ') (fun b hb ↦ hs b (mt (hz b).mpr hb))
    fun b hb ↦ (hz b).mpr (ht b hb)
  simp only [hδ] at hp
  rw [inv_mul_le_iff₀ (by positivity)]
  exact hp.trans (mul_le_mul_of_nonneg_left (((curvatureEnergyOn_mono δ'
    (filter_subset _ _)).trans_eq (curvatureEnergyOn_univ δ')).trans hle) (by positivity))

/-- **The Hessian at a pure gauge on the inner domain of the support, on the gauge tree** (Core
`prop:box-denominator`, the exponent): `tree_hessian_pure_gauge` on the inner domain of
`def:support` at the block size `L^m` with the setback `R₁`, on which `lem:free-hessian` compares
the bracket with that at the background. The numbers are those of
`free_hessian_pure_gauge_inner`. -/
theorem tree_hessian_pure_gauge_inner (h : C.IsFreeDataRegion n hn Z Λ) (P : CubeTestParams C G)
    {M₀ R₀ : ℕ} {ϱb ā₀ cPair c₄ cRS cDiv : ℝ} (hL : 28 ≤ C.L)
    (hT : RetainedLandauOperatorsLargeTorusTheorem P.hG C.L M₀ R₀ ϱb ā₀ cPair c₄ cRS cDiv)
    (hMc : P.eMc ≤ C.eM₂) (hP : 0 < P.M₁) (hM₁ : P.M₁ ≤ C.L ^ P.eMc)
    (hRM : 2 * C.L ≤ 27 * C.L ^ P.eMc) (h1 : 1 ≤ n) {m R₁ R₂ : ℕ} (hm : 1 ≤ m)
    (hM : M₀ ≤ C.L ^ m) (hR : 27 + 5 * R₁ ≤ R₂ * C.L)
    (hcol : (R₂ + 1) * C.L ^ m ≤ C.L ^ P.eMc) (hR₀ : R₀ * C.L ^ m ≤ 27 * C.L ^ P.eMc)
    (hϱ : ϱb ≤ ((27 * C.L ^ P.eMc : ℕ) : ℝ)) (h10 : 10 * C.L ^ m < C.L ^ C.mT)
    {u : Site (SequenceAverages.N0 (P.freeSeq n hn Z).toSeqDom) → (Matrix (Fin N) (Fin N) ℂ)ˣ}
    (hu : ∀ x, u x ∈ G.carrier) (r : LatticeSymm (C.cellNum n))
    {δ : Fin 4 × Site (C.cellNum n) → LieSpace P.hG}
    (hs : ∀ b, δ b ≠ 0 → b ∈ C.bondsMeeting n hn Λ)
    (ht : ∀ b ∈ gaugeTree r ((C.cells n hn).pointsIn Λ), δ b = 0) :
    (4 * (1600 * (C.M : ℝ)) ^ 5)⁻¹ * ∑ b, ‖δ b‖ ^ 2 ≤
      ((P.freeSeq n hn Z).dataActionBracket P.hG
        (retainedSupportInner (P.freeSeq n hn Z).toSeqDom m R₁ (C.toScales.toTorus Z))
        (oneC.gauge u) 0 n δ).re := by
  have hZ := h.isUnion.of_dvd (C.pi_side_dvd_r hn)
  exact h.tree_hessian_pure_gauge P hL hMc hM₁ hRM h1
    (P.isWide_retainedSupportInner_freeSeq hm hR hP hcol hMc hZ)
    (P.trivLandau_retainedSupportInner_freeSeq hT hm hM hR hP hcol hMc hR₀ hϱ h10 hZ) hu r hs ht

end CubeSystem.IsFreeDataRegion

/-- **The Hessian of the box at a pure gauge** (Core `prop:box-denominator`, the exponent:
`𝖰₀(δ) ≥ (4ℓ⁵)⁻¹ ‖δ‖₂²`, `ℓ = 1600 M`), with the numbers in the order of the Core: the threshold
`M₀` of `thm:landau-operators`, a block size `L^m` and a setback `R₁` of the inner domain, the
numbers `K` of `thm:minimiser`, and `M_c = L^{eMc}` large. Here `X` is a small and old component,
`δ` a real variation of the field on the bonds `Λ_X ∖ G_r` (`Label.mem_boxFreeBonds`), extended by
zero, and `𝖰₀` the bracket at the pure gauge pair `(1^u, 0)`, `u` arbitrary
(`CubeTestParams.freeBracket`). The joining bond of `G_r` is essential:
`CubeSystem.IsFreeDataRegion.free_hessian_pure_gauge_inner`, for the variations which vanish on all
the entry bonds, is not the case of the box. -/
theorem MinimiserConstants.exists_eventually_box_hessian_pure_gauge {L : ℕ} (hL : 28 ≤ L)
    {r₀ : ℝ} (hr : G.IsLogRadius r₀) (hG : G.LieInput) :
    ∃ M₀ : ℕ, ∀ m R₁ : ℕ, 1 ≤ m → M₀ ≤ L ^ m →
      ∀ K : MinimiserConstants G r₀ L, ∀ᶠ eMc in Filter.atTop,
      ∀ C : CubeSystem, C.L = L → ∀ heMc : eMc ≤ C.mT, eMc ≤ C.eM₂ →
      ∀ (n : ℕ) (ℓ : Label C n) (P : ROperationParams) (X : Finset (C.pi n ℓ.ord_le).Idx),
      ℓ.IsSmallOld P.toOperationParams X →
      ∀ u : Site (SequenceAverages.N0 ((K.cubeTestParams hr hG C eMc heMc).freeSeq n ℓ.ord_le
        ((C.pi n ℓ.ord_le).unionSites X)).toSeqDom) → (Matrix (Fin N) (Fin N) ℂ)ˣ,
      (∀ x, u x ∈ G.carrier) →
      ∀ (R : SignedPerm (Fin 4)) (δ : Fin 4 × Site (C.cellNum n) → LieSpace hG),
      (∀ b, δ b ≠ 0 → b ∈ ℓ.treatedBoxBonds P X ∧ b ∉ ℓ.boxGaugeTreeAt P X R) →
      (4 * (1600 * (C.M : ℝ)) ^ 5)⁻¹ * ∑ b, ‖δ b‖ ^ 2 ≤
        ((K.cubeTestParams hr hG C eMc heMc).freeBracket n ℓ.ord_le
          ((C.pi n ℓ.ord_le).unionSites X) m R₁ (oneC.gauge u) 0 δ).re := by
  by_cases hodd : Odd L
  swap
  · exact ⟨0, fun _ _ _ _ _ ↦ .of_forall fun _ C hC ↦ absurd (hC ▸ C.odd_L) hodd⟩
  obtain ⟨M₀, R₀, -, -, ϱb, hT⟩ := retained_landau_operators
    (SeqDom.torus L hodd (by omega)) G G.isClosed_mats hG G.isConnected_carrier one_pos one_pos
    one_pos one_pos one_pos
  refine ⟨M₀, fun m R₁ hm hM K ↦ ?_⟩
  filter_upwards [K.eventually_le_blockSize K.M₁, K.eventually_le_blockSize (2 * L),
    K.eventually_le_blockSize ((27 + 5 * R₁ + 1) * L ^ m), K.eventually_le_blockSize (R₀ * L ^ m),
    K.eventually_le_blockSize ⌈ϱb⌉₊]
  rintro eMc hM₁ hRM hcol hR₀ hϱ C rfl heMc hM₂ n ℓ P X hX u hu R δ hδ
  have hpos : 0 < C.L ^ m := pow_pos C.L_pos m
  refine hX.isFreeDataRegion.tree_hessian_pure_gauge_inner (K.cubeTestParams hr hG C eMc heMc) hL
    hT hM₂ K.M₁_pos hM₁ (hRM.trans (Nat.le_mul_of_pos_left _ (by norm_num))) hX.one_le hm hM
    (Nat.le_mul_of_pos_right _ C.L_pos) hcol (hR₀.trans (Nat.le_mul_of_pos_left _ (by norm_num)))
    ((Nat.le_ceil _).trans (by exact_mod_cast hϱ.trans (Nat.le_mul_of_pos_left _ (by norm_num))))
    ((Nat.mul_lt_mul_of_pos_right (by omega) hpos).trans_le
      (hcol.trans (Nat.pow_le_pow_right C.L_pos heMc)))
    hu (LatticeSymm.ofSignedPerm R) (fun b hb ↦ (hδ b hb).1)
    fun b hb ↦ not_ne_iff.mp fun h ↦ (hδ b h).2 hb

end CoreLean.WilsonLoop
