module

public import CoreLean.RetainedNestedDirichlet
public import CoreLean.WilsonLoop.Core.AveragedPlaquettes
public import CoreLean.WilsonLoop.Core.CubeSystemSeqDom
public import CoreLean.WilsonLoop.Core.DataActionPureGauge
public import CoreLean.WilsonLoop.Core.EqOnBondsIn
public import CoreLean.WilsonLoop.Core.FreeDataPoincare
public import CoreLean.WilsonLoop.Core.FreeDataRegion
public import CoreLean.WilsonLoop.Core.FreeMinimiserRegular
public import CoreLean.WilsonLoop.Core.MinimalSequenceDepth
public import CoreLean.WilsonLoop.Core.StepRegionDistance
public import CoreLean.WilsonLoop.Core.SupportBridge
public import CoreLean.WilsonLoop.Core.SupportInner

/-!
# The Hessian of the free data at a pure gauge

## Main statements

* `CubeSystem.IsFreeDataRegion.bondsIn_siteNbhd_subset_layerBonds` puts all four bonds
  of each relevant plaquette in the last layer.
* `Scales.curvatureEnergy_le_of_eqOn` compares the curvature energies using only those bonds.
* `DomainSeq.curvatureEnergy_le_dataActionBracket` bounds the energy by the real part of
  the bracket.
* `CubeSystem.IsFreeDataRegion.exists_curvatureEnergy_le_dataActionBracket` does so at any pure
  gauge, for a rotation of the variation. It does not refer to a gauge of the box.
* `CubeSystem.IsFreeDataRegion.free_hessian_pure_gauge` bounds the real part of the
  bracket below by `(4 ℓ⁴)⁻¹ ‖δ‖₂²` for `ℓ = 100 M` on any wide domain with the Landau inverses.
* `CubeSystem.IsFreeDataRegion.free_hessian_pure_gauge_inner` applies this to the inner
  domain of the support `Z` with the numbers of `thm:landau-operators`.

## Main definition

* `CubeTestParams.freeBracket` is the bracket of `eq:data-expansion` on the inner domain of `Z`,
  at a pair `(U, J)`. The brackets `𝖰` and `𝖰₀` of `lem:free-hessian` are its values at
  `(U^e, J(U^e))` (`CubeTestParams.freeHessian`) and at a pure gauge `(1^u, 0)`.

## Implementation notes

The average on the complete torus need only agree with the variation near the box.
An exterior plaquette contributes zero to the energy of the variation and a
nonnegative quantity to that of the average.

## References

Core, `lem:free-hessian` (the pure gauge), `prop:free-data`, `def:minimal-sequence`,
`lem:averaged-plaquettes`, `lem:box-gauges`(iii).
-/

@[expose] public section

open Finset

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks RetainedUnit GaugeGroup RelativeAverage

variable {N : ℕ} {G : GaugeGroup N} {n : ℕ}

open RetainedVariational in
/-- **The bracket of `eq:data-expansion` for the region `Z`** (Core `lem:free-hessian`,
`prop:box-denominator`), at a pair `(U, J)` on the torus of the minimal sequence of `Z` of the order
`n`, for the layer `j = n`. The Dirichlet domain is the inner domain of `Z` (`def:support`) at the
block size `L^m` with the setback `R₁`. -/
def CubeTestParams.freeBracket [NeZero N] [CompactSpace G.carrier] {C : CubeSystem}
    (P : CubeTestParams C G) (n : ℕ) (hn : n ≤ C.k) (Z : Finset (Site C.size)) (m R₁ : ℕ)
    (U : Config N (SequenceAverages.N0 (P.freeSeq n hn Z).toSeqDom))
    (J : Form1 N (SequenceAverages.N0 (P.freeSeq n hn Z).toSeqDom))
    (δ : Fin 4 × Site (C.cellNum n) → LieSpace P.hG) : ℂ :=
  (P.freeSeq n hn Z).dataActionBracket P.hG
    (retainedSupportInner (P.freeSeq n hn Z).toSeqDom m R₁ (C.toScales.toTorus Z)) U J n δ

/-- **The sites within `a_n` of a set at the distance `M a_n` from the complement of `Λ` lie in the
last domain** `Ω_n` of the minimal sequence of `Λ` (Core, `def:minimal-sequence`, and the proof of
`prop:box-background`(iv)). The step costs `a_n` of the margin `M a_n`. The depth estimate costs at
most `20 M_c a_n`, covered since `M ≥ L² M_c` and `L ≥ 28` (`def:walk-cubes`). -/
theorem CubeTestParams.siteNbhd_subset_freeSeq_Ω_of_distGE {C : CubeSystem}
    (P : CubeTestParams C G) {hn : n ≤ C.k} {T Λ : Finset (Site C.size)}
    (h : DistGE (C.M * C.L ^ n) T Λᶜ) (hL : 28 ≤ C.L) (hMc : P.eMc ≤ C.eM₂)
    (hM₁ : P.M₁ ≤ C.L ^ P.eMc) : siteNbhd T (C.L ^ n) ⊆ (P.freeSeq n hn Λ).Ω n := by
  have hsize : 21 * C.L ^ P.eMc ≤ C.M := calc
    _ ≤ C.L ^ 2 * C.L ^ P.eMc := Nat.mul_le_mul_right _ (by nlinarith)
    _ = C.L ^ (P.eMc + 2) := by ring
    _ ≤ C.M := Nat.pow_le_pow_right C.L_pos
      ((Nat.add_le_add_right hMc 2).trans C.eM₂_add_two_le)
  have hdepth : minimalDepth C.toScales P.eMc P.M₁ n + C.L ^ n ≤ C.M * C.L ^ n := by
    have hpos := pow_pos C.L_pos P.eMc
    refine (Nat.add_le_add_right (minimalDepth_le_twenty_mul hM₁ n) _).trans ?_
    rw [← Nat.succ_mul]
    exact Nat.mul_le_mul_right _ (by omega)
  exact subset_minimalSeq_Ω_of_distGE le_rfl
    ((h.mono hdepth Subset.rfl Subset.rfl).siteNbhd.symm)

/-- **The neighbours of the box in `T^{(n)}` lie in `Ω_n`** (Core `def:minimal-sequence`): the
margin between `Λ` and `Zᶜ` is `M a_n` (`CubeTestParams.siteNbhd_subset_freeSeq_Ω_of_distGE`). -/
theorem CubeSystem.IsFreeDataRegion.siteNbhd_subset_freeSeq_Ω
    {C : CubeSystem} {hn : n ≤ C.k} {Z Λ : Finset (Site C.size)}
    (h : C.IsFreeDataRegion n hn Z Λ) (P : CubeTestParams C G)
    (hL : 28 ≤ C.L) (hMc : P.eMc ≤ C.eM₂) (hM₁ : P.M₁ ≤ C.L ^ P.eMc) :
    siteNbhd Λ (C.L ^ n) ⊆ (P.freeSeq n hn Z).Ω n :=
  P.siteNbhd_subset_freeSeq_Ω_of_distGE h.distGE hL hMc hM₁

/-- **The bonds of the plaquettes incident to the box are in layer `n`** (Core
`lem:free-hessian`, `def:minimal-sequence`), by `siteNbhd_subset_freeSeq_Ω`. -/
theorem CubeSystem.IsFreeDataRegion.bondsIn_siteNbhd_subset_layerBonds
    {C : CubeSystem} {hn : n ≤ C.k} {Z Λ : Finset (Site C.size)}
    (h : C.IsFreeDataRegion n hn Z Λ) (P : CubeTestParams C G)
    (hL : 28 ≤ C.L) (hMc : P.eMc ≤ C.eM₂) (hM₁ : P.M₁ ≤ C.L ^ P.eMc) :
    bondsIn (siteNbhd ((C.cells n hn).pointsIn Λ) 1) ⊆ (P.freeSeq n hn Z).layerBonds n hn := by
  intro b hb
  obtain ⟨y, hy, hby⟩ := mem_siteNbhd.mp (mem_bondsIn.mp hb).1
  refine ((P.freeSeq n hn Z).mem_layerBonds).mpr
    ⟨Or.inl (h.siteNbhd_subset_freeSeq_Ω P hL hMc hM₁ ?_), ?_, ?_⟩
  · refine mem_siteNbhd.mpr ⟨_, CubeGrid.mem_pointsIn.mp hy, ?_⟩
    exact (Scales.dinf_centre_cells hn b.2 y).le.trans
      (mul_le_of_le_one_right (Nat.zero_le _) hby)
  · simp
  · simp

namespace Scales

variable {S : Scales} {hn : n ≤ S.k} {Λ : Finset (Site S.size)}
  {E : Type*} [NormedAddCommGroup E]

/-- **Local comparison of the curvature energies** (Core `lem:free-hessian`). A variation
`B` supported on bonds meeting `Λ` has energy at most that of any field `A` agreeing
with it on the bonds of the one-step neighbourhood. -/
theorem curvatureEnergy_le_of_eqOn {B A : Fin 4 × Site (S.cellNum n) → E}
    (hs : ∀ b, B b ≠ 0 → b ∈ S.bondsMeeting n hn Λ)
    (heq : ∀ b ∈ bondsIn (siteNbhd ((S.cells n hn).pointsIn Λ) 1), A b = B b) :
    curvatureEnergy B ≤ curvatureEnergy A := by
  let X : Finset (Site (S.cellNum n)) := (S.cells n hn).pointsIn Λ
  rw [← curvatureEnergyOn_univ B, ← curvatureEnergyOn_univ A]
  refine sum_le_sum fun ⟨x, μ, ν⟩ hp ↦ ?_
  have hlt : μ < ν := (mem_filter.mp hp).2.1
  simp only [bondCurvature_eq_circG]
  by_cases h : ∃ y ∈ X, y ∈ plaqCorners x μ ν
  · obtain ⟨y, hy, hp⟩ := h
    have he : EqOnBondsIn (siteNbhd X 1) (Function.curry A) (Function.curry B) := heq
    rw [he.circG_eq (x := x) (μ := μ) (ν := ν) fun z hz ↦ mem_siteNbhd.mpr
      ⟨y, hy, dinf_le_iff.mpr <| Cubes.near_iff.mp <| DomainSeq.touch_of_mem_plaqCornerSites
        (hj := hn) hlt.ne (DomainSeq.centre_mem_plaqCornerSites_of_mem hn hz)
          (DomainSeq.centre_mem_plaqCornerSites_of_mem hn hp)⟩]
  · have hz (b : Fin 4 × Site (S.cellNum n)) (hb : b ∈ bondsIn (plaqCorners x μ ν)) :
        B b = 0 := by
      by_contra hne
      rcases mem_bondsMeeting.mp (hs b hne) with h₁ | h₂
      · exact h ⟨_, CubeGrid.mem_pointsIn.mpr h₁, (mem_bondsIn.mp hb).1⟩
      · exact h ⟨_, CubeGrid.mem_pointsIn.mpr h₂, (mem_bondsIn.mp hb).2⟩
    have he : EqOnBondsIn (plaqCorners x μ ν) (Function.curry B) 0 := hz
    rw [he.circG_eq Subset.rfl]
    simp [circG]

end Scales

open Lattices SequenceIndex BlockFormDirichlet WalkLocal

variable [NeZero N] {hG : G.LieInput}

/-- **Plaquette lower bound for the real part at the identity** (Core
`lem:free-hessian`). For a positive layer of any sequence, it suffices that the bonds
of the one-step neighbourhood be bonds of this layer.
Width retains every positive layer in the Dirichlet problem. -/
theorem DomainSeq.curvatureEnergy_le_dataActionBracket
    {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R] (D : DomainSeq S e he R)
    {hn : n ≤ S.k} {Λ : Finset (Site S.size)} (h1 : 1 ≤ n) (hRM : 2 * S.L ≤ R * S.L ^ e)
    (hnear : bondsIn (siteNbhd ((S.cells n hn).pointsIn Λ) 1) ⊆ D.layerBonds n hn)
    {ΩD : Set (Tor (ellT S.L S.mT))} (hw : D.toSeqDom.IsWide ΩD)
    (hT : TrivLandau hG D.toSeqDom ΩD) {δ : Fin 4 × Site (S.cellNum n) → LieSpace hG}
    (hs : ∀ b, δ b ≠ 0 → b ∈ S.bondsMeeting n hn Λ) :
    curvatureEnergy δ ≤ (D.dataActionBracket hG ΩD oneC 0 n δ).re := by
  have hr (c : LBond D.toSeqDom) (hc : c.scale = n) :
      c ∈ retainedLayerBonds D.toSeqDom ΩD :=
    retained_of_scale_pos D.toSeqDom ΩD hRM
      (retained_nested_wide_margin (S := D.toSeqDom) ΩD hw) c (hc.symm ▸ h1)
  obtain ⟨A, hA, henergy⟩ := D.exists_levelAverage_eq_of_trivLandau hG hn hT δ
    (fun c hc ↦ D.layerConstraint_eq_zero hG δ fun h ↦ hc (hr c h))
  refine (Scales.curvatureEnergy_le_of_eqOn hs fun b hb ↦ hA b (hnear hb) (hr _ rfl)).trans ?_
  rw [curvatureEnergy_eq_sum_lt]
  exact (Scales.sum_norm_bondCurvature_levelAverage_sq_le_pair2 hG S
    (hn.trans (Nat.le_add_left _ _)) A).trans henergy

namespace CubeSystem.IsFreeDataRegion

variable {C : CubeSystem} {hn : n ≤ C.k} {Z Λ : Finset (Site C.size)}
  {ΩD : Set (Tor (ellT C.L C.mT))}

/-- **The curvature energy bounds the bracket at a pure gauge** (Core `lem:free-hessian`, the pure
gauge). At `(1^u, 0)` the real part of the bracket is at least `‖dδ'‖₂²` for the rotation
`δ' = Ad_u⁻¹ δ`, read at the first ends of the bonds. The rotation keeps the norm on every bond,
so that `δ'` vanishes where `δ` does and an inequality between a field and its circulations in
any gauge of the box applies to it: `lem:box-gauges`(iii) in `lem:free-hessian`, and the
crossing version of `lem:axial-poincare` in `prop:box-denominator`. -/
theorem exists_curvatureEnergy_le_dataActionBracket [CompactSpace G.carrier]
    [ConnectedSpace G.carrier]
    (h : C.IsFreeDataRegion n hn Z Λ) (P : CubeTestParams C G)
    (hL : 28 ≤ C.L) (hMc : P.eMc ≤ C.eM₂) (hM₁ : P.M₁ ≤ C.L ^ P.eMc)
    (hRM : 2 * C.L ≤ 27 * C.L ^ P.eMc) (h1 : 1 ≤ n)
    (hw : (P.freeSeq n hn Z).toSeqDom.IsWide ΩD)
    (hT : TrivLandau P.hG (P.freeSeq n hn Z).toSeqDom ΩD)
    {u : Site (SequenceAverages.N0 (P.freeSeq n hn Z).toSeqDom) → (Matrix (Fin N) (Fin N) ℂ)ˣ}
    (hu : ∀ x, u x ∈ G.carrier)
    {δ : Fin 4 × Site (C.cellNum n) → LieSpace P.hG}
    (hs : ∀ b, δ b ≠ 0 → b ∈ C.bondsMeeting n hn Λ) :
    ∃ δ' : Fin 4 × Site (C.cellNum n) → LieSpace P.hG, (∀ b, ‖δ' b‖ = ‖δ b‖) ∧
      curvatureEnergy δ' ≤
        ((P.freeSeq n hn Z).dataActionBracket P.hG ΩD (oneC.gauge u) 0 n δ).re := by
  let D := P.freeSeq n hn Z
  have hm : 2 ≤ C.mT := by have := C.eM_le_mT; have := C.eM₂_add_two_le; omega
  let w (b : Fin 4 × Site (C.cellNum n)) := LieSpace.adIsometry P.hG
    (hu ((C.levelEmbedding n (hn.trans (Nat.le_add_left _ _)) b.2).cast D.size_eq_N0))
  let δ' (b) := (w b).symm (δ b)
  have hs' (b) (hb : δ' b ≠ 0) := hs b fun h0 ↦ hb (by simp [δ', h0])
  have hrot := D.dataActionBracket_gauge_oneC (ΩD := ΩD) P.hG hm hn hu δ'
  have hinv : (fun b ↦ w b (δ' b)) = δ := funext fun b ↦ (w b).apply_symm_apply _
  change D.dataActionBracket P.hG ΩD (oneC.gauge u) 0 n (fun b ↦ w b (δ' b)) = _ at hrot
  rw [hinv] at hrot
  refine ⟨δ', fun b ↦ (w b).symm.norm_map _, ?_⟩
  rw [hrot]
  exact D.curvatureEnergy_le_dataActionBracket h1 hRM
    (h.bondsIn_siteNbhd_subset_layerBonds P hL hMc hM₁) hw hT hs'

/-- **The pure gauge bound for the real part** (Core `lem:free-hessian`).
The hypotheses on the Dirichlet operators are the width of the inner domain and the conclusion
`TrivLandau` of `thm:landau-operators` at the trivial pair. The gauge is arbitrary.
The norm is the unweighted sum on the bonds, with `δ` extended by zero. -/
theorem free_hessian_pure_gauge [CompactSpace G.carrier] [ConnectedSpace G.carrier]
    (h : C.IsFreeDataRegion n hn Z Λ) (P : CubeTestParams C G)
    (hL : 28 ≤ C.L) (hMc : P.eMc ≤ C.eM₂) (hM₁ : P.M₁ ≤ C.L ^ P.eMc)
    (hRM : 2 * C.L ≤ 27 * C.L ^ P.eMc) (h1 : 1 ≤ n)
    (hw : (P.freeSeq n hn Z).toSeqDom.IsWide ΩD)
    (hT : TrivLandau P.hG (P.freeSeq n hn Z).toSeqDom ΩD)
    {u : Site (SequenceAverages.N0 (P.freeSeq n hn Z).toSeqDom) → (Matrix (Fin N) (Fin N) ℂ)ˣ}
    (hu : ∀ x, u x ∈ G.carrier)
    {δ : Fin 4 × Site (C.cellNum n) → LieSpace P.hG}
    (hs : ∀ b, δ b ≠ 0 → b ∈ C.bondsMeeting n hn Λ)
    (hg : ∀ b ∈ C.entryBonds n hn Λ, δ b = 0) :
    (4 * (100 * (C.M : ℝ)) ^ 4)⁻¹ * ∑ b, ‖δ b‖ ^ 2 ≤
      ((P.freeSeq n hn Z).dataActionBracket P.hG ΩD (oneC.gauge u) 0 n δ).re := by
  obtain ⟨δ', hδ, hle⟩ :=
    h.exists_curvatureEnergy_le_dataActionBracket P hL hMc hM₁ hRM h1 hw hT hu hs
  have hz (b) : δ' b = 0 ↔ δ b = 0 := by rw [← norm_eq_zero, hδ, norm_eq_zero]
  obtain ⟨x₀, v, hv, hvM, hbox⟩ := h.exists_pointsIn_eq_box_le
  have hM : 0 < C.M := pow_pos C.L_pos _
  have hp := C.toScales.entry_poincare_of_pointsIn_eq_box hbox
    (hv 0) (hv 1) (hvM 0) (hvM 1) (by omega) (fun b hb ↦ hs b (mt (hz b).mpr hb))
    fun b hb ↦ (hz b).mpr (hg b hb)
  simp only [hδ, Nat.cast_mul, Nat.cast_ofNat] at hp
  rw [inv_mul_le_iff₀ (by positivity)]
  exact hp.trans (mul_le_mul_of_nonneg_left hle (by positivity))

open RetainedVariational in
/-- **The real part at a pure gauge on the inner domain of `Z`** (Core `lem:free-hessian`).
The inner domain of `def:support` is formed at any block size `L^m` at which the numbers of
`thm:landau-operators` are available, with the setback `R₁`. The collar `R₂` at this block
size gives its width. For the numbers of `thm:minimiser` these are lower bounds for `M_c`,
as in `eq:layer-condition`. -/
theorem free_hessian_pure_gauge_inner [CompactSpace G.carrier] [ConnectedSpace G.carrier]
    (h : C.IsFreeDataRegion n hn Z Λ) (P : CubeTestParams C G)
    {M₀ R₀ : ℕ} {ϱb ā₀ cPair c₄ cRS cDiv : ℝ} (hL : 28 ≤ C.L)
    (hT : RetainedLandauOperatorsLargeTorusTheorem P.hG C.L M₀ R₀ ϱb ā₀ cPair c₄ cRS cDiv)
    (hMc : P.eMc ≤ C.eM₂) (hP : 0 < P.M₁) (hM₁ : P.M₁ ≤ C.L ^ P.eMc)
    (hRM : 2 * C.L ≤ 27 * C.L ^ P.eMc) (h1 : 1 ≤ n) {m R₁ R₂ : ℕ} (hm : 1 ≤ m)
    (hM : M₀ ≤ C.L ^ m) (hR : 27 + 5 * R₁ ≤ R₂ * C.L)
    (hcol : (R₂ + 1) * C.L ^ m ≤ C.L ^ P.eMc) (hR₀ : R₀ * C.L ^ m ≤ 27 * C.L ^ P.eMc)
    (hϱ : ϱb ≤ ((27 * C.L ^ P.eMc : ℕ) : ℝ)) (h10 : 10 * C.L ^ m < C.L ^ C.mT)
    {u : Site (SequenceAverages.N0 (P.freeSeq n hn Z).toSeqDom) → (Matrix (Fin N) (Fin N) ℂ)ˣ}
    (hu : ∀ x, u x ∈ G.carrier)
    {δ : Fin 4 × Site (C.cellNum n) → LieSpace P.hG}
    (hs : ∀ b, δ b ≠ 0 → b ∈ C.bondsMeeting n hn Λ)
    (hg : ∀ b ∈ C.entryBonds n hn Λ, δ b = 0) :
    (4 * (100 * (C.M : ℝ)) ^ 4)⁻¹ * ∑ b, ‖δ b‖ ^ 2 ≤
      ((P.freeSeq n hn Z).dataActionBracket P.hG
        (retainedSupportInner (P.freeSeq n hn Z).toSeqDom m R₁ (C.toScales.toTorus Z))
        (oneC.gauge u) 0 n δ).re := by
  have hZ := h.isUnion.of_dvd (C.pi_side_dvd_r hn)
  exact h.free_hessian_pure_gauge P hL hMc hM₁ hRM h1
    (P.isWide_retainedSupportInner_freeSeq hm hR hP hcol hMc hZ)
    (P.trivLandau_retainedSupportInner_freeSeq hT hm hM hR hP hcol hMc hR₀ hϱ h10 hZ) hu hs hg

end CubeSystem.IsFreeDataRegion

end CoreLean.WilsonLoop
