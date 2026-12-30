module

public import CoreLean.RetainedCriticalSupportedUniform
public import CoreLean.WilsonLoop.Core.ExpansionFamily
public import CoreLean.WilsonLoop.Core.SupportInnerDomain

/-!
# The background field of a support through a smaller domain

Let `Ω ⊆ W` be two wide Dirichlet domains.  For rows which vanish off the layer bonds of `Ω`, the
background field `𝓗(𝔟)` formed with the operators of `W` is the critical solution formed with those
of `Ω` (Core, `lem:nested-dirichlet`, for the function `𝓗` of `thm:background-field`(ii)).  The
fields with parameters of the chain are formed with a small domain around `Ω₁`, and the identities
of the chain with the support; this statement compares them at the parameters `(1, …, 1)`.

The proof does not compare the operators.  At real rows the field of `W` is a Landau critical field
of `Ω` (`landauCriticalFieldOn_add_exterior_iff`, where the exterior form is zero), and every small
one is the critical solution; at complex rows both are holomorphic.

## Main statements

* `CoreLean.RetainedVariational.IsLandauFamilyOn.eqOn_retainedCriticalSolution`: a Landau family of
  `W` is the critical solution of `Ω` at the rows of the complex polydisc which vanish off `Ω`.

## References

* Core, `lem:nested-dirichlet`, `lem:support-moved-minimiser`, `thm:background-field`(ii),
  `thm:critical`(ii), (iii).
-/

@[expose] public section

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.RetainedVariational

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators RetainedGauge WalkLocal
  BlockFormDirichlet BlockFormDirichlet.LayerBump SFBounds PairConcrete

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {S : SeqDom} {hG : G.LieInput}
  {W Ω : Set (Tor (ellT S.L S.mT))} {U : Config N (SequenceAverages.N0 S)}
  {A : Form1 N (SequenceAverages.N0 S)} {V₀ : LBond S → (Matrix (Fin N) (Fin N) ℂ)ˣ}
  {B : LBond S → Matrix (Fin N) (Fin N) ℂ} {r B₆ : ℝ}
  {φ : (LBond S → Matrix (Fin N) (Fin N) ℂ) → Form1 N (SequenceAverages.N0 S)}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "logM" => fun W : Matˣ ↦ LogM (W : Mat)

omit [NeZero N] in
/-- The exterior form of rows which vanish off the inner domain is zero. -/
theorem retainedSupportExteriorForm_eq_zero_of_rows (hΩ : S.IsWide Ω)
    (h : ∀ c ∉ retainedLayerBonds S Ω, B c = 0) :
    retainedSupportExteriorForm (S.ef ⁻¹' W) Ω hΩ B = 0 := by
  funext i x
  by_cases hx : x ∈ bondsOf (S.ef ⁻¹' W) i ∧ x ∉ bondsOf (S.ef ⁻¹' Ω) i
  · refine (dite_eq_left hx).trans ?_
    rw [h _ fun hc ↦ hx.2 ?_, smul_zero]
    · rfl
    · have hc' := (mem_retainedLayerBonds_iff_of_scale_eq_zero rfl).1 hc
      rwa [show initialFine S (supportZeroBond S i x
        (continuation_exterior_off_active Ω hΩ i x hx.2)) = x from crd_zero_emb S x] at hc'
  · exact dite_eq_right hx

omit [NeZero N] in
/-- The exterior rows of rows which vanish off the inner domain are zero. -/
theorem retainedSupportExteriorData_eq_zero_of_rows {W' : Set (Site (SequenceAverages.N0 S))}
    (h : ∀ c ∉ retainedLayerBonds S Ω, B c = 0) : retainedSupportExteriorData W' Ω B = 0 := by
  classical
  funext c
  by_cases hc : c ∈ retainedLayerBonds S (S.ef '' W') \ retainedLayerBonds S Ω
  · exact (ite_eq_left hc).trans (h c hc.2)
  · exact ite_eq_right hc

/-- **The Landau critical fields of two nested domains** for rows which vanish off the inner one
(Core, `lem:support-moved-minimiser`): a field of `W` is one of `Ω`. -/
theorem LandauCriticalFieldOn.of_superset (h : LandauCriticalFieldOn S hG W V₀ U B A)
    (hΩ : S.IsWide Ω) (hΩW : Ω ⊆ W) (hm : 2 ≤ S.mM) (hRM : 2 * S.L ≤ S.R * S.L ^ S.mM)
    (hR : RsD S hG (fun _ ↦ True) logM U 1 (S.ef ⁻¹' Ω) =
      RsD S hG (fun _ ↦ True) logM U 1 (S.ef ⁻¹' W))
    (hBl : ∀ c, B c ∈ G.lie) (hB : ‖B‖ < Real.log 2)
    (h0 : ∀ c ∉ retainedLayerBonds S Ω, B c = 0) : LandauCriticalFieldOn S hG Ω V₀ U B A := by
  have hE := retainedSupportExteriorForm_eq_zero_of_rows (W := W) hΩ h0
  have h' := landauCriticalFieldOn_add_exterior_iff (V₀ := V₀) (H := A) hΩ hΩW hm hRM hR
    (by rw [hE]; exact InLandauGauge.zero) hBl hB
  rw [hE, add_zero, retainedSupportExteriorData_eq_zero_of_rows h0, sub_zero] at h'
  exact h'.1 h

/-- **The background field of a support is the critical solution of a smaller domain** (Core,
`lem:nested-dirichlet` for the function `𝓗` of `thm:background-field`(ii), `thm:critical`(ii),
(iii)): let `φ` be a Landau family of `W` on the polydisc `‖B‖_∞ ≤ r`, and `d` a critical solution
with the wide domain `Ω ⊆ W` with the facts of `thm:critical`, at a configuration `U'` which agrees
with the base `U` near `Ω` (such as its continuation by `1`, `retainedBaseGaugeExtension`), and
let `V₀'` be data which agree with `V₀` on the layer bonds of `Ω` (such as the averages of `U'`).
If `r` is small in comparison with the radii of `d` and of the constraint, then `φ(B)` is the
solution at the constraint `𝔟_B` for `V₀'`, at every row `B` of the complex polydisc which vanishes
off the layer bonds of `Ω`. -/
theorem IsLandauFamilyOn.eqOn_retainedCriticalSolution
    {U' : Config N (SequenceAverages.N0 S)} {V₀' : LBond S → Matˣ} {α₀ a₄ B_H C₆ a₅ B₅ r₀ Ccf : ℝ}
    {d : RetainedCriticalSolutionData hG U' α₀ a₄ B_H C₆ Ω}
    (hφ : IsLandauFamilyOn S hG W V₀ U r B₆ φ) (hd : RetainedCriticalSupportedFacts d a₅ B₅)
    (hΩ : S.IsWide Ω) (hΩW : Ω ⊆ W) (hm : 2 ≤ S.mM) (hRM : 2 * S.L ≤ S.R * S.L ^ S.mM)
    (hR : RsD S hG (fun _ ↦ True) logM U 1 (S.ef ⁻¹' Ω) =
      RsD S hG (fun _ ↦ True) logM U 1 (S.ef ⁻¹' W))
    (hU : ∀ i x, x ∈ nearD S (S.ef ⁻¹' Ω) → U i x = U' i x)
    (hV : ∀ c ∈ retainedLayerBonds S Ω, V₀ c = V₀' c)
    (hC : RetainedBackgroundConstraintAt V₀' r₀ Ccf)
    (hData : ∀ B : LBond S → Mat, ‖B‖ < r₀ → (∀ c, B c ∈ G.lie) →
      ∀ c, retainedBackgroundConstraint V₀' B c ∈ G.lie)
    (hCcf : 0 ≤ Ccf) (hB₆ : 0 ≤ B₆) (hBH : 0 ≤ B_H) (hr : r < Real.log 2) (hr₀ : r < r₀)
    (hr₄ : B_H * (Ccf * r) ≤ a₄) (hr₅ : B₆ * r ≤ a₅) :
    EqOn φ (fun B ↦ retainedCriticalSolution d fun c ↦ retainedBackgroundConstraint V₀' B c.val)
      (rowPolydiscC G (LBond S) r ∩ {B | ∀ c ∉ retainedLayerBonds S Ω, B c = 0}) := by
  classical
  -- the rows without those off `Ω`
  let cut : (LBond S → Mat) →L[ℂ] (LBond S → Mat) := ContinuousLinearMap.pi fun c ↦
    if c ∈ retainedLayerBonds S Ω then ContinuousLinearMap.proj c else 0
  have hin {B : LBond S → Mat} {c} (hc : c ∈ retainedLayerBonds S Ω) : cut B c = B c := by
    simp only [cut, ContinuousLinearMap.pi_apply, ite_eq_left hc, ContinuousLinearMap.proj_apply]
  have hout {B : LBond S → Mat} {c} (hc : c ∉ retainedLayerBonds S Ω) : cut B c = 0 := by
    simp only [cut, ContinuousLinearMap.pi_apply, ite_eq_right hc, _root_.zero_apply]
  have hnorm (B : LBond S → Mat) : ‖cut B‖ ≤ ‖B‖ :=
    (pi_norm_le_iff_of_nonneg (norm_nonneg B)).2 fun c ↦ by
      by_cases hc : c ∈ retainedLayerBonds S Ω
      · rw [hin hc]; exact norm_le_pi_norm B c
      · rw [hout hc, norm_zero]; exact norm_nonneg B
  have hcC {B : LBond S → Mat} (hB : B ∈ rowPolydiscC G (LBond S) r) :
      cut B ∈ rowPolydiscC G (LBond S) r := ⟨fun c ↦ by
    by_cases hc : c ∈ retainedLayerBonds S Ω
    · rw [hin hc]; exact hB.1 c
    · rw [hout hc]; exact (G.lieCSubmodule hG).zero_mem, (hnorm B).trans hB.2⟩
  have hcR {B : LBond S → Mat} (hB : B ∈ rowPolydisc G (LBond S) r) :
      cut B ∈ rowPolydisc G (LBond S) r := ⟨fun c ↦ by
    by_cases hc : c ∈ retainedLayerBonds S Ω
    · rw [hin hc]; exact hB.1 c
    · rw [hout hc]; exact G.zero_mem_lie, (hnorm B).trans hB.2⟩
  let b : (LBond S → Mat) → (retainedLayerBonds S Ω → Mat) :=
    fun B c ↦ retainedBackgroundConstraint V₀' B c.val
  -- both sides are holomorphic at the cut rows
  have hf : AnalyticOnNhd ℂ (φ ∘ cut) (rowPolydiscC G (LBond S) r) :=
    hφ.analyticOnNhd.comp (cut.analyticOnNhd _) fun _ ↦ hcC
  have hg : AnalyticOnNhd ℂ (fun B ↦ retainedCriticalSolution d (b (cut B)))
      (rowPolydiscC G (LBond S) r) := fun B hB ↦ by
    have hB' := hcC hB
    have hba : AnalyticAt ℂ b (cut B) := analyticAt_pi_iff.2 fun c ↦
      analyticAt_pi_iff.1 (hC.2.1 _ (hB'.2.trans hr₀.le)).2.1 c.val
    have hs := (hd.sol (b (cut B)) (fun c ↦
        retainedBackgroundConstraint_mem_lieC hC hData hG hr₀ hB' c.val) (by
      rw [hd.lift]
      refine (mul_le_mul_of_nonneg_left ?_ hBH).trans hr₄
      refine Real.sSup_le ?_ (mul_nonneg hCcf ((norm_nonneg _).trans hB'.2))
      rintro z ⟨c, rfl⟩
      simpa [retainedAverageLayerWeight] using
        ((hC.2.1 _ (hB'.2.trans hr₀.le)).2.2 c.val).trans (mul_le_mul_of_nonneg_left hB'.2 hCcf))).1
    exact (hs.comp hba).comp (cut.analyticAt B)
  -- at the real rows the field of `W` is the solution of `Ω`
  have he : EqOn (φ ∘ cut) (fun B ↦ retainedCriticalSolution d (b (cut B)))
      (rowPolydisc G (LBond S) r) := fun B hB ↦ by
    have hB' := hcR hB
    have hA := (hφ.real _ hB').of_superset hΩ hΩW hm hRM hR hB'.1 (hB'.2.trans_lt hr)
      fun _ ↦ hout
    refine (hA.congr_base hΩ hm hRM hU hV).eq_retainedSupportedComparisonSolution
      hd.conf ?_
    refine (landauFieldNorm_congr_of_nearD hU hA.piF1_eq _).symm.trans_le ?_
    exact (landauFieldNorm_le_backgroundFieldNorm U _).trans
      ((hφ.complex _ (rowPolydisc_subset_rowPolydiscC hB')).backgroundFieldNorm_le.trans
        ((mul_le_mul_of_nonneg_left hB'.2 hB₆).trans hr₅))
  rintro B ⟨hB, h0⟩
  have hcut : cut B = B := funext fun c ↦ by
    by_cases hc : c ∈ retainedLayerBonds S Ω
    · exact hin hc
    · rw [hout hc, h0 c hc]
  have h := eqOn_rowPolydiscC_of_eqOn_rowPolydisc hG hf hg he hB
  simpa only [Function.comp_apply, hcut] using h

end CoreLean.RetainedVariational

end
