module

public import CoreLean.SRSum
public import CoreLean.SRWeight
public import CoreLean.SRForm

@[expose] public section

/-! # `lem:square-root-walks`: the integrated families on an eigenvector

* `resolvent_eigen`: if `Av = tv`, `t ≠ 0`, `1_Sv = v`, and `Inv(Aμ) = 1_Sμ` for `μ = t^{-1}v`, then `Inv v = t^{-1}v`;
* `eigen_part`: if `Σ_j𝒦(x)_j v = g(x)v` for `x ∈ (0, a]`, the terms integrated against `π^{-1}x^{-1/2}` sum at `v` to
  `(∫_{(0, a]}π^{-1}x^{-1/2}g(x) dx)v` (termwise integration, `hasSum_integral_of_summable_bound`, with the bound
  `‖𝒦(x)_j‖ ≤ Mb_j` of `dataKind_norm_le`, the numbers `b_j` being independent of `x`).
-/

open scoped Matrix.Norms.L2Operator
open MeasureTheory Set Filter Topology

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkLocal SFBounds BlockFormDirichlet WalkBridge PartitionUnity

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

variable {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}
  {ΩD : Set (Tor (ellT S.L S.mT))} {hD : GridDirichlet S hM hR ΩD} [Fact (S.IsWide ΩD)] {RW : ℕ}
  {𝔔 : DomFamily (S := S) (hM := hM) (hR := hR) (N := N)}

local notation "E" => (LBond S → Mat)

omit [NeZero N] in
/-- **The inverse on an eigenvector.** -/
lemma resolvent_eigen {Inv A R : E →L[ℂ] E} {v : E} {t : ℝ} (ht : t ≠ 0) (hAv : A v = (t : ℂ) • v)
    (hRv : R v = v) (hInv : Inv (A (((1 / t : ℝ) : ℂ) • v)) = R (((1 / t : ℝ) : ℂ) • v)) :
    Inv v = ((1 / t : ℝ) : ℂ) • v := by
  have h : A (((1 / t : ℝ) : ℂ) • v) = v := by
    rw [map_smul, hAv, smul_smul, ← Complex.ofReal_mul, one_div_mul_cancel ht, Complex.ofReal_one, one_smul]
  rw [h, map_smul, hRv] at hInv
  exact hInv

/-- **The integrated family on an eigenvector** (see the module documentation). -/
lemma eigen_part (hRM : S.L ≤ S.R * S.L ^ S.mM) {a B δ : ℝ} (ha : 0 ≤ a) (hδ : 0 ≤ δ) {J : Type}
    {ω : J → RWalk hD RW} {b : J → ℝ} {K : ℝ → J → Quad S N → E →L[ℂ] E}
    (hK : ∀ x ∈ Icc (0 : ℝ) a, IsWalkFamily G (dataKind S) (dataKind S) 𝔔 B 0 δ ω b (K x))
    (hc : ∀ j Φ, ContinuousOn (fun x => K x j Φ) (Icc 0 a)) {Φ : Quad S N}
    (hΦ : Admissible hD RW 𝔔 Set.univ Φ) {v : E} {g : ℝ → ℝ}
    (hexp : ∀ x ∈ Ioc (0 : ℝ) a, HasSum (fun j => K x j Φ v) (((g x : ℝ) : ℂ) • v)) :
    HasSum (fun j => (∫ x in Ioc 0 a, ((sqWeight x : ℝ) : ℂ) • K x j Φ) v)
      (((∫ x in Ioc 0 a, sqWeight x * g x : ℝ) : ℂ) • v) := by
  obtain ⟨M, hM0, hMb⟩ := dataKind_norm_le (G := G) (𝔔 := 𝔔) (ω := ω) hRM 0
  have hbd : ∀ x ∈ Icc (0 : ℝ) a, ∀ j, ‖K x j Φ‖ ≤ M * b j := fun x hx j =>
    hMb (hK x hx) hδ j Φ (hΦ.mono (Set.subset_univ _))
  have ha0 : (0 : ℝ) ∈ Icc (0 : ℝ) a := ⟨le_rfl, ha⟩
  have hw := integrableOn_sqWeight ha
  have hcw : ContinuousOn (fun x => ((sqWeight x : ℝ) : ℂ)) (Ioc 0 a) :=
    Complex.continuous_ofReal.comp_continuousOn
      (continuousOn_sqWeight.mono fun x (hx : x ∈ Ioc (0 : ℝ) a) => hx.1)
  have hmeasK : ∀ j, AEStronglyMeasurable (fun x => ((sqWeight x : ℝ) : ℂ) • K x j Φ)
      (volume.restrict (Ioc (0 : ℝ) a)) := fun j =>
    (hcw.smul ((hc j Φ).mono Ioc_subset_Icc_self)).aestronglyMeasurable measurableSet_Ioc
  have hint : ∀ j, Integrable (fun x => ((sqWeight x : ℝ) : ℂ) • K x j Φ) (volume.restrict (Ioc (0 : ℝ) a)) :=
    fun j => (hw.mul_const (M * b j)).mono' (hmeasK j) (by
      filter_upwards [ae_restrict_mem (s := Ioc (0 : ℝ) a) measurableSet_Ioc] with x hx
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (sqWeight_nonneg hx.1.le)]
      exact mul_le_mul_of_nonneg_left (hbd x (Ioc_subset_Icc_self hx) j) (sqWeight_nonneg hx.1.le))
  have happly : ∀ j, (∫ x in Ioc 0 a, ((sqWeight x : ℝ) : ℂ) • K x j Φ) v =
      ∫ x in Ioc 0 a, ((sqWeight x : ℝ) : ℂ) • K x j Φ v := fun j =>
    ContinuousLinearMap.integral_apply (hint j) v
  simp_rw [happly]
  have hT : (fun x => ((sqWeight x : ℝ) : ℂ) • (((g x : ℝ) : ℂ) • v)) =
      fun x => ((sqWeight x * g x : ℝ) : ℂ) • v := funext fun x => by
    rw [smul_smul, ← Complex.ofReal_mul]
  have hval : ∫ x in Ioc 0 a, ((sqWeight x : ℝ) : ℂ) • (((g x : ℝ) : ℂ) • v) =
      ((∫ x in Ioc 0 a, sqWeight x * g x : ℝ) : ℂ) • v := by
    rw [hT, integral_smul_const, integral_complex_ofReal]
  rw [← hval]
  refine SRSum.hasSum_integral_of_summable_bound (b := fun j => M * b j * ‖v‖) (w := sqWeight)
    (((summable_numbers (hK 0 ha0)).mul_left M).mul_right ‖v‖) hw
    (fun j => ((hcw.smul ((hc j Φ).mono Ioc_subset_Icc_self)).clm_apply continuousOn_const).aestronglyMeasurable
      measurableSet_Ioc) ?_ ?_
  · filter_upwards [ae_restrict_mem (s := Ioc (0 : ℝ) a) measurableSet_Ioc] with x hx j
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (sqWeight_nonneg hx.1.le)]
    refine mul_le_mul_of_nonneg_left ?_ (sqWeight_nonneg hx.1.le)
    exact ((K x j Φ).le_opNorm v).trans
      (mul_le_mul_of_nonneg_right (hbd x (Ioc_subset_Icc_self hx) j) (norm_nonneg v))
  · filter_upwards [ae_restrict_mem (s := Ioc (0 : ℝ) a) measurableSet_Ioc] with x hx
    exact (hexp x hx).const_smul (((sqWeight x : ℝ) : ℂ))

end WalkFamilies
end CoreLean

end
