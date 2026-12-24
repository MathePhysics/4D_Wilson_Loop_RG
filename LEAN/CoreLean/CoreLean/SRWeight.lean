module

public import CoreLean.SRInt
public import CoreLean.SRFam
public import CoreLean.SRLarge
public import CoreLean.SRSum

@[expose] public section

/-! # `lem:square-root-walks`: the families integrated against `π^{-1}x^{-1/2}`

* `weighted_family`: a family `𝒦(x)` with `(B, 0, δ)` for `x ∈ [0, a]`, continuous in `x`, integrated against
  `π^{-1}x^{-1/2}` over `(0, a]`, is a family with `((2/π)a^{1/2}B, 0, δ)` with the same walks
  (`isWalkFamily_integral`; `∫_0^a π^{-1}x^{-1/2} dx = (2/π)a^{1/2}`);
* `isWalkFamily_restr`: `1_S𝒦_ι1_S` is a family with the same walks, numbers and constants;
* `summable_numbers`, `expansion_tsum`: the numbers of a family are summable (`sum_b_le`), and at an admissible
  quadruple the terms are summable in operator norm, so that the family is an expansion of its sum.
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
  {hD : GridDirichlet S hM hR (Set.univ : Set (Tor (ellT S.L S.mT)))} {RW : ℕ}
  {𝔔 : DomFamily (S := S) (hM := hM) (hR := hR) (N := N)}

local notation "E" => (LBond S → Mat)

/-- The weight `π^{-1}x^{-1/2}`. -/
def sqWeight (x : ℝ) : ℝ := Real.pi⁻¹ * x ^ (-(1 / 2 : ℝ))

lemma sqWeight_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ sqWeight x := by
  unfold sqWeight
  have := Real.rpow_nonneg hx (-(1 / 2 : ℝ))
  positivity

lemma integrableOn_sqWeight {a : ℝ} (ha : 0 ≤ a) : IntegrableOn sqWeight (Ioc 0 a) := by
  have h := (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := a) (r := -(1 / 2 : ℝ)) (by norm_num))
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ha] at h
  exact h.const_mul _

lemma continuousOn_sqWeight : ContinuousOn sqWeight (Ioi 0) :=
  continuousOn_const.mul (continuousOn_id.rpow_const fun _ hx => Or.inl (ne_of_gt hx))

/-- `∫_{(0, a]} π^{-1}x^{-1/2}c dx = (2/π)a^{1/2}c`. -/
lemma integral_sqWeight_mul {a : ℝ} (ha : 0 ≤ a) (c : ℝ) :
    ∫ x in Ioc 0 a, sqWeight x * c = 2 / Real.pi * a ^ (1 / 2 : ℝ) * c := by
  rw [integral_mul_const, ← intervalIntegral.integral_of_le ha]
  unfold sqWeight
  rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by norm_num)),
    Real.zero_rpow (by norm_num)]
  norm_num
  left
  ring

/-- **The family integrated against `π^{-1}x^{-1/2}`** (see the module documentation). -/
theorem weighted_family (hRM : S.L ≤ S.R * S.L ^ S.mM) (hloc : IsLocalDomains G 𝔔) {a B δ : ℝ} (ha : 0 ≤ a)
    (hδ : 0 ≤ δ) {J : Type} {ω : J → RWalk hD RW} {b : J → ℝ} {K : ℝ → J → Quad S N → E →L[ℂ] E}
    (hK : ∀ x ∈ Icc (0 : ℝ) a, IsWalkFamily G (dataKind S) (dataKind S) 𝔔 B 0 δ ω b (K x))
    (hc : ∀ j Φ, ContinuousOn (fun x => K x j Φ) (Icc 0 a)) :
    ∃ b' : J → ℝ, IsWalkFamily G (dataKind S) (dataKind S) 𝔔 (2 / Real.pi * a ^ (1 / 2 : ℝ) * B) 0 δ ω b'
      (fun j Φ => ∫ x in Ioc 0 a, ((sqWeight x : ℝ) : ℂ) • K x j Φ) := by
  have dk := dataKind_isBlockNorm (N := N) S hRM
  have dk0 : ∀ U (f : E) y, 0 ≤ (dataKind S).blk U f y := dk.nonneg
  have hfam : ∀ᵐ x ∂(volume.restrict (Ioc (0 : ℝ) a)), IsWalkFamily G (dataKind S) (dataKind S) 𝔔
      (sqWeight x * B) 0 δ ω (fun j => sqWeight x * b j) (fun j Φ => ((sqWeight x : ℝ) : ℂ) • K x j Φ) := by
    filter_upwards [ae_restrict_mem (s := Ioc (0 : ℝ) a) measurableSet_Ioc] with x hx
    exact (hK x (Ioc_subset_Icc_self hx)).const_smul dk0 dk dataKind_act_smul _
      (by rw [Complex.norm_real, Real.norm_of_nonneg (sqWeight_nonneg hx.1.le)])
  have hmeas : ∀ j Φ, AEStronglyMeasurable (fun x => ((sqWeight x : ℝ) : ℂ) • K x j Φ)
      (volume.restrict (Ioc (0 : ℝ) a)) := fun j Φ => by
    refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioc
    exact ((Complex.continuous_ofReal.comp_continuousOn
      (continuousOn_sqWeight.mono fun x (hx : x ∈ Ioc (0 : ℝ) a) => hx.1))).smul ((hc j Φ).mono Ioc_subset_Icc_self)
  have hw := integrableOn_sqWeight ha
  have h := isWalkFamily_integral (G := G) (𝔔 := 𝔔) (hD := hD) (RW := RW) hRM hloc hδ hfam hmeas
    (fun j => hw.mul_const _) (hw.mul_const _)
  rw [integral_sqWeight_mul ha] at h
  exact ⟨_, h⟩

open Classical in
/-- **`1_S𝒦_ι1_S`** is a family with the same walks, numbers and constants. -/
lemma isWalkFamily_restr (Sbs : Set (LBond S)) {B : ℝ} {p : ℤ} {δ : ℝ} {I : Type*} {ω : I → RWalk hD RW}
    {b : I → ℝ} {K : I → Quad S N → E →L[ℂ] E} (hK : IsWalkFamily G (dataKind S) (dataKind S) 𝔔 B p δ ω b K) :
    IsWalkFamily G (dataKind S) (dataKind S) 𝔔 B p δ ω b
      (fun ι Φ => (restrBonds Sbs).comp ((K ι Φ).comp (restrBonds Sbs))) := by
  have h := walkFamily_diag hK (restrBonds Sbs) (restrBonds Sbs) zero_le_one zero_le_one 0
    (fun g c => by
      rw [zpow_zero, mul_one, one_mul, restr_apply]
      split_ifs
      · exact le_rfl
      · rw [norm_zero]
        exact norm_nonneg _)
    (fun f c => by
      rw [one_mul, restr_apply]
      split_ifs
      · exact le_rfl
      · rw [norm_zero]
        exact norm_nonneg _)
    (fun X f => restr_rest Sbs X f) (fun u _ g => restr_act Sbs u g) (fun u _ f => restr_act Sbs u f)
  have e : (fun j => 1 * 1 * b j) = b := funext fun j => by ring
  rw [e] at h
  exact h.congr_params (by ring) (by simp) rfl

omit [NeZero N] in
/-- The numbers of a family are summable. -/
lemma summable_numbers {B : ℝ} {p : ℤ} {δ : ℝ} {I : Type*} {ω : I → RWalk hD RW} {b : I → ℝ}
    {K : I → Quad S N → E →L[ℂ] E} (hK : IsWalkFamily G (dataKind S) (dataKind S) 𝔔 B p δ ω b K) :
    Summable b :=
  summable_of_sum_le hK.b_nonneg fun s => sum_b_le hK s

/-- **A family is an expansion of the sum of its terms** at an admissible quadruple. -/
lemma expansion_tsum (hRM : S.L ≤ S.R * S.L ^ S.mM) {B δ : ℝ} {p : ℤ} (hδ : 0 ≤ δ) {I : Type*}
    {ω : I → RWalk hD RW} {b : I → ℝ} {K : I → Quad S N → E →L[ℂ] E}
    (hK : IsWalkFamily G (dataKind S) (dataKind S) 𝔔 B p δ ω b K) {Φ : Quad S N}
    (hΦ : Admissible hD RW 𝔔 Set.univ Φ) :
    Summable (fun ι => K ι Φ) ∧ IsWalkExpansion K Φ (∑' ι, K ι Φ) := by
  obtain ⟨M, hM0, hMb⟩ := dataKind_norm_le (G := G) (𝔔 := 𝔔) (ω := ω) hRM p
  have hs : Summable (fun ι => K ι Φ) :=
    ((summable_numbers hK).mul_left M).of_norm_bounded fun ι =>
      hMb hK hδ ι Φ (hΦ.mono (Set.subset_univ _))
  refine ⟨hs, fun f => ?_⟩
  have := hs.hasSum.mapL (ContinuousLinearMap.apply ℂ E f)
  simpa using this

end WalkFamilies
end CoreLean

end
