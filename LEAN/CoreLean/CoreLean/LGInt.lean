module

public import CoreLean.SRSum
public import CoreLean.SRWeight

@[expose] public section

/-! # `lem:logarithm-walks`: the integrals

* `IsWalkFamily.smul_terms`: the terms multiplied by numbers `c_ι` with `|c_ι| ≤ A` form a family with `(AB, p, δ)`;
* `plain_family`: a family `𝒦(x)`, `x ∈ [0, a]`, continuous in `x`, integrated over `(0, a]`, is a family with
  `(aB, p, δ)` (`isWalkFamily_integral`);
* `eigen_part_plain`: if `Σ_j𝒦(x)_j v = g(x)v` on `(0, a]`, then `Σ_j(∫𝒦(x)_j dx)v = (∫g)v`;
* the scalar integrals: `∫_0^a (x + λ)^{-1}dx = log(a + λ) - log λ`, `∫_0^a λ(1 + sλ)^{-1}ds = log(1 + aλ)`,
  `∫_{(0, 1/γ]}s^{-1}(sγ)^e ds = 1/e` for `e ≥ 1`.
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
open Classical in
/-- **The terms multiplied by bounded numbers.** -/
lemma IsWalkFamily.smul_terms {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℂ E₁] [NormedAddCommGroup E₂]
    [NormedSpace ℂ E₂] {κ₁ : ObjKind (S := S) E₁} {κ₂ : ObjKind (S := S) E₂} {B : ℝ} {p : ℤ} {δ : ℝ} {I : Type*}
    {ω : I → RWalk hD RW} {b : I → ℝ} {K : I → Quad S N → E₁ →L[ℂ] E₂}
    (h : IsWalkFamily G κ₁ κ₂ 𝔔 B p δ ω b K) (hκ₂ : κ₂.IsBlockNorm)
    (hact : ∀ u (c : ℂ) g, κ₂.act u (c • g) = c • κ₂.act u g) (c : I → ℂ) {A : ℝ} (hA : 0 ≤ A)
    (hc : ∀ ι, ‖c ι‖ ≤ A) :
    IsWalkFamily G κ₁ κ₂ 𝔔 (A * B) p δ ω (fun ι => A * b ι) (fun ι Φ => c ι • K ι Φ) := by
  refine
    { b_nonneg := fun ι => mul_nonneg hA (h.b_nonneg ι)
      reads_last := fun ι Φ hΦ f => by
        simp only [smul_apply]; rw [h.reads_last ι Φ hΦ f]
      vanishes_first := fun ι Φ hΦ f y hy => by
        simp only [smul_apply]; rw [hκ₂.smul, h.vanishes_first ι Φ hΦ f y hy, mul_zero]
      bound := fun ι Φ hΦ f y hy => ?_
      local_quad := fun ι Φ Φ' hΦ => by simp only [h.local_quad ι Φ Φ' hΦ]
      holo := fun ι U v {W} _ _ φ hL hadm => (analyticAt_const (v := c ι)).smul (h.holo ι U v φ hL hadm)
      covariant := fun ι Φ u hu hΦ hΦ' f => by
        simp only [smul_apply]; rw [h.covariant ι Φ u hu hΦ hΦ' f, hact]
      majorant := fun q r s hs => by
        rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left (h.majorant q r s hs) hA }
  simp only [smul_apply]
  rw [hκ₂.smul]
  have h1 := h.bound ι Φ hΦ f y hy
  calc ‖c ι‖ * κ₂.blk Φ.U (K ι Φ f) y ≤ A * (b ι * WalkLocal.vectorBlockSpacing S y.1 ^ p *
        ∑ y' ∈ Finset.univ.filter (fun y' : WalkLocal.Bp S => y'.1 ∈ enl (ω ι).last.1 ((ω ι).last.2 + 4)),
          Real.exp (-(δ * (ω ι).dist y.1 y'.1)) * κ₁.blk Φ.U f y') :=
        mul_le_mul (hc ι) h1 (hκ₂.nonneg _ _ _) hA
    _ = A * b ι * WalkLocal.vectorBlockSpacing S y.1 ^ p *
        ∑ y' ∈ Finset.univ.filter (fun y' : WalkLocal.Bp S => y'.1 ∈ enl (ω ι).last.1 ((ω ι).last.2 + 4)),
          Real.exp (-(δ * (ω ι).dist y.1 y'.1)) * κ₁.blk Φ.U f y' := by ring

/-- **The family integrated over `(0, a]`.** -/
theorem plain_family (hRM : S.L ≤ S.R * S.L ^ S.mM) (hloc : IsLocalDomains G 𝔔) {a B δ : ℝ} (ha : 0 ≤ a)
    (hδ : 0 ≤ δ) {J : Type} {ω : J → RWalk hD RW} {b : J → ℝ} {K : ℝ → J → Quad S N → E →L[ℂ] E}
    (hK : ∀ x ∈ Icc (0 : ℝ) a, IsWalkFamily G (dataKind S) (dataKind S) 𝔔 B 0 δ ω b (K x))
    (hc : ∀ j Φ, ContinuousOn (fun x => K x j Φ) (Icc 0 a)) :
    ∃ b' : J → ℝ, IsWalkFamily G (dataKind S) (dataKind S) 𝔔 (a * B) 0 δ ω b'
      (fun j Φ => ∫ x in Ioc 0 a, K x j Φ) := by
  have hfam : ∀ᵐ x ∂(volume.restrict (Ioc (0 : ℝ) a)),
      IsWalkFamily G (dataKind S) (dataKind S) 𝔔 ((fun _ => B) x) 0 δ ω ((fun _ => b) x) (K x) := by
    filter_upwards [ae_restrict_mem (s := Ioc (0 : ℝ) a) measurableSet_Ioc] with x hx
    exact hK x (Ioc_subset_Icc_self hx)
  have hmeas : ∀ j Φ, AEStronglyMeasurable (fun x => K x j Φ) (volume.restrict (Ioc (0 : ℝ) a)) := fun j Φ =>
    ((hc j Φ).mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  have hint1 : Integrable (fun _ : ℝ => (1 : ℝ)) (volume.restrict (Ioc (0 : ℝ) a)) :=
    integrableOn_const (measure_Ioc_lt_top.ne)
  have h := isWalkFamily_integral (G := G) (𝔔 := 𝔔) (hD := hD) (RW := RW) hRM hloc hδ hfam hmeas
    (fun j => by simp) (by simp)
  have e : ∫ _ in Ioc (0 : ℝ) a, B = a * B := by
    rw [← intervalIntegral.integral_of_le ha, intervalIntegral.integral_const, smul_eq_mul, sub_zero]
  rw [e] at h
  exact ⟨_, h⟩

/-- **The family integrated over `(0, a]` on an eigenvector.** -/
lemma eigen_part_plain (hRM : S.L ≤ S.R * S.L ^ S.mM) {a B δ : ℝ} (ha : 0 ≤ a) (hδ : 0 ≤ δ) {J : Type}
    {ω : J → RWalk hD RW} {b : J → ℝ} {K : ℝ → J → Quad S N → E →L[ℂ] E}
    (hK : ∀ x ∈ Icc (0 : ℝ) a, IsWalkFamily G (dataKind S) (dataKind S) 𝔔 B 0 δ ω b (K x))
    (hc : ∀ j Φ, ContinuousOn (fun x => K x j Φ) (Icc 0 a)) {Φ : Quad S N}
    (hΦ : Admissible hD RW 𝔔 Set.univ Φ) {v : E} {g : ℝ → ℝ}
    (hexp : ∀ x ∈ Ioc (0 : ℝ) a, HasSum (fun j => K x j Φ v) (((g x : ℝ) : ℂ) • v)) :
    HasSum (fun j => (∫ x in Ioc 0 a, K x j Φ) v) (((∫ x in Ioc 0 a, g x : ℝ) : ℂ) • v) := by
  obtain ⟨M, hM0, hMb⟩ := dataKind_norm_le (G := G) (𝔔 := 𝔔) (ω := ω) hRM 0
  have hbd : ∀ x ∈ Icc (0 : ℝ) a, ∀ j, ‖K x j Φ‖ ≤ M * b j := fun x hx j =>
    hMb (hK x hx) hδ j Φ (hΦ.mono (Set.subset_univ _))
  have ha0 : (0 : ℝ) ∈ Icc (0 : ℝ) a := ⟨le_rfl, ha⟩
  have hint1 : Integrable (fun _ : ℝ => (1 : ℝ)) (volume.restrict (Ioc (0 : ℝ) a)) :=
    integrableOn_const (measure_Ioc_lt_top.ne)
  have hmeasK : ∀ j, AEStronglyMeasurable (fun x => K x j Φ) (volume.restrict (Ioc (0 : ℝ) a)) := fun j =>
    ((hc j Φ).mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  have hint : ∀ j, Integrable (fun x => K x j Φ) (volume.restrict (Ioc (0 : ℝ) a)) :=
    fun j => (integrable_const (M * b j)).mono' (hmeasK j) (by
      filter_upwards [ae_restrict_mem (s := Ioc (0 : ℝ) a) measurableSet_Ioc] with x hx
      exact hbd x (Ioc_subset_Icc_self hx) j)
  have happly : ∀ j, (∫ x in Ioc 0 a, K x j Φ) v = ∫ x in Ioc 0 a, K x j Φ v := fun j =>
    ContinuousLinearMap.integral_apply (hint j) v
  simp_rw [happly]
  have hval : ∫ x in Ioc 0 a, ((g x : ℝ) : ℂ) • v = ((∫ x in Ioc 0 a, g x : ℝ) : ℂ) • v := by
    rw [integral_smul_const, integral_complex_ofReal]
  rw [← hval]
  refine SRSum.hasSum_integral_of_summable_bound (b := fun j => M * b j * ‖v‖) (w := fun _ => 1)
    (((summable_numbers (hK 0 ha0)).mul_left M).mul_right ‖v‖) hint1
    (fun j => (((hc j Φ).mono Ioc_subset_Icc_self).clm_apply continuousOn_const).aestronglyMeasurable
      measurableSet_Ioc) ?_ ?_
  · filter_upwards [ae_restrict_mem (s := Ioc (0 : ℝ) a) measurableSet_Ioc] with x hx j
    rw [one_mul]
    exact ((K x j Φ).le_opNorm v).trans
      (mul_le_mul_of_nonneg_right (hbd x (Ioc_subset_Icc_self hx) j) (norm_nonneg v))
  · filter_upwards [ae_restrict_mem (s := Ioc (0 : ℝ) a) measurableSet_Ioc] with x hx
    exact hexp x hx

/-- `∫_0^a (x + λ)^{-1} dx = log(a + λ) - log λ`. -/
lemma integral_inv_add {l a : ℝ} (hl : 0 < l) (ha : 0 ≤ a) :
    ∫ x in (0 : ℝ)..a, 1 / (x + l) = Real.log (a + l) - Real.log l := by
  rw [intervalIntegral.integral_comp_add_right (fun y => 1 / y) l, zero_add,
    integral_one_div_of_pos hl (by linarith), Real.log_div (by linarith) hl.ne']

/-- `∫_0^a λ(1 + sλ)^{-1} ds = log(1 + aλ)`. -/
lemma integral_log_large {l a : ℝ} (hl : 0 < l) (ha : 0 ≤ a) :
    ∫ s in (0 : ℝ)..a, l / (1 + s * l) = Real.log (1 + a * l) := by
  have hpos : ∀ s ∈ uIcc (0 : ℝ) a, 0 < 1 + s * l := fun s hs => by
    rw [uIcc_of_le ha] at hs
    nlinarith [hs.1]
  have hderiv : ∀ s ∈ uIcc (0 : ℝ) a, HasDerivAt (fun s => Real.log (1 + s * l)) (l / (1 + s * l)) s :=
    fun s hs => by
      have h1 : HasDerivAt (fun s => 1 + s * l) l s := by
        simpa using ((hasDerivAt_id s).mul_const l).const_add 1
      exact (h1.log (hpos s hs).ne').congr_deriv (by ring)
  have hcont : ContinuousOn (fun s => l / (1 + s * l)) (uIcc (0 : ℝ) a) :=
    continuousOn_const.div (continuousOn_const.add (continuousOn_id.mul continuousOn_const))
      fun s hs => (hpos s hs).ne'
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
  simp

/-- `∫_{(0, 1/γ]} s^{-1}(sγ)^e ds = 1/e` for `e ≥ 1`. -/
lemma integral_scaled_pow {γ : ℝ} (hγ : 0 < γ) {e : ℕ} (he : 1 ≤ e) :
    ∫ s in Ioc 0 (1 / γ), s⁻¹ * (s * γ) ^ e = 1 / e := by
  obtain ⟨k, rfl⟩ : ∃ k, e = k + 1 := ⟨e - 1, by omega⟩
  have hcongr : ∫ s in Ioc 0 (1 / γ), s⁻¹ * (s * γ) ^ (k + 1) = ∫ s in Ioc 0 (1 / γ), γ ^ (k + 1) * s ^ k := by
    refine setIntegral_congr_fun measurableSet_Ioc fun s hs => ?_
    have := hs.1.ne'
    field_simp
    ring
  rw [hcongr, ← intervalIntegral.integral_of_le (by positivity), intervalIntegral.integral_const_mul,
    integral_pow]
  have hγ' := hγ.ne'
  field_simp
  rw [zero_pow (Nat.succ_ne_zero k), sub_zero, ← mul_pow, mul_one_div_cancel hγ', one_pow, one_mul]
  push_cast
  ring

end WalkFamilies
end CoreLean

end
