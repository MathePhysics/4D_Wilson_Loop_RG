module

public import CoreLean.WilsonLoop.Core.AdmissibleSystemOfNumbers
public import CoreLean.WilsonLoop.Core.StageVolume
public import CoreLean.WilsonLoop.Core.StepNumbersAdmissible
public import CoreLean.WilsonLoop.Core.WilsonComplexSmall
public import CoreLean.WilsonLoop.Core.UntreatedRegular

/-!
# The weights of the outer variables

Core (`BALABAN_CORE.tex`), `lem:lumped-oscillation`, part (2). For the convention of (K5) we bound
the quadratic forms on the ball of the outer data and use the cut-offs on the bonds.
In `CoreTerm.lumpedValue` these factors belong to the measure.
-/

@[expose] public section

open Finset Filter
open scoped Classical Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Metric Cubes CubeGrid Label

namespace LumpedOscillation

/-- The bonds of the step with an end in the old region of the component. -/
theorem card_outerMeeting_le {C : CubeSystem} {n j : ℕ} {ℓ : Label C n}
    {P : OperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx} (hX : ℓ.IsSmallOld P X)
    (hj : P.oldOrder n ≤ j) (hjn : j < n) :
    #(C.bondsMeeting j (hjn.le.trans ℓ.ord_le) (ℓ.Z (j + 1) ∩ (C.pi n ℓ.ord_le).unionSites X)) ≤
      8 * (100 ^ 4 * (C.L * (C.M * C.R (j + 1))) ^ 4) := by
  obtain ⟨hk, c, hc⟩ := hX.inCube_inter (j + 1) (by omega) hjn
  refine (Scales.card_bondsMeeting_le _ _).trans (Nat.mul_le_mul_left _
    ((card_le_card (pointsIn_mono hc)).trans ?_))
  rw [CoreTerm.card_pointsIn_rUnion _ (Nat.le_succ j), Nat.add_sub_cancel_left, pow_one]
  exact Nat.mul_le_mul_right _ (by simpa using card_box_le c fun _ ↦ 100)

/-- At each stage the bound of the kernel on the ball gives the change of its
quadratic form. The constant `K` includes the trace normalisation. -/
theorem norm_stageWeights_sub_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {N : ℕ} {ι : ℕ → Type*} (T : Finset ℕ) (B : ∀ j, Finset (ι j))
    (A : ∀ j, ι j → Matrix (Fin N) (Fin N) ℂ) (W : ℕ → E → ℂ)
    {K R t V : ℝ} (hK : 0 ≤ K) (hR : 0 < R)
    (ha : ∀ j ∈ T, DifferentiableOn ℂ (W j) (ball 0 R))
    (hw : ∀ j ∈ T, ∀ z ∈ ball 0 R, ‖W j z‖ ≤ K * ∑ b ∈ B j, ‖A j b‖ ^ 2)
    (hc : ∀ j ∈ T, (#(B j) : ℝ) ≤ V) (ht : ∀ j ∈ T, ∀ b ∈ B j, ‖A j b‖ ≤ t)
    {u : E} (hu : ‖u‖ ≤ R / 2) :
    ‖(∑ j ∈ T, W j u) - ∑ j ∈ T, W j 0‖ ≤ #T * (2 * K * V * t ^ 2 * (‖u‖ / R)) := by
  rw [← sum_sub_distrib, ← nsmul_eq_mul, ← sum_const]
  refine (norm_sum_le ..).trans (sum_le_sum fun j hj ↦ ?_)
  have he : ∑ b ∈ B j, ‖A j b‖ ^ 2 ≤ V * t ^ 2 := by
    refine (sum_le_card_nsmul _ _ (t ^ 2) fun b hb ↦
      pow_le_pow_left₀ (norm_nonneg _) (ht j hj b hb) _).trans ?_
    rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (hc j hj) (sq_nonneg _)
  have h := CauchyBanach.norm_sub_le_of_ball hR (ha j hj)
    (fun z hz ↦ (hw j hj z hz).trans (mul_le_mul_of_nonneg_left he hK))
    (A := 0) (by rw [norm_zero]; positivity) hu
  rw [sub_zero] at h
  exact h.trans_eq (by ring)

/-- The change of the weights is at most one half for small couplings.
The data are the outer cut-offs, the analytic quadratic forms of
`prop:component-integral-complex`(ii) and the ratio of radii from `lem:real-point`. -/
theorem forSmall_weight_change (D : ThresholdData) (hp : 0 ≤ D.p₀) {L : ℕ} (hL : 1 < L)
    (M : ℕ) {K H : ℝ} (hK : 0 ≤ K) (hH : 0 ≤ H) :
    ForSmall D fun s C => C.L = L → C.M = M →
    ∀ {n : ℕ} {ℓ : Label C n} {P : OperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx},
      ℓ.IsSmallOld P X → ∀ N₀, s.IsDepth D C n N₀ P.depth →
      ∀ {N : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
        (B : ∀ j, Finset (Fin 4 × Site (C.cellNum j)))
        (A : ∀ j, Fin 4 × Site (C.cellNum j) → Matrix (Fin N) (Fin N) ℂ)
        (W : ℕ → E → ℂ) (R : ℝ), 0 < R →
        let T := Ico (P.oldOrder n) n
        (∀ j ∈ T, ∀ hj : j ≤ C.k, B j ⊆ C.bondsMeeting j hj
          (ℓ.Z (j + 1) ∩ (C.pi n ℓ.ord_le).unionSites X)) →
        (∀ j ∈ T, ∀ b ∈ B j, s.g j * ‖A j b‖ ≤ s.ϑ j) →
        (∀ j ∈ T, DifferentiableOn ℂ (W j) (ball 0 R)) →
        (∀ j ∈ T, ∀ z ∈ ball 0 R, ‖W j z‖ ≤ K * ∑ b ∈ B j, ‖A j b‖ ^ 2) →
        ∀ u, ‖u‖ ≤ R / 2 → ‖u‖ / R ≤ H * Real.sqrt (s.ĝ n) * logInv (s.ĝ n) ^ D.q₁ →
          ‖(∑ j ∈ T, W j u) - ∑ j ∈ T, W j 0‖ ≤ 1 / 2 := by
  let a := { D with γ := 1 / 2, γ_pos := by norm_num : ThresholdData }.admissibleConstants
  let V := 8 * (100 ^ 4 * ((L : ℝ) * (M * (L : ℝ) ^ 2)) ^ 4)
  let t := D.A₁ * (2 : ℝ) ^ D.p₀
  have ht : 0 ≤ t := mul_nonneg D.A₁_pos.le (by positivity)
  have hV : 0 ≤ V := by unfold V; positivity
  have hs := AdmissibleConstants.eventually_rpow_mul_sqrt_le
    (1 + (D.r * 4 + D.p₀ * 2 + D.q₁)) (A := 2 * K * V * t ^ 2 * H)
    (by positivity) (by norm_num : (0 : ℝ) < 1 / 2)
  refine forSmall_of_eventually D ?_
  filter_upwards [a.eventually_forall_ref hs, a.eventually_log_ref_le_two_mul hL,
    a.eventually_R_le_sq_mul_log_rpow hL, a.eventually_mul_depth_le_rpow hL 1 one_pos,
    a.eventually_forall_log_ref (eventually_ge_atTop 1)] with γ hsmall hlog hrad hdep hone
    S ĝ h hg hSL hM n ℓ P X hX N₀ hd N E _ _ B A W R hR T hB hA ha hw u hu hr
  have hn := ℓ.ord_le
  let x := Real.log (ĝ n ^ (-2 : ℤ))
  have hx : 0 < x := one_pos.trans_le (hone h hg n hn)
  have he : P.depth = S.depth a ĝ n := by
    have h' : (S.stepNumbers ĝ).IsDepth D S.toCubeSystem n (S.depthStart n) (S.depth a ĝ n) :=
      ParameterSystem.isDepth_stepNumbers (a := a) (N₀ := N₀) hd.1.1 hx
    obtain ⟨h₀, j, hj, he⟩ := hd
    obtain ⟨h₁, k, hk, heq⟩ := h'
    rw [he, heq, h₀.unique h₁, hj.unique hk]
  have hd' : (#T : ℝ) ≤ x := by
    have h1 := hdep h hg hSL n hn
    rw [one_mul, Real.rpow_one, ← he] at h1
    exact (Nat.cast_le.2 (show #T ≤ P.depth by
      rw [Nat.card_Ico, OperationParams.oldOrder]; omega)).trans h1
  have hc : ∀ j ∈ T, (#(B j) : ℝ) ≤ V * (x ^ D.r) ^ 4 := by
    intro j hj
    obtain ⟨hj₀, hjn⟩ := mem_Ico.1 hj
    have h1 := (card_le_card (hB j hj (hjn.le.trans hn))).trans (card_outerMeeting_le hX hj₀ hjn)
    have h2 : (S.R (j + 1) : ℝ) ≤ L ^ 2 * x ^ D.r :=
      hrad h hg hSL n hn _ hjn (by rw [← he]; exact Nat.lt_succ_of_le hj₀)
    have h3 : (#(B j) : ℝ) ≤ 8 * (100 ^ 4 * ((S.L : ℝ) * (S.M * (S.R (j + 1) : ℝ))) ^ 4) :=
      by exact_mod_cast h1
    rw [hSL, hM] at h3
    refine h3.trans ?_
    calc
      _ ≤ 8 * (100 ^ 4 * ((L : ℝ) * (M * ((L : ℝ) ^ 2 * x ^ D.r))) ^ 4) := by gcongr
      _ = _ := by unfold V; ring
  have hcut : ∀ j ∈ T, ∀ b ∈ B j, ‖A j b‖ ≤ t * x ^ D.p₀ := by
    intro j hj b hb
    obtain ⟨hj₀, hjn⟩ := mem_Ico.1 hj
    have hjk := hjn.le.trans hn
    have h1 : Real.log (ĝ j ^ (-2 : ℤ)) ≤ 2 * x :=
      hlog h hg hSL n hn j hjn.le (by rw [← he]; exact hj₀)
    have h2 := hA j hj b hb
    change S.coupling j * _ ≤ S.ϑ j at h2
    rw [h.ϑ_eq _ hjk, h.ε_eq _ hjk, couplingThreshold] at h2
    apply le_of_mul_le_mul_left _ (h.coupling_pos hjk)
    have h₀ := a.A₀_pos
    have h₁ := a.A₁_pos
    have h₂ := h.ref_pos hjk
    have h₃ := h.ref_le_coupling j hjk
    have h₄ := one_pos.trans_le (hone h hg j hjk)
    refine h2.trans ?_
    change _ ≤ S.coupling j * (a.A₁ * (2 : ℝ) ^ D.p₀ * x ^ D.p₀)
    rw [mul_assoc a.A₁, ← Real.mul_rpow (by norm_num) hx.le]
    calc
      _ = ĝ j * (a.A₁ * Real.log (ĝ j ^ (-2 : ℤ)) ^ D.p₀) := by
        change a.A₁ / a.A₀ * (a.A₀ * ĝ j * Real.log (ĝ j ^ (-2 : ℤ)) ^ D.p₀) = _
        field_simp
      _ ≤ _ := by gcongr; exact (h.coupling_pos hjk).le
  change ‖u‖ / R ≤ H * Real.sqrt (ĝ n) * logInv (ĝ n) ^ D.q₁ at hr
  rw [logInv_eq_log_zpow] at hr
  refine (norm_stageWeights_sub_le T B A W hK hR ha hw hc hcut hu).trans ?_
  calc
    _ ≤ x * (2 * K * (V * (x ^ D.r) ^ 4) * (t * x ^ D.p₀) ^ 2 *
        (H * Real.sqrt (ĝ n) * x ^ D.q₁)) := by gcongr
    _ = 2 * K * V * t ^ 2 * H * x ^ (1 + (D.r * 4 + D.p₀ * 2 + D.q₁)) * Real.sqrt (ĝ n) := by
      rw [Real.rpow_add hx, Real.rpow_one, Real.rpow_add hx, Real.rpow_add hx,
        Real.rpow_mul hx.le, Real.rpow_mul hx.le D.p₀, Real.rpow_ofNat, Real.rpow_two]
      ring
    _ ≤ _ := hsmall h hg n hn

end LumpedOscillation

end CoreLean.WilsonLoop

end
