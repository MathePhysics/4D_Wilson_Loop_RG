module

public import CoreLean.WilsonLoop.Core.AdmissibleSystemOfNumbers
public import CoreLean.WilsonLoop.Core.AdmissibleDepthBound
public import CoreLean.WilsonLoop.Core.UntreatedRegular
public import CoreLean.WilsonLoop.Core.TreatedCoupling
public import CoreLean.WilsonLoop.Core.WilsonComplexSmall
public import CoreLean.WilsonLoop.Core.CubeRadii
public import CoreLean.WilsonLoop.Core.StepTurnRadii
public import CoreLean.WilsonLoop.Core.StepNumbersAdmissible
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Complex.Schwarz

/-!
# Room for the transported boundary field

Core (`BALABAN_CORE.tex`), `lem:lumped-oscillation`, parts (5) and (6), with `lem:boundary-transport`.
The radius for a term reading a boundary field has to pay for its transport
on the whole disc. A radius of order `ℓ^(7r) L^(8(h-l))` costs at most `C ℓ^(-2r)`
after summing the changes, which suffices for `eq:lumped-oscillation`.
-/

@[expose] public section

open Finset Filter
open scoped Classical Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Metric

namespace LumpedOscillation

/-- The decay of the move in layer `i` pays for both the disc of a term
reaching layer `l` and the comparison with the boundary radius of layer `i`.
The second factor of two per layer pays for the margin `2^(-(j-i))`. -/
theorem transport_layer_decay {L h l j i : ℕ} (hL : 2 ≤ L) (hi : i ≤ j)
    (hj : j ≤ l) (hl : l ≤ h) :
    (L : ℝ) ^ (8 * (h - l)) * oldLayerDecay L h i * (2 ^ (h - i) * 2 ^ (j - i)) ≤
      (L : ℝ) ^ 32 := by
  have h₂ : (2 : ℝ) ≤ L := by exact_mod_cast hL
  have h₁ := one_le_two.trans h₂
  have h₀ := one_pos.trans_le h₁
  rw [oldLayerDecay, mul_right_comm, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
  calc
    _ ≤ (L : ℝ) ^ (8 * (h - l)) * ((L : ℝ) ^ (h - i) * (L : ℝ) ^ (j - i)) := by gcongr
    _ ≤ _ := by
      rw [← pow_add, ← pow_add, ← pow_add]
      exact pow_le_pow_right₀ h₁ (by omega)

/-- Lower bound on the boundary radius with a loss linear in the distance in
scales. The preceding threshold is bounded by the last threshold. -/
theorem boundary_radius_lower {s : StepNumbers} {D : ThresholdData} {C : CubeSystem}
    (hs : s.IsAdmissible D C) {n i : ℕ} (hi : 1 ≤ i) (hin : i ≤ n) (hn : n ≤ C.k)
    (he : 0 < s.ε (i - 1)) (he' : s.ε (i - 1) ≤ s.ε n) {ch : ℝ} (hc : 0 < ch) :
    ch * s.ĝ n ≤ 2 * ((n - (i - 1) : ℕ) : ℝ) * (D.A₀ * logInv (s.ĝ n) ^ D.p₀) *
      s.bdFieldRadius C.k ch i := by
  have hj : i - 1 < n := by omega
  have hle := hj.le.trans hn
  have hg := hs.ĝ_pos n hn
  have hgi := hs.ĝ_pos (i - 1) hle
  have hG := hs.ĝ_le_g _ hle
  have h₁ := pow_le_pow_left₀ hg.le (hs.ĝ_growth _ _ hj hn) 2
  rw [mul_pow, mul_pow, Real.sq_sqrt (sub_nonneg.2 (Nat.cast_le.2 hj.le)), ← Nat.cast_sub hj.le] at h₁
  have h₂ : s.ĝ n ^ 2 ≤ 2 * ((n - (i - 1) : ℕ) : ℝ) * s.g (i - 1) ^ 2 := by
    refine h₁.trans ?_
    have hb := StepNumbers.one_add_β₀_sq (D := D)
    gcongr
  rw [StepNumbers.bdFieldRadius, min_eq_left hle, ← mul_div_assoc, le_div_iff₀ he]
  have ha := D.A₀_pos
  calc
    _ ≤ ch * s.ĝ n * s.ε n := mul_le_mul_of_nonneg_left he' (by positivity)
    _ = ch * (D.A₀ * logInv (s.ĝ n) ^ D.p₀) * s.ĝ n ^ 2 := by rw [hs.ε_eq _ hn]; ring
    _ ≤ _ := by
      have hpos : 0 ≤ D.A₀ * logInv (s.ĝ n) ^ D.p₀ := by
        apply nonneg_of_mul_nonneg_left _ hg
        rw [mul_right_comm, ← hs.ε_eq _ hn]
        exact (he.trans_le he').le
      exact (mul_le_mul_of_nonneg_left h₂ (mul_nonneg hc.le hpos)).trans_eq (by ring)

/-- The scaled transport fits inside half of the available boundary radius.
Here `b` includes the constant of the transport estimate. The comparison
with `b` uses the bound of part (4) after the choice of depth. -/
theorem transport_radius_le {s : StepNumbers} {D : ThresholdData} {C : CubeSystem}
    (hs : s.IsAdmissible D C) {n h l i j : ℕ} (hi : 1 ≤ i) (hij : i ≤ j)
    (hj : j ≤ l) (hl : l ≤ h) (hh : h < n) (hn : n ≤ C.k)
    (he : 0 < s.ε (i - 1)) (he' : s.ε (i - 1) ≤ s.ε n)
    {ch b B : ℝ} (hc : 0 < ch) (hB : 0 ≤ B)
    (hx : 1 ≤ logInv (s.ĝ n))
    (hd : 4 * B * D.A₀ * (C.L : ℝ) ^ 32 * (((n - h : ℕ) : ℝ) + 1) ≤ ch * logInv (s.ĝ n))
    (hsize : b ≤ B * s.ĝ n * logInv (s.ĝ n) ^ (-(D.p₀ + 7 * D.r + 1))) :
    logInv (s.ĝ n) ^ (7 * D.r) * (C.L : ℝ) ^ (8 * (h - l)) * (b * oldLayerDecay C.L h i) ≤
      1 / 2 * s.bdFieldRadius C.k ch i * (2 : ℝ)⁻¹ ^ (j - i) := by
  let x := logInv (s.ĝ n)
  let m := ((n - (i - 1) : ℕ) : ℝ)
  let a := ((n - h : ℕ) : ℝ) + 1
  let v := (C.L : ℝ) ^ (8 * (h - l)) * oldLayerDecay C.L h i
  have hL : 2 ≤ C.L := le_trans (by decide) C.three_le_L
  have h₀ : 0 < x := one_pos.trans_le hx
  have h₁ := D.A₀_pos
  have hg := hs.ĝ_pos n hn
  have hm : 0 < m := Nat.cast_pos.2 (by omega)
  have ha : 0 ≤ a := by unfold a; positivity
  have hv : 0 ≤ v := mul_nonneg (by positivity) (oldLayerDecay_nonneg ..)
  have hma : m ≤ a * 2 ^ (h - i) := by
    have h : n - (i - 1) ≤ (n - h + 1) * 2 ^ (h - i) := by
      have h₁ : h - i + 1 ≤ 2 ^ (h - i) := Nat.lt_two_pow_self
      rw [Nat.add_mul, Nat.one_mul]
      have h₂ := Nat.le_mul_of_pos_right (n - h) (by positivity : 0 < 2 ^ (h - i))
      omega
    unfold m a
    exact_mod_cast h
  have hmv : v * (m * 2 ^ (j - i)) ≤ (C.L : ℝ) ^ 32 * a := by
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hma (by positivity)) hv).trans ?_
    exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_right
      (show v * (2 ^ (h - i) * 2 ^ (j - i)) ≤ _ from transport_layer_decay hL hij hj hl) ha)
  have hmul := boundary_radius_lower hs hi (by omega : i ≤ n) hn he he' hc
  have hpos : 0 < 2 * m * (D.A₀ * x ^ D.p₀) := by positivity
  rw [inv_pow, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ hpos
  calc
    _ = (2 * D.A₀ * x ^ D.p₀ * x ^ (7 * D.r)) * b * (v * (m * 2 ^ (j - i))) := by
      unfold v x
      ring
    _ ≤ (2 * D.A₀ * x ^ D.p₀ * x ^ (7 * D.r)) *
        (B * s.ĝ n * x ^ (-(D.p₀ + 7 * D.r + 1))) * ((C.L : ℝ) ^ 32 * a) := by gcongr
    _ = 1 / 2 * (4 * B * D.A₀ * (C.L : ℝ) ^ 32 * a) * s.ĝ n / x := by
      rw [Real.rpow_neg h₀.le, Real.rpow_add_one h₀.ne', Real.rpow_add h₀]
      field_simp
      ring
    _ ≤ 1 / 2 * (ch * s.ĝ n) := by
      rw [div_le_iff₀ h₀]
      exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hd (by norm_num :
        (0 : ℝ) ≤ 1 / 2)) hg.le).trans_eq (by unfold x; ring)
    _ ≤ _ := (mul_le_mul_of_nonneg_left hmul (by norm_num : (0 : ℝ) ≤ 1 / 2)).trans_eq
      (by unfold m x; ring)

/-- Uniform choice of the disc for boundary transport. Here `h = n - d`
and `b` is the size before layer decay, including the transport constant. -/
theorem forSmall_transport_radius (D : ThresholdData) {L : ℕ} (hL : 1 < L)
    (hp : 0 < D.p₀) (hq : 0 ≤ D.q₀) (hq' : D.q₁ = D.q₀)
    {ch B : ℝ} (hc : 0 < ch) (hB : 0 ≤ B) :
    ForSmall D fun s C => C.L = L → ∀ n ≤ C.k, ∀ N₀ d, s.IsDepth D C n N₀ d →
      ∀ i j l : ℕ, 1 ≤ i → i ≤ j → j ≤ l → l ≤ n - d →
      let x := logInv (s.ĝ n)
      let Z := x ^ (7 * D.r) * (L : ℝ) ^ (8 * (n - d - l))
      1 < Z ∧ ∀ b : ℝ, b ≤ B * s.ĝ n * x ^ (-(D.p₀ + 7 * D.r + 1)) →
        Z * (b * oldLayerDecay L (n - d) i) ≤
          1 / 2 * s.bdFieldRadius C.k ch i * (2 : ℝ)⁻¹ ^ (j - i) := by
  let a := { D with γ := 1 / 2, γ_pos := by norm_num : ThresholdData }.admissibleConstants
  let K := 4 * B * D.A₀ * (L : ℝ) ^ 32
  have hK : 0 ≤ K := by unfold K; have := D.A₀_pos; positivity
  have hnum : ForSmall D fun s C => C.L = L → ∀ n ≤ C.k, ∀ N₀ d, s.IsDepth D C n N₀ d →
      1 < logInv (s.ĝ n) ∧ K * ((d : ℝ) + 1) ≤ ch * logInv (s.ĝ n) := by
    refine forSmall_of_eventually D ?_
    filter_upwards [a.eventually_mul_depth_le_rpow hL (2 * K / ch) one_pos,
      a.eventually_forall_log_ref (eventually_gt_atTop (1 : ℝ))]
      with γ hdepth hlarge S ĝ hs hg hSL n hn N₀ d hd
    have hx := hlarge hs hg n hn
    have h' : (S.stepNumbers ĝ).IsDepth D S.toCubeSystem n (S.depthStart n) (S.depth a ĝ n) :=
      ParameterSystem.isDepth_stepNumbers (a := a) (N₀ := N₀) hd.1.1 (one_pos.trans hx)
    obtain ⟨h₀, j, hj, rfl⟩ := hd
    obtain ⟨h₁, k, hk, heq⟩ := h'
    have ht := hdepth hs hg hSL n hn
    rw [Real.rpow_one, heq, ← h₀.unique h₁, ← hj.unique hk, div_mul_eq_mul_div,
      div_le_iff₀ hc] at ht
    rw [ParameterSystem.stepNumbers_ĝ, logInv_eq_log_zpow]
    have hpos : (1 : ℝ) ≤ (↑(max (N₀ + 1) j) : ℝ) := by exact_mod_cast
      (show 1 ≤ max (N₀ + 1) j by omega)
    exact ⟨hx, by linarith only [ht, mul_le_mul_of_nonneg_left hpos hK]⟩
  obtain ⟨γ₀,h₀,h₁,H⟩ := hnum.and (forSmall_basic D hp hq hq' one_pos 0)
  refine ⟨γ₀,h₀,h₁,?_⟩
  intro γ hγ hγ' s C hs hCL n hn N₀ d hd i j l hi hij hj hl x Z
  obtain ⟨H₁,H₂,_,H₃,_⟩ := H γ hγ hγ' hs
  obtain ⟨hx,hk⟩ := H₁ hCL n hn N₀ d hd
  have hdn : 0 < d := by obtain ⟨_,_,_,rfl⟩ := hd; omega
  have h₀ : 1 < x ^ (7 * D.r) :=
    Real.one_lt_rpow hx (by linarith only [D.two_le_r])
  refine ⟨h₀.trans_le (le_mul_of_one_le_right (one_pos.trans h₀).le
    (one_le_pow₀ (Nat.one_le_cast.2 hL.le))), fun b hb ↦ ?_⟩
  have he := (H₂ (i - 1) (by omega)).2.2.1
  have hdepth : K * (((n - (n - d) : ℕ) : ℝ) + 1) ≤ ch * x :=
    le_trans (mul_le_mul_of_nonneg_left (add_le_add_left (Nat.cast_le.2
      (show n - (n - d) ≤ d by omega)) _) hK) hk
  unfold K at hdepth
  rw [← hCL] at hdepth
  unfold Z
  rw [← hCL]
  exact transport_radius_le hs hi hij hj hl (by omega) hn he
    (H₃ _ _ (by omega) hn) hc hB hx.le hdepth hb

/-- The cost of the smaller disc. With `A ℓ^(5r) L^(5(h-l))`
for the bounds in layer `l`, the changes sum to at most `2 A ℓ^(-2r)`. -/
theorem sum_attached_with_boundary {L h : ℕ} (hL : 2 ≤ L)
    {ι : Type*} (S : Finset ι) (layer : ι → ℕ) (v : ι → ℂ → ℂ) (B : ι → ℝ)
    {A x r : ℝ} (hA : 0 ≤ A) (hx : 1 < x) (hr : 0 < r) (hl : ∀ i ∈ S, layer i ≤ h)
    (hc : ∀ l ≤ h, ∑ i ∈ S with layer i = l, B i ≤ A * x ^ (5 * r) * (L : ℝ) ^ (5 * (h - l))) :
    let Z := fun i ↦ x ^ (7 * r) * (L : ℝ) ^ (8 * (h - layer i))
    (∀ i ∈ S, AnalyticOnNhd ℂ (v i) (ball 0 (Z i))) →
    (∀ i ∈ S, ∀ z ∈ ball (0 : ℂ) (Z i), ‖v i z - v i 0‖ ≤ B i) →
    ‖(∑ i ∈ S, v i 1) - ∑ i ∈ S, v i 0‖ ≤ 2 * A * x ^ (-(2 * r)) := by
  intro Z ha hv
  have hL' : (2 : ℝ) ≤ L := by exact_mod_cast hL
  have hL₀ := zero_lt_two.trans_le hL'
  have hx₀ := one_pos.trans hx
  have hm : ∀ i ∈ S, layer i ∈ range (h + 1) := fun i hi ↦ mem_range.2 (Nat.lt_succ_of_le (hl i hi))
  have hZ : ∀ i, 1 < Z i := fun i ↦
    (Real.one_lt_rpow hx (by positivity : 0 < 7 * r)).trans_le
      (le_mul_of_one_le_right (by positivity) (one_le_pow₀ (one_le_two.trans hL')))
  rw [← sum_sub_distrib, ← sum_fiberwise_of_maps_to hm]
  refine (norm_sum_le ..).trans (le_trans (b := ∑ l ∈ range (h + 1),
    A * x ^ (-(2 * r)) * (1 / 2) ^ (h - l)) (sum_le_sum fun l hl' ↦ ?_) ?_)
  · let d := h - l
    refine (norm_sum_le ..).trans (le_trans (b := ∑ i ∈ S with layer i = l,
      B i / (x ^ (7 * r) * (L : ℝ) ^ (8 * d))) (sum_le_sum fun i hi ↦ ?_) ?_)
    · obtain ⟨hi',e⟩ := mem_filter.1 hi
      have h1 : (1 : ℂ) ∈ ball 0 (Z i) := by simpa [mem_ball_zero_iff] using hZ i
      have hb := Complex.norm_sub_le_div_mul_norm_sub_of_mapsTo_ball_of_mem_closedBall
        (ha i hi').differentiableOn (hv i hi') (ball_subset_closedBall h1) (hv i hi' _ h1)
      simpa [Z,e,d] using hb
    rw [← sum_div]
    refine (div_le_div_of_nonneg_right (hc l (Nat.le_of_lt_succ (mem_range.1 hl')))
      (by positivity)).trans ?_
    have hpow : (2 : ℝ) ^ d * (L : ℝ) ^ (5 * d) ≤ (L : ℝ) ^ (8 * d) := by
      refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ zero_le_two hL' _) (by positivity)).trans ?_
      rw [← pow_add]
      exact pow_le_pow_right₀ (one_le_two.trans hL') (by omega)
    have hr' : x ^ (5 * r) = x ^ (-(2 * r)) * x ^ (7 * r) := by
      rw [← Real.rpow_add hx₀]; congr 1; ring
    rw [hr', one_div, inv_pow, ← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity)]
    have ht := mul_le_mul_of_nonneg_left hpow
      (by positivity : 0 ≤ A * x ^ (-(2 * r)) * x ^ (7 * r))
    unfold d at ht ⊢
    linarith only [ht]
  · have he := sum_range_reflect (fun j ↦ (1 / 2 : ℝ) ^ j) (h + 1)
    rw [Nat.add_sub_cancel] at he
    rw [← mul_sum, he]
    exact (mul_le_mul_of_nonneg_left (sum_geometric_two_le _) (by positivity)).trans_eq (by ring)

/-- Size of the move in part (4), in the units needed by
`forSmall_transport_radius`. The three summands represent the gain in spacing,
the response of the label data to the coordinates and the contribution
from outside the old region. The exponent `p` absorbs any fixed powers of
the logarithm in the coordinate and radius bounds. -/
theorem forSmall_move_size (D : ThresholdData) {L : ℕ} (hL : 1 < L)
    {K δ : ℝ} (hK : 1 ≤ K) (hδ : 0 < δ) (p : ℝ) :
    ForSmall D fun s C => C.L = L → ∀ n ≤ C.k, ∀ N₀ d, s.IsDepth D C n N₀ d →
      let x := logInv (s.ĝ n)
      let g := s.ĝ n
      g * x ^ D.q₁ * ((L : ℝ) ^ d)⁻¹ +
        K ^ (d + 1) * (g * x ^ p) * Real.sqrt g +
        Real.exp (-(δ * C.R (n - d + 1))) ≤
        3 * g * x ^ (-(D.p₀ + 7 * D.r + 1)) := by
  let a := { D with γ := 1 / 2, γ_pos := by norm_num : ThresholdData }.admissibleConstants
  let q := D.p₀ + 7 * D.r + 1
  obtain ⟨u,_,hu⟩ := a.exists_eventually_pow_depth_succ_le hL hK
  have ht := AdmissibleConstants.eventually_rpow_mul_sqrt_le
    (u * 2 + p + q) zero_le_one one_pos
  refine forSmall_of_eventually D ?_
  filter_upwards [hu, a.eventually_forall_ref ht,
    a.eventually_forall_log_ref (((eventually_ge_atTop 1).and (eventually_ge_atTop (1 / δ))).and
      (eventually_radius_le q one_pos))] with γ hpow hsmall hall S ĝ hs hg hSL n hn N₀ d hd
  obtain ⟨⟨hx,hδx⟩,hexp⟩ := hall hs hg n hn
  have h' : (S.stepNumbers ĝ).IsDepth D S.toCubeSystem n (S.depthStart n) (S.depth a ĝ n) :=
    ParameterSystem.isDepth_stepNumbers (a := a) (N₀ := N₀) hd.1.1 (one_pos.trans_le hx)
  obtain ⟨h₀,j,hj,he⟩ := hd
  obtain ⟨h₁,k,hk,heq⟩ := h'
  have hd : d = S.depth a ĝ n := by rw [he, heq, h₀.unique h₁, hj.unique hk]
  let x := Real.log (ĝ n ^ (-2 : ℤ))
  let g := ĝ n
  have hx₀ : 0 < x := one_pos.trans_le hx
  have hg₀ : 0 < g := hs.ref_pos hn
  have hL' : (1 : ℝ) ≤ L := Nat.one_le_cast.2 hL.le
  have hd' : ((L : ℝ) ^ d)⁻¹ ≤ x ^ (-D.ν) := by
    have h : ((S.L : ℝ) ^ j)⁻¹ ≤ logInv (ĝ n) ^ (-D.ν) := hj.1
    rw [hSL, logInv_eq_log_zpow] at h
    exact (inv_anti₀ (by positivity) (pow_le_pow_right₀ hL' (by omega : j ≤ d))).trans h
  have hfirst : g * x ^ D.q₁ * ((L : ℝ) ^ d)⁻¹ ≤ g * x ^ (-q) := by
    refine (mul_le_mul_of_nonneg_left hd' (by positivity : 0 ≤ g * x ^ D.q₁)).trans_eq ?_
    rw [mul_assoc, ← Real.rpow_add hx₀, show D.q₁ + -D.ν = -q by unfold q ThresholdData.ν; ring]
  have hsecond : K ^ (d + 1) * (g * x ^ p) * Real.sqrt g ≤ g * x ^ (-q) := by
    have hu' := hpow hs hg hSL n hn
    rw [← hd] at hu'
    have hsm : x ^ (u * 2 + p + q) * Real.sqrt g ≤ 1 := by
      simpa only [one_mul] using hsmall hs hg n hn
    calc
      _ ≤ (x ^ u) ^ 2 * (g * x ^ p) * Real.sqrt g := by gcongr
      _ = (g * x ^ (-q)) * (x ^ (u * 2 + p + q) * Real.sqrt g) := by
        rw [Real.rpow_add hx₀ _ q, Real.rpow_add hx₀ _ p, Real.rpow_mul hx₀.le,
          Real.rpow_two, Real.rpow_neg hx₀.le]
        field_simp
      _ ≤ _ := mul_le_of_le_one_right (by positivity) hsm
  have hthird : Real.exp (-(δ * S.R (n - d + 1))) ≤ g * x ^ (-q) := by
    have hn₀ := h₀.1.1
    have hn₁ := h₀.1.2.1
    have hR : x ^ 2 ≤ (S.R (n - d + 1) : ℝ) := by
      rw [← Real.rpow_two]
      exact (Real.rpow_le_rpow_of_exponent_le hx a.two_le_r).trans
        ((hs.log_rpow_le_R hn).trans (Nat.cast_le.2 (S.R_anti (by omega) hn)))
    have hscale : x ≤ δ * S.R (n - d + 1) := by
      have hv : 1 ≤ δ * x := (div_le_iff₀' hδ).1 hδx
      refine le_trans ?_ (mul_le_mul_of_nonneg_left hR hδ.le)
      rw [sq, ← mul_assoc]
      exact le_mul_of_one_le_left hx₀.le hv
    have hg' : g = Real.exp (-(1 / 2) * x) := by
      simpa only [logInv_eq_log_zpow] using eq_exp_logInv hg₀
    have hgq : g ≤ x ^ (-q) := by
      rw [hg', Real.rpow_neg hx₀.le, ← one_div, le_div_iff₀ (by positivity)]
      exact hexp
    refine (Real.exp_le_exp.2 (neg_le_neg hscale)).trans (le_trans ?_
      (mul_le_mul_of_nonneg_left hgq hg₀.le))
    rw [hg', ← Real.exp_add, show -(1 / 2) * x + -(1 / 2) * x = -x by ring]
  dsimp only [ParameterSystem.stepNumbers]
  rw [logInv_eq_log_zpow]
  exact (add_le_add (add_le_add hfirst hsecond) hthird).trans_eq
    (by unfold q g x; ring)

/-- With the counts of the boundary and relic terms, the sum on the
transport discs is less than any fixed positive number for small couplings. -/
theorem forSmall_old_layers (D : ThresholdData) {L : ℕ} (hL : 1 < L)
    {A ε : ℝ} (hA : 0 ≤ A) (hε : 0 < ε) :
    ForSmall D fun s C => C.L = L → ∀ n ≤ C.k, ∀ N₀ d, s.IsDepth D C n N₀ d →
      let h := n - d
      let x := logInv (s.ĝ n)
      ∀ {ι : Type} (S : Finset ι) (layer : ι → ℕ) (v : ι → ℂ → ℂ) (B : ι → ℝ),
      (∀ i ∈ S, layer i ≤ h) →
      (∀ l ≤ h, ∑ i ∈ S with layer i = l, B i ≤
        A * (L * C.R (h + 1) : ℝ) ^ 5 * (L : ℝ) ^ (5 * (h - l + 1))) →
      let Z := fun i ↦ x ^ (7 * D.r) * (L : ℝ) ^ (8 * (h - layer i))
      (∀ i ∈ S, AnalyticOnNhd ℂ (v i) (ball 0 (Z i))) →
      (∀ i ∈ S, ∀ z ∈ ball (0 : ℂ) (Z i), ‖v i z - v i 0‖ ≤ B i) →
      ‖(∑ i ∈ S, v i 1) - ∑ i ∈ S, v i 0‖ ≤ ε := by
  let a := { D with γ := 1 / 2, γ_pos := by norm_num : ThresholdData }.admissibleConstants
  let K := A * ((L : ℝ) * L ^ 2) ^ 5 * L ^ 5
  have hr : 0 < D.r := zero_lt_two.trans_le D.two_le_r
  have hsmall : ∀ᶠ x : ℝ in atTop, 2 * K * x ^ (-(2 * D.r)) ≤ ε := by
    have h := (tendsto_rpow_neg_atTop (by positivity : 0 < 2 * D.r)).const_mul (2 * K)
    rw [mul_zero] at h
    exact h.eventually_le_const hε
  refine forSmall_of_eventually D ?_
  filter_upwards [a.eventually_R_le_sq_mul_log_rpow hL,
    a.eventually_forall_log_ref ((eventually_gt_atTop 1).and hsmall)]
    with γ hR hall C ĝ hs hg hCL n hn N₀ d hd
  intro h x ι S layer v B hl hc Z ha hv
  obtain ⟨hx, hsm⟩ := hall hs hg n hn
  have hx' : 1 < x := by simpa only [x, ParameterSystem.stepNumbers_ĝ, logInv_eq_log_zpow] using hx
  have hx₀ := one_pos.trans hx'
  have h' : (C.stepNumbers ĝ).IsDepth D C.toCubeSystem n (C.depthStart n) (C.depth a ĝ n) :=
    ParameterSystem.isDepth_stepNumbers (a := a) (N₀ := N₀) hd.1.1 (one_pos.trans hx)
  have hn₀ := hd.1.1.1
  have hn₁ := hd.1.1.2.1
  obtain ⟨h₀, j, hj, he⟩ := hd
  obtain ⟨h₁, k, hk, heq⟩ := h'
  have he' : d = C.depth a ĝ n := by rw [he,heq,h₀.unique h₁,hj.unique hk]
  have hr' : (C.R (h + 1) : ℝ) ≤ L ^ 2 * x ^ D.r := by
    unfold h x
    rw [ParameterSystem.stepNumbers_ĝ, logInv_eq_log_zpow]
    exact hR hs hg hCL n hn _ (by omega) (by omega)
  have hcount : ∀ l ≤ h, ∑ i ∈ S with layer i = l, B i ≤
      K * x ^ (5 * D.r) * (L : ℝ) ^ (5 * (h - l)) := by
    intro l hle
    refine (hc l hle).trans ?_
    calc
      _ ≤ A * ((L : ℝ) * (L ^ 2 * x ^ D.r)) ^ 5 * (L : ℝ) ^ (5 * (h - l + 1)) := by gcongr
      _ = _ := by
        rw [Nat.mul_add, pow_add, mul_comm 5 D.r, Real.rpow_mul hx₀.le D.r, Real.rpow_ofNat]
        unfold K
        ring
  refine (sum_attached_with_boundary hL S layer v B (by unfold K; positivity)
    hx' hr hl hcount ha hv).trans ?_
  simpa only [x, ParameterSystem.stepNumbers_ĝ, logInv_eq_log_zpow] using hsm

end LumpedOscillation

end CoreLean.WilsonLoop

end
