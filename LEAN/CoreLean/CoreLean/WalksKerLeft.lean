/-
The kernel of the inverse applied after an operator, from the expansion on the left (BALABAN_CORE.tex,
`lem:domain-difference`(i): "the bound of `G'𝒟` from those of `G'^T_ω𝒟`"): with the locality on the left,
`h_□G'_□Δ'_𝖺h_□ = h_□²`, and `Σ_□h_□² = 1`, `G'_0Δ'_𝖺 = I - R̃` with `R̃ = -Σ_□h_□G'_□K'(h_□)`, the sum of the
transposed factors `E'_□ = h_□G'_□K'(h_□)` with the sign; so `G' = (Σ_nR̃ⁿ)G'_0` when `‖R̃‖ < 1`, and
`G'A = Σ_nR̃ⁿ(G'_0A)`: the kernel of `G'_0A = Σ_□F_□A` (a point in at most `48` cubes) composed with the powers of
`R̃` (a walk on one cube, `walk_bound`), the block constant `b_F(y')` of the inner point compared with `b_F(y)` at the
cost of the rate `ε`.

* `Rl`, `first_remainder_left`, `series_left`;
* `Rl_kernel`, `Rl_norm_le`, `G0A_kernel`;
* `inverse_kernel_left`.
-/
module

public import CoreLean.WalksKer

@[expose] public section

open Finset Filter Topology

noncomputable section

namespace CoreLean
namespace WalksG

section AlgebraLeft

variable {R : Type*} [Ring R] {D : Type*} [Fintype D]

/-- `R̃ = -Σ_□h_□G'_□K'(h_□)`. -/
def Rl (Δ : R) (h G : D → R) : R := -∑ q, h q * G q * Kp Δ (h q)

/-- **`G'_0Δ'_𝖺 = I - R̃`**, from the locality on the left and `Σ_□h_□² = 1`. -/
theorem first_remainder_left (Δ : R) (h G : D → R) (hloc : ∀ q, h q * G q * Δ * h q = h q * h q)
    (hpart : ∑ q, h q * h q = 1) : G0 h G * Δ = 1 - Rl Δ h G := by
  simp only [G0, Rl, Finset.sum_mul, Kp, sub_neg_eq_add]
  rw [← hpart, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [← hloc q]
  noncomm_ring

end AlgebraLeft

section SeriesLeft

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  {D : Type*} [Fintype D]

/-- **The expansion on the left**: if `‖R̃‖ < 1`, then `Δ'_𝖺` is invertible and `G' = (Σ_{n≥0}R̃ⁿ)G'_0`. -/
theorem series_left (Δ : V →L[ℂ] V) (h G : D → V →L[ℂ] V) (hloc : ∀ q, h q * G q * Δ * h q = h q * h q)
    (hpart : ∑ q, h q * h q = 1) (hR : ‖Rl Δ h G‖ < 1) :
    IsUnit Δ ∧ Ring.inverse Δ = (∑' n : ℕ, Rl Δ h G ^ n) * G0 h G := by
  have hsum : Summable fun n : ℕ => Rl Δ h G ^ n := summable_geometric_of_norm_lt_one hR
  have hinv := (WalkProduct.one_sub_inverse (Rl Δ h G) hsum).1
  have hleft : ((∑' n : ℕ, Rl Δ h G ^ n) * G0 h G) * Δ = 1 := by
    rw [mul_assoc, first_remainder_left Δ h G hloc hpart, hinv]
  obtain ⟨-, hright⟩ := isUnit_of_mul_eq_one hleft
  let u : (V →L[ℂ] V)ˣ := ⟨Δ, (∑' n : ℕ, Rl Δ h G ^ n) * G0 h G, hright, hleft⟩
  exact ⟨u.isUnit, Ring.inverse_unit u⟩

end SeriesLeft

section KerLeft

variable {β : Type*} [Fintype β] [DecidableEq β] {D : Type*} [Fintype D]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  {nrm : V → β → ℝ} {pts : D → Finset β} {d : β → β → ℝ} {δ : ℝ}

/-- **The kernel of `R̃`**, a point in at most `48` cubes. -/
lemma Rl_kernel (hn : ∀ v y, 0 ≤ nrm v y) (hsub : ∀ (g : D → V) (y : β), nrm (∑ q, g q) y ≤ ∑ q, nrm (g q) y)
    (hneg : ∀ v y, nrm (-v) y = nrm v y) (Δ : V →L[ℂ] V) (h G : D → V →L[ℂ] V) {b : ℝ} (hb : 0 ≤ b)
    (hE : ∀ q, FBound nrm d δ (⇑(h q * G q * Kp Δ (h q))) (pts q) fun _ => b)
    (hcount : ∀ y, (Finset.univ.filter fun q => y ∈ pts q).card ≤ 48) :
    FBound nrm d δ (⇑(Rl Δ h G)) Finset.univ fun _ => 48 * b := fun μ y => by
  refine ⟨fun hy => absurd (Finset.mem_univ y) hy, fun _ => ?_⟩
  have hR : Rl Δ h G μ = -∑ q, (h q * G q * Kp Δ (h q)) μ := by
    simp only [Rl, ContinuousLinearMap.neg_apply, ContinuousLinearMap.coe_sum', Finset.sum_apply]
  rw [hR, hneg]
  exact (hsub _ y).trans (remainder_kernel hn (fun q => ⇑(h q * G q * Kp Δ (h q))) hb hE μ y (hcount y))

/-- `‖R̃‖ ≤ 48bc`. -/
lemma Rl_norm_le (hn : ∀ v y, 0 ≤ nrm v y) (hle : ∀ v y, nrm v y ≤ ‖v‖)
    (hsup : ∀ v C, 0 ≤ C → (∀ y, nrm v y ≤ C) → ‖v‖ ≤ C)
    (hsub : ∀ (g : D → V) (y : β), nrm (∑ q, g q) y ≤ ∑ q, nrm (g q) y) (hneg : ∀ v y, nrm (-v) y = nrm v y)
    (Δ : V →L[ℂ] V) (h G : D → V →L[ℂ] V) {b c : ℝ} (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hE : ∀ q, FBound nrm d δ (⇑(h q * G q * Kp Δ (h q))) (pts q) fun _ => b)
    (hcount : ∀ y, (Finset.univ.filter fun q => y ∈ pts q).card ≤ 48)
    (hsum : ∀ y, ∑ y', Real.exp (-(δ * d y y')) ≤ c) :
    ‖Rl Δ h G‖ ≤ 48 * b * c := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => hsup _ _ (by positivity) fun y => ?_
  refine ((Rl_kernel hn hsub hneg Δ h G hb hE hcount v y).2 (Finset.mem_univ _)).trans ?_
  have hS : ∑ y' ∈ Finset.univ, Real.exp (-(δ * d y y')) * nrm v y' ≤ c * ‖v‖ :=
    calc ∑ y' ∈ Finset.univ, Real.exp (-(δ * d y y')) * nrm v y' ≤ ∑ y', Real.exp (-(δ * d y y')) * ‖v‖ :=
          Finset.sum_le_sum fun y' _ => mul_le_mul_of_nonneg_left (hle v y') (Real.exp_pos _).le
      _ = (∑ y', Real.exp (-(δ * d y y'))) * ‖v‖ := by rw [Finset.sum_mul]
      _ ≤ c * ‖v‖ := mul_le_mul_of_nonneg_right (hsum y) (norm_nonneg _)
  calc 48 * b * ∑ y' ∈ Finset.univ, Real.exp (-(δ * d y y')) * nrm v y' ≤ 48 * b * (c * ‖v‖) :=
        mul_le_mul_of_nonneg_left hS (by positivity)
    _ = 48 * b * c * ‖v‖ := by ring

/-- **The kernel of `G'_0A = Σ_□F_□A`**, a point in at most `48` cubes. -/
lemma G0A_kernel (hn : ∀ v y, 0 ≤ nrm v y) (hsub : ∀ (g : D → V) (y : β), nrm (∑ q, g q) y ≤ ∑ q, nrm (g q) y)
    (A : V →L[ℂ] V) (h G : D → V →L[ℂ] V) {bF : β → ℝ} (hbF : ∀ y, 0 ≤ bF y)
    (hF : ∀ q, FBound nrm d δ (fun v => (h q * G q * h q) (A v)) (pts q) bF)
    (hcount : ∀ y, (Finset.univ.filter fun q => y ∈ pts q).card ≤ 48) (μ : V) (y : β) :
    nrm (G0 h G (A μ)) y ≤ 48 * bF y * ∑ z, Real.exp (-(δ * d y z)) * nrm μ z := by
  have hG : G0 h G (A μ) = ∑ q, (h q * G q * h q) (A μ) := by
    simp only [G0, ContinuousLinearMap.coe_sum', Finset.sum_apply]
  rw [hG]
  refine (hsub _ y).trans ?_
  set S := ∑ z, Real.exp (-(δ * d y z)) * nrm μ z
  have hS : 0 ≤ S := Finset.sum_nonneg fun _ _ => mul_nonneg (Real.exp_pos _).le (hn _ _)
  rw [← Finset.sum_filter_of_ne (p := fun q => y ∈ pts q) fun q _ hq => by
    by_contra h'; exact hq ((hF q μ y).1 h')]
  calc ∑ q ∈ Finset.univ.filter (fun q => y ∈ pts q), nrm ((h q * G q * h q) (A μ)) y
      ≤ ∑ q ∈ Finset.univ.filter (fun q => y ∈ pts q), bF y * S := by
        refine Finset.sum_le_sum fun q hq => ((hF q μ y).2 (Finset.mem_filter.mp hq).2).trans ?_
        exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          fun _ _ _ => mul_nonneg (Real.exp_pos _).le (hn _ _)) (hbF y)
    _ = (Finset.univ.filter fun q => y ∈ pts q).card * (bF y * S) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ 48 * (bF y * S) := mul_le_mul_of_nonneg_right (by exact_mod_cast hcount y) (mul_nonneg (hbF y) hS)
    _ = 48 * bF y * S := by ring
/-- **The kernel of `G'A`** from the expansion on the left: with the bounds `b_F` of the last factors `F_□A`, `b` of
the transposed factors `E'_□`, `48bc ≤ ½`, `b_F(y') ≤ L_rb_F(y)e^{εd(y, y')}`, `L_r ≥ 1`, and `ε ≤ δ/4`,
`[G'Aμ]_y ≤ 2·48²L_rb_F(y)Σ_ze^{-(δ/4)d(y, z)}[μ]_z`. -/
theorem inverse_kernel_left (Δ : V →L[ℂ] V) (A : V →L[ℂ] V) (h G : D → V →L[ℂ] V)
    (hloc : ∀ q, h q * G q * Δ * h q = h q * h q) (hpart : ∑ q, h q * h q = 1) (hn : ∀ v y, 0 ≤ nrm v y)
    (hle : ∀ v y, nrm v y ≤ ‖v‖) (hsup : ∀ v C, 0 ≤ C → (∀ y, nrm v y ≤ C) → ‖v‖ ≤ C)
    (hsub : ∀ (g : D → V) (y : β), nrm (∑ q, g q) y ≤ ∑ q, nrm (g q) y)
    (hsub2 : ∀ v w y, nrm (v + w) y ≤ nrm v y + nrm w y) (hneg : ∀ v y, nrm (-v) y = nrm v y)
    (hd : ∀ y y', 0 ≤ d y y') (hd_tri : ∀ x y z, d x z ≤ d x y + d y z) (hd_symm : ∀ x y, d x y = d y x)
    (hδ : 0 < δ) {bF : β → ℝ} (hbF : ∀ y, 0 ≤ bF y) {b c Lr ε : ℝ} (hb : 0 ≤ b) (hc : 0 ≤ c) (hLr : 1 ≤ Lr)
    (hε : 0 ≤ ε) (hεδ : ε ≤ δ / 4)
    (hF : ∀ q, FBound nrm d δ (fun v => (h q * G q * h q) (A v)) (pts q) bF)
    (hE : ∀ q, FBound nrm d δ (⇑(h q * G q * Kp Δ (h q))) (pts q) fun _ => b)
    (hcount : ∀ y, (Finset.univ.filter fun q => y ∈ pts q).card ≤ 48)
    (hsum : ∀ x, ∑ z, Real.exp (-(δ / 2 * d x z)) ≤ c) (hsmall : 48 * b * c ≤ 1 / 2)
    (hratio : ∀ y y', bF y' ≤ Lr * bF y * Real.exp (ε * d y y')) (μ : V) (y : β) :
    nrm (Ring.inverse Δ (A μ)) y ≤ 2 * (48 * 48 * Lr) * bF y * ∑ z, Real.exp (-(δ / 4 * d y z)) * nrm μ z := by
  have hsumδ : ∀ y, ∑ y', Real.exp (-(δ * d y y')) ≤ c := fun y =>
    (Finset.sum_le_sum fun y' _ => Real.exp_le_exp.mpr (by nlinarith [hd y y'])).trans (hsum y)
  have hR := Rl_norm_le hn hle hsup hsub hneg Δ h G hb hc hE hcount hsumδ
  have hR1 : ‖Rl Δ h G‖ < 1 := lt_of_le_of_lt hR (by linarith)
  rw [(series_left Δ h G hloc hpart hR1).2]
  have hsumR : Summable fun n : ℕ => Rl Δ h G ^ n := summable_geometric_of_norm_lt_one hR1
  have hRk := Rl_kernel hn hsub hneg Δ h G hb hE hcount
  set μ' := G0 h G (A μ) with hμ'
  set S := ∑ z, Real.exp (-(δ / 4 * d y z)) * nrm μ z with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun _ _ => mul_nonneg (Real.exp_pos _).le (hn _ _)
  have hbFy := hbF y
  -- the inner sum: `Σ_{y'}e^{-(δ/2)d(y, y')}[μ']_{y'} ≤ 48L_rcb_F(y)S`
  have hinner : ∑ y', Real.exp (-(δ / 2 * d y y')) * nrm μ' y' ≤ 48 * Lr * c * bF y * S := by
    have h1 : ∀ y', Real.exp (-(δ / 2 * d y y')) * nrm μ' y' ≤
        48 * Lr * bF y * ∑ z, Real.exp (-(δ / 4 * d y z)) * (Real.exp (-(δ / 2 * d y' z)) * nrm μ z) :=
      fun y' => by
        have hk := G0A_kernel hn hsub A h G hbF hF hcount μ y'
        calc Real.exp (-(δ / 2 * d y y')) * nrm μ' y'
            ≤ Real.exp (-(δ / 2 * d y y')) * (48 * bF y' * ∑ z, Real.exp (-(δ * d y' z)) * nrm μ z) :=
              mul_le_mul_of_nonneg_left hk (Real.exp_pos _).le
          _ ≤ Real.exp (-(δ / 2 * d y y')) * (48 * (Lr * bF y * Real.exp (ε * d y y')) *
                ∑ z, Real.exp (-(δ * d y' z)) * nrm μ z) := by
              gcongr
              · exact Finset.sum_nonneg fun _ _ => mul_nonneg (Real.exp_pos _).le (hn _ _)
              · exact hratio y y'
          _ = 48 * Lr * bF y * ∑ z, (Real.exp (-(δ / 2 * d y y')) * Real.exp (ε * d y y') *
                Real.exp (-(δ * d y' z))) * nrm μ z := by
              simp only [Finset.mul_sum]
              refine Finset.sum_congr rfl fun z _ => by ring
          _ ≤ 48 * Lr * bF y * ∑ z, Real.exp (-(δ / 4 * d y z)) * (Real.exp (-(δ / 2 * d y' z)) * nrm μ z) := by
              refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun z _ => ?_) (by positivity)
              rw [← mul_assoc]
              refine mul_le_mul_of_nonneg_right ?_ (hn _ _)
              rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
              refine Real.exp_le_exp.2 ?_
              have t1 := hd_tri y y' z
              have t2 := hd y y'
              have t3 := hd y' z
              nlinarith
    calc ∑ y', Real.exp (-(δ / 2 * d y y')) * nrm μ' y'
        ≤ ∑ y', 48 * Lr * bF y * ∑ z, Real.exp (-(δ / 4 * d y z)) * (Real.exp (-(δ / 2 * d y' z)) * nrm μ z) :=
          Finset.sum_le_sum fun y' _ => h1 y'
      _ = 48 * Lr * bF y * ∑ z, Real.exp (-(δ / 4 * d y z)) * nrm μ z *
            ∑ y', Real.exp (-(δ / 2 * d z y')) := by
          rw [← Finset.mul_sum, Finset.sum_comm]
          congr 1
          refine Finset.sum_congr rfl fun z _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun y' _ => ?_
          rw [hd_symm y' z]; ring
      _ ≤ 48 * Lr * bF y * ∑ z, Real.exp (-(δ / 4 * d y z)) * nrm μ z * c := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun z _ =>
            mul_le_mul_of_nonneg_left (hsum z) (mul_nonneg (Real.exp_pos _).le (hn _ _))) (by positivity)
      _ = 48 * Lr * c * bF y * S := by rw [hS, ← Finset.sum_mul]; ring
  -- each power of `R̃` as a walk on one cube
  have hterm : ∀ n : ℕ, nrm ((Rl Δ h G ^ n) μ') y ≤ 48 * 48 * Lr * bF y * (48 * b * c) ^ n * S := fun n => by
    rcases n with _ | m
    · simp only [pow_zero, ContinuousLinearMap.one_apply, mul_one]
      calc nrm μ' y ≤ 48 * bF y * ∑ z, Real.exp (-(δ * d y z)) * nrm μ z := G0A_kernel hn hsub A h G hbF hF hcount μ y
        _ ≤ 48 * bF y * S := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_right
              (Real.exp_le_exp.2 (by nlinarith [hd y z])) (hn _ _)) (by positivity)
        _ ≤ 48 * 48 * Lr * bF y * S := by
            have : 48 * bF y * S ≤ 48 * 48 * Lr * bF y * S := by
              have h48 : (48 : ℝ) ≤ 48 * 48 * Lr := by nlinarith
              exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h48 hbFy) hS0
            exact this
    · have hw := walk_bound (nrm := nrm) (pts := fun (_ : Unit) => (Finset.univ : Finset β)) (d := d) hn hd hδ
        (fun (_ : Unit) => ⇑(Rl Δ h G)) (fun (_ : Unit) => ⇑(Rl Δ h G)) (fun _ => by positivity)
        (by positivity : (0 : ℝ) ≤ 48 * b) (fun _ => hRk) (fun _ => hRk) hsum () (List.replicate m ()) μ' y
        (fun y' => d y y') (fun y' _ => IsLow_dist (fun _ => Finset.univ) hd_tri _ y y')
      rw [applyE_replicate] at hw
      simp only [List.length_replicate] at hw
      rw [pow_succ', ContinuousLinearMap.mul_apply]
      refine hw.trans ?_
      calc 48 * b * (48 * b * c) ^ m * ∑ y' ∈ Finset.univ, Real.exp (-(δ / 2 * d y y')) * nrm μ' y'
          ≤ 48 * b * (48 * b * c) ^ m * (48 * Lr * c * bF y * S) :=
            mul_le_mul_of_nonneg_left hinner (by positivity)
        _ = 48 * 48 * Lr * bF y * (48 * b * c) ^ m * (b * c) * S := by ring
        _ ≤ 48 * 48 * Lr * bF y * (48 * b * c) ^ (m + 1) * S := by
            have h0 : 0 ≤ 48 * 48 * Lr * bF y * (48 * b * c) ^ m * (b * c) * S := by positivity
            rw [pow_succ]
            nlinarith
  have hq : 0 ≤ 48 * b * c := by positivity
  have hq1 : 48 * b * c < 1 := by linarith
  have hgeom : Summable fun n : ℕ => 48 * 48 * Lr * bF y * (48 * b * c) ^ n * S :=
    ((summable_geometric_of_lt_one hq hq1).mul_left (48 * 48 * Lr * bF y)).mul_right S
  have happ : ((∑' n : ℕ, Rl Δ h G ^ n) * G0 h G) (A μ) = ∑' n : ℕ, (Rl Δ h G ^ n) μ' := by
    rw [ContinuousLinearMap.mul_apply]
    exact (ContinuousLinearMap.apply ℂ V μ').map_tsum hsumR
  have hsumv : Summable fun n : ℕ => (Rl Δ h G ^ n) μ' := hsumR.mapL (ContinuousLinearMap.apply ℂ V μ')
  rw [happ]
  refine (nrm_tsum_le nrm hn hsub2 hneg hle _ hsumv y _ hgeom hterm).trans ?_
  rw [tsum_mul_right, tsum_mul_left, tsum_geometric_of_lt_one hq hq1]
  have h2 : (1 - 48 * b * c)⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
  calc 48 * 48 * Lr * bF y * (1 - 48 * b * c)⁻¹ * S ≤ 48 * 48 * Lr * bF y * 2 * S := by gcongr
    _ = 2 * (48 * 48 * Lr) * bF y * S := by ring

end KerLeft

end WalksG
end CoreLean

end
