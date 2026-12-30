module

public import CoreLean.WilsonLoop.Core.BasePointSum
public import CoreLean.WilsonLoop.Proof.CellTermBound

/-!
# The terms of the coupling in the layers of a component

Core (`BALABAN_CORE.tex`), `prop:lower-scale-chain`, "The second family", the last part: the terms `-β^c_j A(φ_j h_z^{(j)}, U)` of the coupling at a field `U` which is regular inside a set.  The
term of a base point in the layer `i` is at most a multiple of `|β^c_j| (a_j/a_i)⁴`, so that the terms of all scales with their base points in the layers of a set `Y₀` are together at most
`∑_i N_i(Y₀) ∑_{j ≤ i} C |β^c_j|`.

* `CoreTerm.norm_sum_coupling_le`: the bound, for any numbers in the place of `β^c_j`.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices RetainedSmallField Blocks Cubes CubeGrid Label

variable {N : ℕ} [NeZero N] {C : CubeSystem} {G : GaugeGroup N} [CompactSpace G.carrier] {n : ℕ} (t : CoreTerm C G n)

/-- **The terms of the coupling in the layers of a set** (Core `prop:lower-scale-chain`, "The second family"): at a field `U` which is regular inside `Y` with the constant `ᾱ ≤ 1/(2√N)`, the terms
`b_j A(φ_j h_z, U)` with base points in the layers of `Y₀`, those of the scales `j < n` at a distance of at least `Ma_{n-1}` from the complement of `Y` and those of the scale `n` at plaquettes of at most `½ (a₀/a_n)²`, are together at most `∑_i N_i(Y₀) ∑_{j ≤ i} 24 L⁸ |b_j|`. -/
theorem CoreTerm.norm_sum_coupling_le (hf : t.label.Formation) (hR : ∀ i ≤ n, 24 ≤ C.R i) (hL : 13 ≤ C.L) {hG : G.LieInput} {Y Y₀ : Finset (Site C.size)} {ᾱ : ℝ} (hᾱ : 0 ≤ ᾱ)
    (hᾱN : Real.sqrt N * ᾱ ≤ 1 / 2) {U : GField G C.size} (hU : t.label.IsRegularInside hG Y ᾱ U) (b : Fin n → ℝ) {φ : ℕ → Site C.size → ℝ}
    (hφ : ∀ j : Fin n, t.label.IsCutoff (j + 1) (t.label.succ_le_k j) (φ (j + 1))) {𝒬 : ∀ j : Fin n, Finset (C.cells (j + 1) (t.label.succ_le_k j)).Idx}
    (h𝒬 : ∀ j : Fin n, ∀ z ∈ 𝒬 j, (j : ℕ) + 1 ≤ t.label.cellLayer (t.label.succ_le_k j) ((C.pi (j + 1) (t.label.succ_le_k j)).cubeOf ((C.cells (j + 1) (t.label.succ_le_k j)).centre z)) ∧
      (C.pi (j + 1) (t.label.succ_le_k j)).sites ((C.pi (j + 1) (t.label.succ_le_k j)).cubeOf ((C.cells (j + 1) (t.label.succ_le_k j)).centre z)) ⊆ Y₀)
    (hY : ∀ j : Fin n, (j : ℕ) + 1 < n → ∀ z ∈ 𝒬 j, ∀ y ∉ Y, 3 * (C.M * C.L ^ ((j : ℕ) + 1)) ≤ dinf ((C.cells (j + 1) (t.label.succ_le_k j)).centre z) y ∧
      ((j : ℕ) + 3 ≤ n → C.M * C.L ^ (n - 1) ≤ dinf ((C.pi (j + 1) (t.label.succ_le_k j)).centre ((C.pi (j + 1) (t.label.succ_le_k j)).cubeOf ((C.cells (j + 1) (t.label.succ_le_k j)).centre z))) y))
    (hlast : ∀ j : Fin n, (j : ℕ) + 1 = n → ∀ z ∈ 𝒬 j, ∀ x, φ (j + 1) x ≠ 0 → (C.cells (j + 1) (t.label.succ_le_k j)).hat z x ≠ 0 → ∀ μ ν : Fin 4, μ < ν →
      ‖((plaq U.toConfig μ ν x : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ 1 / 2 / ((C.cells (j + 1) (t.label.succ_le_k j)).side : ℝ) ^ 2) :
    ‖∑ j : Fin n, ∑ z ∈ 𝒬 j, (b j : ℂ) * weightedAction (φ (j + 1) * (C.cells (j + 1) (t.label.succ_le_k j)).hat z) U.toConfig‖ ≤
      ∑ i : Fin n, (∑ j : Fin n with j ≤ i, 24 * (C.L : ℝ) ^ 8 * |b j|) * (t.layerCount (i + 1) (t.label.succ_le_k i) Y₀ : ℝ) := by
  classical
  have hL0 : (0 : ℝ) < C.L := by exact_mod_cast C.L_pos
  have hL1 : (1 : ℝ) ≤ C.L := by exact_mod_cast C.L_pos
  have hN : 0 ≤ Real.sqrt N := Real.sqrt_nonneg _
  have hM1 : 1 ≤ C.M := Nat.pow_pos C.L_pos
  refine le_trans ?_ (t.sum_basePoints_le (fun j => by positivity) h𝒬)
  refine norm_sum_le_of_le _ fun j _ => norm_sum_le_of_le _ fun z hz => ?_
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = (C.pi (j + 1) (t.label.succ_le_k j)).cubeOf ((C.cells (j + 1) (t.label.succ_le_k j)).centre z) := ⟨_, rfl⟩
  have h1 := (h𝒬 j z hz).1
  have hYz := fun h => hY j h z hz
  have hzQ : dinf ((C.cells (j + 1) (t.label.succ_le_k j)).centre z) ((C.pi (j + 1) (t.label.succ_le_k j)).centre Q) ≤ C.M * C.L ^ ((j : ℕ) + 1) := by
    refine (mem_siteBox.1 (CubeGrid.sites_subset_siteBox Q (mem_sites.2 hQ.symm))).trans ?_
    rw [CubeSystem.pi_side]
    omega
  rw [← hQ] at h1 hYz ⊢
  obtain ⟨i, hi⟩ : ∃ i, i = t.label.cellLayer (t.label.succ_le_k j) Q := ⟨_, rfl⟩
  have hin : i ≤ n := hi ▸ t.label.topLayer_le _
  have hcen : (C.pi (j + 1) (t.label.succ_le_k j)).centre Q ∈ t.label.Ω i := hi ▸ Label.centre_mem_Ω_cellLayer
  rw [← hi] at h1 ⊢
  have hjn : (j : ℕ) + 1 ≤ n := j.2
  -- the scale `n`
  rcases hjn.eq_or_lt with hlt | hlt
  · have h2 := norm_weightedAction_mul_hat_le (hφ j).nonneg (hφ j).le_one (by norm_num) le_rfl (hlast j hlt z hz)
    rw [show i - ((j : ℕ) + 1) = 0 by omega, pow_zero, inv_one, one_pow, mul_one, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    refine (mul_le_mul_of_nonneg_left h2 (abs_nonneg _)).trans ?_
    have h3 : (1 : ℝ) ≤ (C.L : ℝ) ^ 8 := one_le_pow₀ hL1
    have h4 := mul_le_mul_of_nonneg_left h3 (abs_nonneg (b j))
    linarith only [h4]
  -- the unit of the regularity
  obtain ⟨p, hjp, hip, hpn, hp⟩ : ∃ p, (j : ℕ) + 1 ≤ p ∧ i ≤ p + 2 ∧ p ≤ n ∧ (p + 2 = i ∨ p = j + 1) := by
    rcases le_or_gt i ((j : ℕ) + 3) with h | h
    · exact ⟨j + 1, le_rfl, by omega, hjn, Or.inr rfl⟩
    · exact ⟨i - 2, by omega, by omega, by omega, Or.inl (by omega)⟩
  have hpow : C.L ^ ((j : ℕ) + 1) ≤ C.L ^ p := Nat.pow_le_pow_right C.L_pos hjp
  have hside : C.L ^ ((j : ℕ) + 1) ≤ C.M * C.L ^ ((j : ℕ) + 1) := Nat.le_mul_of_pos_left _ hM1
  have hside' : C.M * C.L ^ ((j : ℕ) + 1) ≤ C.M * C.L ^ p := Nat.mul_le_mul_left _ hpow
  have hpos : 0 < C.M * C.L ^ ((j : ℕ) + 1) := Nat.mul_pos hM1 (pow_pos C.L_pos _)
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = Real.sqrt N * ᾱ * ((C.L : ℝ) ^ ((j : ℕ) + 1) / (C.L : ℝ) ^ p) ^ 2 := ⟨_, rfl⟩
  have hr0 : 0 ≤ (C.L : ℝ) ^ ((j : ℕ) + 1) / (C.L : ℝ) ^ p := by positivity
  have hr1 : (C.L : ℝ) ^ ((j : ℕ) + 1) / (C.L : ℝ) ^ p ≤ 1 := (div_le_one (by positivity)).2 (pow_le_pow_right₀ hL1 hjp)
  have ha0 : 0 ≤ a := ha ▸ mul_nonneg (mul_nonneg hN hᾱ) (sq_nonneg _)
  have ha1 : a ≤ 1 / 2 := by
    rw [ha]
    exact (mul_le_of_le_one_right (mul_nonneg hN hᾱ) (pow_le_one₀ hr0 hr1)).trans hᾱN
  have h2 : ‖weightedAction (φ (j + 1) * (C.cells (j + 1) (t.label.succ_le_k j)).hat z) U.toConfig‖ ≤ 96 * a ^ 2 := by
    refine norm_weightedAction_mul_hat_le (hφ j).nonneg (hφ j).le_one ha0 ha1 fun x hx hx' μ ν hμν => ?_
    have hxz : dinf x ((C.cells (j + 1) (t.label.succ_le_k j)).centre z) ≤ C.L ^ ((j : ℕ) + 1) := (dinf_lt_of_hat_ne_zero hx').le.trans_eq (Scales.cells_side _ _)
    have hcor : ∀ y ∈ plaqCorners x μ ν, dinf y ((C.pi (j + 1) (t.label.succ_le_k j)).centre Q) ≤ 3 * (C.M * C.L ^ ((j : ℕ) + 1)) := fun y hy => by
      have k1 := dinf_le_one_of_mem_plaqCorners hμν.ne hy (mem_plaqCorners_self x μ ν)
      have k2 := dinf_triangle y x ((C.pi (j + 1) (t.label.succ_le_k j)).centre Q)
      have k3 := dinf_triangle x ((C.cells (j + 1) (t.label.succ_le_k j)).centre z) ((C.pi (j + 1) (t.label.succ_le_k j)).centre Q)
      omega
    obtain ⟨h3, -⟩ := hU p (by omega) hpn (plaqCorners x μ ν) (fun y hy => by
      rcases hp with hp | hp
      · refine t.label.mem_Ω_of_dinf_le (by omega) (t.label.toDomainSeq.Ω_anti (show p + 1 ≤ i by omega) hcen) ((hcor y hy).trans ?_)
        rw [mul_assoc]
        exact Nat.mul_le_mul (by norm_num) hside'
      · have hxΛ : x ∈ t.label.Λ (j + 1) := by_contra fun h => hx ((hφ j).eq_zero x h)
        rw [hp]
        exact hf.mem_Ω_of_dinf_le hR hjn hxΛ ((dinf_le_one_of_mem_plaqCorners hμν.ne (mem_plaqCorners_self x μ ν) hy).trans (by omega))) fun y hy y' hy' => by
      obtain ⟨k1, k5⟩ := hYz hlt y' hy'
      rcases hp with hp | hp
      · have k2 := hcor y hy
        have k3 := dinf_triangle ((C.pi (j + 1) (t.label.succ_le_k j)).centre Q) y y'
        rw [dinf_comm] at k2
        have k4 : 13 * (C.M * C.L ^ p) ≤ C.M * C.L ^ (n - 1) :=
          calc 13 * (C.M * C.L ^ p) ≤ C.L * (C.M * C.L ^ p) := Nat.mul_le_mul_right _ hL
            _ = C.M * C.L ^ (p + 1) := by ring
            _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right C.L_pos (by omega))
        have k6 := k5 (by omega)
        omega
      · have k2 := dinf_le_one_of_mem_plaqCorners hμν.ne hy (mem_plaqCorners_self x μ ν)
        have k3 := dinf_triangle y x ((C.cells (j + 1) (t.label.succ_le_k j)).centre z)
        have k4 := dinf_triangle ((C.cells (j + 1) (t.label.succ_le_k j)).centre z) y y'
        rw [dinf_comm _ y] at k4
        rw [hp]
        omega
    have h4 := h3 (x, μ, ν) (mem_plaquettesIn.2 ⟨hμν, subset_rfl⟩)
    refine (norm_plaq_sub_one_le_sqrt_mul_plaqDev U (x, μ, ν)).trans ((mul_le_mul_of_nonneg_left h4 hN).trans_eq ?_)
    rw [Scales.cells_side, Nat.cast_pow, C.toScales.spacing_zero_div_sq_eq_inv p, ha, ← pow_mul, mul_comm 2 p, pow_mul]
    field_simp
  have h5 : (C.L : ℝ) ^ ((j : ℕ) + 1) / (C.L : ℝ) ^ p ≤ (C.L : ℝ) ^ 2 * ((C.L : ℝ) ^ (i - ((j : ℕ) + 1)))⁻¹ := by
    rw [← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity), ← pow_add, ← pow_add]
    exact pow_le_pow_right₀ hL1 (by omega)
  have h6 : 96 * a ^ 2 ≤ 24 * ((C.L : ℝ) ^ 8 * (((C.L : ℝ) ^ (i - ((j : ℕ) + 1)))⁻¹) ^ 4) := by
    have k1 := pow_le_pow_left₀ (mul_nonneg hN hᾱ) hᾱN 2
    have k2 := pow_le_pow_left₀ hr0 h5 4
    rw [mul_pow, ← pow_mul] at k2
    calc 96 * a ^ 2 = 96 * ((Real.sqrt N * ᾱ) ^ 2 * ((C.L : ℝ) ^ ((j : ℕ) + 1) / (C.L : ℝ) ^ p) ^ 4) := by rw [ha]; ring
      _ ≤ 96 * ((1 / 2) ^ 2 * ((C.L : ℝ) ^ 8 * (((C.L : ℝ) ^ (i - ((j : ℕ) + 1)))⁻¹) ^ 4)) := mul_le_mul_of_nonneg_left (mul_le_mul k1 k2 (by positivity) (by norm_num)) (by norm_num)
      _ = _ := by ring
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  refine (mul_le_mul_of_nonneg_left (h2.trans h6) (abs_nonneg _)).trans_eq ?_
  ring

end CoreLean.WilsonLoop

end
