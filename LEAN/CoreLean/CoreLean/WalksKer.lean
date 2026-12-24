/-
The kernel of the inverse from the walk expansion, in the abstract form of `WalksG` (BALABAN_CORE.tex,
`lem:domain-difference`(i): `G'` has the block bound `(B_{G'}, 2, ½δ_sf)`, `B_{G'} = 96B_sf`): with
`G' = G'_0Σ_n R'ⁿ`, the kernels of `G'_0 = Σ_□F_□` and of `R' = Σ_□E_□` (a point in at most `48` cubes) are composed as
a walk on one cube (`walk_bound` with the index type `Unit`, the chain kernel decaying at half the rate), and the series
is summed with `48bc ≤ ½`.

* `nrm_tsum_le`: a block norm of a convergent series is at most the sum of the block norms;
* `IsLow_dist`: the distance `d(y, y')` is a lower bound of the lengths of the chains;
* `G0_kernel`, `applyE_replicate`;
* `inverse_kernel`.
-/
module

public import CoreLean.WalksG

@[expose] public section

open Finset Filter Topology

noncomputable section

namespace CoreLean
namespace WalksG

section Ker

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  {D : Type*} [Fintype D] {β : Type*} [Fintype β] [DecidableEq β]

/-- **The block norm of a convergent series.** -/
lemma nrm_tsum_le (nrm : V → β → ℝ) (hn : ∀ v y, 0 ≤ nrm v y)
    (hsub2 : ∀ v w y, nrm (v + w) y ≤ nrm v y + nrm w y) (hneg : ∀ v y, nrm (-v) y = nrm v y)
    (hle : ∀ v y, nrm v y ≤ ‖v‖) (f : ℕ → V) (hf : Summable f) (y : β) (B : ℕ → ℝ) (hB : Summable B)
    (hfB : ∀ n, nrm (f n) y ≤ B n) : nrm (∑' n, f n) y ≤ ∑' n, B n := by
  -- the block norm is `1`-Lipschitz
  have hlip : ∀ v w, |nrm v y - nrm w y| ≤ ‖v - w‖ := fun v w => by
    rw [abs_le]
    constructor
    · have h1 := hsub2 (w - v) v y
      rw [sub_add_cancel] at h1
      have h2 := hle (w - v) y
      rw [norm_sub_rev] at h2
      linarith
    · have h1 := hsub2 (v - w) w y
      rw [sub_add_cancel] at h1
      have h2 := hle (v - w) y
      linarith
  have hcont : Continuous fun v => nrm v y :=
    (LipschitzWith.of_le_add_mul 1 fun v w => by
      have := hlip v w
      rw [dist_eq_norm]; push_cast; linarith [abs_le.1 this]).continuous
  have hlim : Tendsto (fun N => nrm (∑ n ∈ Finset.range N, f n) y) atTop (𝓝 (nrm (∑' n, f n) y)) :=
    (hcont.tendsto _).comp hf.hasSum.tendsto_sum_nat
  have hpart : ∀ N, nrm (∑ n ∈ Finset.range N, f n) y ≤ ∑' n, B n := fun N => by
    have h1 : ∀ s : Finset ℕ, nrm (∑ n ∈ s, f n) y ≤ ∑ n ∈ s, nrm (f n) y := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
        simp only [Finset.sum_empty]
        have := hle 0 y
        rw [norm_zero] at this
        linarith [hn 0 y]
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha]
        exact (hsub2 _ _ y).trans (add_le_add le_rfl ih)
    refine (h1 _).trans ((Finset.sum_le_sum fun n _ => hfB n).trans ?_)
    exact hB.sum_le_tsum _ fun n _ => (hn _ _).trans (hfB n)
  exact le_of_tendsto' hlim hpart

variable {nrm : V → β → ℝ} {pts : D → Finset β} {d : β → β → ℝ} {δ : ℝ}

/-- **The distance is a lower bound of the lengths of the chains.** -/
lemma IsLow_dist (pts' : Unit → Finset β) (hd_tri : ∀ x y z, d x z ≤ d x y + d y z) :
    ∀ (l : List Unit) (x y' : β), IsLow pts' d l x y' (d x y')
  | [], x, y' => le_rfl
  | q :: l, x, y' => fun z _ => IsLow_mono pts' d l z y' (by linarith [hd_tri x z y']) (IsLow_dist pts' hd_tri l z y')
  where
    IsLow_mono (pts' : Unit → Finset β) (d : β → β → ℝ) :
        ∀ (l : List Unit) (x y' : β) {D₀ D₁ : ℝ}, D₁ ≤ D₀ → IsLow pts' d l x y' D₀ → IsLow pts' d l x y' D₁
      | [], x, y', D₀, D₁, h, hl => le_trans h hl
      | q :: l, x, y', D₀, D₁, h, hl => fun z hz => IsLow_mono pts' d l z y' (by linarith) (hl z hz)

/-- `E(E(⋯Eμ))` with one operator is its power. -/
lemma applyE_replicate (T : V →L[ℂ] V) (μ : V) :
    ∀ n : ℕ, applyE (fun (_ : Unit) => ⇑T) (List.replicate n ()) μ = (T ^ n) μ
  | 0 => by simp [applyE]
  | n + 1 => by
      rw [List.replicate_succ, applyE, applyE_replicate T μ n, pow_succ', ContinuousLinearMap.mul_apply]

/-- **The kernel of `G'_0 = Σ_□F_□`**, a point in at most `48` cubes. -/
lemma G0_kernel (hn : ∀ v y, 0 ≤ nrm v y) (hsub : ∀ (g : D → V) (y : β), nrm (∑ q, g q) y ≤ ∑ q, nrm (g q) y)
    (h G : D → V →L[ℂ] V) {bF : β → ℝ} (hbF : ∀ y, 0 ≤ bF y)
    (hF : ∀ q, FBound nrm d δ (Ffac h G q) (pts q) bF)
    (hcount : ∀ y, (Finset.univ.filter fun q => y ∈ pts q).card ≤ 48) :
    FBound nrm d δ (⇑(G0 h G)) Finset.univ fun y => 48 * bF y := fun μ y => by
  refine ⟨fun hy => absurd (Finset.mem_univ y) hy, fun _ => ?_⟩
  have hG : G0 h G μ = ∑ q, Ffac h G q μ := by
    simp only [G0, ContinuousLinearMap.coe_sum', Finset.sum_apply, Ffac]
  rw [hG]
  refine (hsub _ y).trans ?_
  set S := ∑ z, Real.exp (-(δ * d y z)) * nrm μ z
  have hS : 0 ≤ S := Finset.sum_nonneg fun _ _ => mul_nonneg (Real.exp_pos _).le (hn _ _)
  rw [← Finset.sum_filter_of_ne (p := fun q => y ∈ pts q) fun q _ hq => by
    by_contra h'; exact hq ((hF q μ y).1 h')]
  calc ∑ q ∈ Finset.univ.filter (fun q => y ∈ pts q), nrm (Ffac h G q μ) y
      ≤ ∑ q ∈ Finset.univ.filter (fun q => y ∈ pts q), bF y * S := by
        refine Finset.sum_le_sum fun q hq => ((hF q μ y).2 (Finset.mem_filter.mp hq).2).trans ?_
        exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          fun _ _ _ => mul_nonneg (Real.exp_pos _).le (hn _ _)) (hbF y)
    _ = (Finset.univ.filter fun q => y ∈ pts q).card * (bF y * S) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ 48 * (bF y * S) := mul_le_mul_of_nonneg_right (by exact_mod_cast hcount y) (mul_nonneg (hbF y) hS)
    _ = 48 * bF y * S := by ring
/-- **The kernel of the inverse**: `[G'μ]_y ≤ 96·48b_F(y)Σ_{y'}e^{-(δ/2)d(y, y')}[μ]_{y'}` when `48bc ≤ ½`. -/
theorem inverse_kernel (Δ : V →L[ℂ] V) (h G : D → V →L[ℂ] V) (hloc : ∀ q, h q * Δ * G q * h q = h q * h q)
    (hpart : ∑ q, h q * h q = 1) (hn : ∀ v y, 0 ≤ nrm v y)
    (hle : ∀ v y, nrm v y ≤ ‖v‖) (hsup : ∀ v C, 0 ≤ C → (∀ y, nrm v y ≤ C) → ‖v‖ ≤ C)
    (hsub : ∀ (g : D → V) (y : β), nrm (∑ q, g q) y ≤ ∑ q, nrm (g q) y)
    (hsub2 : ∀ v w y, nrm (v + w) y ≤ nrm v y + nrm w y) (hneg : ∀ v y, nrm (-v) y = nrm v y)
    (hd : ∀ y y', 0 ≤ d y y') (hd_tri : ∀ x y z, d x z ≤ d x y + d y z) (hδ : 0 < δ)
    {bF : β → ℝ} (hbF : ∀ y, 0 ≤ bF y) {b c : ℝ} (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hF : ∀ q, FBound nrm d δ (Ffac h G q) (pts q) bF)
    (hE : ∀ q, FBound nrm d δ (Efac Δ h G q) (pts q) fun _ => b)
    (hcount : ∀ y, (Finset.univ.filter fun q => y ∈ pts q).card ≤ 48)
    (hsum : ∀ x, ∑ z, Real.exp (-(δ / 2 * d x z)) ≤ c) (hsmall : 48 * b * c ≤ 1 / 2) (μ : V) (y : β) :
    nrm (Ring.inverse Δ μ) y ≤ 96 * (48 * bF y) * ∑ y', Real.exp (-(δ / 2 * d y y')) * nrm μ y' := by
  have hsumδ : ∀ y, ∑ y', Real.exp (-(δ * d y y')) ≤ c := fun y =>
    (Finset.sum_le_sum fun y' _ => Real.exp_le_exp.mpr (by nlinarith [hd y y'])).trans (hsum y)
  have hR := remainder_norm_le nrm hn hle hsup hsub pts d δ Δ h G hb hE hcount hsumδ hc
  have hR1 : ‖Rp Δ h G‖ < 1 := lt_of_le_of_lt hR (by linarith)
  rw [(series Δ h G hloc hpart hR1).2]
  have hsumR : Summable fun n : ℕ => Rp Δ h G ^ n := summable_geometric_of_norm_lt_one hR1
  -- the kernels of `G'_0` and `R'`
  have hG0 := G0_kernel (pts := pts) (d := d) (δ := δ) hn hsub h G hbF hF hcount
  have hRk : FBound nrm d δ (⇑(Rp Δ h G)) Finset.univ fun _ => 48 * b := fun μ y => by
    refine ⟨fun hy => absurd (Finset.mem_univ y) hy, fun _ => ?_⟩
    have hRe : Rp Δ h G μ = ∑ q, Efac Δ h G q μ := by
      simp only [Rp, ContinuousLinearMap.coe_sum', Finset.sum_apply, Efac]
    rw [hRe]
    exact (hsub _ y).trans (remainder_kernel hn (Efac Δ h G) hb hE μ y (hcount y))
  set S := ∑ y', Real.exp (-(δ / 2 * d y y')) * nrm μ y' with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun _ _ => mul_nonneg (Real.exp_pos _).le (hn _ _)
  -- each term of the series as a walk on one cube
  have hterm : ∀ n : ℕ, nrm ((G0 h G * Rp Δ h G ^ n) μ) y ≤ 48 * bF y * (48 * b * c) ^ n * S := fun n => by
    have hw := walk_bound (nrm := nrm) (pts := fun (_ : Unit) => (Finset.univ : Finset β)) (d := d) hn hd hδ
      (fun (_ : Unit) => ⇑(G0 h G)) (fun (_ : Unit) => ⇑(Rp Δ h G)) (fun y => by have := hbF y; positivity)
      (by positivity : (0 : ℝ) ≤ 48 * b) (fun _ => hG0) (fun _ => hRk) hsum () (List.replicate n ()) μ y
      (fun y' => d y y') (fun y' _ => IsLow_dist (fun _ => Finset.univ) hd_tri _ y y')
    rw [applyE_replicate] at hw
    simp only [List.length_replicate] at hw
    rw [ContinuousLinearMap.mul_apply]
    have e : ∀ (l : List Unit), lastCube () l = () := fun l => rfl
    exact hw.trans (le_of_eq (by ring))
  have hq : 0 ≤ 48 * b * c := by positivity
  have hq1 : 48 * b * c < 1 := by linarith
  have hgeom : Summable fun n : ℕ => 48 * bF y * (48 * b * c) ^ n * S :=
    ((summable_geometric_of_lt_one hq hq1).mul_left (48 * bF y)).mul_right S
  have happ : (G0 h G * ∑' n : ℕ, Rp Δ h G ^ n) μ = ∑' n : ℕ, (G0 h G * Rp Δ h G ^ n) μ := by
    rw [← hsumR.tsum_mul_left]
    exact (ContinuousLinearMap.apply ℂ V μ).map_tsum (hsumR.mul_left _)
  have hsumv : Summable fun n : ℕ => (G0 h G * Rp Δ h G ^ n) μ :=
    ((hsumR.mul_left (G0 h G)).mapL (ContinuousLinearMap.apply ℂ V μ))
  rw [happ]
  refine (nrm_tsum_le nrm hn hsub2 hneg hle _ hsumv y _ hgeom hterm).trans ?_
  rw [tsum_mul_right, tsum_mul_left, tsum_geometric_of_lt_one hq hq1]
  have h2 : (1 - 48 * b * c)⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
  have hbF0 := hbF y
  calc 48 * bF y * (1 - 48 * b * c)⁻¹ * S ≤ 48 * bF y * 2 * S := by gcongr
    _ ≤ 96 * (48 * bF y) * S := by nlinarith

end Ker

end WalksG
end CoreLean

end
