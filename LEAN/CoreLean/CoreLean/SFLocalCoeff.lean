/-
The coefficients of a local operator of order zero on families of matrix fields, for the hypothesis `hZrep` of
`lem:sf-local` (`LocalEqn`): a linear map `Z` of families whose value at `z` depends on the values at `z + e`,
`e ∈ {-1, 0, 1}⁴`, only, is `(Zu)(z) = Σ_e Z_e(z)u(z + e)` with `Z_e(z)v = (Z(δ_{z+e}v))(z)`.

* `insF`: the family `δ_pv`; `coeffOf`: the coefficient `Z_e(z)` as an `ℝ`-linear map of `VS N m`;
* `castS_inj_Eoff`: the offsets are distinct sites on a torus of a size at least `3`;
* `coeff_rep`: the representation; `coeffOf_norm_le`: the operator norm of a coefficient;
* `norm_matOf_le`, `norm_vecOf_le`: `‖v_k‖ ≤ ‖v‖` (operator norm) and `‖v‖ ≤ √NΣ_k|v_k|`.
-/
module

public import CoreLean.SFValueHigh

@[expose] public section

open Finset Matrix
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace SFBounds

open SFBox SFLocal LocalLaplacian

variable {N m n : ℕ} [NeZero n]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- The family which is `v` at the site `p` and `0` elsewhere. -/
def insF (p : Site n) (v : VS N m) : Fin m → Site n → Mat := fun k x => if x = p then matOf v k else 0

lemma insF_add (p : Site n) (v w : VS N m) : insF p (v + w) = insF p v + insF p w := by
  funext k x; simp only [insF, Pi.add_apply]; split_ifs <;> simp [matOf_add]

lemma insF_smul (p : Site n) (c : ℂ) (v : VS N m) : insF p (c • v) = c • insF p v := by
  funext k x; simp only [insF, Pi.smul_apply]; split_ifs <;> simp [matOf_smul]

/-- The coefficient `v ↦ (Z(δ_{z+e}v))(z)`, as an `ℝ`-linear map. -/
def coeffL (Z : (Fin m → Site n → Mat) →ₗ[ℂ] (Fin m → Site n → Mat)) (z : Site n) (e : Fin 4 → ℤ) :
    VS N m →ₗ[ℝ] VS N m where
  toFun v := vecOf fun k => Z (insF (z + castS e) v) k z
  map_add' v w := by
    rw [insF_add, map_add]; ext p; rfl
  map_smul' c v := by
    have hc : (c • v : VS N m) = ((c : ℂ) • v) := (Complex.coe_smul c v).symm
    simp only [RingHom.id_apply]
    rw [hc, insF_smul, map_smul]
    ext p; simp [vecOf, Complex.real_smul]

/-- The coefficient `Z_e(z)` as a continuous `ℝ`-linear map of `VS N m`. -/
def coeffOf (Z : (Fin m → Site n → Mat) →ₗ[ℂ] (Fin m → Site n → Mat)) (z : Site n) (e : Fin 4 → ℤ) :
    VS N m →L[ℝ] VS N m :=
  LinearMap.toContinuousLinearMap (coeffL Z z e)

lemma coeffOf_apply (Z : (Fin m → Site n → Mat) →ₗ[ℂ] (Fin m → Site n → Mat)) (z : Site n) (e : Fin 4 → ℤ)
    (v : VS N m) : coeffOf Z z e v = vecOf fun k => Z (insF (z + castS e) v) k z := rfl

/-- The offsets `e ∈ {-1, 0, 1}⁴` are distinct sites of a torus of a size at least `3`. -/
lemma castS_inj_Eoff (hn : 3 ≤ n) {e e' : Fin 4 → ℤ} (he : e ∈ Eoff) (he' : e' ∈ Eoff)
    (h : castS (n := n) e = castS e') : e = e' := by
  funext ν
  have h1 := congrFun h ν
  simp only [castS] at h1
  have hd : ((e ν - e' ν : ℤ) : ZMod n) = 0 := by push_cast; rw [h1, sub_self]
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at hd
  have hb := Fintype.mem_piFinset.1 he ν
  have hb' := Fintype.mem_piFinset.1 he' ν
  simp only [Finset.mem_Icc] at hb hb'
  obtain ⟨c, hc⟩ := hd
  have hn3 : (3 : ℤ) ≤ n := by exact_mod_cast hn
  have hc0 : c = 0 := by
    rcases lt_trichotomy c 0 with h | h | h
    · have : (n : ℤ) * c ≤ -n := by nlinarith
      omega
    · exact h
    · have : (n : ℤ) ≤ (n : ℤ) * c := by nlinarith
      omega
  subst hc0
  omega

/-- **The representation of a local operator of order zero**: if `(Zu)(z)` depends on the values of `u` at the sites
`z + e`, `e ∈ {-1, 0, 1}⁴`, only, then `(Zu)(z) = Σ_eZ_e(z)u(z + e)`. -/
theorem coeff_rep (hn : 3 ≤ n) (Z : (Fin m → Site n → Mat) →ₗ[ℂ] (Fin m → Site n → Mat))
    (hZ : ∀ (u u' : Fin m → Site n → Mat) (z : Site n),
      (∀ e ∈ Eoff, ∀ k, u k (z + castS e) = u' k (z + castS e)) → ∀ k, Z u k z = Z u' k z)
    (u : Fin m → Site n → Mat) (z : Site n) :
    (vecOf fun k => Z u k z) = ∑ e ∈ Eoff, coeffOf Z z e (vecOf fun k => u k (z + castS e)) := by
  set u' : Fin m → Site n → Mat := ∑ e ∈ Eoff, insF (z + castS e) (vecOf fun k => u k (z + castS e)) with hu'
  have hagree : ∀ e ∈ Eoff, ∀ k, u k (z + castS e) = u' k (z + castS e) := by
    intro e he k
    rw [hu', Finset.sum_apply, Finset.sum_apply, Finset.sum_eq_single e]
    · simp [insF]
    · intro e' he' hne
      simp only [insF]
      rw [if_neg]
      intro h
      exact hne (castS_inj_Eoff hn he' he (add_left_cancel h).symm)
    · intro h; exact absurd he h
  have h := hZ u u' z hagree
  rw [show (fun k => Z u k z) = fun k => Z u' k z from funext h, hu', map_sum]
  have e : (fun k => (∑ e ∈ Eoff, Z (insF (z + castS e) (vecOf fun k => u k (z + castS e)))) k z) =
      fun k => ∑ e ∈ Eoff, Z (insF (z + castS e) (vecOf fun k => u k (z + castS e))) k z := by
    funext k; rw [Finset.sum_apply, Finset.sum_apply]
  rw [e, vecOf_sumM]
  rfl

/-- The operator norm of a coefficient. -/
lemma coeffOf_norm_le (Z : (Fin m → Site n → Mat) →ₗ[ℂ] (Fin m → Site n → Mat)) (z : Site n) (e : Fin 4 → ℤ)
    {B : ℝ} (hB : 0 ≤ B) (h : ∀ v : VS N m, ‖vecOf fun k => Z (insF (z + castS e) v) k z‖ ≤ B * ‖v‖) :
    ‖coeffOf Z z e‖ ≤ B :=
  ContinuousLinearMap.opNorm_le_bound _ hB fun v => h v

/-- `‖v_k‖ ≤ ‖v‖`, with the operator norm of the member. -/
lemma norm_matOf_le (v : VS N m) (k : Fin m) : ‖matOf v k‖ ≤ ‖v‖ := by
  have h1 := opNorm_le_sqrt_mul_hs (matOf v k)
  have h2 := normV_sq v
  have hk : hs2 (matOf v k) ≤ ∑ k', hs2 (matOf v k') :=
    Finset.single_le_sum (f := fun k' => hs2 (matOf v k')) (fun k' _ => hs2_nonneg _) (Finset.mem_univ k)
  have h3 : (Real.sqrt N * hs (matOf v k)) ^ 2 ≤ ‖v‖ ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), hs_sq, h2]
    exact mul_le_mul_of_nonneg_left hk (Nat.cast_nonneg _)
  exact h1.trans (abs_le_of_sq_le_sq' h3 (norm_nonneg _)).2

/-- `‖v‖ ≤ √NΣ_k|v_k|`. -/
lemma norm_vecOf_le (w : Fin m → Mat) : ‖(vecOf w : VS N m)‖ ≤ Real.sqrt N * ∑ k, hs (w k) := by
  have h2 := normV_sq (vecOf (N := N) w)
  simp only [matOf_vecOf] at h2
  have hsq : ∑ k, hs2 (w k) ≤ (∑ k, hs (w k)) ^ 2 := by
    simp only [← hs_sq]
    exact Finset.sum_sq_le_sq_sum_of_nonneg fun k _ => hs_nonneg _
  have h3 : ‖(vecOf w : VS N m)‖ ^ 2 ≤ (Real.sqrt N * ∑ k, hs (w k)) ^ 2 := by
    rw [h2, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    exact mul_le_mul_of_nonneg_left hsq (Nat.cast_nonneg _)
  have h0 : 0 ≤ Real.sqrt N * ∑ k, hs (w k) := mul_nonneg (Real.sqrt_nonneg _) (sum_nonneg fun k _ => hs_nonneg _)
  exact abs_le_of_sq_le_sq' h3 h0 |>.2

end SFBounds
end CoreLean

end
