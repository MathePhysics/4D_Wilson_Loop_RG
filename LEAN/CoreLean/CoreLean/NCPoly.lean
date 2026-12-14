import CoreLean.RetainedJetCancellation
import CoreLean.CoverConstants

/-! # The number `C_nc` of `lem:near-cancellation` is polynomial in `1/δ`

FINDINGS F590: `lem:near-part-space` applies `lem:near-cancellation` at the rate `δ` of `lem:near-function`, which is
at most `1/(512M)`; the number `C_nc(δ)` must therefore be controlled in `δ`. Every number in the proof is built from the
shell sums (`shellC`), the factors `(8/δ)^{12}e^{δ/2}`, the lattice moments `momC δ α = Σ_z|z^α|e^{−δ|z|₁/2}`, and
`qd δ = (1 − e^{−δ})^{−1}`, by sums and products (`ncC`), and each is at most a multiple of a power of `1/δ`:
* `tsum_pi_prod`: the sum over `ℤⁿ` of a product of functions of the coordinates is the product of the sums;
* `inv_one_sub_exp_le`: `(1 − e^{−x})^{−1} ⩽ 2/x` for `x ∈ (0, 1]`;
* `momC_le`: `momC δ α ⩽ (512/δ³)⁴` for `δ ∈ (0, 4]` and `α_i ⩽ 2`;
* `shellC_le`, `weightedC_le`, `ncC_le`: `C_nc(δ) ⩽ A_{nc}δ^{−32}` for `δ ∈ (0, 1]`. -/

open Finset
open scoped Nat

noncomputable section

namespace CoreLean
namespace RetainedNear

open VanishingMoments NearCancellationR

/-- **The sum over `ℤⁿ` of a product of functions of the coordinates.** -/
theorem tsum_pi_prod : ∀ (n : ℕ) (f : Fin n → ℤ → ℝ), (∀ i t, 0 ≤ f i t) → (∀ i, Summable (f i)) →
    ∑' z : Fin n → ℤ, ∏ i, f i (z i) = ∏ i, ∑' t, f i t
  | 0, f, _, _ => by simp
  | n + 1, f, h0, hs => by
    have ih := tsum_pi_prod n (fun i => f i.succ) (fun i t => h0 _ t) (fun i => hs _)
    have hsn := summable_pi_prod n (fun i => f i.succ) (fun i t => h0 _ t) (fun i => hs _)
    have hnorm0 : Summable fun t => ‖f 0 t‖ := (hs 0).congr fun t => (Real.norm_of_nonneg (h0 0 t)).symm
    have hnorm1 : Summable fun w : Fin n → ℤ => ‖∏ i, f i.succ (w i)‖ :=
      hsn.congr fun w => (Real.norm_of_nonneg (Finset.prod_nonneg fun i _ => h0 _ _)).symm
    rw [Fin.prod_univ_succ, ← ih, tsum_mul_tsum_of_summable_norm hnorm0 hnorm1]
    rw [← (Fin.consEquiv (fun _ : Fin (n + 1) => ℤ)).tsum_eq]
    refine tsum_congr fun p => ?_
    simp [Fin.consEquiv, Fin.prod_univ_succ]

/-- **`(1 − e^{−x})^{−1} ⩽ 2/x`** for `x ∈ (0, 1]`. -/
lemma inv_one_sub_exp_le {x : ℝ} (hx : 0 < x) (hx1 : x ≤ 1) : (1 - Real.exp (-x))⁻¹ ≤ 2 / x := by
  have h := Cover.two_div_one_sub_exp_le hx
  have hpos : 0 < 1 - Real.exp (-x) := by
    have := Real.exp_lt_one_iff.2 (by linarith : -x < 0); linarith
  have e : 2 / (1 - Real.exp (-x)) = 2 * (1 - Real.exp (-x))⁻¹ := by ring
  rw [e] at h
  have h2 : 1 ≤ 1 / x := by rw [le_div_iff₀ hx]; linarith
  have e2 : 2 / x = 2 * (1 / x) := by ring
  rw [e2] at h
  have : (1 - Real.exp (-x))⁻¹ ≤ 1 + 1 / x := by linarith
  calc (1 - Real.exp (-x))⁻¹ ≤ 1 + 1 / x := this
    _ ≤ 2 / x := by rw [div_eq_mul_one_div 2 x]; linarith

/-- One coordinate of the moments: `Σ_t|t|^a e^{−δ|t|/2} ⩽ 512/δ³` for `a ⩽ 2`, `δ ∈ (0, 4]`. -/
lemma line_moment_le {δ : ℝ} (hδ : 0 < δ) (hδ4 : δ ≤ 4) {a : ℕ} (ha : a ≤ 2) :
    ∑' t : ℤ, |(t : ℝ)| ^ a * Real.exp (-(δ / 2) * |(t : ℝ)|) ≤ 512 / δ ^ 3 := by
  have hq : 1 ≤ 4 / δ := by rw [le_div_iff₀ hδ]; linarith
  have hterm : ∀ t : ℤ, |(t : ℝ)| ^ a * Real.exp (-(δ / 2) * |(t : ℝ)|) ≤
      2 * (4 / δ) ^ 2 * Real.exp (-(δ / 4) * |(t : ℝ)|) := fun t => by
    have hx : 0 ≤ δ / 4 * |(t : ℝ)| := by positivity
    have h := Real.pow_div_factorial_le_exp (δ / 4 * |(t : ℝ)|) hx a
    have hf : (a ! : ℝ) ≤ 2 := by
      interval_cases a <;> norm_num [Nat.factorial]
    have hfp : (0 : ℝ) < a ! := by exact_mod_cast Nat.factorial_pos a
    have h1 : |(t : ℝ)| ^ a ≤ a ! * (4 / δ) ^ a * Real.exp (δ / 4 * |(t : ℝ)|) := by
      rw [div_le_iff₀ hfp, mul_pow] at h
      have e : (4 / δ) ^ a * (δ / 4) ^ a = 1 := by rw [← mul_pow]; field_simp; simp
      calc |(t : ℝ)| ^ a = (4 / δ) ^ a * ((δ / 4) ^ a * |(t : ℝ)| ^ a) := by rw [← mul_assoc, e, one_mul]
        _ ≤ (4 / δ) ^ a * (Real.exp (δ / 4 * |(t : ℝ)|) * a !) :=
            mul_le_mul_of_nonneg_left h (by positivity)
        _ = a ! * (4 / δ) ^ a * Real.exp (δ / 4 * |(t : ℝ)|) := by ring
    have h2 : (4 / δ) ^ a ≤ (4 / δ) ^ 2 := pow_le_pow_right₀ hq ha
    have hsplit : Real.exp (δ / 4 * |(t : ℝ)|) * Real.exp (-(δ / 2) * |(t : ℝ)|) =
        Real.exp (-(δ / 4) * |(t : ℝ)|) := by rw [← Real.exp_add]; ring_nf
    calc |(t : ℝ)| ^ a * Real.exp (-(δ / 2) * |(t : ℝ)|)
        ≤ a ! * (4 / δ) ^ a * Real.exp (δ / 4 * |(t : ℝ)|) * Real.exp (-(δ / 2) * |(t : ℝ)|) :=
          mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
      _ = a ! * (4 / δ) ^ a * Real.exp (-(δ / 4) * |(t : ℝ)|) := by rw [mul_assoc, hsplit]
      _ ≤ 2 * (4 / δ) ^ 2 * Real.exp (-(δ / 4) * |(t : ℝ)|) := by gcongr
  have hs := summable_exp_abs (δ := δ / 4) (by positivity)
  have hs' : Summable fun t : ℤ => |(t : ℝ)| ^ a * Real.exp (-(δ / 2) * |(t : ℝ)|) :=
    summable_abs_pow_exp a (by positivity)
  have hsum := tsum_exp_abs_le (δ := δ / 4) (by positivity)
  have hinv := inv_one_sub_exp_le (x := δ / 4) (by positivity) (by linarith)
  calc ∑' t : ℤ, |(t : ℝ)| ^ a * Real.exp (-(δ / 2) * |(t : ℝ)|)
      ≤ ∑' t : ℤ, 2 * (4 / δ) ^ 2 * Real.exp (-(δ / 4) * |(t : ℝ)|) :=
        hs'.tsum_le_tsum hterm (hs.mul_left _)
    _ = 2 * (4 / δ) ^ 2 * ∑' t : ℤ, Real.exp (-(δ / 4) * |(t : ℝ)|) := tsum_mul_left
    _ ≤ 2 * (4 / δ) ^ 2 * (2 * (2 / (δ / 4))) := by
        gcongr; exact hsum.trans (by linarith)
    _ = 512 / δ ^ 3 := by field_simp; ring

/-- **`momC δ α ⩽ (512/δ³)⁴`** for `δ ∈ (0, 4]` and `α_i ⩽ 2`. -/
theorem momC_le {δ : ℝ} (hδ : 0 < δ) (hδ4 : δ ≤ 4) (α : Fin 4 → ℕ) (hα : ∀ i, α i ≤ 2) :
    momC δ α ≤ (512 / δ ^ 3) ^ 4 := by
  have hφ0 : ∀ (i : Fin 4) (t : ℤ), 0 ≤ |(t : ℝ)| ^ α i * Real.exp (-(δ / 2) * |(t : ℝ)|) :=
    fun i t => by positivity
  have hφs : ∀ i : Fin 4, Summable fun t : ℤ => |(t : ℝ)| ^ α i * Real.exp (-(δ / 2) * |(t : ℝ)|) :=
    fun i => summable_abs_pow_exp (α i) (by positivity)
  have e : momC δ α = ∑' z : Fin 4 → ℤ, ∏ i, |((z i : ℤ) : ℝ)| ^ α i * Real.exp (-(δ / 2) * |((z i : ℤ) : ℝ)|) := by
    unfold momC
    refine tsum_congr fun z => ?_
    rw [mono, Finset.abs_prod, n1, Finset.mul_sum, Real.exp_sum, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [abs_pow]
  rw [e, tsum_pi_prod 4 _ hφ0 hφs]
  calc ∏ i : Fin 4, ∑' t : ℤ, |(t : ℝ)| ^ α i * Real.exp (-(δ / 2) * |(t : ℝ)|)
      ≤ ∏ _i : Fin 4, 512 / δ ^ 3 :=
        Finset.prod_le_prod₀ (fun i _ => tsum_nonneg fun t => hφ0 i t) fun i _ => line_moment_le hδ hδ4 (hα i)
    _ = (512 / δ ^ 3) ^ 4 := by simp [div_pow]

/-- `e^{1/2} ⩽ 2`. -/
lemma exp_half_le_two : Real.exp (1 / 2 : ℝ) ≤ 2 := by
  have hh : Real.exp (1 / 2 : ℝ) * Real.exp (1 / 2) = Real.exp 1 := by rw [← Real.exp_add]; norm_num
  nlinarith [Real.exp_pos (1 / 2 : ℝ), Real.exp_one_lt_d9]

/-- `e^{x/2} ⩽ 2` for `x ⩽ 1`. -/
lemma exp_half_le_two' {x : ℝ} (hx : x ≤ 1) : Real.exp (x / 2) ≤ 2 :=
  (Real.exp_le_exp.2 (by linarith)).trans exp_half_le_two

/-- **`shellC κ ⩽ 122880/κ⁴`** for `κ ∈ (0, 1]`. -/
lemma shellC_le {κ : ℝ} (hκ : 0 < κ) (hκ1 : κ ≤ 1) : shellC κ ≤ 122880 / κ ^ 4 := by
  unfold shellC
  have hinv := inv_one_sub_exp_le (x := κ / 8) (by positivity) (by linarith)
  have he := exp_half_le_two' hκ1
  have h4 : 4 + (1 - Real.exp (-(κ / 8)))⁻¹ ≤ 20 / κ := by
    have e : 2 / (κ / 8) = 16 / κ := by field_simp; norm_num
    rw [e] at hinv
    have h1 : 4 ≤ 4 / κ := by rw [le_div_iff₀ hκ]; linarith
    have e2 : 20 / κ = 4 / κ + 16 / κ := by ring
    linarith
  have hpos : 0 ≤ 4 + (1 - Real.exp (-(κ / 8)))⁻¹ := by
    have : 0 < 1 - Real.exp (-(κ / 8)) := by
      have := Real.exp_lt_one_iff.2 (by linarith : -(κ / 8) < 0); linarith
    positivity
  calc 64 * (6 * (2 / κ) ^ 3 * Real.exp (κ / 2)) * (4 + (1 - Real.exp (-(κ / 8)))⁻¹)
      ≤ 64 * (6 * (2 / κ) ^ 3 * 2) * (20 / κ) := by gcongr
    _ = 122880 / κ ^ 4 := by field_simp; ring

/-- **`weightedC δ ⩽ A_wδ^{−24}`** for `δ ∈ (0, 1]`. -/
lemma weightedC_le {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    weightedC δ ≤ (31457280 : ℝ) ^ 3 * ((12 ! : ℝ) * 8 ^ 12 * 2) * 2 * (1 / δ) ^ 24 := by
  unfold weightedC
  have hs := shellC_le (κ := δ / 4) (by positivity) (by linarith)
  have e1 : (122880 : ℝ) / (δ / 4) ^ 4 = 31457280 * (1 / δ) ^ 4 := by field_simp; norm_num
  rw [e1] at hs
  have hu : 1 ≤ 1 / δ := by rw [le_div_iff₀ hδ]; linarith
  have hu4 : 1 ≤ (1 / δ) ^ 4 := one_le_pow₀ hu
  have hmax : max (shellC (δ / 4)) 1 ≤ 31457280 * (1 / δ) ^ 4 := max_le hs (by linarith)
  have hmax0 : 0 ≤ max (shellC (δ / 4)) 1 := le_trans zero_le_one (le_max_right _ _)
  have he2 := exp_half_le_two' hδ1
  have e8 : (8 / δ) ^ 12 = 8 ^ 12 * (1 / δ) ^ 12 := by rw [← mul_pow]; ring
  rw [e8]
  calc max (shellC (δ / 4)) 1 ^ 3 * ((12 ! : ℝ) * (8 ^ 12 * (1 / δ) ^ 12) * Real.exp (δ / 2)) * Real.exp (1 / 2)
      ≤ (31457280 * (1 / δ) ^ 4) ^ 3 * ((12 ! : ℝ) * (8 ^ 12 * (1 / δ) ^ 12) * 2) * 2 := by
        gcongr
        exact exp_half_le_two
    _ = (31457280 : ℝ) ^ 3 * ((12 ! : ℝ) * 8 ^ 12 * 2) * 2 * (1 / δ) ^ 24 := by ring

/-- `momC δ α ⩽ 2^{36}δ^{−12}` for `δ ∈ (0, 4]`, `α_i ⩽ 2`. -/
lemma momC_le' {δ : ℝ} (hδ : 0 < δ) (hδ4 : δ ≤ 4) (α : Fin 4 → ℕ) (hα : ∀ i, α i ≤ 2) :
    momC δ α ≤ 2 ^ 36 * (1 / δ) ^ 12 := by
  refine (momC_le hδ hδ4 α hα).trans (le_of_eq ?_)
  field_simp; norm_num

/-- **`qd δ ⩽ 2/δ`** for `δ ∈ (0, 1]`. -/
lemma qd_le {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) : qd δ ≤ 2 * (1 / δ) := by
  unfold qd; have := inv_one_sub_exp_le hδ hδ1; rw [div_eq_mul_one_div] at this; exact this

lemma single_one_le (κ i : Fin 4) : (Pi.single κ 1 : Fin 4 → ℕ) i ≤ 1 := by
  by_cases h : i = κ
  · subst h; simp
  · simp [Pi.single_eq_of_ne h]

lemma αB_le (j : Option (Fin 4)) (i : Fin 4) : αB j i ≤ 2 := by
  rcases j with _ | κ
  · simp [αB]
  · simp only [αB]; have := single_one_le κ i; omega

lemma αN_le (j : Fin 4 ⊕ (Fin 4 × Fin 4)) (i : Fin 4) : αN j i ≤ 2 := by
  rcases j with κ | p
  · simp only [αN]; have := single_one_le κ i; omega
  · simp only [αN, Pi.add_apply]
    have h1 := single_one_le p.1 i
    have h2 := single_one_le p.2 i
    omega

/-- **`C_nc(δ) ⩽ A_{nc}δ^{−32}`** for `δ ∈ (0, 1]`. -/
theorem ncC_le : ∃ A : ℝ, 0 < A ∧ ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ncC δ ≤ A * (1 / δ) ^ 32 := by
  obtain ⟨Aw, hAw⟩ : ∃ x : ℝ, x = (31457280 : ℝ) ^ 3 * ((12 ! : ℝ) * 8 ^ 12 * 2) * 2 := ⟨_, rfl⟩
  obtain ⟨Am, hAm⟩ : ∃ x : ℝ, x = 2 ^ 36 := ⟨_, rfl⟩
  have hAw0 : 0 < Aw := by rw [hAw]; positivity
  have hAm0 : 0 < Am := by rw [hAm]; positivity
  refine ⟨2500 * (5 * (Aw * 3329 ^ 3) + 256 * (4 * (5 * Am) + 4 * (16 * Am)) +
      2 * (4 * (20 * Am) * 2 ^ 18 + 4 * 2 ^ 24 * (96 * Am))) +
      16 * 256 * (24 * 2 ^ 5) ^ 4 * 625 * (9 * Am) + 10000 * Am, by positivity, ?_⟩
  intro δ hδ hδ1
  obtain ⟨u, hu⟩ : ∃ u : ℝ, u = 1 / δ := ⟨_, rfl⟩
  have hu1 : 1 ≤ u := by rw [hu, le_div_iff₀ hδ]; linarith
  have hu0 : 0 ≤ u := by linarith
  have hpow : ∀ k : ℕ, k ≤ 32 → u ^ k ≤ u ^ 32 := fun k hk => pow_le_pow_right₀ hu1 hk
  have hu32 : 0 ≤ u ^ 32 := by positivity
  have hw : weightedC δ ≤ Aw * u ^ 24 := by rw [hAw, hu]; exact weightedC_le hδ hδ1
  have hm0 : momC δ 0 ≤ Am * u ^ 12 := by rw [hAm, hu]; exact momC_le' hδ (by linarith) 0 (fun i => by simp)
  have hm2 : momC (2 * δ) 0 ≤ Am * u ^ 12 := by
    refine (momC_le' (δ := 2 * δ) (by positivity) (by linarith) 0 (fun i => by simp)).trans ?_
    rw [hAm, hu]
    gcongr
    linarith
  have hMc1 : Mc1 δ ≤ 5 * Am * u ^ 12 := by
    unfold Mc1
    calc ∑ j, momC δ (αB j) ≤ ∑ _j : Option (Fin 4), Am * u ^ 12 :=
          Finset.sum_le_sum fun j _ => by rw [hAm, hu]; exact momC_le' hδ (by linarith) _ (αB_le j)
      _ = 5 * Am * u ^ 12 := by simp; ring
  have hMc2 : Mc2 δ ≤ 20 * Am * u ^ 12 := by
    unfold Mc2
    calc ∑ j, momC δ (αN j) ≤ ∑ _j : Fin 4 ⊕ (Fin 4 × Fin 4), Am * u ^ 12 :=
          Finset.sum_le_sum fun j _ => by rw [hAm, hu]; exact momC_le' hδ (by linarith) _ (αN_le j)
      _ = 20 * Am * u ^ 12 := by simp; ring
  have he2 := exp_half_le_two' hδ1
  have hm00 := momC_nonneg δ 0
  have hP2 : momP δ 2 ≤ 16 * Am * u ^ 14 := by
    unfold momP
    have e : (2 / δ) ^ 2 = 4 * u ^ 2 := by rw [hu]; ring
    rw [e]
    calc ((2 ! : ℕ) : ℝ) * (4 * u ^ 2) * Real.exp (δ / 2) * momC δ 0 ≤ 2 * (4 * u ^ 2) * 2 * (Am * u ^ 12) := by
          norm_num [Nat.factorial]; gcongr
      _ = 16 * Am * u ^ 14 := by ring
  have hP3 : momP δ 3 ≤ 96 * Am * u ^ 15 := by
    unfold momP
    have e : (2 / δ) ^ 3 = 8 * u ^ 3 := by rw [hu]; ring
    rw [e]
    calc ((3 ! : ℕ) : ℝ) * (8 * u ^ 3) * Real.exp (δ / 2) * momC δ 0 ≤ 6 * (8 * u ^ 3) * 2 * (Am * u ^ 12) := by
          norm_num [Nat.factorial]; gcongr
      _ = 96 * Am * u ^ 15 := by ring
  have hq : qd δ ≤ 2 * u := by rw [hu]; exact qd_le hδ hδ1
  have hq0 : 0 ≤ qd δ := le_trans zero_le_one (qd_ge_one hδ)
  have hq5 : (24 * qd δ ^ 5) ^ 4 ≤ (24 * 2 ^ 5) ^ 4 * u ^ 20 := by
    calc (24 * qd δ ^ 5) ^ 4 ≤ (24 * (2 * u) ^ 5) ^ 4 := by gcongr
      _ = (24 * 2 ^ 5) ^ 4 * u ^ 20 := by ring
  have hmm : momC (2 * δ) 0 + 4 * Real.exp (δ / 2) * momC δ 0 ≤ 9 * Am * u ^ 12 := by
    have h := mul_le_mul he2 hm0 hm00 (by norm_num : (0 : ℝ) ≤ 2)
    linarith
  have hmm0 : 0 ≤ momC (2 * δ) 0 + 4 * Real.exp (δ / 2) * momC δ 0 := by
    have := momC_nonneg (2 * δ) 0; positivity
  have hq5u : (24 * qd δ ^ 5) ^ 4 * (momC (2 * δ) 0 + 4 * Real.exp (δ / 2) * momC δ 0) ≤
      (24 * 2 ^ 5) ^ 4 * (9 * Am) * u ^ 32 := by
    calc (24 * qd δ ^ 5) ^ 4 * (momC (2 * δ) 0 + 4 * Real.exp (δ / 2) * momC δ 0)
        ≤ ((24 * 2 ^ 5) ^ 4 * u ^ 20) * (9 * Am * u ^ 12) := mul_le_mul hq5 hmm hmm0 (by positivity)
      _ = (24 * 2 ^ 5) ^ 4 * (9 * Am) * u ^ 32 := by ring
  have t1 : weightedC δ ≤ Aw * u ^ 32 := hw.trans (mul_le_mul_of_nonneg_left (hpow 24 (by norm_num)) hAw0.le)
  have t2 : Mc1 δ ≤ 5 * Am * u ^ 32 := hMc1.trans (mul_le_mul_of_nonneg_left (hpow 12 (by norm_num)) (by positivity))
  have t3 : momP δ 2 ≤ 16 * Am * u ^ 32 := hP2.trans (mul_le_mul_of_nonneg_left (hpow 14 (by norm_num)) (by positivity))
  have t4 : Mc2 δ ≤ 20 * Am * u ^ 32 := hMc2.trans (mul_le_mul_of_nonneg_left (hpow 12 (by norm_num)) (by positivity))
  have t5 : momP δ 3 ≤ 96 * Am * u ^ 32 := hP3.trans (mul_le_mul_of_nonneg_left (hpow 15 (by norm_num)) (by positivity))
  have t6 : momC (2 * δ) 0 ≤ Am * u ^ 32 := hm2.trans (mul_le_mul_of_nonneg_left (hpow 12 (by norm_num)) hAm0.le)
  rw [← hu]
  unfold ncC
  linear_combination 2500 * 5 * 3329 ^ 3 * t1 + 2500 * 256 * 4 * t2 + 2500 * 256 * 4 * t3 +
    2500 * 2 * 4 * 2 ^ 18 * t4 + 2500 * 2 * 4 * 2 ^ 24 * t5 + 16 * 256 * 625 * hq5u + 10000 * t6

end RetainedNear
end CoreLean

end
