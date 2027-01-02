module

public import CoreLean.WilsonLoop.Core.HodgeHolder
public import CoreLean.WilsonLoop.Core.TensorDivergence

/-!
# Interior Hölder estimate for a lattice two-form

## Main statements

* `exists_hodge_cutoff` localises the flat first-order equations of Supplement
  `eq:cut-holder` with explicit bounds on the two errors.
* `exists_norm_sub_le_of_hodge_interior` gives a uniform estimate in the middle half
  of the cube, in units in which the mesh is `K⁻¹`.

## Implementation notes

The cutoff of Core `prop:interior-schauder` has differences bounded by three in these
units. A value outside the large cube is always multiplied by zero. The argument
works for arbitrary extensions and uses no modulus of continuity of the scalar potential.
-/

public section

open Finset

namespace CoreLean.WilsonLoop

open InteriorSchauder TensorDivergence

local notation "Λ" => (Fin 4 → ℤ)

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {K : ℕ} {y : Λ} {A B : ℝ}

/-- Support of the cutoff used in Supplement `eq:cut-holder`. -/
private theorem inQ_of_chiK_ne_zero (hK : 1 ≤ K) {n : Λ} (h : chiK K y n ≠ 0) :
    InQ y (5 * K - 1) n := by
  intro i
  have hi : 2 * |n i - y i| < 5 * (K : ℤ) := by
    have he := abs_lt_of_chiK_ne_zero hK h i
    have : 2 * |((n i - y i : ℤ) : ℝ)| < 5 * (K : ℝ) := by linarith
    exact_mod_cast this
  omega

/-- The cutoff preserves the local supremum bound, Supplement `eq:cut-holder`. -/
private theorem norm_chiK_smul_le (hK : 1 ≤ K) {f : Λ → V}
    (hf : ∀ n, InQ y (8 * K) n → ‖f n‖ ≤ A) (n : Λ) :
    ‖chiK K y n • f n‖ ≤ A := by
  by_cases h : chiK K y n = 0
  · rw [h, zero_smul, norm_zero]
    exact (norm_nonneg _).trans (hf y fun i ↦ by simp)
  rw [norm_smul, Real.norm_of_nonneg (chiK_nonneg _ _)]
  exact (mul_le_of_le_one_left (norm_nonneg _) (chiK_le_one _ _)).trans
    (hf n ((inQ_of_chiK_ne_zero hK h).mono (by omega)))

/-- Hölder bound after localisation in Supplement `eq:cut-holder`. If one cutoff
vanishes, its increment alone controls the surviving term. -/
private theorem norm_chiK_smul_sub_le (hK : 1 ≤ K) {β : ℝ} (hβ : 0 < β) (hβ' : β ≤ 1)
    {f : Λ → V} (hf : ∀ n, InQ y (8 * K) n → ‖f n‖ ≤ A)
    (hh : ∀ n m, InQ y (8 * K) n → InQ y (8 * K) (n + m) →
      ‖f (n + m) - f n‖ ≤ B * ((K : ℝ)⁻¹ * l1 m) ^ β) (n m : Λ) :
    ‖chiK K y (n + m) • f (n + m) - chiK K y n • f n‖ ≤
      (B + 5 * A) * ((K : ℝ)⁻¹ * l1 m) ^ β := by
  have hy : InQ y 0 y := fun i ↦ by simp
  have hA := (norm_nonneg _).trans (hf y (hy.mono (by omega)))
  have hB : 0 ≤ B := by
    have hl : 0 < l1 (e4 0) := by simp [l1, e4, Pi.single_apply, Fin.sum_univ_four]
    have ha := hh y (e4 0) (hy.mono (by omega)) ((hy.add_e 0).mono (by omega))
    exact nonneg_of_mul_nonneg_left ((norm_nonneg _).trans ha) (by positivity)
  let t := ((K : ℝ)⁻¹ * l1 m) ^ β
  have ht : 0 ≤ t := Real.rpow_nonneg (mul_nonneg (by positivity) (l1_nonneg m)) _
  have hc : ‖chiK K y (n + m) - chiK K y n‖ ≤ 5 * t := by
    rw [Real.norm_eq_abs]
    refine le_trans (b := 4 * t) ?_ (by linarith)
    refine min_le_rpow (mul_nonneg (by positivity) (l1_nonneg m)) hβ hβ' ?_ ?_
    · rw [abs_le]
      constructor <;> linarith [chiK_nonneg (K := K) y (n + m), chiK_le_one (K := K) y (n + m),
        chiK_nonneg (K := K) y n, chiK_le_one (K := K) y n]
    · exact (abs_chiK_add_sub_le hK y n m).trans_eq (by ring)
  have hchange (x) (hx : InQ y (8 * K) x) :
      ‖(chiK K y (n + m) - chiK K y n) • f x‖ ≤ 5 * A * t := by
    rw [norm_smul]
    exact (mul_le_mul hc (hf x hx) (norm_nonneg _) (by positivity)).trans_eq (by ring)
  rw [add_mul]
  by_cases hn : chiK K y n = 0
  · by_cases hm : chiK K y (n + m) = 0
    · rw [hn, hm, zero_smul, zero_smul, sub_zero, norm_zero]
      exact add_nonneg (mul_nonneg hB ht) (by positivity)
    rw [hn, zero_smul, sub_zero]
    refine le_add_of_nonneg_of_le (mul_nonneg hB ht) ?_
    simpa only [hn, sub_zero] using
      hchange (n + m) ((inQ_of_chiK_ne_zero hK hm).mono (by omega))
  have hn' := (inQ_of_chiK_ne_zero hK hn).mono (show 5 * (K : ℤ) - 1 ≤ 8 * K by omega)
  rw [show chiK K y (n + m) • f (n + m) - chiK K y n • f n =
    chiK K y (n + m) • (f (n + m) - f n) + (chiK K y (n + m) - chiK K y n) • f n by
      rw [smul_sub, sub_smul]; abel]
  refine (norm_add_le _ _).trans (add_le_add ?_ (hchange n hn'))
  by_cases hm : chiK K y (n + m) = 0
  · rw [hm, zero_smul, norm_zero]
    exact mul_nonneg hB ht
  rw [norm_smul, Real.norm_of_nonneg (chiK_nonneg _ _)]
  exact (mul_le_of_le_one_left (norm_nonneg _) (chiK_le_one _ _)).trans
    (hh n m hn' ((inQ_of_chiK_ne_zero hK hm).mono (by omega)))

/-- Scaled bond differences of the cutoff for Supplement `eq:cut-holder`. -/
private theorem norm_dif_chiK_le (hK : 1 ≤ K) (y n : Λ) (b : Bool) (i : Fin 4) :
    ‖dif (K : ℝ)⁻¹ b i (chiK K y) n‖ ≤ 3 := by
  have h (c : ℤ) (hc : |(c : ℝ)| ≤ 1) :
      ‖(K : ℝ) • (chiK K y (n + c • e4 i) - chiK K y n)‖ ≤ 3 := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ K), Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_left (abs_chiK_shift_sub_le hK y n i c hc)
      (Nat.cast_nonneg K)).trans_eq (by field_simp)
  cases b
  · simpa [dif, dbw, sub_eq_add_neg] using h (-1) (by norm_num)
  · simpa [dif, dfw] using h 1 (by norm_num)

/-- The forward commutator in Supplement `eq:cut-holder`. -/
private theorem norm_dfw_chiK_sub_le (hK : 1 ≤ K) {f : Λ → V}
    (hf : ∀ n, InQ y (8 * K) n → ‖f n‖ ≤ A) (i : Fin 4) (n : Λ) :
    ‖dfw (K : ℝ)⁻¹ i (chiK K y • f) n - chiK K y n • dfw (K : ℝ)⁻¹ i f n‖ ≤ 3 * A := by
  have e : dfw (K : ℝ)⁻¹ i (chiK K y • f) n - chiK K y n • dfw (K : ℝ)⁻¹ i f n =
      dfw (K : ℝ)⁻¹ i (chiK K y) n • f (n + e4 i) := by
    simp only [dfw, Pi.smul_apply', smul_eq_mul]
    module
  rw [e]
  by_cases h : InQ y (8 * K) (n + e4 i)
  · exact (norm_smul_le _ _).trans (mul_le_mul (norm_dif_chiK_le hK y n true i)
      (hf _ h) (norm_nonneg _) (by norm_num))
  have h₀ : chiK K y n = 0 := by
    by_contra hn
    exact h (((inQ_of_chiK_ne_zero hK hn).add_e i).mono (by omega))
  have h₁ : chiK K y (n + e4 i) = 0 := by
    by_contra hn
    exact h ((inQ_of_chiK_ne_zero hK hn).mono (by omega))
  have hA := (norm_nonneg _).trans (hf y fun j ↦ by simp)
  simp only [dfw, h₀, h₁, sub_zero, smul_zero, zero_smul, norm_zero]
  positivity

/-- The backward commutator in Supplement `eq:cut-holder`, summed over four directions. -/
private theorem norm_freeDiv_chiK_sub_le (hK : 1 ≤ K) {f : Fin 4 → Λ → V}
    (hf : ∀ i n, InQ y (8 * K) n → ‖f i n‖ ≤ A) (n : Λ) :
    ‖freeDiv (K : ℝ)⁻¹ (fun i ↦ chiK K y • f i) n -
      chiK K y n • freeDiv (K : ℝ)⁻¹ f n‖ ≤ 12 * A := by
  by_cases hn : InQ y (5 * K + 1) n
  · have hc : ‖chiK K y n‖ ≤ 1 := by
      rw [Real.norm_of_nonneg (chiK_nonneg _ _)]
      exact chiK_le_one _ _
    obtain ⟨he, hb⟩ := cutoff_tensor univ f 0 hc
      (fun i _ ↦ norm_dif_chiK_le hK y n false i)
      (fun i _ ↦ hf i _ ((hn.sub_e i).mono (by omega)))
    unfold freeDiv
    rw [add_zero] at he
    rw [he, sub_add_cancel_left, norm_neg]
    simpa [show (12 : ℝ) * A = 4 * (3 * A) by ring] using hb
  have h₀ : chiK K y n = 0 := by
    by_contra h
    exact hn ((inQ_of_chiK_ne_zero hK h).mono (by omega))
  have h₁ (i) : chiK K y (n - e4 i) = 0 := by
    by_contra h
    have h' := (inQ_of_chiK_ne_zero hK h).add_e i
    rw [sub_add_cancel] at h'
    exact hn (h'.mono (by omega))
  have hA := (norm_nonneg _).trans (hf 0 y fun i ↦ by simp)
  simp only [freeDiv, dbw, Pi.smul_apply', h₁, h₀, zero_smul, sub_zero, smul_zero,
    sum_const_zero, norm_zero]
  positivity

/-- Cutoff step of Supplement `eq:cut-holder`. Given the flat equations on the cube
of side `5K` and bounds on the cube of side `8K`, produce global equations and bounds.
The scalar potential only needs the local supremum bound. -/
theorem exists_hodge_cutoff {K : ℕ} (hK : 1 ≤ K) (y : Λ) {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    {w k : Fin 4 → Fin 4 → Λ → V} {ψ : Λ → V} {p : Fin 4 → Λ → V}
    {q : Fin 4 → Fin 4 → Fin 4 → Λ → V} {M A B P Q : ℝ}
    (hw : ∀ μ ν n, InQ y (8 * K) n → ‖w μ ν n‖ ≤ M)
    (hk : ∀ μ ν n, InQ y (8 * K) n → ‖k μ ν n‖ ≤ A) (hψ : ∀ n, InQ y (8 * K) n → ‖ψ n‖ ≤ A)
    (hkβ : ∀ μ ν n m, InQ y (8 * K) n → InQ y (8 * K) (n + m) →
      ‖k μ ν (n + m) - k μ ν n‖ ≤ B * ((K : ℝ)⁻¹ * l1 m) ^ β)
    (hp : ∀ ν n, InQ y (8 * K) n → ‖p ν n‖ ≤ P)
    (hq : ∀ ρ μ ν n, InQ y (8 * K) n → ‖q ρ μ ν n‖ ≤ Q)
    (hdiv : ∀ ν n, InQ y (5 * K) n → ∑ ρ, dbw (K : ℝ)⁻¹ ρ (w ρ ν) n =
      ∑ ρ, dbw (K : ℝ)⁻¹ ρ (k ρ ν) n + dfw (K : ℝ)⁻¹ ν ψ n + p ν n)
    (hd : ∀ ρ μ ν n, InQ y (5 * K) n → dfw (K : ℝ)⁻¹ ρ (w μ ν) n - dfw (K : ℝ)⁻¹ μ (w ρ ν) n +
      dfw (K : ℝ)⁻¹ ν (w ρ μ) n = q ρ μ ν n) :
    ∃ (p' : Fin 4 → Λ → V) (q' : Fin 4 → Fin 4 → Fin 4 → Λ → V),
      (∀ ν n, ‖p' ν n‖ ≤ P + 12 * M + 15 * A) ∧ (∀ ρ μ ν n, ‖q' ρ μ ν n‖ ≤ Q + 9 * M) ∧
      (∀ μ ν n m, ‖chiK K y (n + m) • k μ ν (n + m) - chiK K y n • k μ ν n‖ ≤
        (B + 5 * A) * ((K : ℝ)⁻¹ * l1 m) ^ β) ∧
      (∀ ν n, ∑ ρ, dbw (K : ℝ)⁻¹ ρ (fun m ↦ chiK K y m • w ρ ν m) n =
        ∑ ρ, dbw (K : ℝ)⁻¹ ρ (fun m ↦ chiK K y m • k ρ ν m) n +
          dfw (K : ℝ)⁻¹ ν (fun m ↦ chiK K y m • ψ m) n + p' ν n) ∧
      ∀ ρ μ ν n, dfw (K : ℝ)⁻¹ ρ (fun m ↦ chiK K y m • w μ ν m) n -
        dfw (K : ℝ)⁻¹ μ (fun m ↦ chiK K y m • w ρ ν m) n +
        dfw (K : ℝ)⁻¹ ν (fun m ↦ chiK K y m • w ρ μ m) n = q' ρ μ ν n := by
  let D (f : Fin 4 → Λ → V) (n : Λ) :=
    freeDiv (K : ℝ)⁻¹ (fun i ↦ chiK K y • f i) n - chiK K y n • freeDiv (K : ℝ)⁻¹ f n
  let F (i : Fin 4) (f : Λ → V) (n : Λ) :=
    dfw (K : ℝ)⁻¹ i (chiK K y • f) n - chiK K y n • dfw (K : ℝ)⁻¹ i f n
  refine ⟨fun ν n ↦ chiK K y n • p ν n + D (w · ν) n - D (k · ν) n - F ν ψ n,
    fun ρ μ ν n ↦ chiK K y n • q ρ μ ν n + F ρ (w μ ν) n - F μ (w ρ ν) n + F ν (w ρ μ) n,
    ?_, ?_, fun μ ν ↦ norm_chiK_smul_sub_le hK hβ0 hβ1.le (hk μ ν) (hkβ μ ν), ?_, ?_⟩
  · intro ν n
    have hw' : ‖D (w · ν) n‖ ≤ 12 * M := norm_freeDiv_chiK_sub_le hK (hw · ν) n
    have hk' : ‖D (k · ν) n‖ ≤ 12 * A := norm_freeDiv_chiK_sub_le hK (hk · ν) n
    have hψ' : ‖F ν ψ n‖ ≤ 3 * A := norm_dfw_chiK_sub_le hK hψ ν n
    grw [norm_sub_le, norm_sub_le, norm_add_le, norm_chiK_smul_le hK (hp ν), hw', hk', hψ']
    exact le_of_eq (by ring)
  · intro ρ μ ν n
    have hw' (i j l) : ‖F i (w j l) n‖ ≤ 3 * M := norm_dfw_chiK_sub_le hK (hw j l) i n
    grw [norm_add_le, norm_sub_le, norm_add_le, norm_chiK_smul_le hK (hq ρ μ ν),
      hw', hw', hw']
    exact le_of_eq (by ring)
  · intro ν n
    have he : chiK K y n • freeDiv (K : ℝ)⁻¹ (w · ν) n =
        chiK K y n • (freeDiv (K : ℝ)⁻¹ (k · ν) n + dfw (K : ℝ)⁻¹ ν ψ n + p ν n) := by
      by_cases hn : chiK K y n = 0
      · simp [hn]
      exact congrArg (chiK K y n • ·) (hdiv ν n ((inQ_of_chiK_ne_zero hK hn).mono (by omega)))
    dsimp only [D, F]
    rw [he, smul_add, smul_add]
    simp only [freeDiv, Pi.smul_def']
    abel
  · intro ρ μ ν n
    have he : chiK K y n • q ρ μ ν n = chiK K y n • (dfw (K : ℝ)⁻¹ ρ (w μ ν) n -
        dfw (K : ℝ)⁻¹ μ (w ρ ν) n + dfw (K : ℝ)⁻¹ ν (w ρ μ) n) := by
      by_cases hn : chiK K y n = 0
      · simp [hn]
      exact congrArg (chiK K y n • ·)
        (hd ρ μ ν n ((inQ_of_chiK_ne_zero hK hn).mono (by omega))).symm
    dsimp only [F]
    rw [he, smul_add, smul_sub]
    abel

/-- The flat interior estimate in the proof of Supplement `eq:cut-holder`. The two
first-order equations are assumed here. The constant depends only on the exponent,
uniformly over cubes, spacings and real Banach spaces. -/
theorem exists_norm_sub_le_of_hodge_interior {β : ℝ} (hβ : 0 < β) (hβ' : β < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
      {K : ℕ}, 1 ≤ K →
      ∀ (y : Fin 4 → ℤ) {w k : Fin 4 → Fin 4 → Λ → V} {ψ : Λ → V} {p : Fin 4 → Λ → V}
        {q : Fin 4 → Fin 4 → Fin 4 → Λ → V} {E : ℝ},
      (∀ n, InQ y (8 * K) n → (∀ μ ν,
        ‖w μ ν n‖ ≤ E ∧ ‖k μ ν n‖ ≤ E ∧ ‖p ν n‖ ≤ E ∧ ∀ ρ, ‖q ρ μ ν n‖ ≤ E) ∧ ‖ψ n‖ ≤ E) →
      (∀ μ ν n m, InQ y (8 * K) n → InQ y (8 * K) (n + m) →
        ‖k μ ν (n + m) - k μ ν n‖ ≤ E * ((K : ℝ)⁻¹ * l1 m) ^ β) →
      (∀ n, InQ y (5 * K) n → ∀ ν, ∑ ρ, dbw (K : ℝ)⁻¹ ρ (w ρ ν) n =
        ∑ ρ, dbw (K : ℝ)⁻¹ ρ (k ρ ν) n + dfw (K : ℝ)⁻¹ ν ψ n + p ν n) →
      (∀ n, InQ y (5 * K) n → ∀ ρ μ ν, dfw (K : ℝ)⁻¹ ρ (w μ ν) n - dfw (K : ℝ)⁻¹ μ (w ρ ν) n +
        dfw (K : ℝ)⁻¹ ν (w ρ μ) n = q ρ μ ν n) →
      ∀ μ ν n m, InQ y (4 * K) n → InQ y (4 * K) (n + m) →
        ‖w μ ν (n + m) - w μ ν n‖ ≤ C * E * ((K : ℝ)⁻¹ * l1 m) ^ β := by
  refine ⟨48 * CS β + 96 * CS' β + 2, ?_, ?_⟩
  · have hc := c0_pos
    have hm := zero_le_one.trans one_le_m1
    have hb := sub_pos.mpr hβ'
    unfold CS CS'
    positivity
  intro V _ _ _ K hK y w k ψ p q E h hhold hdiv hd μ ν n m hn hm
  have hw (i j x) (hx : InQ y (8 * K) x) := ((h x hx).1 i j).1
  have hk (i j x) (hx : InQ y (8 * K) x) := ((h x hx).1 i j).2.1
  obtain ⟨p', q', hp', hq', hk', hdiv', hd'⟩ :=
    exists_hodge_cutoff hK y hβ hβ' hw hk (fun x hx ↦ (h x hx).2) hhold
      (fun i x hx ↦ ((h x hx).1 0 i).2.2.1) (fun i j l x hx ↦ ((h x hx).1 j l).2.2.2 i)
      (fun i x hx ↦ hdiv x hx i) (fun i j l x hx ↦ hd x hx i j l)
  have he := norm_sub_le_of_hodge (ε := (K : ℝ)⁻¹) (by positivity) hβ hβ'
    (w := fun i j x ↦ chiK K y x • w i j x) (k := fun i j x ↦ chiK K y x • k i j x)
    (ψ := fun x ↦ chiK K y x • ψ x)
    (fun i j ↦ norm_chiK_smul_le hK (hw i j)) (fun i j ↦ norm_chiK_smul_le hK (hk i j))
    hk' hp' hq' hdiv' hd' μ ν n m
  have hχ (x) (hx : InQ y (4 * K) x) : chiK K y x = 1 := by
    apply chiK_eq_one hK
    intro i
    have hi := hx i
    exact_mod_cast (show |x i - y i| ≤ 2 * (K : ℤ) by omega)
  rw [hχ _ hm, hχ _ hn, one_smul, one_smul] at he
  exact he.trans_eq (by ring)

end CoreLean.WilsonLoop
