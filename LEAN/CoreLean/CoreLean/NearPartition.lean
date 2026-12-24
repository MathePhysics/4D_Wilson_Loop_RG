module

public import CoreLean.NearActionTerm
public import CoreLean.BlockLattice

@[expose] public section

/-! # The partition of unity of the base points

BALABAN_CORE.tex (`4ce7812bd99d`), `eq:base-point-partition`: "`h^{(j)}_z(x) ≔ Π_μmax{1 − |x_μ − z_μ|/a_j, 0}`, `z ∈ T^{(j)}`,
`x ∈ T^{(0)}`, whose sum over `z ∈ T^{(j)}` is one".

In one coordinate, with `M = L^j` dividing `N` and `2M ⩽ N`: for `a ∈ ℤ/N` with `a = qM + r`, `0 ⩽ r < M`, the multiples of `M`
at the distance less than `M` from `a` are `qM` (at the distance `r`) and `(q + 1)M` (at the distance `M − r`), and their
weights `1 − r/M`, `r/M` add to one (`hat_sum_one`). In four coordinates the sum over the sites of `T^{(j)}` is the product
of the four sums (`hBase_sum_one`).
* `hatW`, `cd_natCast_lt`, `hat_sum_one`, `hBase_sum_one`. -/

open Finset

noncomputable section

namespace CoreLean

namespace Blocks

variable {N : ℕ} [NeZero N]

/-- The weight `max{1 − cd(u)/M, 0}`. -/
def hatW (M : ℕ) (u : ZMod N) : ℝ := max (1 - (cd u : ℝ) / M) 0

/-- `cd(m) = m` for `2m ⩽ N`. -/
lemma cd_natCast_le {m : ℕ} (h : 2 * m ≤ N) : cd ((m : ℤ) : ZMod N) = m := by
  have hN := Nat.pos_of_ne_zero (NeZero.ne N)
  unfold cd
  rw [valMinAbs_intCast (by omega) (by omega)]
  simp

/-- `cd(−m) = m` for `2m ⩽ N`. -/
lemma cd_negCast_le {m : ℕ} (h : 2 * m ≤ N) : cd (-((m : ℤ) : ZMod N)) = m := by
  rw [cd_neg, cd_natCast_le h]

/-- **Only the two neighbouring multiples have positive weight.** -/
lemma hatW_eq_zero {M : ℕ} (hM : 0 < M) (hMN : M ∣ N) (a t : ZMod N) (ht : IsMul M t)
    (h0 : t ≠ (((M * (a.val / M) : ℕ) : ℤ) : ZMod N)) (h1 : t ≠ (((M * (a.val / M + 1) : ℕ) : ℤ) : ZMod N)) :
    hatW M (a - t) = 0 := by
  obtain ⟨s, rfl⟩ := ht
  set u := (a - ((M * s : ℤ) : ZMod N)).valMinAbs with hu
  have hav : (a.val : ℤ) = M * (a.val / M : ℕ) + (a.val % M : ℕ) := by
    exact_mod_cast (Nat.div_add_mod a.val M).symm
  set q := a.val / M
  set r := a.val % M
  have hr : r < M := Nat.mod_lt _ hM
  have ha : a = (((M * q + r : ℤ)) : ZMod N) := by
    rw [← hav]; simp
  -- `u ≡ r` modulo `M`
  have hcong : (M : ℤ) ∣ u - r := by
    have h1 : ((u : ℤ) : ZMod N) = (((M * q + r - M * s : ℤ)) : ZMod N) := by
      rw [hu, ZMod.coe_valMinAbs, ha]; push_cast; ring
    rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at h1
    have h2 : (M : ℤ) ∣ (N : ℤ) := by exact_mod_cast hMN
    have h3 := dvd_trans h2 h1
    have : (M * q + r - M * s : ℤ) - u = M * (q - s) - (u - r) := by ring
    rw [this] at h3
    exact (dvd_sub_right (dvd_mul_right _ _)).1 h3
  -- if `|u| < M` then `t` is one of the two neighbours
  have hbig : M ≤ u.natAbs := by
    by_contra hlt
    push Not at hlt
    obtain ⟨m, hm⟩ := hcong
    have hu1 : -(M : ℤ) < u := by omega
    have hu2 : u < M := by omega
    have hm01 : m = 0 ∨ m = -1 := by
      rcases lt_trichotomy m 0 with hm0 | hm0 | hm0
      · right
        by_contra hne
        have : m ≤ -2 := by omega
        nlinarith
      · left; exact hm0
      · exfalso; nlinarith
    have hval : (a - ((M * s : ℤ) : ZMod N)) = ((u : ℤ) : ZMod N) := by rw [hu, ZMod.coe_valMinAbs]
    rcases hm01 with rfl | rfl
    · apply h0
      have hu' : u = r := by linarith
      rw [hu'] at hval
      have : ((M * s : ℤ) : ZMod N) = a - ((r : ℤ) : ZMod N) := by rw [← hval]; ring
      rw [this, ha]; push_cast; ring
    · apply h1
      have hu' : u = r - M := by linarith
      rw [hu'] at hval
      have : ((M * s : ℤ) : ZMod N) = a - (((r : ℤ) - M : ℤ) : ZMod N) := by rw [← hval]; ring
      rw [this, ha]; push_cast; ring
  unfold hatW cd
  rw [← hu]
  have : (1 : ℝ) ≤ (u.natAbs : ℝ) / M := by
    rw [le_div_iff₀ (by exact_mod_cast hM), one_mul]; exact_mod_cast (by omega : M ≤ u.natAbs)
  rw [max_eq_right (by linarith)]

open Classical in
/-- **The weights of the multiples of `M` add to one.** -/
theorem hat_sum_one {M : ℕ} (hM : 0 < M) (hMN : M ∣ N) (h2 : 2 * M ≤ N) (a : ZMod N) :
    ∑ t ∈ (Finset.univ.filter fun t : ZMod N => IsMul M t), hatW M (a - t) = 1 := by
  classical
  have hav : (a.val : ℤ) = M * (a.val / M : ℕ) + (a.val % M : ℕ) := by
    exact_mod_cast (Nat.div_add_mod a.val M).symm
  set q := a.val / M
  set r := a.val % M
  have hr : r < M := Nat.mod_lt _ hM
  have ha : a = (((M * q + r : ℤ)) : ZMod N) := by rw [← hav]; simp
  set t₀ : ZMod N := (((M * q : ℕ) : ℤ) : ZMod N)
  set t₁ : ZMod N := (((M * (q + 1) : ℕ) : ℤ) : ZMod N)
  have ht₀ : IsMul M t₀ := ⟨q, by simp only [t₀]; push_cast; ring⟩
  have ht₁ : IsMul M t₁ := ⟨q + 1, by simp only [t₁]; push_cast; ring⟩
  have hne : t₀ ≠ t₁ := by
    intro h
    have : ((M : ℤ) : ZMod N) = 0 := by
      have e : t₁ - t₀ = ((M : ℤ) : ZMod N) := by simp only [t₀, t₁]; push_cast; ring
      rw [← e, h, sub_self]
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at this
    have := Int.le_of_dvd (by exact_mod_cast hM) this
    omega
  rw [Finset.sum_eq_add_of_mem t₀ t₁ (Finset.mem_filter.2 ⟨Finset.mem_univ _, ht₀⟩)
    (Finset.mem_filter.2 ⟨Finset.mem_univ _, ht₁⟩) hne
    (fun t ht hts => hatW_eq_zero hM hMN a t (Finset.mem_filter.1 ht).2 hts.1 hts.2)]
  have hd0 : a - t₀ = (((r : ℕ) : ℤ) : ZMod N) := by rw [ha]; simp only [t₀]; push_cast; ring
  have hd1 : a - t₁ = -((((M - r : ℕ) : ℤ)) : ZMod N) := by
    rw [ha]; simp only [t₁]; push_cast [Nat.cast_sub hr.le]; ring
  have hMr : 2 * (M - r) ≤ N := by omega
  have hr2 : 2 * r ≤ N := by omega
  unfold hatW
  rw [hd0, hd1, cd_natCast_le hr2, cd_negCast_le hMr]
  have hMr' : ((M - r : ℕ) : ℝ) = M - r := by rw [Nat.cast_sub hr.le]
  have hMpos : (0 : ℝ) < M := by exact_mod_cast hM
  have hrM : (r : ℝ) ≤ M := by exact_mod_cast hr.le
  rw [hMr', max_eq_left (by rw [sub_nonneg, div_le_one hMpos]; exact hrM),
    max_eq_left (by rw [sub_nonneg, div_le_one hMpos]; linarith [(Nat.cast_nonneg r : (0 : ℝ) ≤ r)])]
  field_simp
  ring

end Blocks

open Classical in
/-- **`Σ_{z ∈ T^{(j)}}h_z = 1`.** -/
theorem hBase_sum_one {n : ℕ} [NeZero n] {L j : ℕ} (hL : 0 < L) (hMN : L ^ j ∣ n) (h2 : 2 * L ^ j ≤ n)
    (x : Site n) : ∑ z ∈ Finset.univ.filter (fun z : Site n => Blocks.InLat L j z), hBase L j z x = 1 := by
  have hset : Finset.univ.filter (fun z : Site n => Blocks.InLat L j z) =
      Fintype.piFinset fun _ => Finset.univ.filter fun t : ZMod n => Blocks.IsMul (L ^ j) t := by
    ext z
    constructor
    · intro h
      exact Fintype.mem_piFinset.2 fun μ => Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 h).2 μ⟩
    · intro h
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, fun μ => (Finset.mem_filter.1 (Fintype.mem_piFinset.1 h μ)).2⟩
  rw [hset]
  have hf : ∀ z : Site n, hBase L j z x = ∏ μ, Blocks.hatW (L ^ j) (x μ - z μ) := fun z => by
    unfold hBase Blocks.hatW
    refine Finset.prod_congr rfl fun μ _ => ?_
    push_cast; rfl
  simp_rw [hf]
  rw [← Finset.prod_univ_sum (fun _ => Finset.univ.filter fun t : ZMod n => Blocks.IsMul (L ^ j) t)
    (fun μ t => Blocks.hatW (L ^ j) (x μ - t))]
  exact Finset.prod_eq_one fun μ _ => Blocks.hat_sum_one (pow_pos hL j) hMN h2 (x μ)

end CoreLean

end
