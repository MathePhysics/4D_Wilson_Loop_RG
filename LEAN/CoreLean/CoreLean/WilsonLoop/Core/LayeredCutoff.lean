module

public import CoreLean.WilsonLoop.Core.Locality
public import CoreLean.WilsonLoop.Core.Sequence
public import CoreLean.WilsonLoop.Core.SiteCutoff

/-!
# A cut-off function adapted to the layers of a sequence of domains

Core, `lem:third-gauge-regular`.

* `exists_layeredCutoff`: a function which is one on a set `X`, vanishes beyond the distance `4a_{i-1}` from the part of `X` in the layer `i ≥ 1` and off the part in the layer zero, and has in `Ω_j` bounded differences in the unit `a_j`.
-/

@[expose] public section

open Finset

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks

/-- **First and second differences of a product** of functions with values in `[0, 1]`: the values at the four corners of a plaquette are `p`, `q`, `r`, `s`. -/
theorem abs_diff_prod_le {ι : Type*} (t : Finset ι) {p q r s a b : ι → ℝ} (hp : ∀ i ∈ t, p i ∈ Set.Icc (0 : ℝ) 1) (hq : ∀ i ∈ t, q i ∈ Set.Icc (0 : ℝ) 1) (hr : ∀ i ∈ t, r i ∈ Set.Icc (0 : ℝ) 1)
    (hs : ∀ i ∈ t, s i ∈ Set.Icc (0 : ℝ) 1) (h₁ : ∀ i ∈ t, |q i - p i| ≤ a i) (h₂ : ∀ i ∈ t, |r i - p i| ≤ a i) (h₃ : ∀ i ∈ t, |s i - q i| ≤ a i) (h₄ : ∀ i ∈ t, |s i - r i| ≤ a i)
    (h₅ : ∀ i ∈ t, |(s i - q i) - (r i - p i)| ≤ b i) :
    (|∏ i ∈ t, q i - ∏ i ∈ t, p i| ≤ ∑ i ∈ t, a i ∧ |∏ i ∈ t, r i - ∏ i ∈ t, p i| ≤ ∑ i ∈ t, a i ∧ |∏ i ∈ t, s i - ∏ i ∈ t, q i| ≤ ∑ i ∈ t, a i ∧ |∏ i ∈ t, s i - ∏ i ∈ t, r i| ≤ ∑ i ∈ t, a i) ∧
      |(∏ i ∈ t, s i - ∏ i ∈ t, q i) - (∏ i ∈ t, r i - ∏ i ∈ t, p i)| ≤ ∑ i ∈ t, b i + (∑ i ∈ t, a i) ^ 2 := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert i t hi ih =>
    have hm (j : ι) (hj : j ∈ t) : j ∈ insert i t := mem_insert_of_mem hj
    have h₀ : i ∈ insert i t := mem_insert_self i t
    obtain ⟨⟨k₁, k₂, k₃, k₄⟩, k₅⟩ := ih (fun j hj ↦ hp j (hm j hj)) (fun j hj ↦ hq j (hm j hj)) (fun j hj ↦ hr j (hm j hj)) (fun j hj ↦ hs j (hm j hj)) (fun j hj ↦ h₁ j (hm j hj)) (fun j hj ↦ h₂ j (hm j hj))
      (fun j hj ↦ h₃ j (hm j hj)) (fun j hj ↦ h₄ j (hm j hj)) (fun j hj ↦ h₅ j (hm j hj))
    have hunit (u : ι → ℝ) (hu : ∀ j ∈ insert i t, u j ∈ Set.Icc (0 : ℝ) 1) : |u i| ≤ 1 ∧ |∏ j ∈ t, u j| ≤ 1 := by
      have e : 0 ≤ ∏ j ∈ t, u j := prod_nonneg fun j hj ↦ (hu j (hm j hj)).1
      exact ⟨abs_le.2 ⟨by linarith only [(hu i h₀).1], (hu i h₀).2⟩, abs_le.2 ⟨by linarith only [e], prod_le_one₀ (fun j hj ↦ (hu j (hm j hj)).1) fun j hj ↦ (hu j (hm j hj)).2⟩⟩
    -- the difference of a product of two factors
    have hmul {x y X Y c d : ℝ} (hx : |x| ≤ 1) (hY : |Y| ≤ 1) (hc : |y - x| ≤ c) (hd : |Y - X| ≤ d) : |y * Y - x * X| ≤ c + d := by
      have e : y * Y - x * X = (y - x) * Y + x * (Y - X) := by ring
      rw [e]
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul]; exact (mul_le_of_le_one_right (abs_nonneg _) hY).trans hc
      · rw [abs_mul]; exact (mul_le_of_le_one_left (abs_nonneg _) hx).trans hd
    have ha : 0 ≤ a i := (abs_nonneg _).trans (h₁ i h₀)
    have hA : 0 ≤ ∑ j ∈ t, a j := (abs_nonneg _).trans k₁
    simp only [prod_insert hi, sum_insert hi]
    refine ⟨⟨hmul (hunit p hp).1 (hunit q hq).2 (h₁ i h₀) k₁, hmul (hunit p hp).1 (hunit r hr).2 (h₂ i h₀) k₂, hmul (hunit q hq).1 (hunit s hs).2 (h₃ i h₀) k₃, hmul (hunit r hr).1 (hunit s hs).2 (h₄ i h₀) k₄⟩, ?_⟩
    obtain ⟨P, hP⟩ : ∃ P : ℝ, P = ∏ j ∈ t, p j := ⟨_, rfl⟩
    obtain ⟨Q, hQ⟩ : ∃ Q : ℝ, Q = ∏ j ∈ t, q j := ⟨_, rfl⟩
    obtain ⟨R, hR⟩ : ∃ R : ℝ, R = ∏ j ∈ t, r j := ⟨_, rfl⟩
    obtain ⟨S, hS⟩ : ∃ S : ℝ, S = ∏ j ∈ t, s j := ⟨_, rfl⟩
    have hS₁ : |S| ≤ 1 := hS ▸ (hunit s hs).2
    have hp₁ : |p i| ≤ 1 := (hunit p hp).1
    rw [← hP, ← hQ, ← hR, ← hS] at k₅ ⊢
    rw [← hS, ← hQ] at k₃
    rw [← hS, ← hR] at k₄
    have e : (s i * S - q i * Q) - (r i * R - p i * P) = ((s i - q i) - (r i - p i)) * S + (q i - p i) * (S - Q) + (r i - p i) * (S - R) + p i * ((S - Q) - (R - P)) := by ring
    have m₁ : |((s i - q i) - (r i - p i)) * S| ≤ b i := by rw [abs_mul]; exact (mul_le_of_le_one_right (abs_nonneg _) hS₁).trans (h₅ i h₀)
    have m₂ : |(q i - p i) * (S - Q)| ≤ a i * ∑ j ∈ t, a j := by rw [abs_mul]; exact mul_le_mul (h₁ i h₀) k₃ (abs_nonneg _) ha
    have m₃ : |(r i - p i) * (S - R)| ≤ a i * ∑ j ∈ t, a j := by rw [abs_mul]; exact mul_le_mul (h₂ i h₀) k₄ (abs_nonneg _) ha
    have m₄ : |p i * ((S - Q) - (R - P))| ≤ ∑ j ∈ t, b j + (∑ j ∈ t, a j) ^ 2 := by rw [abs_mul]; exact (mul_le_of_le_one_left (abs_nonneg _) hp₁).trans k₅
    have n₁ := abs_add_le (((s i - q i) - (r i - p i)) * S + (q i - p i) * (S - Q) + (r i - p i) * (S - R)) (p i * ((S - Q) - (R - P)))
    have n₂ := abs_add_le (((s i - q i) - (r i - p i)) * S + (q i - p i) * (S - Q)) ((r i - p i) * (S - R))
    have n₃ := abs_add_le (((s i - q i) - (r i - p i)) * S) ((q i - p i) * (S - Q))
    have e' : (a i + ∑ j ∈ t, a j) ^ 2 = a i ^ 2 + 2 * (a i * ∑ j ∈ t, a j) + (∑ j ∈ t, a j) ^ 2 := by ring
    rw [e, e']
    linarith only [m₁, m₂, m₃, m₄, n₁, n₂, n₃, sq_nonneg (a i)]

/-- **A cut-off function adapted to the layers** (Core, `lem:third-gauge-regular`): it is one on `X`, where it does not vanish some point of `X` in a layer `i ≤ n` has a distance of at most `4a_{i-1}`, and zero for `i = 0`, and in `Ω_j` its first and second differences are at most `42L⁴` in the unit `a_j`. -/
theorem exists_layeredCutoff {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} (D : DomainSeq S e he R) (hL : 28 ≤ S.L) (hRM : 6 ≤ R * S.L ^ e) {n : ℕ} (hn : n ≤ S.k) (hΩ : D.Ω (n + 1) = ∅) (X : Finset (Site S.size)) :
    ∃ χ : Site S.size → ℝ, (∀ x, χ x ∈ Set.Icc (0 : ℝ) 1) ∧ (∀ y ∈ X, χ y = 1) ∧
      (∀ y, χ y ≠ 0 → ∃ i ≤ n, ∃ x ∈ X, x ∈ D.Ω i ∧ x ∉ D.Ω (i + 1) ∧ dinf y x ≤ if i = 0 then 0 else 4 * S.L ^ (i - 1)) ∧
      (∀ j ≤ n, ∀ x ∈ D.Ω j, ∀ μ, (S.L : ℝ) ^ j * |χ (x + unit _ μ) - χ x| ≤ 42 * (S.L : ℝ) ^ 4) ∧
      ∀ j ≤ n, ∀ x ∈ D.Ω j, ∀ μ ν, ((S.L : ℝ) ^ j) ^ 2 * |(χ (x + unit _ μ + unit _ ν) - χ (x + unit _ μ)) - (χ (x + unit _ ν) - χ x)| ≤ 42 * (S.L : ℝ) ^ 4 := by
  classical
  -- the layer of a site
  have hlayer (x : Site S.size) : ∃ i ≤ n, x ∈ D.Ω i ∧ x ∉ D.Ω (i + 1) ∧ ∀ j ≤ n, x ∈ D.Ω j → j ≤ i := by
    have h₀ : x ∈ D.Ω 0 := by rw [D.Ω_zero]; exact mem_univ x
    refine ⟨Nat.findGreatest (fun i ↦ x ∈ D.Ω i) n, Nat.findGreatest_le n, Nat.findGreatest_spec (P := fun i ↦ x ∈ D.Ω i) (Nat.zero_le n) h₀, fun h ↦ ?_, fun j hj hx ↦ Nat.le_findGreatest hj hx⟩
    by_cases hlt : Nat.findGreatest (fun i ↦ x ∈ D.Ω i) n + 1 ≤ n
    · exact Nat.findGreatest_is_greatest (P := fun i ↦ x ∈ D.Ω i) (Nat.lt_succ_self _) hlt h
    · have h' : Nat.findGreatest (fun i ↦ x ∈ D.Ω i) n = n := by have := Nat.findGreatest_le (P := fun i ↦ x ∈ D.Ω i) n; omega
      rw [h', hΩ] at h
      exact notMem_empty x h
  have hφ (i : ℕ) : ∃ φ : Site S.size → ℝ, IsUnitCutoff S (i - 1) 2 φ ∧ (∀ x ∈ X ∩ (D.Ω i \ D.Ω (i + 1)), φ x = 1) ∧ ∀ x ∉ siteNbhd (X ∩ (D.Ω i \ D.Ω (i + 1))) (if i = 0 then 0 else 4 * S.L ^ (i - 1)), φ x = 0 := by
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · -- in the unit of the lattice every function with values in the unit interval is a cut-off function
      obtain ⟨φ, hφ⟩ : ∃ φ : Site S.size → ℝ, ∀ x, φ x = if x ∈ X ∩ (D.Ω 0 \ D.Ω (0 + 1)) then 1 else 0 := ⟨_, fun _ ↦ rfl⟩
      have h01 (x : Site S.size) : 0 ≤ φ x ∧ φ x ≤ 1 := by rw [hφ]; split_ifs <;> norm_num
      refine ⟨φ, ⟨fun x ↦ h01 x, fun x μ ↦ ?_, fun x μ ν ↦ ?_⟩, fun x hx ↦ by rw [hφ, ite_eq_left hx], fun x hx ↦ ?_⟩
      · rw [Nat.zero_sub, pow_zero, one_mul]
        exact abs_le.2 ⟨by linarith only [h01 x, h01 (x + unit _ μ)], by linarith only [h01 x, h01 (x + unit _ μ)]⟩
      · rw [Nat.zero_sub, pow_zero, one_pow, one_mul]
        exact abs_le.2 ⟨by linarith only [h01 x, h01 (x + unit _ μ), h01 (x + unit _ ν), h01 (x + unit _ μ + unit _ ν)], by linarith only [h01 x, h01 (x + unit _ μ), h01 (x + unit _ ν), h01 (x + unit _ μ + unit _ ν)]⟩
      · rw [hφ, ite_eq_right fun h ↦ hx (mem_siteNbhd.2 ⟨x, h, (dinf_self x).le⟩)]
    · obtain ⟨φ, hφ⟩ : ∃ φ : Site S.size → ℝ, IsSiteCutoff S (i - 1) 0 (4 * S.L ^ (i - 1)) (X ∩ (D.Ω i \ D.Ω (i + 1))) φ := exists_isSiteCutoff S (i - 1) _ (Nat.zero_add _).le
      refine ⟨φ, hφ.isUnitCutoff, fun x hx ↦ hφ.eq_one x (mem_siteNbhd.2 ⟨x, hx, (dinf_self x).le⟩), fun x hx ↦ hφ.eq_zero x ?_⟩
      rwa [ite_eq_right hi.ne'] at hx
  choose φ hφ using hφ
  have hI (i : ℕ) (x : Site S.size) : 1 - φ i x ∈ Set.Icc (0 : ℝ) 1 := ⟨sub_nonneg.2 ((hφ i).1.mem_Icc x).2, sub_le_self _ ((hφ i).1.mem_Icc x).1⟩
  have hL₁ : (1 : ℝ) ≤ S.L := by exact_mod_cast S.L_pos
  -- only three functions vary in a layer
  have hvan (j : ℕ) (hj : j ≤ n) (x : Site S.size) (hx : x ∈ D.Ω j) (hx' : x ∉ D.Ω (j + 1)) (i : ℕ) (hi : i ≤ n) (hij : ¬ (j ≤ i + 1 ∧ i ≤ j + 1)) (y : Site S.size) (hy : dinf x y ≤ 2) : φ i y = 0 := by
    refine (hφ i).2.2 y fun h ↦ ?_
    obtain ⟨z, hz, hyz⟩ := mem_siteNbhd.1 h
    obtain ⟨-, hz⟩ := mem_inter.1 hz
    obtain ⟨hz₁, hz₂⟩ := mem_sdiff.1 hz
    have hyz' : dinf y z ≤ 4 * S.L ^ (i - 1) := hyz.trans (by split_ifs <;> omega)
    have hxz : dinf x z ≤ 3 + 4 * S.L ^ (i - 1) := (dinf_triangle x y z).trans (by omega)
    rcases Nat.lt_or_ge (i + 1) j with h₁ | h₁
    · have hx₂ : x ∈ D.Ω (i + 2) := D.Ω_anti (by omega : i + 2 ≤ j) hx
      have hs : R * S.L ^ e * S.L ^ (i + 1) + 1 ≤ dinf z x - 1 := D.sep (i + 1) (Nat.succ_pos i) (by omega) z (mem_compl.2 hz₂) x hx₂
      have hp : S.L ^ (i - 1) ≤ S.L ^ i := Nat.pow_le_pow_right S.L_pos (Nat.sub_le i 1)
      have hp₁ : 1 ≤ S.L ^ i := Nat.one_le_pow _ _ S.L_pos
      have hp₂ : 6 * (S.L ^ i * 28) ≤ R * S.L ^ e * S.L ^ (i + 1) := by rw [pow_succ]; exact Nat.mul_le_mul hRM (Nat.mul_le_mul_left _ hL)
      rw [dinf_comm] at hxz
      omega
    · have h₂ : j + 2 ≤ i := by omega
      have hx₂ : x ∉ D.Ω (i - 1) := fun h ↦ hx' (D.Ω_anti (by omega : j + 1 ≤ i - 1) h)
      have hz' : z ∈ D.Ω (i - 1 + 1) := by rw [Nat.sub_add_cancel (by omega : 1 ≤ i)]; exact hz₁
      have hs : R * S.L ^ e * S.L ^ (i - 1) + 1 ≤ dinf x z - 1 := D.sep (i - 1) (by omega) (by omega) x (mem_compl.2 hx₂) z hz'
      have hp₁ : 1 ≤ S.L ^ (i - 1) := Nat.one_le_pow _ _ S.L_pos
      have hp₂ : 6 * S.L ^ (i - 1) ≤ R * S.L ^ e * S.L ^ (i - 1) := Nat.mul_le_mul_right _ hRM
      omega
  -- the differences in a layer
  have hdiff (j : ℕ) (hj : j ≤ n) (x : Site S.size) (hx : x ∈ D.Ω j) (hx' : x ∉ D.Ω (j + 1)) (μ ν : Fin 4) :
      |∏ i ∈ range (n + 1), (1 - φ i (x + unit _ μ)) - ∏ i ∈ range (n + 1), (1 - φ i x)| ≤ 6 * (S.L : ℝ) ^ 2 / (S.L : ℝ) ^ j ∧
        |(∏ i ∈ range (n + 1), (1 - φ i (x + unit _ μ + unit _ ν)) - ∏ i ∈ range (n + 1), (1 - φ i (x + unit _ μ))) - (∏ i ∈ range (n + 1), (1 - φ i (x + unit _ ν)) - ∏ i ∈ range (n + 1), (1 - φ i x))| ≤ 42 * (S.L : ℝ) ^ 4 / ((S.L : ℝ) ^ j) ^ 2 := by
    have hj₀ : (0 : ℝ) < (S.L : ℝ) ^ j := by positivity
    obtain ⟨α, hα⟩ : ∃ α : ℝ, α = 2 * (S.L : ℝ) ^ 2 / (S.L : ℝ) ^ j := ⟨_, rfl⟩
    obtain ⟨β, hβ⟩ : ∃ β : ℝ, β = 2 * (S.L : ℝ) ^ 4 / ((S.L : ℝ) ^ j) ^ 2 := ⟨_, rfl⟩
    have hα₀ : 0 ≤ α := by rw [hα]; positivity
    have hβ₀ : 0 ≤ β := by rw [hβ]; positivity
    have hd₀ : dinf x x ≤ 2 := by rw [dinf_self]; exact Nat.zero_le 2
    have hd₁ (κ : Fin 4) : dinf x (x + unit _ κ) ≤ 2 := (dinf_self_add_unit x κ).trans one_le_two
    have hd₂ : dinf x (x + unit _ μ + unit _ ν) ≤ 2 := (dinf_triangle x (x + unit _ μ) _).trans (add_le_add (dinf_self_add_unit x μ) (dinf_self_add_unit (x + unit _ μ) ν))
    -- the unit of a function which varies
    have hun (i : ℕ) (hij : j ≤ i + 1) : (S.L : ℝ) ^ j ≤ (S.L : ℝ) ^ 2 * (S.L : ℝ) ^ (i - 1) := by rw [← pow_add]; exact pow_le_pow_right₀ hL₁ (by omega)
    have hfirst (i : ℕ) (hi : i ∈ range (n + 1)) (y : Site S.size) (κ : Fin 4) (hy : dinf x y ≤ 2) (hy' : dinf x (y + unit _ κ) ≤ 2) : |(1 - φ i (y + unit _ κ)) - (1 - φ i y)| ≤ if j ≤ i + 1 ∧ i ≤ j + 1 then α else 0 := by
      have hi' : i ≤ n := Nat.lt_succ_iff.1 (mem_range.1 hi)
      split_ifs with hij
      · have h : (S.L : ℝ) ^ (i - 1) * |(1 - φ i (y + unit _ κ)) - (1 - φ i y)| ≤ 2 := (hφ i).1.one_sub.diff_le y κ
        rw [hα, le_div_iff₀' hj₀]
        calc (S.L : ℝ) ^ j * |(1 - φ i (y + unit _ κ)) - (1 - φ i y)| ≤ (S.L : ℝ) ^ 2 * (S.L : ℝ) ^ (i - 1) * |(1 - φ i (y + unit _ κ)) - (1 - φ i y)| := mul_le_mul_of_nonneg_right (hun i hij.1) (abs_nonneg _)
          _ = (S.L : ℝ) ^ 2 * ((S.L : ℝ) ^ (i - 1) * |(1 - φ i (y + unit _ κ)) - (1 - φ i y)|) := mul_assoc _ _ _
          _ ≤ (S.L : ℝ) ^ 2 * 2 := mul_le_mul_of_nonneg_left h (by positivity)
          _ = 2 * (S.L : ℝ) ^ 2 := mul_comm _ _
      · rw [hvan j hj x hx hx' i hi' hij y hy, hvan j hj x hx hx' i hi' hij _ hy', sub_self, abs_zero]
    have hsecond (i : ℕ) (hi : i ∈ range (n + 1)) : |((1 - φ i (x + unit _ μ + unit _ ν)) - (1 - φ i (x + unit _ μ))) - ((1 - φ i (x + unit _ ν)) - (1 - φ i x))| ≤ if j ≤ i + 1 ∧ i ≤ j + 1 then β else 0 := by
      have hi' : i ≤ n := Nat.lt_succ_iff.1 (mem_range.1 hi)
      split_ifs with hij
      · obtain ⟨d, hd⟩ : ∃ d : ℝ, d = |((1 - φ i (x + unit _ μ + unit _ ν)) - (1 - φ i (x + unit _ μ))) - ((1 - φ i (x + unit _ ν)) - (1 - φ i x))| := ⟨_, rfl⟩
        have h : ((S.L : ℝ) ^ (i - 1)) ^ 2 * d ≤ 2 := by rw [hd]; exact (hφ i).1.one_sub.second_diff_le x μ ν
        have hd₀ : 0 ≤ d := by rw [hd]; exact abs_nonneg _
        rw [← hd, hβ, le_div_iff₀' (pow_pos hj₀ 2)]
        calc ((S.L : ℝ) ^ j) ^ 2 * d ≤ ((S.L : ℝ) ^ 2 * (S.L : ℝ) ^ (i - 1)) ^ 2 * d := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hj₀.le (hun i hij.1) 2) hd₀
          _ = (S.L : ℝ) ^ 4 * (((S.L : ℝ) ^ (i - 1)) ^ 2 * d) := by ring
          _ ≤ (S.L : ℝ) ^ 4 * 2 := mul_le_mul_of_nonneg_left h (by positivity)
          _ = 2 * (S.L : ℝ) ^ 4 := mul_comm _ _
      · rw [hvan j hj x hx hx' i hi' hij _ hd₂, hvan j hj x hx hx' i hi' hij _ (hd₁ μ), hvan j hj x hx hx' i hi' hij _ (hd₁ ν), hvan j hj x hx hx' i hi' hij x hd₀, sub_self, abs_zero]
    have hcomm : x + unit _ μ + unit _ ν = x + unit _ ν + unit _ μ := add_right_comm _ _ _
    have H := abs_diff_prod_le (range (n + 1)) (p := fun i ↦ 1 - φ i x) (q := fun i ↦ 1 - φ i (x + unit _ μ)) (r := fun i ↦ 1 - φ i (x + unit _ ν)) (s := fun i ↦ 1 - φ i (x + unit _ μ + unit _ ν))
      (a := fun i ↦ if j ≤ i + 1 ∧ i ≤ j + 1 then α else 0) (b := fun i ↦ if j ≤ i + 1 ∧ i ≤ j + 1 then β else 0) (fun i _ ↦ hI i _) (fun i _ ↦ hI i _) (fun i _ ↦ hI i _) (fun i _ ↦ hI i _)
      (fun i hi ↦ hfirst i hi x μ hd₀ (hd₁ μ)) (fun i hi ↦ hfirst i hi x ν hd₀ (hd₁ ν)) (fun i hi ↦ hfirst i hi (x + unit _ μ) ν (hd₁ μ) hd₂)
      (fun i hi ↦ by rw [hcomm]; exact hfirst i hi (x + unit _ ν) μ (hd₁ ν) (hcomm ▸ hd₂)) hsecond
    have hcard (γ : ℝ) (hγ : 0 ≤ γ) : ∑ i ∈ range (n + 1), (if j ≤ i + 1 ∧ i ≤ j + 1 then γ else 0) ≤ 3 * γ := by
      rw [← sum_filter, sum_const, nsmul_eq_mul]
      refine mul_le_mul_of_nonneg_right ?_ hγ
      have hsub : (range (n + 1)).filter (fun i ↦ j ≤ i + 1 ∧ i ≤ j + 1) ⊆ Icc (j - 1) (j + 1) := fun i hi ↦ by
        have h := (mem_filter.1 hi).2
        exact mem_Icc.2 ⟨by omega, h.2⟩
      have hc := card_le_card hsub
      rw [Nat.card_Icc] at hc
      exact_mod_cast hc.trans (by omega : j + 1 + 1 - (j - 1) ≤ 3)
    have hsum : 0 ≤ ∑ i ∈ range (n + 1), (if j ≤ i + 1 ∧ i ≤ j + 1 then α else 0) := sum_nonneg fun i _ ↦ by split_ifs <;> [exact hα₀; exact le_rfl]
    refine ⟨(H.1.1.trans (hcard α hα₀)).trans_eq (by rw [hα]; ring), (H.2.trans (add_le_add (hcard β hβ₀) (pow_le_pow_left₀ hsum (hcard α hα₀) 2))).trans_eq ?_⟩
    rw [hα, hβ]
    field_simp
    ring
  refine ⟨fun x ↦ 1 - ∏ i ∈ range (n + 1), (1 - φ i x), fun x ↦ ?_, fun y hy ↦ ?_, fun y hy ↦ ?_, fun j hj x hx μ ↦ ?_, fun j hj x hx μ ν ↦ ?_⟩
  · have h₀ : 0 ≤ ∏ i ∈ range (n + 1), (1 - φ i x) := prod_nonneg fun i _ ↦ (hI i x).1
    have h₁ : ∏ i ∈ range (n + 1), (1 - φ i x) ≤ 1 := prod_le_one₀ (fun i _ ↦ (hI i x).1) fun i _ ↦ (hI i x).2
    exact ⟨sub_nonneg.2 h₁, sub_le_self _ h₀⟩
  · obtain ⟨i, hi, hx₁, hx₂, -⟩ := hlayer y
    have h : φ i y = 1 := (hφ i).2.1 y (mem_inter.2 ⟨hy, mem_sdiff.2 ⟨hx₁, hx₂⟩⟩)
    dsimp only
    rw [prod_eq_zero (mem_range.2 (Nat.lt_succ_of_le hi)) (by rw [h, sub_self] : 1 - φ i y = 0), sub_zero]
  · by_contra! hno
    refine hy ?_
    dsimp only
    rw [prod_eq_one fun i hi ↦ ?_, sub_self]
    have h : φ i y = 0 := (hφ i).2.2 y fun h ↦ by
      obtain ⟨x, hx, hyx⟩ := mem_siteNbhd.1 h
      obtain ⟨hx₀, hx⟩ := mem_inter.1 hx
      obtain ⟨hx₁, hx₂⟩ := mem_sdiff.1 hx
      exact (hno i (Nat.lt_succ_iff.1 (mem_range.1 hi)) x hx₀ hx₁ hx₂).not_ge hyx
    rw [h, sub_zero]
  · obtain ⟨i, hi, hx₁, hx₂, hmax⟩ := hlayer x
    have hji : (S.L : ℝ) ^ j ≤ (S.L : ℝ) ^ i := pow_le_pow_right₀ hL₁ (hmax j hj hx)
    have h := (le_div_iff₀' (by positivity : (0 : ℝ) < (S.L : ℝ) ^ i)).1 (hdiff i hi x hx₁ hx₂ μ μ).1
    have h₂ : 6 * (S.L : ℝ) ^ 2 ≤ 42 * (S.L : ℝ) ^ 4 := mul_le_mul (by norm_num) (pow_le_pow_right₀ hL₁ (by norm_num)) (by positivity) (by norm_num)
    dsimp only
    rw [sub_sub_sub_cancel_left, abs_sub_comm]
    exact ((mul_le_mul_of_nonneg_right hji (abs_nonneg _)).trans h).trans h₂
  · obtain ⟨i, hi, hx₁, hx₂, hmax⟩ := hlayer x
    have hji : ((S.L : ℝ) ^ j) ^ 2 ≤ ((S.L : ℝ) ^ i) ^ 2 := pow_le_pow_left₀ (by positivity) (pow_le_pow_right₀ hL₁ (hmax j hj hx)) 2
    have h := (le_div_iff₀' (by positivity : (0 : ℝ) < ((S.L : ℝ) ^ i) ^ 2)).1 (hdiff i hi x hx₁ hx₂ μ ν).2
    have e (A B C D : ℝ) : ((1 - A) - (1 - B)) - ((1 - C) - (1 - D)) = -((A - B) - (C - D)) := by ring
    dsimp only
    rw [e, abs_neg]
    exact (mul_le_mul_of_nonneg_right hji (abs_nonneg _)).trans h

end CoreLean.WilsonLoop

end
