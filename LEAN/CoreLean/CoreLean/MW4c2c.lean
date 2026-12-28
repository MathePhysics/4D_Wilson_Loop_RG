module

public import CoreLean.LW3
public import CoreLean.BIW4
public import CoreLean.MW4c2b

@[expose] public section

/-! # `lem:minimiser-walks` on a wide Dirichlet domain `Ω_D`

BALABAN_CORE.tex, `lem:minimiser-walks` (l. 10384), the top-level statement `MinimiserWalksStatementX`: the constants are
chosen in the order of the proof — `thm:walk-structure` with `R_W = 2` (the family of `G`, FINDINGS 9 Dec 2026),
`lem:landau-walks`, `lem:local-units` at the rate `δ₁ = min(δ_sf/2^15, δ_L)`, the frames, the bounds of `𝖢^{(2)}` and
the cone conditions, `c_cube` and `a_w` below all the numbers so far, `lem:block-inverse-walks` (BIW4) at these with the
rate `δ₀ = min(δ₁, δ⋆)`, and `c_E` below its number and those of `𝖢^{(2)}` and of the cones; `m_w` makes `M = RL^{m_M}`
large for the rates `δ₀`, `θ_Γ`, `δ_D` (`LargeFor`), `M_w = L^{m_M}` above the numbers `M⋆` and the thresholds of BIW4 for the
constant `C_Y` of the family of `Y` (`e^{-x} ≤ 1/x`), and `γ₀` makes the conditions linear in `γ` hold. On each
sequence, `mw_perS3`.
* `mM_thr`, `largeFor_thr`, `minimiser_walks_T`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkBridge WalkLocal PartitionUnity SequenceOperators
  CompressedInverse ConcretePairing SFBounds

/-- **A threshold on `m_M`**: `x ≤ L^{m_M}` once `m_M ≥ n`, for the sequences with `L = L₀`. -/
lemma mM_thr (R₀ : SeqDom) (h1 : 1 < R₀.L) (x : ℝ) :
    ∃ n : ℕ, ∀ S : SeqDom, S.L = R₀.L → n ≤ S.mM → x ≤ (S.L : ℝ) ^ S.mM := by
  obtain ⟨n, hn⟩ := pow_unb_R x (by exact_mod_cast h1 : (1 : ℝ) < R₀.L)
  refine ⟨n, fun S hSL hn' => ?_⟩
  have hL1 : (1 : ℝ) ≤ R₀.L := by exact_mod_cast h1.le
  rw [hSL]
  exact hn.le.trans (pow_le_pow_right₀ hL1 hn')

/-- **`M` is large for a fixed rate** once `m_M` is above a threshold (`LargeFor`). -/
lemma largeFor_thr (R₀ : SeqDom) (h1 : 1 < R₀.L) {δ : ℝ} (hδ : 0 < δ) :
    ∃ n : ℕ, ∀ S : SeqDom, S.L = R₀.L → n ≤ S.mM →
      21 * (S.L : ℝ) * (S.L : ℝ) ^ S.mM ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) → LargeFor (S := S) δ := by
  choose nr hnr using fun k : Fin 21 => mM_thr R₀ h1 ((R₀.toContSeq).r1 (1 / 4) (δ / 2 ^ (k : ℕ)))
  choose nr' hnr' using fun k : Fin 21 => mM_thr R₀ h1 ((R₀.toContSeq).r1 (1 / 2) (δ / 2 ^ (k : ℕ)))
  choose nl hnl using fun k : Fin 21 => mM_thr R₀ h1 (16 * Real.log R₀.L / (δ / 2 ^ (k : ℕ)))
  refine ⟨∑ k, nr k + ∑ k, nr' k + ∑ k, nl k, fun S hSL hn hRM k hk => ?_⟩
  have hL1S : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have hXRM : (S.L : ℝ) ^ S.mM ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) :=
    le_trans (le_mul_of_one_le_left (by positivity) (by linarith only [hL1S])) hRM
  have hsr : ∑ k, nr k ≤ S.mM := by omega
  have hsr' : ∑ k, nr' k ≤ S.mM := by omega
  have hsl : ∑ k, nl k ≤ S.mM := by omega
  have h1' : nr ⟨k, by omega⟩ ≤ S.mM :=
    (Finset.single_le_sum (fun i _ => Nat.zero_le (nr i)) (Finset.mem_univ ⟨k, by omega⟩)).trans hsr
  have h2' : nr' ⟨k, by omega⟩ ≤ S.mM :=
    (Finset.single_le_sum (fun i _ => Nat.zero_le (nr' i)) (Finset.mem_univ ⟨k, by omega⟩)).trans hsr'
  have h3' : nl ⟨k, by omega⟩ ≤ S.mM :=
    (Finset.single_le_sum (fun i _ => Nat.zero_le (nl i)) (Finset.mem_univ ⟨k, by omega⟩)).trans hsl
  refine ⟨?_, ?_, ?_⟩
  · rw [r1_congrL hSL]
    exact (hnr ⟨k, by omega⟩ S hSL h1').trans hXRM
  · rw [r1_congrL hSL]
    exact (hnr' ⟨k, by omega⟩ S hSL h2').trans hXRM
  · have hpos : 0 < δ / 2 ^ k := div_pos hδ (by positivity)
    have h := (hnl ⟨k, by omega⟩ S hSL h3').trans hXRM
    rw [div_le_iff₀ hpos] at h
    rw [show Real.log S.L = Real.log R₀.L by rw [hSL], mul_comm (δ / 2 ^ k)]
    exact h

variable {N : ℕ} [NeZero N]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- The summands of a sum of thirteen natural numbers are at most any bound of the sum. -/
lemma idx13 {x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 m : ℕ}
    (h : x1 + x2 + x3 + x4 + x5 + x6 + x7 + x8 + x9 + x10 + x11 + x12 + x13 ≤ m) :
    x1 ≤ m ∧ x2 ≤ m ∧ x3 ≤ m ∧ x4 ≤ m ∧ x5 ≤ m ∧ x6 ≤ m ∧ x7 ≤ m ∧ x8 ≤ m ∧ x9 ≤ m ∧ x10 ≤ m ∧ x11 ≤ m ∧
      x12 ≤ m ∧ x13 ≤ m := by
  omega

/-- The summands of a sum of five natural numbers are at most any bound of the sum. -/
lemma idx5 {x1 x2 x3 x4 x5 m : ℕ} (h : x1 + x2 + x3 + x4 + x5 ≤ m) :
    x1 ≤ m ∧ x2 ≤ m ∧ x3 ≤ m ∧ x4 ≤ m ∧ x5 ≤ m := by
  omega

/-- The summands of a sum of four natural numbers are at most any bound of the sum. -/
lemma idx4 {x1 x2 x3 x4 m : ℕ} (h : x1 + x2 + x3 + x4 ≤ m) : x1 ≤ m ∧ x2 ≤ m ∧ x3 ≤ m ∧ x4 ≤ m := by
  omega

lemma ten_lt_of {a b : ℕ} (h : 10 * a < b) (ha : 1 ≤ a) : 10 < b := by omega

/-- **The conditions on `M` of `mw_perS3` from `LargeFor`.** -/
lemma mw_large {S : SeqDom} {δ₀ θΓ δD : ℝ} (hδDdef : δD = min (θΓ / 8) (δ₀ / 2 ^ 18 / 4))
    (hL0S : LargeFor (S := S) δ₀) (hLD : LargeFor (S := S) δD) :
    (S.toContSeq).r1 (1 / 4) (δ₀ / 2 ^ 18) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) ∧ (S.toContSeq).r1 (1 / 4) (δ₀ / 2 ^ 18 / 2) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) ∧
    4 * Real.log S.L ≤ δ₀ / 2 ^ 18 / 2 * ((S.R * S.L ^ S.mM : ℕ) : ℝ) ∧ (S.toContSeq).r1 (1 / 4) (δ₀ / 4) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) ∧
    (S.toContSeq).r1 (1 / 4) (δ₀ / 8) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) ∧ 4 * Real.log S.L ≤ δ₀ / 8 * ((S.R * S.L ^ S.mM : ℕ) : ℝ) ∧
    (∀ k : ℕ, k ≤ 3 →
      (S.toContSeq).r1 (1 / 4) (min (θΓ / 8) (δ₀ / 2 ^ 18 / 4) / 2 ^ k) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) ∧
      (S.toContSeq).r1 (1 / 2) (min (θΓ / 8) (δ₀ / 2 ^ 18 / 4) / 2 ^ k) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) ∧
      8 * Real.log S.L ≤ min (θΓ / 8) (δ₀ / 2 ^ 18 / 4) / 2 ^ k * ((S.R * S.L ^ S.mM : ℕ) : ℝ)) := by
  have hL1S : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have hlogL : 0 ≤ Real.log S.L := Real.log_nonneg hL1S
  have hr1 : (S.toContSeq).r1 (1 / 4) (δ₀ / 2 ^ 18) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) := (hL0S 18 (by norm_num)).1
  have hr2 : (S.toContSeq).r1 (1 / 4) (δ₀ / 2 ^ 18 / 2) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) := by
    have h := (hL0S 19 (by norm_num)).1
    rwa [show δ₀ / 2 ^ 19 = δ₀ / 2 ^ 18 / 2 by ring] at h
  have hlog : 4 * Real.log S.L ≤ δ₀ / 2 ^ 18 / 2 * ((S.R * S.L ^ S.mM : ℕ) : ℝ) := by
    have h := (hL0S 19 (by norm_num)).2.2
    rw [show δ₀ / 2 ^ 18 / 2 = δ₀ / 2 ^ 19 by ring]
    linarith
  have hBr4 : (S.toContSeq).r1 (1 / 4) (δ₀ / 4) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) := by
    have h := (hL0S 2 (by norm_num)).1
    rwa [show δ₀ / 2 ^ 2 = δ₀ / 4 by ring] at h
  have hBr8 : (S.toContSeq).r1 (1 / 4) (δ₀ / 8) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) := by
    have h := (hL0S 3 (by norm_num)).1
    rwa [show δ₀ / 2 ^ 3 = δ₀ / 8 by ring] at h
  have hBlog : 4 * Real.log S.L ≤ δ₀ / 8 * ((S.R * S.L ^ S.mM : ℕ) : ℝ) := by
    have h := (hL0S 3 (by norm_num)).2.2
    rw [show δ₀ / 8 = δ₀ / 2 ^ 3 by ring]
    linarith
  have hpar : ∀ k : ℕ, k ≤ 3 →
      (S.toContSeq).r1 (1 / 4) (min (θΓ / 8) (δ₀ / 2 ^ 18 / 4) / 2 ^ k) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) ∧
      (S.toContSeq).r1 (1 / 2) (min (θΓ / 8) (δ₀ / 2 ^ 18 / 4) / 2 ^ k) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) ∧
      8 * Real.log S.L ≤ min (θΓ / 8) (δ₀ / 2 ^ 18 / 4) / 2 ^ k * ((S.R * S.L ^ S.mM : ℕ) : ℝ) := by
    intro k hk
    rw [← hδDdef]
    obtain ⟨h1, h2, h3⟩ := hLD k (by omega)
    exact ⟨h1, h2, by linarith⟩
  exact ⟨hr1, hr2, hlog, hBr4, hBr8, hBlog, hpar⟩

/-- **The first condition of BIW4 for `C_Y`** once `M_w ≥ 16K₁/(δ₀γ_b)` (`e^{-x} ≤ 1/x`). -/
lemma mw_bs {S : SeqDom} (R₀ : SeqDom) (hSL : S.L = R₀.L) (RW : ℕ) {δ₀ γb Clf Bw CY : ℝ}
    (hδ₀ : 0 < δ₀) (hγb : 0 < γb)
    (hCYdef : CY = (R₀.toContSeq).c1 (1 / 4) (δ₀ / 8) * (R₀.toContSeq).c1 (1 / 4) (δ₀ / 4) *
      R₀.L * countN2 R₀.L RW ^ 2 * Clf ^ 2 * (2 * Bw)) {K1 : ℝ} (hK1 : 0 ≤ K1)
    (hK1def : K1 = 4 * (R₀.toContSeq).c1 (1 / 2) (δ₀ / 16 / 2) * (Real.sqrt N *
      ((R₀.L : ℝ) ^ 7 * (countND RW * CY))))
    (hMwBs : 16 * K1 / (δ₀ * γb) ≤ (S.L : ℝ) ^ S.mM) :
    4 * (S.toContSeq).c1 (1 / 2) (δ₀ / 16 / 2) * (Real.sqrt N * ((S.L : ℝ) ^ 7 * (countND RW *
      ((S.toContSeq).c1 (1 / 4) (δ₀ / 8) * (S.toContSeq).c1 (1 / 4) (δ₀ / 4) * S.L * countN2 S.L RW ^ 2 *
        Clf ^ 2 * (2 * Bw)) * Real.exp (-(8 * (δ₀ / 16) * (S.L : ℝ) ^ S.mM))))) ≤ γb / 8 := by
  have hLS : (S.L : ℝ) = R₀.L := by exact_mod_cast hSL
  have hL0' : (0 : ℝ) < S.L := by exact_mod_cast S.Lpos
  have hMw0 : (0 : ℝ) < (S.L : ℝ) ^ S.mM := pow_pos hL0' _
  have hy : 0 < δ₀ / 2 * (S.L : ℝ) ^ S.mM := mul_pos (by positivity) hMw0
  have hexp : Real.exp (-(8 * (δ₀ / 16) * (S.L : ℝ) ^ S.mM)) ≤ (δ₀ / 2 * (S.L : ℝ) ^ S.mM)⁻¹ := by
    rw [show 8 * (δ₀ / 16) * (S.L : ℝ) ^ S.mM = δ₀ / 2 * (S.L : ℝ) ^ S.mM by ring, ← one_div]
    exact exp_neg_le_inv hy
  have hCYS : (S.toContSeq).c1 (1 / 4) (δ₀ / 8) * (S.toContSeq).c1 (1 / 4) (δ₀ / 4) * S.L * countN2 S.L RW ^ 2 *
      Clf ^ 2 * (2 * Bw) = CY := by
    rw [hCYdef, CoreLean.SFBounds.c1_congr hSL, CoreLean.SFBounds.c1_congr hSL, hLS, hSL]
  rw [hCYS, CoreLean.SFBounds.c1_congr hSL]
  have e1 : 4 * (R₀.toContSeq).c1 (1 / 2) (δ₀ / 16 / 2) * (Real.sqrt N * ((S.L : ℝ) ^ 7 * (countND RW * CY *
      Real.exp (-(8 * (δ₀ / 16) * (S.L : ℝ) ^ S.mM))))) =
      K1 * Real.exp (-(8 * (δ₀ / 16) * (S.L : ℝ) ^ S.mM)) := by
    rw [hK1def, hLS]
    ring
  rw [e1]
  have h1 : K1 * Real.exp (-(8 * (δ₀ / 16) * (S.L : ℝ) ^ S.mM)) ≤ K1 * (δ₀ / 2 * (S.L : ℝ) ^ S.mM)⁻¹ :=
    mul_le_mul_of_nonneg_left hexp hK1
  have h2 : K1 * (δ₀ / 2 * (S.L : ℝ) ^ S.mM)⁻¹ ≤ γb / 8 := by
    rw [← div_eq_mul_inv, div_le_iff₀ hy]
    rw [div_le_iff₀ (mul_pos hδ₀ hγb)] at hMwBs
    have e : γb / 8 * (δ₀ / 2 * (S.L : ℝ) ^ S.mM) = (S.L : ℝ) ^ S.mM * (δ₀ * γb) / 16 := by ring
    rw [e]
    linarith
  exact h1.trans h2

/-- **The second condition of BIW4 for `C_Y`** once `M_w ≥ 36A/δ₀`. -/
lemma mw_bp {S : SeqDom} (R₀ : SeqDom) (hSL : S.L = R₀.L) (RW : ℕ) {δ₀ γb θΓ Cent Clf Bw CY : ℝ}
    (hδ₀ : 0 < δ₀)
    (hCYdef : CY = (R₀.toContSeq).c1 (1 / 4) (δ₀ / 8) * (R₀.toContSeq).c1 (1 / 4) (δ₀ / 4) *
      R₀.L * countN2 R₀.L RW ^ 2 * Clf ^ 2 * (2 * Bw)) {A : ℝ} (hA : 0 ≤ A)
    (hAdef : A = (R₀.toContSeq).c1 (1 / 2) (θΓ / 4) * countN2 R₀.L RW *
      (8 * (R₀.toContSeq).c1 (1 / 4) θΓ * (R₀.L : ℝ) ^ (2 : ℤ).natAbs * countN2 R₀.L RW * (8 * Cent) *
        (CY + (1 + Real.sqrt N) * γb * (R₀.L : ℝ) ^ 2) * (Cpu R₀.L * (R₀.L : ℝ) ^ 2) * R₀.L))
    (hMwBp : 36 * A / δ₀ ≤ (S.L : ℝ) ^ S.mM) :
    (S.toContSeq).c1 (1 / 2) (θΓ / 4) * countN2 S.L RW *
      (8 * (S.toContSeq).c1 (1 / 4) θΓ * (S.L : ℝ) ^ (2 : ℤ).natAbs * countN2 S.L RW * (8 * Cent) *
        (((S.toContSeq).c1 (1 / 4) (δ₀ / 8) * (S.toContSeq).c1 (1 / 4) (δ₀ / 4) * S.L * countN2 S.L RW ^ 2 *
          Clf ^ 2 * (2 * Bw)) + (1 + Real.sqrt N) * γb * (S.L : ℝ) ^ 2) * (Cpu S.L * (S.L : ℝ) ^ 2) * S.L *
        ((δ₀ / 16 * (S.L : ℝ) ^ S.mM)⁻¹ + Real.exp (-(8 * (δ₀ / 16) * (S.L : ℝ) ^ S.mM)))) ≤ 1 / 2 := by
  have hLS : (S.L : ℝ) = R₀.L := by exact_mod_cast hSL
  have hL0' : (0 : ℝ) < S.L := by exact_mod_cast S.Lpos
  have hMw0 : (0 : ℝ) < (S.L : ℝ) ^ S.mM := pow_pos hL0' _
  have hy : 0 < δ₀ / 2 * (S.L : ℝ) ^ S.mM := mul_pos (by positivity) hMw0
  have hexp : Real.exp (-(8 * (δ₀ / 16) * (S.L : ℝ) ^ S.mM)) ≤ (δ₀ / 2 * (S.L : ℝ) ^ S.mM)⁻¹ := by
    rw [show 8 * (δ₀ / 16) * (S.L : ℝ) ^ S.mM = δ₀ / 2 * (S.L : ℝ) ^ S.mM by ring, ← one_div]
    exact exp_neg_le_inv hy
  have hCYS : (S.toContSeq).c1 (1 / 4) (δ₀ / 8) * (S.toContSeq).c1 (1 / 4) (δ₀ / 4) * S.L * countN2 S.L RW ^ 2 *
      Clf ^ 2 * (2 * Bw) = CY := by
    rw [hCYdef, CoreLean.SFBounds.c1_congr hSL, CoreLean.SFBounds.c1_congr hSL, hLS, hSL]
  rw [hCYS]
  generalize hB : (δ₀ / 16 * (S.L : ℝ) ^ S.mM)⁻¹ + Real.exp (-(8 * (δ₀ / 16) * (S.L : ℝ) ^ S.mM)) = B
  have hsum : B ≤ 18 / (δ₀ * (S.L : ℝ) ^ S.mM) := by
    rw [← hB]
    have e2 : (δ₀ / 16 * (S.L : ℝ) ^ S.mM)⁻¹ = 16 / (δ₀ * (S.L : ℝ) ^ S.mM) := by field_simp
    have e3 : (δ₀ / 2 * (S.L : ℝ) ^ S.mM)⁻¹ = 2 / (δ₀ * (S.L : ℝ) ^ S.mM) := by field_simp
    have e4 : (18 : ℝ) / (δ₀ * (S.L : ℝ) ^ S.mM) = 16 / (δ₀ * (S.L : ℝ) ^ S.mM) + 2 / (δ₀ * (S.L : ℝ) ^ S.mM) := by
      ring
    rw [e2, e4]
    linarith [hexp.trans_eq e3]
  have e1 : (S.toContSeq).c1 (1 / 2) (θΓ / 4) * countN2 S.L RW *
      (8 * (S.toContSeq).c1 (1 / 4) θΓ * (S.L : ℝ) ^ (2 : ℤ).natAbs * countN2 S.L RW * (8 * Cent) *
        (CY + (1 + Real.sqrt N) * γb * (S.L : ℝ) ^ 2) * (Cpu S.L * (S.L : ℝ) ^ 2) * S.L * B) = A * B := by
    rw [hAdef, CoreLean.SFBounds.c1_congr hSL, CoreLean.SFBounds.c1_congr hSL, hLS, hSL]
    ring
  rw [e1]
  have hpos : 0 < δ₀ * (S.L : ℝ) ^ S.mM := mul_pos hδ₀ hMw0
  calc A * B ≤ A * (18 / (δ₀ * (S.L : ℝ) ^ S.mM)) := mul_le_mul_of_nonneg_left hsum hA
    _ ≤ 1 / 2 := by
      rw [mul_div_assoc', div_le_iff₀ hpos]
      rw [div_le_iff₀ hδ₀] at hMwBp
      have e : 1 / 2 * (δ₀ * (S.L : ℝ) ^ S.mM) = (S.L : ℝ) ^ S.mM * δ₀ / 2 := by ring
      rw [e]
      linarith

/-- **The condition of `cor:landau-block-inverse` linear in `γ`** for `γ ≤ γ₀`. -/
lemma mw_small {S : SeqDom} (R₀ : SeqDom) (hSL : S.L = R₀.L) (RW : ℕ) {δ₀ θΓ δD Cinv Clf Kπ γ X Y0 : ℝ}
    (hδDdef : δD = min (θΓ / 8) (δ₀ / 2 ^ 18 / 4))
    (hXdef : X = (R₀.toContSeq).c1 (1 / 2) (δD / 4) * countN2 R₀.L RW *
      ((R₀.toContSeq).c1 (1 / 4) δD * (R₀.L : ℝ) ^ 2 * countN2 R₀.L RW * Cinv *
        ((R₀.toContSeq).c1 (1 / 4) (δ₀ / 2 ^ 18 / 2) * (R₀.toContSeq).c1 (1 / 4) (δ₀ / 2 ^ 18) * R₀.L *
          countN2 R₀.L RW ^ 2 * Clf ^ 2)))
    (hγK : γ * (1 + 2 * Y0 + 2 * (X * Kπ)) ≤ 1) (hY0 : 0 ≤ Y0) (hγ : 0 < γ) :
    (S.toContSeq).c1 (1 / 2) (min (θΓ / 8) (δ₀ / 2 ^ 18 / 4) / 4) * countN2 S.L RW *
      ((S.toContSeq).c1 (1 / 4) (min (θΓ / 8) (δ₀ / 2 ^ 18 / 4)) * (S.L : ℝ) ^ 2 * countN2 S.L RW * Cinv *
        ((S.toContSeq).c1 (1 / 4) (δ₀ / 2 ^ 18 / 2) * (S.toContSeq).c1 (1 / 4) (δ₀ / 2 ^ 18) * S.L *
          countN2 S.L RW ^ 2 * Clf ^ 2 * (Kπ * γ))) ≤ 1 / 2 := by
  have hLS : (S.L : ℝ) = R₀.L := by exact_mod_cast hSL
  rw [← hδDdef]
  have e1 : (S.toContSeq).c1 (1 / 2) (δD / 4) * countN2 S.L RW *
      ((S.toContSeq).c1 (1 / 4) δD * (S.L : ℝ) ^ 2 * countN2 S.L RW * Cinv *
        ((S.toContSeq).c1 (1 / 4) (δ₀ / 2 ^ 18 / 2) * (S.toContSeq).c1 (1 / 4) (δ₀ / 2 ^ 18) * S.L *
          countN2 S.L RW ^ 2 * Clf ^ 2 * (Kπ * γ))) = X * Kπ * γ := by
    rw [hXdef, CoreLean.SFBounds.c1_congr hSL, CoreLean.SFBounds.c1_congr hSL, CoreLean.SFBounds.c1_congr hSL, CoreLean.SFBounds.c1_congr hSL, hLS, hSL]
    ring
  rw [e1]
  have e : γ * (1 + 2 * Y0 + 2 * (X * Kπ)) = γ + 2 * (Y0 * γ) + 2 * (X * Kπ * γ) := by ring
  have h0 : 0 ≤ Y0 * γ := mul_nonneg hY0 hγ.le
  linarith

open Classical in
/-- **The body of `lem:minimiser-walks` on one sequence**, with the explicit families of its inputs and of (i)–(iv)
(`MinimiserWalksStatementX` after its constants). -/
def MWXBody {G : GaugeGroup N} (hG : G.LieInput) (β : ℝ) {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}
    {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD) [Fact (S.IsWide ΩD)] {e m' : ℕ} (hme : m' + 1 ≤ e)
    (heM : e + 1 ≤ S.mM) (RW : ℕ) (hRW : 2 ≤ RW) (RX : ℕ) (hRXW : RX ≤ RW)
    (aw ccube cE δ₀ θΓ γb CQ Cπ Clf Cinv Bw' γ : ℝ) : Prop :=
  let h2 := fun (q : Cube S hM hR) x => hWDir S hM hR hD q x ^ 2
  let hbar2 := fun (q : Cube S hM hR) (c : LBond S) =>
    (((hWDir S hM hR hD q (BlockFormDirichlet.LayerBump.initialFine S c)) ^ 2 : ℝ) : ℂ)
  let KQ := fun (q : DCube hD) (Φ : Quad S N) =>
    LinearMap.toContinuousLinearMap (Qseq S (fun _ => True) (fun W => LogM (W : Mat)) Φ.U ∘ₗ HL (h2 q.1))
  let KQs := fun (q : DCube hD) (Φ : Quad S N) => LinearMap.toContinuousLinearMap
    (QseqStar S (fun _ => True) (fun W => LogM (W : Mat)) Φ.U ∘ₗ ConcretePairing.mulW (hbar2 q.1))
  let ωP := Sum.elim (gwsW hD RW hRW) (lwJPW (dwTW hD RW hRW) (vwTIIW hD RW hRW) (gwsW hD RW hRW))
  let KP := lwKU (ωW' := (dwTW hD RW hRW)) (ωV := (vwTIIW hD RW hRW)) (ωF := (gwsW hD RW hRW)) (dwTK hme heM hD G hG RW hRW) (vwTIIK hG hme heM hD RW hRW) (gwsK hme heM hD G hG RW hRW)
  let ωPd := lwJPW (dwTW hD RW hRW) (vwTIIW hD RW hRW) (gwsW hD RW hRW)
  let KPd := lwKP (ωW' := (dwTW hD RW hRW)) (ωV := (vwTIIW hD RW hRW)) (ωF := (gwsW hD RW hRW)) (dwTK hme heM hD G hG RW hRW) (vwTIIK hG hme heM hD RW hRW) (gwsK hme heM hD G hG RW hRW)
  let ωW := Sum.elim (dwTW hD RW hRW) (lwJPW (dwTW hD RW hRW) (vwTIIW hD RW hRW) (dwTW hD RW hRW))
  let KW := lwKU (ωW' := (dwTW hD RW hRW)) (ωV := (vwTIIW hD RW hRW)) (ωF := (dwTW hD RW hRW)) (dwTK hme heM hD G hG RW hRW) (vwTIIK hG hme heM hD RW hRW) (dwTK hme heM hD G hG RW hRW)
  MWBody hG β hD hRW RX hRXW aw ccube cE δ₀ θΓ γb CQ Cπ Clf Cinv Bw' γ KQ KQs (gwsW hD 2 le_rfl)
    (gwsK hme heM hD G hG 2 le_rfl) ωP KP ωPd KPd ωW KW

open Classical in
/-- **`lem:minimiser-walks` on a wide Dirichlet domain `Ω_D`, every family explicit**: the statement at the actual operators, with the
families of the inputs (`lem:local-units`, `thm:walk-structure`, `lem:landau-walks`, `lem:block-inverse-walks`) and of (i), (ii),
(iii) given by their constructions; only the weights are existential. -/
def MinimiserWalksStatementX (G : GaugeGroup N) (hG : G.LieInput) : Prop :=
  ∀ R₀ : SeqDom, 28 ≤ R₀.L → ∀ β : ℝ, 0 < β → β < 1 → ∀ (RW : ℕ) (hRW : 2 ≤ RW),
  ∃ (m₀ e₀ mw : ℕ) (aw ccube cE δ₀ θΓ γb : ℝ), 0 < aw ∧ 0 < ccube ∧ 0 < cE ∧ 0 < δ₀ ∧ 0 < θΓ ∧
    θΓ ≤ 2 * δ₀ ∧ 0 < γb ∧
  ∀ mM : ℕ, ∃ (CQ Cπ Clf Cinv Bw' γ₀ : ℝ), 0 ≤ CQ ∧ 0 ≤ Cπ ∧ 0 ≤ Clf ∧ 0 ≤ Cinv ∧ 0 ≤ Bw' ∧ 0 < γ₀ ∧
  ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
  ∀ S : SeqDom, S.L = R₀.L → S.mM = mM → ∀ (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R) {e m' : ℕ}
    (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM),
    10 * S.L ^ S.mM < S.L ^ S.mT → 2 ≤ e → m₀ ≤ m' → e₀ ≤ e → mw ≤ S.mM → 21 * R₀.L ≤ S.L ^ (e - m') →
    (∀ l, 4 * SequenceAverages.hS S + 4 ≤ MultiscaleAverages.nn (SequenceAverages.hS S) S.mT S.k l) →
    21 * (S.L : ℝ) * (S.L : ℝ) ^ S.mM ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) →
    27 * ((20 + 2 * RW) * S.L) ≤ S.R →
  ∀ (RX : ℕ), 32 * S.L ≤ RX → ∀ (hRXW : RX ≤ RW),
  ∀ {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD) [Fact (S.IsWide ΩD)],
  MWXBody hG β hD hme heM RW hRW RX hRXW aw ccube cE δ₀ θΓ γb CQ Cπ Clf Cinv Bw' γ

/-- **`lem:minimiser-walks`** (core l. 10384) on a wide Dirichlet domain `Ω_D`. -/
theorem minimiser_walks_T {G : GaugeGroup N} (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) : MinimiserWalksStatementX G hG := by
  intro R₀ h28 β hβ0 hβ1 RW hRW
  have hL1' : 1 < R₀.L := by omega
  have hL3 : 3 ≤ R₀.L := by omega
  have hL0 : (0 : ℝ) < R₀.L := by exact_mod_cast (by omega : 0 < R₀.L)
  have hh₀ : 1 ≤ SequenceAverages.hS R₀ := by unfold SequenceAverages.hS; omega
  -- `thm:walk-structure` with `R_W = 2`
  obtain ⟨m₁, e₁, mw₁, aw₁, cw₁, Bsf, Bw, δsf, haw₁, hcw₁, hBsf, hBsfBw, hδsf, hWS⟩ :=
    walk_structure_T G hGc hG hconn R₀ h28 β hβ0 hβ1 2 le_rfl
  have hBw : 0 ≤ Bw := hBsf.le.trans hBsfBw
  -- `lem:landau-walks`
  obtain ⟨m₂, e₂, mw₂, aw₂, cv, δL, haw₂, hcv, hδL, hLW⟩ := landau_walks_T' G hGc hG hconn R₀ h28 β hβ0 hβ1 RW hRW
  -- `lem:local-units` at the rate `δ₁`
  obtain ⟨δ₁, hδ₁def⟩ : ∃ δ : ℝ, δ = min (δsf / 2 ^ 15) δL := ⟨_, rfl⟩
  have hδ₁ : 0 < δ₁ := hδ₁def ▸ lt_min (by positivity) hδL
  obtain ⟨m₃, e₃, mw₃, Mst₃, cL, cwL, Clf, hcL, -, hClf, hLU⟩ := local_units hG hGc hconn R₀ h28 β hβ0 hβ1 δ₁ hδ₁
  -- the frames, `𝖢^{(2)}`, the cones, `Q` in `𝔤^c`
  obtain ⟨m₄, -, a₄, ha₄, hFW⟩ := frame_walk_data G hGc hG hconn R₀.L hL3
  obtain ⟨cC2, KC2, hcC2, hKC2, hC2⟩ := c2Small_of G hGc (SequenceAverages.hS R₀) hh₀
  obtain ⟨cq, hcq, hQG⟩ := WalkLocalTransports.qgood1_small G hGc (SequenceAverages.hS R₀) hh₀
  obtain ⟨a₅, ha₅, hQ5⟩ := hQ_of_walkConfig hG hGc hconn R₀.L hL3
  -- `c_cube` and `a_w`
  have hL6 : (0 : ℝ) < (R₀.L : ℝ) ^ 6 := by positivity
  obtain ⟨cF, hcFdef⟩ : ∃ c : ℝ, c = min (1 / (864 * (R₀.L : ℝ) ^ 6)) (a₄ / (486 * (R₀.L : ℝ) ^ 6)) := ⟨_, rfl⟩
  have hcF : 0 < cF := hcFdef ▸ lt_min (by positivity) (by positivity)
  obtain ⟨ccube, hccdef⟩ : ∃ c : ℝ, c = min (min cw₁ cv) (min cL cF) := ⟨_, rfl⟩
  have hccube : 0 < ccube := hccdef ▸ lt_min (lt_min hcw₁ hcv) (lt_min hcL hcF)
  have hc1 : ccube ≤ cw₁ := hccdef ▸ (min_le_left _ _).trans (min_le_left _ _)
  have hc2 : ccube ≤ cv := hccdef ▸ (min_le_left _ _).trans (min_le_right _ _)
  have hc3 : ccube ≤ cL := hccdef ▸ (min_le_right _ _).trans (min_le_left _ _)
  have hcFc : ccube ≤ cF := hccdef ▸ (min_le_right _ _).trans (min_le_right _ _)
  have h864 : 864 * (R₀.L : ℝ) ^ 6 * ccube ≤ 1 := by
    have h := hcFc.trans (hcFdef ▸ min_le_left _ _ : cF ≤ 1 / (864 * (R₀.L : ℝ) ^ 6))
    rw [le_div_iff₀ (by positivity)] at h
    linarith
  have h486 : 486 * (R₀.L : ℝ) ^ 6 * ccube ≤ a₄ := by
    have h := hcFc.trans (hcFdef ▸ min_le_right _ _ : cF ≤ a₄ / (486 * (R₀.L : ℝ) ^ 6))
    rw [le_div_iff₀ (by positivity)] at h
    linarith
  obtain ⟨aw, hawdef⟩ : ∃ a : ℝ, a = min (min aw₁ aw₂) a₅ := ⟨_, rfl⟩
  have haw : 0 < aw := hawdef ▸ lt_min (lt_min haw₁ haw₂) ha₅
  have ha1 : aw ≤ aw₁ := hawdef ▸ (min_le_left _ _).trans (min_le_left _ _)
  have ha2 : aw ≤ aw₂ := hawdef ▸ (min_le_left _ _).trans (min_le_right _ _)
  have ha5 : aw ≤ a₅ := hawdef ▸ min_le_right _ _
  -- `lem:block-inverse-walks` (BIW4)
  obtain ⟨δs, hδs, hBIW⟩ := block_inverse_walks_T3 hG hGc hconn R₀ h28 β hβ0 hβ1 ccube hccube aw haw
  obtain ⟨δ₀, hδ₀def⟩ : ∃ δ : ℝ, δ = min δ₁ δs := ⟨_, rfl⟩
  have hδ₀ : 0 < δ₀ := hδ₀def ▸ lt_min hδ₁ hδs
  obtain ⟨m₅, e₅, mw₅, Mst₅, cEB, γb, θΓ, Cent, hcEB, hγb, hδ₀1, hθΓ, hθΓδ, hCent, hB⟩ :=
    hBIW δ₀ hδ₀ (hδ₀def ▸ min_le_right _ _)
  obtain ⟨cE, hcEdef⟩ : ∃ c : ℝ, c = min cEB (min cC2 cq) := ⟨_, rfl⟩
  have hcE : 0 < cE := hcEdef ▸ lt_min hcEB (lt_min hcC2 hcq)
  have hcE1 : cE ≤ cEB := hcEdef ▸ min_le_left _ _
  have hcE2 : cE ≤ cC2 := hcEdef ▸ (min_le_right _ _).trans (min_le_left _ _)
  have hcE3 : cE ≤ cq := hcEdef ▸ (min_le_right _ _).trans (min_le_right _ _)
  -- the rates
  have hδQ : δ₀ ≤ δ₁ := hδ₀def ▸ min_le_left _ _
  have hδL' : δ₀ ≤ δL := hδQ.trans (hδ₁def ▸ min_le_right _ _)
  have hδG : δ₀ / 4 ≤ δsf / 2 ^ 17 := by
    have h : δ₀ ≤ δsf / 2 ^ 15 := hδQ.trans (hδ₁def ▸ min_le_left _ _)
    calc δ₀ / 4 ≤ δsf / 2 ^ 15 / 4 := div_le_div_of_nonneg_right h (by norm_num)
      _ = δsf / 2 ^ 17 := by ring
  have hθδ : θΓ ≤ 2 * δ₀ := by linarith
  obtain ⟨δD, hδDdef⟩ : ∃ δ : ℝ, δ = min (θΓ / 8) (δ₀ / 2 ^ 18 / 4) := ⟨_, rfl⟩
  have hδD : 0 < δD := hδDdef ▸ lt_min (by positivity) (by positivity)
  -- the constant of `Y` and the numbers of the thresholds of BIW4
  have hN2R : 0 ≤ countN2 R₀.L RW := by unfold countN2; positivity
  have hNDR : 0 ≤ countND RW := by unfold countND; positivity
  obtain ⟨CY, hCYdef⟩ : ∃ c : ℝ, c = (R₀.toContSeq).c1 (1 / 4) (δ₀ / 8) * (R₀.toContSeq).c1 (1 / 4) (δ₀ / 4) *
      R₀.L * countN2 R₀.L RW ^ 2 * Clf ^ 2 * (2 * Bw) := ⟨_, rfl⟩
  have hCY : 0 ≤ CY := by
    rw [hCYdef]
    have := c1_nonnegS R₀ (1 / 4) (δ₀ / 8)
    have := c1_nonnegS R₀ (1 / 4) (δ₀ / 4)
    have h2 : 0 ≤ 2 * Bw := by linarith only [hBw]
    positivity
  obtain ⟨K1, hK1def⟩ : ∃ c : ℝ, c = 4 * (R₀.toContSeq).c1 (1 / 2) (δ₀ / 16 / 2) * (Real.sqrt N *
      ((R₀.L : ℝ) ^ 7 * (countND RW * CY))) := ⟨_, rfl⟩
  have hK1 : 0 ≤ K1 := by
    rw [hK1def]
    have := c1_nonnegS R₀ (1 / 2) (δ₀ / 16 / 2)
    positivity
  obtain ⟨A, hAdef⟩ : ∃ c : ℝ, c = (R₀.toContSeq).c1 (1 / 2) (θΓ / 4) * countN2 R₀.L RW *
      (8 * (R₀.toContSeq).c1 (1 / 4) θΓ * (R₀.L : ℝ) ^ (2 : ℤ).natAbs * countN2 R₀.L RW * (8 * Cent) *
        (CY + (1 + Real.sqrt N) * γb * (R₀.L : ℝ) ^ 2) * (Cpu R₀.L * (R₀.L : ℝ) ^ 2) * R₀.L) := ⟨_, rfl⟩
  have hA : 0 ≤ A := by
    rw [hAdef]
    have := c1_nonnegS R₀ (1 / 2) (θΓ / 4)
    have := c1_nonnegS R₀ (1 / 4) θΓ
    have hCpu : 0 ≤ Cpu R₀.L := by have h3 := three_le_Cpu R₀.L; linarith only [h3]
    positivity
  -- the thresholds on `m_M`
  obtain ⟨n0, hn0⟩ := largeFor_thr R₀ hL1' hδ₀
  obtain ⟨nΓ, hnΓ⟩ := largeFor_thr R₀ hL1' hθΓ
  obtain ⟨nD, hnD⟩ := largeFor_thr R₀ hL1' hδD
  obtain ⟨n38, hn38⟩ := mM_thr R₀ hL1' ((R₀.toContSeq).r1 (3 / 8) (dsf0 R₀))
  obtain ⟨nM3, hnM3⟩ := mM_thr R₀ hL1' Mst₃
  obtain ⟨nM5, hnM5⟩ := mM_thr R₀ hL1' Mst₅
  obtain ⟨nBs, hnBs⟩ := mM_thr R₀ hL1' (16 * K1 / (δ₀ * γb))
  obtain ⟨nBp, hnBp⟩ := mM_thr R₀ hL1' (36 * A / δ₀)
  refine ⟨m₁ + m₂ + m₃ + m₄ + m₅, e₁ + e₂ + e₃ + e₅,
    mw₁ + mw₂ + mw₃ + mw₅ + 3 + n0 + nΓ + nD + n38 + nM3 + nM5 + nBs + nBp, aw, ccube, cE, δ₀, θΓ, γb,
    haw, hccube, hcE, hδ₀, hθΓ, hθδ, hγb, ?_⟩
  intro mM
  obtain ⟨Kθ, Kπ, Cπ, hKθ, hKπ, hCπ, hLWS⟩ := hLW mM
  obtain ⟨Cu, -, hLUS⟩ := hLU mM
  -- the constants after `m_M`
  obtain ⟨Cinv, hCinvdef⟩ : ∃ c : ℝ, c = 8 * Cent * (1 + (R₀.toContSeq).c1 (1 / 4) (θΓ / 4)) := ⟨_, rfl⟩
  have hCinv0 : 0 ≤ Cinv := by
    rw [hCinvdef]
    have := c1_nonnegS R₀ (1 / 4) (θΓ / 4)
    positivity
  obtain ⟨X, hXdef⟩ : ∃ c : ℝ, c = (R₀.toContSeq).c1 (1 / 2) (δD / 4) * countN2 R₀.L RW *
      ((R₀.toContSeq).c1 (1 / 4) δD * (R₀.L : ℝ) ^ 2 * countN2 R₀.L RW * Cinv *
        ((R₀.toContSeq).c1 (1 / 4) (δ₀ / 2 ^ 18 / 2) * (R₀.toContSeq).c1 (1 / 4) (δ₀ / 2 ^ 18) * R₀.L *
          countN2 R₀.L RW ^ 2 * Clf ^ 2)) := ⟨_, rfl⟩
  have hX : 0 ≤ X := by
    rw [hXdef]
    have := c1_nonnegS R₀ (1 / 2) (δD / 4)
    have := c1_nonnegS R₀ (1 / 4) δD
    have := c1_nonnegS R₀ (1 / 4) (δ₀ / 2 ^ 18 / 2)
    have := c1_nonnegS R₀ (1 / 4) (δ₀ / 2 ^ 18)
    positivity
  obtain ⟨Y0, hY0def⟩ : ∃ c : ℝ, c = (R₀.toContSeq).c1 (1 / 2) (δL / 2 ^ 17) * countN2 R₀.L RW * Kθ := ⟨_, rfl⟩
  have hY0 : 0 ≤ Y0 := by
    rw [hY0def]
    have := c1_nonnegS R₀ (1 / 2) (δL / 2 ^ 17)
    positivity
  have hXK : 0 ≤ X * Kπ := mul_nonneg hX hKπ
  have hDen : 0 < 1 + 2 * Y0 + 2 * (X * Kπ) := by linarith only [hY0, hXK]
  refine ⟨KC2 * cse R₀, Cπ, Clf, Cinv, 2 * Bw, 1 / (1 + 2 * Y0 + 2 * (X * Kπ)),
    mul_nonneg hKC2 (by unfold cse; positivity), hCπ, hClf, hCinv0, by linarith only [hBw], by positivity, ?_⟩
  intro γ hγ hγ₀ S hSL hmM hM hR e m' hme heM hT10 he hm he₀ hmw hRe hnn hRM hsep RX hRX hRXW ΩD hD hWD
  -- the conditions linear in `γ`
  have hγK : γ * (1 + 2 * Y0 + 2 * (X * Kπ)) ≤ 1 := by
    rw [le_div_iff₀ hDen] at hγ₀
    linarith only [hγ₀]
  have hθγ : (R₀.toContSeq).c1 (1 / 2) (δL / 2 ^ 17) * countN2 R₀.L RW * (Kθ * γ) ≤ 1 / 2 := by
    have e1 : (R₀.toContSeq).c1 (1 / 2) (δL / 2 ^ 17) * countN2 R₀.L RW * (Kθ * γ) = Y0 * γ := by
      rw [hY0def]; ring
    rw [e1]
    have e : γ * (1 + 2 * Y0 + 2 * (X * Kπ)) = γ + 2 * (Y0 * γ) + 2 * (X * Kπ * γ) := by ring
    have h0 : 0 ≤ X * Kπ * γ := mul_nonneg hXK hγ.le
    linarith only [hγK, e, h0, hγ]
  -- the sequence
  have hSh : SequenceAverages.hS S = SequenceAverages.hS R₀ := by unfold SequenceAverages.hS; rw [hSL]
  have h28S : 28 ≤ S.L := hSL ▸ h28
  have hLS : (S.L : ℝ) = R₀.L := by exact_mod_cast hSL
  have hL1S : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have hXRM : (S.L : ℝ) ^ S.mM ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) :=
    le_trans (le_mul_of_one_le_left (by positivity) (by linarith only [hL1S])) hRM
  obtain ⟨i1, i2, i3, i5, iM3, in0, inΓ, inD, in38, inM3, inM5, inBs, inBp⟩ := idx13 hmw
  obtain ⟨j1, j2, j3, j4, j5⟩ := idx5 hm
  obtain ⟨k1, k2, k3, k5⟩ := idx4 he₀
  have hLT : 10 < S.L ^ S.mT := ten_lt_of hT10 (Nat.one_le_pow S.mM S.L S.Lpos)
  have hM3 : 3 ≤ S.mM := iM3
  have hRM64 : 64 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) := by
    have h12 : (12 : ℝ) ≤ (S.L : ℝ) ^ S.mM := by exact_mod_cast hM
    have hL0' : (0 : ℝ) ≤ S.L := by positivity
    have h1 : 21 * (S.L : ℝ) * 12 ≤ 21 * (S.L : ℝ) * (S.L : ℝ) ^ S.mM := mul_le_mul_of_nonneg_left h12 (by positivity)
    linarith only [h1, hRM, hL0']
  have hsep2 : 27 * ((20 + 2 * 2) * S.L) ≤ S.R :=
    le_trans (Nat.mul_le_mul_left 27 (Nat.mul_le_mul_right S.L (Nat.add_le_add_left (Nat.mul_le_mul_left 2 hRW) 20))) hsep
  have hR21 : 21 * S.L ≤ S.R := by
    calc 21 * S.L ≤ (27 * (20 + 2 * RW)) * S.L :=
        Nat.mul_le_mul_right _ (le_trans (by norm_num : 21 ≤ 27 * 20) (Nat.mul_le_mul_left 27 (Nat.le_add_right 20 _)))
      _ = 27 * ((20 + 2 * RW) * S.L) := by ring
      _ ≤ S.R := hsep
  have h120 : 120 ≤ S.L ^ S.mT := le_trans (Nat.mul_le_mul_left 10 hM) hT10.le
  have h16 : (16 : ℝ) ≤ ellT S.L S.mT := by
    have h : (120 : ℝ) ≤ (S.L : ℝ) ^ S.mT := by exact_mod_cast h120
    show (16 : ℝ) ≤ 2 * (S.L : ℝ) ^ S.mT
    linarith only [h]
  have hMw : ∀ {n : ℕ} {x : ℝ}, (∀ S : SeqDom, S.L = R₀.L → n ≤ S.mM → x ≤ (S.L : ℝ) ^ S.mM) → n ≤ S.mM →
      x ≤ (S.L : ℝ) ^ S.mM := fun h hn => h S hSL hn
  have hMst3 : Mst₃ ≤ (S.L : ℝ) ^ S.mM := hMw hnM3 inM3
  have hMst5 : Mst₅ ≤ (S.L : ℝ) ^ S.mM := hMw hnM5 inM5
  have hr38 : S.toContSeq.r1 (3 / 8) (dsf0 S) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) := by
    rw [r1_congrL hSL, dsf0_congr hSL]
    exact (hMw hn38 in38).trans hXRM
  have hL0S : LargeFor (S := S) δ₀ := hn0 S hSL in0 hRM
  have hLΓ : LargeFor (S := S) θΓ := hnΓ S hSL inΓ hRM
  have hLD : LargeFor (S := S) δD := hnD S hSL inD hRM
  have hlogL : 0 ≤ Real.log S.L := Real.log_nonneg hL1S
  -- the conditions on `M` derived from `LargeFor`
  obtain ⟨hr1, hr2, hlog, hBr4, hBr8, hBlog, hpar⟩ := mw_large hδDdef hL0S hLD
  -- the inputs on the sequence
  obtain ⟨-, -, -, bG, hGf, hGx⟩ :=
    hWS S hSL hM hR hme heM hT10 he j1 k1 i1 hRe hnn hRM hsep2 hD
  obtain ⟨-, ⟨bP, hPf, hPx⟩, ⟨bPd, hPdf, hPdx⟩, ⟨bW, hWl, hWf, hWx⟩, -⟩ :=
    hLWS γ hγ hθγ S hSL hmM hM hR hme heM hT10 he j2 k2 i2 hRe hnn hRM hsep hD
  obtain ⟨-, hii, -⟩ := hLUS S hmM hM hR hme heM
    ⟨hSL, hT10, he, j3, k3, i3, hRe, hnn, hRM, hMst3⟩ h16 RW hD Fact.out
  obtain ⟨-, -, -, ⟨bQ, hQf, hxQ⟩, -, ⟨bQs, hQsf, hxQs⟩⟩ := hii (walkZ hD RW) (fun _ => rfl)
  have hBS := hB S hM hR hme heM ⟨hSL, hT10, he, j5, k5, i5, hRe, hnn, hRM, hMst5⟩ RX RW hRX hRXW
    hsep hD
  have hFr : FrameProviderD G hD ccube := frameD_of_vw (vw_frame hD (by rw [hLS]; exact h864)
    (by rw [hLS]; exact h486) (hFW S hSL hM hR hme heM he j4 hRe hT10 hRM hr38 hD))
  -- the thresholds of BIW4 for `C_Y`
  have hMwBs : 16 * K1 / (δ₀ * γb) ≤ (S.L : ℝ) ^ S.mM := hMw hnBs inBs
  have hMwBp : 36 * A / δ₀ ≤ (S.L : ℝ) ^ S.mM := hMw hnBp inBp
  have hBs := mw_bs (N := N) R₀ hSL RW hδ₀ hγb hCYdef hK1 hK1def hMwBs
  have hBp := mw_bp (N := N) R₀ hSL RW hδ₀ hCYdef hA hAdef hMwBp
  -- the condition of `lem:landau-block-inverse` linear in `γ`
  have hsmall := mw_small R₀ hSL RW hδDdef hXdef hγK hY0 hγ (Cinv := Cinv) (Clf := Clf) (Kπ := Kπ)
  -- the expansions of `Q` and `Q^*` cut to `Ω_D`
  have hxQ' := fun Φ : Quad S N => exp_sigF1 (E := LBond S → Matrix (Fin N) (Fin N) ℂ) hD
    (fun Φ => Qseq S (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) Φ.U) Φ
  have hxQs' := fun Φ : Quad S N => exp_sigDat (E := Form1 N (SequenceAverages.N0 S)) hD
    (fun Φ => QseqStar S (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) Φ.U) Φ
  -- `lem:minimiser-walks` on the sequence
  have hmw := mw_perS3 (CQ := KC2 * cse R₀) hG hRW h28S hsep hLT hM3 hRM64 hnn hD RX hRXW hβ0.le hβ1.le hγ.le hδ₀ hδ₀1 hθΓ hθδ hCπ hClf hBw hKπ
    hCent (le_of_eq (by rw [hCinvdef, CoreLean.SFBounds.c1_congr hSL])) hKC2 (le_of_eq (by unfold cse; rw [hLS]))
    (hC2 S hSh hnn) (hQG S hSh hnn) hFr hcE1 hcE2 hcE3 hc1 hc2 hc3 ha1 ha2 hδL' hδQ hδG hr1 hr2 hlog
    (hδDdef ▸ hLD) hLΓ hL0S hBr4 hBr8 hBlog hpar hsmall
    (fun Φ hWC x c => hQ5 S hSL hR21 hnn aw ha5 Φ.U hWC x c)
    hQf (fun q Φ Φ' h => by simp only [h]) (fun Φ _ => hxQ' Φ)
    hQsf (fun q Φ Φ' h => by simp only [h]) (fun Φ _ => hxQs' Φ)
    hGf (fun Φ h1 h2 => hGx Φ ⟨h1, h2⟩)
    hPf hPdf hWl hWf (fun Φ h1 h2 h3 h4 => hPx Φ ⟨h1, h2, h3, h4⟩) (fun Φ h1 h2 h3 h4 => hPdx Φ ⟨h1, h2, h3, h4⟩)
    (fun Φ h1 h2 h3 h4 => hWx Φ ⟨h1, h2, h3, h4⟩)
    (by
      intro CY' I ωY bY KY h1 h2 h3 h4 h5 h6 h7
      exact (hBS CY' ωY bY KY h1 h2 h3 h4 h5 h6).2.2.2 h7)
    hBs hBp
  delta MWXBody
  intro h2 hbar2 KQ KQs ωP KP ωPd KPd ωW KW
  convert hmw using 1

end WalkFamilies
end CoreLean

end
