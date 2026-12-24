module

public import CoreLean.CubeContour
public import CoreLean.RegularAverages
public import CoreLean.ChartLog
public import CoreLean.LR5

@[expose] public section

/-! # `prop:cube-gauge`, CG2: the field of the contours

Proof of `prop:cube-gauge`, "The gauge of contours": "`‖𝐔^u(b) − id‖ ≤ […] ≤ ½`, and `𝐔^u = e^{ia₀X}` on the bonds of
`□₀` with a `1`-form `X` with values in `𝔤^c` [...] and, by Lemma `lem:logarithm`(i), `a_{n+1}‖X‖_∞ ≤ C₀'Mα'₀`
(`eq:contour-field`)." With `c = e^{α'₁a₀/a_{n+1}}` (condition (ii): `a₀‖A'‖ ≤ α'₁a₀/a_{n+1}`), `c^{8ℓ} ≤ 2` for
`8ℓα'₁a₀/a_{n+1} ≤ log 2`, and `(1 + 2ε)^{3ℓ} − 1 ≤ 12ℓε` for `6ℓε ≤ ½` (`one_add_pow_sub_one_le`), so that
`‖𝐔^u(b) − id‖ ≤ 12ℓε ≤ ½` (`cube_contour_dev`); `X(b) = (ia₀)^{−1}log 𝐔^u(b)` satisfies `e^{ia₀X(b)} = 𝐔^u(b)` and
`a_{n+1}‖X(b)‖ ≤ 24ℓ√Nα'₀a₀/a_{n+1} = 288√Nα'₀Ma_n/a_{n+1}` (`cube_contour_field`), the core's `C₀'Mα'₀` with
`C₀' = 288√N/L` in the place of `768√N/L` (the tree from the corner of the box).
* `cube_contour_dev`, `cube_contour_field`. -/

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceOperators LatticePaths PairConcrete RetainedVariational StepCubes

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => Matˣ

variable {S : SeqDom}

/-- **`‖𝐔^u(b) − id‖ ≤ 12ℓε ≤ ½`** in the gauge of the contours, `ℓ = 12L^{m_M+n}`, `ε = √Nα'₀(a₀/a_{n+1})²`, for
`8ℓα'₁a₀/a_{n+1} ≤ log 2` and `12ℓε ≤ ½`. -/
theorem cube_contour_dev {hG : G.LieInput} {Q : PairSetting hG S} {n : ℕ} (hn : n + 1 ≤ S.k)
    (h10 : 10 * S.L ^ S.mM < S.L ^ S.mT) (k : Fin 4 → Fin (stepQ S n)) {α₀ α₁ : ℝ}
    {q : PairOn (N := N) S (cube0 S n k)} {U : SupportedConfig S (fineSet S (cube0 S n k)) N}
    {A' : XBonds S (cube0 S n k) → Mat} (hq : CubePairRep Q (n + 1) hn (cube0 S n k) α₀ α₁ q U A')
    (hα₀ : 0 ≤ α₀)
    (hsmall₁ : 8 * ((2 * (6 * S.L ^ (S.mM + n)) : ℕ) : ℝ) * (α₁ * a0 S / sp S.L S.k (n + 1)) ≤ Real.log 2)
    (hsmall₀ : 12 * ((2 * (6 * S.L ^ (S.mM + n)) : ℕ) : ℝ) *
      (Real.sqrt N * (α₀ * (a0 S / sp S.L S.k (n + 1)) ^ 2)) ≤ 1 / 2)
    {m : Fin 4 → ℕ} (hm : InBox (fun _ => 2 * (6 * S.L ^ (S.mM + n))) m) {ν : Fin 4}
    (hmν : m ν + 1 < 2 * (6 * S.L ^ (S.mM + n))) :
    ‖(((pairConfig S q).gauge (treeGauge (pairConfig S q) (cubeCorner S n k)) ν
        (pt (cubeCorner S n k) m) : GLN) : Mat) - 1‖ ≤
      12 * ((2 * (6 * S.L ^ (S.mM + n)) : ℕ) : ℝ) * (Real.sqrt N * (α₀ * (a0 S / sp S.L S.k (n + 1)) ^ 2)) := by
  have ha := a0_pos S
  have hsp := Lattices.sp_pos (k := S.k) S.Lpos (n + 1)
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ : ℕ, ℓ = 2 * (6 * S.L ^ (S.mM + n)) := ⟨_, rfl⟩
  obtain ⟨ε, hεd⟩ : ∃ ε : ℝ, ε = Real.sqrt N * (α₀ * (a0 S / sp S.L S.k (n + 1)) ^ 2) := ⟨_, rfl⟩
  rw [← hℓ] at hsmall₁ hsmall₀ hm hmν ⊢
  rw [← hεd] at hsmall₀ ⊢
  have hε : 0 ≤ ε := by rw [hεd]; positivity
  -- the bond bound `c = e^{α'₁a₀/a_{n+1}}`
  have hα₁ : 0 ≤ α₁ := (mul_nonneg hsp.le (supOn_nonneg fun _ => norm_nonneg _)).trans hq.form_sup
  have hc : ∀ b, Real.exp (a0 S * ‖A' b‖) ≤ Real.exp (α₁ * a0 S / sp S.L S.k (n + 1)) := fun b => by
    refine Real.exp_le_exp.2 ?_
    have hb : ‖A' b‖ ≤ sup1On S (cube0 S n k) (formValue S (cube0 S n k) A') := by
      have h1 : ‖formValue S (cube0 S n k) A' b.val.1 b.val.2‖ ≤
          sup1On S (cube0 S n k) (formValue S (cube0 S n k) A') :=
        le_supOn (P := fun q : Fin 4 × Site (SequenceAverages.N0 S) =>
          q.2 ∈ bondsOf (fineSet S (cube0 S n k)) q.1) (f := fun q => ‖formValue S (cube0 S n k) A' q.1 q.2‖)
          (a := b.val) b.2
      have e : formValue S (cube0 S n k) A' b.val.1 b.val.2 = A' b := formValue_on S A' b.2
      rw [e] at h1
      exact h1
    have h2 : sp S.L S.k (n + 1) * ‖A' b‖ ≤ α₁ := (mul_le_mul_of_nonneg_left hb hsp.le).trans hq.form_sup
    rw [div_eq_mul_inv, mul_comm α₁, mul_assoc]
    have h3 : ‖A' b‖ ≤ α₁ * (sp S.L S.k (n + 1))⁻¹ := by
      rw [← div_eq_mul_inv, le_div_iff₀ hsp, mul_comm]; exact h2
    exact mul_le_mul_of_nonneg_left h3 ha.le
  have hc1 : 1 ≤ Real.exp (α₁ * a0 S / sp S.L S.k (n + 1)) := Real.one_le_exp (by positivity)
  have hmain := cube_contour hn h10 k hq hα₀ hc1 hc (hℓ ▸ hm) (hℓ ▸ hmν)
  rw [← hℓ, ← hεd] at hmain
  -- `c^{8ℓ} ≤ 2`
  have hc8 : Real.exp (α₁ * a0 S / sp S.L S.k (n + 1)) ^ (8 * ℓ) ≤ 2 := by
    rw [← Real.exp_nat_mul]
    calc Real.exp (((8 * ℓ : ℕ) : ℝ) * (α₁ * a0 S / sp S.L S.k (n + 1))) ≤ Real.exp (Real.log 2) :=
          Real.exp_le_exp.2 (by push_cast; linarith only [hsmall₁])
      _ = 2 := Real.exp_log (by norm_num)
  have hy : Real.exp (α₁ * a0 S / sp S.L S.k (n + 1)) ^ (8 * ℓ) * ε ≤ 2 * ε := mul_le_mul_of_nonneg_right hc8 hε
  have hy0 : 0 ≤ Real.exp (α₁ * a0 S / sp S.L S.k (n + 1)) ^ (8 * ℓ) * ε := by positivity
  have hk : ((3 * ℓ : ℕ) : ℝ) * (Real.exp (α₁ * a0 S / sp S.L S.k (n + 1)) ^ (8 * ℓ) * ε) ≤ 1 / 2 := by
    push_cast
    have : (3 * (ℓ : ℝ)) * (Real.exp (α₁ * a0 S / sp S.L S.k (n + 1)) ^ (8 * ℓ) * ε) ≤ 3 * ℓ * (2 * ε) :=
      mul_le_mul_of_nonneg_left hy (by positivity)
    linarith only [this, hsmall₀]
  have hpow := one_add_pow_sub_one_le hy0 hk
  have : ((3 * ℓ : ℕ) : ℝ) * (Real.exp (α₁ * a0 S / sp S.L S.k (n + 1)) ^ (8 * ℓ) * ε) ≤ 3 * ℓ * (2 * ε) := by
    push_cast; exact mul_le_mul_of_nonneg_left hy (by positivity)
  linarith only [hmain, hpow, this]

/-- **The field of the contours** (`eq:contour-field`): `𝐔^u(b) = e^{ia₀X(b)}` with
`X(b) = (ia₀)^{−1}log 𝐔^u(b)` and `a_{n+1}‖X(b)‖ ≤ 24ℓ√Nα'₀a₀/a_{n+1}`. -/
theorem cube_contour_field {hG : G.LieInput} {Q : PairSetting hG S} {n : ℕ} (hn : n + 1 ≤ S.k)
    (h10 : 10 * S.L ^ S.mM < S.L ^ S.mT) (k : Fin 4 → Fin (stepQ S n)) {α₀ α₁ : ℝ}
    {q : PairOn (N := N) S (cube0 S n k)} {U : SupportedConfig S (fineSet S (cube0 S n k)) N}
    {A' : XBonds S (cube0 S n k) → Mat} (hq : CubePairRep Q (n + 1) hn (cube0 S n k) α₀ α₁ q U A')
    (hα₀ : 0 ≤ α₀)
    (hsmall₁ : 8 * ((2 * (6 * S.L ^ (S.mM + n)) : ℕ) : ℝ) * (α₁ * a0 S / sp S.L S.k (n + 1)) ≤ Real.log 2)
    (hsmall₀ : 12 * ((2 * (6 * S.L ^ (S.mM + n)) : ℕ) : ℝ) *
      (Real.sqrt N * (α₀ * (a0 S / sp S.L S.k (n + 1)) ^ 2)) ≤ 1 / 2)
    {m : Fin 4 → ℕ} (hm : InBox (fun _ => 2 * (6 * S.L ^ (S.mM + n))) m) {ν : Fin 4}
    (hmν : m ν + 1 < 2 * (6 * S.L ^ (S.mM + n))) :
    let W := (((pairConfig S q).gauge (treeGauge (pairConfig S q) (cubeCorner S n k)) ν
      (pt (cubeCorner S n k) m) : GLN) : Mat)
    NormedSpace.exp ((Complex.I * aC S) • ((Complex.I * aC S)⁻¹ • LogM W)) = W ∧
      sp S.L S.k (n + 1) * ‖(Complex.I * aC S)⁻¹ • LogM W‖ ≤
        24 * ((2 * (6 * S.L ^ (S.mM + n)) : ℕ) : ℝ) * (Real.sqrt N * α₀ * (a0 S / sp S.L S.k (n + 1))) := by
  intro W
  have ha := a0_pos S
  have hsp := Lattices.sp_pos (k := S.k) S.Lpos (n + 1)
  have hdev := cube_contour_dev hn h10 k hq hα₀ hsmall₁ hsmall₀ hm hmν
  have hhalf : ‖W - 1‖ ≤ 1 / 2 := hdev.trans hsmall₀
  have hIa : Complex.I * aC S ≠ 0 := mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.2 ha.ne')
  have hnI : ‖(Complex.I * aC S)⁻¹‖ = (a0 S)⁻¹ := by
    rw [norm_inv, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_of_nonneg ha.le]
  refine ⟨?_, ?_⟩
  · rw [smul_smul, mul_inv_cancel₀ hIa, one_smul]
    exact exp_LogM (by linarith only [hhalf])
  · rw [norm_smul, hnI]
    have hlog := RegularAverages.norm_LogM_le hhalf
    calc sp S.L S.k (n + 1) * ((a0 S)⁻¹ * ‖LogM W‖)
        ≤ sp S.L S.k (n + 1) * ((a0 S)⁻¹ * (2 * (12 * ((2 * (6 * S.L ^ (S.mM + n)) : ℕ) : ℝ) *
          (Real.sqrt N * (α₀ * (a0 S / sp S.L S.k (n + 1)) ^ 2))))) := by
          gcongr
          exact hlog.trans (by linarith only [hdev])
      _ = 24 * ((2 * (6 * S.L ^ (S.mM + n)) : ℕ) : ℝ) * (Real.sqrt N * α₀ * (a0 S / sp S.L S.k (n + 1))) := by
          field_simp
          ring

end RetainedSmallField
end CoreLean

end
