/-
The curvature term of `lem:vector-commutator` of BALABAN_CORE.tex: "For a bond `b` of the domain,
`([h, Δ'(𝐔)]A)(b) = (Δ'(𝐔)A_b)(b)` with the `1`-form `A_b(b') ≔ (h(b₋) - h(b'₋))A(b')`. By `lem:hessian`(ii) only the
bonds `b'` of the plaquettes which contain `b` enter; for them `|h(b₋) - h(b'₋)| ≤ 2m_ha₀` (FINDINGS F549: the core
has `m_ha₀`), … and `eq:hessian` gives the bound." The linearity of `Δ'(𝐔)` (`hessOp'_add_smul`) turns the commutator
into `Δ'(𝐔)A_b`, and `norm_hessOp'_le` bounds it with `m₀ = 2|a|m sup‖A‖`.

* `hessOp'_zero`, `hessOp'_smul`; `comm_hessOp'_eq`; `comm_curv_bound`.
-/
module

public import CoreLean.HessianBound
public import CoreLean.CubicGradient

@[expose] public section

open Matrix Complex
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

variable {N n : ℕ} [NeZero n] (a : ℂ)

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

variable {G : GaugeGroup N}

lemma hessOp'_zero [NeZero N] (hG : G.LieInput) (ha : a ≠ 0) (U : Config N n) :
    hessOp' a hG U (0 : Form1 N n) = 0 := by
  have h := hessOp'_add_smul a hG ha U 0 0 1
  simp only [add_zero, one_smul] at h
  exact left_eq_add.mp h

lemma hessOp'_smul [NeZero N] (hG : G.LieInput) (ha : a ≠ 0) (U : Config N n) (c : ℂ) (A : Form1 N n) :
    hessOp' a hG U (c • A) = c • hessOp' a hG U A := by
  have h := hessOp'_add_smul a hG ha U 0 A c
  rw [zero_add, hessOp'_zero a hG ha U, zero_add] at h
  exact h

/-- **The curvature commutator as `Δ'(𝐔)A_b`**: `h(x)(Δ'A)(b) - (Δ'(hA))(b) = (Δ'A_b)(b)`, `A_b = (h(x) - h)A`. -/
lemma comm_hessOp'_eq [NeZero N] (hG : G.LieInput) (ha : a ≠ 0) (U : Config N n) (h : Site n → ℂ)
    (A : Form1 N n) (x : Site n) :
    h x • hessOp' a hG U A - hessOp' a hG U (fun ν z => h z • A ν z) =
      hessOp' a hG U (fun ν z => (h x - h z) • A ν z) := by
  have e : (fun ν z => (h x - h z) • A ν z : Form1 N n) = h x • A + (-1 : ℂ) • (fun ν z => h z • A ν z) := by
    funext ν z
    show (h x - h z) • A ν z = h x • A ν z + (-1 : ℂ) • (h z • A ν z)
    rw [sub_smul, neg_one_smul, sub_eq_add_neg]
  rw [e, hessOp'_add_smul a hG ha, hessOp'_smul a hG ha, neg_one_smul, sub_eq_add_neg]

/-- **The curvature term of `lem:vector-commutator`**: under the hypotheses of `norm_hessOp'_le` on the plaquettes
`p ∋ b`, with `|h(b₋) - h(b'₋)| ≤ 2|a|m` and `‖A(b')‖ ≤ M` on their bonds,
`‖h(x)(Δ'A)(b) - (Δ'(hA))(b)‖ ≤ C_Δ|a|⁻²ω·2|a|mM`. -/
theorem comm_curv_bound [NeZero N] (hG : G.LieInput) (ha : a ≠ 0) (hn : 1 < n) (U : Config N n)
    (h : Site n → ℂ) (A : Form1 N n) (μ : Fin 4) (x : Site n) {m M ω : ℝ} (hm : 0 ≤ m)
    (hP : ∀ μ' ν' y, μ' < ν' → Contains μ' ν' y μ x →
      ‖(plaq U μ' ν' y : Mat) - 1‖ ≤ 1 / 2 ∧ hs ((plaq U μ' ν' y : Mat) - 1) ≤ ω)
    (hAd : ∀ μ' ν' y, μ' < ν' → Contains μ' ν' y μ x →
      ∀ X : Mat, ‖Ad (U μ' y) X‖ ≤ 2 * ‖X‖ ∧ ‖Ad (U ν' y) X‖ ≤ 2 * ‖X‖)
    (hh : ∀ μ' ν' y, μ' < ν' → Contains μ' ν' y μ x →
      ‖h x - h y‖ ≤ 2 * ‖a‖ * m ∧ ‖h x - h (y + unit n μ')‖ ≤ 2 * ‖a‖ * m ∧
        ‖h x - h (y + unit n ν')‖ ≤ 2 * ‖a‖ * m)
    (hA : ∀ μ' ν' y, μ' < ν' → Contains μ' ν' y μ x →
      ‖A μ' y‖ ≤ M ∧ ‖A ν' (y + unit n μ')‖ ≤ M ∧ ‖A μ' (y + unit n ν')‖ ≤ M ∧ ‖A ν' y‖ ≤ M) :
    ‖h x • hessOp' a hG U A μ x - hessOp' a hG U (fun ν z => h z • A ν z) μ x‖ ≤
      252 * ((N : ℝ) * Real.sqrt N) * (‖a‖ ^ 2)⁻¹ * ω * (2 * ‖a‖ * m * M) := by
  have e := congrFun (congrFun (comm_hessOp'_eq a hG ha U h A x) μ) x
  simp only [Pi.sub_apply, Pi.smul_apply] at e
  rw [e]
  refine norm_hessOp'_le a hG ha hn U _ μ x hP hAd (fun μ' ν' y hlt hc => ?_)
  obtain ⟨h1, h2, h3⟩ := hh μ' ν' y hlt hc
  obtain ⟨a1, a2, a3, a4⟩ := hA μ' ν' y hlt hc
  have hb : ∀ z (Z : Mat), ‖h x - h z‖ ≤ 2 * ‖a‖ * m → ‖Z‖ ≤ M → ‖(h x - h z) • Z‖ ≤ 2 * ‖a‖ * m * M :=
    fun z Z hz hZ => by
      rw [norm_smul]
      exact mul_le_mul hz hZ (norm_nonneg _) (by positivity)
  exact ⟨hb _ _ h1 a1, hb _ _ h2 a2, hb _ _ h3 a3, hb _ _ h1 a4⟩

end CoreLean

end
