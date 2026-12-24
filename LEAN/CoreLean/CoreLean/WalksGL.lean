/-
`thm:walks`(iv) of BALABAN_CORE.tex for walk terms whose last factor differs from the middle ones: `G'_ω𝒟'` (the last
factor `K'(h_{□_n})G'_{□_n}h_{□_n}𝒟'`) and the transposed terms `G'^T_ω𝒟'` (the last factor `h_{□₀}G'_{□₀}h_{□₀}𝒟'`),
in the abstract form of `WalksG`.

* `applyEL E Lst l μ = E_{q₁}(⋯E_{q_{n-1}}(Lst_{q_n}μ))`;
* `chain_apply_last`, `walk_bound_last`: `walk_bound` with the last factor `Lst`, whose block bound has the
  constant of the middle factors.
-/
module

public import CoreLean.WalksG

@[expose] public section

open Finset

noncomputable section

namespace CoreLean
namespace WalksG

section BoundsLast

variable {β : Type*} [Fintype β] [DecidableEq β] {D V : Type*} {nrm : V → β → ℝ} {pts : D → Finset β}
  {d : β → β → ℝ} {δ : ℝ}

/-- `E_{q₁}(E_{q₂}(⋯E_{q_{n-1}}(Lst_{q_n}μ)))`. -/
def applyEL (E Lst : D → V → V) : List D → V → V
  | [], μ => μ
  | [q], μ => Lst q μ
  | q :: q' :: l, μ => E q (applyEL E Lst (q' :: l) μ)

/-- One step of the chain: the factor `T` with a block bound in the cube `q₁`. -/
lemma chain_step (hn : ∀ v y, 0 ≤ nrm v y) (T : V → V) {b : ℝ} (hb : 0 ≤ b) {q₁ : D}
    (hT : FBound nrm d δ T (pts q₁) fun _ => b) (v : V) (q : D) (x : β) {R : β → ℝ}
    (hR : ∀ z ∈ pts q₁, ∑ z' ∈ pts q₁, Real.exp (-(δ * d z z')) * nrm v z' ≤ R z) :
    ∑ z ∈ pts q, Real.exp (-(δ * d x z)) * nrm (T v) z ≤ ∑ z ∈ pts q₁, Real.exp (-(δ * d x z)) * (b * R z) := by
  set f : β → ℝ := fun z => Real.exp (-(δ * d x z)) * nrm (T v) z
  have hf0 : ∀ z, 0 ≤ f z := fun z => mul_nonneg (Real.exp_pos _).le (hn _ _)
  have h1 : ∑ z ∈ pts q, f z ≤ ∑ z ∈ pts q₁, f z := by
    rw [← Finset.sum_filter_of_ne (p := fun z => z ∈ pts q₁) fun z _ hz => by
      by_contra hz'
      exact hz (by simp only [f, (hT v z).1 hz', mul_zero])]
    exact Finset.sum_le_sum_of_subset_of_nonneg (fun z hz => (Finset.mem_filter.mp hz).2) fun z _ _ => hf0 z
  refine h1.trans (Finset.sum_le_sum fun z hz => ?_)
  exact mul_le_mul_of_nonneg_left (((hT v z).2 hz).trans (mul_le_mul_of_nonneg_left (hR z hz) hb))
    (Real.exp_pos _).le

/-- **The chain kernel with a different last factor.** -/
lemma chain_apply_last (hn : ∀ v y, 0 ≤ nrm v y) (E Lst : D → V → V) {b : ℝ} (hb : 0 ≤ b)
    (hE : ∀ q, FBound nrm d δ (E q) (pts q) fun _ => b) (hL : ∀ q, FBound nrm d δ (Lst q) (pts q) fun _ => b)
    (μ : V) : ∀ (l : List D) (q : D) (x : β),
      ∑ z ∈ pts q, Real.exp (-(δ * d x z)) * nrm (applyEL E Lst l μ) z ≤
        b ^ l.length * ∑ y' ∈ pts (lastCube q l), Kw pts d δ l x y' * nrm μ y'
  | [], q, x => by simp [applyEL, lastCube, Kw]
  | [q₁], q, x => by
    have h := chain_step hn (Lst q₁) hb (hL q₁) μ q x
      (R := fun z => ∑ y' ∈ pts q₁, Real.exp (-(δ * d z y')) * nrm μ y') fun z _ => le_rfl
    simp only [applyEL, lastCube, List.length_cons, List.length_nil, Kw]
    refine h.trans (le_of_eq ?_)
    simp only [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y' _ => Finset.sum_congr rfl fun z _ => ?_
    ring
  | q₁ :: q₂ :: l, q, x => by
    have ih := fun z => chain_apply_last hn E Lst hb hE hL μ (q₂ :: l) q₁ z
    have h := chain_step hn (E q₁) hb (hE q₁) (applyEL E Lst (q₂ :: l) μ) q x
      (R := fun z => b ^ (q₂ :: l).length * ∑ y' ∈ pts (lastCube q₁ (q₂ :: l)),
        Kw pts d δ (q₂ :: l) z y' * nrm μ y') fun z _ => ih z
    have e1 : applyEL E Lst (q₁ :: q₂ :: l) μ = E q₁ (applyEL E Lst (q₂ :: l) μ) := rfl
    have e2 : lastCube q (q₁ :: q₂ :: l) = lastCube q₁ (q₂ :: l) := rfl
    have e3 : ∀ x y', Kw pts d δ (q₁ :: q₂ :: l) x y' =
        ∑ z ∈ pts q₁, Real.exp (-(δ * d x z)) * Kw pts d δ (q₂ :: l) z y' := fun _ _ => rfl
    rw [e1, e2]
    simp only [e3]
    refine h.trans (le_of_eq ?_)
    simp only [List.length_cons, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y' _ => Finset.sum_congr rfl fun z _ => ?_
    ring

/-- **`eq:walk-bound` with a different last factor**: for the walk `(q₀, l)`, `l ≠ []` meant, the last factor
`Lst_{q_n}` in the place of `E_{q_n}`; for `l = []` the term is `F_{q₀}μ`. -/
theorem walk_bound_last (hn : ∀ v y, 0 ≤ nrm v y) (hd : ∀ y y', 0 ≤ d y y') (hδ : 0 < δ)
    (F E Lst : D → V → V) {bF : β → ℝ} (hbF : ∀ y, 0 ≤ bF y) {b c : ℝ} (hb : 0 ≤ b)
    (hF : ∀ q, FBound nrm d δ (F q) (pts q) bF) (hE : ∀ q, FBound nrm d δ (E q) (pts q) fun _ => b)
    (hL : ∀ q, FBound nrm d δ (Lst q) (pts q) fun _ => b)
    (hsum : ∀ x, ∑ z, Real.exp (-(δ / 2 * d x z)) ≤ c) (q₀ : D) (l : List D) (μ : V) (y : β)
    (Dω : β → ℝ) (hD : ∀ y' ∈ pts (lastCube q₀ l), IsLow pts d l y y' (Dω y')) :
    nrm (F q₀ (applyEL E Lst l μ)) y ≤
      bF y * (b * c) ^ l.length * ∑ y' ∈ pts (lastCube q₀ l), Real.exp (-(δ / 2 * Dω y')) * nrm μ y' := by
  have hc : 0 ≤ c := (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le).trans (hsum y)
  have hR : 0 ≤ bF y * (b * c) ^ l.length *
      ∑ y' ∈ pts (lastCube q₀ l), Real.exp (-(δ / 2 * Dω y')) * nrm μ y' :=
    mul_nonneg (mul_nonneg (hbF y) (pow_nonneg (mul_nonneg hb hc) _))
      (Finset.sum_nonneg fun _ _ => mul_nonneg (Real.exp_pos _).le (hn _ _))
  by_cases hy : y ∈ pts q₀
  · refine (((hF q₀) (applyEL E Lst l μ) y).2 hy).trans ?_
    refine (mul_le_mul_of_nonneg_left (chain_apply_last hn E Lst hb hE hL μ l q₀ y) (hbF y)).trans ?_
    have hK : ∑ y' ∈ pts (lastCube q₀ l), Kw pts d δ l y y' * nrm μ y' ≤
        c ^ l.length * ∑ y' ∈ pts (lastCube q₀ l), Real.exp (-(δ / 2 * Dω y')) * nrm μ y' := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun y' hy' => ?_
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (chain_kernel_le hd hδ hsum l y y' (Dω y') (hD y' hy')) (hn _ _)
    calc bF y * (b ^ l.length * ∑ y' ∈ pts (lastCube q₀ l), Kw pts d δ l y y' * nrm μ y')
        ≤ bF y * (b ^ l.length * (c ^ l.length *
            ∑ y' ∈ pts (lastCube q₀ l), Real.exp (-(δ / 2 * Dω y')) * nrm μ y')) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hK (pow_nonneg hb _)) (hbF y)
      _ = bF y * (b * c) ^ l.length *
            ∑ y' ∈ pts (lastCube q₀ l), Real.exp (-(δ / 2 * Dω y')) * nrm μ y' := by ring
  · rw [((hF q₀) (applyEL E Lst l μ) y).1 hy]
    exact hR

/-- The chain kernel is nonnegative. -/
lemma Kw_nonneg' (δ' : ℝ) : ∀ (l : List D) (x y' : β), 0 ≤ Kw pts d δ' l x y'
  | [], _, _ => (Real.exp_pos _).le
  | _ :: l, _, _ => Finset.sum_nonneg fun z _ => mul_nonneg (Real.exp_pos _).le (Kw_nonneg' δ' l z _)

/-- One step of the chain with a bound of the factor which depends on the point. -/
lemma chain_stepw (hn : ∀ v y, 0 ≤ nrm v y) (T : V → V) {bT : β → ℝ} (hbT : ∀ y, 0 ≤ bT y) {q₁ : D}
    (hT : FBound nrm d δ T (pts q₁) bT) (v : V) (q : D) (x : β) {R : β → ℝ}
    (hR : ∀ z ∈ pts q₁, ∑ z' ∈ pts q₁, Real.exp (-(δ * d z z')) * nrm v z' ≤ R z) :
    ∑ z ∈ pts q, Real.exp (-(δ * d x z)) * nrm (T v) z ≤
      ∑ z ∈ pts q₁, Real.exp (-(δ * d x z)) * (bT z * R z) := by
  set f : β → ℝ := fun z => Real.exp (-(δ * d x z)) * nrm (T v) z
  have hf0 : ∀ z, 0 ≤ f z := fun z => mul_nonneg (Real.exp_pos _).le (hn _ _)
  have h1 : ∑ z ∈ pts q, f z ≤ ∑ z ∈ pts q₁, f z := by
    rw [← Finset.sum_filter_of_ne (p := fun z => z ∈ pts q₁) fun z _ hz => by
      by_contra hz'
      exact hz (by simp only [f, (hT v z).1 hz', mul_zero])]
    exact Finset.sum_le_sum_of_subset_of_nonneg (fun z hz => (Finset.mem_filter.mp hz).2) fun z _ _ => hf0 z
  refine h1.trans (Finset.sum_le_sum fun z hz => ?_)
  exact mul_le_mul_of_nonneg_left (((hT v z).2 hz).trans (mul_le_mul_of_nonneg_left (hR z hz) (hbT z)))
    (Real.exp_pos _).le

/-- `e^{-δd(x, z)}e^{εd(y₀, z)} ≤ e^{εd(y₀, x)}e^{-(δ-ε)d(x, z)}` by the triangle inequality. -/
lemma exp_shift_le (hd_tri : ∀ x y z, d x z ≤ d x y + d y z) {ε : ℝ} (hε : 0 ≤ ε) (y₀ x z : β) :
    Real.exp (-(δ * d x z)) * Real.exp (ε * d y₀ z) ≤
      Real.exp (ε * d y₀ x) * Real.exp (-((δ - ε) * d x z)) := by
  rw [← Real.exp_add, ← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  have := mul_le_mul_of_nonneg_left (hd_tri y₀ x z) hε
  nlinarith
/-- **The chain kernel with a last factor whose bound grows like `e^{εd(y₀, ·)}`**, at the rate `δ - ε`. -/
lemma chain_apply_lastw (hn : ∀ v y, 0 ≤ nrm v y) (hd : ∀ y y', 0 ≤ d y y')
    (hd_tri : ∀ x y z, d x z ≤ d x y + d y z) (E Lst : D → V → V) {b ε : ℝ} (hb : 0 ≤ b) (hε : 0 ≤ ε)
    (hE : ∀ q, FBound nrm d δ (E q) (pts q) fun _ => b) {bL : β → ℝ} (hbL : ∀ y, 0 ≤ bL y)
    (hL : ∀ q, FBound nrm d δ (Lst q) (pts q) bL) (y₀ : β) {A : ℝ}
    (hA : ∀ z, bL z ≤ A * Real.exp (ε * d y₀ z)) (μ : V) :
    ∀ (l : List D), l ≠ [] → ∀ (q : D) (x : β),
      ∑ z ∈ pts q, Real.exp (-(δ * d x z)) * nrm (applyEL E Lst l μ) z ≤
        b ^ (l.length - 1) * (A * Real.exp (ε * d y₀ x)) *
          ∑ y' ∈ pts (lastCube q l), Kw pts d (δ - ε) l x y' * nrm μ y'
  | [], h, _, _ => absurd rfl h
  | [q₁], _, q, x => by
    have hA0 : 0 ≤ A := nonneg_of_mul_nonneg_left (le_trans (hbL y₀) (hA y₀)) (Real.exp_pos _)
    have h := chain_stepw hn (Lst q₁) hbL (hL q₁) μ q x
      (R := fun z => ∑ y' ∈ pts q₁, Real.exp (-(δ * d z y')) * nrm μ y') fun z _ => le_rfl
    have hterm : ∀ z, Real.exp (-(δ * d x z)) * (bL z * ∑ y' ∈ pts q₁, Real.exp (-(δ * d z y')) * nrm μ y') ≤
        A * Real.exp (ε * d y₀ x) * ∑ y' ∈ pts q₁,
          Real.exp (-((δ - ε) * d x z)) * Real.exp (-((δ - ε) * d z y')) * nrm μ y' := fun z => by
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_le_sum fun y' _ => ?_
      have h1 := exp_shift_le (δ := δ) hd_tri hε y₀ x z
      have h2 : Real.exp (-(δ * d z y')) ≤ Real.exp (-((δ - ε) * d z y')) :=
        Real.exp_le_exp.2 (by have := hd z y'; nlinarith)
      have hm := hn μ y'
      have e0 := Real.exp_pos (-(δ * d x z))
      have e1 := Real.exp_pos (ε * d y₀ z)
      have e2 := Real.exp_pos (-(δ * d z y'))
      calc Real.exp (-(δ * d x z)) * (bL z * (Real.exp (-(δ * d z y')) * nrm μ y'))
          ≤ Real.exp (-(δ * d x z)) * (A * Real.exp (ε * d y₀ z) * (Real.exp (-(δ * d z y')) * nrm μ y')) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hA z) (mul_nonneg e2.le hm)) e0.le
        _ = A * (Real.exp (-(δ * d x z)) * Real.exp (ε * d y₀ z)) * (Real.exp (-(δ * d z y')) * nrm μ y') := by
            ring
        _ ≤ A * (Real.exp (ε * d y₀ x) * Real.exp (-((δ - ε) * d x z))) *
              (Real.exp (-((δ - ε) * d z y')) * nrm μ y') :=
            mul_le_mul (mul_le_mul_of_nonneg_left h1 hA0) (mul_le_mul_of_nonneg_right h2 hm)
              (mul_nonneg e2.le hm) (mul_nonneg hA0 (by positivity))
        _ = A * Real.exp (ε * d y₀ x) * (Real.exp (-((δ - ε) * d x z)) * Real.exp (-((δ - ε) * d z y')) *
              nrm μ y') := by ring
    have e1 : applyEL E Lst [q₁] μ = Lst q₁ μ := rfl
    have e2 : lastCube q [q₁] = q₁ := rfl
    have e3 : ∀ x y', Kw pts d (δ - ε) [q₁] x y' =
        ∑ z ∈ pts q₁, Real.exp (-((δ - ε) * d x z)) * Real.exp (-((δ - ε) * d z y')) := fun _ _ => rfl
    rw [e1, e2]
    simp only [e3]
    refine h.trans ((Finset.sum_le_sum fun z _ => hterm z).trans (le_of_eq ?_))
    have e4 : [q₁].length - 1 = 0 := rfl
    rw [e4, pow_zero, one_mul, ← Finset.mul_sum, Finset.sum_comm]
    congr 1
    exact Finset.sum_congr rfl fun y' _ => (Finset.sum_mul _ _ _).symm
  | q₁ :: q₂ :: l, _, q, x => by
    have ih := fun z => chain_apply_lastw hn hd hd_tri E Lst hb hε hE hbL hL y₀ hA μ (q₂ :: l)
      (List.cons_ne_nil _ _) q₁ z
    have hA0 : 0 ≤ A := nonneg_of_mul_nonneg_left (le_trans (hbL y₀) (hA y₀)) (Real.exp_pos _)
    set m := (q₂ :: l).length - 1
    set Sz : β → ℝ := fun z => ∑ y' ∈ pts (lastCube q₁ (q₂ :: l)), Kw pts d (δ - ε) (q₂ :: l) z y' * nrm μ y'
    have hS : ∀ z, 0 ≤ Sz z := fun z => Finset.sum_nonneg fun y' _ =>
      mul_nonneg (Kw_nonneg' (pts := pts) (d := d) (δ - ε) (q₂ :: l) z y') (hn μ y')
    have h := chain_step hn (E q₁) hb (hE q₁) (applyEL E Lst (q₂ :: l) μ) q x
      (R := fun z => b ^ m * (A * Real.exp (ε * d y₀ z)) * Sz z) fun z _ => ih z
    have hterm : ∀ z, Real.exp (-(δ * d x z)) * (b * (b ^ m * (A * Real.exp (ε * d y₀ z)) * Sz z)) ≤
        b ^ (m + 1) * (A * Real.exp (ε * d y₀ x)) * (Real.exp (-((δ - ε) * d x z)) * Sz z) := fun z => by
      have h1 := exp_shift_le (δ := δ) hd_tri hε y₀ x z
      have hbp : 0 ≤ b ^ m := pow_nonneg hb _
      calc Real.exp (-(δ * d x z)) * (b * (b ^ m * (A * Real.exp (ε * d y₀ z)) * Sz z))
          = (b * b ^ m * A) * (Real.exp (-(δ * d x z)) * Real.exp (ε * d y₀ z)) * Sz z := by ring
        _ ≤ (b * b ^ m * A) * (Real.exp (ε * d y₀ x) * Real.exp (-((δ - ε) * d x z))) * Sz z :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (by positivity)) (hS z)
        _ = _ := by rw [pow_succ]; ring
    have e1 : applyEL E Lst (q₁ :: q₂ :: l) μ = E q₁ (applyEL E Lst (q₂ :: l) μ) := rfl
    have e2 : lastCube q (q₁ :: q₂ :: l) = lastCube q₁ (q₂ :: l) := rfl
    have e3 : ∀ x y', Kw pts d (δ - ε) (q₁ :: q₂ :: l) x y' =
        ∑ z ∈ pts q₁, Real.exp (-((δ - ε) * d x z)) * Kw pts d (δ - ε) (q₂ :: l) z y' := fun _ _ => rfl
    have e4 : (q₁ :: q₂ :: l).length - 1 = m + 1 := by simp [m]
    rw [e1, e2, e4]
    simp only [e3]
    refine h.trans ((Finset.sum_le_sum fun z _ => hterm z).trans (le_of_eq ?_))
    rw [← Finset.mul_sum]
    congr 1
    simp only [Sz, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun y' _ => Finset.sum_congr rfl fun z _ => by ring

/-- **`eq:walk-bound` with a last factor whose bound grows like `e^{εd(y, ·)}`**: for the walk `(q₀, l)`, `l ≠ []`,
`[F_{q₀}E_{q₁}⋯Lst_{q_n}μ]_y ≤ b_F(y)Ab^{n-1}cⁿ Σ_{y'} e^{-((δ-ε)/2)d(ω, y, y')}[μ]_{y'}` when the bound of the
last factor at `z` is at most `Ae^{εd(y, z)}` and `Σ_z e^{-((δ-ε)/2)d(x, z)} ≤ c`. -/
theorem walk_bound_lastw (hn : ∀ v y, 0 ≤ nrm v y) (hd : ∀ y y', 0 ≤ d y y') (hd0 : ∀ y, d y y = 0)
    (hd_tri : ∀ x y z, d x z ≤ d x y + d y z) {ε : ℝ} (hε : 0 ≤ ε) (hδε : 0 < δ - ε)
    (F E Lst : D → V → V) {bF : β → ℝ} (hbF : ∀ y, 0 ≤ bF y) {b c : ℝ} (hb : 0 ≤ b)
    (hF : ∀ q, FBound nrm d δ (F q) (pts q) bF) (hE : ∀ q, FBound nrm d δ (E q) (pts q) fun _ => b)
    {bL : β → ℝ} (hbL : ∀ y, 0 ≤ bL y) (hL : ∀ q, FBound nrm d δ (Lst q) (pts q) bL)
    (hsum : ∀ x, ∑ z, Real.exp (-((δ - ε) / 2 * d x z)) ≤ c) (q₀ : D) (l : List D) (hl : l ≠ []) (μ : V) (y : β)
    {A : ℝ} (hA : ∀ z, bL z ≤ A * Real.exp (ε * d y z))
    (Dω : β → ℝ) (hD : ∀ y' ∈ pts (lastCube q₀ l), IsLow pts d l y y' (Dω y')) :
    nrm (F q₀ (applyEL E Lst l μ)) y ≤
      bF y * (A * b ^ (l.length - 1) * c ^ l.length) *
        ∑ y' ∈ pts (lastCube q₀ l), Real.exp (-((δ - ε) / 2 * Dω y')) * nrm μ y' := by
  have hc : 0 ≤ c := (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le).trans (hsum y)
  have hA0 : 0 ≤ A := nonneg_of_mul_nonneg_left (le_trans (hbL y) (hA y)) (Real.exp_pos _)
  have hR : 0 ≤ bF y * (A * b ^ (l.length - 1) * c ^ l.length) *
      ∑ y' ∈ pts (lastCube q₀ l), Real.exp (-((δ - ε) / 2 * Dω y')) * nrm μ y' :=
    mul_nonneg (mul_nonneg (hbF y) (mul_nonneg (mul_nonneg hA0 (pow_nonneg hb _)) (pow_nonneg hc _)))
      (Finset.sum_nonneg fun _ _ => mul_nonneg (Real.exp_pos _).le (hn _ _))
  by_cases hy : y ∈ pts q₀
  · refine (((hF q₀) (applyEL E Lst l μ) y).2 hy).trans ?_
    have hch := chain_apply_lastw hn hd hd_tri E Lst hb hε hE hbL hL y hA μ l hl q₀ y
    rw [hd0 y, mul_zero, Real.exp_zero, mul_one] at hch
    refine (mul_le_mul_of_nonneg_left hch (hbF y)).trans ?_
    have hK : ∑ y' ∈ pts (lastCube q₀ l), Kw pts d (δ - ε) l y y' * nrm μ y' ≤
        c ^ l.length * ∑ y' ∈ pts (lastCube q₀ l), Real.exp (-((δ - ε) / 2 * Dω y')) * nrm μ y' := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun y' hy' => ?_
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (chain_kernel_le hd hδε hsum l y y' (Dω y') (hD y' hy')) (hn _ _)
    calc bF y * (b ^ (l.length - 1) * A * ∑ y' ∈ pts (lastCube q₀ l), Kw pts d (δ - ε) l y y' * nrm μ y')
        ≤ bF y * (b ^ (l.length - 1) * A * (c ^ l.length *
            ∑ y' ∈ pts (lastCube q₀ l), Real.exp (-((δ - ε) / 2 * Dω y')) * nrm μ y')) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hK (mul_nonneg (pow_nonneg hb _) hA0)) (hbF y)
      _ = _ := by ring
  · rw [((hF q₀) (applyEL E Lst l μ) y).1 hy]
    exact hR

/-- **`eq:walk-bound` with a first factor whose values live on a larger set `Pout q₀`** (the second differences of
`F`): the argument of the first factor is still summed over the points of `q₀`. -/
theorem walk_bound_out (hn : ∀ v y, 0 ≤ nrm v y) (hd : ∀ y y', 0 ≤ d y y') (hδ : 0 < δ)
    (F E : D → V → V) (Pout : D → Finset β) {bF : β → ℝ} (hbF : ∀ y, 0 ≤ bF y) {b c : ℝ} (hb : 0 ≤ b)
    (hF : ∀ q μ y, (y ∉ Pout q → nrm (F q μ) y = 0) ∧
      (y ∈ Pout q → nrm (F q μ) y ≤ bF y * ∑ z ∈ pts q, Real.exp (-(δ * d y z)) * nrm μ z))
    (hE : ∀ q, FBound nrm d δ (E q) (pts q) fun _ => b)
    (hsum : ∀ x, ∑ z, Real.exp (-(δ / 2 * d x z)) ≤ c) (q₀ : D) (l : List D) (μ : V) (y : β)
    (Dω : β → ℝ) (hD : ∀ y' ∈ pts (lastCube q₀ l), IsLow pts d l y y' (Dω y')) :
    nrm (F q₀ (applyE E l μ)) y ≤
      bF y * (b * c) ^ l.length * ∑ y' ∈ pts (lastCube q₀ l), Real.exp (-(δ / 2 * Dω y')) * nrm μ y' := by
  have hc : 0 ≤ c := (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le).trans (hsum y)
  have hR : 0 ≤ bF y * (b * c) ^ l.length *
      ∑ y' ∈ pts (lastCube q₀ l), Real.exp (-(δ / 2 * Dω y')) * nrm μ y' :=
    mul_nonneg (mul_nonneg (hbF y) (pow_nonneg (mul_nonneg hb hc) _))
      (Finset.sum_nonneg fun _ _ => mul_nonneg (Real.exp_pos _).le (hn _ _))
  by_cases hy : y ∈ Pout q₀
  · refine ((hF q₀ (applyE E l μ) y).2 hy).trans ?_
    refine (mul_le_mul_of_nonneg_left (chain_apply hn E hb hE μ l q₀ y) (hbF y)).trans ?_
    have hK : ∑ y' ∈ pts (lastCube q₀ l), Kw pts d δ l y y' * nrm μ y' ≤
        c ^ l.length * ∑ y' ∈ pts (lastCube q₀ l), Real.exp (-(δ / 2 * Dω y')) * nrm μ y' := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun y' hy' => ?_
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (chain_kernel_le hd hδ hsum l y y' (Dω y') (hD y' hy')) (hn _ _)
    calc bF y * (b ^ l.length * ∑ y' ∈ pts (lastCube q₀ l), Kw pts d δ l y y' * nrm μ y')
        ≤ bF y * (b ^ l.length * (c ^ l.length *
            ∑ y' ∈ pts (lastCube q₀ l), Real.exp (-(δ / 2 * Dω y')) * nrm μ y')) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hK (pow_nonneg hb _)) (hbF y)
      _ = bF y * (b * c) ^ l.length *
            ∑ y' ∈ pts (lastCube q₀ l), Real.exp (-(δ / 2 * Dω y')) * nrm μ y' := by ring
  · rw [(hF q₀ (applyE E l μ) y).1 hy]
    exact hR

end BoundsLast

end WalksG
end CoreLean

end
