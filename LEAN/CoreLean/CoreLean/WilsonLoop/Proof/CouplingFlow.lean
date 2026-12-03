import Mathlib.Topology.TietzeExtension
import Mathlib.Topology.Metrizable.Basic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Algebra.Order.Field
import CoreLean.WilsonLoop.Proof.Tube

/-!
# The proof of the coupling flow

The RG construction of [WL] takes a bare coupling and returns the running couplings: with
`x_k = g_k⁻²`, a step is `x_{k+1} = x_k - β_{k+1}(x₀, …, x_k)`, where the coefficient `β_{k+1}`
(in [WL], `β_{k+1} + β^c_{k+1}`) is a function of the history.  [WL] `thm:coupling-flow` asserts
that for every `K` there is a bare coupling for which `g_K = ḡ`, with couplings in the tube of
the target `(K, ḡ)`.  Its proof ([WL] Section 4.2, "Proof of the Coupling Flow") has three
inputs:

* the coefficients on the histories of the tube lie in intervals `[lo_k, hi_k]`
  ([WL] `prop:coefficients`(i), with `lo_k = b_{k+1} - δ'` and `hi_k = b_{k+1} + δ'`);
* the sums of the ends of these intervals lie in the window of the tube
  ([WL] `thm:one-loop-window`, `eq:beta-window`);
* the coefficients are continuous on the histories ([WL] `prop:coefficients`(ii)).

This file proves that these three give the flow, by the intermediate value theorem.

## Main definitions

* `CoreLean.WilsonLoop.Tube.histories`: the set `H_k` of the histories ([WL] `def:tube`).
* `CoreLean.WilsonLoop.flow`: the sequence `y₀ = x₀`, `y_{k+1} = y_k - β_k(y₀, …, y_k)`.

## Main results

* `CoreLean.WilsonLoop.Tube.isClosed_histories`: `H_k` is closed.
* `CoreLean.WilsonLoop.Tube.exists_history_flow`: there is a history `(y₀, …, y_K)` of the tube
  with `y_K = t = ḡ⁻²` and `y_{k+1} = y_k - β_k(y₀, …, y_k)` for `k < K`.  The bounds
  [WL] `eq:coupling-window` on the couplings `g_k = y_k^{-1/2}` are the statement that it is a
  history.
* `CoreLean.WilsonLoop.Tube.ofFlow`: the tube of the proof, with `b = 2 c ln L - δ'` and
  `b' = 2 c ln L + δ'` ([WL] `eq:flow-gamma`).
* `CoreLean.WilsonLoop.Tube.exists_history_flow_of_oneLoop`: the flow from the bounds
  `|β_k - b_k| ≤ δ'` and `|∑ b_j - 2 c (n - m) ln L| ≤ C_W`.

## Implementation notes

* A history is a sequence `ℕ → ℝ` of which only the entries `x₀, …, x_k` are constrained, and a
  coefficient `β k : (ℕ → ℝ) → ℝ` is assumed to depend on these entries only.
* [WL] defines the flow for every initial value with the Euclidean projection onto the closed
  convex set `H_k` (`eq:projected-flow`).  Here the coefficient is instead extended from the
  closed set `H_k` to all sequences by the Tietze extension theorem, with values in the same
  interval `[lo_k, hi_k]`.  This uses the bounds of the coefficients one by one, as
  [WL] `prop:coefficients`(i) gives them, and needs neither convexity nor a projection.
-/

noncomputable section

namespace CoreLean

namespace WilsonLoop

open Set

/-! ### The flow of a family of coefficients -/

/-- The first `k + 1` entries `y₀, …, y_k` of the flow which starts at `x₀`, continued by the
constant `y_k`. -/
def flowState (β : ℕ → (ℕ → ℝ) → ℝ) (x₀ : ℝ) : ℕ → ℕ → ℝ
  | 0 => fun _ ↦ x₀
  | k + 1 => fun j ↦
      if j ≤ k then flowState β x₀ k j else flowState β x₀ k k - β k (flowState β x₀ k)

/-- The flow `y₀ = x₀`, `y_{k+1} = y_k - β_k(y₀, …, y_k)` of a family of coefficients
([WL] `eq:projected-flow`). -/
def flow (β : ℕ → (ℕ → ℝ) → ℝ) (x₀ : ℝ) (k : ℕ) : ℝ := flowState β x₀ k k

section Flow

variable (β : ℕ → (ℕ → ℝ) → ℝ) (x₀ : ℝ)

@[simp]
theorem flow_zero : flow β x₀ 0 = x₀ := rfl

theorem flow_succ (k : ℕ) : flow β x₀ (k + 1) = flow β x₀ k - β k (flowState β x₀ k) := by
  simp [flow, flowState]

/-- The state at the step `k` consists of the first `k + 1` entries of the flow. -/
theorem flowState_apply_of_le {j k : ℕ} (h : j ≤ k) : flowState β x₀ k j = flow β x₀ j := by
  induction k with
  | zero =>
    obtain rfl : j = 0 := Nat.le_zero.1 h
    rfl
  | succ k ih =>
    rcases Nat.lt_or_ge k j with hlt | hle
    · obtain rfl : j = k + 1 := le_antisymm h hlt
      rfl
    · simp only [flowState, hle, ite_true]
      exact ih hle

/-- The decrease of the flow between two steps is the sum of the coefficients. -/
theorem flow_sub_flow {m n : ℕ} (h : m ≤ n) :
    flow β x₀ m - flow β x₀ n = ∑ j ∈ Finset.Ico m n, β j (flowState β x₀ j) := by
  induction n, h using Nat.le_induction with
  | base => simp
  | succ n hmn ih =>
    rw [Finset.sum_Ico_succ_top hmn, ← ih, flow_succ]
    ring

variable {β}

/-- The entries of the flow are continuous functions of its initial value, if the coefficients
are continuous. -/
theorem continuous_flowState (hβ : ∀ k, Continuous (β k)) (k : ℕ) :
    Continuous fun x₀ : ℝ ↦ flowState β x₀ k := by
  induction k with
  | zero => exact continuous_pi fun _ ↦ continuous_id
  | succ k ih =>
    refine continuous_pi fun j ↦ ?_
    by_cases hj : j ≤ k
    · simp only [flowState, hj, ite_true]
      exact (continuous_apply j).comp ih
    · simp only [flowState, hj, ite_false]
      exact ((continuous_apply k).comp ih).sub ((hβ k).comp ih)

theorem continuous_flow (hβ : ∀ k, Continuous (β k)) (k : ℕ) :
    Continuous fun x₀ : ℝ ↦ flow β x₀ k :=
  (continuous_apply k).comp (continuous_flowState hβ k)

end Flow

namespace Tube

variable {𝔠 : TubeClass} (T : Tube 𝔠)

/-! ### The set of the histories -/

/-- The set `H_k` of the histories `(x₀, …, x_k)` of the tube at the cutoff `K`
([WL] `def:tube`). -/
def histories (K k : ℕ) : Set (ℕ → ℝ) := {x | T.IsHistory K k x}

variable {T} in
/-- Being a history is a condition on the entries `x₀, …, x_k`. -/
theorem IsHistory.congr {K k : ℕ} {x x' : ℕ → ℝ} (h : T.IsHistory K k x)
    (hx : ∀ j, j ≤ k → x j = x' j) : T.IsHistory K k x' where
  le_cutoff := h.le_cutoff
  lower_le j hj := hx j hj ▸ h.lower_le j hj
  le_upper j hj := hx j hj ▸ h.le_upper j hj
  le_sub m n hmn hn := hx m (hmn.le.trans hn) ▸ hx n hn ▸ h.le_sub m n hmn hn
  sub_le m n hmn hn := hx m (hmn.le.trans hn) ▸ hx n hn ▸ h.sub_le m n hmn hn

/-- The set `H_k` is closed, "being defined by finitely many weak linear inequalities"
([WL] l.546). -/
theorem isClosed_histories (K k : ℕ) : IsClosed (T.histories K k) := by
  have h : T.histories K k =
      {_x : ℕ → ℝ | k ≤ K} ∩ {x | ∀ j, j ≤ k → T.lower (K - j) ≤ x j} ∩
        {x | ∀ j, j ≤ k → x j ≤ T.upper (K - j)} ∩
        {x | ∀ m n, m < n → n ≤ k → T.b * ((n : ℝ) - m) - T.CW ≤ x m - x n} ∩
        {x | ∀ m n, m < n → n ≤ k → x m - x n ≤ T.b' * ((n : ℝ) - m) + T.CW} := by
    ext x
    constructor
    · rintro ⟨h1, h2, h3, h4, h5⟩
      exact ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩
    · rintro ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩
      exact ⟨h1, h2, h3, h4, h5⟩
  rw [h]
  refine ((((isClosed_const).inter ?_).inter ?_).inter ?_).inter ?_
  · simp only [ofPred_forall]
    exact isClosed_iInter fun j ↦ isClosed_iInter fun _ ↦
      isClosed_le continuous_const (continuous_apply j)
  · simp only [ofPred_forall]
    exact isClosed_iInter fun j ↦ isClosed_iInter fun _ ↦
      isClosed_le (continuous_apply j) continuous_const
  · simp only [ofPred_forall]
    exact isClosed_iInter fun m ↦ isClosed_iInter fun n ↦ isClosed_iInter fun _ ↦
      isClosed_iInter fun _ ↦
        isClosed_le continuous_const ((continuous_apply m).sub (continuous_apply n))
  · simp only [ofPred_forall]
    exact isClosed_iInter fun m ↦ isClosed_iInter fun n ↦ isClosed_iInter fun _ ↦
      isClosed_iInter fun _ ↦
        isClosed_le ((continuous_apply m).sub (continuous_apply n)) continuous_const

/-! ### The extension of the coefficients -/

/-- A coefficient which is continuous on the histories and takes its values in `[lo, hi]` there
has a continuous extension to all sequences with values in `[lo, hi]`. -/
theorem exists_continuous_extension (K k : ℕ) {f : (ℕ → ℝ) → ℝ} {lo hi : ℝ} (hle : lo ≤ hi)
    (hcont : ContinuousOn f (T.histories K k))
    (hmem : ∀ x ∈ T.histories K k, lo ≤ f x ∧ f x ≤ hi) :
    ∃ g : (ℕ → ℝ) → ℝ, Continuous g ∧ (∀ x ∈ T.histories K k, g x = f x) ∧
      ∀ x, lo ≤ g x ∧ g x ≤ hi := by
  let f' : C(T.histories K k, ℝ) := ⟨(T.histories K k).domRestrict f, hcont.domRestrict⟩
  obtain ⟨g, hg, hgf⟩ := ContinuousMap.exists_restrict_eq_forall_mem_of_closed f'
    (t := Icc lo hi) (fun x ↦ hmem x x.2) (nonempty_Icc.2 hle) (T.isClosed_histories K k)
  exact ⟨g, g.continuous, fun x hx ↦ DFunLike.congr_fun hgf ⟨x, hx⟩, fun x ↦ hg x⟩

/-! ### The coupling flow -/

/-- **The coupling flow** ([WL] `thm:coupling-flow`, from the inputs of its proof in
[WL] Section 4.2).  Let the coefficients `β k`, `k < K`, depend on the entries `x₀, …, x_k` only,
be continuous on the histories `H_k` of the tube ([WL] `prop:coefficients`(ii)), and take values
in `[lo k, hi k]` there ([WL] `prop:coefficients`(i)), where the sums of the numbers `lo` and
`hi` lie in the window of the tube ([WL] `eq:beta-window`).  Then there is a history
`(y₀, …, y_K)` of the tube which is a flow, `y_{k+1} = y_k - β_k(y₀, …, y_k)`, and ends at
`y_K = t = ḡ⁻²`: the bare coupling `g₀ = y₀^{-1/2}` has the running couplings
`g_k = y_k^{-1/2}` with `g_K = ḡ`. -/
theorem exists_history_flow (K : ℕ) (β : ℕ → (ℕ → ℝ) → ℝ) (lo hi : ℕ → ℝ)
    (hdep : ∀ k, k < K → ∀ x x' : ℕ → ℝ, (∀ j, j ≤ k → x j = x' j) → β k x = β k x')
    (hcont : ∀ k, k < K → ContinuousOn (β k) (T.histories K k))
    (hlohi : ∀ k, k < K → lo k ≤ hi k)
    (hmem : ∀ k, k < K → ∀ x ∈ T.histories K k, lo k ≤ β k x ∧ β k x ≤ hi k)
    (hwin : ∀ m n, m < n → n ≤ K →
      T.b * ((n : ℝ) - m) - T.CW ≤ ∑ j ∈ Finset.Ico m n, lo j ∧
        ∑ j ∈ Finset.Ico m n, hi j ≤ T.b' * ((n : ℝ) - m) + T.CW) :
    ∃ y : ℕ → ℝ, T.IsHistory K K y ∧ y K = T.t ∧ ∀ k, k < K → y (k + 1) = y k - β k y := by
  -- the extended coefficients
  have hext : ∀ k, ∃ g : (ℕ → ℝ) → ℝ, Continuous g ∧
      (k < K → ∀ x ∈ T.histories K k, g x = β k x) ∧
      (k < K → ∀ x, lo k ≤ g x ∧ g x ≤ hi k) := by
    intro k
    by_cases hk : k < K
    · obtain ⟨g, hg, hgβ, hgb⟩ :=
        T.exists_continuous_extension K k (hlohi k hk) (hcont k hk) (hmem k hk)
      exact ⟨g, hg, fun _ ↦ hgβ, fun _ ↦ hgb⟩
    · exact ⟨fun _ ↦ 0, continuous_const, fun h ↦ (hk h).elim, fun h ↦ (hk h).elim⟩
  choose βt hβt_cont hβt_eq hβt_mem using hext
  -- the window of the flow of the extended coefficients, [WL] `eq:projected-window`
  have hwindow : ∀ (x₀ : ℝ) (m n : ℕ), m < n → n ≤ K →
      T.b * ((n : ℝ) - m) - T.CW ≤ flow βt x₀ m - flow βt x₀ n ∧
        flow βt x₀ m - flow βt x₀ n ≤ T.b' * ((n : ℝ) - m) + T.CW := by
    intro x₀ m n hmn hn
    rw [flow_sub_flow βt x₀ hmn.le]
    obtain ⟨h1, h2⟩ := hwin m n hmn hn
    have hj : ∀ j ∈ Finset.Ico m n, j < K := fun j hj ↦ (Finset.mem_Ico.1 hj).2.trans_le hn
    exact ⟨h1.trans (Finset.sum_le_sum fun j hj' ↦ (hβt_mem j (hj j hj') _).1),
      (Finset.sum_le_sum fun j hj' ↦ (hβt_mem j (hj j hj') _).2).trans h2⟩
  -- the last entry as a function of the first
  have hlast : ∀ x₀ : ℝ, x₀ - (T.b' * K + T.CW) ≤ flow βt x₀ K ∧
      flow βt x₀ K ≤ x₀ - (T.b * K - T.CW) := by
    intro x₀
    rcases Nat.eq_zero_or_pos K with rfl | hK
    · have := T.CW_nonneg
      simp only [flow_zero, Nat.cast_zero, mul_zero]
      constructor <;> linarith
    · obtain ⟨h1, h2⟩ := hwindow x₀ 0 K hK le_rfl
      simp only [flow_zero, Nat.cast_zero, sub_zero] at h1 h2
      constructor <;> linarith
  -- the bare coupling, by the intermediate value theorem
  have hIVT : T.t ∈ (fun x₀ : ℝ ↦ flow βt x₀ K) '' Icc (T.lower K) (T.upper K) := by
    refine intermediate_value_Icc (T.lower_le_upper K)
      (continuous_flow hβt_cont K).continuousOn ⟨?_, ?_⟩
    · have h := (hlast (T.lower K)).2
      have e : T.lower K = T.t + T.b * K - T.CW := rfl
      linarith
    · have h := (hlast (T.upper K)).1
      have e : T.upper K = T.t + T.b' * K + T.CW := rfl
      linarith
  obtain ⟨x₀, -, hx₀⟩ := hIVT
  have hyK : flow βt x₀ K = T.t := hx₀
  -- the flow is a history, [WL] "the projection is inactive"
  have hhist : T.IsHistory K K (flow βt x₀) := by
    refine ⟨le_rfl, fun j hj ↦ ?_, fun j hj ↦ ?_, fun m n hmn hn ↦ (hwindow x₀ m n hmn hn).1,
      fun m n hmn hn ↦ (hwindow x₀ m n hmn hn).2⟩
    · rcases hj.eq_or_lt with rfl | hlt
      · have := T.CW_nonneg
        simp only [lower, Nat.sub_self, Nat.cast_zero, mul_zero, hyK]
        linarith
      · have h := (hwindow x₀ j K hlt le_rfl).1
        rw [hyK] at h
        simp only [lower, Nat.cast_sub hj]
        linarith
    · rcases hj.eq_or_lt with rfl | hlt
      · have := T.CW_nonneg
        simp only [upper, Nat.sub_self, Nat.cast_zero, mul_zero, hyK]
        linarith
      · have h := (hwindow x₀ j K hlt le_rfl).2
        rw [hyK] at h
        simp only [upper, Nat.cast_sub hj]
        linarith
  refine ⟨flow βt x₀, hhist, hyK, fun k hk ↦ ?_⟩
  have hstate : flowState βt x₀ k ∈ T.histories K k :=
    (hhist.mono hk.le).congr fun j hj ↦ (flowState_apply_of_le βt x₀ hj).symm
  rw [flow_succ, hβt_eq k hk _ hstate]
  congr 1
  exact hdep k hk _ _ fun j hj ↦ flowState_apply_of_le βt x₀ hj

/-! ### The constants of the flow ([WL] `eq:flow-gamma`) -/

/-- The tube of the proof of [WL] `thm:coupling-flow`: with the decrease `A = 2 c ln L` of the
inverse square of the coupling per step at zero coupling and the bound `δ' ≤ A / 5` of
[WL] `prop:coefficients`(i), the numbers `b = A - δ'`, `b' = A + δ'`, and `C_W` form a tube with
every `ḡ ≤ γ' = (γ⁻² + C_W)^{-1/2}`, if `γ⁻² ≥ (4 / β₀ - 1) C_W` ([WL] `eq:flow-gamma`).  In
[WL], `b_* = A / 2` and `b^* = 3 A / 2` (`eq:tube-class-constants`). -/
def ofFlow (𝔠 : TubeClass) (A δ CW gbar : ℝ) (hg : 0 < gbar) (hδ : 0 ≤ δ) (hδA : δ ≤ A / 5)
    (hlow : 𝔠.bLow ≤ A - δ) (hupp : A + δ ≤ 𝔠.bUpp) (hCW : 0 ≤ CW)
    (hγ : (4 / 𝔠.β₀ - 1) * CW ≤ 𝔠.γ ^ (-2 : ℤ)) (hgγ : 𝔠.γ ^ (-2 : ℤ) + CW ≤ gbar ^ (-2 : ℤ)) :
    Tube 𝔠 where
  b := A - δ
  b' := A + δ
  CW := CW
  gbar := gbar
  gbar_pos := hg
  bLow_le := hlow
  b_le := by linarith
  b'_le := by linarith
  b'_le_bUpp := hupp
  CW_nonneg := hCW
  gamma_le := hgγ
  CW_le := by
    have h : 4 * CW / 𝔠.β₀ = (4 / 𝔠.β₀ - 1) * CW + CW := by ring
    rw [h]
    linarith

/-- **The coupling flow**, with the inputs in the form of [WL] `prop:coefficients` and
`thm:one-loop-window`.  Let `bz k` be the coefficients at zero coupling (in [WL], `b_{k+1}`),
with `|∑_{m ≤ j < n} bz j - A (n - m)| ≤ C_W` ([WL] `eq:one-loop-window`), and let the
coefficients `β k` be continuous on the histories of the tube with `b = A - δ'`, `b' = A + δ'`
and satisfy `|β k - bz k| ≤ δ'` there.  Then there is a history of the tube which is a flow and
ends at `ḡ⁻²`. -/
theorem exists_history_flow_of_oneLoop {A δ : ℝ} (hb : T.b = A - δ) (hb' : T.b' = A + δ)
    (K : ℕ) (β : ℕ → (ℕ → ℝ) → ℝ) (bz : ℕ → ℝ)
    (hdep : ∀ k, k < K → ∀ x x' : ℕ → ℝ, (∀ j, j ≤ k → x j = x' j) → β k x = β k x')
    (hcont : ∀ k, k < K → ContinuousOn (β k) (T.histories K k))
    (hmem : ∀ k, k < K → ∀ x ∈ T.histories K k, |β k x - bz k| ≤ δ)
    (hone : ∀ m n, m < n → n ≤ K → |∑ j ∈ Finset.Ico m n, bz j - A * ((n : ℝ) - m)| ≤ T.CW) :
    ∃ y : ℕ → ℝ, T.IsHistory K K y ∧ y K = T.t ∧ ∀ k, k < K → y (k + 1) = y k - β k y := by
  have hδ : 0 ≤ δ := by
    have := T.b_le
    linarith
  refine T.exists_history_flow K β (fun k ↦ bz k - δ) (fun k ↦ bz k + δ) hdep hcont
    (fun k _ ↦ by linarith) (fun k hk x hx ↦ ?_) fun m n hmn hn ↦ ?_
  · have := abs_le.1 (hmem k hk x hx)
    constructor <;> linarith
  · have h := abs_le.1 (hone m n hmn hn)
    have hcard : ((Finset.Ico m n).card : ℝ) = (n : ℝ) - m := by
      rw [Nat.card_Ico, Nat.cast_sub hmn.le]
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, hcard,
      hb, hb']
    constructor <;> nlinarith [h.1, h.2]

end Tube

end WilsonLoop

end CoreLean
