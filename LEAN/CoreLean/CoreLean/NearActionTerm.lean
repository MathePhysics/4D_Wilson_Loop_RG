module

public import CoreLean.NearActionPlaq

@[expose] public section

/-! # The action terms of the near function

BALABAN_CORE.tex (`4ce7812bd99d`), `eq:base-point-partition`: "`h^{(j)}_z(x) ≔ Π_μmax{1 − |x_μ − z_μ|/a_j, 0}`, `z ∈ T^{(j)}`,
`x ∈ T^{(0)}`, … for a function `h` on `T^{(0)}`, `A(h, 𝐔)` denotes the action `eq:action` on `T^{(0)}` in which the term of
the plaquette `p_{μν}(x)` is multiplied by `h(x)`".

With the sites of `T^{(0)}` as points of `(ℤ/N)⁴` and `|x_μ − z_μ| = a₀·cd(x_μ − z_μ)` (`norm_emb_coord`), the function is
`hBase L j z x = Π_μmax{1 − cd(x_μ − z_μ)/L^j, 0}`; the weighted action is `actionW`. It is invariant under the complex gauge
transformations (`actionW_gauge`, as `lem:action`(ii)), it vanishes outside the sites with `cd(x_μ − z_μ) < L^j` for all `μ`
(`hBase_ne_zero`), and there are at most `(2L^j)⁴` of them (`card_hBase_support`).
* `hBase`, `hBase_nonneg`, `hBase_le_one`, `hBase_ne_zero`, `actionW`, `actionW_gauge`, `card_cd_lt`,
  `card_hBase_support`. -/

open Matrix Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

variable {N n : ℕ} [NeZero N] [NeZero n]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-- **`h^{(j)}_z(x) = Π_μmax{1 − |x_μ − z_μ|/a_j, 0}`** on the sites of `T^{(0)}`. -/
def hBase (L j : ℕ) (z x : Site n) : ℝ := ∏ μ, max (1 - (Blocks.cd (x μ - z μ) : ℝ) / (L : ℝ) ^ j) 0

omit [NeZero n] in
lemma hBase_nonneg (L j : ℕ) (z x : Site n) : 0 ≤ hBase L j z x :=
  Finset.prod_nonneg fun _ _ => le_max_right _ _

omit [NeZero n] in
lemma hBase_le_one {L : ℕ} (hL : 0 < L) (j : ℕ) (z x : Site n) : hBase L j z x ≤ 1 := by
  refine Finset.prod_le_one₀ (fun _ _ => le_max_right _ _) fun μ _ => max_le ?_ zero_le_one
  have : 0 ≤ (Blocks.cd (x μ - z μ) : ℝ) / (L : ℝ) ^ j := by positivity
  linarith

omit [NeZero n] in
/-- **`h_z(x) ≠ 0` only for `cd(x_μ − z_μ) < L^j`.** -/
lemma hBase_ne_zero {L : ℕ} (hL : 0 < L) {j : ℕ} {z x : Site n} (h : hBase L j z x ≠ 0) (μ : Fin 4) :
    Blocks.cd (x μ - z μ) < L ^ j := by
  by_contra hc
  push Not at hc
  refine h (Finset.prod_eq_zero (Finset.mem_univ μ) (max_eq_right ?_))
  have hLj : (0 : ℝ) < (L : ℝ) ^ j := by positivity
  have : ((L : ℝ) ^ j) ≤ (Blocks.cd (x μ - z μ) : ℝ) := by exact_mod_cast hc
  rw [sub_nonpos, le_div_iff₀ hLj, one_mul]; exact this

/-- **`A(h, 𝐔)`**: the action with the term of `p_{μν}(x)` multiplied by `h(x)`. -/
def actionW (h : Site n → ℝ) (U : Config N n) : ℂ :=
  ∑ x : Site n, ∑ μ : Fin 4, ∑ ν : Fin 4, if μ < ν then (h x : ℂ) * actionTerm U μ ν x else 0

omit [NeZero N] in
/-- **`A(h, 𝐔^u) = A(h, 𝐔)`.** -/
theorem actionW_gauge (h : Site n → ℝ) (U : Config N n) (u : Site n → GLN) : actionW h (U.gauge u) = actionW h U := by
  unfold actionW actionTerm
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => ?_
  rw [plaq_gauge, reW_conj, ntr, trace_conj, ← ntr]

omit [NeZero N] in
/-- At most `2M − 1` points `t` of `ℤ/n` have `cd(t − c) < M`. -/
lemma card_cd_lt (c : ZMod n) (M : ℕ) : (Finset.univ.filter fun t : ZMod n => Blocks.cd (t - c) < M).card ≤ 2 * M := by
  classical
  have hinj : Set.InjOn (fun t : ZMod n => (t - c).valMinAbs)
      (Finset.univ.filter fun t : ZMod n => Blocks.cd (t - c) < M : Finset (ZMod n)) := by
    intro t _ t' _ h
    have := congrArg (fun m : ℤ => (m : ZMod n)) h
    simp only [ZMod.coe_valMinAbs] at this
    exact sub_left_injective this
  have hmaps : ∀ t ∈ (Finset.univ.filter fun t : ZMod n => Blocks.cd (t - c) < M),
      (t - c).valMinAbs ∈ Finset.Ioo (-(M : ℤ)) M := fun t ht => by
    rw [Finset.mem_filter] at ht
    have h := ht.2
    unfold Blocks.cd at h
    rw [Finset.mem_Ioo]
    omega
  refine (Finset.card_le_card_of_injOn _ hmaps hinj).trans ?_
  rw [Int.card_Ioo]
  omega

omit [NeZero N] in
/-- **The support of `h_z` has at most `(2L^j)⁴` sites.** -/
lemma card_hBase_support {L : ℕ} (hL : 0 < L) (j : ℕ) (z : Site n) :
    (Finset.univ.filter fun x : Site n => hBase L j z x ≠ 0).card ≤ (2 * L ^ j) ^ 4 := by
  classical
  have hsub : (Finset.univ.filter fun x : Site n => hBase L j z x ≠ 0) ⊆
      Fintype.piFinset fun μ => Finset.univ.filter fun t : ZMod n => Blocks.cd (t - z μ) < L ^ j := by
    intro x hx
    rw [Finset.mem_filter] at hx
    rw [Fintype.mem_piFinset]
    intro μ
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _, hBase_ne_zero hL hx.2 μ⟩
  refine (Finset.card_le_card hsub).trans ?_
  rw [Fintype.card_piFinset]
  calc ∏ μ : Fin 4, (Finset.univ.filter fun t : ZMod n => Blocks.cd (t - z μ) < L ^ j).card
      ≤ ∏ _μ : Fin 4, 2 * L ^ j := Finset.prod_le_prod fun μ _ => card_cd_lt (z μ) (L ^ j)
    _ = (2 * L ^ j) ^ 4 := by simp

end CoreLean

end
