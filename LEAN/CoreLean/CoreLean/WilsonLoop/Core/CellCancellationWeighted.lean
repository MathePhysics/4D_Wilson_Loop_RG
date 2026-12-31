module

public import CoreLean.RetainedNearWeighted
public import CoreLean.WilsonLoop.Core.CellCancellationSetting

/-!
# Weighted sums of a near cell

Step 2 of the proof of the Supplement's `lem:cell-cancellation`: for a cell `□'` near `Q₂`, a vertex
`y` of `ℤ⁴` in `□'`, and functions `F_i` on the edges which grow at most as `(1 + |n_y(c)|₁)³` on
the bonds of `Q`, the derivatives of `𝔚_□'` at `F₁, …, F_m` are bounded by the sum over the sets `s`
of arguments of the products of the outer bounds for `i ∈ s` and the inner bounds for `i ∉ s`, with
the factor `ϑ + e^{-δR/8}` for `s ≠ ∅`.

## Main statements

* `RetainedNear.CellHyp.norm_iteratedFDeriv_cellSum_le`: `eq:cell-cancellation-weighted`.

## Implementation notes

The bound of one term `𝔚_{□',X}` is `MultilinearMap.norm_apply_le_mul_sum_powerset_of_localized`,
with the shells `|n_y(c)|₁ = t` of the bonds of `Q` and the other edges as the outer part.
Upstream's `CoreLean.RetainedNear.weighted` is the one-run estimate, at a bond in the place of the
cell.

## References

* Supplement (`BALABAN_SUPPLEMENT.tex`), `lem:cell-cancellation`, Step 2,
  `eq:cell-cancellation-weighted`.
-/

public section

open Metric Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.RetainedNear

open VanishingMoments

variable {N : ℕ} {G : GaugeGroup N} {hG : G.LieInput} {q : P} {R : ℝ} {Ed : Type*} [Fintype Ed]
  {Γ : NCGraph q R Ed} {δ r CΦ Φ Φ0 ϑ : ℝ} {M : ℕ}

/-- The constant of `eq:cell-cancellation-weighted`, at most a power of `1/δ` times a number. -/
@[expose] def cellWeightedC (δ : ℝ) : ℝ := Real.exp 4 * max (shellC (δ / 4)) 1 ^ 4

private theorem shellC_nonneg {κ : ℝ} (hκ : 0 < κ) : 0 ≤ shellC κ := by
  obtain ⟨S, hS, rfl, -⟩ := shell_sum hκ
  exact hS.le

theorem cellWeightedC_nonneg (δ : ℝ) : 0 ≤ cellWeightedC δ := by
  unfold cellWeightedC
  positivity

omit [Fintype Ed] in
/-- A bond of the shell `|n_y(c)|₁ = t` is at a distance of at least `t / 4 - (A + diam X + 2)` from
a set `X` with a point within the distance `A` of `y`. -/
theorem shell_le_infDist {X : Set P} (hne : X.Nonempty) (hbdd : Bornology.IsBounded X) {y : Z4}
    {A : ℝ} (hA : infDist (lpt y) X ≤ A) (b : BondQ q R) :
    max ((nn (b.1.1 - y) : ℝ) / 4 - (A + diam X + 2)) 0 ≤
      min (infDist (Γ.src (Γ.bond b)) X) (infDist (Γ.tgt (Γ.bond b)) X) := by
  have h := n1_sub_le_dist b.1.1 y
  rw [← nn_cast] at h
  have h₁ := infDist_ge hne hbdd (lpt b.1.1) (lpt y)
  have h₂ := infDist_le_infDist_add_dist (s := X) (x := lpt b.1.1) (y := lpt (b.1.1 + ev b.1.2))
  rw [dist_lpt_add_ev] at h₂
  rw [Γ.src_bond, Γ.tgt_bond]
  exact max_le (le_min (by linarith) (by linarith)) (le_min infDist_nonneg infDist_nonneg)

/-- **The bound of one term** (Supplement, `lem:cell-cancellation`, Step 2), for a set `X` with a
point within the distance `A` of `y`, and with a lower bound `D₀` of the distances of the edges
other than the bonds of `Q` from `X`. -/
theorem HasNearBound.norm_iteratedFDeriv_le {X : Set P} {W : V hG Ed → ℂ}
    (h : HasNearBound Γ δ r CΦ X Φ W) (hne : X.Nonempty) (hbdd : Bornology.IsBounded X)
    (hδ : 0 < δ) (hΦ : 0 ≤ Φ) (hCr : 0 ≤ CΦ / r) {y : Z4} {A D₀ : ℝ} (hA₀ : 0 ≤ A)
    (hA : infDist (lpt y) X ≤ A) (hD₀ : 0 ≤ D₀)
    (hout : ∀ c, (∀ b, Γ.bond b ≠ c) → D₀ ≤ min (infDist (Γ.src c) X) (infDist (Γ.tgt c) X))
    {m : ℕ} (hm₁ : 1 ≤ m) (hm₄ : m ≤ 4) {B'' : V hG Ed} (hB'' : ‖B''‖ ≤ r)
    (F : Fin m → V hG Ed) {f f' : Fin m → ℝ} {p : Fin m → ℕ} (hf : ∀ i, 0 ≤ f i)
    (hf' : ∀ i, 0 ≤ f' i) (hp : ∀ i, p i ≤ 3)
    (hFin : ∀ i (b : BondQ q R), ‖F i (Γ.bond b)‖ ≤ f i * (1 + n1 (b.1.1 - y)) ^ p i)
    (hFout : ∀ i c, (∀ b, Γ.bond b ≠ c) → ‖F i c‖ ≤ f' i) :
    ‖iteratedFDeriv ℂ m W B'' F‖ ≤ Φ * (CΦ / r) ^ m * ∑ s : Finset (Fin m),
      (∏ i ∈ s, f' i * Real.exp (-(δ / 4) * D₀)) *
        ∏ i ∈ sᶜ, f i * (shellC (δ / 4) * (2 + (A + diam X + 2)) ^ 4) := by
  classical
  have : Finite (BondQ q R) := Finite.of_injective Γ.bond Γ.bond_inj
  obtain ⟨T, hT⟩ := (Set.finite_range fun b : BondQ q R ↦ nn (b.1.1 - y)).bddAbove
  have : Nonempty (Fin m) := ⟨⟨0, hm₁⟩⟩
  have hm : δ / 4 ≤ δ / Fintype.card (Fin m) := by
    rw [Fintype.card_fin]
    have : (0 : ℝ) < m := by exact_mod_cast hm₁
    have : (m : ℝ) ≤ 4 := by exact_mod_cast hm₄
    gcongr
  have hexp {D : ℝ} (hD : 0 ≤ D) :
      Real.exp (-(δ / Fintype.card (Fin m)) * D) ≤ Real.exp (-(δ / 4) * D) :=
    Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (neg_le_neg hm) hD)
  obtain ⟨S, -, rfl, hS⟩ := shell_sum (κ := δ / 4) (by positivity)
  have hA' : 0 ≤ A + diam X + 2 := by linarith [diam_nonneg (s := X)]
  -- the shells of the bonds of `Q`, and the other edges
  set shell : Ed → Option (Fin (T + 1)) := Function.extend Γ.bond
    (fun b ↦ some ⟨nn (b.1.1 - y), Nat.lt_succ_of_le (hT ⟨b, rfl⟩)⟩) fun _ ↦ none
  have hshell (b : BondQ q R) :
      shell (Γ.bond b) = some ⟨nn (b.1.1 - y), Nat.lt_succ_of_le (hT ⟨b, rfl⟩)⟩ :=
    Γ.bond_inj.extend_apply _ _ _
  have hK : 0 ≤ Φ * (CΦ / r) ^ m := by positivity
  refine ((iteratedFDeriv ℂ m W B'').toMultilinearMap.norm_apply_le_mul_sum_powerset_of_localized
    hK hδ.le (h.isExpLocalized hm₁ hm₄ hB'') shell
    (φ := fun i t ↦ f i * (2 + (t : ℕ)) ^ 3)
    (D := fun t ↦ max (((t : ℕ) : ℝ) / 4 - (A + diam X + 2)) 0) (D₀ := D₀) (f' := f')
    (A := fun i ↦ f i * (shellC (δ / 4) * (2 + (A + diam X + 2)) ^ 4))
    (fun i t ↦ mul_nonneg (hf i) (by positivity)) hf' F (fun i c t hc ↦ ?_) (fun i c hc ↦ ?_)
    fun i ↦ ?_).trans ?_
  · -- the bonds of the shell `t`
    by_cases hb : ∃ b, Γ.bond b = c
    · obtain ⟨b, rfl⟩ := hb
      obtain rfl := Option.some_injective _ ((hshell b).symm.trans hc)
      refine ⟨(hFin i b).trans (mul_le_mul_of_nonneg_left ?_ (hf i)),
        shell_le_infDist hne hbdd hA b⟩
      rw [← nn_cast]
      calc (1 + (nn (b.1.1 - y) : ℝ)) ^ p i ≤ (2 + (nn (b.1.1 - y) : ℝ)) ^ p i := by
            gcongr; norm_num
        _ ≤ _ := pow_le_pow_right₀ (by linarith [(nn (b.1.1 - y)).cast_nonneg (α := ℝ)]) (hp i)
    · exact absurd ((Function.extend_apply' _ _ _ hb).symm.trans hc) (by simp)
  · -- the other edges
    have hb (b : BondQ q R) : Γ.bond b ≠ c := by
      rintro rfl
      simp [hshell b] at hc
    exact ⟨hFout i c hb, hout c hb⟩
  · -- the sum over the shells
    simp only [mul_assoc]
    rw [← mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (hf i)
    refine le_trans ?_ (hS (T + 1) hA')
    rw [← Fin.sum_univ_eq_sum_range fun t : ℕ ↦
      (2 + (t : ℝ)) ^ 3 * Real.exp (-(δ / 4) * max ((t : ℝ) / 4 - (A + diam X + 2)) 0)]
    exact sum_le_sum fun t _ ↦ mul_le_mul_of_nonneg_left (hexp (le_max_right _ _)) (by positivity)
  · refine mul_le_mul_of_nonneg_left (sum_le_sum fun s _ ↦ ?_) hK
    refine mul_le_mul_of_nonneg_right (prod_le_prod₀ (fun i _ ↦ ?_) fun i _ ↦ ?_)
      (prod_nonneg fun i _ ↦ ?_)
    · exact mul_nonneg (hf' i) (Real.exp_pos _).le
    · exact mul_le_mul_of_nonneg_left (hexp hD₀) (hf' i)
    · exact mul_nonneg (hf i) (mul_nonneg (shellC_nonneg (by positivity)) (by positivity))

/-- The expansion of the bound of one term with a common bound `V ≥ 1` of the inner sums: each set
`s ≠ ∅` has at least one factor `w ≤ 1` of the outer distance. -/
private theorem sum_powerset_prod_le {m : ℕ} (hm₄ : m ≤ 4) {f f' : Fin m → ℝ} (hf : ∀ i, 0 ≤ f i)
    (hf' : ∀ i, 0 ≤ f' i) {w U V : ℝ} (hw₀ : 0 ≤ w) (hw₁ : w ≤ 1) (hU : 0 ≤ U) (hUV : U ≤ V)
    (hV : 1 ≤ V) :
    ∑ s : Finset (Fin m), (∏ i ∈ s, f' i * w) * ∏ i ∈ sᶜ, f i * U ≤
      V ^ 4 * ∑ s : Finset (Fin m),
        (if s.Nonempty then w else 1) * ((∏ i ∈ s, f' i) * ∏ i ∈ sᶜ, f i) := by
  rw [mul_sum]
  refine sum_le_sum fun s _ ↦ ?_
  have hq : 0 ≤ (∏ i ∈ s, f' i) * ∏ i ∈ sᶜ, f i :=
    mul_nonneg (prod_nonneg fun i _ ↦ hf' i) (prod_nonneg fun i _ ↦ hf i)
  have h₁ : w ^ #s ≤ if s.Nonempty then w else 1 := by
    split_ifs with hs
    · exact pow_le_of_le_one hw₀ hw₁ hs.card_ne_zero
    · exact pow_le_one₀ hw₀ hw₁
  have h₂ : U ^ #sᶜ ≤ V ^ 4 := (pow_le_pow_left₀ hU hUV _).trans
    (pow_le_pow_right₀ hV ((card_le_univ _).trans (by simpa using hm₄)))
  calc (∏ i ∈ s, f' i * w) * ∏ i ∈ sᶜ, f i * U
      = U ^ #sᶜ * w ^ #s * ((∏ i ∈ s, f' i) * ∏ i ∈ sᶜ, f i) := by
        rw [prod_mul_distrib, prod_mul_distrib, prod_const, prod_const]
        ring
    _ ≤ V ^ 4 * (if s.Nonempty then w else 1) * ((∏ i ∈ s, f' i) * ∏ i ∈ sᶜ, f i) := by gcongr
    _ = _ := mul_assoc ..

/-- The exchange of the sum over the sets `X` of a cell with the sum over the sets `s` of
arguments. -/
private theorem weighted_sum_le {ι σ : Type*} {I : Finset ι} {J : Finset σ} {Φx d : ι → ℝ}
    {w : σ → ι → ℝ} {v Q : σ → ℝ} {K S T e : ℝ} (hK : 0 ≤ K) (hQ : ∀ s, 0 ≤ Q s)
    (h : ∀ s, ∑ X ∈ I, Φx X * d X ^ 16 * w s X ≤ e * (v s * Φ0)) :
    ∑ X ∈ I, Φx X * K * ((S * (T * d X) ^ 4) ^ 4 * ∑ s ∈ J, w s X * Q s) ≤
      e * S ^ 4 * K * T ^ 16 * Φ0 * ∑ s ∈ J, v s * Q s := by
  calc _ = K * S ^ 4 * T ^ 16 * ∑ s ∈ J, (∑ X ∈ I, Φx X * d X ^ 16 * w s X) * Q s := by
        simp only [mul_sum, sum_mul]
        rw [sum_comm]
        exact sum_congr rfl fun s _ ↦ sum_congr rfl fun X _ ↦ by ring
    _ ≤ K * S ^ 4 * T ^ 16 * ∑ s ∈ J, e * (v s * Φ0) * Q s := by
        refine mul_le_mul_of_nonneg_left (sum_le_sum fun s _ ↦ ?_) ?_
        · exact mul_le_mul_of_nonneg_right (h s) (hQ s)
        · exact mul_nonneg (mul_nonneg hK (by positivity)) (by positivity)
    _ = _ := by
        simp only [mul_sum]
        exact sum_congr rfl fun s _ ↦ by ring

/-- Two points of a cell of side `M` have a distance of at most `2 M`. -/
theorem dist_le_of_mem_cell {k : Z4} {x y : P} (hx : x ∈ cell M k) (hy : y ∈ cell M k) :
    dist x y ≤ 2 * M := by
  rw [EuclideanSpace.dist_eq]
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  calc ∑ i, dist (x i) (y i) ^ 2 ≤ ∑ _i : Fin 4, (M : ℝ) ^ 2 := by
        refine sum_le_sum fun i _ ↦ pow_le_pow_left₀ dist_nonneg ?_ 2
        have := hx i
        have := hy i
        rw [Real.dist_eq, abs_le]
        constructor <;> linarith
    _ = (2 * M) ^ 2 := by simp; ring

namespace CellHyp

variable {ι : Type*} [Fintype ι] {cells : ι → Z4} {Xs : ι → Set P} {Wf : ι → V hG Ed → ℂ}
  {Φx : ι → ℝ} {k y : Z4}

/-- The sets of a near cell are at a distance of at least `R` from the edges which are not bonds of
`Q`, if their diameters are less than `R / 4`. -/
theorem le_infDist_of_isNearCell (H : CellHyp hG Γ δ r CΦ Φ0 ϑ M cells Xs Wf Φx)
    (hMR : 4 * M ≤ R) {X : ι} (hk : IsNearCell q R M (cells X)) (hX : diam (Xs X) < R / 4) {c : Ed}
    (hc : ∀ b, Γ.bond b ≠ c) :
    R ≤ min (infDist (Γ.src c) (Xs X)) (infDist (Γ.tgt c) (Xs X)) := by
  obtain ⟨x, hxX, hx⟩ := H.meets X
  have hsub (p : P) (hp : p ∈ Xs X) : p ∈ cube q (2 * R) := fun i ↦ by
    have h₁ := (abs_sub_le_dist p x i).trans (dist_le_diam_of_mem (H.isBounded X) hp hxX)
    have h₂ := hk.abs_sub_lt hx i
    linarith [abs_sub_le (p i) (x i) (q i)]
  have key (e : P) (he : e ∉ cube q (3 * R)) : R ≤ infDist e (Xs X) :=
    (le_infDist (H.nonempty X)).2 fun p hp ↦ by
      linarith [dist_gt_of_not_mem_cube he (hsub p hp)]
  exact le_min (key _ (Γ.other c hc).1) (key _ (Γ.other c hc).2)

/-- The distance of a set of a cell from a vertex `y` in the cell. -/
theorem infDist_le (H : CellHyp hG Γ δ r CΦ Φ0 ϑ M cells Xs Wf Φx) {X : ι}
    (hy : lpt y ∈ cell M (cells X)) : infDist (lpt y) (Xs X) ≤ 2 * M := by
  obtain ⟨x, hxX, hx⟩ := H.meets X
  exact (infDist_le_dist_of_mem hxX).trans (dist_le_of_mem_cell hy hx)

/-- **The two sums of (b′) over the sets of a near cell**: the numbers `Φ⁰_X (2 + diam X)^16` have a
sum of at most `e⁴ Φ⁰`, and of at most `e⁴ (ϑ + ε) Φ⁰` with the factor `ε` at the sets of diameter
less than `R / 4`. -/
theorem sum_cell_le (H : CellHyp hG Γ δ r CΦ Φ0 ϑ M cells Xs Wf Φx) (hδ : 0 < δ)
    (hδM : δ * M ≤ 128) (hMR : 4 * M ≤ R) (hk : IsNearCell q R M k) (hy : lpt y ∈ cell M k) :
    ∑ X with cells X = k, Φx X * (2 + diam (Xs X)) ^ 16 ≤ Real.exp 4 * Φ0 ∧
      ∀ ε, 0 ≤ ε → ∑ X with cells X = k, Φx X * (2 + diam (Xs X)) ^ 16 *
        (if diam (Xs X) < R / 4 then ε else 1) ≤ Real.exp 4 * ((ϑ + ε) * Φ0) := by
  have hyQ : lpt y ∈ cube q (4 * R) := fun i ↦ by
    linarith [hk.abs_sub_lt hy i, (Nat.cast_nonneg M : (0 : ℝ) ≤ M)]
  set t : ι → ℝ := fun X ↦ Φx X * (2 + diam (Xs X)) ^ 16 *
    Real.exp (-δ * infDist (lpt y) (Xs X) / 64)
  have ht (X) : 0 ≤ t X := mul_nonneg
    (mul_nonneg (H.nonneg X) (pow_nonneg (add_nonneg zero_le_two diam_nonneg) _))
    (Real.exp_pos _).le
  have hterm (X) (hX : cells X = k) : Φx X * (2 + diam (Xs X)) ^ 16 ≤ Real.exp 4 * t X := by
    have h₀ : 0 ≤ Φx X * (2 + diam (Xs X)) ^ 16 :=
      mul_nonneg (H.nonneg X) (pow_nonneg (add_nonneg zero_le_two diam_nonneg) _)
    have h₁ := mul_le_mul_of_nonneg_left (H.infDist_le (hX ▸ hy)) hδ.le
    have h₂ : 1 ≤ Real.exp 4 * Real.exp (-δ * infDist (lpt y) (Xs X) / 64) := by
      rw [← Real.exp_add]
      exact Real.one_le_exp (by linarith)
    calc _ ≤ Φx X * (2 + diam (Xs X)) ^ 16 *
          (Real.exp 4 * Real.exp (-δ * infDist (lpt y) (Xs X) / 64)) := le_mul_of_one_le_right h₀ h₂
      _ = Real.exp 4 * t X := by ring
  refine ⟨?_, fun ε hε ↦ ?_⟩
  · calc _ ≤ ∑ X with cells X = k, Real.exp 4 * t X :=
          sum_le_sum fun X hX ↦ hterm X (mem_filter.1 hX).2
      _ ≤ ∑ X, Real.exp 4 * t X := sum_le_univ_sum_of_nonneg fun X ↦
          mul_nonneg (Real.exp_pos _).le (ht X)
      _ ≤ _ := by rw [← mul_sum]; gcongr; exact H.sum_le _ hyQ
  · calc _ ≤ ∑ X with cells X = k,
            Real.exp 4 * ((if R / 4 ≤ diam (Xs X) then t X else 0) + ε * t X) := by
          refine sum_le_sum fun X hX ↦ ?_
          have h := hterm X (mem_filter.1 hX).2
          have h' := mul_nonneg hε (ht X)
          rcases lt_or_ge (diam (Xs X)) (R / 4) with hd | hd
          · rw [ite_eq_left hd, ite_eq_right hd.not_ge]
            linarith [mul_le_mul_of_nonneg_right h hε]
          · rw [ite_eq_right hd.not_gt, ite_eq_left hd]
            linarith [mul_nonneg (Real.exp_pos 4).le h']
      _ ≤ ∑ X, Real.exp 4 * ((if R / 4 ≤ diam (Xs X) then t X else 0) + ε * t X) :=
          sum_le_univ_sum_of_nonneg fun X ↦ mul_nonneg (Real.exp_pos _).le
            (add_nonneg (by split_ifs; exacts [ht X, le_rfl]) (mul_nonneg hε (ht X)))
      _ = Real.exp 4 * (∑ X with R / 4 ≤ diam (Xs X), t X + ε * ∑ X, t X) := by
          rw [← mul_sum, sum_add_distrib, ← sum_filter, ← mul_sum]
      _ ≤ Real.exp 4 * (ϑ * Φ0 + ε * Φ0) := by
          gcongr
          exacts [H.sum_large_le _ hyQ, H.sum_le _ hyQ]
      _ = _ := by ring

/-- **The bound of one term of a near cell** (Supplement, `lem:cell-cancellation`, Step 2): the
number of `X` is `Φ⁰_X (2 + diam X)^16`, and the sets `s ≠ ∅` of outer arguments have the factor
`e^{-δR/8}` if `diam X < R / 4`. -/
theorem norm_iteratedFDeriv_le_of_isNearCell (H : CellHyp hG Γ δ r CΦ Φ0 ϑ M cells Xs Wf Φx)
    (hδ : 0 < δ) (hMR : 4 * M ≤ R) (hCr : 0 ≤ CΦ / r) {X : ι} (hk : IsNearCell q R M (cells X))
    (hy : lpt y ∈ cell M (cells X)) {m : ℕ} (hm₁ : 1 ≤ m) (hm₄ : m ≤ 4)
    {B'' : V hG Ed} (hB'' : ‖B''‖ ≤ r) (F : Fin m → V hG Ed) {f f' : Fin m → ℝ} {p : Fin m → ℕ}
    (hf : ∀ i, 0 ≤ f i) (hf' : ∀ i, 0 ≤ f' i) (hp : ∀ i, p i ≤ 3)
    (hFin : ∀ i (b : BondQ q R), ‖F i (Γ.bond b)‖ ≤ f i * (1 + n1 (b.1.1 - y)) ^ p i)
    (hFout : ∀ i c, (∀ b, Γ.bond b ≠ c) → ‖F i c‖ ≤ f' i) :
    ‖iteratedFDeriv ℂ m (Wf X) B'' F‖ ≤
      Φx X * (CΦ / r) ^ m * ((max (shellC (δ / 4)) 1 * ((2 + M) * (2 + diam (Xs X))) ^ 4) ^ 4 *
        ∑ s : Finset (Fin m),
          (if s.Nonempty then (if diam (Xs X) < R / 4 then Real.exp (-δ * R / 8) else 1) else 1) *
            ((∏ i ∈ s, f' i) * ∏ i ∈ sᶜ, f i)) := by
  have hR : 0 ≤ R := le_trans (by positivity) hMR
  have hd : 0 ≤ diam (Xs X) := diam_nonneg
  have hMd : 0 ≤ (M : ℝ) * diam (Xs X) := by positivity
  -- the distance of the outer edges
  obtain ⟨D₀, hD₀, hD₀out, hw⟩ : ∃ D₀ : ℝ, 0 ≤ D₀ ∧
      (∀ c, (∀ b, Γ.bond b ≠ c) →
        D₀ ≤ min (infDist (Γ.src c) (Xs X)) (infDist (Γ.tgt c) (Xs X))) ∧
      Real.exp (-(δ / 4) * D₀) ≤
        if diam (Xs X) < R / 4 then Real.exp (-δ * R / 8) else 1 := by
    split_ifs with hdR
    · exact ⟨R, hR, fun c hc ↦ H.le_infDist_of_isNearCell hMR hk hdR hc,
        Real.exp_le_exp.2 (by linarith [mul_nonneg hδ.le hR])⟩
    · exact ⟨0, le_rfl, fun c _ ↦ le_min infDist_nonneg infDist_nonneg, by simp⟩
  have hUV : shellC (δ / 4) * (2 + (2 * (M : ℝ) + diam (Xs X) + 2)) ^ 4 ≤
      max (shellC (δ / 4)) 1 * ((2 + M) * (2 + diam (Xs X))) ^ 4 := by
    gcongr
    · exact le_max_left _ _
    · linarith
  have hV : 1 ≤ max (shellC (δ / 4)) 1 * ((2 + M) * (2 + diam (Xs X))) ^ 4 :=
    one_le_mul_of_one_le_of_one_le (le_max_right _ _) (one_le_pow₀ (by
      linarith [Nat.cast_nonneg (α := ℝ) M]))
  have hsum := sum_powerset_prod_le hm₄ hf hf' (Real.exp_pos (-(δ / 4) * D₀)).le
    (Real.exp_le_one_iff.2 (mul_nonpos_of_nonpos_of_nonneg (by linarith) hD₀))
    (mul_nonneg (shellC_nonneg (by positivity)) (by positivity)) hUV hV
  refine ((H.hasNearBound X).norm_iteratedFDeriv_le (H.nonempty X) (H.isBounded X) hδ (H.nonneg X)
    hCr (by positivity) (H.infDist_le hy) hD₀ hD₀out hm₁ hm₄ hB'' F hf hf' hp hFin hFout).trans
      (mul_le_mul_of_nonneg_left (hsum.trans ?_) (mul_nonneg (H.nonneg X) (pow_nonneg hCr m)))
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun s _ ↦ mul_le_mul_of_nonneg_right ?_
    (mul_nonneg (prod_nonneg fun i _ ↦ hf' i) (prod_nonneg fun i _ ↦ hf i))) (by positivity)
  by_cases hs : s.Nonempty
  · simpa only [ite_eq_left hs] using hw
  · simp only [ite_eq_right hs, le_refl]

/-- **Weighted sums of a near cell** (Supplement, `lem:cell-cancellation`, Step 2,
`eq:cell-cancellation-weighted`): let `□'` be a near cell, `y` a vertex of `ℤ⁴` in `□'`,
`1 ≤ m ≤ 4`, `‖B''‖ ≤ r`, and `‖F_i(c)‖ ≤ f_i (1 + |n_y(c)|₁)^{p_i}`, `p_i ≤ 3`, at the bonds of `Q`
and `‖F_i(c)‖ ≤ f'_i` at the other edges. Then `|D^m 𝔚_□'(B'')[F₁, …, F_m]|` is at most
`C (C_Φ / r)^m (2 + M)^16 Φ⁰ ∑_s ε_R^{[s ≠ ∅]} ∏_{i ∈ s} f'_i ∏_{i ∉ s} f_i`. -/
theorem norm_iteratedFDeriv_cellSum_le (H : CellHyp hG Γ δ r CΦ Φ0 ϑ M cells Xs Wf Φx)
    (hδ : 0 < δ) (hδM : δ * M ≤ 128) (hMR : 4 * M ≤ R) (hr : 0 < r) (hCΦ : 0 ≤ CΦ)
    (hk : IsNearCell q R M k) (hy : lpt y ∈ cell M k) {m : ℕ} (hm₁ : 1 ≤ m) (hm₄ : m ≤ 4)
    {B'' : V hG Ed} (hB'' : ‖B''‖ ≤ r) (F : Fin m → V hG Ed) {f f' : Fin m → ℝ} {p : Fin m → ℕ}
    (hf : ∀ i, 0 ≤ f i) (hf' : ∀ i, 0 ≤ f' i) (hp : ∀ i, p i ≤ 3)
    (hFin : ∀ i (b : BondQ q R), ‖F i (Γ.bond b)‖ ≤ f i * (1 + n1 (b.1.1 - y)) ^ p i)
    (hFout : ∀ i c, (∀ b, Γ.bond b ≠ c) → ‖F i c‖ ≤ f' i) :
    ‖iteratedFDeriv ℂ m (cellSum cells Wf k) B'' F‖ ≤
      cellWeightedC δ * (CΦ / r) ^ m * (2 + M) ^ 16 * Φ0 * ∑ s : Finset (Fin m),
        (if s.Nonempty then cellError δ R ϑ else 1) *
          ((∏ i ∈ s, f' i) * ∏ i ∈ sᶜ, f i) := by
  have hq (s : Finset (Fin m)) : 0 ≤ (∏ i ∈ s, f' i) * ∏ i ∈ sᶜ, f i :=
    mul_nonneg (prod_nonneg fun i _ ↦ hf' i) (prod_nonneg fun i _ ↦ hf i)
  -- the sum over the sets of the cell, for a set `s` of outer arguments
  have hsum (s : Finset (Fin m)) : ∑ X with cells X = k, Φx X * (2 + diam (Xs X)) ^ 16 *
      (if s.Nonempty then (if diam (Xs X) < R / 4 then Real.exp (-δ * R / 8) else 1) else 1) ≤
        Real.exp 4 * ((if s.Nonempty then cellError δ R ϑ else 1) * Φ0) := by
    have h := H.sum_cell_le hδ hδM hMR hk hy
    by_cases hs : s.Nonempty
    · simpa only [ite_eq_left hs, cellError] using h.2 _ (Real.exp_pos _).le
    · simpa only [ite_eq_right hs, mul_one, one_mul] using h.1
  have hderiv : iteratedFDeriv ℂ m (cellSum cells Wf k) B'' =
      ∑ X with cells X = k, iteratedFDeriv ℂ m (Wf X) B'' :=
    iteratedFDeriv_finset_sum _ (fun X _ ↦ H.analyticOnNhd X B''
      (mem_ball_zero_iff.2 (by linarith))) m
  rw [hderiv, _root_.sum_apply, cellWeightedC]
  refine (norm_sum_le_of_le _ fun X hX ↦ ?_).trans
    (weighted_sum_le (by positivity) hq hsum)
  obtain rfl := (mem_filter.1 hX).2
  exact H.norm_iteratedFDeriv_le_of_isNearCell hδ hMR (by positivity) hk hy hm₁ hm₄ hB'' F hf hf'
    hp hFin hFout

end CellHyp

end CoreLean.RetainedNear

end
