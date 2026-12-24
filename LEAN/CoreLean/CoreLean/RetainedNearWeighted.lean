/-
`lem:near-cancellation` of BALABAN_CORE.tex (`caba3218c234`), Step 1 of the proof: the weighted kernel sums
`eq:near-cancellation-weighted`. For a bond `b = ⟨x, x + e_μ⟩` with `x ∈ Q₂`, `ξ ∈ 𝔤^c`, `1 ≤ m ≤ 4`, `‖B''‖ ≤ r`,
and functions `F_1, …, F_{m-1}` with `‖F_i(c)‖ ≤ f_i(1 + |n_x(c)|₁)^{p_i}`, `p_i ≤ 3`, at the bonds of `Q` and
`‖F_i(c)‖ ≤ f'_i` at the other edges,
`|D^m𝔚(B'')[ξ1_b, F_1, …, F_{m-1}]| ≤ C₁(C_Φ/r)^mΦ⁰‖ξ‖(Π_if_i + (ϑ + e^{-δR/64})Π_i(f_i + f'_i))`.

The bound is the core's: the sum over the sets `S` of the indices at which the outer part is taken is bounded by
`Π_if_i` for `S = ∅` and by `Π_i(f_i + f'_i)` for `S ≠ ∅`. The weights of the terms are products: the largest of the
`m` distances of a term is at least the quarter of their sum, so that the factor `e^{-δ max}` of (b) is at most the
product of the factors `e^{-(δ/4)d}` of the single directions, and the sum over the shells and the outer part
factorises. The rate `δ/4` in place of the core's `δ/8`, `δ/2` changes only the constant.
-/
module

public import CoreLean.RetainedNearGeometry

@[expose] public section

open Metric
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedNear

open VanishingMoments

variable {N : ℕ} {G : GaugeGroup N} {hG : G.LieInput} {q : P} {R : ℝ} {Ed : Type*} [Fintype Ed] [DecidableEq Ed]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

section Decomp

variable (Γ : NCGraph q R Ed)

open Classical in
/-- The restriction of `F` to the bonds `c` of `Q` with `|n_x(c)|₁ = t`, the shell `t`. -/
def shellF (x : Z4) (t : ℕ) (F : V hG Ed) : V hG Ed :=
  fun c => if ∃ b : BondQ q R, Γ.bond b = c ∧ nn (b.1.1 - x) = t then F c else 0

open Classical in
/-- The restriction of `F` to the edges which are not bonds of `Q`. -/
def outF (F : V hG Ed) : V hG Ed := fun c => if ∃ b : BondQ q R, Γ.bond b = c then 0 else F c

/-- The pieces of `F`: the outer part and the shells. -/
def piece (x : Z4) (T : ℕ) (F : V hG Ed) (j : Option (Fin (T + 1))) : V hG Ed :=
  Option.elim j (outF Γ F) (fun t => shellF Γ x t F)

variable {Γ}

lemma sum_piece (x : Z4) {T : ℕ} (hT : ∀ b : BondQ q R, nn (b.1.1 - x) ≤ T) (F : V hG Ed) :
    ∑ j, piece Γ x T F j = F := by
  classical
  funext c
  rw [Finset.sum_apply, Fintype.sum_option]
  simp only [piece, Option.elim]
  by_cases hc : ∃ b : BondQ q R, Γ.bond b = c
  · obtain ⟨b, hb⟩ := hc
    have h0 : outF Γ F c = 0 := by simp only [outF]; rw [if_pos ⟨b, hb⟩]
    rw [h0, zero_add]
    have hlt : nn (b.1.1 - x) < T + 1 := Nat.lt_succ_of_le (hT b)
    rw [Finset.sum_eq_single (⟨nn (b.1.1 - x), hlt⟩ : Fin (T + 1))]
    · simp only [shellF]; rw [if_pos ⟨b, hb, rfl⟩]
    · intro t _ ht
      simp only [shellF]
      rw [if_neg]
      rintro ⟨b', hb', hn⟩
      have : b' = b := Γ.bond_inj (hb'.trans hb.symm)
      subst this
      exact ht (Fin.ext hn.symm)
    · intro h; exact absurd (Finset.mem_univ _) h
  · have h0 : outF Γ F c = F c := by simp only [outF]; rw [if_neg hc]
    rw [h0]
    have : ∀ t : Fin (T + 1), shellF Γ x t F c = 0 := fun t => by
      simp only [shellF]
      rw [if_neg]
      rintro ⟨b, hb, -⟩
      exact hc ⟨b, hb⟩
    simp [this]

lemma shellF_ne {x : Z4} {t : ℕ} {F : V hG Ed} {c : Ed} (h : shellF Γ x t F c ≠ 0) :
    ∃ b : BondQ q R, Γ.bond b = c ∧ nn (b.1.1 - x) = t := by
  classical
  by_contra hc
  apply h
  simp only [shellF]
  rw [if_neg hc]

lemma outF_ne {F : V hG Ed} {c : Ed} (h : outF Γ F c ≠ 0) : ∀ b : BondQ q R, Γ.bond b ≠ c := by
  classical
  intro b hb
  apply h
  simp only [outF]
  rw [if_pos ⟨b, hb⟩]

lemma norm_shellF_le {x : Z4} {t : ℕ} {F : V hG Ed} {f : ℝ} {p : ℕ} (hp : p ≤ 3) (hf : 0 ≤ f)
    (hin : ∀ b : BondQ q R, ‖F (Γ.bond b)‖ ≤ f * (1 + n1 (b.1.1 - x)) ^ p) :
    ‖shellF Γ x t F‖ ≤ f * (2 + (t : ℝ)) ^ 3 := by
  classical
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun c => ?_
  by_cases hc : ∃ b : BondQ q R, Γ.bond b = c ∧ nn (b.1.1 - x) = t
  · obtain ⟨b, hb, hn⟩ := hc
    have e : shellF Γ x t F c = F c := by simp only [shellF]; rw [if_pos ⟨b, hb, hn⟩]
    rw [e, ← hb]
    refine (hin b).trans (mul_le_mul_of_nonneg_left ?_ hf)
    have hn' : n1 (b.1.1 - x) = t := by rw [← nn_cast, hn]
    rw [hn']
    calc (1 + (t : ℝ)) ^ p ≤ (2 + (t : ℝ)) ^ p := by gcongr; linarith
      _ ≤ (2 + (t : ℝ)) ^ 3 := pow_le_pow_right₀ (by linarith [(Nat.cast_nonneg t : (0 : ℝ) ≤ t)]) hp
  · have e : shellF Γ x t F c = 0 := by simp only [shellF]; rw [if_neg hc]
    rw [e, norm_zero]; positivity

lemma norm_outF_le {F : V hG Ed} {f' : ℝ} (hf' : 0 ≤ f') (hout : ∀ c, (∀ b, Γ.bond b ≠ c) → ‖F c‖ ≤ f') :
    ‖outF Γ F‖ ≤ f' := by
  classical
  refine (pi_norm_le_iff_of_nonneg hf').2 fun c => ?_
  by_cases hc : ∃ b : BondQ q R, Γ.bond b = c
  · have e : outF Γ F c = 0 := by simp only [outF]; rw [if_pos hc]
    rw [e, norm_zero]; exact hf'
  · have e : outF Γ F c = F c := by simp only [outF]; rw [if_neg hc]
    rw [e]
    exact hout c fun b hb => hc ⟨b, hb⟩

end Decomp

section Distances

variable {Γ : NCGraph q R Ed}

/-- The distance `d_b` of `X` from the bond `⟨x, x + e_μ⟩`. -/
def dB (X : Set P) (x : Z4) (μ : Fin 4) : ℝ := min (infDist (lpt x) X) (infDist (lpt (x + ev μ)) X)

lemma dB_nonneg (X : Set P) (x : Z4) (μ : Fin 4) : 0 ≤ dB X x μ := le_min infDist_nonneg infDist_nonneg

lemma infDist_le_dB (X : Set P) (x : Z4) (μ : Fin 4) : infDist (lpt x) X ≤ dB X x μ + 1 := by
  rcases min_choice (infDist (lpt x) X) (infDist (lpt (x + ev μ)) X) with h | h
  · simp only [dB, h]; linarith
  · simp only [dB, h]
    have := infDist_le_infDist_add_dist (s := X) (x := lpt x) (y := lpt (x + ev μ))
    rw [dist_lpt_add_ev] at this
    linarith

/-- The shells are far from `X`: a bond of the shell `t` has its ends at a distance of at least `t/4 - A` from `X`,
`A = d_b + diam X + 2`. -/
lemma shell_valid {X : Set P} (hne : X.Nonempty) (hbdd : Bornology.IsBounded X) (x : Z4) (μ : Fin 4)
    (b : BondQ q R) {t : ℕ} (ht : nn (b.1.1 - x) = t) :
    max ((t : ℝ) / 4 - (dB X x μ + diam X + 2)) 0 ≤ infDist (Γ.src (Γ.bond b)) X ∧
      max ((t : ℝ) / 4 - (dB X x μ + diam X + 2)) 0 ≤ infDist (Γ.tgt (Γ.bond b)) X := by
  have hn : n1 (b.1.1 - x) = t := by rw [← nn_cast, ht]
  have h1 := n1_sub_le_dist b.1.1 x
  rw [hn] at h1
  have hx := infDist_le_dB X x μ
  have hz : (t : ℝ) / 4 - (dB X x μ + diam X + 2) ≤ infDist (lpt b.1.1) X := by
    have := infDist_ge hne hbdd (lpt b.1.1) (lpt x)
    linarith
  have hz' : (t : ℝ) / 4 - (dB X x μ + diam X + 2) ≤ infDist (lpt (b.1.1 + ev b.1.2)) X := by
    have := infDist_ge hne hbdd (lpt (b.1.1 + ev b.1.2)) (lpt x)
    have h2 := dist_triangle (lpt b.1.1) (lpt (b.1.1 + ev b.1.2)) (lpt x)
    rw [dist_lpt_add_ev] at h2
    linarith
  rw [Γ.src_bond, Γ.tgt_bond]
  exact ⟨max_le hz infDist_nonneg, max_le hz' infDist_nonneg⟩

/-- The outer edges are far from a set `X` of a diameter less than `R` near the bond. -/
lemma out_valid {X : Set P} (hne : X.Nonempty) (hbdd : Bornology.IsBounded X) {x : Z4} (hx : lpt x ∈ cube q R)
    (μ : Fin 4) (hdiam : diam X < R) (hd : dB X x μ ≤ R / 2) {c : Ed} (hc : ∀ b, Γ.bond b ≠ c) :
    R / 2 - 1 ≤ infDist (Γ.src c) X ∧ R / 2 - 1 ≤ infDist (Γ.tgt c) X := by
  have hix := infDist_le_dB X x μ
  have key : ∀ p : P, p ∉ cube q (3 * R) → R / 2 - 1 ≤ infDist p X := fun p hp => by
    have h1 := dist_gt_of_not_mem_cube hp hx
    have h2 := infDist_ge hne hbdd p (lpt x)
    linarith
  exact ⟨key _ (Γ.other c hc).1, key _ (Γ.other c hc).2⟩

end Distances

section PerX

variable {Γ : NCGraph q R Ed} {ι : Type*} [Fintype ι] {δ r CΦ Φ0 ϑ : ℝ} {Xs : ι → Set P}
  {Wf : ι → V hG Ed → ℂ} {Φx : ι → ℝ}

/-- The outer distance of a set: `R/2 - 1` if `diam X < R` and `d_b ≤ R/2`, and `0` otherwise. -/
def DX (R : ℝ) (X : Set P) (x : Z4) (μ : Fin 4) : ℝ := if diam X < R ∧ dB X x μ ≤ R / 2 then R / 2 - 1 else 0

lemma DX_nonneg (hR : 2 ≤ R) (X : Set P) (x : Z4) (μ : Fin 4) : 0 ≤ DX R X x μ := by
  unfold DX; split_ifs <;> linarith

lemma exp_max_le_prod {k : ℕ} (dd : Fin (k + 1) → ℝ) (hdd : ∀ j, 0 ≤ dd j) (hk : k ≤ 3) {δ : ℝ} (hδ : 0 < δ)
    {i : Fin (k + 1)} (hi : ∀ j, dd j ≤ dd i) :
    Real.exp (-δ * dd i) ≤ ∏ j, Real.exp (-(δ / 4) * dd j) := by
  rw [← Real.exp_sum]
  refine Real.exp_le_exp.2 ?_
  have hs : ∑ j, dd j ≤ (k + 1 : ℕ) * dd i := by
    calc ∑ j, dd j ≤ ∑ _j : Fin (k + 1), dd i := Finset.sum_le_sum fun j _ => hi j
      _ = (k + 1 : ℕ) * dd i := by simp
  have hk' : ((k + 1 : ℕ) : ℝ) ≤ 4 := by exact_mod_cast (by omega : k + 1 ≤ 4)
  have h0 := hdd i
  have h4 : ∑ j, dd j ≤ 4 * dd i := hs.trans (mul_le_mul_of_nonneg_right hk' h0)
  have h5 := mul_le_mul_of_nonneg_left h4 (by positivity : (0 : ℝ) ≤ δ / 4)
  rw [← Finset.mul_sum]
  linarith

/-- **The bound of one term `𝔚_X`** of Step 1. -/
theorem perX_bound (H : NCHyp hG Γ δ r CΦ Φ0 ϑ Xs Wf Φx) (hR : 2 ≤ R) (hδ : 0 < δ) (hC : 0 ≤ CΦ) (hr : 0 < r)
    (X : ι) {x : Z4}
    (hx : lpt x ∈ cube q R) (b0 : BondQ q R) (hb0 : b0.1.1 = x) (ξ : gc hG) {k : ℕ} (hk : k ≤ 3) {B'' : V hG Ed}
    (hB'' : ‖B''‖ ≤ r) (F : Fin k → V hG Ed) (f f' : Fin k → ℝ) (hf : ∀ i, 0 ≤ f i) (hf' : ∀ i, 0 ≤ f' i)
    (p : Fin k → ℕ) (hp : ∀ i, p i ≤ 3)
    (hin : ∀ i (b : BondQ q R), ‖F i (Γ.bond b)‖ ≤ f i * (1 + n1 (b.1.1 - x)) ^ p i)
    (hout : ∀ i c, (∀ b, Γ.bond b ≠ c) → ‖F i c‖ ≤ f' i) {S : ℝ}
    (hS : ∀ (n : ℕ) {A : ℝ}, 0 ≤ A →
      ∑ t ∈ Finset.range n, (2 + (t : ℝ)) ^ 3 * Real.exp (-(δ / 4) * max ((t : ℝ) / 4 - A) 0) ≤ S * (2 + A) ^ 4) :
    ‖iteratedFDeriv ℂ (k + 1) (Wf X) B'' (Fin.cons (Pi.single (Γ.bond b0) ξ) F)‖ ≤
      Φx X * (CΦ / r) ^ (k + 1) * ‖ξ‖ * Real.exp (-(δ / 4) * dB (Xs X) x b0.1.2) *
        ∏ i, (f' i * Real.exp (-(δ / 4) * DX R (Xs X) x b0.1.2) +
          f i * (S * (2 + (dB (Xs X) x b0.1.2 + diam (Xs X) + 2)) ^ 4)) := by
  classical
  set d0 := dB (Xs X) x b0.1.2 with hd0
  set A := d0 + diam (Xs X) + 2 with hA
  set Dx := DX R (Xs X) x b0.1.2 with hDx
  have hne := H.X_ne X
  have hbdd := H.X_bdd X
  have hd0n : 0 ≤ d0 := dB_nonneg _ _ _
  have hAn : 0 ≤ A := by have := diam_nonneg (s := Xs X); linarith
  have hDxn : 0 ≤ Dx := DX_nonneg hR _ _ _
  -- the number of shells
  have : Finite (BondQ q R) := Finite.of_injective Γ.bond Γ.bond_inj
  obtain ⟨T, hT⟩ : ∃ T : ℕ, ∀ b : BondQ q R, nn (b.1.1 - x) ≤ T := by
    obtain ⟨T, hT⟩ := (Set.finite_range fun b : BondQ q R => nn (b.1.1 - x)).bddAbove
    exact ⟨T, fun b => hT ⟨b, rfl⟩⟩
  -- the expansion
  set ξ1 : V hG Ed := Pi.single (Γ.bond b0) ξ
  set M := (iteratedFDeriv ℂ (k + 1) (Wf X) B'').curryLeft ξ1
  have hM : iteratedFDeriv ℂ (k + 1) (Wf X) B'' (Fin.cons ξ1 F) =
      ∑ rr : Fin k → Option (Fin (T + 1)), M (fun i => piece Γ x T (F i) (rr i)) := by
    have e : F = fun i => ∑ j, piece Γ x T (F i) j := funext fun i => (sum_piece x hT (F i)).symm
    rw [← ContinuousMultilinearMap.curryLeft_apply, ← ContinuousMultilinearMap.map_sum]
    conv_lhs => rw [e]
  -- the weights
  set sw : ℕ → ℝ := fun t => max ((t : ℝ) / 4 - A) 0
  set W : Fin k → Option (Fin (T + 1)) → ℝ := fun i j =>
    Option.elim j (f' i * Real.exp (-(δ / 4) * Dx)) (fun t => f i * (2 + ((t : ℕ) : ℝ)) ^ 3 *
      Real.exp (-(δ / 4) * sw t))
  -- the bound of one term
  have hterm : ∀ rr : Fin k → Option (Fin (T + 1)),
      ‖M (fun i => piece Γ x T (F i) (rr i))‖ ≤
        Φx X * (CΦ / r) ^ (k + 1) * ‖ξ‖ * Real.exp (-(δ / 4) * d0) * ∏ i, W i (rr i) := by
    intro rr
    rw [ContinuousMultilinearMap.curryLeft_apply]
    set args : Fin (k + 1) → V hG Ed := Fin.cons ξ1 fun i => piece Γ x T (F i) (rr i)
    set dd : Fin (k + 1) → ℝ := Fin.cons d0 fun i => Option.elim (rr i) Dx (fun t => sw t)
    have hdd : ∀ j, 0 ≤ dd j := fun j => by
      refine Fin.cases ?_ (fun i => ?_) j
      · simpa [dd] using hd0n
      · simp only [dd, Fin.cons_succ]
        rcases rr i with _ | t
        · simpa using hDxn
        · simp [sw]
    obtain ⟨i0, -, hi0⟩ := Finset.exists_max_image Finset.univ dd Finset.univ_nonempty
    -- validity of the distance at the chosen direction
    have hval : ∀ c, args i0 c ≠ 0 →
        dd i0 ≤ infDist (Γ.src c) (Xs X) ∧ dd i0 ≤ infDist (Γ.tgt c) (Xs X) := by
      intro c hc
      revert hc
      refine Fin.cases ?_ (fun i => ?_) i0
      · intro hc
        simp only [args, Fin.cons_zero, ξ1] at hc
        have hcb : c = Γ.bond b0 := by
          by_contra hne'
          exact hc (by rw [Pi.single_eq_of_ne hne'])
        subst hcb
        simp only [dd, Fin.cons_zero]
        rw [Γ.src_bond, Γ.tgt_bond, hb0]
        exact ⟨min_le_left _ _, min_le_right _ _⟩
      · intro hc
        simp only [args, Fin.cons_succ] at hc
        simp only [dd, Fin.cons_succ]
        rcases hrr : rr i with _ | t
        · rw [hrr] at hc
          simp only [piece, Option.elim] at hc
          have hcn := outF_ne hc
          simp only [Option.elim]
          by_cases hcase : diam (Xs X) < R ∧ d0 ≤ R / 2
          · have hDv : Dx = R / 2 - 1 := by simp only [hDx, DX]; rw [if_pos hcase]
            rw [hDv]
            exact out_valid hne hbdd hx b0.1.2 hcase.1 hcase.2 hcn
          · have hDv : Dx = 0 := by simp only [hDx, DX]; rw [if_neg hcase]
            rw [hDv]
            exact ⟨infDist_nonneg, infDist_nonneg⟩
        · rw [hrr] at hc
          simp only [piece, Option.elim] at hc
          obtain ⟨b, hb, hn⟩ := shellF_ne hc
          subst hb
          simp only [Option.elim]
          exact shell_valid hne hbdd x b0.1.2 b hn
    have hb := H.bnd X (k + 1) (by omega) (by omega) B'' hB'' args i0 (dd i0) hval
    have hexp := exp_max_le_prod dd hdd hk (δ := δ) hδ (i := i0) fun j => hi0 j (Finset.mem_univ j)
    have hprod : ∏ j, ‖args j‖ = ‖ξ‖ * ∏ i, ‖piece Γ x T (F i) (rr i)‖ := by
      rw [Fin.prod_univ_succ]
      simp only [args, Fin.cons_zero, Fin.cons_succ, ξ1, Pi.norm_single]
    have hpe : ∏ j, Real.exp (-(δ / 4) * dd j) =
        Real.exp (-(δ / 4) * d0) * ∏ i, Real.exp (-(δ / 4) * Option.elim (rr i) Dx (fun t => sw t)) := by
      rw [Fin.prod_univ_succ]
      simp only [dd, Fin.cons_zero, Fin.cons_succ]
    have hpiece : ∀ i, ‖piece Γ x T (F i) (rr i)‖ *
        Real.exp (-(δ / 4) * Option.elim (rr i) Dx (fun t => sw t)) ≤ W i (rr i) := by
      intro i
      rcases rr i with _ | t
      · simp only [piece, Option.elim, W]
        exact mul_le_mul_of_nonneg_right (norm_outF_le (hf' i) (hout i)) (Real.exp_pos _).le
      · simp only [piece, Option.elim, W]
        exact mul_le_mul_of_nonneg_right (norm_shellF_le (hp i) (hf i) (hin i)) (Real.exp_pos _).le
    have hΦ := H.Φx_nonneg X
    have hCr : 0 ≤ (CΦ / r) ^ (k + 1) := by positivity
    have hA0 : 0 ≤ Φx X * (CΦ / r) ^ (k + 1) := mul_nonneg hΦ hCr
    have hargs : 0 ≤ ∏ j, ‖args j‖ := Finset.prod_nonneg fun j _ => norm_nonneg _
    calc ‖iteratedFDeriv ℂ (k + 1) (Wf X) B'' args‖
        ≤ Φx X * (CΦ / r) ^ (k + 1) * Real.exp (-δ * dd i0) * ∏ j, ‖args j‖ := hb
      _ ≤ Φx X * (CΦ / r) ^ (k + 1) * (∏ j, Real.exp (-(δ / 4) * dd j)) * ∏ j, ‖args j‖ := by
          gcongr
      _ = Φx X * (CΦ / r) ^ (k + 1) * ‖ξ‖ * Real.exp (-(δ / 4) * d0) *
            ∏ i, (‖piece Γ x T (F i) (rr i)‖ * Real.exp (-(δ / 4) * Option.elim (rr i) Dx (fun t => sw t))) := by
          rw [hpe, hprod, Finset.prod_mul_distrib]; ring
      _ ≤ Φx X * (CΦ / r) ^ (k + 1) * ‖ξ‖ * Real.exp (-(δ / 4) * d0) * ∏ i, W i (rr i) := by
          refine mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀ (fun i _ => ?_) fun i _ => hpiece i) ?_
          · exact mul_nonneg (norm_nonneg _) (Real.exp_pos _).le
          · have := H.Φx_nonneg X; positivity
  -- the sum over the terms
  have hW0 : ∀ i j, 0 ≤ W i j := fun i j => by
    rcases j with _ | t
    · simp only [W, Option.elim]; exact mul_nonneg (hf' i) (Real.exp_pos _).le
    · simp only [W, Option.elim]; have := hf i; positivity
  have hsumW : ∀ i, ∑ j, W i j ≤ f' i * Real.exp (-(δ / 4) * Dx) + f i * (S * (2 + A) ^ 4) := by
    intro i
    rw [Fintype.sum_option]
    simp only [W, Option.elim]
    gcongr
    have e : ∑ t : Fin (T + 1), f i * (2 + ((t : ℕ) : ℝ)) ^ 3 * Real.exp (-(δ / 4) * sw t) =
        f i * ∑ t : Fin (T + 1), (2 + ((t : ℕ) : ℝ)) ^ 3 * Real.exp (-(δ / 4) * sw t) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun t _ => by ring
    rw [e]
    gcongr
    · exact hf i
    · have h := hS (T + 1) hAn
      rw [← Fin.sum_univ_eq_sum_range (fun t => (2 + (t : ℝ)) ^ 3 * Real.exp (-(δ / 4) * max ((t : ℝ) / 4 - A) 0))
        (T + 1)] at h
      refine le_of_eq_of_le ?_ h
      refine Finset.sum_congr rfl fun t _ => ?_
      simp only [sw]
  have hK0 : 0 ≤ Φx X * (CΦ / r) ^ (k + 1) * ‖ξ‖ * Real.exp (-(δ / 4) * d0) := by
    have := H.Φx_nonneg X; positivity
  calc ‖iteratedFDeriv ℂ (k + 1) (Wf X) B'' (Fin.cons ξ1 F)‖
      = ‖∑ rr : Fin k → Option (Fin (T + 1)), M (fun i => piece Γ x T (F i) (rr i))‖ := by rw [hM]
    _ ≤ ∑ rr : Fin k → Option (Fin (T + 1)), ‖M (fun i => piece Γ x T (F i) (rr i))‖ := norm_sum_le _ _
    _ ≤ ∑ rr : Fin k → Option (Fin (T + 1)),
          Φx X * (CΦ / r) ^ (k + 1) * ‖ξ‖ * Real.exp (-(δ / 4) * d0) * ∏ i, W i (rr i) :=
        Finset.sum_le_sum fun rr _ => hterm rr
    _ = Φx X * (CΦ / r) ^ (k + 1) * ‖ξ‖ * Real.exp (-(δ / 4) * d0) * ∏ i, ∑ j, W i j := by
        rw [← Finset.mul_sum, Fintype.prod_sum]
    _ ≤ Φx X * (CΦ / r) ^ (k + 1) * ‖ξ‖ * Real.exp (-(δ / 4) * d0) *
          ∏ i, (f' i * Real.exp (-(δ / 4) * Dx) + f i * (S * (2 + A) ^ 4)) := by
        exact mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀ (fun i _ => Finset.sum_nonneg fun j _ => hW0 i j)
          fun i _ => hsumW i) hK0

/-- The weight of a set: `a_X = Φ⁰_X(2 + diam X)¹²e^{-(δ/8)d_b}`. -/
lemma aX_le (H : NCHyp hG Γ δ r CΦ Φ0 ϑ Xs Wf Φx) (hδ : 0 < δ) (X : ι) (x : Z4) (μ : Fin 4) :
    Φx X * (2 + diam (Xs X)) ^ 12 * Real.exp (-(δ / 8) * dB (Xs X) x μ) ≤
      Real.exp (δ / 8) * (Φx X * (2 + diam (Xs X)) ^ 16 * Real.exp (-δ * infDist (lpt x) (Xs X) / 64)) := by
  have hΦ := H.Φx_nonneg X
  have hD : 1 ≤ 2 + diam (Xs X) := by have := diam_nonneg (s := Xs X); linarith
  have h1 : (2 + diam (Xs X)) ^ 12 ≤ (2 + diam (Xs X)) ^ 16 := pow_le_pow_right₀ hD (by norm_num)
  have h2 : Real.exp (-(δ / 8) * dB (Xs X) x μ) ≤
      Real.exp (δ / 8) * Real.exp (-δ * infDist (lpt x) (Xs X) / 64) := by
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have := infDist_le_dB (Xs X) x μ
    have h0 : 0 ≤ infDist (lpt x) (Xs X) := infDist_nonneg
    nlinarith
  calc Φx X * (2 + diam (Xs X)) ^ 12 * Real.exp (-(δ / 8) * dB (Xs X) x μ)
      ≤ Φx X * (2 + diam (Xs X)) ^ 16 *
          (Real.exp (δ / 8) * Real.exp (-δ * infDist (lpt x) (Xs X) / 64)) := by
        gcongr
    _ = _ := by ring

/-- The weight of a set with the outer factor. -/
lemma aXw_le (H : NCHyp hG Γ δ r CΦ Φ0 ϑ Xs Wf Φx) (hR : 2 ≤ R) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (X : ι) (x : Z4)
    (μ : Fin 4) :
    Φx X * (2 + diam (Xs X)) ^ 12 * Real.exp (-(δ / 8) * dB (Xs X) x μ) *
        Real.exp (-(δ / 4) * DX R (Xs X) x μ) ≤
      Real.exp (1 / 2) * ((if R ≤ diam (Xs X) then 1 else 0) + Real.exp (-δ * R / 64)) *
        (Φx X * (2 + diam (Xs X)) ^ 16 * Real.exp (-δ * infDist (lpt x) (Xs X) / 64)) := by
  set t := Φx X * (2 + diam (Xs X)) ^ 16 * Real.exp (-δ * infDist (lpt x) (Xs X) / 64)
  have hΦ := H.Φx_nonneg X
  have ht0 : 0 ≤ t := by positivity
  have ha := aX_le H hδ X x μ
  have hDx := DX_nonneg hR (Xs X) x μ
  have hw1 : Real.exp (-(δ / 4) * DX R (Xs X) x μ) ≤ 1 := by
    rw [Real.exp_le_one_iff]; nlinarith
  have he8 : Real.exp (δ / 8) ≤ Real.exp (1 / 2) := Real.exp_le_exp.2 (by linarith)
  have hER : 0 ≤ Real.exp (-δ * R / 64) := (Real.exp_pos _).le
  set a := Φx X * (2 + diam (Xs X)) ^ 12 * Real.exp (-(δ / 8) * dB (Xs X) x μ)
  have ha0 : 0 ≤ a := by positivity
  by_cases hRD : R ≤ diam (Xs X)
  · rw [if_pos hRD]
    calc a * Real.exp (-(δ / 4) * DX R (Xs X) x μ) ≤ a := by nlinarith
      _ ≤ Real.exp (δ / 8) * t := ha
      _ ≤ Real.exp (1 / 2) * (1 + Real.exp (-δ * R / 64)) * t := by
          have : Real.exp (δ / 8) ≤ Real.exp (1 / 2) * (1 + Real.exp (-δ * R / 64)) := by
            nlinarith [mul_nonneg (Real.exp_pos (1 / 2)).le hER]
          nlinarith
  · rw [if_neg hRD, zero_add]
    have hdiam : diam (Xs X) < R := lt_of_not_ge hRD
    by_cases hd : dB (Xs X) x μ ≤ R / 2
    · have hDv : DX R (Xs X) x μ = R / 2 - 1 := by unfold DX; rw [if_pos ⟨hdiam, hd⟩]
      rw [hDv]
      have hw : Real.exp (-(δ / 4) * (R / 2 - 1)) ≤ Real.exp (δ / 4) * Real.exp (-δ * R / 64) := by
        rw [← Real.exp_add]; refine Real.exp_le_exp.2 ?_; nlinarith
      calc a * Real.exp (-(δ / 4) * (R / 2 - 1)) ≤
            Real.exp (δ / 8) * t * (Real.exp (δ / 4) * Real.exp (-δ * R / 64)) :=
            mul_le_mul ha hw (Real.exp_pos _).le (by positivity)
        _ = Real.exp (δ / 8 + δ / 4) * Real.exp (-δ * R / 64) * t := by rw [Real.exp_add]; ring
        _ ≤ Real.exp (1 / 2) * Real.exp (-δ * R / 64) * t := by
            gcongr; linarith
    · have hDv : DX R (Xs X) x μ = 0 := by unfold DX; rw [if_neg (fun h => hd h.2)]
      rw [hDv, mul_zero, Real.exp_zero, mul_one]
      push_neg at hd
      have hix := infDist_le_dB (Xs X) x μ
      have h0 : 0 ≤ infDist (lpt x) (Xs X) := infDist_nonneg
      have hD : 1 ≤ 2 + diam (Xs X) := by have := diam_nonneg (s := Xs X); linarith
      have h1 : (2 + diam (Xs X)) ^ 12 ≤ (2 + diam (Xs X)) ^ 16 := pow_le_pow_right₀ hD (by norm_num)
      have h2 : Real.exp (-(δ / 8) * dB (Xs X) x μ) ≤
          Real.exp (1 / 2) * Real.exp (-δ * R / 64) * Real.exp (-δ * infDist (lpt x) (Xs X) / 64) := by
        rw [← Real.exp_add, ← Real.exp_add]
        refine Real.exp_le_exp.2 ?_
        nlinarith
      calc a = Φx X * (2 + diam (Xs X)) ^ 12 * Real.exp (-(δ / 8) * dB (Xs X) x μ) := rfl
        _ ≤ Φx X * (2 + diam (Xs X)) ^ 16 *
            (Real.exp (1 / 2) * Real.exp (-δ * R / 64) * Real.exp (-δ * infDist (lpt x) (Xs X) / 64)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left h1 hΦ) h2 (Real.exp_pos _).le (by positivity)
        _ = Real.exp (1 / 2) * Real.exp (-δ * R / 64) * t := by ring

end PerX

universe u v

/-- The number `C₁` of `weighted`. -/
noncomputable def weightedC (δ : ℝ) : ℝ :=
  max (shellC (δ / 4)) 1 ^ 3 * ((Nat.factorial 12 : ℝ) * (8 / δ) ^ 12 * Real.exp (δ / 2)) * Real.exp (1 / 2)

/-- **Step 1 of the proof of `lem:near-cancellation`**, `eq:near-cancellation-weighted`, with `C₁ = weightedC δ`. -/
theorem weighted {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ∃ C1 > 0, C1 = weightedC δ ∧ ∀ {N : ℕ} {G : GaugeGroup N} {hG : G.LieInput} {q : P} {R : ℝ} {Ed : Type u} [Fintype Ed]
      [DecidableEq Ed] {Γ : NCGraph q R Ed} {ι : Type v} [Fintype ι] {r CΦ Φ0 ϑ : ℝ} {Xs : ι → Set P}
      {Wf : ι → V hG Ed → ℂ} {Φx : ι → ℝ}, NCHyp hG Γ δ r CΦ Φ0 ϑ Xs Wf Φx → 2 ≤ R → 0 ≤ CΦ → 0 < r →
      ∀ {x : Z4}, lpt x ∈ cube q R → ∀ (b0 : BondQ q R), b0.1.1 = x → ∀ (ξ : gc hG) {k : ℕ}, k ≤ 3 →
      ∀ {B'' : V hG Ed}, ‖B''‖ ≤ r → ∀ (F : Fin k → V hG Ed) (f f' : Fin k → ℝ) (p : Fin k → ℕ),
      (∀ i, 0 ≤ f i) → (∀ i, 0 ≤ f' i) → (∀ i, p i ≤ 3) →
      (∀ i (b : BondQ q R), ‖F i (Γ.bond b)‖ ≤ f i * (1 + n1 (b.1.1 - x)) ^ p i) →
      (∀ i c, (∀ b, Γ.bond b ≠ c) → ‖F i c‖ ≤ f' i) →
      ‖iteratedFDeriv ℂ (k + 1) (Wsum Wf) B'' (Fin.cons (Pi.single (Γ.bond b0) ξ) F)‖ ≤
        C1 * (CΦ / r) ^ (k + 1) * Φ0 * ‖ξ‖ *
          (∏ i, f i + (ϑ + Real.exp (-δ * R / 64)) * ∏ i, (f i + f' i)) := by
  obtain ⟨S, hS0, hSe, hS⟩ := shell_sum (κ := δ / 4) (by positivity)
  set S' := max S 1
  set Ce := (Nat.factorial 12 : ℝ) * (8 / δ) ^ 12 * Real.exp (δ / 2)
  have hS'1 : 1 ≤ S' := le_max_right _ _
  have hCe : 0 < Ce := by positivity
  refine ⟨S' ^ 3 * Ce * Real.exp (1 / 2), by positivity, by unfold weightedC; rw [← hSe], ?_⟩
  intro N G hG q R Ed _ _ Γ ι _ r CΦ Φ0 ϑ Xs Wf Φx H hR hC hr x hx b0 hb0 ξ k hk B'' hB'' F f f' p hf hf' hp
    hin hout
  have hS' : ∀ (n : ℕ) {A : ℝ}, 0 ≤ A →
      ∑ t ∈ Finset.range n, (2 + (t : ℝ)) ^ 3 * Real.exp (-(δ / 4) * max ((t : ℝ) / 4 - A) 0) ≤
        S * (2 + A) ^ 4 := fun n A hA => hS n hA
  set μ := b0.1.2
  set P := ∏ i, (f i + f' i)
  set Pf := ∏ i, f i
  have hPf : 0 ≤ Pf := Finset.prod_nonneg fun i _ => hf i
  have hP : 0 ≤ P := Finset.prod_nonneg fun i _ => add_nonneg (hf i) (hf' i)
  set K := (CΦ / r) ^ (k + 1) * ‖ξ‖ * (S' ^ 3 * Ce) with hKdef
  have hK : 0 ≤ K := by positivity
  set tX : ι → ℝ := fun X => Φx X * (2 + diam (Xs X)) ^ 16 * Real.exp (-δ * infDist (lpt x) (Xs X) / 64)
  have hxQ : lpt x ∈ cube q (4 * R) := cube_mono (by linarith) hx
  -- the bound of each term
  have hX : ∀ X, ‖iteratedFDeriv ℂ (k + 1) (Wf X) B'' (Fin.cons (Pi.single (Γ.bond b0) ξ) F)‖ ≤
      K * (Φx X * (2 + diam (Xs X)) ^ 12 * Real.exp (-(δ / 8) * dB (Xs X) x μ)) *
        (Pf + Real.exp (-(δ / 4) * DX R (Xs X) x μ) * P) := by
    intro X
    have h := perX_bound H hR hδ hC hr X hx b0 hb0 ξ hk hB'' F f f' hf hf' p hp hin hout hS'
    set d0 := dB (Xs X) x μ
    set D := diam (Xs X)
    set A := d0 + D + 2
    set w := Real.exp (-(δ / 4) * DX R (Xs X) x μ)
    have hd0 : 0 ≤ d0 := dB_nonneg _ _ _
    have hD : 0 ≤ D := diam_nonneg
    have hw0 : 0 ≤ w := (Real.exp_pos _).le
    have hw1 : w ≤ 1 := by
      rw [Real.exp_le_one_iff, neg_mul]
      exact neg_nonpos.2 (mul_nonneg (by positivity) (DX_nonneg hR (Xs X) x μ))
    have hB : 1 ≤ S' * (2 + A) ^ 4 := one_le_mul_of_one_le_of_one_le hS'1 (one_le_pow₀ (by linarith only [hd0, hD]))
    have hprod : ∏ i, (f' i * w + f i * (S * (2 + A) ^ 4)) ≤ S' ^ 3 * (2 + A) ^ 12 * (Pf + w * P) := by
      calc ∏ i, (f' i * w + f i * (S * (2 + A) ^ 4)) ≤ ∏ i, (S' * (2 + A) ^ 4 * (f i + f' i * w)) := by
            refine Finset.prod_le_prod₀ (fun i _ => ?_) fun i _ => ?_
            · have := hf i; have := hf' i; positivity
            · have h1 : S * (2 + A) ^ 4 ≤ S' * (2 + A) ^ 4 :=
                mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
              have a1 : f' i * w ≤ S' * (2 + A) ^ 4 * (f' i * w) :=
                le_mul_of_one_le_left (mul_nonneg (hf' i) hw0) hB
              have a2 : f i * (S * (2 + A) ^ 4) ≤ f i * (S' * (2 + A) ^ 4) := mul_le_mul_of_nonneg_left h1 (hf i)
              linarith only [a1, a2]
        _ = (S' * (2 + A) ^ 4) ^ k * ∏ i, (f i + f' i * w) := by
            rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        _ ≤ (S' * (2 + A) ^ 4) ^ 3 * (Pf + w * P) :=
            mul_le_mul (pow_le_pow_right₀ hB hk) (prod_add_mul_le k f f' hf hf' hw0 hw1)
              (Finset.prod_nonneg fun i _ => add_nonneg (hf i) (mul_nonneg (hf' i) hw0)) (by positivity)
        _ = S' ^ 3 * (2 + A) ^ 12 * (Pf + w * P) := by ring
    have hpe : Real.exp (-(δ / 4) * d0) * (2 + A) ^ 12 ≤ Ce * (2 + D) ^ 12 * Real.exp (-(δ / 8) * d0) := by
      have h2 := pow_exp_le hδ hd0
      calc Real.exp (-(δ / 4) * d0) * (2 + A) ^ 12 ≤
            Real.exp (-(δ / 4) * d0) * ((4 + d0) * (2 + D)) ^ 12 := by
            have hA : 2 + A ≤ (4 + d0) * (2 + D) := by
              have hm := mul_nonneg hd0 hD
              have e : (4 + d0) * (2 + D) = 8 + 4 * D + 2 * d0 + d0 * D := by ring
              rw [e]; simp only [A]; linarith only [hm, hd0, hD]
            exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith only [hd0, hD]) hA 12)
              (Real.exp_pos _).le
        _ = ((4 + d0) ^ 12 * Real.exp (-(δ / 4) * d0)) * (2 + D) ^ 12 := by ring
        _ ≤ (Ce * Real.exp (-(δ / 8) * d0)) * (2 + D) ^ 12 := by gcongr
        _ = Ce * (2 + D) ^ 12 * Real.exp (-(δ / 8) * d0) := by ring
    have hΦ := H.Φx_nonneg X
    have hpos : 0 ≤ Φx X * (CΦ / r) ^ (k + 1) * ‖ξ‖ := by positivity
    calc _ ≤ Φx X * (CΦ / r) ^ (k + 1) * ‖ξ‖ * Real.exp (-(δ / 4) * d0) *
          ∏ i, (f' i * w + f i * (S * (2 + A) ^ 4)) := h
      _ ≤ Φx X * (CΦ / r) ^ (k + 1) * ‖ξ‖ * Real.exp (-(δ / 4) * d0) *
          (S' ^ 3 * (2 + A) ^ 12 * (Pf + w * P)) := by gcongr
      _ = Φx X * (CΦ / r) ^ (k + 1) * ‖ξ‖ * S' ^ 3 * (Real.exp (-(δ / 4) * d0) * (2 + A) ^ 12) *
          (Pf + w * P) := by ring
      _ ≤ Φx X * (CΦ / r) ^ (k + 1) * ‖ξ‖ * S' ^ 3 * (Ce * (2 + D) ^ 12 * Real.exp (-(δ / 8) * d0)) *
          (Pf + w * P) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpe (mul_nonneg hpos (pow_nonneg (zero_le_one.trans hS'1) 3)))
            (add_nonneg hPf (mul_nonneg hw0 hP))
      _ = K * (Φx X * (2 + D) ^ 12 * Real.exp (-(δ / 8) * d0)) * (Pf + w * P) := by rw [hKdef]; ac_rfl
  -- the sums over the sets
  have htX0 : ∀ X, 0 ≤ tX X := fun X => by have := H.Φx_nonneg X; simp only [tX]; positivity
  have hsum1 : ∑ X, Φx X * (2 + diam (Xs X)) ^ 12 * Real.exp (-(δ / 8) * dB (Xs X) x μ) ≤
      Real.exp (1 / 2) * Φ0 := by
    have h1 := H.sum1 (lpt x) hxQ
    have he : Real.exp (δ / 8) ≤ Real.exp (1 / 2) := Real.exp_le_exp.2 (by linarith)
    have h0 : 0 ≤ ∑ X, tX X := Finset.sum_nonneg fun X _ => htX0 X
    calc _ ≤ ∑ X, Real.exp (δ / 8) * tX X := Finset.sum_le_sum fun X _ => aX_le H hδ X x μ
      _ = Real.exp (δ / 8) * ∑ X, tX X := by rw [Finset.mul_sum]
      _ ≤ Real.exp (1 / 2) * ∑ X, tX X := by gcongr
      _ ≤ Real.exp (1 / 2) * Φ0 := by gcongr
  have hsum2 : ∑ X, Φx X * (2 + diam (Xs X)) ^ 12 * Real.exp (-(δ / 8) * dB (Xs X) x μ) *
      Real.exp (-(δ / 4) * DX R (Xs X) x μ) ≤ Real.exp (1 / 2) * (ϑ + Real.exp (-δ * R / 64)) * Φ0 := by
    calc _ ≤ ∑ X, Real.exp (1 / 2) * ((if R ≤ diam (Xs X) then 1 else 0) + Real.exp (-δ * R / 64)) * tX X :=
          Finset.sum_le_sum fun X _ => aXw_le H hR hδ hδ1 X x μ
      _ = Real.exp (1 / 2) * (∑ X ∈ Finset.univ.filter (fun X => R ≤ diam (Xs X)), tX X +
            Real.exp (-δ * R / 64) * ∑ X, tX X) := by
          rw [Finset.sum_filter, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
          refine Finset.sum_congr rfl fun X _ => ?_
          split_ifs <;> ring
      _ ≤ Real.exp (1 / 2) * (ϑ * Φ0 + Real.exp (-δ * R / 64) * Φ0) := by
          gcongr
          · exact H.sum2 (lpt x) hxQ
          · exact H.sum1 (lpt x) hxQ
      _ = Real.exp (1 / 2) * (ϑ + Real.exp (-δ * R / 64)) * Φ0 := by ring
  -- the derivative of the sum
  have hanal : ∀ X ∈ (Finset.univ : Finset ι), AnalyticAt ℂ (Wf X) B'' := fun X _ =>
    H.anal X B'' (by rw [Metric.mem_ball, dist_zero_right]; linarith)
  have hWs : iteratedFDeriv ℂ (k + 1) (Wsum Wf) B'' = ∑ X, iteratedFDeriv ℂ (k + 1) (Wf X) B'' :=
    iteratedFDeriv_finset_sum Finset.univ hanal (k + 1)
  rw [hWs, ContinuousMultilinearMap.sum_apply]
  calc _ ≤ ∑ X, ‖iteratedFDeriv ℂ (k + 1) (Wf X) B'' (Fin.cons (Pi.single (Γ.bond b0) ξ) F)‖ :=
        norm_sum_le _ _
    _ ≤ ∑ X, K * (Φx X * (2 + diam (Xs X)) ^ 12 * Real.exp (-(δ / 8) * dB (Xs X) x μ)) *
          (Pf + Real.exp (-(δ / 4) * DX R (Xs X) x μ) * P) := Finset.sum_le_sum fun X _ => hX X
    _ = K * (Pf * ∑ X, Φx X * (2 + diam (Xs X)) ^ 12 * Real.exp (-(δ / 8) * dB (Xs X) x μ) +
          P * ∑ X, Φx X * (2 + diam (Xs X)) ^ 12 * Real.exp (-(δ / 8) * dB (Xs X) x μ) *
            Real.exp (-(δ / 4) * DX R (Xs X) x μ)) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun X _ => ?_
        ring
    _ ≤ K * (Pf * (Real.exp (1 / 2) * Φ0) + P * (Real.exp (1 / 2) * (ϑ + Real.exp (-δ * R / 64)) * Φ0)) := by
        gcongr
    _ = S' ^ 3 * Ce * Real.exp (1 / 2) * (CΦ / r) ^ (k + 1) * Φ0 * ‖ξ‖ *
          (Pf + (ϑ + Real.exp (-δ * R / 64)) * P) := by rw [hKdef]; ring

end RetainedNear
end CoreLean

end
