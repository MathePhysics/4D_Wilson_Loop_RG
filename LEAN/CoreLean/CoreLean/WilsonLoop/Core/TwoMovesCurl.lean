module

public import CoreLean.SS4c
public import CoreLean.ShortestExists
public import CoreLean.WilsonLoop.Core.CovariantLinearMaps
public import CoreLean.WilsonLoop.Core.DomSeqNearScales
public import CoreLean.WilsonLoop.Core.ProductForm
public import CoreLean.WilsonLoop.Core.ReferenceFieldLemmas

/-!
# The curl of a field at a move of a gauge field, in the units

Let `W₀ = e^{ia₀𝐒₀}U` be a move of a gauge field `U`, and `𝔶`, `𝔶'` two `1`-forms.  The Core's
`lem:two-moves` writes the difference of the currents of the moves `e^{ia₀𝔶}W₀` and `e^{ia₀𝔶'}W₀` as
`D^*_U K + p` with the curl `K = D_{W₀}(𝔶 - 𝔶')`.  This file proves the bounds `eq:entry-bounds` of
`K` at a site `x`: in the unit `a(x)`, `K(x)` and its increments along the shortest paths from `x`
are at most a multiple of the norms `N(·; x)` and `[·]_β(x)` of `𝔶` and `𝔶'`.

The covariant difference at `W₀` is `∇_{W₀} c = ∇_U c + 𝖾(𝐒₀, Ad_U c(· + e_μ))`, with
`𝖾(Z, W) = a₀⁻¹ (Ad_{e^{ia₀Z}} - 1) W`, as in the proof of `prop:space-stability`(i).  The Core
bounds the change of the shifted field `Ad_U c_ν(· + e_μ)` along a path by the translated path,
which closes up to plaquettes.  Here it is `c_ν + a₀ (∇_U c)_{μν}`, so that its change is at most
that of `c_ν` and twice the bound of `a₀ ∇_U c`; no plaquette occurs, and only the sites which are
not farther from `x` than the end of the path.

## Main statements

* `CoreLean.WilsonLoop.sq_mul_norm_transport_gradU_expMul_sub_sub_le`: the changes of the first
  differences at `W₀` and at `U` along a shortest path differ by a small term.
* `CoreLean.WilsonLoop.sq_mul_norm_D1_expMul_le`: the bound of `D_{W₀} c` at a site.
* `CoreLean.WilsonLoop.sq_mul_norm_transport_D1_expMul_sub_le`: its change along a shortest path.
* `CoreLean.WilsonLoop.LocalisedSetting.unitNorm_le_of_unitHolder_le`: the norm of a field at the
  sites near `x`, from `N(·; x)` and `[·]_β(x)`.
* `CoreLean.WilsonLoop.LocalisedSetting.sq_mul_norm_curl_sub_le`: `eq:entry-bounds` for `K`.

## References

* Core `lem:two-moves`, `eq:entry-size`, `eq:entry-bounds`, `eq:unit-norms`, and the proof of
  `prop:space-stability`(i); `def:chain-base`(iii).
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks Transports LatticePaths LatticeKappa SpaceStability

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

variable {S : Scales} {G : GaugeGroup N} {U : Config N S.size} {A c c' : Form1 N S.size}
  {a τ m : ℝ} {x z : Site S.size} {γ : List (Bond S.size)}

/-! ### The norms of a difference of two fields -/

theorem gradU_sub (b : ℂ) (i : Fin 4 × Fin 4) (x : Site S.size) :
    gradU b U (c - c') i x = gradU b U c i x - gradU b U c' i x :=
  congrFun (congrFun (map_sub (gradULinearMap b U) c c') i) x

/-- `N(c - c'; x) ≤ N(c; x) + N(c'; x)`. -/
theorem unitNorm_sub_le (ha : 0 ≤ a) :
    unitNorm U (c - c') a x ≤ unitNorm U c a x + unitNorm U c' a x := by
  have h₁ : ‖fun μ ↦ (c - c') μ x‖ ≤ ‖fun μ ↦ c μ x‖ + ‖fun μ ↦ c' μ x‖ :=
    norm_sub_le (fun μ ↦ c μ x) fun μ ↦ c' μ x
  have h₂ : ‖fun i ↦ gradU (S.spacing 0 : ℂ) U (c - c') i x‖ ≤
      ‖fun i ↦ gradU (S.spacing 0 : ℂ) U c i x‖ + ‖fun i ↦ gradU (S.spacing 0 : ℂ) U c' i x‖ := by
    simp only [gradU_sub]
    exact norm_sub_le (fun i ↦ gradU (S.spacing 0 : ℂ) U c i x) fun i ↦
      gradU (S.spacing 0 : ℂ) U c' i x
  calc _ ≤ a * (‖fun μ ↦ c μ x‖ + ‖fun μ ↦ c' μ x‖) +
        a ^ 2 * (‖fun i ↦ gradU (S.spacing 0 : ℂ) U c i x‖ +
          ‖fun i ↦ gradU (S.spacing 0 : ℂ) U c' i x‖) := by unfold unitNorm; gcongr
    _ = _ := by unfold unitNorm; ring

/-- The increments of the first differences of `c - c'` are at most the sum of those of `c` and
`c'`. -/
theorem gradIncrement_sub_le :
    gradIncrement U (c - c') x z γ ≤ gradIncrement U c x z γ + gradIncrement U c' x z γ := by
  have e : (fun i ↦ Ad (U.hol γ) (gradU (S.spacing 0 : ℂ) U (c - c') i z) -
      gradU (S.spacing 0 : ℂ) U (c - c') i x) =
      (fun i ↦ Ad (U.hol γ) (gradU (S.spacing 0 : ℂ) U c i z) - gradU (S.spacing 0 : ℂ) U c i x) -
        fun i ↦ Ad (U.hol γ) (gradU (S.spacing 0 : ℂ) U c' i z) -
          gradU (S.spacing 0 : ℂ) U c' i x := by
    ext1 i
    simp only [gradU_sub, Ad_sub, Pi.sub_apply]
    exact sub_sub_sub_comm _ _ _ _
  rw [gradIncrement, e]
  exact norm_sub_le _ _

/-- **The norm in a unit which is at most `r ≥ 1` times another one** is at most `r²` times the norm
in that one. -/
theorem unitNorm_le_sq_mul {a' r : ℝ} (ha : 0 ≤ a) (ha' : 0 ≤ a') (hr : 1 ≤ r) (h : a ≤ r * a') :
    unitNorm U c a x ≤ r ^ 2 * unitNorm U c a' x := by
  have h₁ : a ≤ r ^ 2 * a' := h.trans (by gcongr; exact le_self_pow₀ hr two_ne_zero)
  have h₂ : a ^ 2 ≤ r ^ 2 * a' ^ 2 := by rw [← mul_pow]; gcongr
  calc _ ≤ r ^ 2 * a' * ‖fun μ ↦ c μ x‖ +
        r ^ 2 * a' ^ 2 * ‖fun i ↦ gradU (S.spacing 0 : ℂ) U c i x‖ := by unfold unitNorm; gcongr
    _ = _ := by unfold unitNorm; ring

/-! ### The differences at a move of a gauge field -/

variable [NeZero N]

/-- **The covariant difference at the move `e^{ia₀A}U`** is that at `U` and the term
`𝖾(A_μ, Ad_{U_μ} c_ν(· + e_μ))`. -/
theorem gradU_expMul (μ ν : Fin 4) (x : Site S.size) :
    gradU (S.spacing 0 : ℂ) (expMul (S.spacing 0 : ℂ) A U) c (μ, ν) x =
      gradU (S.spacing 0 : ℂ) U c (μ, ν) x +
        efun (S.spacing 0) (A μ x) (Ad (U μ x) (c ν (x + unit _ μ))) :=
  RetainedSmallField.Dfw_moved _ (S.spacing_pos 0) _ _ _ _

/-- **The first differences at the move `e^{ia₀A}U`**: `a²‖∇_{e^{ia₀A}U} c(x)‖ ≤ (1 + 8τ) m`, for
`N(A; x) ≤ τ ≤ 1/32` and `N(c; x) ≤ m`. -/
theorem sq_mul_norm_gradU_expMul_le (hU : IsGField G U) (ha : S.spacing 0 ≤ a)
    (hτ : τ ≤ 1 / 32) (hA : unitNorm U A a x ≤ τ) (hc : unitNorm U c a x ≤ m) (i : Fin 4 × Fin 4) :
    a ^ 2 * ‖gradU (S.spacing 0 : ℂ) (expMul (S.spacing 0 : ℂ) A U) c i x‖ ≤ (1 + 8 * τ) * m := by
  have h₀ := S.spacing_pos 0
  have ha' := h₀.trans_le ha
  obtain ⟨μ, ν⟩ := i
  have hA' := (mul_norm_le_unitNorm (U := U) ha'.le μ).trans hA
  have hc' := (mul_norm_add_unit_le hU ha μ ν).trans hc
  have hE := efun_bound h₀ (Z := A μ x) (((mul_le_mul_of_nonneg_right ha (norm_nonneg _)).trans
    hA').trans hτ) (Ad (U μ x) (c ν (x + unit _ μ)))
  rw [G.opNorm_Ad (hU μ x)] at hE
  have hτ₀ : 0 ≤ τ := (by positivity : (0 : ℝ) ≤ a * ‖A μ x‖).trans hA'
  rw [gradU_expMul]
  calc _ ≤ a ^ 2 * (‖gradU (S.spacing 0 : ℂ) U c (μ, ν) x‖ +
        8 * ‖A μ x‖ * ‖c ν (x + unit _ μ)‖) := by
        gcongr; exact (norm_add_le _ _).trans (by gcongr)
    _ = a ^ 2 * ‖gradU (S.spacing 0 : ℂ) U c (μ, ν) x‖ +
        8 * ((a * ‖A μ x‖) * (a * ‖c ν (x + unit _ μ)‖)) := by ring
    _ ≤ m + 8 * (τ * m) := by
        gcongr
        exact (sq_mul_norm_gradU_le_unitNorm ha'.le _).trans hc
    _ = _ := by ring

/-- **The changes of the first differences at the move `e^{ia₀A}U` and at `U`** along a shortest
path, with the transports of `U`, differ by at most `32τm (|z - x|₁ a₀ / a)`, if
`N(A; p) ≤ τ ≤ 1/32` and `N(c; p) ≤ m` at the sites `p` which are not farther from `x` than `z`. -/
theorem sq_mul_norm_transport_gradU_expMul_sub_sub_le (hU : IsGField G U) (ha : S.spacing 0 ≤ a)
    (hτ : τ ≤ 1 / 32) (hγ : IsShortest x z γ) (hA : ∀ p, d1 x p ≤ d1 x z → unitNorm U A a p ≤ τ)
    (hc : ∀ p, d1 x p ≤ d1 x z → unitNorm U c a p ≤ m) (i : Fin 4 × Fin 4) :
    a ^ 2 * ‖Ad (U.hol γ) (gradU (S.spacing 0 : ℂ) (expMul (S.spacing 0 : ℂ) A U) c i z) -
        gradU (S.spacing 0 : ℂ) (expMul (S.spacing 0 : ℂ) A U) c i x -
        (Ad (U.hol γ) (gradU (S.spacing 0 : ℂ) U c i z) - gradU (S.spacing 0 : ℂ) U c i x)‖ ≤
      32 * τ * m * (S.spacing 0 * d1 x z / a) := by
  have h₀ := S.spacing_pos 0
  have ha' := h₀.trans_le ha
  have hx : d1 x x ≤ d1 x z := by simp [d1_self]
  have hτ₀ : 0 ≤ τ := (unitNorm_nonneg ha'.le).trans (hA x hx)
  have hm : 0 ≤ m := (unitNorm_nonneg ha'.le).trans (hc x hx)
  obtain ⟨μ, ν⟩ := i
  -- on a path of length zero nothing changes
  rcases Nat.eq_zero_or_pos (d1 x z) with hd | hd
  · obtain rfl : γ = [] := List.eq_nil_of_length_eq_zero (hγ.2.2.trans hd)
    obtain rfl : x = z := hγ.2.1
    simp only [Config.hol, List.map_nil, List.prod_nil, Ad_one, sub_self, norm_zero, mul_zero]
    positivity
  set d : ℝ := S.spacing 0 * d1 x z / a with hd'
  have hd₀ : 0 ≤ d := by positivity
  have hd₁ : S.spacing 0 / a ≤ d := by
    rw [hd']
    gcongr
    exact le_mul_of_one_le_right h₀.le (by exact_mod_cast hd)
  -- the shifted field `V(p) = Ad_{U_μ(p)} c_ν(p + e_μ)`, which is `c_ν + a₀ (∇_U c)_{μν}`
  set V : Site S.size → Mat := fun p ↦ Ad (U μ p) (c ν (p + unit _ μ)) with hV
  have hVp (p : Site S.size) : V p =
      c ν p + (S.spacing 0 : ℂ) • gradU (S.spacing 0 : ℂ) U c (μ, ν) p := by
    rw [spacing_smul_gradU]; abel
  have small {M : Mat} (h : a * ‖M‖ ≤ τ) : S.spacing 0 * ‖M‖ ≤ 1 / 32 :=
    ((mul_le_mul_of_nonneg_right ha (norm_nonneg _)).trans h).trans hτ
  have hAx := (mul_norm_le_unitNorm (U := U) ha'.le μ).trans (hA x hx)
  have hAz := (mul_norm_le_unitNorm (U := U) ha'.le μ).trans (hA z le_rfl)
  have hg {p : Site S.size} (hp : d1 x p ≤ d1 x z) :
      a * ‖(S.spacing 0 : ℂ) • gradU (S.spacing 0 : ℂ) U c (μ, ν) p‖ ≤ m * d := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg h₀.le]
    calc _ = S.spacing 0 / a * (a ^ 2 * ‖gradU (S.spacing 0 : ℂ) U c (μ, ν) p‖) := by field_simp
      _ ≤ d * m := by
        gcongr
        exact (sq_mul_norm_gradU_le_unitNorm ha'.le _).trans (hc p hp)
      _ = _ := mul_comm _ _
  have hΔV : a * ‖Ad (U.hol γ) (V z) - V x‖ ≤ 3 * (m * d) := by
    have e : Ad (U.hol γ) (V z) - V x = (Ad (U.hol γ) (c ν z) - c ν x) +
        (Ad (U.hol γ) ((S.spacing 0 : ℂ) • gradU (S.spacing 0 : ℂ) U c (μ, ν) z) -
          (S.spacing 0 : ℂ) • gradU (S.spacing 0 : ℂ) U c (μ, ν) x) := by
      rw [hVp, hVp, Ad_add]; abel
    have h₁ := mul_norm_transport_sub_le hU ha' hγ hc ν
    have h₂ := hg le_rfl
    have h₃ := hg hx
    rw [← G.opNorm_Ad (hU.hol_mem γ)] at h₂
    rw [e]
    refine (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans
      (add_le_add_right (norm_sub_le _ _) _)) ha'.le).trans ?_
    rw [mul_add, mul_add]
    linarith
  have hΔA := mul_norm_transport_sub_le hU ha' hγ hA μ
  have hVx : a * ‖V x‖ ≤ m := by
    rw [hV, G.opNorm_Ad (hU μ x)]
    exact (mul_norm_add_unit_le hU ha μ ν).trans (hc x hx)
  have hE := efun_lipschitz h₀ (Z := A μ x) (Z' := Ad (U.hol γ) (A μ z)) (small hAx)
    (small (by rwa [G.opNorm_Ad (hU.hol_mem γ)])) (V x) (Ad (U.hol γ) (V z))
  rw [G.opNorm_Ad (hU.hol_mem γ)] at hE
  have e : Ad (U.hol γ) (gradU (S.spacing 0 : ℂ) (expMul (S.spacing 0 : ℂ) A U) c (μ, ν) z) -
      gradU (S.spacing 0 : ℂ) (expMul (S.spacing 0 : ℂ) A U) c (μ, ν) x -
      (Ad (U.hol γ) (gradU (S.spacing 0 : ℂ) U c (μ, ν) z) -
        gradU (S.spacing 0 : ℂ) U c (μ, ν) x) =
      efun (S.spacing 0) (Ad (U.hol γ) (A μ z)) (Ad (U.hol γ) (V z)) -
        efun (S.spacing 0) (A μ x) (V x) := by
    rw [gradU_expMul, gradU_expMul, Ad_add, RetainedSmallField.efun_Ad]
    abel
  rw [e]
  calc _ ≤ a ^ 2 * (8 * ‖A μ z‖ * ‖Ad (U.hol γ) (V z) - V x‖ +
        8 * ‖Ad (U.hol γ) (A μ z) - A μ x‖ * ‖V x‖) := by gcongr
    _ = 8 * ((a * ‖A μ z‖) * (a * ‖Ad (U.hol γ) (V z) - V x‖)) +
          8 * ((a * ‖Ad (U.hol γ) (A μ z) - A μ x‖) * (a * ‖V x‖)) := by ring
    _ ≤ 8 * (τ * (3 * (m * d))) + 8 * ((τ * d) * m) := by gcongr
    _ = _ := by ring

/-- **The change of the first differences at the move `e^{ia₀A}U` along a shortest path**, with the
transports of `U`: that of the first differences at `U` and at most `32τm (|z - x|₁ a₀ / a)`, if
`N(A; p) ≤ τ ≤ 1/32` and `N(c; p) ≤ m` at the sites `p` which are not farther from `x` than `z`. -/
theorem sq_mul_norm_transport_gradU_expMul_sub_le (hU : IsGField G U) (ha : S.spacing 0 ≤ a)
    (hτ : τ ≤ 1 / 32) (hγ : IsShortest x z γ) (hA : ∀ p, d1 x p ≤ d1 x z → unitNorm U A a p ≤ τ)
    (hc : ∀ p, d1 x p ≤ d1 x z → unitNorm U c a p ≤ m) (i : Fin 4 × Fin 4) :
    a ^ 2 * ‖Ad (U.hol γ) (gradU (S.spacing 0 : ℂ) (expMul (S.spacing 0 : ℂ) A U) c i z) -
        gradU (S.spacing 0 : ℂ) (expMul (S.spacing 0 : ℂ) A U) c i x‖ ≤
      a ^ 2 * gradIncrement U c x z γ + 32 * τ * m * (S.spacing 0 * d1 x z / a) := by
  have h := sq_mul_norm_transport_gradU_expMul_sub_sub_le hU ha hτ hγ hA hc i
  have hg : ‖Ad (U.hol γ) (gradU (S.spacing 0 : ℂ) U c i z) - gradU (S.spacing 0 : ℂ) U c i x‖ ≤
      gradIncrement U c x z γ :=
    norm_le_pi_norm (fun i ↦ Ad (U.hol γ) (gradU (S.spacing 0 : ℂ) U c i z) -
      gradU (S.spacing 0 : ℂ) U c i x) i
  have ht := norm_le_insert' (Ad (U.hol γ) (gradU (S.spacing 0 : ℂ)
      (expMul (S.spacing 0 : ℂ) A U) c i z) -
        gradU (S.spacing 0 : ℂ) (expMul (S.spacing 0 : ℂ) A U) c i x)
    (Ad (U.hol γ) (gradU (S.spacing 0 : ℂ) U c i z) - gradU (S.spacing 0 : ℂ) U c i x)
  refine (mul_le_mul_of_nonneg_left (ht.trans (add_le_add_left hg _)) (sq_nonneg a)).trans ?_
  rw [mul_add]
  exact add_le_add_right h _

/-! ### The curl at a move of a gauge field -/

/-- **The curl at the move `e^{ia₀A}U`**: `a²‖D_{e^{ia₀A}U} c(x)‖ ≤ 3m`, for `N(A; x) ≤ 1/32` and
`N(c; x) ≤ m`. -/
theorem sq_mul_norm_D1_expMul_le (hU : IsGField G U) (ha : S.spacing 0 ≤ a)
    (hA : unitNorm U A a x ≤ 1 / 32) (hc : unitNorm U c a x ≤ m) :
    a ^ 2 * ‖fun i : Fin 4 × Fin 4 ↦
      D1 (S.spacing 0 : ℂ) (expMul (S.spacing 0 : ℂ) A U) c i.1 i.2 x‖ ≤ 3 * m := by
  have ha' := (S.spacing_pos 0).trans_le ha
  have hm : 0 ≤ m := (unitNorm_nonneg ha'.le).trans hc
  have h := sq_mul_norm_gradU_expMul_le hU ha le_rfl hA hc
  rw [← le_div_iff₀' (by positivity)]
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i ↦ (le_div_iff₀' (by positivity)).2 ?_
  refine (mul_le_mul_of_nonneg_left (norm_sub_le _ _) (sq_nonneg a)).trans ?_
  rw [mul_add]
  refine (add_le_add (h (i.1, i.2)) (h (i.2, i.1))).trans ?_
  linarith

/-- **The change of the curl at the move `e^{ia₀A}U` along a shortest path**, with the transports of
`U`: at most twice that of `∇_U c` and `64τm (|z - x|₁ a₀ / a)`, if `N(A; p) ≤ τ ≤ 1/32` and
`N(c; p) ≤ m` at the sites `p` which are not farther from `x` than `z`. -/
theorem sq_mul_norm_transport_D1_expMul_sub_le (hU : IsGField G U) (ha : S.spacing 0 ≤ a)
    (hτ : τ ≤ 1 / 32) (hγ : IsShortest x z γ) (hA : ∀ p, d1 x p ≤ d1 x z → unitNorm U A a p ≤ τ)
    (hc : ∀ p, d1 x p ≤ d1 x z → unitNorm U c a p ≤ m) :
    a ^ 2 * ‖fun i : Fin 4 × Fin 4 ↦
        Ad (U.hol γ) (D1 (S.spacing 0 : ℂ) (expMul (S.spacing 0 : ℂ) A U) c i.1 i.2 z) -
          D1 (S.spacing 0 : ℂ) (expMul (S.spacing 0 : ℂ) A U) c i.1 i.2 x‖ ≤
      2 * (a ^ 2 * gradIncrement U c x z γ) + 64 * τ * m * (S.spacing 0 * d1 x z / a) := by
  have h₀ := S.spacing_pos 0
  have ha' := h₀.trans_le ha
  have h := sq_mul_norm_transport_gradU_expMul_sub_le hU ha hτ hγ hA hc
  have hB := (by positivity : (0 : ℝ) ≤ _).trans (h (0, 0))
  rw [← le_div_iff₀' (by positivity)]
  refine (pi_norm_le_iff_of_nonneg (div_nonneg (by linarith) (sq_nonneg a))).2 fun i ↦
    (le_div_iff₀' (by positivity)).2 ?_
  have e : Ad (U.hol γ) (D1 (S.spacing 0 : ℂ) (expMul (S.spacing 0 : ℂ) A U) c i.1 i.2 z) -
      D1 (S.spacing 0 : ℂ) (expMul (S.spacing 0 : ℂ) A U) c i.1 i.2 x =
      (Ad (U.hol γ) (gradU (S.spacing 0 : ℂ) (expMul (S.spacing 0 : ℂ) A U) c (i.1, i.2) z) -
        gradU (S.spacing 0 : ℂ) (expMul (S.spacing 0 : ℂ) A U) c (i.1, i.2) x) -
      (Ad (U.hol γ) (gradU (S.spacing 0 : ℂ) (expMul (S.spacing 0 : ℂ) A U) c (i.2, i.1) z) -
        gradU (S.spacing 0 : ℂ) (expMul (S.spacing 0 : ℂ) A U) c (i.2, i.1) x) := by
    simp only [D1, gradU, Ad_sub]
    abel
  rw [e]
  refine (mul_le_mul_of_nonneg_left (norm_sub_le _ _) (sq_nonneg a)).trans ?_
  rw [mul_add]
  refine (add_le_add (h (i.1, i.2)) (h (i.2, i.1))).trans ?_
  linarith

/-! ### In the units of a sequence of domains -/

/-- `a₀ d / a(x)` is the distance `d` in units of the bonds, divided by `a(x) = L^{j(x)}`. -/
theorem spacing_mul_div_spacingAt {e : ℕ} {he : e ≤ S.mT} {R : ℕ} (D : DomainSeq S e he R)
    (x : Site S.size) (d : ℝ) :
    S.spacing 0 * d / D.spacingAt x = d / (S.L : ℝ) ^ D.toDomSeq.sc x := by
  have h := S.spacing_div_spacing (D.toDomSeq.sc x) 0
  rw [div_eq_iff (S.spacing_pos 0).ne', Nat.cast_zero, sub_zero, zpow_natCast] at h
  rw [DomainSeq.spacingAt, h, mul_comm, mul_div_mul_right _ _ (S.spacing_pos 0).ne']

/-- **The units of near sites are comparable**: `a(x) ≤ L a(p)` for `|p - x|_∞ ≤ a(x)`, by the
separation `L ≤ RM`. -/
theorem DomainSeq.spacingAt_le_mul_spacingAt {e : ℕ} {he : e ≤ S.mT} {R : ℕ}
    (D : DomainSeq S e he R) (hRM : S.L ≤ R * S.L ^ e) {p : Site S.size}
    (h : dinf p x ≤ S.L ^ D.toDomSeq.sc x) : D.spacingAt x ≤ S.L * D.spacingAt p :=
  (S.spacing_monotone (D.toDomSeq.sc_le_succ_of_dinf_le_pow
    (by rw [D.toDomSeq_RM]; exact_mod_cast hRM) h)).trans_eq (S.spacing_succ _)

namespace LocalisedSetting

variable {e e' : ℕ} {he : e ≤ S.mT} {he' : e' ≤ S.mT} {R R' : ℕ}
  (𝔖 : LocalisedSetting he R he' R') {y y' : Form1 N S.size} {β ν : ℝ}

omit [NeZero N] in
/-- **A bound at the sites near `x` in their units** is one in the unit `a(x)`: if `N(A; p) ≤ τ₀` at
the sites `p` of `X` with `|p - x|₁ ≤ a(x)`, then `N(A; p) ≤ L²τ₀` in the unit `a(x)`. -/
theorem unitNorm_le_of_forall_le (hRM : S.L ≤ R * S.L ^ e) (hx : x ∈ 𝔖.Y) {τ₀ : ℝ}
    (hA : ∀ x' ∈ 𝔖.X, d1 x x' ≤ S.L ^ 𝔖.D.toDomSeq.sc x →
      unitNorm U A (𝔖.D.spacingAt x') x' ≤ τ₀)
    {p : Site S.size} (hp : d1 x p ≤ S.L ^ 𝔖.D.toDomSeq.sc x) :
    unitNorm U A (𝔖.D.spacingAt x) p ≤ (S.L : ℝ) ^ 2 * τ₀ :=
  (unitNorm_le_sq_mul (𝔖.D.spacingAt_pos x).le (𝔖.D.spacingAt_pos p).le
    (by exact_mod_cast S.L_pos) (𝔖.D.spacingAt_le_mul_spacingAt hRM
      (((dinf_comm p x).trans_le (dinf_le_d1 x p)).trans hp))).trans
    (mul_le_mul_of_nonneg_left (hA p (𝔖.mem_X_of_d1_le hx hp) hp) (sq_nonneg _))

omit [NeZero N] in
/-- **The norm of a field at the sites near `x`**: if `N(c; x) ≤ ν` and `[c]_β(x) ≤ ν`, then
`N(c; z) ≤ 5ν` in the unit `a(x)` at the sites `z` with `|z - x|₁ ≤ a(x)`.  The first differences at
these sites are at most `2ν a(x)⁻²`, as `[c]_β(x)` is a supremum over all of them, and the field is
at most `3ν a(x)⁻¹` along a shortest path. -/
theorem unitNorm_le_of_unitHolder_le (hU : IsGField G U) (hβ : 0 ≤ β) (hx : x ∈ 𝔖.Y)
    (h : unitNorm U y (𝔖.D.spacingAt x) x ≤ ν) (hh : 𝔖.unitHolder β U y x ≤ ν)
    (hz : d1 x z ≤ S.L ^ 𝔖.D.toDomSeq.sc x) : unitNorm U y (𝔖.D.spacingAt x) z ≤ 5 * ν := by
  set a := 𝔖.D.spacingAt x with ha
  have ha₀ : 0 < a := 𝔖.D.spacingAt_pos x
  have hν : 0 ≤ ν := unitHolder_nonneg.trans hh
  -- the first differences at the sites near `x`
  have hgrad (p : Site S.size) (hp : d1 x p ≤ S.L ^ 𝔖.D.toDomSeq.sc x) (i : Fin 4 × Fin 4) :
      a ^ 2 * ‖gradU (S.spacing 0 : ℂ) U y i p‖ ≤ 2 * ν := by
    have h₁ := (sq_mul_norm_gradU_le_unitNorm (U := U) (c := y) ha₀.le i).trans h
    rcases eq_or_ne x p with rfl | hne
    · linarith
    obtain ⟨γ, hγ⟩ := exists_shortest x p
    have hq : ((d1 x p : ℝ) / S.L ^ 𝔖.D.toDomSeq.sc x) ^ β ≤ 1 :=
      Real.rpow_le_one (by positivity) (div_le_one_of_le₀ (by exact_mod_cast hp) (by positivity)) hβ
    have h₂ : a ^ 2 * gradIncrement U y x p γ ≤ ν :=
      (gradIncrement_le_unitHolder (𝔖.mem_X_of_d1_le hx hp) hne hp hγ).trans
        ((mul_le_mul hh hq (by positivity) hν).trans_eq (mul_one ν))
    have h₃ : ‖Ad (U.hol γ) (gradU (S.spacing 0 : ℂ) U y i p) - gradU (S.spacing 0 : ℂ) U y i x‖ ≤
        gradIncrement U y x p γ :=
      norm_le_pi_norm (fun i ↦ Ad (U.hol γ) (gradU (S.spacing 0 : ℂ) U y i p) -
        gradU (S.spacing 0 : ℂ) U y i x) i
    have h₄ := norm_le_insert' (Ad (U.hol γ) (gradU (S.spacing 0 : ℂ) U y i p))
      (gradU (S.spacing 0 : ℂ) U y i x)
    rw [G.opNorm_Ad (hU.hol_mem γ)] at h₄
    calc _ ≤ a ^ 2 * (‖gradU (S.spacing 0 : ℂ) U y i x‖ + gradIncrement U y x p γ) := by
          gcongr; exact h₄.trans (by gcongr)
      _ ≤ _ := by rw [mul_add]; linarith
  obtain ⟨γ, hγ⟩ := exists_shortest x z
  refine (unitNorm_le_add ha₀.le (p := 3 * ν) (q := 2 * ν) (by positivity) (by positivity)
    (fun μ ↦ ?_) (hgrad z hz)).trans_eq (by ring)
  -- the field, along a shortest path
  have h₁ := norm_transport_sub_le hU hγ (f := y μ) (δ := S.spacing 0 * (2 * ν / a ^ 2))
    fun p hp κ ↦ by
      rw [norm_Ad_sub_eq]
      exact mul_le_mul_of_nonneg_left ((le_div_iff₀' (by positivity)).2 (hgrad p (hp.trans hz) _))
        (S.spacing_pos 0).le
  have h₂ := norm_le_insert' (Ad (U.hol γ) (y μ z)) (y μ x)
  rw [G.opNorm_Ad (hU.hol_mem γ)] at h₂
  have h₃ : S.spacing 0 * d1 x z / a ≤ 1 := by
    rw [spacing_mul_div_spacingAt]
    exact div_le_one_of_le₀ (by exact_mod_cast hz) (by positivity)
  have h₄ := (mul_norm_le_unitNorm (U := U) (c := y) ha₀.le μ).trans h
  calc _ ≤ a * (‖y μ x‖ + d1 x z * (S.spacing 0 * (2 * ν / a ^ 2))) := by
        gcongr; exact h₂.trans (by gcongr)
    _ = a * ‖y μ x‖ + S.spacing 0 * d1 x z / a * (2 * ν) := by field_simp
    _ ≤ ν + 1 * (2 * ν) := by gcongr
    _ = _ := by ring

/-- **The bounds `eq:entry-bounds` of the curl `K = D_{W₀}(𝔶 - 𝔶')`** (Core `lem:two-moves`), for
the move `W₀ = e^{ia₀𝐒₀}U` of a gauge field `U`, with absolute constants.  At a site `x` of `Y'` let
`N(𝔶; x)`, `N(𝔶'; x)`, `[𝔶]_β(x)` and `[𝔶']_β(x)` be at most `ν`, let `N(𝐒₀; x') ≤ τ₀` at the sites
`x'` of `Y'^∼` with `|x' - x|₁ ≤ a(x)`, and let `32L²τ₀ ≤ 1`.  Then `a(x)²‖K(x)‖ ≤ 6ν`, and

`a(x)²‖Ad_{U(γ)}K(z) - K(x)‖ ≤ 24(|z - x|₁/a(x))^β ν`

for the sites `z` with `|z - x|₁ ≤ a(x)` and the shortest paths `γ` from `x` to `z`; these sites lie
in `Y'^∼`.  The separation of the sequence, `L ≤ RM`, makes the units at them comparable.

*The condition on `𝐒₀`.*  The Core has it at the sites of `Y'` only (`eq:base`, `IsBaseRep`).  But
the paths `γ` lie in `Y'^∼`: a path between two sites of `Y'` may leave `Y'` where two of its cubes
meet in an edge or a corner, and the bound at the sites of `Y'` says nothing on the change of `𝐒₀`
along it.  At the sites of `Y'^∼` it is a part of the Core's `def:chain-base`(iii), for the bases to
which the lemma is applied.

*The condition on `𝔶` and `𝔶'`.*  The Core bounds their norms at all these sites `x'`; the bound at
`x` is enough (`unitNorm_le_of_unitHolder_le`). -/
theorem sq_mul_norm_curl_sub_le (hU : IsGField G U) (hRM : S.L ≤ R * S.L ^ e) (hβ₀ : 0 ≤ β)
    (hβ₁ : β ≤ 1) {τ₀ : ℝ} (hτ₀ : 32 * (S.L : ℝ) ^ 2 * τ₀ ≤ 1) (hx : x ∈ 𝔖.Y)
    (hA : ∀ x' ∈ 𝔖.X, d1 x x' ≤ S.L ^ 𝔖.D.toDomSeq.sc x →
      unitNorm U A (𝔖.D.spacingAt x') x' ≤ τ₀)
    (hy : unitNorm U y (𝔖.D.spacingAt x) x ≤ ν) (hy' : unitNorm U y' (𝔖.D.spacingAt x) x ≤ ν)
    (hh : 𝔖.unitHolder β U y x ≤ ν) (hh' : 𝔖.unitHolder β U y' x ≤ ν) :
    𝔖.D.spacingAt x ^ 2 * ‖fun i : Fin 4 × Fin 4 ↦
        D1 (S.spacing 0 : ℂ) (expMul (S.spacing 0 : ℂ) A U) (y - y') i.1 i.2 x‖ ≤ 6 * ν ∧
    ∀ z, d1 x z ≤ S.L ^ 𝔖.D.toDomSeq.sc x → ∀ γ, IsShortest x z γ →
      𝔖.D.spacingAt x ^ 2 * ‖fun i : Fin 4 × Fin 4 ↦
          Ad (U.hol γ)
            (D1 (S.spacing 0 : ℂ) (expMul (S.spacing 0 : ℂ) A U) (y - y') i.1 i.2 z) -
          D1 (S.spacing 0 : ℂ) (expMul (S.spacing 0 : ℂ) A U) (y - y') i.1 i.2 x‖ ≤
        24 * ((d1 x z : ℝ) / S.L ^ 𝔖.D.toDomSeq.sc x) ^ β * ν := by
  have ha : S.spacing 0 ≤ 𝔖.D.spacingAt x := S.spacing_monotone (Nat.zero_le _)
  have ha₀ := 𝔖.D.spacingAt_pos x
  have hν : 0 ≤ ν := unitHolder_nonneg.trans hh
  -- the norms at the sites near `x`, in the unit at `x`
  have hA' (p : Site S.size) (hp : d1 x p ≤ S.L ^ 𝔖.D.toDomSeq.sc x) :=
    𝔖.unitNorm_le_of_forall_le hRM hx hA hp
  have hsub (p : Site S.size) (hp : d1 x p ≤ S.L ^ 𝔖.D.toDomSeq.sc x) :
      unitNorm U (y - y') (𝔖.D.spacingAt x) p ≤ 10 * ν :=
    (unitNorm_sub_le ha₀.le).trans (by
      linarith [𝔖.unitNorm_le_of_unitHolder_le hU hβ₀ hx hy hh hp,
        𝔖.unitNorm_le_of_unitHolder_le hU hβ₀ hx hy' hh' hp])
  refine ⟨(sq_mul_norm_D1_expMul_le hU ha ((hA' x (by simp [d1_self])).trans (by linarith))
    ((unitNorm_sub_le ha₀.le).trans (add_le_add hy hy'))).trans_eq (by ring), fun z hz γ hγ ↦ ?_⟩
  rcases eq_or_ne x z with rfl | hne
  · obtain rfl : γ = [] := List.eq_nil_of_length_eq_zero (hγ.2.2.trans (d1_self x))
    simp only [Config.hol, List.map_nil, List.prod_nil, Ad_one, sub_self]
    rw [show (fun _ : Fin 4 × Fin 4 ↦ (0 : Mat)) = 0 from rfl, norm_zero, mul_zero]
    positivity
  have h := sq_mul_norm_transport_D1_expMul_sub_le hU ha (τ := (S.L : ℝ) ^ 2 * τ₀)
    (by linarith) hγ (fun p hp ↦ hA' p (hp.trans hz)) fun p hp ↦ hsub p (hp.trans hz)
  rw [spacing_mul_div_spacingAt] at h
  set q : ℝ := (d1 x z : ℝ) / S.L ^ 𝔖.D.toDomSeq.sc x with hq
  have hq₀ : 0 ≤ q := by positivity
  have hqβ : q ≤ q ^ β := Real.self_le_rpow_of_le_one hq₀
    (div_le_one_of_le₀ (by exact_mod_cast hz) (by positivity)) hβ₁
  have hzX := 𝔖.mem_X_of_d1_le hx hz
  have hinc : 𝔖.D.spacingAt x ^ 2 * gradIncrement U (y - y') x z γ ≤ 2 * ν * q ^ β := by
    have h₁ := (gradIncrement_le_unitHolder (β := β) (U := U) (c := y) hzX hne hz hγ).trans
      (mul_le_mul_of_nonneg_right hh (by positivity))
    have h₂ := (gradIncrement_le_unitHolder (β := β) (U := U) (c := y') hzX hne hz hγ).trans
      (mul_le_mul_of_nonneg_right hh' (by positivity))
    have h₃ := mul_le_mul_of_nonneg_left (gradIncrement_sub_le (U := U) (c := y) (c' := y')
      (x := x) (z := z) (γ := γ)) (sq_nonneg (𝔖.D.spacingAt x))
    linarith
  have h₁ : 64 * ((S.L : ℝ) ^ 2 * τ₀) * (10 * ν) * q ≤ 20 * ν * q ^ β := by
    calc _ = 32 * (S.L : ℝ) ^ 2 * τ₀ * (20 * ν * q) := by ring
      _ ≤ 1 * (20 * ν * q ^ β) := by gcongr
      _ = _ := one_mul _
  linarith

end LocalisedSetting

end CoreLean.WilsonLoop
