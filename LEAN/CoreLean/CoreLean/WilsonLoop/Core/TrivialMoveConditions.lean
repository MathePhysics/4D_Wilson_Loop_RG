module

public import CoreLean.WilsonLoop.Core.InteriorEvaluationPairs
public import CoreLean.WilsonLoop.Core.MovedPairConfig
public import CoreLean.WilsonLoop.Core.SpacingRatio

/-!
# The explicit conditions of the moved trivial pairs

The roots of the first form of the sets `𝔈°` of the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`,
the sets before `prop:deep-membership`; `def:evaluation-pairs`(i)) are the pairs
`(e^{ia₀ℋ}, J(e^{ia₀ℋ}))` of the minimisers `U(B) = e^{ia₀ℋ(𝔟_B)}` of `thm:background-field` over
the trivial gauge field: the moves of the trivial pair by a field `ℋ` with values in `𝔤^c`
(`eq:moved-pair` with `ψ' = 0`; `PairOn.trivial_move_eq_ofCurrent`).  The sets ask of them the
explicit conditions (E1)–(E4) of `def:evaluation-pairs`, with the gauge field `1`.  This file
proves these conditions from the size of `ℋ` on the domain: if `a_j|ℋ| ≤ ρ`, `a_j²|∇ℋ| ≤ ρ`
(`IsFieldOfSize`) and `a_j³|D^*Dℋ| ≤ ρ` on `X` (the bounds `eq:background-bounds` of
`thm:background-field`(ii) in the units of `a_j`), with `1536 N ρ ≤ 1`, then the moved trivial
pair satisfies (E1)–(E4) at the scale `j` for all bounds which dominate `10ρ` (the plaquettes),
`2ρ` (the second entry) and `ρ` (the form) on the layers `i ≤ j`.

## Main statements

* `CoreLean.WilsonLoop.spacing_pow_mul_norm_current_expMul_one_le`: `a_j³|J(e^{ia₀ℋ})| ≤ 2ρ` at the
  interior bonds of `X` (`lem:current-expansion`(i) at `𝐔 = 1`).
* `CoreLean.WilsonLoop.hasExplicitConditions_plusBounds_trivial_move`: so with the radii `ρ⁺`, for
  `ρ` small against the radii (`(1 - β)/2 ≤ c⁺_{m,i}`).
* `CoreLean.WilsonLoop.isLayerPairRep_trivial_move`: (E1)–(E4) for the moved trivial pair, with
  the gauge field `1`, the form `ℋ` and the forms `(0, 0, J(e^{ia₀ℋ}))`.

## Implementation notes

* **The second entry** is written `𝐉 = D^*K + Dψ + p` with `K = 0`, `ψ = 0` and `p = J(e^{ia₀ℋ})`,
  the case which `def:evaluation-pairs`(iv) names ("a second entry with
  `a_i³‖𝐉''(b)‖ ≤ ρ_{0,i}/C_J` at every interior bond is the case `K'' = 0`, `ψ'' = 0`").  The
  bound `a_j³|D^*Dℋ| ≤ ρ` of `eq:background-bounds` bounds `p` through `lem:current-expansion`(i).
  The forms `K = ∇ℋ`, `p = 𝐅(1, ℋ)` would ask in addition a Hölder bound of `∇ℋ` (the third line
  of `eq:background-derivative`, integrated along the data), which upstream's charts do not give.
* **One scale.**  The bounds of `ℋ` are taken on all of `X` in the units of the scale `j` of the
  conditions; on a layer `i ≤ j` the units `a_i ≤ a_j` are smaller, so that the bounds hold on
  every layer.  The roots of the first form are formed with sequences whose layers have an index of
  at least `j` at the sites of `X`, where the norms of `eq:background-bounds` give these bounds
  (`Core/ZoneRootConditions.lean`).

## References

* Core `def:evaluation-pairs`, the sets `𝔈°` before `prop:deep-membership`, `eq:moved-pair`,
  `cor:moved-plaquette`, `lem:current-expansion`(i), `eq:background-bounds`,
  `def:local-divergence-form`.
-/

@[expose] public section

open Finset Complex

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

namespace WilsonLoop

/-! ### The current of the moved trivial configuration -/

section Current

variable [NeZero N] {S : Scales} {G : GaugeGroup N} (hG : G.LieInput) {X : Finset (Site S.size)}
  {j : ℕ} {ρ : ℝ} {H : Form1 N S.size}

/-- **The current of the moved trivial configuration** (Core `lem:current-expansion`(i) at
`𝐔 = 1`, `eq:current-remainder`): if the field `ℋ` with values in `𝔤^c` has the size `ρ` at the
scale `j` on `X` (`a_j|ℋ| ≤ ρ`, `a_j²|∇ℋ| ≤ ρ`) and `a_j³|D^*Dℋ(b)| ≤ ρ` at an interior bond `b`
of `X`, with `1536 N ρ ≤ 1`, then `a_j³|J(e^{ia₀ℋ})(b)| ≤ 2ρ`: the linear part `D^*Dℋ` is at most
`ρ` and the remainder `𝐅(1, ℋ)` at most `512N(2ρ² + ρ³) ≤ ρ`. -/
theorem spacing_pow_mul_norm_current_expMul_one_le (hH : ∀ μ x, H μ x ∈ G.lieC)
    (hρ : 1536 * N * ρ ≤ 1) (hHX : IsFieldOfSize S 1 X j ρ H) {b : Fin 4 × Site S.size}
    (hb : b ∈ innerBondsIn X)
    (hDD : S.spacing j ^ 3 * ‖Ds2 (S.spacing 0 : ℂ) 1 (D1 (S.spacing 0 : ℂ) 1 H) b.1 b.2‖ ≤ ρ) :
    S.spacing j ^ 3 * ‖current (S.spacing 0 : ℂ) hG (expMul (S.spacing 0 : ℂ) H 1) b.1 b.2‖ ≤
      2 * ρ := by
  have hj := S.spacing_pos j
  have hρ₀ : 0 ≤ ρ := (by positivity : (0 : ℝ) ≤ S.spacing j ^ 3 * _).trans hDD
  have hN : (1 : ℝ) ≤ N := by exact_mod_cast NeZero.one_le (n := N)
  have ha : ‖(S.spacing 0 : ℂ)‖ = S.spacing 0 := by
    rw [Complex.norm_real, Real.norm_of_nonneg (S.spacing_pos 0).le]
  have hε : ρ ≤ 1 / (48 * Real.sqrt N) := by
    have hs : 0 < Real.sqrt N := Real.sqrt_pos.2 (by linarith)
    rw [le_div_iff₀ (by positivity)]
    nlinarith [Real.sqrt_le_self_iff.2 (Or.inr hN)]
  have hr := pow_mul_norm_currentRemainder_one_le_of_mul_le_on (S.spacing 0 : ℂ) hG
    (Complex.ofReal_ne_zero.2 (S.spacing_pos 0).ne') hH
    (ha.trans_le (S.spacing_monotone j.zero_le)) hHX.A_le
    (fun y ν μ hp ↦ hHX.grad_le y ν μ hp) hε hb
  have e := congrFun (congrFun (current_expMul (S.spacing 0 : ℂ) hG 1 H) b.1) b.2
  rw [current_one, zero_add, Pi.add_apply, Pi.add_apply] at e
  rw [e]
  -- `ρ + 512N(2ρ² + ρ³) ≤ ρ + 1536Nρ² ≤ 2ρ`
  have hρ₁ : ρ ≤ 1 := by nlinarith
  have hcube : ρ ^ 3 ≤ ρ ^ 2 := pow_le_pow_of_le_one hρ₀ hρ₁ (by norm_num)
  have hrem : 512 * N * (2 * ρ ^ 2 + ρ ^ 3) ≤ ρ := by
    have h3 : 512 * N * (2 * ρ ^ 2 + ρ ^ 3) ≤ (1536 * N * ρ) * ρ := by
      have : (0 : ℝ) ≤ 512 * N := by positivity
      nlinarith
    exact h3.trans (by nlinarith)
  calc S.spacing j ^ 3 * ‖Ds2 (S.spacing 0 : ℂ) 1 (D1 (S.spacing 0 : ℂ) 1 H) b.1 b.2 +
        currentRemainder (S.spacing 0 : ℂ) hG 1 H b.1 b.2‖
      ≤ S.spacing j ^ 3 * ‖Ds2 (S.spacing 0 : ℂ) 1 (D1 (S.spacing 0 : ℂ) 1 H) b.1 b.2‖ +
          S.spacing j ^ 3 * ‖currentRemainder (S.spacing 0 : ℂ) hG 1 H b.1 b.2‖ := by
        rw [← mul_add]
        exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (by positivity)
    _ ≤ 2 * ρ := by linarith

end Current

/-! ### The explicit conditions -/

section Explicit

variable [NeZero N] {C : CubeSystem} {G : GaugeGroup N} {βd Br : ℝ}
  {Ω : ℕ → Finset (Site C.size)} {j : ℕ} {X : Finset (Site C.size)} {bd : LayerBounds} {ρ : ℝ}
  {H : Form1 N C.size}

/-- **The moved trivial pair satisfies the explicit conditions** (E1)–(E4) of Core
`def:evaluation-pairs` (the roots of the first form of the sets `𝔈°`, `def:evaluation-pairs`(i)
over the trivial gauge field): if the field `ℋ` with values in `𝔤^c` has the size `0 ≤ ρ` at the
scale `j` on `X`, `a_j³|D^*Dℋ| ≤ ρ` at the interior bonds of `X` and `1536 N ρ ≤ 1`, then the
move `(e^{ia₀ℋ}, J(e^{ia₀ℋ}))` of the trivial pair satisfies the conditions on the layers for the
bounds `bd` which dominate `10ρ` (the plaquettes), `2ρ` (the second entry) and `ρ` (the form) on
the layers `i ≤ j`, with the gauge field `1`, the form `A' = ℋ` and the forms
`(K, ψ, p) = (0, 0, J(e^{ia₀ℋ}))` (`SecondEntryForms.ofP`), through `isLayerPairRep_one`:

* (E1) the plaquettes of `1` vanish, those of `e^{ia₀ℋ}` are at most `10ρ(a₀/a_j)²`
  (`cor:moved-plaquette`, `IsPairSpaceConfigRep.hs_plaq_move_sub_one_le`);
* (E2) the gauges of `1` on the cubes are trivial (`HasGaugeOn.one`);
* (E3) `a_i|ℋ| ≤ a_j|ℋ| ≤ ρ` and `a_i²|∇ℋ| ≤ ρ`;
* (E4) `a_i³|J(e^{ia₀ℋ})| ≤ 2ρ` (`spacing_pow_mul_norm_current_expMul_one_le`). -/
theorem isLayerPairRep_trivial_move (hG : G.LieInput) (hBr : 0 ≤ Br) (hH : ∀ μ x, H μ x ∈ G.lieC)
    (hρ₀ : 0 ≤ ρ) (hρ : 1536 * N * ρ ≤ 1) (hHX : IsFieldOfSize C.toScales 1 X j ρ H)
    (hDD : ∀ b ∈ innerBondsIn X,
      C.spacing j ^ 3 * ‖Ds2 (C.spacing 0 : ℂ) 1 (D1 (C.spacing 0 : ℂ) 1 H) b.1 b.2‖ ≤ ρ)
    (hb : ∀ i ≤ j, 10 * ρ ≤ bd.plaq i ∧ 2 * ρ ≤ bd.size i ∧ 0 ≤ bd.box i ∧ ρ ≤ bd.form i) :
    IsLayerPairRep C G βd Br Ω j bd ((PairOn.trivial : PairOn N X).move (C.spacing 0) hG H 0) 1 H
      (SecondEntryForms.ofP (current (C.spacing 0) hG (expMul (C.spacing 0) H 1))) := by
  have hJ := PairOn.trivial_move_eq_ofCurrent (X := X) (a := (C.spacing 0 : ℂ)) (hG := hG) H
  have hEc : ∀ μ x, expMul (C.spacing 0 : ℂ) H 1 μ x ∈ G.complexified :=
    expMul_mem (a := (C.spacing 0 : ℂ)) hG (fun _ _ ↦ G.complexified.one_mem) hH
  have hcur : ∀ μ x, current (C.spacing 0 : ℂ) hG (expMul (C.spacing 0 : ℂ) H 1) μ x ∈ G.lieC :=
    current_mem _ hG hEc
  -- the units of the layers `i ≤ j` are at most those of the scale `j`
  have hsp : ∀ i ≤ j, C.spacing i ≤ C.spacing j := fun i hi ↦ C.spacing_monotone hi
  have hsq : ∀ i ≤ j, (C.spacing 0 / C.spacing j) ^ 2 ≤ (C.spacing 0 / C.spacing i) ^ 2 :=
    fun _ hi ↦ C.antitone_spacing_div_sq hi
  have hN : (1 : ℝ) ≤ N := by exact_mod_cast NeZero.one_le (n := N)
  have hρ512 : ρ ≤ 1 / 512 := by nlinarith
  have hHX' : IsFieldOfSize C.toScales ((1 : SupportField G X).extend 1).toConfig X j ρ H := by
    rw [SupportField.toConfig_extend_one_one]; exact hHX
  refine isLayerPairRep_one hBr
    (fun i hi ↦ ⟨by linarith [(hb i hi).1], by linarith [(hb i hi).2.1], (hb i hi).2.2.1,
      by linarith [(hb i hi).2.2.2]⟩)
    (fun b ↦ by rw [PairOn.move_U]; simp)
    (SecondEntryForms.isFormOf_ofP (fun b _ ↦ hcur b.1 b.2) fun b hb ↦ by rw [hJ]; rfl)
    (fun b ↦ by rw [hJ]; exact hcur b.1.1 b.1.2)
    (fun m hm x μ ν hμν hpX _ ↦ ?_)
    (fun m hm ↦ SecondEntryForms.isOfSizeOn_ofP (by linarith [(hb m hm).2.1]) fun b hb' _ ↦ ?_)
    (fun b _ ↦ hH b.1 b.2)
    (fun m hm b hbX _ ↦ ((mul_le_mul_of_nonneg_right (hsp m hm) (norm_nonneg _)).trans
      (hHX.A_le b hbX)).trans (hb m hm).2.2.2)
    (fun m hm x _ μ ν hpX ↦ ((mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (C.spacing_pos m).le (hsp m hm) 2) (norm_nonneg _)).trans
        (hHX.grad_le x μ ν hpX)).trans (hb m hm).2.2.2)
  · -- (E1): `cor:moved-plaquette` at the trivial pair, in the units of the scale `j`
    have h := (isPairSpaceConfigRep_trivial (C := C) (G := G) (j := j) (X := X) hBr le_rfl
      le_rfl).hs_plaq_move_sub_one_le le_rfl (by simp) (by simp) hρ₀ hρ512 hHX' hG
      (ψ := 0) hμν hpX
    rw [zero_add] at h
    exact h.trans (mul_le_mul (hb m hm).1 (hsq m hm) (sq_nonneg _) (by linarith [(hb m hm).1]))
  · -- (E4): `lem:current-expansion`(i)
    exact ((mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (C.spacing_pos m).le (hsp m hm) 3)
      (norm_nonneg _)).trans (spacing_pow_mul_norm_current_expMul_one_le hG hH hρ hHX hb'
        (hDD b hb'))).trans (hb m hm).2.1

/-- **A moved trivial pair whose field is small against the radii satisfies the explicit
conditions with the radii `ρ⁺`** (Core `def:evaluation-pairs`, `eq:layer-factor-plus`): if the
field `ℋ` with values in `𝔤^c` has the size `0 ≤ ρ` at the scale `m` on `X`, with
`a_m³|D^*Dℋ| ≤ ρ` at the interior bonds and `1536 N ρ ≤ 1`, and `20 C_J ρ ≤ (1 - β)ρ_{0,i}`,
`2ρ ≤ (1 - β)ρ_{1,i}` for `i ≤ m`, then `(e^{ia₀ℋ}, J(e^{ia₀ℋ}))` satisfies (E1)–(E4) with the
radii `ρ⁺` and the gauge field `1`; the factors `c⁺_{m,i} ≥ (1 - β)/2` absorb the constants of
`isLayerPairRep_trivial_move`. -/
theorem hasExplicitConditions_plusBounds_trivial_move {P : PairSpaceParams N C G} {m : ℕ}
    (Ω : ℕ → Finset (Site C.size))
    (R : EvaluationRadii) {ρ : ℝ} {H : Form1 N C.size} (hH : ∀ μ x, H μ x ∈ G.lieC)
    (hρ₀ : 0 ≤ ρ) (hρ : 1536 * N * ρ ≤ 1) (hHX : IsFieldOfSize C.toScales 1 X m ρ H)
    (hDD : ∀ b ∈ innerBondsIn X,
      C.spacing m ^ 3 * ‖Ds2 (C.spacing 0 : ℂ) 1 (D1 (C.spacing 0 : ℂ) 1 H) b.1 b.2‖ ≤ ρ)
    (hR : ∀ i ≤ m, 20 * R.CJ * ρ ≤ (1 - P.β) * R.ρ₀ i ∧ 2 * ρ ≤ (1 - P.β) * R.ρ₁ i) :
    HasExplicitConditions P Ω (R.plusBounds P.β m) m
      ((PairOn.trivial : PairOn N X).move (C.spacing 0) P.setting.hG H 0) 1 := by
  refine ⟨H, _, isLayerPairRep_trivial_move P.setting.hG P.Br_nonneg hH hρ₀ hρ hHX hDD
    fun i hi ↦ ?_⟩
  have hc := half_mul_one_sub_le_layerFactorPlus P.β_pos.le P.β_lt_one.le R.half_le_θ
    R.θ_lt_one.le m i
  have h₀ := R.ρ₀_pos i
  have h₁ := R.ρ₁_pos i
  have hCJ := R.one_le_CJ
  obtain ⟨hR₀, hR₁⟩ := hR i hi
  have hβ := P.β_lt_one
  have hc₀ : (1 - P.β) / 2 * R.ρ₀ i ≤ layerFactorPlus R.θ P.β m i * R.ρ₀ i :=
    mul_le_mul_of_nonneg_right hc h₀.le
  have hc₁ : (1 - P.β) / 2 * R.ρ₁ i ≤ layerFactorPlus R.θ P.β m i * R.ρ₁ i :=
    mul_le_mul_of_nonneg_right hc h₁.le
  have hCJρ : ρ ≤ R.CJ * ρ := le_mul_of_one_le_left hρ₀ hCJ
  refine ⟨by simp only [EvaluationRadii.plusBounds, LayerBounds.explicit]; linarith,
    ?_, by simp only [EvaluationRadii.plusBounds, LayerBounds.explicit]; positivity,
    by simp only [EvaluationRadii.plusBounds, LayerBounds.explicit]; linarith⟩
  simp only [EvaluationRadii.plusBounds, LayerBounds.explicit]
  rw [le_div_iff₀ (zero_lt_one.trans_le hCJ)]
  nlinarith

end Explicit

end WilsonLoop

end CoreLean
