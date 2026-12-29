module

public import CoreLean.WilsonLoop.Core.CurrentMoveForms

/-!
# A move of a base over its reference field — `lem:first-frame-admissible`(i), (ii)

Let `W₀ = e^{ia₀𝐒₀}U` be a base with the constant `τ₀` over a reference field `U` with the constant
`t`, in a setting `{Ω_i}`, `Y'` (`LocalisedSetting`), and `𝔶` a `1`-form with values in `𝔤^c`.  The
frame of the first configuration of the chain is the move `W = e^{ia₀𝔶}W₀` for `𝔶 = 𝔶₃`, and the
argument `𝐔` is that for `𝔶 = 𝔄`.  This file proves the two properties of such a move which the
Core's lemma on admissible pairs needs:

* `W = e^{ia₀A'}U` with `A' = a₀⁻¹Ψ(a₀𝔶, a₀𝐒₀)` (`movedForm`), and
  `N(A'; x) ≤ 5 (s + τ₀)` if `N(𝔶; x) ≤ s` and `s + τ₀ ≤ 1/16`
  (`IsBaseRep.movedForm_isMove`); the Core has the constant `16`;
* if `J(W₀)` has forms `K₀`, `ψ₀`, `p₀` over `U`, with five numbers of at most `γ₀`, then
  `J(W)` has forms with numbers of at most `γ₀ + C₂₆ν` (`IsBaseRep.isFormOf_add_ofMove`,
  `IsBaseRep.isOfUnitSizeOn_add_ofMove`).

## References

* Core `lem:first-frame-admissible`, `lem:two-moves`, `lem:product`, `eq:base`,
  `eq:argument-admissible`.
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks Transports LatticePaths LatticeKappa

variable {N : ℕ} [NeZero N] {S : Scales} {e e' : ℕ} {he : e ≤ S.mT} {he' : e' ≤ S.mT} {R R' : ℕ}
  {𝔖 : LocalisedSetting he R he' R'} {G : GaugeGroup N} {hG : G.LieInput}
  {V : SupportField G 𝔖.X} {W : Config N S.size} {A y : Form1 N S.size}
  {β βd t τ₀ ν s γ₀ : ℝ} {F₀ : SecondEntryForms N S.size} {X : Finset (Site S.size)}

namespace IsBaseRep

/-! ### The form over the reference field -/

omit [NeZero N] in
/-- **A move of a base is a move of its reference field** (Core `lem:first-frame-admissible`(ii),
`A' = a₀⁻¹Ψ(a₀𝔶, a₀𝐒₀)`): `e^{ia₀𝔶}W₀ = e^{ia₀A'}U` on the bonds which begin at a site `x` of `Y'`
with `N(𝔶; x), N(𝐒₀; x) ≤ 1/16`, and the values of `A'` there are in `𝔤^c` for `𝔶` in `𝔤^c`. -/
theorem expMul_eq_expMul_movedForm (h : IsBaseRep 𝔖 hG βd τ₀ (V.extend 1).toConfig A W)
    {x : Site S.size} (hx : x ∈ 𝔖.Y) (hτ : τ₀ ≤ 1 / 16)
    (hy : unitNorm (V.extend 1).toConfig y (𝔖.D.spacingAt x) x ≤ 1 / 16) (μ : Fin 4) :
    expMul (S.spacing 0 : ℂ) y W μ x =
        expMul (S.spacing 0 : ℂ) (movedForm (S.spacing 0) y A) (V.extend 1).toConfig μ x ∧
      (y μ x ∈ G.lieC → movedForm (S.spacing 0) y A μ x ∈ G.lieC) := by
  have h₀ := S.spacing_pos 0
  have hb : (μ, x) ∈ bondsIn 𝔖.X := mem_bondsIn.2 ⟨𝔖.Y_subset_X hx, 𝔖.add_unit_mem_X hx μ⟩
  have small {c : Form1 N S.size}
      (hc : unitNorm (V.extend 1).toConfig c (𝔖.D.spacingAt x) x ≤ 1 / 16) :
      S.spacing 0 * ‖c μ x‖ < 1 / 4 := by
    refine (mul_le_mul_of_nonneg_right (S.spacing_monotone (Nat.zero_le _))
      (norm_nonneg _)).trans_lt (((mul_norm_le_unitNorm (𝔖.D.spacingAt_pos x).le μ).trans
        hc).trans_lt (by norm_num))
  have s₁ := small hy
  have s₂ := small ((h.unitNorm_le x hx).trans hτ)
  have nsm (M : Matrix (Fin N) (Fin N) ℂ) :
      ‖(S.spacing 0 : ℂ) • M‖ = S.spacing 0 * ‖M‖ := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg h₀.le]
  refine ⟨?_, fun hyG ↦ ?_⟩
  · rw [expMul, h.eq _ hb, expMul, expMul, movedForm_apply, expU_inv_smul_psi h₀ s₁ s₂, mul_assoc]
  · exact (G.lieCSubmodule hG).smul_mem _ (psi_mem_lieC hG
      ((G.lieCSubmodule hG).smul_mem _ hyG) ((G.lieCSubmodule hG).smul_mem _ (h.form_mem _ hb))
        ((nsm _).trans_lt s₁) ((nsm _).trans_lt s₂))

omit [NeZero N] in
/-- **The size of the form of a move of a base** (Core `lem:first-frame-admissible`(ii)):
`N(A'; x) ≤ 5 (s + τ₀)` at the sites `x` of `Y'` with `N(𝔶; x) ≤ s`, if `s + τ₀ ≤ 1/16`.  The Core
has the constant `16`; the constant `5 = 1 + 64/16` comes from `C_Ψ = 64` and the bound `1/16`. -/
theorem unitNorm_movedForm_le_five_mul
    (h : IsBaseRep 𝔖 hG βd τ₀ (V.extend 1).toConfig A W)
    {x : Site S.size} (hx : x ∈ 𝔖.Y) (hs : s + τ₀ ≤ 1 / 16)
    (hy : unitNorm (V.extend 1).toConfig y (𝔖.D.spacingAt x) x ≤ s) :
    unitNorm (V.extend 1).toConfig (movedForm (S.spacing 0) y A) (𝔖.D.spacingAt x) x ≤
      5 * (s + τ₀) := by
  have ha := (𝔖.D.spacingAt_pos x).le
  have hA := h.unitNorm_le x hx
  have n₁ := unitNorm_nonneg (U := (V.extend 1).toConfig) (c := y) (x := x) ha
  have n₂ := unitNorm_nonneg (U := (V.extend 1).toConfig) (c := A) (x := x) ha
  refine (unitNorm_movedForm_le_one_add_mul (s := 1 / 16) (a := 𝔖.D.spacingAt x)
    (V.extend 1).isGField_toConfig (S.spacing_monotone (Nat.zero_le _)) (by norm_num) (by linarith)
      (by linarith)).trans ?_
  linarith

omit [NeZero N] in
/-- **A move of a base over its reference field** (Core `lem:first-frame-admissible`(ii)): let `𝔶`
have its values in `𝔤^c`, and `N(𝔶; x) ≤ s` at the sites `x` of `Y'`, with `s + τ₀ ≤ 1/16`.  Then
at these sites `e^{ia₀𝔶}W₀ = e^{ia₀A'}U`, with `A' = a₀⁻¹Ψ(a₀𝔶, a₀𝐒₀)` in `𝔤^c` and
`N(A'; x) ≤ 5 (s + τ₀)`. -/
theorem movedForm_isMove (h : IsBaseRep 𝔖 hG βd τ₀ (V.extend 1).toConfig A W) (hs : s + τ₀ ≤ 1 / 16)
    (hyc : ∀ b ∈ bondsIn 𝔖.X, y b.1 b.2 ∈ G.lieC)
    (hy : ∀ x ∈ 𝔖.Y, unitNorm (V.extend 1).toConfig y (𝔖.D.spacingAt x) x ≤ s) {x : Site S.size}
    (hx : x ∈ 𝔖.Y) :
    (∀ μ, expMul (S.spacing 0 : ℂ) y W μ x =
      expMul (S.spacing 0 : ℂ) (movedForm (S.spacing 0) y A) (V.extend 1).toConfig μ x) ∧
    (∀ μ, movedForm (S.spacing 0) y A μ x ∈ G.lieC) ∧
    unitNorm (V.extend 1).toConfig (movedForm (S.spacing 0) y A) (𝔖.D.spacingAt x) x ≤
      5 * (s + τ₀) := by
  have hτ₀ : 0 ≤ τ₀ := (unitNorm_nonneg (𝔖.D.spacingAt_pos x).le).trans (h.unitNorm_le x hx)
  have hs₀ : 0 ≤ s := (unitNorm_nonneg (𝔖.D.spacingAt_pos x).le).trans (hy x hx)
  have key (μ : Fin 4) := h.expMul_eq_expMul_movedForm hx (by linarith)
    ((hy x hx).trans (by linarith)) μ
  exact ⟨fun μ ↦ (key μ).1, fun μ ↦ (key μ).2 (hyc (μ, x)
    (mem_bondsIn.2 ⟨𝔖.Y_subset_X hx, 𝔖.add_unit_mem_X hx μ⟩)),
      h.unitNorm_movedForm_le_five_mul hx hs (hy x hx)⟩

/-! ### The second entry -/

/-- **The current of a move of a base in divergence form** (Core `lem:first-frame-admissible`(i),
`eq:entry-size`): on a set `X ⊆ Y'`, on whose bonds `𝔶` is in `𝔤^c`, the forms `K₀`, `ψ₀`, `p₀` of
`J(W₀)` over `U` give the forms `K₀ + D_{W₀}𝔶`, `ψ₀`, `p₀ + p` of `J(e^{ia₀𝔶}W₀)`. -/
theorem isFormOf_add_ofMove (h : IsBaseRep 𝔖 hG βd τ₀ (V.extend 1).toConfig A W)
    (hGc : G.carrier ≤ G.complexified) (hX : X ⊆ 𝔖.X) (hy : ∀ b ∈ bondsIn X, y b.1 b.2 ∈ G.lieC)
    (hF₀ : F₀.IsFormOf G (S.spacing 0 : ℂ) (V.extend 1).toConfig X
      fun b ↦ current (S.spacing 0 : ℂ) hG W b.1.1 b.1.2) :
    (F₀ + .ofMove (S.spacing 0 : ℂ) hG (V.extend 1).toConfig W y).IsFormOf G (S.spacing 0 : ℂ)
      (V.extend 1).toConfig X
        fun b ↦ current (S.spacing 0 : ℂ) hG (expMul (S.spacing 0 : ℂ) y W) b.1.1 b.1.2 := by
  have hV (b : Fin 4 × Site S.size) : (V.extend 1).toConfig b.1 b.2 ∈ G.complexified :=
    hGc ((V.extend 1).isGField_toConfig b.1 b.2)
  have h' := hF₀.add hG (SecondEntryForms.isFormOf_ofMove (S.spacing 0 : ℂ) hG
    (U := (V.extend 1).toConfig) (W := W) (y := y) (fun b _ ↦ hV b) (fun b hb ↦ ?_) hy)
  · convert h' using 1
    ext1 b
    exact (add_sub_cancel _ _).symm
  · rw [h.eq b (bondsIn_mono hX hb)]
    exact G.complexified.mul_mem (expU_I_mul_smul_mem_complexified hG _
      (h.form_mem b (bondsIn_mono hX hb))) (hV b)

/-- **The five numbers of the current of a move of a base** (Core
`lem:first-frame-admissible`(i)): on a set `X` such that the sites within the unit `a(x)` of every
site `x` of `X` lie in `Y'`, the numbers of the forms of `isFormOf_add_ofMove`, formed at each site
with its unit, are at most `γ₀ + C₂₆ν`, with `C₂₆ = 5125N`, if those of `J(W₀)` are at most `γ₀`,
`N(𝔶; x) ≤ ν` and `[𝔶]_β(x) ≤ ν` at the sites of `X`, and `t + τ₀ + ν ≤ c₂₆ = (512L²√N)⁻¹`. -/
theorem isOfUnitSizeOn_add_ofMove (h : IsBaseRep 𝔖 hG βd τ₀ (V.extend 1).toConfig A W)
    (hGc : G.carrier ≤ G.complexified) (hRM : S.L ≤ R * S.L ^ e) (ht : 0 ≤ t)
    (hV : V ∈ regularFields 𝔖.D 𝔖.X hG t) (hβ₀ : 0 ≤ β) (hβ₁ : β ≤ 1)
    (hsmall : 512 * (S.L : ℝ) ^ 2 * Real.sqrt N * (t + τ₀ + ν) ≤ 1)
    (hX : ∀ x ∈ X, ∀ x', d1 x x' ≤ S.L ^ 𝔖.D.toDomSeq.sc x → x' ∈ 𝔖.Y)
    (hy : ∀ x ∈ X, unitNorm (V.extend 1).toConfig y (𝔖.D.spacingAt x) x ≤ ν)
    (hh : ∀ x ∈ X, 𝔖.unitHolder β (V.extend 1).toConfig y x ≤ ν)
    (hyc : ∀ b ∈ bondsIn X, y b.1 b.2 ∈ G.lieC)
    (hs₀ : F₀.IsOfUnitSizeOn 𝔖.D (V.extend 1).toConfig X β γ₀) :
    (F₀ + .ofMove (S.spacing 0 : ℂ) hG (V.extend 1).toConfig W y).IsOfUnitSizeOn 𝔖.D
      (V.extend 1).toConfig X β (γ₀ + 5125 * N * ν) :=
  hs₀.add (𝔖.isOfUnitSizeOn_ofMove hGc hRM ht hV h.eq h.form_mem hβ₀ hβ₁ hsmall
    (fun x hx ↦ hX x hx x (by simp [d1_self]))
    (fun x hx x' _ hd ↦ h.unitNorm_le x' (hX x hx x' hd)) hy hh hyc)

end IsBaseRep

end CoreLean.WilsonLoop
