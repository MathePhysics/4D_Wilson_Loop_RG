module

public import CoreLean.WilsonLoop.Core.SplitPotential
public import CoreLean.WilsonLoop.Core.StepSystems

@[expose] public section

/-!
# The parts of a boundary term at the background

Core, the proof of `thm:step-density`: the new boundary term has the value of the exponent of the step at the arguments `((U, J(U)), 1, h)` of the background `U`, the
rotation `1`, and the boundary field `h`.

* `RepArgs.ofBackground`: the representative `(U, 0, 0, 0, J(U))` of these arguments, with the rotation `1`; `RepArgs.represents_ofBackground`.
* `RepArgs.quad_ofBackground`: its quadruple is `(U, 0, 0, J(U))`.
* `HasSystemValues.at_background`: the value of a part at the background is that of its system at this representative.
* `RepArgs.outerAt_ofBackground`, `RepArgs.deltaAt_ofBackground`: the outer field is `Ψ_{n+1}(A'; h)`, and the field `δ` its difference from `A'`.
-/

open Finset

open scoped Matrix Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean.WilsonLoop

open AverageHolo Lattices GaugeGroup GaugeGroup.LieSpace

section General

variable {N n j : ℕ} [NeZero N] [NeZero n] {G : GaugeGroup N} {Y W : Finset (Site n)} {P : Type*}

variable (hG : G.LieInput) (a : ℂ) (U : Config N n) (h : Fin j → Form1 N n)

/-- **The representative `(U, 0, 0, 0, J(U))` of the background**, with the rotation `1` and the boundary field `h`. -/
def RepArgs.ofBackground : RepArgs N n j where
  U := U
  A := 0
  K := 0
  ψ := 0
  p := _root_.CoreLean.current a hG U
  r := 1
  h := h

variable {hG a U h}

theorem RepArgs.config_ofBackground : (RepArgs.ofBackground hG a U h).config a = U := by
  show moveC U (a • (0 : Form1 N n)) = U
  rw [smul_zero]
  exact AverageHolo.moveC_zero U

theorem RepArgs.current_ofBackground : (RepArgs.ofBackground hG a U h).current a = _root_.CoreLean.current a hG U := by
  show Ds2 a U (0 : Form2 N n) + D0 a U (0 : Form0 N n) + _root_.CoreLean.current a hG U = _
  rw [WalkFamilies.Ds2_zero, WalkFamilies.D0_zero, zero_add, zero_add]

section Mem

variable (hU : ∀ μ z, U μ z ∈ G.carrier) (hle : G.carrier ≤ G.complexified)
include hU

theorem RepArgs.isBase_ofBackground : (RepArgs.ofBackground hG a U h).IsBase G where
  U_mem := hU
  K_mem _ _ _ := (G.lieCSubmodule hG).zero_mem
  ψ_mem _ := (G.lieCSubmodule hG).zero_mem
  skew _ _ _ := neg_zero.symm
  r_mem _ := G.complexified.one_mem

include hle

theorem RepArgs.represents_ofBackground : (RepArgs.ofBackground hG a U h).Represents G a W ((PairOn.ofCurrent a hG Y U, 1, h) : BdArgs N n j Y) where
  U_mem := hU
  A_mem _ _ := (G.lieCSubmodule hG).zero_mem
  K_mem _ _ _ := (G.lieCSubmodule hG).zero_mem
  ψ_mem _ := (G.lieCSubmodule hG).zero_mem
  p_mem μ z := current_mem_lieC a hG (fun μ z => hle (hU μ z)) μ z
  skew _ _ _ := neg_zero.symm
  small b _ := by
    show ‖a • (0 : Matrix (Fin N) (Fin N) ℂ)‖ < _
    rw [smul_zero, norm_zero]
    norm_num
  eq_U b _ := (congrFun (congrFun RepArgs.config_ofBackground b.1.1) b.1.2).symm
  eq_J b _ _ := (congrFun (congrFun RepArgs.current_ofBackground b.1.1) b.1.2).symm
  eq_r := rfl
  eq_h := rfl

/-- **The value of a part at the background** is that of its system at the parameters of the representative `(U, 0, 0, 0, J(U))`. -/
theorem HasSystemValues.at_background {𝒮 : ScaleForms N n → P → RepArgs N n j → Set (RepCoords hG n j) → Prop}
    {e : ∀ F p x₀ O, 𝒮 F p x₀ O → RepCoords hG n j → ℂ} (hv : HasSystemValues G Y W 𝒮 a e) (hh : ∀ i μ z, h i μ z ∈ G.lieC) {F : ScaleForms N n} {p : P}
    {O : Set (RepCoords hG n j)} (hS : 𝒮 F p (RepArgs.ofBackground hG a U h) O) (hO : IsOpen O) (hz : (RepArgs.ofBackground hG a U h).coords hG ∈ O) :
    (RepArgs.ofBackground hG a U h).ofCoords ((RepArgs.ofBackground hG a U h).coords hG) = RepArgs.ofBackground hG a U h ∧
      sysPart G Y W 𝒮 a e F p ((PairOn.ofCurrent a hG Y U, 1, h) : BdArgs N n j Y) =
        e F p (RepArgs.ofBackground hG a U h) O hS ((RepArgs.ofBackground hG a U h).coords hG) := by
  have h0 : (RepArgs.ofBackground hG a U h).ofCoords ((RepArgs.ofBackground hG a U h).coords hG) = RepArgs.ofBackground hG a U h :=
    RepArgs.ofCoords_coords (fun _ _ => (G.lieCSubmodule hG).zero_mem) (fun μ z => current_mem_lieC a hG (fun μ z => hle (hU μ z)) μ z) hh
  refine ⟨h0, hv F p _ O hS hO (RepArgs.isBase_ofBackground hU) _ hz (fun y => ?_) _ ?_⟩
  · show ‖(0 : Matrix (Fin N) (Fin N) ℂ)‖ < _
    rw [norm_zero]
    norm_num
  · rw [h0]
    exact RepArgs.represents_ofBackground hU hle

end Mem

section Outer

variable {β : Type*} {g ϑ : ℝ} {Sb Tb : Set β} {i : Fin j} {F : ScaleForms N n} {b : β} {c : Fin 4 × Site n}

theorem RepArgs.field_ofBackground : (RepArgs.ofBackground hG a U h).field i c = h i c.1 c.2 := by
  show Ad ((1 : Site n → (Matrix (Fin N) (Fin N) ℂ)ˣ) c.2)⁻¹ (h i c.1 c.2) = _
  rw [Pi.one_apply, _root_.inv_one, Ad_one]

/-- **The outer field at the background**: `Ψ_{n+1}(A'; h)` at a bond at which `A'` and `h` are the values of functions with values in `𝔤`. -/
theorem RepArgs.outerAt_ofBackground {H : β → LieSpace hG} {X : LieSpace hG} (hF : F (i + 1) c.1 c.2 = val X) (hH : h i c.1 c.2 = val (H b)) (hg : 0 < g)
    (hX : g * ‖val X‖ < 1 / 64) (hHs : ‖val (H b)‖ < 1 / 32) :
    (RepArgs.ofBackground hG a U h).outerAt hG g ϑ Sb Tb i F b c = val (boundaryBondMap g ϑ Sb Tb H b X) := by
  unfold RepArgs.outerAt
  rw [RepArgs.field_ofBackground, hF, hH, lieOf_val, complexChange_val hg hX H hHs]
  exact Ad_one _

theorem RepArgs.deltaAt_ofBackground {H : β → LieSpace hG} {X : LieSpace hG} (hF : F (i + 1) c.1 c.2 = val X) (hH : h i c.1 c.2 = val (H b)) (hg : 0 < g)
    (hX : g * ‖val X‖ < 1 / 64) (hHs : ‖val (H b)‖ < 1 / 32) :
    (RepArgs.ofBackground hG a U h).deltaAt hG g ϑ Sb Tb i F b c = val (boundaryBondMap g ϑ Sb Tb H b X) - val X := by
  unfold RepArgs.deltaAt
  rw [RepArgs.outerAt_ofBackground hF hH hg hX hHs, hF]
  exact congrArg (val (boundaryBondMap g ϑ Sb Tb H b X) - ·) (Ad_one _)

end Outer

end General

section Quadruple

variable {N j : ℕ} [NeZero N] {G : GaugeGroup N} {hG : G.LieInput} {T : SeqDom} {U : Config N (SequenceAverages.N0 T)} {h : Fin j → Form1 N (SequenceAverages.N0 T)}

/-- **The quadruple of the background is `(U, 0, 0, J(U))`.** -/
theorem RepArgs.quad_ofBackground : (RepArgs.ofBackground hG (PairConcrete.aC T) U h).quad (T := T) = ⟨U, 0, 0, _root_.CoreLean.current (PairConcrete.aC T) hG U⟩ := by
  have h1 : (RepArgs.ofBackground hG (PairConcrete.aC T) U h).second (T := T) = _root_.CoreLean.current (PairConcrete.aC T) hG U := by
    funext μ z
    show (RepArgs.ofBackground hG (PairConcrete.aC T) U h).current (PairConcrete.aC T) μ z -
      (Ds2 (PairConcrete.aC T) _ (0 : Form2 N _) μ z + D0 (PairConcrete.aC T) _ (0 : Form0 N _) μ z) = _
    rw [RepArgs.current_ofBackground, WalkFamilies.Ds2_zero, WalkFamilies.D0_zero]
    exact (congrArg (_ - ·) (add_zero _)).trans (sub_zero _)
  unfold RepArgs.quad
  rw [h1, RepArgs.config_ofBackground]
  rfl

end Quadruple

end CoreLean.WilsonLoop

end
