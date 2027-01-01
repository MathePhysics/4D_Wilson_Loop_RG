module

public import CoreLean.WilsonLoop.Core.MovedFamilies
import CoreLean.WilsonLoop.Core.OldTermFunctions
import CoreLean.WilsonLoop.Core.RealSecondEntry
import CoreLean.WilsonLoop.Core.SegmentAnalytic

/-!
# Holomorphy and real points of the moved forms

The moved forms `𝔰^m` of Supplement `eq:moved-forms` of a holomorphic family of bases, moved by a
holomorphic family of forms, are holomorphic in the parameter where they are read, and real at
the real points.

## Main statements

* `analyticAt_curv_of_plaqIn`, `analyticAt_current_of_isInteriorBond`: the curvature at the
  plaquettes of `X` and the current at the interior bonds of `X` are holomorphic, if the
  configuration is holomorphic on the bonds of `X`.
* `analyticAt_Ds2_of_isInteriorBond`: so is, at the interior bonds of `X`, the divergence with
  the transports of a fixed configuration, if the `2`-form is holomorphic at the plaquettes of `X`.
* `curv_mem_lie_of_plaqIn`, `current_mem_lie_of_isInteriorBond`: the curvature and the current
  have their values in `𝔤` there, if the configuration has its values in `G` on the bonds of `X`.
* `formsAnalyticAt_curvatureMove`: holomorphy in `ϑ`.
* `formsReal_curvatureMove`: the moved forms of a real base by a real form are real.

## Implementation notes

The conditions are read on `X` only, so the configurations are continued by `1` from the bonds of
`X` to the torus, where the global statements on the curvature and the current apply.

## References

Supplement `lem:moved-families` (the first step), `eq:moved-forms`, `def:regular-families`.
Core `lem:product`, `lem:logarithm`(ii).
-/

@[expose] public section

noncomputable section

open Set
open scoped Matrix.Norms.L2Operator

namespace CoreLean

open Lattices SeqDom SequenceAverages SequenceOperators MultiscaleAverages RetainedSmallField
  RetainedVariational PairConcrete LatticePaths WilsonLoop

variable {N : ℕ} {G : GaugeGroup N}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

namespace WilsonLoop

/-! ### The curvature and the current of a configuration on `X` -/

section Local

variable {S : SeqDom} {X : Set (Tor (ellT S.L S.mT))} {μ ν : Fin 4}
  {x : Site (SequenceAverages.N0 S)}

/-- The curvature at a plaquette of `X` reads the configuration on the bonds of `X`
(Core `def:current`(i)). -/
theorem curv_restrictSupport_of_plaqIn (a : ℂ) (hG : G.LieInput)
    (U : Config N (SequenceAverages.N0 S)) (hx : PlaqIn (fineSet S X) μ ν x) :
    curv a hG (supportedConfigValue S (fineSet S X) (restrictSupport S (fineSet S X) U)) μ ν x =
      curv a hG U μ ν x := by
  simp only [curv, plaq_congr_in (support_config_value_on S (fineSet S X) U) hx]

/-- The curvature at the plaquettes of `X` has its values in `𝔤`, if the configuration has its
values in `G` on the bonds of `X`. -/
theorem curv_mem_lie_of_plaqIn (hG : G.LieInput) (r : ℝ) {U : Config N (SequenceAverages.N0 S)}
    (hU : ∀ μ, ∀ x ∈ bondsOf (fineSet S X) μ, U μ x ∈ G.carrier)
    (hx : PlaqIn (fineSet S X) μ ν x) : curv (r : ℂ) hG U μ ν x ∈ G.lie := by
  rw [← curv_restrictSupport_of_plaqIn _ hG U hx]
  exact curv_mem_lie hG r
    (supportedConfigValue_mem_G (U := restrictSupport S _ U) fun b ↦ hU _ _ b.2) μ ν x

/-- The current at the interior bonds of `X` has its values in `𝔤`, if the configuration has its
values in `G` on the bonds of `X`. -/
theorem current_mem_lie_of_isInteriorBond [NeZero N] (hG : G.LieInput) (r : ℝ)
    {U : Config N (SequenceAverages.N0 S)}
    (hU : ∀ μ, ∀ x ∈ bondsOf (fineSet S X) μ, U μ x ∈ G.carrier)
    (hx : IsInteriorBond S (fineSet S X) μ x) : current (r : ℂ) hG U μ x ∈ G.lie := by
  classical
  exact current_mem_lie_of_bondsIn (X := (fineSet S X).toFinset) r hG
    (fun b hb ↦ hU b.1 b.2 (by simpa [bondsOf] using mem_bondsIn.1 hb))
    (RepArgs.mem_innerBondsIn_of_isInteriorBond (by rwa [Set.coe_toFinset]))

variable {U : ℂ → Config N (SequenceAverages.N0 S)} {z : ℂ}

/-- The curvature at the plaquettes of `X` is holomorphic, if the configuration is holomorphic on
the bonds of `X`. -/
theorem analyticAt_curv_of_plaqIn (a : ℂ) (hG : G.LieInput)
    (hU : ∀ μ, ∀ x ∈ bondsOf (fineSet S X) μ, AnalyticAt ℂ (fun w ↦ (U w μ x : Mat)) z)
    (hx : PlaqIn (fineSet S X) μ ν x) : AnalyticAt ℂ (fun w ↦ curv a hG (U w) μ ν x) z := by
  have h := analyticAt_curv a hG
    (pairConfig_family_analyticAt (fun w ↦ restrictPair S X (U w) 0) fun b ↦ hU _ _ b.2)
  have h' := analyticAt_pi_iff.1 (analyticAt_pi_iff.1 (analyticAt_pi_iff.1 h μ) ν) x
  exact h'.congr (.of_forall fun w ↦ curv_restrictSupport_of_plaqIn a hG (U w) hx)

/-- The current at the interior bonds of `X` is holomorphic, if the configuration is holomorphic
on the bonds of `X`. -/
theorem analyticAt_current_of_isInteriorBond [NeZero N] (a : ℂ) (hG : G.LieInput)
    (hU : ∀ μ, ∀ x ∈ bondsOf (fineSet S X) μ, AnalyticAt ℂ (fun w ↦ (U w μ x : Mat)) z)
    (hx : IsInteriorBond S (fineSet S X) μ x) :
    AnalyticAt ℂ (fun w ↦ current a hG (U w) μ x) z := by
  classical
  exact analyticAt_current_of_bondsIn (X := (fineSet S X).toFinset) a hG
    (fun b hb ↦ hU b.1 b.2 (by simpa [bondsOf] using mem_bondsIn.1 hb))
    (RepArgs.mem_innerBondsIn_of_isInteriorBond (by rwa [Set.coe_toFinset]))

/-- The divergence with the transports of a fixed configuration is holomorphic at the interior
bonds of `X`, if the `2`-form is holomorphic at the plaquettes of `X`. -/
theorem analyticAt_Ds2_of_isInteriorBond [NeZero N] (a : ℂ)
    (V : Config N (SequenceAverages.N0 S)) {K : ℂ → Form2 N (SequenceAverages.N0 S)}
    (hK : ∀ μ ν x, μ ≠ ν → PlaqIn (fineSet S X) μ ν x → AnalyticAt ℂ (fun w ↦ K w μ ν x) z)
    (hx : IsInteriorBond S (fineSet S X) μ x) :
    AnalyticAt ℂ (fun w ↦ Ds2 a V (K w) μ x) z := by
  have h := analyticAt_Ds2 (a := a) (U := fun _ ↦ V) (K := fun w ↦ RetainedUnit.restrK S X (K w))
    (e := z) (fun _ _ ↦ analyticAt_const) (fun κ ρ y ↦ ?_) μ x
  · exact h.congr (.of_forall fun w ↦ Ds2_restrK_of_isInteriorBond a V (K w) hx)
  · unfold RetainedUnit.restrK
    split_ifs with hp
    · exact hK κ ρ y hp.1 hp.2
    · exact analyticAt_const

end Local

/-! ### The moved forms -/

/-- On a bond of `X`, two forms with the number `1/32` at the scale `a_j` have `a₀`-multiples
whose norms add up to at most `1/16`. -/
private theorem norm_aC_smul_add_le {S : SeqDom} {X : Set (Tor (ellT S.L S.mT))} {j : ℕ}
    {B A : Form1 N (SequenceAverages.N0 S)} (hB : sp S.L S.k j * sup1On S X B ≤ 1 / 32)
    (hA : sp S.L S.k j * sup1On S X A ≤ 1 / 32) {μ : Fin 4} {x : Site (SequenceAverages.N0 S)}
    (hx : x ∈ bondsOf (fineSet S X) μ) : ‖aC S • B μ x‖ + ‖aC S • A μ x‖ ≤ 1 / 16 := by
  rw [norm_aC_smul, norm_aC_smul]
  linarith only [a0_mul_norm_le_of_sup1On_le hB hx, a0_mul_norm_le_of_sup1On_le hA hx]

/-- The moved forms of a holomorphic family by a holomorphic family of forms are holomorphic in
`ϑ` where they are read (Supplement `lem:moved-families`, the first step). -/
theorem formsAnalyticAt_curvatureMove [NeZero N] (hG : G.LieInput) {S : SeqDom}
    {X : Set (Tor (ellT S.L S.mT))} {j : ℕ} {U : Config N (SequenceAverages.N0 S)}
    {F : ℂ → BaseForms N S} {B : ℂ → Form1 N (SequenceAverages.N0 S)} {z : ℂ}
    (hF : FormsAnalyticAt (S := S) X (fun ϑ ↦ (F ϑ).withoutBase) z)
    (hB : ∀ μ, ∀ x ∈ bondsOf (fineSet S X) μ, AnalyticAt ℂ (fun w ↦ B w μ x) z)
    (hBs : sp S.L S.k j * sup1On S X (B z) ≤ 1 / 32)
    (hFs : sp S.L S.k j * sup1On S X (F z).A ≤ 1 / 32) :
    FormsAnalyticAt (S := S) X (fun ϑ ↦ ((F ϑ).curvatureMove hG U (B ϑ)).withoutBase) z := by
  have hV : ∀ μ, ∀ x ∈ bondsOf (fineSet S X) μ, AnalyticAt ℂ (fun w ↦ ((F w).cfg U μ x : Mat)) z :=
    fun μ x hx ↦ analyticAt_expMul (hF.A μ x hx) analyticAt_const
  have hW : ∀ μ, ∀ x ∈ bondsOf (fineSet S X) μ,
      AnalyticAt ℂ (fun w ↦ (expMul (aC S) (B w) ((F w).cfg U) μ x : Mat)) z :=
    fun μ x hx ↦ analyticAt_expMul (hB μ x hx) (hV μ x hx)
  have hK : ∀ μ ν x, μ ≠ ν → PlaqIn (fineSet S X) μ ν x →
      AnalyticAt ℂ (fun w ↦ (curv (aC S) hG (expMul (aC S) (B w) ((F w).cfg U)) -
        curv (aC S) hG ((F w).cfg U)) μ ν x) z := fun _ _ _ _ hx ↦
    (analyticAt_curv_of_plaqIn _ hG hW hx).sub (analyticAt_curv_of_plaqIn _ hG hV hx)
  exact
    { A := fun μ x hx ↦ (analyticAt_psi_comp ((hB μ x hx).fun_const_smul (c := aC S))
        ((hF.A μ x hx).fun_const_smul (c := aC S))
        ((norm_aC_smul_add_le hBs hFs hx).trans (by norm_num))).fun_const_smul
      K := fun μ ν x hne hx ↦ (hF.K μ ν x hne hx).add (hK μ ν x hne hx)
      ψ := hF.ψ
      p := fun μ x hx ↦ ((hF.p μ x hx).add
        ((analyticAt_current_of_isInteriorBond _ hG hW hx).sub
          (analyticAt_current_of_isInteriorBond _ hG hV hx))).sub
        (analyticAt_Ds2_of_isInteriorBond _ U hK hx)
      base := fun _ _ _ ↦ analyticAt_const }

/-- At a real point the moved forms are real: `A''` because `Ψ` of small elements of `𝔤` is in
`𝔤` (Core `lem:product`; the source cites `lem:logarithm`(ii)), the other forms because
curvatures, currents and divergences of gauge fields are in `𝔤`. -/
theorem formsReal_curvatureMove [NeZero N] (hG : G.LieInput) {S : SeqDom}
    {X : Set (Tor (ellT S.L S.mT))} {j : ℕ} {U : Config N (SequenceAverages.N0 S)}
    (hU : ∀ μ, ∀ x ∈ bondsOf (fineSet S X) μ, U μ x ∈ G.carrier) {F : BaseForms N S}
    {B : Form1 N (SequenceAverages.N0 S)} (hF : FormsReal (S := S) G X F.withoutBase)
    (hB : ∀ μ, ∀ x ∈ bondsOf (fineSet S X) μ, B μ x ∈ G.lie)
    (hBs : sp S.L S.k j * sup1On S X B ≤ 1 / 32)
    (hFs : sp S.L S.k j * sup1On S X F.A ≤ 1 / 32) :
    FormsReal (S := S) G X (F.curvatureMove hG U B).withoutBase := by
  have hV : ∀ μ, ∀ x ∈ bondsOf (fineSet S X) μ, F.cfg U μ x ∈ G.carrier :=
    fun μ x hx ↦ expMul_apply_mem_carrier (a0 S) (hF.A μ x hx) (hU μ x hx)
  have hW : ∀ μ, ∀ x ∈ bondsOf (fineSet S X) μ, expMul (aC S) B (F.cfg U) μ x ∈ G.carrier :=
    fun μ x hx ↦ expMul_apply_mem_carrier (a0 S) (hB μ x hx) (hV μ x hx)
  have hK : ∀ μ ν x, μ ≠ ν → PlaqIn (fineSet S X) μ ν x →
      (curv (aC S) hG (expMul (aC S) B (F.cfg U)) - curv (aC S) hG (F.cfg U)) μ ν x ∈ G.lie :=
    fun _ _ _ _ hx ↦ hG.sub_mem (curv_mem_lie_of_plaqIn hG (a0 S) hW hx)
      (curv_mem_lie_of_plaqIn hG (a0 S) hV hx)
  refine
    { A := fun μ x hx ↦ ?_
      K := fun μ ν x hne hx ↦ hG.add_mem _ (hF.K μ ν x hne hx) _ (hK μ ν x hne hx)
      ψ := hF.ψ
      p := fun μ x hx ↦ hG.sub_mem (hG.add_mem _ (hF.p μ x hx) _
          (hG.sub_mem (current_mem_lie_of_isInteriorBond hG (a0 S) hW hx)
            (current_mem_lie_of_isInteriorBond hG (a0 S) hV hx)))
        (Ds2_D0_mem_lie_of_isInteriorBond hG hU hK hF.ψ hx).1
      base := hF.base }
  have h := G.smul_mem_lie (GaugeGroup.psi_mem_lie hG (G.smul_mem_lie (hB μ x hx) (a0 S))
    (G.smul_mem_lie (hF.A μ x hx) (a0 S))
    ((norm_aC_smul_add_le hBs hFs hx).trans_lt (by norm_num))) (a0 S)⁻¹
  rwa [Complex.ofReal_inv] at h

end WilsonLoop

end CoreLean
