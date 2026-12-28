module

public import CoreLean.DPA1
public import CoreLean.LACubeScaleSites
public import CoreLean.GridDG3
public import CoreLean.RemainderTaylor
public import CoreLean.RemWeightAlg
public import Mathlib.Analysis.Normed.Unbundled.RingSeminorm
public import Mathlib.LinearAlgebra.Matrix.AbsoluteValue

@[expose] public section

/-! # `prop:localised-action`(vi), the transports of the critical pair on the cubes of the step

BALABAN_CORE.tex, proof of `prop:localised-action`(vi), the hypothesis (ii) of `lem:step-field`: "a site of a set `S`
[...] lies in `Ω_{j(y)}`, where the units [...] are at least `a_i`; [...] the map `Ad_{𝐔(γ')}` of a path of at most
`a_i/a_0` bonds changes the operator norm by a factor of at most `e^{2n'} ⩽ 2` [...] For `𝐔^Y` the same holds with
`C_dl n'`."

On a good cube `□` of the step at scale `m` (`□^{∼8} ⊂ Ω_{m+1}`) with `□₀ ⊂ Y^{∼−2}`, the sites of `□^{∼4}` lie in
`Y^{∼−1} ∩ Ω_{m+1}`, and a path of at most `L^m = a_m/a_0` bonds in `□^{∼4}` is one of the paths of the transport bound
of `crit_pair_admissible` with `j = m + 1`; the bound `e^{1/4}` is at most `2` (`hol_bound_two`). This is the
transport hypothesis of `VconsQ_layer` and `third_layer_le`.
* `layer_cube_transport`. -/

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedUnit

open Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge RetainedVariational MultiscaleAverages
  LatticePaths RelativeAverage AxialReference WalkLocal BlockFormDirichlet PairConcrete RemainderLocal BlockPaths
  AverageHolo ParamExp WalkFamilies WalkBridge

variable {N : ℕ} [NeZero N]
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

section Inst

variable (S : SeqDom) (n mw : ℕ) (hmw' : mw ≤ (oldSeq S n).mM) (hC : RetainedBaseCells (oldSeq S n) mw)

set_option hygiene false in
local notation "TT" => WalkFamilies.walkSeq S n mw hmw' hC

/-- **The transports of the critical pair on the cubes of the step** (see the module documentation). -/
theorem layer_cube_transport (hn : n < S.k) (Y : Set (Tor (ellT S.L S.mT)))
    (UY : Config N (SequenceAverages.N0 (TT)))
    (hAd : ∀ j m : ℕ, 1 ≤ j → m ≤ j → ∀ γ' : List (Bond (SequenceAverages.N0 (TT))),
      (∀ b ∈ γ', (TT).ef b.site ∈
          RetainedSmallField.tildeNeg S (RetainedSmallField.gridSide S (S.L ^ S.mM) n) 1 Y ∧
        (TT).ef b.plus ∈ RetainedSmallField.tildeNeg S (RetainedSmallField.gridSide S (S.L ^ S.mM) n) 1 Y ∧
        (TT).ef b.site ∈ S.Ω j ∧ (TT).ef b.plus ∈ S.Ω j) →
      γ'.length ≤ S.L ^ m → ∀ Z : Mat, ‖Ad (UY.hol γ') Z‖ ≤ Real.exp (1 / 4) * ‖Z‖) :
    ∀ (m : Fin (n + 1)) (k : {k : Fin 4 → Fin (StepCubes.stepQ S m) // RetainedSmallField.IsGood S m k}),
      RetainedSmallField.cube0 S m k.1 ⊆ RetainedSmallField.tildeNeg (TT) (piSide (S := TT) S.mM n) 2 Y →
      ∀ γ' : List (Bond (SequenceAverages.N0 (TT))),
      (∀ b ∈ γ', b.site ∈ RetainedSmallField.fineSet (TT) (RetainedSmallField.cube4 S m k.1) ∧
        b.plus ∈ RetainedSmallField.fineSet (TT) (RetainedSmallField.cube4 S m k.1)) →
      γ'.length ≤ (TT).L ^ (m : ℕ) → ∀ Z : Mat, ‖Ad (UY.hol γ') Z‖ ≤ 2 * ‖Z‖ := by
  intro m k h0 γ' hγ hlen Z
  have hm : (m : ℕ) ≤ S.k := (Nat.lt_succ_iff.1 m.2).trans hn.le
  -- `□^{∼4} ⊂ □₀ ⊂ Y^{∼−2} ⊂ Y^{∼−1}` and `□^{∼4} ⊂ □^{∼8} ⊂ Ω_{m+1}`
  have h40 := RetainedSmallField.cube4_sub_cube0 S hm k.1
  have hΩ := RetainedSmallField.cube4_sub_Omega S hm k.1 k.2
  have h21 : RetainedSmallField.tildeNeg (TT) (piSide (S := TT) S.mM n) 2 Y ⊆
      RetainedSmallField.tildeNeg (TT) (piSide (S := TT) S.mM n) 1 Y :=
    RetainedSmallField.cubeCompl_anti (TT)
      (RetainedSmallField.tildeIter_mono (TT) (piSide (S := TT) S.mM n) _ (show 1 ≤ 2 by norm_num))
  have h1 : ∀ x ∈ RetainedSmallField.fineSet (TT) (RetainedSmallField.cube4 S m k.1),
      (TT).ef x ∈ RetainedSmallField.tildeNeg S (RetainedSmallField.gridSide S (S.L ^ S.mM) n) 1 Y := by
    intro x hx
    rw [GridMaps.gridSide_eq_piSide]
    exact h21 (h0 (h40 hx))
  exact RetainedSmallField.hol_bound_two (hAd ((m : ℕ) + 1) m (Nat.le_add_left 1 _) (Nat.le_succ _) γ'
    (fun b hb => ⟨h1 _ (hγ b hb).1, h1 _ (hγ b hb).2, hΩ (hγ b hb).1, hΩ (hγ b hb).2⟩) hlen Z)

end Inst

end RetainedUnit
end CoreLean

end
