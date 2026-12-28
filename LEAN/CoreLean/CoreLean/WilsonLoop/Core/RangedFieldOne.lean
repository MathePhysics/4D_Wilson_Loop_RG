module

public import CoreLean.LAFourthConcrete4
public import CoreLean.LAOneCentre
public import CoreLean.WilsonLoop.Core.PotentialData
public import CoreLean.WilsonLoop.Core.RangedField
public import CoreLean.WilsonLoop.ForMathlib.Combinatorics.SimpleGraph.ComponentsIn
public import Mathlib.Analysis.Calculus.ContDiff.RestrictScalars
public import Mathlib.Analysis.Convex.Continuous
public import Mathlib.Analysis.InnerProductSpace.Trace
public import Mathlib.RingTheory.Complex
public import Mathlib.RingTheory.TensorProduct.IsBaseChangeHom

/-!
# The form with the parameters one

Core, `BALABAN_CORE.tex`, the proofs of `prop:localised-action`(i) and of `prop:cauchy-potentials`(iii): at the background and at the
parameters `(1, …, 1)` the form `𝓗°` does not depend on the centre; it is the difference `𝓗(𝔟(A)) - 𝓗(0)` of the critical solution of the
old sequence, by which the minimal configuration `U_n(A)` is `(e^{ia₀𝓗}U_{n+1})^w`.

* `centreSigma0_gcells`: the parameters of the centre `X` are those of the cubes outside `X`.
* `StepObjs.rangedField_one`: the statement for the objects of a step (from `param_one_centre`).
-/

@[expose] public section

open scoped Classical Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open RetainedUnit Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge RetainedVariational MultiscaleAverages
  LatticePaths RelativeAverage AxialReference WalkLocal BlockFormDirichlet PairConcrete RemainderLocal BlockPaths
  AverageHolo ParamExp WalkFamilies WalkBridge RetainedSmallField

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

variable {hG : G.LieInput} {S : SeqDom} {n : ℕ} {rM : ℝ} {F : WalkNums} {hj : n < S.k} {mw : ℕ}
  {hmw' : mw ≤ (oldSeq S n).mM} {hC : RetainedBaseCells (oldSeq S n) mw} {Q : PairSetting hG S}
  {U : Config N (SequenceAverages.N0 S)} {γ B κp c₁₂ C₁₉ a₃ a₅ αb C₁₇ : ℝ}

set_option hygiene false in
local notation "TT" => WalkFamilies.walkSeq S n mw hmw' hC
set_option hygiene false in
local notation "wH" => trip3W (tωP O.hD F.RW F.hRW) (walkZ O.hD F.RW) (tωM O.hD F.hRW F.hRXW)
set_option hygiene false in
local notation "fH" => tKH F.hme O.heM O.hD G hG F.hRW F.hRXW F.γb
set_option hygiene false in
local notation "w0" => trip3W (tωG O.hD F.hRW) (walkZ O.hD F.RW) (tωY O.hD F.hRW F.hRXW)
set_option hygiene false in
local notation "f0" => tKH0 F.hme O.heM O.hD G hG F.hRW F.hRXW F.γb
set_option hygiene false in
local notation "wT" => tωGt O.hD F.hRW F.hRXW
set_option hygiene false in
local notation "fT" => tKGt F.hme O.heM O.hD G hG F.hRW F.hRXW F.γb

set_option hygiene false in
local notation "gT" => wcells S n mw hmw' hC

variable {X : Finset (scaleGrid S n).Idx}

/-- The parameters of the centre `X` are those of the cubes outside `X`. -/
theorem centreSigma0_gcells (hj : n < S.k) (hmn : S.mM + n ≤ (TT).mT + (TT).k) :
    centreSigma0 S n mw hmw' hC hmn (gT X) = gT (Finset.univ \ X) := by
  have hsub : ∀ k : (scaleGrid S n).Idx, cell (piSide (S := TT) S.mM n) (gctr S n k) ⊆ centreYc S n mw hmw' hC (gT X) ↔ k ∈ X :=
    fun k => by
      have e : cell (piSide (S := TT) S.mM n) (gctr S n k) = gset S n {k} := by
        rw [gset_eq_gcells]
        simp only [gcells, Finset.image_singleton, Finset.mem_singleton, Set.iUnion_iUnion_eq_left]
        rfl
      have e' : centreYc S n mw hmw' hC (gT X) = gset S n X := (gset_eq_gcells X).symm
      rw [e, e', gset_subset_iff hj.le, Finset.singleton_subset_iff]
  ext c
  simp only [centreSigma0, Finset.mem_filter, Set.Finite.mem_toFinset]
  constructor
  · rintro ⟨hL, hc⟩
    obtain ⟨k, rfl⟩ := exists_gctr S hj.le hL
    exact Finset.mem_image_of_mem _ (Finset.mem_sdiff.2 ⟨Finset.mem_univ k, fun hk => hc ((hsub k).2 hk)⟩)
  · intro hc
    have hL := gcells_subset_lat hj.le (Finset.univ \ X) hc
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hc
    exact ⟨hL, fun h => (Finset.mem_sdiff.1 hk).2 ((hsub k).1 h)⟩

/-- **The form at the parameters one** is the difference of the critical solution at the rows of `A` and at zero, for every centre. -/
theorem StepObjs.rangedField_one {ΩD : Set (Tor (ellT (TT).L (TT).mT))} [Fact (S.IsWide ΩD)] (O : StepObjs hG rM F hj hmw' hC ΩD Q U γ B κp c₁₂ C₁₉ a₃ a₅ αb C₁₇) {md : ℕ} (hmd : md ≤ S.mM)
    {α₀ a₄ B_H C₆ : ℝ} (d : RetainedCriticalSolutionData (S := oldSeq (reblockOf S md hmd) n) hG U α₀ a₄ B_H C₆ ΩD) (g : ℝ)
    (hκ : 1 < κp) (hmn : S.mM + n ≤ (TT).mT + (TT).k) (hnn : ∀ l, 4 * hS S + 4 ≤ nn (hS S) S.mT S.k l) (hγ : 0 ≤ γ) {η : ℝ} (hη : 0 < η)
    (hηc : ∀ x : ℝ, 0 ≤ x → x < η → Real.exp (112 * κp) * x ≤ c₁₂ ∧ C₁₉ * Real.exp (16 * κp) * x ≤ min a₄ a₅ ∧
      C₁₉ * Real.exp (112 * κp) * (5 * ((TT).L : ℝ) ^ (4 : ℕ) * ((TT).L : ℝ) ^ (2 * F.β) * γ *
        (C₁₉ * Real.exp (16 * κp) * x) + (C₁₉ * Real.exp (16 * κp) * x) ^ (2 : ℕ)) ≤ a₄ ∧
      C₁₉ * Real.exp (112 * κp) * (5 * ((TT).L : ℝ) ^ (4 : ℕ) * ((TT).L : ℝ) ^ (2 * F.β) * γ *
        (C₁₉ * Real.exp (16 * κp) * x) + (C₁₉ * Real.exp (16 * κp) * x) ^ (2 : ℕ)) + C₁₉ * Real.exp (16 * κp) * x <
        min a₃ (2 * a₄)) {A : Form1 N (nn (hS S) S.mT S.k n)}
    (hA : retainedLinearisingLayerNorm (S := oldSeq S n) Set.univ (fun _ => 1)
      (rowsProj (ι := retainedLayerBonds (oldSeq S n) Set.univ) hG (constraintRowL S n (Bprime O.σ ((g : ℂ) • A)))) < η) :
    rangedField O (Quad.move U (bgV hG (TT) U)) g A X (Finset.univ \ X) (fun _ => 1) =
      retainedCriticalSolution (S := oldSeq (reblockOf S md hmd) n) d
          (rowsProj (ι := retainedLayerBonds (oldSeq S n) ΩD) hG (constraintRowL S n (Bprime O.σ ((g : ℂ) • A)))) -
        retainedCriticalSolution (S := oldSeq (reblockOf S md hmd) n) d 0 := by
  obtain ⟨Inv, h0, h0'⟩ := O.bg.exp0
  have : NeZero (SequenceAverages.N0 (oldSeq S n)) := inferInstanceAs (NeZero (SequenceAverages.N0 S))
  obtain ⟨-, -, h⟩ := param_one_centre S n mw hmw' hC hmd hG O.σ U d g O.hD O.pf le_rfl hκ hmn hnn U (bgV hG (TT) U) O.bg.conf O.bg.lie
    O.bg.skew O.bg.adm O.bg.expH O.bg.idH Inv h0 h0' O.bg.expT O.bg.idT O.bg.curr O.bg.src O.bg.crit hγ hη hηc A hA
  have hrows : rowsQ S n mw hmw' hC hG O.σ.cset O.σ.bset rM g (Quad.move U (bgV hG (TT) U)) A =
      rowsAll (S := TT) (rowsProj (ι := retainedLayerBonds (oldSeq S n) Set.univ) hG
        (constraintRowL S n (Bprime O.σ ((g : ℂ) • A)))) := by
    have hV : Vq (hS S) S.mT S.k (Quad.move U (bgV hG (TT) U)).U n = O.σ.Vref :=
      (congrArg (fun W : Config N (SequenceAverages.N0 S) => Vq (hS S) S.mT S.k W n) O.bg.conf).trans O.σ_ref.symm
    exact congrArg (fun W => rowsAll (S := TT) (rowsProj (ι := retainedLayerBonds (oldSeq S n) Set.univ) hG
      (constraintRowL S n (BprimeW O.σ.cset O.σ.bset rM W ((g : ℂ) • A))))) hV
  have h1 := h (gT X)
  rw [centreSigma0_gcells hj hmn] at h1
  unfold rangedField rangedFieldOf centreField
  rw [hrows]
  exact h1

end CoreLean.WilsonLoop

end
