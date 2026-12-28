module

public import CoreLean.WilsonLoop.Core.RepQuadruple
public import CoreLean.WilsonLoop.Core.RangedFieldBounds

@[expose] public section

/-!
# The data of the form of a step at an argument

Core, `lem:step-field`, for the boundary terms of a step: the form `𝓗°(s)` of the ranged potentials is formed at the quadruple of a representative.

* `RepArgs.rows_norm_le`: the rows of the source are at most `B_𝔟` on the sets on which the quadruple is an argument of the walks.
* `RepArgs.fieldData`: the hypotheses on the form with the centre `X₀ ⊆ Y'`, for the parameters which vanish outside `Y'`.
-/

open Set Filter

open scoped Classical Matrix Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean.WilsonLoop

open RetainedUnit Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge RetainedVariational MultiscaleAverages
  LatticePaths RelativeAverage AxialReference WalkLocal BlockFormDirichlet PairConcrete RemainderLocal BlockPaths
  AverageHolo ParamExp WalkFamilies WalkBridge RetainedSmallField SequenceOperators

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {j : ℕ} {hG : G.LieInput} {S : SeqDom} {n : ℕ} {rM : ℝ} {F : WalkNums} {hj : n < S.k} {mw : ℕ}
  {hmw' : mw ≤ (oldSeq S n).mM} {hC : RetainedBaseCells (oldSeq S n) mw} {Q : PairSetting hG S}
  {U : Config N (SequenceAverages.N0 S)} {γ B κp c₁₂ C₁₉ a₃ a₅ αb C₁₇ : ℝ}

set_option hygiene false in
local notation "TT" => WalkFamilies.walkSeq S n mw hmw' hC
set_option hygiene false in
local notation "gT" => wcells S n mw hmw' hC

variable {ΩD : Set (Tor (ellT S.L S.mT))} [Fact (S.IsWide ΩD)] {O : StepObjs hG rM F hj hmw' hC ΩD Q U γ B κp c₁₂ C₁₉ a₃ a₅ αb C₁₇}

/-- **The rows of the source are at most `B_𝔟`** on every set of cubes on which the quadruple is an argument of the walks. -/
theorem rowsNorm_le_of_nums {q : Quad (TT) N} {g : ℝ} {A : Fd N S n} {Bb : ℝ} (hn : FieldNums O q g A Bb) (hB : 16 * Real.exp (112 * κp) * Bb ≤ c₁₂)
    {X₀ Z₀ : Finset (scaleGrid S n).Idx}
    (ha : WalkFamilies.Admissible O.hD F.RW (QXT (hM := O.hM) (hR := O.hR) (N := N) G F.ccube F.cE F.RX γ F.β) ((TT).ef ⁻¹' gset S n (X₀ ∪ Z₀)) q) :
    16 * Real.exp (112 * κp) * retainedTripleSetLayerNorm (ZSigma O.hD S.mM n (centreYc S n mw hmw' hC (gT X₀)) (gT Z₀)) (fun _ => 1)
      (rowsOf (ZSigma O.hD S.mM n (centreYc S n mw hmw' hC (gT X₀)) (gT Z₀)) (rowsQ S n mw hmw' hC hG O.σ.cset O.σ.bset rM g q A)) ≤ c₁₂ := by
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (by positivity)) hB
  refine (retainedTripleSetLayerNorm_le _ _ _ hn.Bb_nonneg).2 fun c => ?_
  have hw : retainedAverageLayerWeight (TT) (fun _ => 1) (-1) c.val = c.val.ac := by simp [retainedAverageLayerWeight]
  rw [hw]
  exact hn.data X₀ Z₀ ha c

/-- **The data of the form at the quadruple of a representative**, with the centre `X₀ ⊆ Y'` and the parameters of the other cubes of `Y'`: the quadruple is an argument of
the walks on `Y'`, and the rows of the source are small. -/
theorem RepArgs.fieldData (hle : G.carrier ≤ G.complexified) {x : RepArgs N (SequenceAverages.N0 (TT)) j} (hb : x.IsBase G) (hl : x.LieForms G) {g : ℝ} {A : Fd N S n}
    {Bb : ℝ} (hn : FieldNums O (RepArgs.quad (T := TT) x) g A Bb) (hB : 16 * Real.exp (112 * κp) * Bb ≤ c₁₂) {X₀ Y' : Finset (scaleGrid S n).Idx} (hX : X₀ ⊆ Y')
    (ha : WalkFamilies.Admissible O.hD F.RW (QXT (hM := O.hM) (hR := O.hR) (N := N) G F.ccube F.cE F.RX γ F.β) ((TT).ef ⁻¹' gset S n Y') (RepArgs.quad (T := TT) x)) :
    FieldData O x.U (x.A, x.K, x.ψ, RepArgs.second (T := TT) x) g A X₀ (Y' \ X₀) := by
  have hW : ∀ W ⊆ Y' \ X₀, WalkFamilies.Admissible O.hD F.RW (QXT (hM := O.hM) (hR := O.hR) (N := N) G F.ccube F.cE F.RX γ F.β)
      ((TT).ef ⁻¹' gset S n (X₀ ∪ W)) (RepArgs.quad (T := TT) x) := fun W hW =>
    ha.mono (preimage_mono (gset_mono (Finset.union_subset hX (hW.trans Finset.sdiff_subset))))
  refine ⟨RepArgs.lieCQuad (T := TT) hG hle hb hl, fun μ ν y => hb.skew ν μ y, hW _ subset_rfl, fun W hWs => ?_, Finset.sdiff_disjoint⟩
  have h1 := rowsNorm_le_of_nums hn hB (hW W hWs)
  have h2 := mul_nonneg (Real.exp_pos (112 * κp)).le (retainedTripleSetLayerNorm_nonneg (ZSigma O.hD S.mM n (centreYc S n mw hmw' hC (gT X₀)) (gT W))
    (fun _ => 1) (fun _ => zero_le_one) (rowsOf _ (rowsQ S n mw hmw' hC hG O.σ.cset O.σ.bset rM g (RepArgs.quad (T := TT) x) A)))
  have h3 : Real.exp (112 * κp) * retainedTripleSetLayerNorm (ZSigma O.hD S.mM n (centreYc S n mw hmw' hC (gT X₀)) (gT W)) (fun _ => 1)
      (rowsOf (ZSigma O.hD S.mM n (centreYc S n mw hmw' hC (gT X₀)) (gT W)) (rowsQ S n mw hmw' hC hG O.σ.cset O.σ.bset rM g (RepArgs.quad (T := TT) x) A)) ≤ c₁₂ := by
    linarith only [h1, h2]
  exact h3

end CoreLean.WilsonLoop

end
