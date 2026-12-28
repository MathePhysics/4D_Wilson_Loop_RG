module

public import CoreLean.WilsonLoop.Core.OuterFieldLink
public import CoreLean.WilsonLoop.Core.ReadWeights

@[expose] public section

/-!
# The terms of the weights at the background

Core, the proof of `thm:step-density`: at the arguments `((U, J(U)), 1, 𝐇^{(n)}(U))` of the background `U = U_{n+1}` the potentials of `ℜ` and `𝔚` are those of the
step, at the outer field `A^out = Ψ_{n+1}(A'^out)` and at its difference from the outer variable `A'^out`.

* `BoundaryChangeStep.splitArgs_ofBackground`: the data of a potential which is read through a splitting, at these arguments; `SplitArgs.quad_background`.
* `ActStep.remPot_background`, `ActStep.chgPot_background`: the values of the potentials of `ℜ` and `𝔚` at the data of a background, where the potentials of the uncut walks have
  their values at the fields which occur.
-/

open Finset
open scoped Classical Matrix Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

namespace WilsonLoop

open Lattices SeqDom SequenceAverages SequenceIndex WalkBridge WalkLocal PartitionUnity MultiscaleAverages RetainedGauge RetainedUnit
  SequenceOperators CompressedInverse ConcretePairing RetainedSmallField Contracted Contracted.Grid GridMaps WalkFamilies GaugeGroup GaugeGroup.LieSpace
open WalkFamilies.ActStep

/-- The quadruple of the data `(U, 0, 0, 0, J(U))` is that of the background. -/
theorem SplitArgs.quad_background {N : ℕ} [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) {T : SeqDom} {U : Config N (SequenceAverages.N0 T)}
    {φ δ : SequenceIndex.LBond T → Matrix (Fin N) (Fin N) ℂ} :
    (⟨U, 0, 0, 0, _root_.CoreLean.current (PairConcrete.aC T) hG U, φ, δ⟩ : SplitArgs N T).quad = ⟨U, 0, 0, _root_.CoreLean.current (PairConcrete.aC T) hG U⟩ :=
  RepArgs.quad_ofBackground (hG := hG) (h := fun i => i.elim0)

namespace HistoryTests.BoundaryChangeStep

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {C : CubeSystem} {H : HistoryTests C G} {n : ℕ} {hk : n < C.k} {eM₁ R₂ : ℕ}
  {ℓ : Label C n} {σ : ℓ.StepChoice hk} {S : H.BoundaryChangeStep eM₁ R₂ σ}
  {rM : ℝ} {F : ActNums} {hj : n + 1 ≤ S.seqDom.k} {mw : ℕ} {hmw : mw ≤ (oldSeq S.seqDom n).mM} {hC : RetainedBaseCells (oldSeq S.seqDom n) mw} {γ CD : ℝ}
  {ΩD : Set (Tor (ellT S.seqDom.L S.seqDom.mT))} [Fact (S.seqDom.IsWide ΩD)] (A : ActStep S.P.hG rM F hj hmw hC ΩD γ CD)
  {Λ : Finset (C.r (n + 1) hk).Idx} {j : ℕ} {i : Fin j} {U : Config N (SequenceAverages.N0 (walkSeq S.seqDom n mw hmw hC))}
  {h : Fin j → Form1 N (SequenceAverages.N0 (walkSeq S.seqDom n mw hmw hC))} {f : ScaleForms N (SequenceAverages.N0 (walkSeq S.seqDom n mw hmw hC))}
  {A' : σ.outerBonds Λ → LieSpace S.P.hG}

/-- **The data at the background**: the outer field of the step, and its difference from the outer variable. -/
theorem splitArgs_ofBackground (hA : S.OuterArgs Λ hmw hC i f h A') :
    (RepArgs.ofBackground S.P.hG (PairConcrete.aC (walkSeq S.seqDom n mw hmw hC)) U h).splitArgs A S.g (H.ϑ n).toReal (S.castBonds S.boundaryBonds)
        (S.castBonds ↑(C.fluctTestBonds hk σ.region)) (bondsOf (S := S.seqDom) S.size_eq (σ.outerBonds Λ)) i f =
      ⟨U, 0, 0, 0, _root_.CoreLean.current (PairConcrete.aC (walkSeq S.seqDom n mw hmw hC)) S.P.hG U, A.dataOf S.size_eq (σ.outerBonds Λ) (S.outerField Λ A'),
        A.dataOf S.size_eq (σ.outerBonds Λ) (S.outerField Λ A') - A.dataOf S.size_eq (σ.outerBonds Λ) A'⟩ := by
  have h1 := outerFd_ofBackground (a := PairConcrete.aC (walkSeq S.seqDom n mw hmw hC)) (U := U) hA
  have h2 := deltaFd_ofBackground (a := PairConcrete.aC (walkSeq S.seqDom n mw hmw hC)) (U := U) hA
  refine SplitArgs.ext rfl rfl rfl rfl rfl (congrArg A.lif h1) ((congrArg A.lif h2).trans (funext fun c => ?_))
  show A.lif (formOf (S := S.seqDom) S.size_eq (σ.outerBonds Λ) (S.outerField Λ A') - formOf (S := S.seqDom) S.size_eq (σ.outerBonds Λ) A') c =
    A.lif (formOf (S := S.seqDom) S.size_eq (σ.outerBonds Λ) (S.outerField Λ A')) c - A.lif (formOf (S := S.seqDom) S.size_eq (σ.outerBonds Λ) A') c
  rcases lif_cases (N := N) A c with ⟨b, -, h0⟩ | h0
  · rw [h0, h0, h0]
    rfl
  · rw [h0, h0, h0, sub_zero]

end HistoryTests.BoundaryChangeStep

end WilsonLoop

open Lattices SeqDom SequenceAverages SequenceIndex WalkBridge WalkLocal PartitionUnity MultiscaleAverages
  RetainedGauge RetainedUnit SequenceOperators CompressedInverse ConcretePairing RetainedSmallField GridMaps WalkFamilies
open CoreLean.WilsonLoop CoreLean.WilsonLoop.Cubes CoreLean.WilsonLoop.CubeGrid

namespace WalkFamilies.ActStep

set_option hygiene false in
local notation "TT" => walkSeq S n mw hmw hC

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {hG : G.LieInput} {rM : ℝ} {F : ActNums} {S : SeqDom} {n : ℕ} {hj : n + 1 ≤ S.k}
  {mw : ℕ} {hmw : mw ≤ (oldSeq S n).mM} {hC : RetainedBaseCells (oldSeq S n) mw} {γ CD : ℝ}
  {ΩD : Set (Tor (ellT S.L S.mT))} [Fact (S.IsWide ΩD)] (A : ActStep hG rM F hj hmw hC ΩD γ CD) {Sb : Set (Bd S n)}
  {κc : Type*} {comp : SequenceIndex.LBond (TT) → κc} {Yc : κc → Set (Site (SequenceAverages.N0 (TT)))} {Y : Finset A.cubes.Idx} {Nu : SplitArgs N (TT) → ℂ}
  {Ψ : A.outerI Sb → Quad (TT) N} {u : A.outerI Sb → Site (SequenceAverages.N0 (TT)) → (Matrix (Fin N) (Fin N) ℂ)ˣ}
  {U : Config N (SequenceAverages.N0 (TT))} {φ δ : SequenceIndex.LBond (TT) → Matrix (Fin N) (Fin N) ℂ}

/-- **The potentials of `ℜ` at the background** are the potentials of the cut and of the uncut walks at the outer field. -/
theorem remPot_background
    (hNu : Nu ⟨U, 0, 0, 0, _root_.CoreLean.current (PairConcrete.aC (TT)) hG U, φ, δ⟩ =
      A.uncutPot Sb comp Yc Y ⟨U, 0, 0, _root_.CoreLean.current (PairConcrete.aC (TT)) hG U⟩ Ψ u φ) :
    A.remPot Sb comp Yc Y Nu ⟨U, 0, 0, 0, _root_.CoreLean.current (PairConcrete.aC (TT)) hG U, φ, δ⟩ =
      A.cutPot Sb comp Yc Y ⟨U, 0, 0, _root_.CoreLean.current (PairConcrete.aC (TT)) hG U⟩ φ +
        A.uncutPot Sb comp Yc Y ⟨U, 0, 0, _root_.CoreLean.current (PairConcrete.aC (TT)) hG U⟩ Ψ u φ := by
  unfold remPot
  rw [hNu, SplitArgs.quad_background]

/-- **The potentials of `𝔚` at the background** are those of the change of the weights from the field `φ - δ` to the field `φ`. The values of the potentials of the uncut walks are
used at the fields `φ + sδ`, `|s| ≤ 1`, only. -/
theorem chgPot_background (hγr : 0 ≤ F.γr) (hSb : Sb ⊆ bStarO S n) (hcx : G.carrier ≤ G.complexified) {ε η : ℝ} (hε : 0 ≤ ε) (hη0 : 0 ≤ η) (hη1 : η ≤ 1)
    (hadm : A.AdmOn Y ⟨U, 0, 0, _root_.CoreLean.current (PairConcrete.aC (TT)) hG U⟩)
    (hun : A.IsUncut Sb Yc Y ⟨U, 0, 0, _root_.CoreLean.current (PairConcrete.aC (TT)) hG U⟩ Ψ u ε η)
    (hNu : ∀ s : ℂ, ‖s‖ ≤ 1 → Nu ((⟨U, 0, 0, 0, _root_.CoreLean.current (PairConcrete.aC (TT)) hG U, φ, δ⟩ : SplitArgs N (TT)).line s) =
      A.uncutPot Sb comp Yc Y ⟨U, 0, 0, _root_.CoreLean.current (PairConcrete.aC (TT)) hG U⟩ Ψ u (φ + s • δ)) :
    A.chgPot Sb comp Yc Y Nu ⟨U, 0, 0, 0, _root_.CoreLean.current (PairConcrete.aC (TT)) hG U, φ, δ⟩ = A.changePot Sb comp Yc Y Ψ u (φ - δ) δ := by
  obtain ⟨b, hb⟩ := A.outer_family hγr hSb
  have hq := SplitArgs.quad_background hG (T := TT) (U := U) (φ := φ) (δ := δ)
  refine A.chgPot_eq hb hγr hSb hcx hε hη0 hη1 (hq ▸ hadm) (hq ▸ hun) ?_ ?_
  · rw [hq]
    exact hNu 0 (by rw [norm_zero]; exact zero_le_one)
  · rw [hq]
    exact hNu (-1) (by rw [norm_neg, norm_one])

end WalkFamilies.ActStep

end CoreLean

end
