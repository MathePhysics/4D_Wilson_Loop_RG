module

public import CoreLean.WilsonLoop.Core.OuterFieldLink
public import CoreLean.WilsonLoop.Core.PotentialsAtBackground
public import CoreLean.WilsonLoop.Core.OuterPotentials

@[expose] public section

/-!
# The fluctuation field of the potentials at the background

Core, `prop:inner-exponent`: the potentials `V°(Y; B)` are formed with the field `B + a_Y`, where `a_Y` is the part of the outer field on the bonds of `𝖻^*(Ω_{n+1})` with
both ends in `Y`. At the background `a_Y` is the restriction of the outer field `A^out` of the step, and `B + a_Y` is a real field which agrees with `B + A^out` on the
bonds of `Y`.

* `BoundaryChangeStep.cutOuterFd_ofBackground`: the field `a_Y` at the background.
* `isRealField_add_cut`, `agreeOn_add_cut`: the field `B + a_Y`.
-/

open Set

open scoped Classical Matrix Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SeqDom SequenceAverages SequenceIndex WalkBridge WalkLocal PartitionUnity MultiscaleAverages RetainedGauge RetainedUnit
  SequenceOperators CompressedInverse ConcretePairing RetainedSmallField Contracted Contracted.Grid GridMaps WalkFamilies GaugeGroup GaugeGroup.LieSpace

section Link

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {C : CubeSystem} {H : HistoryTests C G} {n : ℕ} {hk : n < C.k} {eM₁ R₂ : ℕ}
  {ℓ : Label C n} {σ : ℓ.StepChoice hk} {S : H.BoundaryChangeStep eM₁ R₂ σ} {mw : ℕ} {hmw : mw ≤ (oldSeq S.seqDom n).mM} {hC : RetainedBaseCells (oldSeq S.seqDom n) mw}
  {Λ : Finset (C.r (n + 1) hk).Idx} {j : ℕ} {i : Fin j} {a : ℂ} {U : Config N (SequenceAverages.N0 (walkSeq S.seqDom n mw hmw hC))}
  {h : Fin j → Form1 N (SequenceAverages.N0 (walkSeq S.seqDom n mw hmw hC))} {f : ScaleForms N (SequenceAverages.N0 (walkSeq S.seqDom n mw hmw hC))}
  {A' : σ.outerBonds Λ → LieSpace S.P.hG}

/-- **The part of the outer field on a set of bonds at the background** is the restriction of the outer field of the step. -/
theorem HistoryTests.BoundaryChangeStep.cutOuterFd_ofBackground (hA : S.OuterArgs Λ hmw hC i f h A') (Rc : Set (Bd S.seqDom n)) :
    (RepArgs.ofBackground S.P.hG a U h).cutOuterFd S.P.hG hmw hC S.g (H.ϑ n).toReal (S.castBonds S.boundaryBonds) (S.castBonds ↑(C.fluctTestBonds hk σ.region))
      (bondsOf (S := S.seqDom) S.size_eq (σ.outerBonds Λ)) Rc i f = WalkFamilies.cut Rc (WalkFamilies.ActStep.formOf (S := S.seqDom) S.size_eq (σ.outerBonds Λ) (S.outerField Λ A')) :=
  congrArg (WalkFamilies.cut Rc) (HistoryTests.BoundaryChangeStep.outerFd_ofBackground hA)

end Link

section Field

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {hG : G.LieInput} {R₀ : SeqDom} {P₀ : DerivedConstants hG R₀.L} {ν : SettingNumbers} {κ mm aV0 aV1 B₃ εBF cloc : ℝ}
  {k n mM : ℕ} {ρ : RefNumbers} {α₀ α₁ E₀ : ℝ} {𝔫 : FluctNums} {𝒢 : StepGeometry hG R₀ P₀ ν κ mm aV0 aV1 B₃ εBF cloc k n mM} {𝒞 : StepCouplings ρ 𝒢 α₀ α₁ E₀}
  {Λ' : Finset (scaleGrid 𝒢.S (n + 1)).Idx} {tin tout : ℝ} {Aout B : 𝒢.Fld} {Y : Finset (scaleGrid 𝒢.S n).Idx}

/-- The restriction of `B + A^out` to the bonds of `Y` is `B + a_Y`, if `B` lies on the bonds of `Y`. -/
theorem cut_add_eq_add_cut (hbs : 𝒢.bs = bStarO 𝒢.S n) (hB : B ∈ SmallFd G (S₀ 𝒢.S n (innerBonds 𝒢 Λ') Y) tin) :
    WalkFamilies.cut (S₀ 𝒢.S n 𝒢.bs Y) (B + Aout) = B + WalkFamilies.cut (S₀ 𝒢.S n 𝒢.bs Y) Aout := by
  funext μ y
  simp only [WalkFamilies.cut, Pi.add_apply]
  split_ifs with h
  · rfl
  · rw [hB.2.1 μ y fun h' => h ⟨by rw [hbs]; exact h'.1.1, h'.2⟩, add_zero]

/-- **The field `B + a_Y` is a real field of the step**, and so is `B + A^out`. -/
theorem isRealField_add_cut (hbs : 𝒢.bs = bStarO 𝒢.S n) (hεf : 0 < 𝔫.εf) (hin : 𝒞.g * tin ≤ 𝔫.εf) (hout : 𝒞.g * tout ≤ 𝔫.εf)
    (hAout : Aout ∈ SmallFd G (bStarO 𝒢.S n \ innerBonds 𝒢 Λ') tout) (hB : B ∈ SmallFd G (S₀ 𝒢.S n (innerBonds 𝒢 Λ') Y) tin) :
    𝒢.IsRealField 𝒞.g 𝔫.εf (B + WalkFamilies.cut (S₀ 𝒢.S n 𝒢.bs Y) Aout) ∧ 𝒢.IsRealField 𝒞.g 𝔫.εf (B + Aout) := by
  have h1 : 𝒢.IsRealField 𝒞.g 𝔫.εf (B + Aout) := isRealField_add hbs hεf hin hout hAout ⟨hB.1, fun μ y hy => hB.2.1 μ y fun h' => hy h'.1, hB.2.2⟩
  exact ⟨cut_add_eq_add_cut (Aout := Aout) hbs hB ▸ FluctStep.cut_real h1 𝒞.g_pos hεf Y, h1⟩

/-- **The field `B + a_Y` agrees with `B + A^out` on the bonds of `Y`.** -/
theorem agreeOn_add_cut (hbs : 𝒢.bs = bStarO 𝒢.S n) (hAout : Aout ∈ SmallFd G (bStarO 𝒢.S n \ innerBonds 𝒢 Λ') tout) (B : 𝒢.Fld) :
    𝒢.AgreeOn (gset 𝒢.S n Y) (B + WalkFamilies.cut (S₀ 𝒢.S n 𝒢.bs Y) Aout) (B + Aout) := fun μ x hx hx' => by
  refine congrArg (B μ x + ·) ?_
  by_cases h : (μ, x) ∈ 𝒢.bs
  · exact ite_eq_left ⟨h, hx, hx'⟩
  · exact (ite_eq_right fun h' => h h'.1).trans (hAout.2.1 μ x fun h' => h (hbs ▸ h'.1)).symm

end Field

end CoreLean.WilsonLoop

end
