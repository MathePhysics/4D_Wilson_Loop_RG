module

public import CoreLean.RemLocalIFinal
public import CoreLean.LAField

@[expose] public section

/-! # The field with parameters of a centre at the parameters `1`

BALABAN_CORE.tex, proof of `prop:localised-action`, "(i)": "At `q_b` and `s = (1, …, 1)` the field `𝓗°` is the function
`𝓗_n = 𝓗_n(𝔟)` of Definition `def:step-cubes`, as in the proof of that lemma, the function `𝓗_n(0)` vanishing because
`U_{n+1}` is critical for the old sequence". `param_one_centre`: in the setting of `remainder_local_i`, for the `A` whose
rows are small (`pf_small_eta`) the rows `𝔟(A)` are `𝔤^c`-valued and small in the sense of `prop:parameter-field` for every set of rows, and for every
centre `Y_𝔠 = Y_c(C)` with its parameter cubes `σ₀(C)` the difference `ℋ_n(1; 𝔟(A)) − ℋ_n(1; 0)` of the fields with
parameters is `𝓗(rows(A)) − 𝓗(0)` with the critical solution `𝓗` of the old sequence (`paramField_one_eq_critical`, as
in the proof of `remainder_local_i`, at the centre `Y_c(C)` in the place of that of a cube of the step).
* `param_one_centre`. -/

open scoped Matrix.Norms.L2Operator
open Filter Topology Metric

noncomputable section

namespace CoreLean
namespace RetainedUnit

open Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge RetainedVariational MultiscaleAverages
  LatticePaths RelativeAverage AxialReference WalkLocal BlockFormDirichlet PairConcrete RemainderLocal BlockPaths
  AverageHolo ParamExp WalkFamilies WalkBridge

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

section Final

variable (S : SeqDom) (n mw : ℕ) (hmw' : mw ≤ (oldSeq S n).mM) (hC : RetainedBaseCells (oldSeq S n) mw)

local notation "TT" => WalkFamilies.walkSeq S n mw hmw' hC

/-- **The field with parameters of a centre at the parameters `1`** (see the module documentation). -/
theorem param_one_centre {md : ℕ} (hmd : md ≤ S.mM)
    {ΩD : Set (Tor (ellT (oldSeq (reblockOf S md hmd) n).L (oldSeq (reblockOf S md hmd) n).mT))} (hG : G.LieInput) {rM : ℝ}
    (σ : CoordSetting G (r0 (hS S) rM) (hS S) S.mT S.k n)
    (U : Config N (SequenceAverages.N0 (oldSeq S n))) {α₀ a₄ B_H C₆ : ℝ}
    (d : RetainedCriticalSolutionData (S := oldSeq (reblockOf S md hmd) n) hG U α₀ a₄ B_H C₆ ΩD)
    [NeZero (SequenceAverages.N0 (oldSeq S n))]
    (g : ℝ)
    -- the walk sequence and the families of `prop:parameter-field`
    {hM : 12 ≤ (TT).L ^ (TT).mM} {hR : 12 * (TT).L ≤ (TT).R}
    (hD : GridDirichlet (TT) hM hR ΩD) [Fact (S.IsWide ΩD)] {RW : ℕ}
    {IH I0 IT : Type} {ωH : IH → RWalk hD RW}
    {KH : IH → Quad (TT) N → (LBond (TT) → Mat) →L[ℂ] Form1 N (SequenceAverages.N0 (TT))}
    {ω0 : I0 → RWalk hD RW}
    {K0 : I0 → Quad (TT) N → (LBond (TT) → Mat) →L[ℂ] Form1 N (SequenceAverages.N0 (TT))}
    {ωT : IT → RWalk hD RW}
    {KT : IT → Quad (TT) N → (Form2 N (SequenceAverages.N0 (TT)) × Form0 N (SequenceAverages.N0 (TT)) ×
      Form1 N (SequenceAverages.N0 (TT))) →L[ℂ] Form1 N (SequenceAverages.N0 (TT))}
    {κ₁ β B δ θ ccube cE γ : ℝ} {RX : ℕ} {c₁₂ C₁₉ a₃ a₅ : ℝ}
    (hPF : ∀ Yc, PFConclusions hG S.mM n Yc κ₁ β B δ θ ccube cE γ RX ωH KH ω0 K0 ωT KT c₁₂ C₁₉ a₃ a₅)
    {κp : ℝ} (hκ1 : 1 ≤ κp) (hκ₁ : κp < κ₁) (hmn : S.mM + n ≤ (TT).mT + (TT).k)
    (hnn : ∀ l, 4 * hS S + 4 ≤ nn (hS S) S.mT S.k l)
    -- the background quadruple and the expansions of `prop:parameter-field`(i) there
    (U' : Config N (SequenceAverages.N0 (TT)))
    (v : Form1 N (SequenceAverages.N0 (TT)) × Form2 N (SequenceAverages.N0 (TT)) ×
      Form0 N (SequenceAverages.N0 (TT)) × Form1 N (SequenceAverages.N0 (TT)))
    (hUe : (Quad.move U' v).U = U) (hv : LieCQuad G v) (hskew : ∀ μ ν x, v.2.1 μ ν x = -v.2.1 ν μ x)
    (hadm : WalkFamilies.Admissible hD RW (QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β) Set.univ (Quad.move U' v))
    (hexpH : IsWalkExpansion KH (Quad.move U' v)
      (LinearMap.toContinuousLinearMap (hpiD hG ((TT).ef ⁻¹' ΩD) (Quad.move U' v))))
    (hHid : hpiD hG ((TT).ef ⁻¹' ΩD) (Quad.move U' v) =
      dirichletHpi (S := TT) hG ΩD (Quad.move U' v).U (Quad.move U' v).J)
    (Inv : (LBond (TT) → Mat) →L[ℂ] (LBond (TT) → Mat))
    (hexp0 : IsWalkExpansion K0 (Quad.move U' v)
      ((LinearMap.toContinuousLinearMap (SFBounds.GsD (TT) hG (fun _ => True)
        (fun W : (Matrix (Fin N) (Fin N) ℂ)ˣ => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (Quad.move U' v).U 1
        ((TT).ef ⁻¹' ΩD) (PairConcrete.aC_ne (TT)))).comp
        ((LinearMap.toContinuousLinearMap (QseqStar (TT) (fun _ => True)
          (fun W : (Matrix (Fin N) (Fin N) ℂ)ˣ => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (Quad.move U' v).U)).comp
          Inv)))
    (hH0id : ∀ ν, dirichletH0 (S := TT) hG ΩD (Quad.move U' v).U ν = SFBounds.GsD (TT) hG (fun _ => True)
      (fun W : (Matrix (Fin N) (Fin N) ℂ)ˣ => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (Quad.move U' v).U 1
      ((TT).ef ⁻¹' ΩD) (PairConcrete.aC_ne (TT)) (QseqStar (TT) (fun _ => True)
        (fun W : (Matrix (Fin N) (Fin N) ℂ)ˣ => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (Quad.move U' v).U
        (Inv (projD hG (TT) ν))))
    (hexpT : IsWalkExpansion KT (Quad.move U' v)
      ((LinearMap.toContinuousLinearMap (gtD hG ((TT).ef ⁻¹' ΩD) (Quad.move U' v))).comp
        (LinearMap.toContinuousLinearMap (fSource (Quad.move U' v).U))))
    (hTid : gtD hG ((TT).ef ⁻¹' ΩD) (Quad.move U' v) =
      retainedSecondProjectedGreen (S := TT) hG ΩD (Quad.move U' v).U (Quad.move U' v).J)
    (hJ : (Quad.move U' v).J = current (PairConcrete.aC (TT)) hG (Quad.move U' v).U)
    (hsrc : retainedTripleSource (Quad.move U' v).U v.2 = current (PairConcrete.aC (TT)) hG (Quad.move U' v).U)
    (hcrit : retainedSecondProjectedGreen (S := TT) hG ΩD (Quad.move U' v).U
      (current (PairConcrete.aC (TT)) hG (Quad.move U' v).U) (current (PairConcrete.aC (TT)) hG (Quad.move U' v).U) = 0)
    (hγ0 : 0 ≤ γ)
    -- the size of the rows (`pf_small_eta`)
    {η : ℝ} (hη : 0 < η)
    (hηc : ∀ x : ℝ, 0 ≤ x → x < η → Real.exp (112 * κ₁) * x ≤ c₁₂ ∧ C₁₉ * Real.exp (16 * κ₁) * x ≤ min a₄ a₅ ∧
      C₁₉ * Real.exp (112 * κ₁) * (5 * ((TT).L : ℝ) ^ (4 : ℕ) * ((TT).L : ℝ) ^ (2 * β) * γ *
        (C₁₉ * Real.exp (16 * κ₁) * x) + (C₁₉ * Real.exp (16 * κ₁) * x) ^ (2 : ℕ)) ≤ a₄ ∧
      C₁₉ * Real.exp (112 * κ₁) * (5 * ((TT).L : ℝ) ^ (4 : ℕ) * ((TT).L : ℝ) ^ (2 * β) * γ *
        (C₁₉ * Real.exp (16 * κ₁) * x) + (C₁₉ * Real.exp (16 * κ₁) * x) ^ (2 : ℕ)) + C₁₉ * Real.exp (16 * κ₁) * x <
        min a₃ (2 * a₄)) :
    ∀ A : Form1 N (nn (hS S) S.mT S.k n),
      retainedLinearisingLayerNorm (S := oldSeq S n) Set.univ (fun _ => 1)
        (rowsProj (ι := retainedLayerBonds (oldSeq S n) Set.univ) hG (constraintRowL S n (Bprime σ ((g : ℂ) • A)))) < η →
      (∀ c, rowsAll (S := TT) (rowsProj (ι := retainedLayerBonds (oldSeq S n) Set.univ) hG
        (constraintRowL S n (Bprime σ ((g : ℂ) • A)))) c ∈ G.lieC) ∧
      (∀ Z : Set (Tor (ellT (TT).L (TT).mT)), Real.exp (112 * κ₁) * retainedTripleSetLayerNorm Z (fun _ => 1)
        (rowsOf Z (rowsAll (S := TT) (rowsProj (ι := retainedLayerBonds (oldSeq S n) Set.univ) hG
          (constraintRowL S n (Bprime σ ((g : ℂ) • A)))))) ≤ c₁₂) ∧
      ∀ C : Finset (Tor (ellT (TT).L (TT).mT)),
        (paramField hG S.mM n (centreYc S n mw hmw' hC C) (centreSigma0 S n mw hmw' hC hmn C) ωH KH ω0 K0 ωT KT a₃ a₅
          (extendParam (centreSigma0 S n mw hmw' hC hmn C) fun _ => 1) (Quad.move U' v)
          (rowsOf (ZSigma hD S.mM n (centreYc S n mw hmw' hC C) (centreSigma0 S n mw hmw' hC hmn C))
            (rowsAll (S := TT) (rowsProj (ι := retainedLayerBonds (oldSeq S n) Set.univ) hG
              (constraintRowL S n (Bprime σ ((g : ℂ) • A))))))).val -
        (paramField hG S.mM n (centreYc S n mw hmw' hC C) (centreSigma0 S n mw hmw' hC hmn C) ωH KH ω0 K0 ωT KT a₃ a₅
          (extendParam (centreSigma0 S n mw hmw' hC hmn C) fun _ => 1) (Quad.move U' v)
          (rowsOf (ZSigma hD S.mM n (centreYc S n mw hmw' hC C) (centreSigma0 S n mw hmw' hC hmn C)) 0)).val =
        retainedCriticalSolution (S := oldSeq (reblockOf S md hmd) n) d
            (rowsProj (ι := retainedLayerBonds (oldSeq S n) ΩD) hG
              (constraintRowL S n (Bprime σ ((g : ℂ) • A)))) -
          retainedCriticalSolution (S := oldSeq (reblockOf S md hmd) n) d 0 := by
  classical
  haveI : Fact ((TT).IsWide ΩD) := ⟨isWide_oldSeq (S := S) n Fact.out⟩
  have hRMT : 2 * (TT).L ≤ (TT).R * (TT).L ^ (TT).mM :=
    le_trans (by have := hR; omega) (Nat.le_mul_of_pos_right (TT).R (pow_pos (TT).Lpos (TT).mM))
  obtain ⟨d', hd', -⟩ := critData_cast hG (T := TT) hUe (chartReblock hG S n d mw hmw')
  replace hd' := hd'.trans (criticalSolution_chartReblock hG S n d mw hmw')
  have hRd : min a₃ (2 * a₄) ≤ min a₃ (retainedLinearisingRadius (TT).L d'.c₄ d'.κ d'.κ' d'.B) :=
    min_le_min le_rfl d'.argument_small.le
  set rA : Form1 N (nn (hS S) S.mT S.k n) → (retainedLayerBonds (oldSeq S n) Set.univ → Mat) :=
    fun A => rowsProj hG (constraintRowL S n (Bprime σ ((g : ℂ) • A))) with hrA
  set b : Form1 N (nn (hS S) S.mT S.k n) → (LBond (TT) → Mat) := fun A => rowsAll (S := TT) (rA A) with hb
  have hnb : ∀ A : Form1 N (nn (hS S) S.mT S.k n),
      retainedLinearisingLayerNorm (S := oldSeq S n) Set.univ (fun _ => 1) (rA A) < η →
      ∀ Z : Set (Tor (ellT (TT).L (TT).mT)), 0 ≤ retainedTripleSetLayerNorm Z (fun _ => 1) (rowsOf Z (b A)) ∧
        retainedTripleSetLayerNorm Z (fun _ => 1) (rowsOf Z (b A)) < η := fun A hA Z =>
    ⟨layerNorm_nonneg' Z _, (tripleLayerNorm_rowsOf_le (S := TT) Z (rA A)).trans_lt hA⟩
  have hblie : ∀ A c, b A c ∈ G.lieC := fun A c => rowsProj_mem hG _ _
  refine fun A hAρ => ⟨hblie A, fun Z => (hηc _ (hnb A hAρ Z).1 (hnb A hAρ Z).2).1, fun C => ?_⟩
  have hσ₀eq := centreSigma0_coe S n mw hmw' hC hmn C
  have hZ : (paramField hG S.mM n (centreYc S n mw hmw' hC C) (centreSigma0 S n mw hmw' hC hmn C) ωH KH ω0 K0 ωT KT
      a₃ a₅ (extendParam (centreSigma0 S n mw hmw' hC hmn C) fun _ => 1) (Quad.move U' v)
      (rowsOf (ZSigma hD S.mM n (centreYc S n mw hmw' hC C) (centreSigma0 S n mw hmw' hC hmn C)) (b A))).val =
      retainedCriticalSolution d' (rowsProj (ι := retainedLayerBonds (oldSeq S n) ΩD) hG
        (constraintRowL S n (Bprime σ ((g : ℂ) • A)))) := by
    obtain ⟨-, h5, h4, hr⟩ := hηc _ (hnb A hAρ _).1 (hnb A hAρ _).2
    exact paramField_one_eq_critical hG (hPF (centreYc S n mw hmw' hC C)) (by linarith only [hκ1, hκ₁]) hmn hRMT hnn
      (centreSigma0 S n mw hmw' hC hmn C) hσ₀eq U' v hv hskew (hadm.mono (Set.subset_univ _)) hexpH hHid Inv
      hexp0 hH0id hexpT hTid hJ hsrc hcrit d' _ (fun c => hblie A c.val) h5 h4
      (hr.trans_le hRd) hγ0
  have hZ0 : (paramField hG S.mM n (centreYc S n mw hmw' hC C) (centreSigma0 S n mw hmw' hC hmn C) ωH KH ω0 K0 ωT
      KT a₃ a₅ (extendParam (centreSigma0 S n mw hmw' hC hmn C) fun _ => 1) (Quad.move U' v)
      (rowsOf (ZSigma hD S.mM n (centreYc S n mw hmw' hC C) (centreSigma0 S n mw hmw' hC hmn C))
        (0 : LBond (TT) → Mat))).val = retainedCriticalSolution d' 0 := by
    have hz0 : retainedTripleSetLayerNorm (ZSigma hD S.mM n (centreYc S n mw hmw' hC C)
        (centreSigma0 S n mw hmw' hC hmn C)) (fun _ => 1)
        (rowsOf (ZSigma hD S.mM n (centreYc S n mw hmw' hC C) (centreSigma0 S n mw hmw' hC hmn C))
          (0 : LBond (TT) → Mat)) ≤ 0 :=
      (retainedTripleSetLayerNorm_le _ _ _ le_rfl).2 fun c => by
        show _ * ‖(0 : LBond (TT) → Mat) c.val‖ ≤ 0
        rw [Pi.zero_apply, norm_zero, mul_zero]
    have hz := le_antisymm hz0 (layerNorm_nonneg' _ _)
    obtain ⟨-, h5, h4, hr⟩ := hηc _ le_rfl hη
    rw [← hz] at h5 h4 hr
    exact paramField_one_eq_critical hG (hPF (centreYc S n mw hmw' hC C)) (by linarith only [hκ1, hκ₁]) hmn hRMT hnn
      (centreSigma0 S n mw hmw' hC hmn C) hσ₀eq U' v hv hskew (hadm.mono (Set.subset_univ _)) hexpH hHid Inv
      hexp0 hH0id hexpT hTid hJ hsrc hcrit d' _ (fun _ => (GaugeGroup.mem_lieCSubmodule hG).1 (zero_mem _)) h5 h4
      (hr.trans_le hRd) hγ0
  rw [hZ, hZ0, hd']
  rfl

end Final

end RetainedUnit
end CoreLean
