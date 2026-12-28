module

public import CoreLean.RemEf
public import CoreLean.RemUnitBack
public import CoreLean.RemActionReal

@[expose] public section

/-! # `E_f = Ẽ` at the `𝔤`-valued `A`

The input `hreal` of `EfF_eq_Et`: at a `𝔤`-valued `A` with `g‖A‖` small, `B' = B'(gA)` is `𝔤`-valued
(`Bprime_mem_lie`), so are the rows `ΛB'` (`constraintRow_mem_lie`), hence `E_f = E_g` (`EfF_eq_EgF`); and
`E_g = −½g⁻²uQuad + g⁻²gBracket` (`EgF_eq`) with the action expansion at the critical solution (`action_gfun_at`, the
layer norm of `ΛB'` at most `‖B'‖`), the unit form at the background (`unitForm_eq_uQuad`, `CB` supported on `𝖻'` and
`𝔤`-valued), `⟨H₁ΛCgA, 𝐉⟩ = 0` (`prop:action-fluctuation`) and the symmetry of `Δ₁` on the lifts (`gammaOp_symm`,
`lift_lieC`).
* `Cmap_mem_lie`, `ChartFacts.forms`, `EfF_real`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedUnit

open Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge RetainedVariational MultiscaleAverages
  LatticePaths RelativeAverage AxialReference WalkLocal BlockFormDirichlet PairConcrete RemainderLocal
  CompressedInverse SequenceOperators ConcretePairing SFBounds

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ
local notation "logM" => (fun W : Matˣ => LogM (W : Mat))

/-- **The forms at the background** from the facts at a chart for the block size `M₁`: the unit form is `uQuad` on the `𝔤^c`-valued
functions on the bonds of the setting, and `Δ₁` is symmetric on the lifts. -/
theorem ChartFacts.forms {hG : G.LieInput} {S : SeqDom} {n m₁ : ℕ} {hm : m₁ ≤ S.mM}
    {Ω : Set (Tor (ellT (oldSeq (reblockOf S m₁ hm) n).L (oldSeq (reblockOf S m₁ hm) n).mT))}
    {U : Config N (SequenceAverages.N0 (oldSeq S n))} {α₀ a₄ B_H C₆ a₅ B₅ : ℝ}
    {d : RetainedCriticalSolutionData (S := oldSeq (reblockOf S m₁ hm) n) hG U α₀ a₄ B_H C₆ Ω} (hd : ChartFacts d a₅ B₅)
    (hj : n < S.k) {rM : ℝ} (σ : CoordSetting G (r0 (hS S) rM) (hS S) S.mT S.k n) (hbO : ∀ b ∈ σ.bset, b ∈ bO S n)
    (hWide : S.IsWide Ω) :
    (∀ B : Form1 N (nn (hS S) S.mT S.k n), (∀ ν z, (ν, z) ∉ σ.bset → B ν z = 0) → (∀ ν z, B ν z ∈ G.lieC) →
      unitForm hG S n Ω U (current (PairConcrete.aC (oldSeq S n)) hG U) σ B = uQuad hG S n Ω σ U B) ∧
    ∀ x y, pairForm1 (aC (oldSeq S n)) (retainedCriticalLiftOne (S := oldSeq S n) (ΩD := Ω) hG U x)
        (GammaOp (S := oldSeq S n) hG Ω U (retainedCriticalLiftOne (S := oldSeq S n) (ΩD := Ω) hG U y)) =
      pairForm1 (aC (oldSeq S n)) (retainedCriticalLiftOne (S := oldSeq S n) (ΩD := Ω) hG U y)
        (GammaOp (S := oldSeq S n) hG Ω U (retainedCriticalLiftOne (S := oldSeq S n) (ΩD := Ω) hG U x)) := by
  -- the same facts at the block size of `S`
  have hK : IsUnit (CompressedInverse.ckern (SequenceOperators.piF1 hG ((oldSeq S n).ef ⁻¹' Ω))
      (WalkLocal.dirichletG1Operator hG Ω U (current (PairConcrete.aC (oldSeq S n)) hG U))) :=
    (congrArg (fun T => IsUnit (CompressedInverse.ckern (SequenceOperators.piF1 hG ((oldSeq S n).ef ⁻¹' Ω)) T))
      (g1Operator_reblock hG S n m₁ hm U (current (aC (oldSeq S n)) hG U) Ω)).mp hd.fine
  letI : Fintype (retainedLayerBonds (oldSeq S n) Ω) := instFintypeElemLBondRetainedLayerBonds (oldSeq S n) Ω
  have hL₀ : IsUnit (kerLin (ι := retainedLayerBonds (oldSeq S n) Ω) (V := lieCE hG)
      (WalkLocal.retainedLayerGreenKernel (S := oldSeq S n) hG U
        (WalkLocal.dirichletG1 (S := oldSeq (reblockOf S m₁ hm) n) hG Ω U
          (current (aC (oldSeq S n)) hG U)) (ΩD := Ω))) := hd.layer
  have hL : IsUnit (kerLin (ι := retainedLayerBonds (oldSeq S n) Ω) (V := lieCE hG)
      (WalkLocal.retainedLayerGreenKernel (S := oldSeq S n) hG U
        (WalkLocal.dirichletG1 (S := oldSeq S n) hG Ω U (current (aC (oldSeq S n)) hG U)) (ΩD := Ω))) := by
    rw [← g1_reblock hG S n m₁ hm U (current (aC (oldSeq S n)) hG U) Ω]
    exact hL₀
  have hRD : ∀ ν : LBond (oldSeq S n) → Mat, SFBounds.RsD (oldSeq S n) hG (fun _ => True) logM U 1
      ((oldSeq S n).ef ⁻¹' Ω) (Ds1L (PairConcrete.aC (oldSeq S n)) U
        (WalkLocal.dirichletH1 (S := oldSeq S n) hG Ω U (current (PairConcrete.aC (oldSeq S n)) hG U) ν)) = 0 := fun ν => by
    have h : SFBounds.RsD (oldSeq S n) hG (fun _ => True) logM U 1
      ((oldSeq S n).ef ⁻¹' Ω) (Ds1L (PairConcrete.aC (oldSeq S n)) U
        (WalkLocal.dirichletH1 (S := oldSeq (reblockOf S m₁ hm) n) hG Ω U
          (current (PairConcrete.aC (oldSeq S n)) hG U) ν)) = 0 := RDs_H1_zero hG rfl hd.cur ν
    rw [← h1_reblock hG S n m₁ hm U (current (aC (oldSeq S n)) hG U) Ω]
    exact h
  have hΔ : ∀ A C : Form1 N (SequenceAverages.N0 (oldSeq S n)),
      pairForm1 (aC (oldSeq S n)) (dirichletDelta2 (S := oldSeq S n) hG Ω U (current (aC (oldSeq S n)) hG U) A) C =
        pairForm1 (aC (oldSeq S n)) A (dirichletDelta2 (S := oldSeq S n) hG Ω U
          (current (aC (oldSeq S n)) hG U) C) := fun A C =>
    (congrArg (fun T : Module.End ℂ (Form1 N (SequenceAverages.N0 (oldSeq S n))) =>
      pairForm1 (aC (oldSeq S n)) (T A) C = pairForm1 (aC (oldSeq S n)) A (T C))
      (delta2_reblock hG S n m₁ hm U (current (aC (oldSeq S n)) hG U) Ω)).mp (hd.symm A C)
  have hsize : 2 * S.L ≤ S.R * S.L ^ S.mM := by
    have h : 2 * S.L ≤ S.R * S.L ^ (S.mM - m₁) * S.L ^ m₁ := hd.size
    rwa [mul_assoc, ← pow_add, Nat.sub_add_cancel hm] at h
  exact ⟨fun B h1 h2 => unitForm_eq_uQuad hG S hj.le σ U hbO B hsize hWide h1 h2 hK hL hRD hd.qlie,
    fun x y => gammaOp_symm hG (oldSeq S n) U hd.inv.1 hd.inv.2.1 hΔ (lift_lieC (S := oldSeq S n) (Ω := Ω) hG U x) (lift_lieC (S := oldSeq S n) (Ω := Ω) hG U y)⟩

/-- **`E_f = Ẽ` at a `𝔤`-valued `A`** with `g‖A‖ ≤ a₈`, `‖B'‖ ≤ a₅` and `B_H‖B'‖ ≤ a₄`. -/
theorem EfF_real (hG : G.LieInput) (hGc : IsClosed G.mats) (S : SeqDom) (n m₁ : ℕ) (hm : m₁ ≤ S.mM)
    {Ω : Set (Tor (ellT (oldSeq (reblockOf S m₁ hm) n).L (oldSeq (reblockOf S m₁ hm) n).mT))} {rM : ℝ}
    (σ : CoordSetting G (r0 (hS S) rM) (hS S) S.mT S.k n)
    (U : Config N (SequenceAverages.N0 (oldSeq S n))) {α₀ a₄ B_H C₆ a₅ B₅ : ℝ}
    (d : RetainedCriticalSolutionData (S := oldSeq (reblockOf S m₁ hm) n) hG U α₀ a₄ B_H C₆ Ω)
    (hh : 1 ≤ hS S) (hmT : 1 ≤ S.mT) (hj : n < S.k) (hrM : 0 < rM)
    -- the chart of `prop:action-fluctuation` at the old sequence with the block size `M₁`
    (hd : ChartFacts d a₅ B₅)
    -- the real setting
    (hreal : σ.IsReal) {r : ℝ}
    (hLog : ∀ W : GLN, W ∈ G.carrier → ‖(W : Mat) - 1‖ ≤ r → (1 / Complex.I : ℂ) • LogM (W : Mat) ∈ G.lie)
    (hrMG : rM ≤ r / (16 * Lr (hS S))) {a8 : ℝ} (ha8 : (2 + 4 * Lr (hS S) ^ 3 * Cul (hS S) rM) * a8 ≤ a7 (hS S) rM)
    -- the background on the torus
    (hbO : ∀ b ∈ σ.bset, b ∈ bO S n)
    -- `⟨H₁ΛCB̃, 𝐉⟩ = 0` (`prop:action-fluctuation`, the last statement)
    (hWide : S.IsWide Ω)
    (hlin : ∀ B : Form1 N (nn (hS S) S.mT S.k n), (∀ ν z, B ν z ∈ G.lieC) →
      linPart (S := oldSeq (reblockOf S m₁ hm) n) (Ω := Ω) hG U
        (constraintRowL (reblockOf S m₁ hm) n (σ.Cmap B)) = 0)
    (g : ℝ) (A : Form1 N (nn (hS S) S.mT S.k n)) (hA : ∀ μ x, A μ x ∈ G.lie) (hAn : ‖(g : ℂ) • A‖ ≤ a8)
    (hBH : 0 ≤ B_H) (hb5 : ‖Bprime σ ((g : ℂ) • A)‖ ≤ a₅) (hb4 : B_H * ‖Bprime σ ((g : ℂ) • A)‖ ≤ a₄) :
    EfF hG S n m₁ hm σ U d g A = -(1 / 2) * ((g : ℂ) ^ 2)⁻¹ * uQuad hG S n Ω σ U (σ.Cmap ((g : ℂ) • A)) +
      ((g : ℂ) ^ 2)⁻¹ * gBracket hG S n m₁ hm σ U d (σ.Cmap ((g : ℂ) • A)) := by
  obtain ⟨hU, hsymm⟩ := hd.forms hj σ hbO hWide
  have hgA : ∀ ν z, ((g : ℂ) • A) ν z ∈ G.lie := fun ν z => by
    simpa only [Pi.smul_apply] using G.smul_mem_lie (hA ν z) g
  have hB'g : ∀ ν z, Bprime σ ((g : ℂ) • A) ν z ∈ G.lie :=
    Bprime_mem_lie σ hh hmT hj hG hGc hreal hLog hrM hrMG ha8 hgA hAn
  have hrow : ∀ c, constraintRowL (ΩD := Ω) S n (Bprime σ ((g : ℂ) • A)) c ∈ G.lie :=
    constraintRow_mem_lie S n hB'g
  have hEf := EfF_eq_EgF hG S n m₁ hm σ U d g A (fun c => G.lie_subset_lieC (hrow c))
  rw [hEf]
  have hlay := layerNorm_constraintRow_le (Ω := Ω) S n (Bprime σ ((g : ℂ) • A))
  have hAF := action_gfun_at (S := oldSeq (reblockOf S m₁ hm) n) hG d hd.conf hd.crit_on hd.func hd.cur hd.inv
    hd.fine hd.layer hd.wideDom hd.size hd.covQ hd.qlie hd.symm (constraintRowL S n (Bprime σ ((g : ℂ) • A))) hrow (hlay.trans hb5)
    ((mul_le_mul_of_nonneg_left hlay hBH).trans hb4)
  have hCg : ∀ ν z, σ.Cmap ((g : ℂ) • A) ν z ∈ G.lie := Cmap_mem_lie σ hh hmT hj hG hGc hreal hLog hrM hrMG hgA
  have hunit := hU (σ.Cmap ((g : ℂ) • A)) (fun ν z hb => Cmap_support σ _ hb) (fun ν z => G.lie_subset_lieC (hCg ν z))
  have hzero := (linPart_reblock (Ω := Ω) hG S n m₁ hm U (constraintRowL S n (σ.Cmap ((g : ℂ) • A)))).symm.trans
    (hlin ((g : ℂ) • A) (fun ν z => G.lie_subset_lieC (hgA ν z)))
  exact EgF_eq hG S n m₁ hm σ U d g A hAF hunit hzero hsymm

end RetainedUnit
end CoreLean
