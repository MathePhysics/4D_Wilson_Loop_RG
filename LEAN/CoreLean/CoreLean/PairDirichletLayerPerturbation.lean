module

public import CoreLean.PairDirichletLayerInverse
public import CoreLean.PairDirichletFirstOrderInverse

@[expose] public section

/-! The first-order Dirichlet correction in the scaled layer block. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom SmallFieldBlocks SFBounds SmallFieldDecay
  SequenceAverages SequenceIndex SequenceOperators ConcretePairing BlockFormDirichlet
open PairConcrete
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {S : SeqDom}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "RM" => ((S.R * S.L ^ S.mM : ℕ) : ℝ)
local notation "logM" => fun W : Matˣ => LogM (W : Mat)
local notation "Green[" hG "," V "," ΩD "]" =>
  GsD S hG (fun _ => True) logM V 1 (S.ef ⁻¹' ΩD) (PairConcrete.aC_ne S)
set_option quotPrecheck false in
local notation "block[" y "]" => Blk S.toDomSeq (S.toDomSeq.sc (y : Bp S).1) y.1

theorem fineAveragingWeight_eq_of_mem_block {y : Bp S} {x : Fine}
    (hx : x ∈ block[y]) (ρ σ : ℝ) (base : Bp S) :
    fineAveragingWeight S ρ σ base x =
      Real.exp (ρ * dB S y base) * (a0 S * aB S y) ^ σ := by
  obtain ⟨hsc, hbc⟩ := sc_mem_blk S.toDomSeq y.2 hx
  simp only [fineAveragingWeight, vectorBlockSpacing, dB, aB, hsc, hbc]

theorem scaledLayerAverageGreenEntry_sub (V : Config N (SequenceAverages.N0 S))
    (F H : Module.End ℂ Forms) (c p : LBond S) (Z : Mat) :
    scaledLayerAverageGreenEntry S V (F - H) c p Z =
      scaledLayerAverageGreenEntry S V F c p Z - scaledLayerAverageGreenEntry S V H c p Z := by
  classical
  simp [scaledLayerAverageGreenEntry, map_sub, smul_sub]
/-- The first-order perturbation of each scaled layer entry for a small
supported current. -/
theorem retained_dirichlet_Gpi_scaled_layer_entry_sub_le {G : GaugeGroup N} (hG : G.LieInput)
    {ΩD : Set (Tor (ellT S.L S.mT))} {U V : Config N (SequenceAverages.N0 S)}
    {r ρ β₀ ε B₀ Bβ B'₀ B'β c C γ α K : ℝ}
    (hPBounds : PhysicalPropagatorBounds hG ΩD U V r β₀ ε B₀ Bβ B'₀ B'β)
    (hUnit : RetainedPropagatorInvertible hG ΩD V)
    (hr : 0 ≤ r) (hρ : 0 ≤ ρ) (hρr : ρ ≤ (r / 2) / 8)
    (hScale : 4 * Real.log S.L ≤ ((r / 2) / 8) * RM)
    (hSum : ∀ y : Bp S,
      (∑ p : Bp S, Real.exp (-((r / 2 - 2 * ((r / 2) / 8)) * dB S y p))) ≤ c)
    (hRM : 8 * (S.L : ℝ)^2 ≤ RM) (hRM' : 18 * (S.L : ℝ) ≤ RM)
    (hTrans : ∀ p : Bp S, VectorBlockTransports S V p C)
    (hC : 1 ≤ C) (hB₀ : 0 ≤ B₀) (hBβ : 0 ≤ Bβ) (hB'₀ : 0 ≤ B'₀)
    (hε : 0 ≤ ε) (hε₀ : ε ≤ β₀) (hε₁ : ε ≤ 1)
    (hWide : WideDom S (S.ef ⁻¹' ΩD)) (hU : LatticeKappa.IsGField G U)
    (X : Forms) (hα : 0 ≤ α) (hαs : 32 * (S.L : ℝ) * α ≤ 1)
    (hReg : RegCovFieldOn S (nearD S (S.ef ⁻¹' ΩD)) U X α)
    (hMove : V = AverageHolo.moveC U (truncD S (S.ef ⁻¹' ΩD) X))
    (J : Forms) (hγ : 0 ≤ γ) (hV : ∀ i x, V i x ∈ G.complexified)
    (hJ : ∀ i x, J i x ∈ G.lieC)
    (hJw : ∀ (p : Bp S) i x, x ∈ block[p] → (a0 S * aB S p)^3 * ‖J i x‖ ≤ γ)
    (hSmall : dirichletFirstOrderCoefficient S ρ α C B₀ Bβ B'₀ c * γ ≤ 1 / 2)
    (hK : 0 ≤ K)
    (hRow : ∀ (A : Forms) (q : ℕ × Fine × Fin 4), q ∈ QB S →
      ‖Qat S V A q‖ ≤ K * (((S.L : ℝ) ^ q.1) ^ 4)⁻¹ *
        ∑ b ∈ Bq S q.1 q.2.1 q.2.2, ‖A b.2 b.1‖)
    (b p : LBond S) (Z : Mat) :
    let d : Data S N := ⟨fun _ => True, logM, V, J, 1, S.ef ⁻¹' ΩD⟩
    let q := dirichletFirstOrderCoefficient S ρ α C B₀ Bβ B'₀ c * γ
    let B := (S.L : ℝ) ^ (4 : ℝ) * B₀ * c
    ‖scaledLayerAverageGreenEntry S V (dirichletGpi S hG d) b p Z -
      scaledLayerAverageGreenEntry S V Green[hG,V,ΩD] b p Z‖ ≤
      (192 * (N : ℝ) * K ^ 2 * averagingWeightLoss S ρ ^ 2 * (2 * q * B)) *
        Real.exp (-(ρ * dB S (layerInitialCenter b) (layerInitialCenter p))) * ‖Z‖ := by
  intro d q B
  let D := dirichletGpi S hG d - Green[hG,V,ΩD]
  have hc : 0 ≤ c := (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le).trans
    (hSum (layerInitialCenter p))
  have hq : 0 ≤ q := mul_nonneg
    (dirichletFirstOrderCoefficient_nonneg S hα (zero_le_one.trans hC) hB₀ hBβ hB'₀ hc) hγ
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  rw [← scaledLayerAverageGreenEntry_sub]
  refine scaledLayerAverageGreenEntry_le S V D hK (by positivity) hρ hRM' hRow ?_ b p Z
  intro base A M hM hA i x
  have hSrc (y : Bp S) (j : Fin 4) (z : Fine) (hz : z ∈ block[y]) :
      Real.exp (ρ * dB S y base) * ‖A j z‖ ≤ (a0 S * aB S y)^(-3 : ℝ) * M := by
    have h := hA j z
    rw [fineAveragingWeight_eq_of_mem_block hz, Real.rpow_ofNat] at h
    have hs : 0 < a0 S * aB S y := mul_pos (a0_pos S) (aB_pos S y)
    rw [show (-3 : ℝ) = -(3 : ℝ) by norm_num, Real.rpow_neg hs.le, Real.rpow_ofNat]
    apply (le_inv_mul_iff₀ (pow_pos hs 3)).mpr
    calc
      _ = (Real.exp (ρ * dB S y base) * (a0 S * aB S y)^3) * ‖A j z‖ := by ring
      _ ≤ M := h
  have hDiff := (retained_dirichlet_Gpi_of_small_current hG hPBounds hUnit
    hr hρ hρr hScale hSum hRM hTrans hC hB₀ hBβ hB'₀ hε hε₀ hε₁ hWide hU
    X hα hαs hReg hMove J hγ hV hJ base hJw hSmall).2 A M hM hSrc |>.2
  change dirichletWeightedFieldNorm V ρ base (D A) ≤ (2 * q * B) * M at hDiff
  let y : Bp S := ⟨bc S.toDomSeq x, bc_mem_detB S x⟩
  have hx : x ∈ block[y] := mem_blk_bc S x
  rw [fineAveragingWeight_eq_of_mem_block hx, Real.rpow_one]
  exact ((dirichletWeightedFieldNorm_le_iff V ρ base (D A)).mp hDiff).1 y i x hx

end

end CoreLean.WalkLocal
