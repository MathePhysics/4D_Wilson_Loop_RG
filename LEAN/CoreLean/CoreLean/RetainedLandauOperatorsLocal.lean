import CoreLean.RetainedLandauOperatorsLocalGeometry
import CoreLean.PairDirichletLevelData

/-! The local quadratic vertex for a regular pair on a wide domain. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom SequenceAverages SequenceIndex MultiscaleAverages SmallFieldBlocks
  SFBounds BlockFormDirichlet BlockFormDirichlet.LayerBump PairConcrete CompressedInverse
  SequenceOperators SequenceSymmetry
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N]
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Forms[" S "]" => Form1 N (SequenceAverages.N0 S)
local notation "logM" => fun W : Matˣ => LogM (W : Mat)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2300000 in
-- Apply the regional quadratic bounds before restricting to the determining blocks.
/-- A uniform quadratic vertex bound on the `5L` neighbourhood of the evaluation block. -/
theorem retained_landau_quadratic_vertex_of_wide_regular (G : GaugeGroup N) (hGc : IsClosed G.mats)
    (hG : G.LieInput) (hconn : IsConnected (G.carrier : Set Matˣ)) (L : ℕ) (hL : 3 ≤ L) :
    ∃ a C : ℝ, 0 < a ∧ 0 ≤ C ∧ ∀ S : SeqDom, S.L = L → 21 * S.L ≤ S.R →
      (∀ l, 4 * hS S + 4 ≤ nn (hS S) S.mT S.k l) →
      ∀ {ΩD : Set (Tor (ellT S.L S.mT))}, WideDom S (S.ef ⁻¹' ΩD) →
      ∀ (U : Config N (SequenceAverages.N0 S)) (α₀ : ℝ), 0 ≤ α₀ →
        LatticeKappa.IsGField G U →
        S.toDomSeq.RegWide G S.mM U α₀ (dirichletRegularSites S ΩD) →
      ∀ (X : Forms[S]) (α₁ : ℝ), 0 ≤ α₁ → RegCovFieldOn S (nearD S (S.ef ⁻¹' ΩD)) U X α₁ →
        (∀ i x, x ∈ nearD S (S.ef ⁻¹' ΩD) → X i x ∈ G.lieC) →
        (S.L : ℝ)^S.mM * α₀ + α₁ ≤ a →
      ∀ J : Forms[S],
        let V := AverageHolo.moveC U (truncD S (S.ef ⁻¹' ΩD) X)
        let d : Data S N := ⟨fun _ => True, logM, V, J, 1, S.ef ⁻¹' ΩD⟩
        let F := dirichletGpi S hG d
        UnitG' S hG d → UnitMD S hG d →
        IsUnit (ckern (piF1 hG d.ΩD)
          (DeltaAD S hG d.inN d.log d.U d.aa d.ΩD (aC_ne S) - dirichletDeltaPi S hG d)) →
        IsUnit (kerLin (ι := retainedLayerBonds S ΩD) (V := lieCE hG)
          (retainedLayerGreenKernel hG V F (ΩD := ΩD))) →
        ∀ γ : ℝ, 0 ≤ γ →
          (∀ c, c.ac ^ 3 * ‖dirichletHpiTransposeCurrent hG ΩD V J c‖ ≤ γ) →
          ∀ (y : Bp S) (i : Fin 4) (x : Site (SequenceAverages.N0 S)),
            x ∈ Blk S.toDomSeq (S.toDomSeq.sc y.1) y.1 →
          ∀ (A : Forms[S]) (M : ℝ), 0 ≤ M →
            (∀ (p : Bp S) j z, dB S y p ≤ 5 * S.L →
              z ∈ Blk S.toDomSeq (S.toDomSeq.sc p.1) p.1 → ‖A j z‖ ≤ M) →
            ‖dirichletDelta2 hG ΩD V J A i x‖ ≤ C * γ * (a0 S * aB S y)⁻¹ ^ 2 * M := by
  obtain ⟨δ, K, hδ, hK, hProbe⟩ := C2_single_le_of_small_level_data_uniform
    (N := N) ((L - 1) / 2) (by omega)
  obtain ⟨a, ha, hData⟩ := layerAverageLevelData_of_wide_regular G hGc hconn L hL hδ
  refine ⟨a, 48 * (N : ℝ) * K * (L : ℝ)^2, ha, by positivity, ?_⟩
  intro S hSL hR hn ΩD hWide U α₀ hα₀ hU hReg X α₁ hα₁ hX hXc hSmall J V d F
    hK₀ hKD hKπ hF γ hγ hCurrent y i x hx A M hM hA
  have hRM : 5 * (S.L : ℝ) ≤ ((S.R * S.L^S.mM : ℕ) : ℝ) := by
    exact_mod_cast (show 5 * S.L ≤ S.R by omega).trans
      (Nat.le_mul_of_pos_right _ (pow_pos S.Lpos _))
  have hBounds (c : LBond S) := hProbe S (by simp [hS, hSL]) V c hn hδ.le le_rfl
    (Classical.choice (hData S hSL hR hn hWide U α₀ hα₀ hU hReg X hXc α₁ hα₁ hX hSmall c))
  have hZero := dirichletHpiTransposeCurrent_zero hG ΩD V J hK₀ hKD hKπ hF
  simpa only [hSL] using retained_landau_quadratic_vertex_local hG ΩD V J
    (fun c => (hBounds c).1) hK hγ hRM hZero hCurrent
    (fun A' j z Z c m hm hA' => (hBounds c).2 A' j z Z m hm hA') y i x hx A M hM hA

end

end CoreLean.WalkLocal
