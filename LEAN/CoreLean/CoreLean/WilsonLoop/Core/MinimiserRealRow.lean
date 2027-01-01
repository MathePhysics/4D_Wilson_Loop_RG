module

public import CoreLean.RetainedBackgroundMovedDataRegular
public import CoreLean.RetainedSupportCriticalCovariance
public import CoreLean.RetainedSupportDataLocality
public import CoreLean.WilsonLoop.Core.LinearisedMoveAverages
public import CoreLean.WilsonLoop.Core.MinimiserDerivativeRow

/-!
# The minimiser at a real row

Let `φ` be the background field of a base `(V₀, U)` on a support, and let `B` be a small real row.
Then the configuration `c(B) = (e^{ia₀φ(B)}U)^w` is critical for the data `e^{iB}V₀`, and these
data and the averages of `c(B)` are regular.  Together with a second background field at `c(B)`
these are the properties of a real row (Core, `lem:complex-minimisers`, `thm:background-field`).

## Main statements

* `CoreLean.RetainedVariational.exists_isRealRow`: the properties of a real row.

## References

* Core `thm:background-field`, `lem:problem-covariance`, `def:regular-data`.
-/

@[expose] public section

noncomputable section

namespace CoreLean.RetainedVariational

open Lattices SeqDom SequenceIndex SequenceAverages SequenceOperators PairConcrete WalkLocal
  LatticePaths RetainedSmallField RetainedGauge Filter BlockFormDirichlet
open scoped Matrix.Norms.L2Operator Topology

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- **The properties of a real row** (Core, `thm:background-field`, `lem:problem-covariance`): the
configuration at a small real row `B` has them, if the transformation of the gauged move has values
in `G`, the configuration is a field of the data `e^{iB}V₀`, and there is a second background field
at it. -/
theorem exists_isRealRow [CompactSpace G.carrier] [ConnectedSpace G.carrier] (hG : G.LieInput)
    {L : ℕ} (hL : 3 ≤ L) :
    ∃ c C : ℝ, 0 < c ∧ 1 ≤ C ∧
      ∀ S : SeqDom, S.L = L → 2 ≤ S.mT → 2 * S.L ≤ S.R * S.L ^ S.mM →
      ∀ (Ω : Set (Tor (ellT S.L S.mT))) (Z : Set (Site (SequenceAverages.N0 S))),
      S.IsWide Ω → SupportCollar S (S.ef ⁻¹' Ω) → S.ef ⁻¹' Ω ⊆ Z →
      ∀ (U : Config N (SequenceAverages.N0 S)) (V₀ : LBond S → (Matrix (Fin N) (Fin N) ℂ)ˣ)
        (ε : ℝ), 0 ≤ ε → ε ≤ c → LatticeKappa.IsGField G U →
      RetainedBaseFieldBounds (S := S) hG Z U c → (∀ c, V₀ c ∈ G.carrier) →
      RegularDataOn S Ω V₀ ε →
      ∀ (φ : (LBond S → Matrix (Fin N) (Fin N) ℂ) → Form1 N (SequenceAverages.N0 S)) (r B₆ : ℝ),
      0 ≤ B₆ → IsLandauFamilyOn S hG Ω V₀ U r B₆ φ →
      ∀ B ∈ rowPolydisc G (LBond S) r, ‖B‖ ≤ ε → B₆ * ‖B‖ ≤ c →
      (∀ x, gaugedTransform S U (aC S • φ B) x ∈ G.carrier) →
      restrictSupport S (S.ef ⁻¹' Ω) (gaugedConfig S U (aC S • φ B)) ∈
        SupportedDataFibre S (S.ef ⁻¹' Ω) (retainedBackgroundMovedData V₀ B) →
      (∃ (ρ B₆ : ℝ) (ψ : (LBond S → Matrix (Fin N) (Fin N) ℂ) →
          Form1 N (SequenceAverages.N0 S)), 0 < ρ ∧
        IsLandauFamilyOn S hG Ω (retainedBackgroundMovedData V₀ B)
          (gaugedConfig S U (aC S • φ B)) ρ B₆ ψ ∧
        ∀ μ, ∀ x ∈ bondsOf (S.ef ⁻¹' Ω) μ, ∀ δ : LBond S → Matrix (Fin N) (Fin N) ℂ,
          (∀ c, δ c ∈ G.lie) → ∀ᶠ t : ℝ in 𝓝 0,
            (constraintChartMove S U (φ (B + t • δ)) μ x : Matrix (Fin N) (Fin N) ℂ) =
              constraintChartMove S (gaugedConfig S U (aC S • φ B))
                (ψ (WilsonLoop.layerRows (retainedBackgroundMovedData V₀ (B + t • δ))
                  (retainedBackgroundMovedData V₀ B))) μ x) →
      IsRealRow hG Ω U V₀ φ (C * ε) B := by
  have hcx : G.carrier ≤ G.complexified := G.carrier_le_complexified
  have hGc : IsClosed G.mats := G.isClosed_mats
  by_cases hodd : Odd L
  swap
  · exact ⟨1, 1, one_pos, le_rfl, fun S hS ↦ absurd (hS ▸ S.L_odd) hodd⟩
  obtain ⟨R₀, hR₀⟩ : ∃ R : SeqDom, R.L = L := ⟨SeqDom.torus L hodd hL, rfl⟩
  have hh : 1 ≤ hS R₀ := by have := L_eq R₀; omega
  obtain ⟨cR, C, hcR, hC, hreg⟩ := retained_background_moved_data_regular_on G hGc L
  obtain ⟨cQ, hcQ, hcone⟩ := exists_qGood1_of_plaquettes G hG hGc (hS R₀) hh
  have hN : (0 : ℝ) < Real.sqrt N := Real.sqrt_pos.2 (by exact_mod_cast NeZero.pos N)
  have hL₀ : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  obtain ⟨κ, hκ⟩ : ∃ κ : ℝ, κ = (L : ℝ) ^ 2 * ((L : ℝ) ^ 3 * (11 + 2560 * N)) := ⟨_, rfl⟩
  have hκ₀ : 0 < κ := by rw [hκ]; positivity
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = min cR (min (1 / (512 * Real.sqrt N)) (cQ / κ)) := ⟨_, rfl⟩
  have hc₀ : 0 < c := by rw [hc]; positivity
  have hcR' : c ≤ cR := hc ▸ min_le_left _ _
  have hcN : c ≤ 1 / (512 * Real.sqrt N) := hc ▸ (min_le_right _ _).trans (min_le_left _ _)
  have hcκ : κ * c ≤ cQ :=
    (le_div_iff₀' hκ₀).1 (hc ▸ (min_le_right _ _).trans (min_le_right _ _))
  refine ⟨c, C, hc₀, by linarith only [hC], ?_⟩
  intro S hSL hmT hRM Ω Z hW hcollar hΩZ U V₀ ε hε hεc hU hUb hV₀ hVreg φ r B₆ hB₆ hφ B hB hBε hBc hw
    hdata hcentre
  subst hSL
  have hSh : hS S = hS R₀ := by have h₁ := L_eq S; have h₂ := L_eq R₀; omega
  have hRM' : S.L ≤ S.R * S.L ^ S.mM := (Nat.le_mul_of_pos_left _ (by decide)).trans hRM
  have hreal := hφ.real B hB
  have hφn : backgroundFieldNorm U (φ B) ≤ c :=
    (hφ.complex B ⟨fun c ↦ G.lie_subset_lieC (hB.1 c), hB.2⟩).backgroundFieldNorm_le.trans hBc
  obtain ⟨-, hregB⟩ := hreg S rfl hRM Ω hW V₀ ε hε (hεc.trans hcR') hVreg hV₀ B hBε hB.1
  -- the data of the configuration
  have hdata' : ∀ c ∈ retainedLayerBonds S Ω, retainedBackgroundMovedData V₀ B c =
      layerData S (gaugedConfig S U (aC S • φ B)) c := by
    intro c hcΩ
    rw [← retainedLayerBonds_image_preimage S Ω] at hcΩ
    rw [← hdata c hcΩ]
    exact support_layerData_local S hcollar hRM _ _
      (fun i x hx ↦ support_config_value_on S (S.ef ⁻¹' Ω) _ i x hx) c hcΩ
  refine ⟨hw, ?_, hdata', hregB, fun l i k x hp hcorner ↦ ?_, hcentre⟩
  · -- the configuration before the gauge transformation is critical
    obtain ⟨α, hα⟩ : ∃ α : ℝ, α = (S.L : ℝ) ^ 3 * (c + (10 + 2560 * N) * c) := ⟨_, rfl⟩
    have hα₀ : 0 ≤ α := by rw [hα]; positivity
    have hLα : (S.L : ℝ) ^ 2 * α ≤ cQ := by
      refine le_of_eq_of_le ?_ hcκ
      rw [hα, hκ]; ring
    have hVb : RetainedBaseFieldBounds (S := S) hG Z (AverageHolo.moveC U (aC S • φ B)) α := by
      rw [hα]
      exact retainedBaseFieldBounds_moveC hG hcx hRM' (by omega) hU hc₀.le hcN hc₀.le hcN hUb
        hreal.mem_lie hφn
    have hVG : LatticeKappa.IsGField G (AverageHolo.moveC U (aC S • φ B)) := fun μ x ↦ by
      have h₁ : (aC S • φ B) μ x ∈ G.lie :=
        G.smul_mem_lie (hreal.mem_lie μ x) (SequenceAverages.a0 S)
      exact G.carrier.mul_mem (RelativeAverage.exp_mem_of_lie G h₁) (hU μ x)
    have hgood := hcone S hSh hmT (S.ef ⁻¹' Ω) hcollar hRM
      (supportedConfigValue S (S.ef ⁻¹' Ω)
        (restrictSupport S (S.ef ⁻¹' Ω) (AverageHolo.moveC U (aC S • φ B))))
      (supportedConfigValue_isGField S G _ _ fun b ↦ hVG b.1.1 b.1.2) α hα₀ hLα
      (fun i μ ν x _ hx ↦ by
        rcases Nat.lt_or_ge S.k i with hi | hi
        · have h₁ : x ∈ S.toDomSeq.Ω i := S.mem_toDomSeq_Ω.2 hx.1.1
          rw [S.toDomSeq.Ω_empty hi] at h₁
          exact absurd h₁ (Set.notMem_empty x)
        · rw [plaq_restrict_eq' S (S.ef ⁻¹' Ω) _ ⟨hx.1.2, hx.2.1.2, hx.2.2.1.2, hx.2.2.2.2⟩]
          exact hs_plaq_sub_one_le_of_baseFieldBounds hΩZ hVb hi hx)
    have hcrit := hreal.supportedCriticalField.gauge_of_qGood1 hcollar hRM
      (fun b ↦ hgood b.1.1 b.2.1 (crd S b.1.1 b.1.2.1) b.1.2.2 (by
        rw [RetainedInteriorStraddling.levelPoint_step S b.2.1, levelPoint_crd S b.2.1 b.2.2.1]
        exact b.2.2.2.1))
      (gaugedTransform S U (aC S • φ B)) hw
    have he : gaugeSupportedConfig S (S.ef ⁻¹' Ω) (gaugedTransform S U (aC S • φ B))
        (restrictSupport S (S.ef ⁻¹' Ω) (AverageHolo.moveC U (aC S • φ B))) =
          restrictSupport S (S.ef ⁻¹' Ω) (gaugedConfig S U (aC S • φ B)) := by
      funext b
      have h₁ := support_config_value_on S (S.ef ⁻¹' Ω) (AverageHolo.moveC U (aC S • φ B)) b.1.1 b.1.2
        b.2
      simp only [gaugeSupportedConfig, restrictSupport, gaugedConfig, Config.gauge] at h₁ ⊢
      rw [h₁]
    rwa [he] at hcrit
  · rw [← retained_support_data_plaquette_eq S Ω hW hRM _ _ hdata' l i k x hp hcorner]
    exact hregB l i k x hp hcorner

end CoreLean.RetainedVariational
