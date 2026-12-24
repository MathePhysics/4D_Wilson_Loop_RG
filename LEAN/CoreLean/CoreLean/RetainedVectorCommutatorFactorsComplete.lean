module

public import CoreLean.RetainedVectorCommutatorFactorAllL2
public import CoreLean.RetainedVectorCommutatorFactorFDHolder
public import CoreLean.RetainedVectorCommutatorFactorMixedHolder
public import CoreLean.RetainedWalkUnitsCutoff

@[expose] public section

/-! Clause (iii) of the vector commutator lemma at the physical cube. -/
namespace CoreLean.WalkLocal

open Lattices SeqDom WalkBridge SequenceAverages SequenceOperators PairConcrete SFBounds SmallFieldBlocks ConcretePairing
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {S : SeqDom} {N : ℕ} [NeZero N]
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "logM" => fun W : Matˣ => LogM (W : Mat)

set_option maxHeartbeats 4200000 in
/-- The full symmetry, pointwise, Hölder and block L² assertions of the
physical localized vector factor, all at the same clipped inverse. -/
theorem retained_vector_factor_estimates {G : GaugeGroup N} (hG : G.LieInput)
    (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R)
    {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)
    {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD)
    {q : (toScales S hM hR).Idx} (hqD : (toDomainsDirichlet S hM hR hD).InD q)
    (U V W : Config N (SequenceAverages.N0 S))
    {c_sf δ Ch β β₀ ε B₀ Bβzero Bβ B'₀ B'β B'βzero : ℝ}
    (hδ : 0 ≤ δ) (hCh : 1 ≤ Ch) (hβ : 0 ≤ β) (hβ₀ : β ≤ β₀) (hβ₁ : β ≤ 1) (hε : 0 ≤ ε) (hε₁ : ε ≤ 1)
    (hB₀ : 0 ≤ B₀) (hBβzero : 0 ≤ Bβzero) (hBβ : 0 ≤ Bβ) (hB'₀ : 0 ≤ B'₀) (hB'β : 0 ≤ B'β) :
    let hq := inD_of_inDdir S hM hR hD hqD
    let T := cubeT hM hR hq hme heM
    let Ω := cubeSmallFieldDomain hM hR hme heM (r := 0) hq ΩD
    let D := T.ef ⁻¹' Ω
    let c := cubeC hM hR (q := q)
    let h := hWDir S hM hR hD q
    let K : Module.End ℂ Forms := GsD T hG (fun _ => True) logM U 1 D (aC_ne T)
    RetainedWalkCubeLocalGeometry hM hR hme heM hq ΩD →
    RetainedWalkCubeTransport U V q.1 c c_sf →
    RetainedWalkCubeLeibniz U q.1 c →
    RetainedWalkCubeFirstDifferences U ΩD q.1 c →
    (∀ b κ z, ‖walkCubeCutoffDifference b κ h z‖ ≤ Ch / sM S q.1) →
    (∀ b d κ ν z, S.ef z ∈ ΩD →
      ‖walkCubeCutoffDifference b κ (walkUnitRealCutoffDifference d ν h) z‖ ≤ Ch / (sM S q.1)^2) →
    (∀ y p : Bp S, y.1 ∈ tcube S q.1 c 0 → p.1 ∈ tcube S q.1 c 0 →
      RetainedWalkCubeNeighbourhood q.1 c δ Ch y p ∧ RetainedWalkCubeProducts U V q.1 h Ch y p) →
    (∀ ν z, z ∈ nearD T D → U ν z = W ν z) →
    (∀ ν z, z ∉ nearD T D → (W ν z : Mat) ∈ Matrix.unitaryGroup (Fin N) ℂ) →
    CubeSmallFieldOperatorAgreement (S := T) hG D U W →
    RetainedPropagatorInvertible (S := T) hG Ω W →
    VectorPhysicalPropagatorClaims (S := T) hG Ω V W δ β₀ ε B₀ Bβ B'₀ B'β →
    VectorPhysicalPropagatorClaims (S := T) hG Ω V W δ 0 ε B₀ Bβzero B'₀ B'βzero →
    RetainedVectorFactorEstimates (G := G) (S.ef ⁻¹' ΩD) U q.1 c h K Ch δ β ε B₀ Bβzero Bβ B'₀ B'β := by
  intro hq T Ω D c h K hGeo hTransport hLeib hDiff hFirst hSecond hBlocks hUW hW hOp hInv hPhys hZero
  have hSymm := retained_vector_factor_symmetry (S := T) hG Ω U W h hInv hOp
  have hLap (z : Fine) (hz : S.ef z ∈ ΩD) :
      ‖WalkCommutators.lapF (aC S) (fun t => (h t : ℂ)) z‖ ≤ 4 * Ch / (sM S q.1)^2 :=
    (retained_walk_unit_cutoff_laplacian h z (fun i => hSecond false true i i z hz)).trans_eq (by ring)
  have hh (z : Fine) : |h z| ≤ 1 := by
    have H := (toDomainsDirichlet S hM hR hD).pu_mem q (WalkBridge.lift S z)
    exact (abs_of_nonneg H.1).trans_le H.2
  refine ⟨hSymm.1, hSymm.2, ?_⟩
  intro y p hy hp Q ι _ Λ b κ d ν DF FD DFD
  obtain ⟨hNear, hProd⟩ := hBlocks y p hy hp
  have hNearP := (hBlocks p p hp hp).1
  have hNearRev := (hBlocks p y hp hy).1
  constructor
  · intro hΛ
    have hPt := retained_vector_factor_pointwise hG hM hR hme heM hD hqD V U W hδ hB₀ hCh
      hGeo hLeib hFirst hLap hUW hOp hPhys y p hy hp hNear hNearP ι Λ hΛ b κ
    refine ⟨hPt, ?_, ?_⟩
    · intro ζ hζ M
      exact ⟨retained_vector_factor_DF_holder hG hM hR hme heM hq hGeo hδ hCh hβ hβ₁ hβ₀ hB₀ hBβ
        hUW hOp hPhys hTransport hLeib hDiff h hh hFirst hSecond y p hy hp hNear hProd ζ hζ ι Λ
        (fun i => (hΛ i).2) b κ,
        retained_vector_factor_FD_holder hG hM hR hme heM hq hGeo hδ hCh hβ hβ₁ hβ₀ hB₀ hBβ hB'β
          hUW hOp hPhys hTransport hLeib hDiff h hh hFirst y p hy hp hNear hNearP hProd ζ hζ ι Λ hΛ b κ⟩
    · intro g hg M
      exact retained_vector_factor_block_l2 hG hM hR hme heM hD hqD U W hδ hB₀ hCh
        hGeo hLeib hFirst hSecond hUW hW hOp hPhys.blockL2 hSymm.2 y p hy hp hNear hNearRev hNearP
        ι Λ hΛ g hg b d κ ν
  · intro hΛ
    refine ⟨?_, ?_⟩
    · exact retained_vector_factor_DFD_pointwise hG hM hR hme heM hq hGeo hδ hCh hε hε₁ hB₀ hBβzero hB'₀
        hUW hOp hPhys hZero hLeib h hh hFirst y p hy hp hNear hNearP hProd ι Λ hΛ b d κ ν
    · intro hβε ζ hζ
      exact retained_vector_factor_DFD_holder hG hM hR hme heM hq hGeo hδ hCh hβ hβ₀ hε hβε hB₀ hBβ hB'₀ hB'β
        hUW hOp hPhys hTransport hLeib hDiff h hh hFirst hSecond y p hy hp hNear hNearP hProd ζ hζ ι Λ hΛ b d κ ν

end

end CoreLean.WalkLocal
