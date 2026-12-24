module

public import CoreLean.RetainedSupportedMinimalOrbitUniform

@[expose] public section

/-! The supported and torus minimiser statements at the same constants. -/

namespace CoreLean.RetainedVariational

open Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge RetainedAxialRepresentative
  WalkLocal LatticePaths BlockFormDirichlet LayerBump SupportCont SFBounds
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Fine[" S "]" => Site (SequenceAverages.N0 S)
local notation "Cfg[" S "]" => Config N (SequenceAverages.N0 S)
local notation "Torus[" S "]" => Tor (ellT (SeqDom.L S) (SeqDom.mT S))

omit [NeZero N] in
private theorem supported_torus_value (S : SeqDom) (U : Cfg[S]) :
    supportedConfigValue S Set.univ (restrictSupport S Set.univ U) = U := by
  funext i x
  exact support_config_value_on S Set.univ U i x ⟨Set.mem_univ _, Set.mem_univ _⟩

omit [NeZero N] in
private theorem supported_torus_regular (hG : G.LieInput) (S : SeqDom) (U : Cfg[S]) {α : ℝ}
    (h : SupportedRegularField S hG Set.univ (restrictSupport S Set.univ U) α) :
    RegularField S hG U α := by
  refine ⟨fun i x => h.1 ⟨(i, x), ⟨Set.mem_univ _, Set.mem_univ _⟩⟩, fun j hj => ⟨?_, ?_⟩⟩
  · intro i k x _ hp
    have hAt (y : Fine[S]) (hy : y ∈ S.ef ⁻¹' S.Ω j) : y ∈ Set.univ ∩ S.toDomSeq.Ω j :=
      ⟨Set.mem_univ _, S.mem_toDomSeq_Ω.mpr hy⟩
    have hP := (h.2 j hj).1 i k x ⟨hAt _ hp.1, hAt _ hp.2.1, hAt _ hp.2.2.1, hAt _ hp.2.2.2⟩
    rwa [supported_torus_value] at hP
  · intro i x hx hy
    have hStar : Six (PlaqIn (Set.univ : Set (Fine[S]))) i x := by
      intro k hk
      simp [PlaqIn]
    have hJ := (h.2 j hj).2 i x ⟨Set.mem_univ _, S.mem_toDomSeq_Ω.mpr hx⟩
      ⟨Set.mem_univ _, S.mem_toDomSeq_Ω.mpr hy⟩ hStar
    rwa [supported_torus_value] at hJ

omit [NeZero N] in
private theorem supported_torus_fibre (S : SeqDom) (V : LBond S → Matˣ) (U : Cfg[S])
    (hG : LatticeKappa.IsGField G U)
    (h : restrictSupport S Set.univ U ∈ SupportedDataFibre S Set.univ V) :
    U ∈ DataFibre S G V := by
  refine ⟨hG, ?_⟩
  funext c
  have he : S.ef (ynext S c.scale (initialFine S c) c.val.2.2) =
      S.bend c.scale c.val.2.1 c.val.2.2 := by
    rw [ef_ynext, ef_initialFine]
    rfl
  have hc : c ∈ retainedLayerBonds S (S.ef '' (Set.univ : Set (Fine[S]))) :=
    ⟨⟨initialFine S c, Set.mem_univ _, ef_initialFine S c⟩, ⟨_, Set.mem_univ _, he⟩⟩
  have hV := h c hc
  rwa [supported_torus_value] at hV

/-- On the full torus the supported outcome gives the same minimum,
critical orbit and cube bounds with the original constants. -/
theorem retained_supported_minimal_orbit_on_torus (hG : G.LieInput) (S : SeqDom)
    (hRM : 2 * S.L ≤ S.R * S.L ^ S.mM) {L m₁ R₂ : ℕ}
    {aV0 aV1 B₃ ε : ℝ} (h0 : 0 ≤ aV0) (V : LBond S → Matˣ) (C : ℝ → ℝ)
    (hOrbit : RetainedSupportedMinimalOrbitWithCoverAt hG S Set.univ L m₁ R₂ aV0 aV1 B₃ ε V C) :
    RetainedMinimalOrbitAt hG S L m₁ R₂ aV0 aV1 B₃ ε V C := by
  obtain ⟨U, hReg, hMin, hUnique, _, hCover⟩ := hOrbit
  let F := supportedConfigValue S Set.univ U
  have hUF : restrictSupport S Set.univ F = U := support_config_restrict S Set.univ U
  have hFReg : RegularField S hG F aV0 :=
    supported_torus_regular hG S F (hUF.symm ▸ hMin.2.1)
  have hFF : F ∈ DataFibre S G V := supported_torus_fibre S V F hFReg.1 (hUF.symm ▸ hMin.1)
  have hCollar : SupportCollar S (Set.univ : Set (Fine[S])) := fun _ _ _ _ => Set.mem_univ _
  obtain ⟨_, hBij, _, hMinEq⟩ :=
    retained_support_regular_action S hG Set.univ hCollar hRM V h0 F ⟨hFF, hFReg⟩
  refine ⟨F, supported_torus_regular hG S F (hUF.symm ▸ hReg), hMinEq.mpr (hUF.symm ▸ hMin), ?_, ?_⟩
  · intro X
    have hCritical := retained_support_critical_iff S hG Set.univ hCollar hRM X
    constructor
    · rintro ⟨hXF, hXR, hXC⟩
      have hR := hBij.1 (show X ∈ DataFibre S G V ∩ {U | RegularField S hG U aV0} from ⟨hXF, hXR⟩)
      obtain ⟨u, hu, hFix, hEq⟩ :=
        (hUnique (restrictSupport S Set.univ X)).mp ⟨hR.1, hR.2, hCritical.mp hXC⟩
      refine ⟨u, hu, hFix, ?_⟩
      have h := congrArg (supportedConfigValue S Set.univ) hEq
      change supportedConfigValue S Set.univ (restrictSupport S Set.univ X) =
        supportedConfigValue S Set.univ (restrictSupport S Set.univ (F.gauge u)) at h
      simpa only [supported_torus_value] using h
    · rintro ⟨u, hu, hFix, hEq⟩
      have hX : restrictSupport S Set.univ X = gaugeSupportedConfig S Set.univ u U := by rw [hEq]; rfl
      obtain ⟨hF, hReg', hCrit⟩ := (hUnique _).mpr ⟨u, hu, hFix, hX⟩
      have h := supported_torus_regular hG S X hReg'
      exact ⟨supported_torus_fibre S V X h.1 hF, h, hCritical.mpr hCrit⟩
  · unfold RetainedMinimalOrbitCoverAt
    dsimp only
    intro j hj B hCube hSide hSmall hTouch hRegion
    have h := hCover j hj B hCube hSide hSmall hTouch hRegion
    refine ⟨h.1 (fun _ _ => Set.mem_univ _), ?_⟩
    intro hFive hSmall' hRegion'
    exact h.2 hFive hSmall' (fun x hx => ⟨hRegion' x hx, Set.mem_univ _⟩)

/-- The full-support specialization keeps the uniform witnesses for the
separation, cutoffs and regularity coefficient. -/
theorem retained_supported_minimal_orbit_to_torus (hG : G.LieInput) {L m₁ R₁ : ℕ}
    (hR : 2 * L ≤ R₁) {ρs c₄ cBox Cpf c₅ a₅ cb CJ B₅ C₃ : ℝ} {C : ℝ → ℝ}
    (h : RetainedSupportedMinimalOrbitTheorem hG L m₁ R₁ ρs c₄ cBox Cpf c₅ a₅ cb CJ B₅ C₃ C) :
    RetainedMinimalOrbitTheorem hG L m₁ R₁ ρs c₄ cBox Cpf c₅ a₅ cb CJ B₅ C₃ C := by
  obtain ⟨R₂, aV0, aV1, B₃, hR₂, hρ, haV0, haV1, hB₃, hAllow, ha₄, hBlock, hBox, hPair,
    hBound, hCur, hPlaq, hMove, hField⟩ := h
  refine ⟨R₂, aV0, aV1, B₃, hR₂, hρ, haV0, haV1, hB₃, hAllow, ha₄, hBlock, hBox, hPair,
    hBound, hCur, hPlaq, hMove, ?_⟩
  intro S hSL hSm hRs hWalk V hV ε hε hε' hVReg
  have hRM : 2 * S.L ≤ S.R * S.L ^ S.mM := by
    have hRS : 2 * S.L ≤ S.R := by rw [hSL]; exact hR.trans (hR₂.trans hRs)
    exact hRS.trans (Nat.le_mul_of_pos_right _ (pow_pos S.Lpos _))
  have hW : RetainedSupportWideCollar S m₁ R₂ Set.univ := fun x hx _ _ => (hx (Set.mem_univ x)).elim
  exact retained_supported_minimal_orbit_on_torus hG S hRM haV0.le V C
    (hField S hSL hSm hRs hWalk Set.univ hW V hV ε hε hε' (fun j i k x hp _ => hVReg j i k x hp))

end

end CoreLean.RetainedVariational