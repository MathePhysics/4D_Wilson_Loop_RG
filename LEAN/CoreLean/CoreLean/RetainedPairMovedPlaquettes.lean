module

public import CoreLean.RetainedPairDiscTransport
public import CoreLean.RetainedFluctuationPropagatorRegionalPlaquettes

@[expose] public section

/-! Plaquette control for the truncated moved field of a retained pair. -/

namespace CoreLean.WalkLocal

open Lattices LatticePaths LatticeKappa SeqDom SequenceAverages SequenceIndex
  BlockHolonomies SmallFieldBlocks SFBounds PairConcrete
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {S : SeqDom} {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Cfg" => Config N (SequenceAverages.N0 S)
local notation "Torus" => Tor (ellT S.L S.mT)

/-- The moved configuration has the scaled operator-norm plaquette
bound on the Dirichlet collar and at every positive scale. -/
def RetainedPairMovedPlaquettes (ΩD : Set Torus) (U : Cfg) (X : Forms) : Prop :=
  let D := S.ef ⁻¹' ΩD
  let V := AverageHolo.moveC U (truncD S D X)
  (∀ j ≤ S.k, PlaqBound V (S.toDomSeq.Ω j ∩ nearD S D)
    ((1 / 4 : ℝ) * (a0 S / sp S.L S.k j)^2)) ∧
  (∀ j, 0 < j → j ≤ S.k → PlaqBound V (S.toDomSeq.Ω j)
    ((1 / 4 : ℝ) * (a0 S / sp S.L S.k j)^2))

/-- The actual truncated relative displacement preserves the required
plaquette bounds from the regional background assumptions. -/
theorem retained_pair_moved_plaquettes (hG : G.LieInput) (ΩD : Set Torus)
    (hWide : WideDom S (S.ef ⁻¹' ΩD)) (U : Cfg) (hU : IsGField G U)
    (X : Forms) {α εp : ℝ} (hα : 0 ≤ α) (hεp : 0 ≤ εp)
    (hX : ∀ i x, x ∈ nearD S (S.ef ⁻¹' ΩD) → X i x ∈ G.lieC)
    (hReg : RegCovFieldOn S (nearD S (S.ef ⁻¹' ΩD)) U X α)
    (hP : ∀ j ≤ S.k, PlaqBoundHS U (S.toDomSeq.Ω j ∩ nearD S (S.ef ⁻¹' ΩD))
      (εp * (a0 S / sp S.L S.k j)^2))
    (hεsmall : Real.sqrt N * εp ≤ 1 / 512) (hαsmall : (S.L : ℝ)^2 * α ≤ 1 / 512) :
    RetainedPairMovedPlaquettes ΩD U X := by
  let D := S.ef ⁻¹' ΩD
  let V := AverageHolo.moveC U (truncD S D X)
  let Xp := (aC S)⁻¹ • truncD S D X
  obtain ⟨hRegp,_,_,hMove⟩ := retained_pair_disc_truncation hG D U hU X hα hWide hReg hX
  have hRel : RegCovFieldOn S Set.univ U (retainedPairDiscRelative S Xp 1) α := by
    simpa only [retainedPairDiscRelative,one_smul] using hRegp
  have hMove' : retainedPairDiscField S U Xp 1 = V := by
    simpa only [one_smul] using hMove 1
  have hNear (j : ℕ) (hj : j ≤ S.k) : PlaqBound V (S.toDomSeq.Ω j ∩ nearD S D)
      ((1 / 4 : ℝ) * (a0 S / sp S.L S.k j)^2) := by
    have h := (retained_pair_disc_plaquettes_on U hU Xp 1 (nearD S D)
      hα hεp hRel hP hεsmall hαsmall j hj).2
    rwa [hMove'] at h
  refine ⟨hNear,?_⟩
  intro j hj hk
  have hSite (x : Site (SequenceAverages.N0 S)) (hx : x ∈ S.toDomSeq.Ω j) :
      x ∈ S.toDomSeq.Ω j ∩ nearD S D :=
    ⟨hx,mem_nearD_of_mem (hWide.hwide x (S.Ω_anti hj (S.mem_toDomSeq_Ω.mp hx))).1⟩
  intro i k x hik hx
  exact hNear j hk i k x hik ⟨hSite x hx.1,hSite _ hx.2.1,hSite _ hx.2.2.1,hSite _ hx.2.2.2⟩

end

end CoreLean.WalkLocal
