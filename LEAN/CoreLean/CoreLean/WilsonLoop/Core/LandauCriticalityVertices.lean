module

public import CoreLean.WilsonLoop.Core.BlochVertexProjection
public import CoreLean.WilsonLoop.Core.ChainAverageStencil
public import CoreLean.WilsonLoop.Core.FibreSymbolGramInverse
public import CoreLean.WilsonLoop.Core.LandauSystemTranslation

/-!
# The vertices of the projection onto the kernel of the linearised average

Supplement `S-sec:symbols` ("Symbols": "inverses, projections ... are taken fibrewise"),
`S-lem:top-taylor` (i).  The criticality map `F₂(X) = Π(X) J(X)` contains the orthogonal projection
`Π(X) = 1 - Q(X)ᵀ(Q(X)Q(X)ᵀ)⁻¹Q(X)` onto the kernel of the linearised average `Q(X)`
(`chainAverageAt`), as a function of the field `X` of the fine lattice.  This file gives the fibre
symbols of its vertices at the Bloch waves, at every pair of labels (`HasBlochVertexFibresAlong`):

* `Q(X)` is one decimated bond-local stencil on all the large tori
  (`exists_isDecimatedBondLocalStencil_chainAverageAtL`), so its vertices have them
  (`hasBlochVertexFibresAlong_of_isDecimatedBondLocalStencil`);
* `Q(0)` has a continuous symbol `q(p)`, onto at every momentum, so that `(Q(0)Q(0)ᵀ)⁻¹` has the
  continuous symbol `(q(p)q(p)^*)⁻¹` (`HasFibreSymbol.ringInverse_comp_adjoint`);
* the rule for the projections onto the kernels on the reading everywhere
  (`HasBlochVertexSymbolsOn.starProjection_ker`).

## Main statements

* `ZeroCouplingSetting.exists_hasFibreSymbol_chainAverageAt_zero`: the symbol of `Q(0)`, which
  commutes with the translations (`isIntertwiningMap_chainAverageAt_zero`).
* `ZeroCouplingSetting.exists_hasBlochVertexFibresAlong_chainAverageAtL`: the vertices of `Q(X)`.
* `ZeroCouplingSetting.exists_hasBlochVertexFibresAlong_starProjection_ker_chainAverageAt`:
  **the vertices of `Π(X)`**.

## References

* Supplement (`BALABAN_SUPPLEMENT.tex`) `S-sec:symbols` ("Symbols"), `S-lem:top-taylor` (i).
* Core `def:operators`(i), `def:minimal`(i).
-/

@[expose] public section

open Filter Representation
open scoped Matrix.Norms.L2Operator LinearMap.ModuleTopology

noncomputable section

namespace CoreLean.WilsonLoop.ZeroCouplingSetting

open GaugeGroup
open scoped TowerAction

attribute [local instance] AddAction.prodSnd

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {L : ℕ}
  (P : ZeroCouplingSetting G L)

local notation "h𝔤" => G.lieInput_of_compactSpace
local notation "𝔤ᵣ" => LieSpace.realForm h𝔤
local notation "𝔤ᶜ" => G.lieCSubmodule h𝔤
local notation "cellForm " D:max => RealForm.piLp (fun _ : D ↦ 𝔤ᵣ) 2

/-- **The fibre symbol of the linearised average at `0`** (Supplement `S-sec:symbols`, "Symbols"):
`Q(0) = L^{-2(n+1)} Q_{n+1}(1)` (`chainAverageAt_zero`) has along the chain a symbol, continuous,
periodic and onto at every momentum (`exists_hasFibreSymbol_seqComp_chainLevelStep_one`). -/
theorem exists_hasFibreSymbol_chainAverageAt_zero (n : ℕ) :
    ∃ q : EuclideanSpace ℝ (Fin 4) → (Fin 4 × (Fin 4 → Fin (L ^ (n + 1 - 0))) → 𝔤ᶜ) →ₗ[ℂ]
        (Fin 4 × (Fin 4 → Fin (L ^ (n + 1 - (n + 1)))) → 𝔤ᶜ),
      HasFibreSymbol atTop (fun m ↦ P.towerBondChart n m 0 (Nat.zero_le _))
        (fun m ↦ P.towerBondChart n m (n + 1) le_rfl)
        (fun m ↦ (cellForm (Fin 4 × Site (P.levelSize n m 0))).extendHom
          (cellForm (Fin 4 × Site (P.levelSize n m (n + 1)))) (P.chainAverageAt n m 0)) q ∧
      Continuous q ∧ MomentumPeriodic q ∧ ∀ p, Function.Surjective (q p) := by
  obtain ⟨q, hq, hcont, hper, hsurj⟩ :=
    P.exists_hasFibreSymbol_seqComp_chainLevelStep_one n (n + 1) le_rfl
  have hL : (((L ^ (2 * (n + 1)) : ℕ) : ℝ)⁻¹ : ℝ) ≠ 0 :=
    inv_ne_zero (Nat.cast_ne_zero.2 (pow_ne_zero _ P.odd_L.pos.ne'))
  set r := ((L ^ (2 * (n + 1)) : ℕ) : ℝ)⁻¹
  refine ⟨fun p ↦ (r : ℂ) • q p, ?_, hcont.const_smul (r : ℂ),
    fun ℓ hℓ p ↦ congrArg ((r : ℂ) • ·) (hper ℓ hℓ p), fun p y ↦ ?_⟩
  · convert hq.smul (r : ℂ) using 2 with m
    rw [chainAverageAt_zero, map_smul, ← Complex.coe_smul]
    rfl
  · obtain ⟨x, hx⟩ := hsurj p ((r : ℂ)⁻¹ • y)
    exact ⟨x, by rw [LinearMap.smul_apply, hx, smul_inv_smul₀ (Complex.ofReal_ne_zero.2 hL)]⟩

/-- **The linearised average at `0` commutes with the translations of the top lattice**
(`chainAverageAt_translation_apply`). -/
theorem isIntertwiningMap_chainAverageAt_zero (n m : ℕ) :
    (P.levelBondRep n m (.id _) 0).IsIntertwiningMap (P.levelBondRep n m (.id _) (n + 1))
      (P.chainAverageAt n m 0) :=
  ⟨fun g A ↦ by simpa only [map_zero] using P.chainAverageAt_translation_apply g 0 A⟩

/-- **The vertices of the linearised average have fibre symbols at the Bloch waves** (Supplement
`S-sec:symbols`, "Symbols", `S-eq:vertex-symbols`), at every pair of labels: along the chain
`X ↦ Q(e^{iX})` is one decimated bond-local stencil
(`exists_isDecimatedBondLocalStencil_chainAverageAtL`,
`hasBlochVertexFibresAlong_of_isDecimatedBondLocalStencil`). -/
theorem exists_hasBlochVertexFibresAlong_chainAverageAtL (n : ℕ) :
    ∃ g₁ g₁' g₁₀ g₂, HasBlochVertexFibresAlong (V' := 𝔤ᶜ) (W' := 𝔤ᶜ) (Z' := 𝔤ᶜ) atTop
      (fun m ↦ P.towerBondChart n m 0 (Nat.zero_le _))
      (fun m ↦ P.towerBondChart n m (n + 1) le_rfl)
      (fun m ↦ P.towerBondChart n m 0 (Nat.zero_le _))
      (fun m ↦ cellForm (Fin 4 × Site (P.levelSize n m 0)))
      (fun m ↦ cellForm (Fin 4 × Site (P.levelSize n m (n + 1))))
      (fun m ↦ RealForm.pi fun _ : Fin 4 × Site (P.levelSize n m 0) ↦ 𝔤ᵣ)
      (fun m _ ↦ P.chainAverageAtL n m) g₁ g₁' g₁₀ g₂ := by
  obtain ⟨m', hS⟩ := P.exists_isDecimatedBondLocalStencil_chainAverageAtL n
  exact ⟨_, _, _, _, hasBlochVertexFibresAlong_of_isDecimatedBondLocalStencil
    (s := 1) (s' := 1) (L₀ := 1) (L := L ^ (n + 1))
    (ι₀ := fun _ ↦ id) (ι := fun m ↦ P.towerTranslationHom n m 0)
    (P.tendsto_chainScales_cellNum n (n + 1)) (fun _ ↦ one_mul _)
    (fun m ↦ P.pow_mul_cellNum_eq_levelSize n m 0 (Nat.zero_le _))
    (fun _ ↦ AddAction.FundamentalChart.isAffineIntOver_refl _)
    (fun _ ↦ AddAction.FundamentalChart.isAffineIntOver_refl _)
    (fun m ↦ (P.towerChart_isAffineIntChart n m 0 _).prodSnd_isAffineIntOver _)
    (.of_forall fun _ z ↦ by simp)
    (.of_forall fun _ z ↦ P.towerTranslationHom_intCast (Nat.zero_le _) z)
    (contDiffAt_referenceStencilCoeff _ _ (P.analyticAt_chainAverageAtL n m').contDiffAt)
    (hS.mono fun _ hm _ ↦ hm) 𝔤ᵣ 𝔤ᵣ 𝔤ᵣ⟩

/-- **The vertices of the projection onto the kernel of the linearised average have fibre symbols
at the Bloch waves** (Supplement `S-sec:symbols`, "Symbols": "inverses, projections ... are taken
fibrewise"), at every pair of labels: by the rule for the projections onto the kernels of a
covariant family (`HasBlochVertexSymbolsOn.starProjection_ker`) on the reading everywhere, from the
vertices of `Q(X)`, the symbol `q(p)` of `Q(0)` and the symbol `(q(p)q(p)^*)⁻¹` of
`(Q(0)Q(0)ᵀ)⁻¹`, continuous at every momentum. -/
theorem exists_hasBlochVertexFibresAlong_starProjection_ker_chainAverageAt (n : ℕ) :
    ∃ g₁ g₁' g₁₀ g₂, HasBlochVertexFibresAlong (V' := 𝔤ᶜ) (W' := 𝔤ᶜ) (Z' := 𝔤ᶜ) atTop
      (fun m ↦ P.towerBondChart n m 0 (Nat.zero_le _))
      (fun m ↦ P.towerBondChart n m 0 (Nat.zero_le _))
      (fun m ↦ P.towerBondChart n m 0 (Nat.zero_le _))
      (fun m ↦ cellForm (Fin 4 × Site (P.levelSize n m 0)))
      (fun m ↦ cellForm (Fin 4 × Site (P.levelSize n m 0)))
      (fun m ↦ RealForm.pi fun _ : Fin 4 × Site (P.levelSize n m 0) ↦ 𝔤ᵣ)
      (fun m _ X ↦ (LinearMap.ker (P.chainAverageAt n m X)).starProjection) g₁ g₁' g₁₀ g₂ := by
  obtain ⟨g₁, g₁', g₁₀, g₂, hv⟩ := P.exists_hasBlochVertexFibresAlong_chainAverageAtL n
  obtain ⟨m', hS⟩ := P.exists_isDecimatedBondLocalStencil_chainAverageAtL n
  obtain ⟨q, hq, hcont, hper, hsurj⟩ := P.exists_hasFibreSymbol_chainAverageAt_zero n
  have hcov : ∀ᶠ m in atTop, ∀ _ : Site ((P.chainScales n m).cellNum (n + 1)),
      (P.towerFieldRep n m 0).IsCovariantNear (P.levelBondRep n m (.id _) 0)
        (P.levelBondRep n m (.id _) (n + 1)) (P.chainAverageAtL n m) 0 :=
    hS.mono fun m hm _ ↦ hm.isCovariantNear (.id _) (P.towerTranslationHom n m 0) 0
  -- the symbol of the inverse of the Gram operator
  have hg := hq.ringInverse_comp_adjoint 𝔤ᵣ 𝔤ᵣ
    (.of_forall fun m ↦ (P.isIntertwiningMap_chainAverageAt_zero n m).extendHom_translationL2 _ _)
    (.of_forall fun m ↦ P.surjective_chainAverageAt_zero n m)
  have hgper : MomentumPeriodic fun p ↦ Ring.inverse (q p ∘ₗ
      (cellForm (Fin 4 × (Fin 4 → Fin (L ^ (n + 1 - 0))))).adjoint
        (cellForm (Fin 4 × (Fin 4 → Fin (L ^ (n + 1 - (n + 1)))))) (q p)) :=
    fun ℓ hℓ p ↦ by simp only [hper ℓ hℓ p]
  have hq₀ := hq.isTorusFibreSymbolAlong hcont hper
  have hg₀ := hg.isTorusFibreSymbolAlong (hcont.ringInverse_comp_realFormAdjoint _ _ hsurj) hgper
  have hinv (m : ℕ) : ((P.chainAverageAtL n m 0).comp
      (ContinuousLinearMap.adjoint (P.chainAverageAtL n m 0))).IsInvertible :=
    ContinuousLinearMap.isInvertible_iff_isUnit.2
      (ContinuousLinearMap.isUnit_self_comp_adjoint (P.surjective_chainAverageAt_zero n m))
  have hg₁ := hg₀.congr (g₁ := fun m q' _ ↦ blochFibre
    (P.towerBondChart n m (n + 1) le_rfl) (P.towerBondChart n m (n + 1) le_rfl) (planeWave q')
    ((cellForm (Fin 4 × Site (P.levelSize n m (n + 1)))).extendHom
      (cellForm (Fin 4 × Site (P.levelSize n m (n + 1))))
      (((P.chainAverageAtL n m 0).comp
        (ContinuousLinearMap.adjoint (P.chainAverageAtL n m 0))).inverse : _ →ₗ[ℝ] _)))
    (fun m _ _ ↦ by
      rw [← ContinuousLinearMap.ringInverse_eq_inverse, ContinuousLinearMap.coe_ringInverse]
      rfl) fun _ _ ↦ rfl
  obtain ⟨t₁, t₁', t₁₀, t₂, ht⟩ :=
    HasBlochVertexSymbolsOn.starProjection_ker
      (isShiftReading_univ fun m ↦ (P.chainScales n m).cellNum (n + 1))
      (Q := fun m _ ↦ P.chainAverageAtL n m) (e₀ := 𝔤ᵣ) (e₀' := 𝔤ᵣ) (eZ := 𝔤ᵣ)
      (c := fun m ↦ P.towerBondChart n m 0 (Nat.zero_le _))
      (c' := fun m ↦ P.towerBondChart n m (n + 1) le_rfl)
      (cz := fun m ↦ P.towerBondChart n m 0 (Nat.zero_le _))
      (ζ := fun m ↦ P.towerFieldRep n m 0) (ρ := fun m ↦ P.levelBondRep n m (.id _) 0)
      (σ := fun m ↦ P.levelBondRep n m (.id _) (n + 1)) (l := atTop)
      (fun _ ↦ RealForm.isComplexification_translation _ _ _)
      { isComplexification_left := fun m ↦ P.isComplexification_levelBondRep n m (.id _) 0
        isComplexification_right := fun m ↦ P.isComplexification_levelBondRep n m (.id _) (n + 1)
        isCovariantNear := hcov
        contDiffAt := .of_forall fun m _ ↦ (P.analyticAt_chainAverageAtL n m).contDiffAt
        symbol_zero := hq₀ }
      (.of_forall fun m _ ↦ hinv m) hg₁ hv
  exact ⟨t₁, t₁', t₁₀, t₂, ht⟩

end CoreLean.WilsonLoop.ZeroCouplingSetting
