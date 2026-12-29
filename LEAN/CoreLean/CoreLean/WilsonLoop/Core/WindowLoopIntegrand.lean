module

public import CoreLean.WilsonLoop.Core.LevelCoordinateCharts
public import CoreLean.WilsonLoop.Core.PlaneWaveFormAverage
public import CoreLean.WilsonLoop.Core.PlaneWaveFormLinear
public import CoreLean.WilsonLoop.Core.WindowLoopTrace

/-!
# The loop of the current as the one-loop integrand of a family of the coarse fields

The loop of the term of the current is tested at `Qᵀ` of the plane waves (Supplement
`S-prop:current-terms`(d), `S-eq:current-polarisation-split`).  At the characters off `ℤψ_q` it is
`-½` times the one-loop integrand (`blochFibreIntegrand`) of the family
`B ↦ Γ̃^{(j)}(1, Qᵀ B)`, analytic at `0` and covariant under the translations of the top lattice.
So the calculus of the vertex families applies to it: the symbol of the integrand can be read off
from the symbols of the factors of `Γ̃`, and the internal lines are at the fibres `χ` and `ψ_q + χ`.

## Main definitions

* `ZeroCouplingSetting.windowLoopFamily`: the family `B ↦ Γ̃^{(j)}(1, Qᵀ B)`.

## Main statements

* `ZeroCouplingSetting.currentAverageTranspose_translation`: `Qᵀ` commutes with the translations.
* `ZeroCouplingSetting.analyticAt_windowLoopFamily`, `ZeroCouplingSetting.windowLoopFamily_zero`,
  `ZeroCouplingSetting.fderiv_windowLoopFamily`,
  `ZeroCouplingSetting.fderiv_fderiv_windowLoopFamily`: the family and its two vertices, the
  insertions of the current `Qᵀ B`.
* `ZeroCouplingSetting.isCovariantNear_windowLoopFamily`: the family is covariant.
* `ZeroCouplingSetting.eventually_windowLoopTrace_eq_blochFibreIntegrand`: **the loop is the
  one-loop integrand of the family**.
* `ZeroCouplingSetting.eventually_windowLoopTrace_apply_eq_trace_blochFibre`: **the loop as traces
  of products of Bloch fibres** at `χ` and `ψ_q + χ`.

## Implementation notes

The loop is defined with the gauge parameter `φ`, and `Γ̃` is built with the regular `φ̃`.  At
`U = 1` the two are equal on the torus, so that `Γ̃^{(j)}(1, c) = Γ^{(j)}(1, c)`
(`levelRegularGamma_eq_levelStepGamma`).  The regular `φ̃` is used because `φ` jumps in the
configuration `U`, on the constant modes: so the insertions of the current are those of the family
in `(U, c)`, and of the configurations `U ≠ 1`.

## References

* Supplement `S-sec:symbols` ("Cosets", "Symbols"), `S-prop:current-terms`(b)–(d),
  `S-eq:theta-trace`, `S-eq:current-polarisation-split`.
-/

@[expose] public section

open Filter Finset Matrix Module Representation
open scoped Topology

noncomputable section

namespace CoreLean.WilsonLoop

open _root_.CoreLean.GaugeGroup

attribute [local instance] AddAction.prodSnd

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {L : ℕ}

/-- The real form `PiLp 2 (D → 𝔤)` of the `𝔤^c`-valued functions on `D`. -/
local notation "cellForm" D =>
  RealForm.piLp (fun _ : D ↦ LieSpace.realForm G.lieInput_of_compactSpace) 2

namespace ZeroCouplingSetting

open scoped LevelAction

variable (P : ZeroCouplingSetting G L)

/-! ### `Qᵀ` commutes with the translations of the top lattice -/

/-- The reading of the top fields commutes with the translations of the top lattice
(`isIntertwiningMap_translation_complexTopFieldCast`, on the real fields). -/
private theorem topFieldCast_translation (n m : ℕ)
    (y : Site ((P.chainScales n m).cellNum (n + 1)))
    (B : Fin 4 × Site ((P.chainScales n m).cellNum (n + 1)) →
      LieSpace G.lieInput_of_compactSpace) :
    P.levelBondRep n m (AddMonoidHom.id _) (n + 1) (Multiplicative.ofAdd y) (P.topFieldCast n m B) =
      P.topFieldCast n m fun b ↦ B (b.1, y + b.2) := by
  refine PiLp.ext fun b ↦ ?_
  change B _ = B _
  congr 1
  refine Prod.ext rfl ?_
  change Site.cast _ (P.towerTranslationHom n m (n + 1) y + b.2) = y + Site.cast _ b.2
  rw [P.towerTranslationHom_apply le_rfl, Scales.cellCentreHom_self, AddMonoidHom.id_apply,
    Site.cast_add, Site.cast_cast, Site.cast_rfl]

/-- **`Qᵀ` commutes with the translations of the top lattice** (Supplement `S-sec:symbols`,
`S-eq:current-leg`). -/
theorem currentAverageTranspose_translation (n m : ℕ)
    (y : Site ((P.chainScales n m).cellNum (n + 1)))
    (B : Fin 4 × Site ((P.chainScales n m).cellNum (n + 1)) →
      LieSpace G.lieInput_of_compactSpace) :
    bondTranslationRep (P.levelFineTranslationHom n m n le_rfl) G.lieInput_of_compactSpace
        (Multiplicative.ofAdd y) (P.currentAverageTranspose n m B) =
      P.currentAverageTranspose n m fun b ↦ B (b.1, y + b.2) := by
  have h := ((P.isIntertwiningMap_chainAverageOne (n := n) (m := m)).adjoint
    isUnitary_bondTranslationRep isUnitary_bondTranslationRep).comp_eq (Multiplicative.ofAdd y)
  have h' := LinearMap.congr_fun h (P.topFieldCast n m B)
  rw [LinearMap.comp_apply, LinearMap.comp_apply, topFieldCast_translation] at h'
  exact (map_smul (P.levelBondRep n m (AddMonoidHom.id _) 0 (Multiplicative.ofAdd y)) _ _).trans
    (congrArg (fun z ↦ (L : ℝ) ^ (2 * (n + 1)) • z) h'.symm)

/-- **`Qᵀ` of a field invariant under `T_p` is a current invariant under `T_p`** (Supplement
`S-sec:symbols`, "Cosets"). -/
theorem currentAverageTranspose_planeWaveAverage_mem (n m : ℕ)
    (q : Site ((P.chainScales n m).cellNum (n + 1)))
    (B : Fin 4 × Site ((P.chainScales n m).cellNum (n + 1)) →
      LieSpace G.lieInput_of_compactSpace) :
    P.currentAverageTranspose n m (planeWaveAverage _ q B) ∈
      P.invariantLevelCurrents n m n le_rfl q := by
  refine P.mem_invariantLevelCurrents.2 fun y hy μ x ↦ ?_
  have h := P.currentAverageTranspose_translation n m y (planeWaveAverage _ q B)
  have hB : (fun b ↦ planeWaveAverage _ q B (b.1, y + b.2)) = planeWaveAverage _ q B :=
    funext fun b ↦ (congrArg (fun z ↦ planeWaveAverage _ q B (b.1, z)) (add_comm _ _)).trans
      (LatticeSymm.fieldEquiv_translation_eq_self_iff.1
        (fieldEquiv_translation_planeWaveAverage hy B) b)
  rw [hB] at h
  exact congrFun (congrArg WithLp.ofLp h) (μ, x)

/-- On the fields invariant under `T_p`, the current tested is `Qᵀ B` itself. -/
theorem coe_windowCurrentTest_planeWaveAverage (n m : ℕ)
    (q : Site ((P.chainScales n m).cellNum (n + 1)))
    (B : Fin 4 × Site ((P.chainScales n m).cellNum (n + 1)) →
      LieSpace G.lieInput_of_compactSpace) :
    (P.windowCurrentTest n m q (planeWaveAverage _ q B) : P.LevelCurrents n m n le_rfl) =
      P.currentAverageTranspose n m (planeWaveAverage _ q B) :=
  congrArg Subtype.val (Submodule.orthogonalProjectionOnto_mem_subspace_eq_self
    (K := P.invariantLevelCurrents n m n le_rfl q)
    ⟨_, P.currentAverageTranspose_planeWaveAverage_mem n m q B⟩)

/-! ### The family -/

/-- **`B ↦ Γ̃^{(j)}(1, Qᵀ B)`** (Supplement `S-prop:current-terms`(b), (d)): the operator of the
step at the trivial configuration and the current `Q_{j+1}ᵀ B` of a coarse field, built with the
regular gauge parameter, on the star bonds of the last level. -/
def windowLoopFamily (j m : ℕ) (B : Fin 4 × Site ((P.chainScales j m).cellNum (j + 1)) →
      LieSpace G.lieInput_of_compactSpace) :
    (PiLp 2 fun _ : (P.levelSets j m j le_rfl).starBonds ↦
        LieSpace G.lieInput_of_compactSpace) →L[ℝ]
      PiLp 2 fun _ : (P.levelSets j m j le_rfl).starBonds ↦ LieSpace G.lieInput_of_compactSpace :=
  LinearMap.toContinuousLinearMap
    (P.levelRegularGamma j m j le_rfl (P.currentAverageTranspose j m B))

/-- **The family is analytic at `0`** (Supplement `S-prop:current-terms`(b)). -/
theorem analyticAt_windowLoopFamily (j m : ℕ) : AnalyticAt ℝ (P.windowLoopFamily j m) 0 :=
  analyticAt_levelRegularGamma le_rfl (P.currentAverageTranspose j m).toContinuousLinearMap

/-- At the field `0` the family is `Γ^{(j)}(1, 0)`. -/
theorem windowLoopFamily_zero (j m : ℕ) : P.windowLoopFamily j m 0 =
    LinearMap.toContinuousLinearMap (P.levelStepGamma j m j le_rfl 1 0) := by
  rw [windowLoopFamily, map_zero, levelRegularGamma_eq_levelStepGamma]

/-- The family at a translated field, on a translated field of the star bonds. -/
private theorem windowLoopFamily_translation_apply (j m : ℕ)
    (g : Multiplicative (Site ((P.chainScales j m).cellNum (j + 1))))
    (B : Fin 4 × Site ((P.chainScales j m).cellNum (j + 1)) →
      LieSpace G.lieInput_of_compactSpace)
    (f : PiLp 2 fun _ : (P.levelSets j m j le_rfl).starBonds ↦
      LieSpace G.lieInput_of_compactSpace) :
    P.windowLoopFamily j m (translation ℝ (LieSpace G.lieInput_of_compactSpace)
        (Site ((P.chainScales j m).cellNum (j + 1)))
        (Fin 4 × Site ((P.chainScales j m).cellNum (j + 1))) g B)
        (P.levelStarRep j m j le_rfl (P.levelTranslationHom j m j) g f) =
      P.levelStarRep j m j le_rfl (P.levelTranslationHom j m j) g (P.windowLoopFamily j m B f) := by
  have hτ : translation ℝ (LieSpace G.lieInput_of_compactSpace)
      (Site ((P.chainScales j m).cellNum (j + 1)))
      (Fin 4 × Site ((P.chainScales j m).cellNum (j + 1))) g B =
        fun b ↦ B (b.1, g.toAdd + b.2) := rfl
  have hQ := P.currentAverageTranspose_translation j m g.toAdd B
  rw [ofAdd_toAdd] at hQ
  rw [hτ, windowLoopFamily, windowLoopFamily, LinearMap.coe_toContinuousLinearMap',
    LinearMap.coe_toContinuousLinearMap', ← hQ]
  have h := levelRegularGamma_bondTranslationRep (P := P) (n := j) (m := m) (j := j) le_rfl g
    (P.currentAverageTranspose j m B) f
  with_reducible exact h

/-- **The family is covariant under the translations of the top lattice** (Supplement
`S-sec:symbols`, "Cosets"): `Γ̃(1, Qᵀ τ_g B) = ρ(g) Γ̃(1, Qᵀ B) ρ(g)⁻¹`, at every field `B`. -/
theorem isCovariantNear_windowLoopFamily (j m : ℕ) :
    (translation ℝ (LieSpace G.lieInput_of_compactSpace)
      (Site ((P.chainScales j m).cellNum (j + 1)))
      (Fin 4 × Site ((P.chainScales j m).cellNum (j + 1)))).IsCovariantNear
      (P.levelStarRep j m j le_rfl (P.levelTranslationHom j m j))
      (P.levelStarRep j m j le_rfl (P.levelTranslationHom j m j)) (P.windowLoopFamily j m) 0 :=
  fun g ↦ Eventually.of_forall fun B ↦ eq_linHom_apply_iff.2 <| LinearMap.ext fun f ↦ by
    have h := P.windowLoopFamily_translation_apply j m g B f
    rw [LinearMap.comp_apply, LinearMap.comp_apply, ContinuousLinearMap.coe_coe,
      ContinuousLinearMap.coe_coe]
    with_reducible exact h

variable (j m : ℕ) (B B' : Fin 4 × Site ((P.chainScales j m).cellNum (j + 1)) →
  LieSpace G.lieInput_of_compactSpace)

/-- **The vertex of the family is the insertion of `Qᵀ B`** (Supplement `S-eq:theta-trace`). -/
theorem fderiv_windowLoopFamily : fderiv ℝ (P.windowLoopFamily j m) 0 B =
    LinearMap.toContinuousLinearMap
      (P.levelInsertion j m j le_rfl (P.currentAverageTranspose j m B)) := by
  have h := fderiv_levelRegularGamma (P := P) (n := j) (m := m) (j := j) le_rfl
    (P.currentAverageTranspose j m).toContinuousLinearMap B
  simp only [LinearMap.coe_toContinuousLinearMap'] at h
  exact h

/-- **The second vertex of the family** is minus the sum of the two orders of the two insertions
(Supplement `S-eq:theta-trace`). -/
theorem fderiv_fderiv_windowLoopFamily : fderiv ℝ (fderiv ℝ (P.windowLoopFamily j m)) 0 B B' =
    LinearMap.toContinuousLinearMap
      (-(P.levelInsertion₂ j m j le_rfl (P.currentAverageTranspose j m B)
          (P.currentAverageTranspose j m B') +
        P.levelInsertion₂ j m j le_rfl (P.currentAverageTranspose j m B')
          (P.currentAverageTranspose j m B))) := by
  have hF : P.windowLoopFamily j m = fun B ↦ LinearMap.toContinuousLinearMap
      (P.levelRegularGamma j m j le_rfl
        ((P.currentAverageTranspose j m).toContinuousLinearMap B)) := rfl
  rw [hF, fderiv_fderiv_levelRegularGamma]
  simp only [LinearMap.coe_toContinuousLinearMap']

/-- The one-loop form of the family, as the three ordered traces. -/
private theorem fibreOneLoopForm_windowLoopFamily
    (χ : AddChar (Site ((P.chainScales j m).cellNum (j + 1))) ℂ) :
    fibreOneLoopForm ((P.levelSets j m j le_rfl).complexStarRep
          (P.isTranslationInvariant_levelSets j m j le_rfl) (P.levelTranslationHom j m j)
          G.lieInput_of_compactSpace)
        (cellForm (P.levelSets j m j le_rfl).starBonds) χ
        (Ring.inverse (P.windowLoopFamily j m 0)) (fderiv ℝ (P.windowLoopFamily j m) 0)
        (fderiv ℝ (fderiv ℝ (P.windowLoopFamily j m)) 0) B B' =
      -(P.levelFibreTrace j m j le_rfl χ (P.levelCovariance j m j le_rfl ∘ₗ
            P.levelInsertion₂ j m j le_rfl (P.currentAverageTranspose j m B)
              (P.currentAverageTranspose j m B')) +
          P.levelFibreTrace j m j le_rfl χ (P.levelCovariance j m j le_rfl ∘ₗ
            P.levelInsertion₂ j m j le_rfl (P.currentAverageTranspose j m B')
              (P.currentAverageTranspose j m B))) -
        P.levelFibreTrace j m j le_rfl χ (P.levelCovariance j m j le_rfl ∘ₗ
          P.levelInsertion j m j le_rfl (P.currentAverageTranspose j m B) ∘ₗ
          P.levelCovariance j m j le_rfl ∘ₗ
          P.levelInsertion j m j le_rfl (P.currentAverageTranspose j m B')) := by
  have h₁ := P.fderiv_windowLoopFamily j m B
  have h₁' := P.fderiv_windowLoopFamily j m B'
  have h₂ := P.fderiv_fderiv_windowLoopFamily j m B B'
  have h := fibreOneLoopForm_apply_of_eq (σ := (P.levelSets j m j le_rfl).complexStarRep
      (P.isTranslationInvariant_levelSets j m j le_rfl) (P.levelTranslationHom j m j)
      G.lieInput_of_compactSpace)
    (e := cellForm (P.levelSets j m j le_rfl).starBonds) (χ := χ)
    (b := Ring.inverse (P.windowLoopFamily j m 0)) h₁ h₁' h₂
  rw [h, windowLoopFamily_zero, LinearMap.comp_neg, LinearMap.comp_add, map_neg, map_add]
  simp only [levelFibreTrace, levelCovariance]

/-- **The loop of the current is the one-loop integrand of `B ↦ Γ̃^{(j)}(1, Qᵀ B)`** (Supplement
`S-eq:theta-trace`, `S-prop:current-terms`(d)), at the characters off `ℤψ_q`. -/
theorem eventually_windowLoopTrace_eq_blochFibreIntegrand [ConnectedSpace G.carrier] :
    ∀ᶠ (P : ZeroCouplingSetting G L) in regime G L, ∀ (j m : ℕ)
      (q : Site ((P.chainScales j m).cellNum (j + 1))),
      ∀ χ, χ ∉ AddSubgroup.zmultiples (planeWave q) →
        P.windowLoopTrace j m q χ = (-(2 : ℝ)⁻¹) • blochFibreIntegrand
          ((P.levelSets j m j le_rfl).complexStarRep
            (P.isTranslationInvariant_levelSets j m j le_rfl) (P.levelTranslationHom j m j)
            G.lieInput_of_compactSpace)
          (cellForm (P.levelSets j m j le_rfl).starBonds)
          (Ring.inverse (P.windowLoopFamily j m 0)) (P.windowLoopFamily j m) q χ := by
  filter_upwards [eventually_windowCurrentFibreForm_inr_inr] with P h j m q χ hχ
  rw [windowLoopTrace, blochFibreIntegrand_eq_planeWaveForm, ← planeWaveForm_smul]
  refine planeWaveForm_congr_of_planeWaveAverage fun x y ↦ ?_
  have hc := h j m j le_rfl q χ hχ (P.windowCurrentTest j m q (planeWaveAverage _ q x))
    (P.windowCurrentTest j m q (planeWaveAverage _ q y))
  rw [coe_windowCurrentTest_planeWaveAverage, coe_windowCurrentTest_planeWaveAverage] at hc
  refine hc.trans ?_
  rw [_root_.smul_apply, _root_.smul_apply, fibreOneLoopForm_windowLoopFamily, Complex.real_smul]
  push_cast
  ring

/-- **The loop of the current as traces of products of Bloch fibres** (Supplement `S-sec:symbols`,
"Symbols", `S-eq:theta-trace`): the entry `(μ, ν)` at a character `χ` off `ℤψ_q` is
`-½ (dim 𝔤)⁻¹ Σ_a [tr(Ĉ(χ) V̂₂(χ)) - tr(Ĉ(χ) V̂₁[B̄_{μa}](ψ_q + χ) Ĉ(ψ_q + χ) V̂₁[B_{νa}](χ))]`
on the cell of the star bonds, with `C = Γ^{(j)}(1, 0)⁻¹` (`levelCovariance`) and `V₁`, `V₂` the
vertices of `B ↦ Γ̃^{(j)}(1, Qᵀ B)`, the insertions of the current (`fderiv_windowLoopFamily`,
`fderiv_fderiv_windowLoopFamily`): the internal lines are at the fibres `χ` and `ψ_q + χ`. -/
theorem eventually_windowLoopTrace_apply_eq_trace_blochFibre [ConnectedSpace G.carrier] :
    ∀ᶠ (P : ZeroCouplingSetting G L) in regime G L, ∀ (j m : ℕ)
      (q : Site ((P.chainScales j m).cellNum (j + 1))),
      ∀ χ, χ ∉ AddSubgroup.zmultiples (planeWave q) → ∀ μ ν,
        P.windowLoopTrace j m q χ μ ν = -(2 : ℂ)⁻¹ *
          ((finrank ℝ (LieSpace G.lieInput_of_compactSpace) : ℂ)⁻¹ * ∑ a,
            (LinearMap.trace ℂ _
                (blochFibre (P.levelStarChart j m j le_rfl) (P.levelStarChart j m j le_rfl)
                    χ ((cellForm (P.levelSets j m j le_rfl).starBonds).extend
                      (P.levelCovariance j m j le_rfl)) *
                  blochFibre (P.levelStarChart j m j le_rfl) (P.levelStarChart j m j le_rfl)
                    χ (complexVertex₂ (cellForm (P.levelSets j m j le_rfl).starBonds)
                      (cellForm (P.levelSets j m j le_rfl).starBonds) (P.windowLoopFamily j m)
                      (stdOrthonormalBasis ℝ _ a) (star (planeWaveField q (Pi.single μ 1)))
                      (planeWaveField q (Pi.single ν 1)))) -
              LinearMap.trace ℂ _
                (blochFibre (P.levelStarChart j m j le_rfl) (P.levelStarChart j m j le_rfl)
                    χ ((cellForm (P.levelSets j m j le_rfl).starBonds).extend
                      (P.levelCovariance j m j le_rfl)) *
                  blochFibre (P.levelStarChart j m j le_rfl) (P.levelStarChart j m j le_rfl)
                    (planeWave q + χ) (complexVertex (cellForm (P.levelSets j m j le_rfl).starBonds)
                      (cellForm (P.levelSets j m j le_rfl).starBonds) (P.windowLoopFamily j m)
                      (stdOrthonormalBasis ℝ _ a) (star (planeWaveField q (Pi.single μ 1)))) *
                  blochFibre (P.levelStarChart j m j le_rfl) (P.levelStarChart j m j le_rfl)
                    (planeWave q + χ) ((cellForm (P.levelSets j m j le_rfl).starBonds).extend
                      (P.levelCovariance j m j le_rfl)) *
                  blochFibre (P.levelStarChart j m j le_rfl) (P.levelStarChart j m j le_rfl)
                    χ (complexVertex (cellForm (P.levelSets j m j le_rfl).starBonds)
                      (cellForm (P.levelSets j m j le_rfl).starBonds) (P.windowLoopFamily j m)
                      (stdOrthonormalBasis ℝ _ a) (planeWaveField q (Pi.single ν 1)))))) := by
  filter_upwards [eventually_windowLoopTrace_eq_blochFibreIntegrand] with P h j m q χ hχ μ ν
  have hF := P.isCovariantNear_windowLoopFamily j m
  have hb := hF.isIntertwiningMap_apply_zero.ringInverse_continuousLinearMap
  have hρσ := (P.levelSets j m j le_rfl).isComplexification_starRep
    (P.isTranslationInvariant_levelSets j m j le_rfl) (P.levelTranslationHom j m j)
    G.lieInput_of_compactSpace
  have hf := blochFibreIntegrand_apply_eq_trace_blochFibre (P.levelStarChart j m j le_rfl) hρσ hF
    hb q χ μ ν
  rw [h j m q χ hχ, Matrix.smul_apply, Complex.real_smul]
  rw [windowLoopFamily_zero] at hf ⊢
  push_cast
  refine congrArg (-(2 : ℂ)⁻¹ * ·) (hf.trans ?_)
  simp only [levelCovariance]

end ZeroCouplingSetting

end CoreLean.WilsonLoop
