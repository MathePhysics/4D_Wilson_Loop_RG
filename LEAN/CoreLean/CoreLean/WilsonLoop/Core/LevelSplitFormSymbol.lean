module

public import CoreLean.WilsonLoop.Core.FibreSymbolBlockFormInverse
public import CoreLean.WilsonLoop.Core.LevelCosetCovariance
public import CoreLean.WilsonLoop.Core.TorusSymbolInverse
public import CoreLean.WilsonLoop.Core.TowerAverageSymbol
public import CoreLean.WilsonLoop.Core.TowerFeynmanSymbol
public import CoreLean.WilsonLoop.Core.TowerRangeProjSymbol
public import CoreLean.WilsonLoop.ForMathlib.LinearAlgebra.Complex.RealFormSchur

/-!
# The symbol of the transverse form of the split at `U = 1`

Supplement `S-prop:top-level` (a), (c) and `S-sec:symbols` ("Cosets", "Symbols"): along the chain,
the fibres at the plane waves `ψ_{q'}`, `q' ∉ ℤq`, of the complex extension of the transverse form
of the split at `U = 1`,

`A₁(1) = P_T Δ̃_j(1) P_T + Q(1)`,  `P_T = 1 - Q(1)`  (`cosetLevelSplitForm`),

are a function `f(p')` of the momentum alone, `f = (1 - R) δ (1 - R) + R`, and `f(p')` is
invertible at `p' ≢ 0`.  Here `R(p)` is the symbol of `Q(1)` (`levelRangeProjSymbol`), the
orthogonal projection onto the range of the symbol `σ(p)` of `D̄_j(1)` (`levelGaugeSymbol`), and
`δ` is the symbol of the transverse form of the cosets `Δ̃_j(1)` (`cosetLevelTransverseForm`), the
Schur complement of `S̃_j(1)⁻¹` on the range of `D̄_j(1)` regularised by the projection `P₀` onto
the coset `ℤp`.  Since "inverses, projections, and Schur complements are taken fibrewise", and
`P₀` vanishes on the fibres off `ℤp`, `δ = a - a σ (σ^* a σ)⁻¹ σ^* a` with `a = s⁻¹`, `s` the
symbol of the covariance of the cosets `S̃_j(1)` (`cosetLevelCovariance`)
(`isTorusSymbolAlong_blochFibre_extend_cosetLevelTransverseForm_one`): the Schur complement
`RealForm.schurComplement` of `a` on the range of `σ`.

At `p ≢ 0`, `s(p)` is positive definite, so `a` and `σ^* a σ` are invertible, `σ(p)` being
injective (`levelGaugeSymbol_injective`); then `(1 - R) δ (1 - R) + R` is invertible
(`RealForm.IsPosDef.isUnit_compl_schurComplement_compl_add_rangeProj`).  This is the
invertibility of the symbol `Δ⁰(p)` of `S-prop:top-level` (c) on the transverse fields, read on
the whole space.  The symbol of `S̃_j(1)` is `q F⁻¹ q^*`, with the symbols `q` of the average
`Q_j(1)` and `F` of the Feynman operator of the cosets
(`exists_isTorusSymbolAlong_cosetLevelCovariance_one`); its positivity rests on the surjectivity
of `q(p)`, which rests on that of the symbols of the steps: the spread `chainLevelSpread`
(`Core/LevelSpreadSymbol.lean`) is a right inverse with a continuous periodic symbol
(`exists_rightInverse_chainLevelStep_one`).

The fibres of composites, inverses and sums are composites, inverses and sums of fibres for the
operators which commute with all the translations of `T^{(n+1)}`: at `U = 1` the operators of the
cosets do (`isIntertwiningMap_cosetLevelCovariance_one` etc.), not only those of the kernel of the
character `ψ_q`.

## Main definitions

* `ZeroCouplingSetting.levelGhostSymbol`, `ZeroCouplingSetting.levelTransverseFormSymbol`,
  `ZeroCouplingSetting.levelSplitFormSymbol`: the symbols of `Γ̃_j(1)`, `Δ̃_j(1)` and `A₁(1)`, from
  a symbol `s` of `S̃_j(1)`.

## Main statements

* `isIntertwiningMap_cosetGhostOperator`, `isIntertwiningMap_cosetRangeProj`,
  `isIntertwiningMap_cosetFeynmanOperator`: the operators of the cosets at a configuration
  invariant under all the translations commute with them.
* `ZeroCouplingSetting.isIntertwiningMap_cosetLevelCovariance_one`,
  `ZeroCouplingSetting.isIntertwiningMap_cosetLevelGhostOperator_one`,
  `ZeroCouplingSetting.isIntertwiningMap_cosetLevelTransverseForm_one`,
  `ZeroCouplingSetting.isIntertwiningMap_cosetLevelRangeProj_one`: so do those of the levels at
  `U = 1`.
* `ZeroCouplingSetting.exists_isTorusSymbolAlong_cosetLevelCovariance_one`: `S̃_j(1)` has a
  symbol, positive definite at `p ≢ 0`.
* `ZeroCouplingSetting.isTorusSymbolAlong_blochFibre_extend_cosetLevelGhostOperator_one`: the
  symbol `σ^* s⁻¹ σ` of the ghost operator of the cosets `Γ̃_j(1) = D̄_j(1)ᵀ S̃_j(1)⁻¹ D̄_j(1) + P₀`
  (`levelGhostSymbol`); `ZeroCouplingSetting.isUnit_levelGhostSymbol`: it is invertible at
  `p ≢ 0`.
* `ZeroCouplingSetting.isTorusSymbolAlong_blochFibre_extend_cosetLevelTransverseForm_one`: the
  symbol of `Δ̃_j(1)`.
* `ZeroCouplingSetting.isTorusSymbolAlong_blochFibre_extend_cosetLevelSplitForm_one`: the symbol of
  `A₁(1)`; `ZeroCouplingSetting.isUnit_levelSplitFormSymbol`: it is invertible at `p ≢ 0`.

## References

* Supplement (`BALABAN_SUPPLEMENT.tex`) `S-prop:top-level` (a), (c), `S-sec:symbols` ("Cosets",
  "Symbols").
-/

@[expose] public section

open Filter Function Representation
open scoped LinearMap.ModuleTopology

attribute [local instance] AddAction.prodSnd

noncomputable section

namespace CoreLean.WilsonLoop

open _root_.CoreLean.GaugeGroup

/-! ### The operators of the cosets at an invariant configuration -/

section Coset

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) {n : ℕ} [NeZero n] {H : Type*}
  [AddCommGroup H] [Fintype H] {φ : H →+ Site n} (ψ₀ : AddChar H ℂ) {V : Config N n}

omit [NeZero N] in
/-- **The ghost operator of the cosets at a configuration invariant under all the translations
commutes with them** (`isIntertwiningMap_covariantDerivative`, `isIntertwiningMap_realBlochProj`),
not only with those of the kernel of `ψ₀` (`isKerIntertwining_cosetGhostOperator`). -/
theorem isIntertwiningMap_cosetGhostOperator
    (hV : ∀ y, StraightExtension.translate V (φ y) = V) :
    (siteTranslationRep φ hG).IsIntertwiningMap (siteTranslationRep φ hG)
      (cosetGhostOperator hG φ ψ₀ V) := by
  have hD := isIntertwiningMap_covariantDerivative (hG := hG) (a := 1) (MonoidHom.id _)
    fun k : Multiplicative H ↦ hV k.toAdd
  simp only [MonoidHom.comp_id] at hD
  exact ((hD.adjoint isUnitary_siteTranslationRep isUnitary_bondTranslationRep).comp hD).add
    (isIntertwiningMap_realBlochProj _ ψ₀ _)

omit [NeZero N] in
/-- **The projection of the cosets at a configuration invariant under all the translations
commutes with them.** -/
theorem isIntertwiningMap_cosetRangeProj (hV : ∀ y, StraightExtension.translate V (φ y) = V) :
    (bondTranslationRep φ hG).IsIntertwiningMap (bondTranslationRep φ hG)
      (cosetRangeProj hG φ ψ₀ V) := by
  have hD := isIntertwiningMap_covariantDerivative (hG := hG) (a := 1) (MonoidHom.id _)
    fun k : Multiplicative H ↦ hV k.toAdd
  simp only [MonoidHom.comp_id] at hD
  exact hD.comp ((isIntertwiningMap_cosetGhostOperator hG ψ₀ hV).ringInverse.comp
    (hD.adjoint isUnitary_siteTranslationRep isUnitary_bondTranslationRep))

/-- **The Feynman operator of the cosets at a configuration invariant under all the translations
commutes with them** (`isIntertwiningMap_levelHessian`), not only with those of the kernel of `ψ₀`
(`isKerIntertwining_cosetFeynmanOperator`). -/
theorem isIntertwiningMap_cosetFeynmanOperator
    (hV : ∀ y, StraightExtension.translate V (φ y) = V) :
    (bondTranslationRep φ hG).IsIntertwiningMap (bondTranslationRep φ hG)
      (cosetFeynmanOperator hG φ ψ₀ V) := by
  have hD := isIntertwiningMap_covariantDerivative (hG := hG) (a := 1) (MonoidHom.id _)
    fun k : Multiplicative H ↦ hV k.toAdd
  have hH := isIntertwiningMap_levelHessian (hG := hG) (MonoidHom.id _)
    fun k : Multiplicative H ↦ hV k.toAdd
  simp only [MonoidHom.comp_id] at hD hH
  have hT := (isIntertwiningMap_id (bondTranslationRep φ hG)).sub
    (isIntertwiningMap_cosetRangeProj hG ψ₀ hV)
  exact (((hT.adjoint isUnitary_bondTranslationRep isUnitary_bondTranslationRep).comp
    (hH.comp hT)).add (hD.comp (hD.adjoint isUnitary_siteTranslationRep
      isUnitary_bondTranslationRep))).add (isIntertwiningMap_realBlochProj _ ψ₀ _)

end Coset

namespace ZeroCouplingSetting

open scoped TowerAction

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {L : ℕ}
  (P : ZeroCouplingSetting G L)

/-- The real form `PiLp 2 (D → 𝔤)` of the `𝔤^c`-valued functions on `D`. -/
local notation "cellForm " D =>
  RealForm.piLp (fun _ : D ↦ LieSpace.realForm G.lieInput_of_compactSpace) 2

/-- The complexified Lie algebra `𝔤^c`, the values of the complex fields. -/
local notation "𝔤ᶜ" => G.lieCSubmodule G.lieInput_of_compactSpace

/-! ### The operators of the cosets of the levels at `U = 1` commute with the translations -/

section Translations

variable {P} {H : Type*} [AddCommGroup H] [Fintype H] {n m : ℕ}
  (θ : H →+ Site ((P.chainScales n m).cellNum (n + 1))) (ψ₀ : AddChar H ℂ)

/-- **The Feynman operator of the cosets of the chain at `U = 1` commutes with all the
translations** of the top lattice, `1` being fixed by them
(`isTranslationCovariant_chainCosetFeynmanOperator`,
`IsTranslationCovariant.isIntertwiningMap_apply_one`). -/
theorem isIntertwiningMap_chainCosetFeynmanOperator_one :
    (P.levelBondRep n m θ 0).IsIntertwiningMap (P.levelBondRep n m θ 0)
      (P.chainCosetFeynmanOperator n m θ ψ₀ 1) :=
  (P.isTranslationCovariant_chainCosetFeynmanOperator θ ψ₀).isIntertwiningMap_apply_one

/-- **The covariance of the cosets at `U = 1` commutes with all the translations** of the top
lattice (`isTranslationCovariant_cosetLevelCovariance`,
`IsTranslationCovariant.isIntertwiningMap_apply_one`). -/
theorem isIntertwiningMap_cosetLevelCovariance_one {j : ℕ} (hj : j ≤ n + 1) :
    (P.levelBondRep n m θ j).IsIntertwiningMap (P.levelBondRep n m θ j)
      (P.cosetLevelCovariance n m θ ψ₀ 1 j) :=
  (P.isTranslationCovariant_cosetLevelCovariance θ ψ₀ hj).isIntertwiningMap_apply_one

/-- **The ghost operator of the cosets of the level `j` at `U = 1` commutes with all the
translations** of the top lattice (`isTranslationCovariant_cosetLevelGhostOperator`,
`IsTranslationCovariant.isIntertwiningMap_apply_one`). -/
theorem isIntertwiningMap_cosetLevelGhostOperator_one {j : ℕ} (hj : j ≤ n + 1) :
    (P.levelSiteRep n m θ j).IsIntertwiningMap (P.levelSiteRep n m θ j)
      (P.cosetLevelGhostOperator n m θ ψ₀ 1 j) :=
  (P.isTranslationCovariant_cosetLevelGhostOperator θ ψ₀ hj).isIntertwiningMap_apply_one

/-- **The transverse form of the cosets of the level `j` at `U = 1` commutes with all the
translations** of the top lattice (`isTranslationCovariant_cosetLevelTransverseForm`,
`IsTranslationCovariant.isIntertwiningMap_apply_one`). -/
theorem isIntertwiningMap_cosetLevelTransverseForm_one {j : ℕ} (hj : j ≤ n + 1) :
    (P.levelBondRep n m θ j).IsIntertwiningMap (P.levelBondRep n m θ j)
      (P.cosetLevelTransverseForm n m θ ψ₀ 1 j) :=
  (P.isTranslationCovariant_cosetLevelTransverseForm θ ψ₀ hj).isIntertwiningMap_apply_one

/-- **The projection of the cosets onto the gauge directions at `U = 1` commutes with all the
translations** of the top lattice (`isTranslationCovariant_cosetLevelRangeProj`,
`IsTranslationCovariant.isIntertwiningMap_apply_one`), not only with those of the kernel of `ψ₀`
(`isKerIntertwining_cosetLevelRangeProj`). -/
theorem isIntertwiningMap_cosetLevelRangeProj_one {j : ℕ} (hj : j ≤ n + 1) :
    (P.levelBondRep n m θ j).IsIntertwiningMap (P.levelBondRep n m θ j)
      (P.cosetLevelRangeProj n m θ ψ₀ 1 j) :=
  (P.isTranslationCovariant_cosetLevelRangeProj θ ψ₀ hj).isIntertwiningMap_apply_one

end Translations

/-! ### The symbol of the covariance of the cosets -/

/-- **The covariance of the cosets at `U = 1` has a symbol, positive definite off `p ≡ 0`**
(Supplement `S-sec:symbols`, "Symbols": "for `N` larger than the ranges of the local operators the
fibre of each operator at `U = 1` is its infinite-volume symbol, because inverses, projections,
and Schur complements are taken fibrewise"; `S-eq:two-brackets`): along the chain, the fibres of
the complex extension of `S̃_j(1) = Q_j(1) Δ̃(1)⁻¹ Q_j(1)ᵀ` (`cosetLevelCovariance`) at the plane
waves of the labels `q' ∉ ℤq` are a function `s(p')` of the momentum alone, periodic and
continuous off `p' ≡ 0`, and `s(p')` is positive definite at `p' ≢ 0`.

The proof: `s = q F⁻¹ q^*` (`RealForm.averageCovariance`), with `q` the symbol of the composite
`Q_j(1)` of the steps (`exists_hasFibreSymbol_seqComp_chainLevelStep_one`) and `F` the symbol of
the Feynman operator of the cosets `Δ̃(1)` off the coset `ℤq`: at `U = 1` it is `𝐇(1) + D(1) D(1)ᵀ
+ Q₀`, the Laplacian of the components off `ℤq`, with the symbol `σ₀^* σ₀` on each component
(`levelFeynmanSymbol`, `isTorusSymbolAlong_blochFibre_extend_chainCosetFeynmanOperator_one`),
positive definite at `p ≢ 0` (`isPosDef_levelFeynmanSymbol`), so that `F⁻¹` is the symbol of
`Δ̃(1)⁻¹` (`IsTorusSymbolAlong.blochFibre_ringInverse`). The symbol of the covariance of the
average is that of the symbols (`IsTorusSymbolAlong.blochFibre_realFormAverageCovariance`), and it
is positive definite since `q(p)` is onto (`exists_hasFibreSymbol_seqComp_chainLevelStep_one`,
`RealForm.IsPosDef.averageCovariance`). -/
theorem exists_isTorusSymbolAlong_cosetLevelCovariance_one (n j : ℕ) (hj : j ≤ n + 1) :
    ∃ s : EuclideanSpace ℝ (Fin 4) → Module.End ℂ (Fin 4 × (Fin 4 → Fin (L ^ (n + 1 - j))) → 𝔤ᶜ),
      IsTorusSymbolAlong atTop (fun m ↦ (P.chainScales n m).cellNum (n + 1)) {0}
        (fun m q' q ↦ blochFibre (P.towerBondChart n m j hj) (P.towerBondChart n m j hj)
          (planeWave q') ((cellForm (Fin 4 × Site (P.levelSize n m j))).extend
            (P.cosetLevelCovariance n m (AddMonoidHom.id _) (planeWave q) 1 j)))
        (fun p' _ ↦ s p') ∧
      ∀ p, 0 < momentumDist p →
        (cellForm (Fin 4 × (Fin 4 → Fin (L ^ (n + 1 - j))))).IsPosDef (s p) := by
  obtain ⟨q, hq, hc, hper, hsurj⟩ := P.exists_hasFibreSymbol_seqComp_chainLevelStep_one n j hj
  have hreg (x : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4))
      (hx : x ∈ torusSymbolRegularSet {0}) : 0 < momentumDist x.1 :=
    momentumDist_fst_pos_of_mem_torusSymbolRegularSet (Finset.mem_singleton_self 0) hx
  -- the Feynman operator commutes with the translations
  have hFi (m : ℕ) (q : Site ((P.chainScales n m).cellNum (n + 1))) :=
    isIntertwiningMap_chainCosetFeynmanOperator_one (P := P) (m := m) (AddMonoidHom.id _)
      (planeWave q)
  -- the symbol `q F⁻¹ q^*` of `S̃_j(1) = Q_j(1) Δ̃(1)⁻¹ Q_j(1)ᵀ`
  have hS := IsTorusSymbolAlong.blochFibre_realFormAverageCovariance
    (LieSpace.realForm G.lieInput_of_compactSpace) (LieSpace.realForm G.lieInput_of_compactSpace)
    (P.isTorusSymbolAlong_blochFibre_extend_chainCosetFeynmanOperator_one n)
    (fun m q ↦ (isComplexification_bondTranslationRep _ _).isIntertwiningMap_extend (hFi m q))
    (.of_forall fun m q ↦ (P.isUnit_chainCosetFeynmanOperator_one _ _).map
      (cellForm (Fin 4 × Site (P.levelSize n m 0))).extendAlgHom)
    (fun x hx ↦ P.isUnit_levelFeynmanSymbol n (hreg x hx)) hq
    (.of_forall fun m ↦
      P.isIntertwiningMap_translation_complexSeqComp_chainLevelStep_one hj (m := m)) hc hper
  exact ⟨_, (hS.mono (S' := {0}) (by decide)).congr
    (fun m q' q ↦ by rw [cosetLevelCovariance, RealForm.extend_averageCovariance
      (cellForm (Fin 4 × Site (P.levelSize n m 0)))]) fun _ _ ↦ rfl,
    fun p hp ↦ (P.isPosDef_levelFeynmanSymbol n hp).averageCovariance (hsurj p)⟩

/-! ### The symbol of the ghost operator -/

/-- **The symbol of the ghost operator of the cosets at `U = 1`** (Supplement `S-eq:two-brackets`,
the operator `Γ̃ = D̄ᵀ S̃⁻¹ D̄ + P₀`; `S-sec:symbols`, "Symbols": "inverses, projections, and Schur
complements are taken fibrewise"), from a symbol `s` of the covariance `S̃_j(1)`:
`σ(p)^* s(p)⁻¹ σ(p)`, `σ` the symbol of `D̄_j(1)` (`levelGaugeSymbol`); the projection `P₀` onto
the coset does not contribute off it. -/
def levelGhostSymbol (n j : ℕ)
    (s : EuclideanSpace ℝ (Fin 4) → Module.End ℂ (Fin 4 × (Fin 4 → Fin (L ^ (n + 1 - j))) → 𝔤ᶜ))
    (p : EuclideanSpace ℝ (Fin 4)) : Module.End ℂ ((Fin 4 → Fin (L ^ (n + 1 - j))) → 𝔤ᶜ) :=
  (cellForm (Fin 4 → Fin (L ^ (n + 1 - j)))).adjoint
      (cellForm (Fin 4 × (Fin 4 → Fin (L ^ (n + 1 - j))))) (P.levelGaugeSymbol n j p) ∘ₗ
    Ring.inverse (s p) ∘ₗ P.levelGaugeSymbol n j p

/-- **The symbol of the ghost operator is invertible off `p ≡ 0`**, where the symbol of the
covariance is positive definite: `s(p)⁻¹` is positive definite and `σ(p)` injective
(`levelGaugeSymbol_injective`), so `σ^* s⁻¹ σ` is positive definite
(`RealForm.IsPosDef.adjoint_comp_comp`). -/
theorem isUnit_levelGhostSymbol (n j : ℕ)
    {s : EuclideanSpace ℝ (Fin 4) → Module.End ℂ (Fin 4 × (Fin 4 → Fin (L ^ (n + 1 - j))) → 𝔤ᶜ)}
    {p : EuclideanSpace ℝ (Fin 4)} (hp : 0 < momentumDist p)
    (hs : (cellForm (Fin 4 × (Fin 4 → Fin (L ^ (n + 1 - j))))).IsPosDef (s p)) :
    IsUnit (P.levelGhostSymbol n j s p) :=
  (hs.ringInverse.adjoint_comp_comp (e := cellForm (Fin 4 → Fin (L ^ (n + 1 - j))))
    (P.levelGaugeSymbol_injective n j (momentumDist_pos_iff.1 hp))).isUnit

/-- **The symbol of the ghost operator of the cosets at `U = 1`** (Supplement `S-sec:symbols`,
"Symbols": "inverses, projections, and Schur complements are taken fibrewise"): if the covariance
`S̃_j(1)` has the symbol `s` along the chain, positive definite at `p' ≢ 0`, then the fibres of the
complex extension of `Γ̃_j(1) = D̄_j(1)ᵀ S̃_j(1)⁻¹ D̄_j(1) + P₀` (`cosetLevelGhostOperator`) at the
plane waves of the labels `q' ∉ ℤq` are eventually `σ^* s⁻¹ σ` at the momentum `p'` of `q'`
(`levelGhostSymbol`).  The operators commute with all the translations
(`isIntertwiningMap_cosetLevelCovariance_one`), so the fibres of their composites and inverses are
the composites and inverses of the fibres (`IsTorusSymbolAlong.blochFibre_comp`,
`IsTorusSymbolAlong.blochFibre_ringInverse`), and `P₀` vanishes on the fibres off `ℤq`
(`blochFibre_extend_realBlochProj_blochPair_zero`). -/
theorem isTorusSymbolAlong_blochFibre_extend_cosetLevelGhostOperator_one (n j : ℕ)
    (hj : j ≤ n + 1)
    {s : EuclideanSpace ℝ (Fin 4) → Module.End ℂ (Fin 4 × (Fin 4 → Fin (L ^ (n + 1 - j))) → 𝔤ᶜ)}
    (hs : IsTorusSymbolAlong atTop (fun m ↦ (P.chainScales n m).cellNum (n + 1)) {0}
      (fun m q' q ↦ blochFibre (P.towerBondChart n m j hj) (P.towerBondChart n m j hj)
        (planeWave q') ((cellForm (Fin 4 × Site (P.levelSize n m j))).extend
          (P.cosetLevelCovariance n m (AddMonoidHom.id _) (planeWave q) 1 j)))
      (fun p' _ ↦ s p'))
    (hpos : ∀ p, 0 < momentumDist p →
      (cellForm (Fin 4 × (Fin 4 → Fin (L ^ (n + 1 - j))))).IsPosDef (s p)) :
    IsTorusSymbolAlong atTop (fun m ↦ (P.chainScales n m).cellNum (n + 1)) {0}
      (fun m q' q ↦ blochFibre (P.towerChart n m j hj) (P.towerChart n m j hj) (planeWave q')
        ((cellForm (Site (P.levelSize n m j))).extend
          (P.cosetLevelGhostOperator n m (AddMonoidHom.id _) (planeWave q) 1 j)))
      fun p' _ ↦ P.levelGhostSymbol n j s p' := by
  have hreg (x : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4))
      (hx : x ∈ torusSymbolRegularSet {0}) : 0 < momentumDist x.1 :=
    momentumDist_fst_pos_of_mem_torusSymbolRegularSet (Finset.mem_singleton_self 0) hx
  have hSi (m : ℕ) (q : Site ((P.chainScales n m).cellNum (n + 1))) :=
    isIntertwiningMap_cosetLevelCovariance_one (P := P) (m := m) (AddMonoidHom.id _)
      (planeWave q) hj
  have hM (m : ℕ) (q : Site ((P.chainScales n m).cellNum (n + 1))) :=
    (isComplexification_bondTranslationRep _ _).isIntertwiningMap_extend (hSi m q).ringInverse
  have hDi (m : ℕ) := P.isIntertwiningMap_translation_complexChainLevelGaugeAction_one hj (m := m)
  -- the symbols of `D̄_j(1)`, `D̄_j(1)ᵀ` and `S̃_j(1)⁻¹`
  have hD := (P.hasFibreSymbol_chainLevelGaugeAction_one n j hj).isTorusSymbolAlong
    (K := fun m ↦ (P.chainScales n m).cellNum (n + 1))
    (fun ℓ hℓ p ↦ P.levelGaugeSymbol_add_of_mem_cubicLattice n j p hℓ)
    (P.continuous_levelGaugeSymbol n j).continuousOn
  have hDa := (P.hasFibreSymbol_adjoint_chainLevelGaugeAction_one n j hj).isTorusSymbolAlong
    (K := fun m ↦ (P.chainScales n m).cellNum (n + 1))
    (fun ℓ hℓ p ↦ by simp only [P.levelGaugeSymbol_add_of_mem_cubicLattice n j p hℓ])
    (P.continuous_adjoint_levelGaugeSymbol n j).continuousOn
  have ha := (hs.blochFibre_ringInverse
    (fun m q ↦ (isComplexification_bondTranslationRep _ _).isIntertwiningMap_extend (hSi m q))
    (.of_forall fun m q ↦ (isUnit_cosetLevelCovariance_one _ _ hj).map
        (cellForm (Fin 4 × Site (P.levelSize n m j))).extendAlgHom)
    fun x hx ↦ (hpos _ (hreg x hx)).isUnit).congr
    (fun m q' q ↦ by rw [← RealForm.extend_ringInverse]) fun _ _ ↦ rfl
  -- the symbol `σ^* a σ`, the regularisation `P₀` vanishing off `ℤq`
  refine (((hD.blochFibre_comp_of_isIntertwiningMap (.of_forall fun m _ ↦ hDi m)
    (ha.blochFibre_comp_of_isIntertwiningMap (.of_forall hM) hDa)).mono
      (S' := {0}) (by decide)).congr
    (fun _ _ _ ↦ rfl) (M₁ := fun p' _ ↦ P.levelGhostSymbol n j s p')
    (fun p' p ↦ by simp only [levelGhostSymbol, LinearMap.comp_assoc])
    ).congr_of_eventually (.of_forall fun m q _ q' hq' ↦ ?_)
  have h₀ := blochFibre_extend_realBlochProj_blochPair_zero (P.towerChart n m j hj)
    (ρ := P.levelSiteRep n m (AddMonoidHom.id _) j) (e := cellForm (Site (P.levelSize n m j)))
    (isComplexification_siteTranslationRep (P.towerTranslationHom n m j) _) hq'
  rw [cosetLevelGhostOperator, RealForm.extend_add, blochFibre_add, h₀, add_zero]
  simp only [← RealForm.extendHom_self, complexChainLevelGaugeAction,
    ← RealForm.extendHom_comp, LinearMap.comp_assoc]

/-! ### The symbols of the transverse form and of the split -/

/-- **The symbol of the transverse form of the cosets at `U = 1`**, from a symbol `s` of the
covariance `S̃_j(1)`: the Schur complement `a - a σ (σ^* a σ)⁻¹ σ^* a` of `a = s(p)⁻¹` on the
range of the symbol `σ(p)` of `D̄_j(1)` (`RealForm.schurComplement`, `levelGaugeSymbol`). -/
def levelTransverseFormSymbol (n j : ℕ)
    (s : EuclideanSpace ℝ (Fin 4) → Module.End ℂ (Fin 4 × (Fin 4 → Fin (L ^ (n + 1 - j))) → 𝔤ᶜ))
    (p : EuclideanSpace ℝ (Fin 4)) :
    Module.End ℂ (Fin 4 × (Fin 4 → Fin (L ^ (n + 1 - j))) → 𝔤ᶜ) :=
  (cellForm (Fin 4 → Fin (L ^ (n + 1 - j)))).schurComplement
    (cellForm (Fin 4 × (Fin 4 → Fin (L ^ (n + 1 - j))))) (Ring.inverse (s p))
    (P.levelGaugeSymbol n j p)

/-- **The symbol of the transverse form of the split at `U = 1`**, from a symbol `s` of the
covariance `S̃_j(1)`: `(1 - R) δ (1 - R) + R`, `R` the symbol of `Q(1)` (`levelRangeProjSymbol`)
and `δ` that of the transverse form of the cosets (`levelTransverseFormSymbol`). -/
def levelSplitFormSymbol (n j : ℕ)
    (s : EuclideanSpace ℝ (Fin 4) → Module.End ℂ (Fin 4 × (Fin 4 → Fin (L ^ (n + 1 - j))) → 𝔤ᶜ))
    (p : EuclideanSpace ℝ (Fin 4)) :
    Module.End ℂ (Fin 4 × (Fin 4 → Fin (L ^ (n + 1 - j))) → 𝔤ᶜ) :=
  (1 - P.levelRangeProjSymbol n j p) * P.levelTransverseFormSymbol n j s p *
      (1 - P.levelRangeProjSymbol n j p) +
    P.levelRangeProjSymbol n j p

/-- **The symbol of the split is invertible off `p ≡ 0`** (Supplement `S-prop:top-level` (c):
"`γ'₀ |p̂|² ≤ Δ⁰(p)`"), where the symbol of the covariance is positive definite: then `s(p)⁻¹` is
positive definite, `σ(p)` is injective (`levelGaugeSymbol_injective`), and
`(1 - R) δ (1 - R) + R` is invertible
(`RealForm.IsPosDef.isUnit_compl_schurComplement_compl_add_rangeProj`). -/
theorem isUnit_levelSplitFormSymbol (n j : ℕ)
    {s : EuclideanSpace ℝ (Fin 4) → Module.End ℂ (Fin 4 × (Fin 4 → Fin (L ^ (n + 1 - j))) → 𝔤ᶜ)}
    {p : EuclideanSpace ℝ (Fin 4)} (hp : 0 < momentumDist p)
    (hs : (cellForm (Fin 4 × (Fin 4 → Fin (L ^ (n + 1 - j))))).IsPosDef (s p)) :
    IsUnit (P.levelSplitFormSymbol n j s p) := by
  rw [levelSplitFormSymbol, levelTransverseFormSymbol, levelRangeProjSymbol]
  have h := RealForm.IsPosDef.isUnit_compl_schurComplement_compl_add_rangeProj
    (cellForm (Fin 4 → Fin (L ^ (n + 1 - j)))) _ hs.ringInverse
    (P.levelGaugeSymbol_injective n j (momentumDist_pos_iff.1 hp))
  -- The two sides differ only in the `ℂ`-module of the fields `D → 𝔤ᶜ`: `Pi.Function.module` in
  -- the type of the symbols, `Pi.module` in `RealForm.piLp`, which is stated for dependent
  -- families.  They agree up to unfolding instances, but `exact` at the default transparency
  -- unfolds the definitions around them and runs out of recursion depth.
  with_reducible exact h

/-- **The symbol of the transverse form of the cosets at `U = 1`** (Supplement `S-prop:top-level`
(a), (c); `S-sec:symbols`, "Symbols": "inverses, projections, and Schur complements are taken
fibrewise"): if the covariance `S̃_j(1)` has the symbol `s` along the chain, positive definite at
`p' ≢ 0`, then the fibres of the complex extension of
`Δ̃_j(1) = S̃⁻¹ - S̃⁻¹ D̄_j Γ̃_j⁻¹ D̄_jᵀ S̃⁻¹` (`cosetLevelTransverseForm`) at the plane waves of
the labels `q' ∉ ℤq` are eventually `a - a σ (σ^* a σ)⁻¹ σ^* a` at the momentum `p'` of `q'`,
`a = s(p')⁻¹` (`levelTransverseFormSymbol`).  The operators commute with all the translations
(`isIntertwiningMap_cosetLevelCovariance_one` etc.), so the fibres of their composites and
inverses are the composites and inverses of the fibres (`IsTorusSymbolAlong.blochFibre_comp`,
`IsTorusSymbolAlong.blochFibre_ringInverse`), and the regularising projection `P₀` of
`Γ̃_j(1) = D̄_jᵀ S̃⁻¹ D̄_j + P₀` vanishes on the fibres off `ℤq`
(`blochFibre_extend_realBlochProj_blochPair_zero`). -/
theorem isTorusSymbolAlong_blochFibre_extend_cosetLevelTransverseForm_one (n j : ℕ)
    (hj : j ≤ n + 1)
    {s : EuclideanSpace ℝ (Fin 4) → Module.End ℂ (Fin 4 × (Fin 4 → Fin (L ^ (n + 1 - j))) → 𝔤ᶜ)}
    (hs : IsTorusSymbolAlong atTop (fun m ↦ (P.chainScales n m).cellNum (n + 1)) {0}
      (fun m q' q ↦ blochFibre (P.towerBondChart n m j hj) (P.towerBondChart n m j hj)
        (planeWave q') ((cellForm (Fin 4 × Site (P.levelSize n m j))).extend
          (P.cosetLevelCovariance n m (AddMonoidHom.id _) (planeWave q) 1 j)))
      (fun p' _ ↦ s p'))
    (hpos : ∀ p, 0 < momentumDist p →
      (cellForm (Fin 4 × (Fin 4 → Fin (L ^ (n + 1 - j))))).IsPosDef (s p)) :
    IsTorusSymbolAlong atTop (fun m ↦ (P.chainScales n m).cellNum (n + 1)) {0}
      (fun m q' q ↦ blochFibre (P.towerBondChart n m j hj) (P.towerBondChart n m j hj)
        (planeWave q') ((cellForm (Fin 4 × Site (P.levelSize n m j))).extend
          (P.cosetLevelTransverseForm n m (AddMonoidHom.id _) (planeWave q) 1 j)))
      fun p' _ ↦ P.levelTransverseFormSymbol n j s p' := by
  have hreg (x : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4))
      (hx : x ∈ torusSymbolRegularSet {0}) : 0 < momentumDist x.1 :=
    momentumDist_fst_pos_of_mem_torusSymbolRegularSet (Finset.mem_singleton_self 0) hx
  -- the operators commute with the translations
  have hSi (m : ℕ) (q : Site ((P.chainScales n m).cellNum (n + 1))) :=
    isIntertwiningMap_cosetLevelCovariance_one (P := P) (m := m) (AddMonoidHom.id _)
      (planeWave q) hj
  have hΓi (m : ℕ) (q : Site ((P.chainScales n m).cellNum (n + 1))) :=
    isIntertwiningMap_cosetLevelGhostOperator_one (P := P) (m := m) (AddMonoidHom.id _)
      (planeWave q) hj
  have hM (m : ℕ) (q : Site ((P.chainScales n m).cellNum (n + 1))) :=
    (isComplexification_bondTranslationRep _ _).isIntertwiningMap_extend (hSi m q).ringInverse
  have hG (m : ℕ) (q : Site ((P.chainScales n m).cellNum (n + 1))) :=
    (isComplexification_siteTranslationRep _ _).isIntertwiningMap_extend (hΓi m q).ringInverse
  have hDi (m : ℕ) := P.isIntertwiningMap_translation_complexChainLevelGaugeAction_one hj (m := m)
  have hDai (m : ℕ) :=
    P.isIntertwiningMap_translation_complexAdjointChainLevelGaugeAction_one hj (m := m)
  -- the symbols of `D̄_j(1)`, `D̄_j(1)ᵀ` and `S̃_j(1)⁻¹`
  have hD := (P.hasFibreSymbol_chainLevelGaugeAction_one n j hj).isTorusSymbolAlong
    (K := fun m ↦ (P.chainScales n m).cellNum (n + 1))
    (fun ℓ hℓ p ↦ P.levelGaugeSymbol_add_of_mem_cubicLattice n j p hℓ)
    (P.continuous_levelGaugeSymbol n j).continuousOn
  have hDa := (P.hasFibreSymbol_adjoint_chainLevelGaugeAction_one n j hj).isTorusSymbolAlong
    (K := fun m ↦ (P.chainScales n m).cellNum (n + 1))
    (fun ℓ hℓ p ↦ by simp only [P.levelGaugeSymbol_add_of_mem_cubicLattice n j p hℓ])
    (P.continuous_adjoint_levelGaugeSymbol n j).continuousOn
  have ha := (hs.blochFibre_ringInverse
    (fun m q ↦ (isComplexification_bondTranslationRep _ _).isIntertwiningMap_extend (hSi m q))
    (.of_forall fun m q ↦ (isUnit_cosetLevelCovariance_one _ _ hj).map
        (cellForm (Fin 4 × Site (P.levelSize n m j))).extendAlgHom)
    fun x hx ↦ (hpos _ (hreg x hx)).isUnit).congr
    (fun m q' q ↦ by rw [← RealForm.extend_ringInverse]) fun _ _ ↦ rfl
  -- the symbol `σ^* a σ` of `Γ̃_j(1)`
  have hΓ := P.isTorusSymbolAlong_blochFibre_extend_cosetLevelGhostOperator_one n j hj hs hpos
  have hΓinv := (hΓ.blochFibre_ringInverse
    (fun m q ↦ (isComplexification_siteTranslationRep _ _).isIntertwiningMap_extend (hΓi m q))
    (.of_forall fun m q ↦ (isUnit_cosetLevelGhostOperator_one _ _ hj).map
        (cellForm (Site (P.levelSize n m j))).extendAlgHom)
    fun x hx ↦ P.isUnit_levelGhostSymbol n j (hreg x hx) (hpos _ (hreg x hx))).congr
    (fun m q' q ↦ by rw [← RealForm.extend_ringInverse]) fun _ _ ↦ rfl
  -- the symbol `a - a σ (σ^* a σ)⁻¹ σ^* a` of `Δ̃_j(1)`
  have h₁ := hD.blochFibre_comp_of_isIntertwiningMap (.of_forall fun m _ ↦ hDi m) ha
  have h₂ := hΓinv.blochFibre_comp_of_isIntertwiningMap (.of_forall hG) h₁
  have h₃ := hDa.blochFibre_comp_of_isIntertwiningMap (.of_forall fun m _ ↦ hDai m) h₂
  have h₄ := ha.blochFibre_comp_of_isIntertwiningMap (.of_forall hM) h₃
  refine (ha.sub (h₄.mono (S' := {0}) (by decide))).congr (fun m q' q ↦ ?_) fun p' p ↦ ?_
  · rw [← blochFibre_sub, cosetLevelTransverseForm, LinearMap.regularisedSchurComplement,
      RealForm.extend_sub]
    simp only [← RealForm.extendHom_self, complexChainLevelGaugeAction,
      ← RealForm.extendHom_comp, LinearMap.comp_assoc]
    rfl
  · simp only [levelTransverseFormSymbol, RealForm.schurComplement,
      levelGhostSymbol, LinearMap.comp_assoc]

/-- **The symbol of the transverse form of the split at `U = 1`** (Supplement `S-prop:top-level`
(a), (c): `P_T Δ_k P_T` on the fixed transverse space `T₀`; `S-sec:symbols`, "Symbols"): if the
covariance `S̃_j(1)` has the symbol `s` along the chain, positive definite at `p' ≢ 0`, then the
fibres of the complex extension of
`A₁(1) = P_T Δ̃_j(1) P_T + Q(1)` (`cosetLevelSplitForm`) at the plane waves of the labels
`q' ∉ ℤq` are eventually `(1 - R) δ (1 - R) + R` at the momentum `p'` of `q'`
(`levelSplitFormSymbol`), with the symbols `R` of `Q(1)`
(`isTorusSymbolAlong_blochFibre_extend_cosetLevelRangeProj_one`) and `δ` of `Δ̃_j(1)`
(`isTorusSymbolAlong_blochFibre_extend_cosetLevelTransverseForm_one`). -/
theorem isTorusSymbolAlong_blochFibre_extend_cosetLevelSplitForm_one (n j : ℕ) (hj : j ≤ n + 1)
    {s : EuclideanSpace ℝ (Fin 4) → Module.End ℂ (Fin 4 × (Fin 4 → Fin (L ^ (n + 1 - j))) → 𝔤ᶜ)}
    (hs : IsTorusSymbolAlong atTop (fun m ↦ (P.chainScales n m).cellNum (n + 1)) {0}
      (fun m q' q ↦ blochFibre (P.towerBondChart n m j hj) (P.towerBondChart n m j hj)
        (planeWave q') ((cellForm (Fin 4 × Site (P.levelSize n m j))).extend
          (P.cosetLevelCovariance n m (AddMonoidHom.id _) (planeWave q) 1 j)))
      (fun p' _ ↦ s p'))
    (hpos : ∀ p, 0 < momentumDist p →
      (cellForm (Fin 4 × (Fin 4 → Fin (L ^ (n + 1 - j))))).IsPosDef (s p)) :
    IsTorusSymbolAlong atTop (fun m ↦ (P.chainScales n m).cellNum (n + 1)) {0}
      (fun m q' q ↦ blochFibre (P.towerBondChart n m j hj) (P.towerBondChart n m j hj)
        (planeWave q') ((cellForm (Fin 4 × Site (P.levelSize n m j))).extend
          (P.cosetLevelSplitForm n m (AddMonoidHom.id _) (planeWave q) 1 j)))
      fun p' _ ↦ P.levelSplitFormSymbol n j s p' := by
  have hδ := P.isTorusSymbolAlong_blochFibre_extend_cosetLevelTransverseForm_one n j hj hs hpos
  have hR := P.isTorusSymbolAlong_blochFibre_extend_cosetLevelRangeProj_one n j hj
  -- `Δ̃_j(1)` and `1 - Q(1)` commute with the translations
  have hδi (m : ℕ) (q : Site ((P.chainScales n m).cellNum (n + 1))) :=
    (isComplexification_bondTranslationRep _ _).isIntertwiningMap_extend
      (isIntertwiningMap_cosetLevelTransverseForm_one (P := P) (m := m) (AddMonoidHom.id _)
        (planeWave q) hj)
  have hTi (m : ℕ) (q : Site ((P.chainScales n m).cellNum (n + 1))) :
      (translation ℂ 𝔤ᶜ _ _).IsIntertwiningMap (translation ℂ 𝔤ᶜ _ _)
        (1 - (cellForm (Fin 4 × Site (P.levelSize n m j))).extend
          (P.cosetLevelRangeProj n m (AddMonoidHom.id _) (planeWave q) 1 j)) :=
    ((translation ℂ 𝔤ᶜ _ _).isIntertwiningMap_id).sub
      ((isComplexification_bondTranslationRep _ _).isIntertwiningMap_extend
        (isIntertwiningMap_cosetLevelRangeProj_one (P := P) (m := m) (AddMonoidHom.id _)
          (planeWave q) hj))
  -- the symbol `1 - R` of `P_T = 1 - Q(1)`
  have hT := ((IsTorusSymbolAlong.const {0} 1).sub hR).congr (g₁ := fun m q' q ↦
      blochFibre (P.towerBondChart n m j hj) (P.towerBondChart n m j hj) (planeWave q')
        (1 - (cellForm (Fin 4 × Site (P.levelSize n m j))).extend
          (P.cosetLevelRangeProj n m (AddMonoidHom.id _) (planeWave q) 1 j)))
    (fun m q' q ↦ by simp only [blochFibre_sub, Module.End.one_eq_id, blochFibre_id])
    fun _ _ ↦ rfl
  have h₁ := hδ.blochFibre_comp_of_isIntertwiningMap (.of_forall hδi) hT
  have h₂ := hT.blochFibre_comp_of_isIntertwiningMap (.of_forall hTi) h₁
  refine ((h₂.mono (S' := {0}) (by decide)).add hR).congr (fun m q' q ↦ ?_) fun p' p ↦ ?_
  · rw [← blochFibre_add]
    congr 1
    simp only [cosetLevelSplitForm, ← RealForm.extendAlgHom_apply, ← Module.End.mul_eq_comp,
      map_add, map_mul, map_sub, map_one, mul_assoc]
  · simp only [levelSplitFormSymbol, Module.End.mul_eq_comp]

end ZeroCouplingSetting

end CoreLean.WilsonLoop
