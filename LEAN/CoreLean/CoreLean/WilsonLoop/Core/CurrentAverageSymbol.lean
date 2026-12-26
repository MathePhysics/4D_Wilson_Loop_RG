module

public import CoreLean.WilsonLoop.Core.BlochVertexFamilyField
public import CoreLean.WilsonLoop.Core.LevelCurrentField
public import CoreLean.WilsonLoop.Core.WindowLoopIntegrand

/-!
# The symbol of the transposed average of the current

Supplement `S-eq:current-leg`, `S-sec:symbols` ("Symbols"): the leg of the current is
`j₁ = Q_{n+1}ᵀ Δ_{n+1} B`, and the insertions of the current are read at `Q_{n+1}ᵀ` of the fields
of the top lattice.  The transpose `Q_{n+1}ᵀ` for the weighted pairing of the currents
(`currentAverageTranspose`), as a linear map from the fields of the bonds of the top lattice to
those of the fine lattice, commutes with the translations and has a continuous periodic fibre
symbol.  So a Bloch vertex family in a free current `c` gives one in `B` at `c = Qᵀ B`
(`IsBlochVertexFamilyAlong.comp_field`).

## Main definitions

* `ZeroCouplingSetting.currentAverageField`: `B ↦ Q_{n+1}ᵀ B` as a map of fields.
* `ZeroCouplingSetting.chainAverageOneSymbol`, `ZeroCouplingSetting.currentAverageFieldSymbol`: the
  symbols of `Q_{n+1}(1)` and of `Q_{n+1}ᵀ`.

## Main statements

* `ZeroCouplingSetting.isIntertwiningMap_currentAverageField`,
  `ZeroCouplingSetting.hasFibreSymbol_currentAverageField`,
  `ZeroCouplingSetting.continuous_currentAverageFieldSymbol`,
  `ZeroCouplingSetting.currentAverageFieldSymbol_add_of_mem_cubicLattice`.
* `ZeroCouplingSetting.isVertexFamilyAlong_currentAverageField`: a Bloch vertex family in a free
  current with the symbols `s` is a vertex family in `B` along `c = Qᵀ B`, with the symbols `s` read
  at the symbol of `Qᵀ`.

## References

* Supplement (`BALABAN_SUPPLEMENT.tex`) `S-eq:current-leg`, `S-prop:current-terms`(d),
  `S-sec:symbols` ("Cosets", "Symbols").
-/

@[expose] public section

open Filter Representation AddAction
open scoped Real

noncomputable section

namespace CoreLean.WilsonLoop

open _root_.CoreLean.GaugeGroup

attribute [local instance] AddAction.prodSnd

namespace ZeroCouplingSetting

open scoped TowerAction LinearMap.ModuleTopology

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {L : ℕ}
  (P : ZeroCouplingSetting G L)

local notation "h𝔤" => G.lieInput_of_compactSpace
local notation "𝔤ᶜ" => G.lieCSubmodule h𝔤
local notation "fieldForm " D => RealForm.pi fun _ : D ↦ LieSpace.realForm h𝔤
local notation "cellForm " D => RealForm.piLp (fun _ : D ↦ LieSpace.realForm h𝔤) 2

/-- **`Qᵀ` commutes with the translations of the top lattice** (Supplement `S-sec:symbols`,
"Cosets"). -/
theorem isIntertwiningMap_currentAverageField (n m : ℕ) :
    (translation ℝ (LieSpace G.lieInput_of_compactSpace)
        (Site ((P.chainScales n m).cellNum (n + 1)))
        (Fin 4 × Site ((P.chainScales n m).cellNum (n + 1)))).IsIntertwiningMap
      (P.towerFieldRep n m 0) (P.currentAverageField n m).toLinearMap :=
  ⟨fun g B ↦ by
    have h := congrArg WithLp.ofLp (P.currentAverageTranspose_translation n m g.toAdd B)
    rw [← P.toLp_currentAverageField, ← P.toLp_currentAverageField] at h
    exact h.symm⟩

/-- **The symbol `q(p)` of `Q_{n+1}(1)`** (Supplement `S-sec:symbols`, "Symbols"), from the cells of
the bonds of the fine lattice to those of the top lattice: the composite of the symbols of the
steps (`exists_hasFibreSymbol_seqComp_chainLevelStep_one`), the only continuous and periodic symbol
of `Q_{n+1}(1)` along the chain (`HasFibreSymbol.unique`). -/
def chainAverageOneSymbol (n : ℕ) : EuclideanSpace ℝ (Fin 4) →
    (Fin 4 × (Fin 4 → Fin (L ^ (n + 1))) → 𝔤ᶜ) →ₗ[ℂ]
      (Fin 4 × (Fin 4 → Fin (L ^ (n + 1 - (n + 1)))) → 𝔤ᶜ) :=
  (P.exists_hasFibreSymbol_seqComp_chainLevelStep_one n (n + 1) le_rfl).choose

/-- **The symbol `t(p) = L^{2(n+1)} q(p)^*` of `Q_{n+1}ᵀ`** (Supplement `S-eq:current-leg`,
`S-sec:symbols`, "Symbols"), from the values at the bonds of a site of the top lattice to the cells
of the bonds of the fine lattice: the adjoint of the symbol of `Q_{n+1}(1)`
(`chainAverageOneSymbol`), whose cells of the top lattice have one point, times the weight of the
pairing of the currents. -/
def currentAverageFieldSymbol (n : ℕ) (p : EuclideanSpace ℝ (Fin 4)) :
    (Fin 4 × Unit → 𝔤ᶜ) →ₗ[ℂ] (Fin 4 × (Fin 4 → Fin (L ^ (n + 1 - 0))) → 𝔤ᶜ) :=
  (((L : ℝ) ^ (2 * (n + 1)) : ℝ) : ℂ) •
    ((cellForm (Fin 4 × (Fin 4 → Fin (L ^ (n + 1))))).adjoint
        (cellForm (Fin 4 × (Fin 4 → Fin (L ^ (n + 1 - (n + 1)))))) (P.chainAverageOneSymbol n p) ∘ₗ
      LinearMap.funLeft ℂ 𝔤ᶜ
        fun d : Fin 4 × (Fin 4 → Fin (L ^ (n + 1 - (n + 1)))) ↦ (d.1, ()))

/-- **The fibres of `Qᵀ` along the chain are its symbol** (Supplement `S-sec:symbols`, "Symbols";
`S-eq:current-leg`): `HasFibreSymbol.adjoint` for `Q_{n+1}(1)`, and the relabelling of the top
fields (`hasFibreSymbol_complexTopFieldCast`). -/
theorem hasFibreSymbol_currentAverageField (n : ℕ) :
    HasFibreSymbol atTop
      (fun m ↦ (FundamentalChart.self
        (Site ((P.chainScales n m).cellNum (n + 1)))).prodSnd (Fin 4))
      (fun m ↦ P.towerBondChart n m 0 (Nat.zero_le _))
      (fun m ↦ (fieldForm (Fin 4 × Site ((P.chainScales n m).cellNum (n + 1)))).extendHom
        (fieldForm (Fin 4 × Site (P.levelSize n m 0)))
        (P.currentAverageField n m).toLinearMap) (P.currentAverageFieldSymbol n) := by
  have hq := (P.exists_hasFibreSymbol_seqComp_chainLevelStep_one n (n + 1) le_rfl).choose_spec.1
  have hQ (m : ℕ) := (isComplexification_bondTranslationRep
    ((P.towerTranslationHom n m 0).comp (AddMonoidHom.id _)) h𝔤).isIntertwiningMap_extendHom
      (isComplexification_bondTranslationRep
        ((P.towerTranslationHom n m (n + 1)).comp (AddMonoidHom.id _)) h𝔤)
      (P.isIntertwiningMap_chainAverageOne (n := n) (m := m))
  have h := (((P.hasFibreSymbol_complexTopFieldCast n).comp
    (hq.adjoint (LieSpace.realForm h𝔤) (LieSpace.realForm h𝔤) (.of_forall hQ))
    (.of_forall fun m ↦ P.isIntertwiningMap_translation_complexTopFieldCast n m)).smul
      (((L : ℝ) ^ (2 * (n + 1)) : ℝ) : ℂ))
  have e (m : ℕ) : (((L : ℝ) ^ (2 * (n + 1)) : ℝ) : ℂ) •
      ((cellForm _).extendHom (cellForm _) (P.chainAverageOne n m).adjoint ∘ₗ
        (fieldForm _).extendHom (cellForm _) (P.topFieldCast n m)) =
      (fieldForm (Fin 4 × Site ((P.chainScales n m).cellNum (n + 1)))).extendHom
        (fieldForm (Fin 4 × Site (P.levelSize n m 0))) (P.currentAverageField n m).toLinearMap := by
    refine RealForm.ext_incl (fieldForm _) fun B ↦ ?_
    rw [RealForm.extendHom_incl, LinearMap.smul_apply, LinearMap.comp_apply,
      RealForm.extendHom_incl, RealForm.extendHom_incl, Complex.coe_smul, ← map_smul]
    exact (congrArg (fieldForm _).incl
      (congrArg WithLp.ofLp (P.toLp_currentAverageField n m B))).symm
  simp only [e] at h
  exact h

/-- The symbol of `Qᵀ` is continuous in the momentum (Supplement `S-sec:symbols`, "Symbols"). -/
theorem continuous_currentAverageFieldSymbol (n : ℕ) :
    Continuous (P.currentAverageFieldSymbol n) := by
  have hq := (P.exists_hasFibreSymbol_seqComp_chainLevelStep_one n (n + 1) le_rfl).choose_spec.2.1
  have hadj := RealForm.continuous_adjoint
    (cellForm (Fin 4 × (Fin 4 → Fin (L ^ (n + 1)))))
    (cellForm (Fin 4 × (Fin 4 → Fin (L ^ (n + 1 - (n + 1))))))
  exact ((hadj.comp hq).linearMap_comp (continuous_const (y := LinearMap.funLeft ℂ 𝔤ᶜ
    fun d : Fin 4 × (Fin 4 → Fin (L ^ (n + 1 - (n + 1)))) ↦ (d.1, ())))).const_smul
      (((L : ℝ) ^ (2 * (n + 1)) : ℝ) : ℂ)

/-- The symbol of `Qᵀ` is periodic modulo `2πℤ⁴` (Supplement `S-sec:symbols`, "Symbols"). -/
theorem currentAverageFieldSymbol_add_of_mem_cubicLattice (n : ℕ) (p : EuclideanSpace ℝ (Fin 4))
    {ℓ : EuclideanSpace ℝ (Fin 4)} (hℓ : ℓ ∈ EuclideanSpace.cubicLattice (Fin 4) π) :
    P.currentAverageFieldSymbol n (p + ℓ) = P.currentAverageFieldSymbol n p := by
  rw [currentAverageFieldSymbol, currentAverageFieldSymbol, chainAverageOneSymbol,
    (P.exists_hasFibreSymbol_seqComp_chainLevelStep_one n (n + 1) le_rfl).choose_spec.2.2.1 ℓ hℓ]

/-- **A Bloch vertex family in the current is a vertex family along `c = Qᵀ B`** (Supplement
`S-prop:current-terms`(d), `S-eq:vertex-symbols`): the symbols of the vertices at the plane waves
of the top lattice are those at the Bloch waves of the current, read at the symbol of `Qᵀ`
(`IsBlochVertexFamilyAlong.comp_field`, `IsBlochVertexFamilyAlong.isVertexFamilyAlong`). -/
theorem isVertexFamilyAlong_currentAverageField {n : ℕ} {D D' V' W' : Type*}
    [AddCommGroup V'] [Module ℂ V'] [AddCommGroup W'] [Module ℂ W'] {Y Y' V W : ℕ → Type*}
    [∀ m, AddAction (Site ((P.chainScales n m).cellNum (n + 1))) (Y m)]
    [∀ m, AddAction (Site ((P.chainScales n m).cellNum (n + 1))) (Y' m)]
    [∀ m, NormedAddCommGroup (V m)] [∀ m, NormedSpace ℝ (V m)] [∀ m, NormedAddCommGroup (W m)]
    [∀ m, NormedSpace ℝ (W m)]
    {c : ∀ m, FundamentalChart (Site ((P.chainScales n m).cellNum (n + 1))) D (Y m)}
    {c' : ∀ m, FundamentalChart (Site ((P.chainScales n m).cellNum (n + 1))) D' (Y' m)}
    {e : ∀ m, RealForm (V m) (Y m → V')} {e' : ∀ m, RealForm (W m) (Y' m → W')}
    {ρ : ∀ m, Representation ℝ (Multiplicative (Site ((P.chainScales n m).cellNum (n + 1)))) (V m)}
    {σ : ∀ m, Representation ℝ (Multiplicative (Site ((P.chainScales n m).cellNum (n + 1)))) (W m)}
    {A : ∀ m, Site ((P.chainScales n m).cellNum (n + 1)) →
      (Fin 4 × Site (P.levelSize n m 0) → LieSpace G.lieInput_of_compactSpace) → V m →L[ℝ] W m}
    {s : BlochVertexSymbols (Fin 4 × (Fin 4 → Fin (L ^ (n + 1 - 0)))) 𝔤ᶜ D V' D' W'}
    (h : IsBlochVertexFamilyAlong atTop c c' (fun m ↦ P.towerBondChart n m 0 (Nat.zero_le _)) e e'
      (fun m ↦ fieldForm (Fin 4 × Site (P.levelSize n m 0))) (fun m ↦ P.towerFieldRep n m 0)
      ρ σ A s) :
    IsVertexFamilyAlong atTop c c' e e' ρ σ (fun m q B ↦ A m q (P.currentAverageField n m B))
      ((s.compField (P.currentAverageFieldSymbol n)).toVertexSymbols (LieSpace.realForm h𝔤)) := by
  have hf := h.comp_field (cz₁ := fun m ↦ (FundamentalChart.self
      (Site ((P.chainScales n m).cellNum (n + 1)))).prodSnd (Fin 4))
    (ez₁ := fun m ↦ fieldForm (Fin 4 × Site ((P.chainScales n m).cellNum (n + 1))))
    (fun _ ↦ RealForm.isComplexification_translation _ _ _)
    (T := P.currentAverageField n) (P.isIntertwiningMap_currentAverageField n)
    (P.hasFibreSymbol_currentAverageField n)
    (fun ℓ hℓ p ↦ P.currentAverageFieldSymbol_add_of_mem_cubicLattice n p hℓ)
    (P.continuous_currentAverageFieldSymbol n).continuousOn
  exact hf.isVertexFamilyAlong

end ZeroCouplingSetting

end CoreLean.WilsonLoop
