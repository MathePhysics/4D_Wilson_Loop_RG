module

public import CoreLean.WilsonLoop.Core.LandauOperatorCLM
public import CoreLean.WilsonLoop.Core.LevelLandauFactors
public import CoreLean.WilsonLoop.Core.OneLoopVertexFamily

/-!
# The symbols of operators on the periodic parts of the fields

A family of real operators of the `ℓ²` fields on tori which commute with the translations has a
continuous periodic Bloch symbol `s`.  On the periodic parts of the fields the symbol is
`U(p) = e^{-i⟨x'_{d'}, p⟩} s(p) e^{i⟨x_d, p⟩}` (`phaseTwist`), for the positions `x_d` of the
points of the cells.  The algebra of the operators, with their adjoints and inverses, passes to `U`,
and a family with `U` and its derivative bounded has, as a constant family, one-loop bounds of the
degree `0` (Supplement `S-sec:symbols`, "Symbols"; `S-prop:current-terms`(d): the regular factors).

## Main definitions

* `HasPeriodicSymbol l c c' e₀ φ φ' C U`: `U` is the symbol of the family `C` on the periodic parts.

## Main statements

* `HasPeriodicSymbol.add`, `.sub`, `.smul`, `.comp`, `.adjoint`, `.ringInverse`, `.id`: the algebra.
* `HasPeriodicSymbol.constraintLaplacianL`, `.averageInverseSqL`, `.landauProjectionL`,
  `.landauOperatorL`: the operators of the Landau gauge.
* `HasPeriodicSymbol.isOneLoopVertexFamily`: the bounds of the constant family.

## References

* Supplement `S-sec:symbols` ("Symbols", "Bloch norms"), `S-prop:current-terms`(d); Core
  `def:landau-operators`.
-/

@[expose] public section

open Filter Representation AddAction ContinuousLinearMap

noncomputable section

namespace CoreLean.WilsonLoop

open scoped LinearMap.ModuleTopology Topology

attribute [local instance] AddAction.prodSnd

variable {D D' D'' E₀ V₀ : Type*} [Fintype D] [Fintype D'] [Fintype D'']
  [NormedAddCommGroup E₀] [InnerProductSpace ℝ E₀] [FiniteDimensional ℝ E₀]
  [AddCommGroup V₀] [Module ℂ V₀] {α : Type*} {K : α → ℕ} [∀ a, NeZero (K a)]
  {Y Y' Y'' : α → Type*} [∀ a, AddAction (Site (K a)) (Y a)] [∀ a, AddAction (Site (K a)) (Y' a)]
  [∀ a, AddAction (Site (K a)) (Y'' a)]

/-- The `ℓ²` fields on a finite set are a topological group. -/
local instance {ι : Type*} [Finite ι] : IsTopologicalAddGroup (PiLp 2 fun _ : ι ↦ E₀) :=
  have := Fintype.ofFinite ι
  inferInstance

/-- The multiples of the `ℓ²` fields on a finite set are continuous. -/
local instance {ι : Type*} [Finite ι] : ContinuousConstSMul ℝ (PiLp 2 fun _ : ι ↦ E₀) :=
  have := Fintype.ofFinite ι
  inferInstance

/-- **A family of real operators of the tori with the symbol `U` on the periodic parts of the
fields** (Supplement `S-sec:symbols`, "Symbols"): the complex extensions commute with the
translations and have a continuous periodic fibre symbol `s`, and
`U(p) = e^{-i φ'_{d'}(p)} s(p) e^{i φ_d(p)}`. -/
structure HasPeriodicSymbol (l : Filter α)
    (c : ∀ a, FundamentalChart (Site (K a)) D (Y a))
    (c' : ∀ a, FundamentalChart (Site (K a)) D' (Y' a)) (e₀ : RealForm E₀ V₀)
    (φ : D → StrongDual ℝ (EuclideanSpace ℝ (Fin 4)))
    (φ' : D' → StrongDual ℝ (EuclideanSpace ℝ (Fin 4)))
    (C : ∀ a, PiLp 2 (fun _ : Y a ↦ E₀) →L[ℝ] PiLp 2 fun _ : Y' a ↦ E₀)
    (U : EuclideanSpace ℝ (Fin 4) →
      PiLp 2 (fun _ : D ↦ e₀.WithInner) →L[ℂ] PiLp 2 fun _ : D' ↦ e₀.WithInner) : Prop where
  isIntertwiningMap : ∀ a, (translation ℂ V₀ (Site (K a)) (Y a)).IsIntertwiningMap
    (translation ℂ V₀ (Site (K a)) (Y' a)) ((RealForm.piLp (fun _ : Y a ↦ e₀) 2).extendHom
      (RealForm.piLp (fun _ : Y' a ↦ e₀) 2) (C a).toLinearMap)
  exists_symbol : ∃ s : EuclideanSpace ℝ (Fin 4) → (D → V₀) →ₗ[ℂ] (D' → V₀),
    HasFibreSymbol l c c' (fun a ↦ (RealForm.piLp (fun _ : Y a ↦ e₀) 2).extendHom
      (RealForm.piLp (fun _ : Y' a ↦ e₀) 2) (C a).toLinearMap) s ∧
    MomentumPeriodic s ∧ Continuous s ∧ U = phaseTwist φ' φ fun p ↦ e₀.cellL e₀ (s p)

namespace HasPeriodicSymbol

variable {l : Filter α} {c : ∀ a, FundamentalChart (Site (K a)) D (Y a)}
  {c' : ∀ a, FundamentalChart (Site (K a)) D' (Y' a)}
  {c'' : ∀ a, FundamentalChart (Site (K a)) D'' (Y'' a)} {e₀ : RealForm E₀ V₀}
  {φ : D → StrongDual ℝ (EuclideanSpace ℝ (Fin 4))}
  {φ' : D' → StrongDual ℝ (EuclideanSpace ℝ (Fin 4))}
  {φ'' : D'' → StrongDual ℝ (EuclideanSpace ℝ (Fin 4))}
  {C C₁ : ∀ a, PiLp 2 (fun _ : Y a ↦ E₀) →L[ℝ] PiLp 2 fun _ : Y' a ↦ E₀}
  {C' : ∀ a, PiLp 2 (fun _ : Y' a ↦ E₀) →L[ℝ] PiLp 2 fun _ : Y'' a ↦ E₀}
  {U U₁ : EuclideanSpace ℝ (Fin 4) →
    PiLp 2 (fun _ : D ↦ e₀.WithInner) →L[ℂ] PiLp 2 fun _ : D' ↦ e₀.WithInner}
  {U' : EuclideanSpace ℝ (Fin 4) →
    PiLp 2 (fun _ : D' ↦ e₀.WithInner) →L[ℂ] PiLp 2 fun _ : D'' ↦ e₀.WithInner}

/-- The symbol on the periodic parts from the fibre symbol. -/
theorem of_hasFibreSymbol {s : EuclideanSpace ℝ (Fin 4) → (D → V₀) →ₗ[ℂ] (D' → V₀)}
    (hC : ∀ a, (translation ℂ V₀ (Site (K a)) (Y a)).IsIntertwiningMap
      (translation ℂ V₀ (Site (K a)) (Y' a)) ((RealForm.piLp (fun _ : Y a ↦ e₀) 2).extendHom
        (RealForm.piLp (fun _ : Y' a ↦ e₀) 2) (C a).toLinearMap))
    (h : HasFibreSymbol l c c' (fun a ↦ (RealForm.piLp (fun _ : Y a ↦ e₀) 2).extendHom
      (RealForm.piLp (fun _ : Y' a ↦ e₀) 2) (C a).toLinearMap) s)
    (hsp : MomentumPeriodic s) (hsc : Continuous s) :
    HasPeriodicSymbol l c c' e₀ φ φ' C (phaseTwist φ' φ fun p ↦ e₀.cellL e₀ (s p)) :=
  ⟨hC, s, h, hsp, hsc, rfl⟩

theorem congr (h : HasPeriodicSymbol l c c' e₀ φ φ' C U) (hC : ∀ a, C₁ a = C a)
    (hU : ∀ p, U₁ p = U p) : HasPeriodicSymbol l c c' e₀ φ φ' C₁ U₁ := by
  rwa [funext hC, funext hU]

/-- **The bounds of the constant family** (Supplement `S-prop:current-terms`(d)): where the symbol
on the periodic parts and its derivative are at most `M`, the family has the degree `0`. -/
theorem isOneLoopVertexFamily [∀ a, Fintype (Y a)] [∀ a, Fintype (Y' a)] {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (h : HasPeriodicSymbol l c c' e₀ φ φ' C U) (hφ : ∀ d, ‖φ d‖ ≤ 2) (hφ' : ∀ d, ‖φ' d‖ ≤ 2)
    {ρ : ∀ a, Representation ℝ (Multiplicative (Site (K a))) (PiLp 2 fun _ : Y a ↦ E₀)}
    {σ : ∀ a, Representation ℝ (Multiplicative (Site (K a))) (PiLp 2 fun _ : Y' a ↦ E₀)}
    (hρ : ∀ a, (RealForm.piLp (fun _ : Y a ↦ e₀) 2).IsComplexification (ρ a)
      (translation ℂ V₀ (Site (K a)) (Y a)))
    (hσ : ∀ a, (RealForm.piLp (fun _ : Y' a ↦ e₀) 2).IsComplexification (σ a)
      (translation ℂ V₀ (Site (K a)) (Y' a))) {M : ℝ}
    (hn : ∀ p, ‖U p‖ ≤ M) (hd : ∀ p, HasFDerivBound U M p) (κ : ℝ) :
    IsOneLoopVertexFamily (E := E) l c c' e₀ e₀ ρ σ (fun a _ _ ↦ C a) 0 κ (5 * M) := by
  obtain ⟨hC, s, hs, hsp, hsc, rfl⟩ := h
  exact .const hρ hσ (fun a _ ↦ ((hρ a).isIntertwiningMap_extendHom_iff (hσ a)).1 (hC a))
    (hs.isTorusSymbolAlong_of_continuousOn hsp {0} hsc.continuousOn)
    ((IsRegularFactor.of_eq_phaseTwist (fun ℓ hℓ p ↦ by rw [hsp ℓ hℓ p]) zero_le_two zero_le_two
      hφ hφ' (fun _ ↦ rfl) hn hd).isSingularFactor.mono (le_of_eq (by ring)))

theorem add [∀ a, Finite (Y' a)] (h : HasPeriodicSymbol l c c' e₀ φ φ' C U)
    (h₁ : HasPeriodicSymbol l c c' e₀ φ φ' C₁ U₁) :
    HasPeriodicSymbol l c c' e₀ φ φ' (fun a ↦ C a + C₁ a) fun p ↦ U p + U₁ p := by
  obtain ⟨hC, s, hs, hsp, hsc, rfl⟩ := h
  obtain ⟨hC₁, s₁, hs₁, hsp₁, hsc₁, rfl⟩ := h₁
  refine ⟨fun a ↦ ?_, fun p ↦ s p + s₁ p, ?_, fun ℓ hℓ p ↦ ?_, hsc.add hsc₁, ?_⟩
  · rw [toLinearMap_add, map_add]
    exact (hC a).add (hC₁ a)
  · simpa only [toLinearMap_add, map_add] using hs.add hs₁
  · beta_reduce
    rw [hsp ℓ hℓ p, hsp₁ ℓ hℓ p]
  · simp only [map_add, phaseTwist_add]

theorem smul [∀ a, Finite (Y' a)]
    (h : HasPeriodicSymbol l c c' e₀ φ φ' C U) (r : ℝ) :
    HasPeriodicSymbol l c c' e₀ φ φ' (fun a ↦ r • C a) fun p ↦ (r : ℂ) • U p := by
  obtain ⟨hC, s, hs, hsp, hsc, rfl⟩ := h
  refine ⟨fun a ↦ ?_, fun p ↦ (r : ℂ) • s p, ?_, fun ℓ hℓ p ↦ ?_, hsc.const_smul (r : ℂ), ?_⟩
  · rw [toLinearMap_smul, map_smul, ← Complex.coe_smul]
    exact (hC a).smul _
  · simpa only [toLinearMap_smul, map_smul, ← Complex.coe_smul] using hs.smul (r : ℂ)
  · beta_reduce
    rw [hsp ℓ hℓ p]
  · simp only [map_smul, phaseTwist_const_smul]

theorem sub [∀ a, Finite (Y' a)] (h : HasPeriodicSymbol l c c' e₀ φ φ' C U)
    (h₁ : HasPeriodicSymbol l c c' e₀ φ φ' C₁ U₁) :
    HasPeriodicSymbol l c c' e₀ φ φ' (fun a ↦ C a - C₁ a) fun p ↦ U p - U₁ p :=
  (h.add (h₁.smul (-1))).congr (fun a ↦ by rw [neg_one_smul, sub_eq_add_neg])
    fun p ↦ by rw [Complex.ofReal_neg, Complex.ofReal_one, neg_one_smul, sub_eq_add_neg]

/-- **The symbol of a composite.** -/
theorem comp (h' : HasPeriodicSymbol l c' c'' e₀ φ' φ'' C' U')
    (h : HasPeriodicSymbol l c c' e₀ φ φ' C U) :
    HasPeriodicSymbol l c c'' e₀ φ φ'' (fun a ↦ C' a ∘L C a) fun p ↦ U' p ∘L U p := by
  obtain ⟨hC, s, hs, hsp, hsc, rfl⟩ := h
  obtain ⟨hC', s', hs', hsp', hsc', rfl⟩ := h'
  have := e₀.finiteDimensional_complex
  have he (a) : (RealForm.piLp (fun _ : Y a ↦ e₀) 2).extendHom
      (RealForm.piLp (fun _ : Y'' a ↦ e₀) 2) (C' a ∘L C a).toLinearMap =
      (RealForm.piLp (fun _ : Y' a ↦ e₀) 2).extendHom (RealForm.piLp (fun _ : Y'' a ↦ e₀) 2)
        (C' a).toLinearMap ∘ₗ (RealForm.piLp (fun _ : Y a ↦ e₀) 2).extendHom
          (RealForm.piLp (fun _ : Y' a ↦ e₀) 2) (C a).toLinearMap :=
    RealForm.extendHom_comp _ _ _ _ _
  refine ⟨fun a ↦ ?_, fun p ↦ s' p ∘ₗ s p, ?_, fun ℓ hℓ p ↦ ?_, hsc'.linearMap_comp hsc, ?_⟩
  · rw [he]
    exact (hC' a).comp (hC a)
  · simpa only [he] using hs.comp hs' (.of_forall hC)
  · beta_reduce
    rw [hsp ℓ hℓ p, hsp' ℓ hℓ p]
  · simp only [RealForm.cellL_comp e₀ e₀]
    rw [phaseTwist_comp (φ' := φ')]

/-- **The symbol of the transposes is the adjoint.** -/
theorem adjoint [∀ a, Fintype (Y a)] [∀ a, Fintype (Y' a)]
    (h : HasPeriodicSymbol l c c' e₀ φ φ' C U) :
    HasPeriodicSymbol l c' c e₀ φ' φ (fun a ↦ ContinuousLinearMap.adjoint (C a))
      fun p ↦ ContinuousLinearMap.adjoint (U p) := by
  obtain ⟨hC, s, hs, hsp, hsc, rfl⟩ := h
  have he (a) : (RealForm.piLp (fun _ : Y' a ↦ e₀) 2).extendHom (RealForm.piLp (fun _ : Y a ↦ e₀) 2)
      (ContinuousLinearMap.adjoint (C a)).toLinearMap =
      (RealForm.piLp (fun _ : Y a ↦ e₀) 2).adjoint (RealForm.piLp (fun _ : Y' a ↦ e₀) 2)
        ((RealForm.piLp (fun _ : Y a ↦ e₀) 2).extendHom (RealForm.piLp (fun _ : Y' a ↦ e₀) 2)
          (C a).toLinearMap) := by
    rw [RealForm.adjoint_extendHom, adjoint_toLinearMap]
  refine ⟨fun a ↦ ?_, _, ?_, fun ℓ hℓ p ↦ ?_, (RealForm.continuous_adjoint
    (RealForm.piLp (fun _ : D ↦ e₀) 2) (RealForm.piLp (fun _ : D' ↦ e₀) 2)).comp hsc, ?_⟩
  · rw [he]
    exact (hC a).realFormAdjoint_translation e₀ e₀
  · simp only [he]
    exact hs.realFormAdjoint e₀ e₀ (.of_forall hC)
  · simp only [Function.comp_apply, hsp ℓ hℓ p]
  · simp only [Function.comp_apply, ← RealForm.adjoint_cellL]
    rw [phaseTwist_adjoint]

section End

variable {C : ∀ a, PiLp 2 (fun _ : Y a ↦ E₀) →L[ℝ] PiLp 2 fun _ : Y a ↦ E₀}
  {U : EuclideanSpace ℝ (Fin 4) →
    PiLp 2 (fun _ : D ↦ e₀.WithInner) →L[ℂ] PiLp 2 fun _ : D ↦ e₀.WithInner}

theorem id : HasPeriodicSymbol l c c e₀ φ φ (fun _ ↦ .id ℝ _) fun _ ↦ .id ℂ _ := by
  have he (a) : (RealForm.piLp (fun _ : Y a ↦ e₀) 2).extendHom (RealForm.piLp (fun _ : Y a ↦ e₀) 2)
      (ContinuousLinearMap.id ℝ (PiLp 2 fun _ : Y a ↦ E₀)).toLinearMap = LinearMap.id := by
    rw [RealForm.extendHom_self]
    exact RealForm.extend_id _
  refine ⟨fun a ↦ ?_, fun _ ↦ LinearMap.id, ?_, fun _ _ _ ↦ rfl, continuous_const, ?_⟩
  · rw [he]
    exact isIntertwiningMap_id _
  · simpa only [he] using HasFibreSymbol.id l c
  · simp only [RealForm.cellL_id, phaseTwist_id]

/-- **The symbol of the inverses.** -/
theorem ringInverse [∀ a, Finite (Y a)] (h : HasPeriodicSymbol l c c e₀ φ φ C U)
    (hC : ∀ a, IsUnit (C a)) (hU : ∀ p, IsUnit (U p)) :
    HasPeriodicSymbol l c c e₀ φ φ (fun a ↦ Ring.inverse (C a)) fun p ↦ Ring.inverse (U p) := by
  obtain ⟨hC', s, hs, hsp, hsc, rfl⟩ := h
  have := e₀.finiteDimensional_complex
  have hsu (p) : IsUnit (s p) := by
    rw [← RealForm.isUnit_cellL_iff e₀]
    exact (isUnit_map_iff ((phaseIsometry e₀.WithInner φ
      p).symm.toContinuousLinearEquiv.conjContinuousAlgEquiv) _).1 (hU p)
  have he (a) : (RealForm.piLp (fun _ : Y a ↦ e₀) 2).extendHom (RealForm.piLp (fun _ : Y a ↦ e₀) 2)
      (Ring.inverse (C a)).toLinearMap = Ring.inverse
        ((RealForm.piLp (fun _ : Y a ↦ e₀) 2).extendHom (RealForm.piLp (fun _ : Y a ↦ e₀) 2)
          (C a).toLinearMap) := by
    have := Fintype.ofFinite (Y a)
    rw [RealForm.extendHom_self, RealForm.extendHom_self, ← RealForm.extend_ringInverse]
    exact congrArg _ (coe_ringInverse (C a))
  have hu (a) : IsUnit ((RealForm.piLp (fun _ : Y a ↦ e₀) 2).extendHom
      (RealForm.piLp (fun _ : Y a ↦ e₀) 2) (C a).toLinearMap) := by
    rw [RealForm.extendHom_self]
    exact ((hC a).map (toLinearMapRingHom (R₁ := ℝ) (M₁ := PiLp 2 fun _ : Y a ↦ E₀))).map
      (RealForm.extendAlgHom _)
  refine ⟨fun a ↦ ?_, fun p ↦ Ring.inverse (s p), ?_, fun ℓ hℓ p ↦ ?_,
    continuousOn_univ.1 (hsc.continuousOn.moduleEnd_ringInverse fun p _ ↦ hsu p), ?_⟩
  · rw [he]
    exact (hC' a).ringInverse
  · simpa only [he] using hs.ringInverse (.of_forall hC') (.of_forall hu)
  · beta_reduce
    rw [hsp ℓ hℓ p]
  · simp only [RealForm.cellL_ringInverse, phaseTwist_ringInverse]

end End

/-! ### The operators of the Landau gauge -/

section Landau

variable {D₀ D₁ D₂ D₄ : Type*} [Fintype D₀] [Fintype D₁] [Fintype D₂] [Fintype D₄]
  {Y₀ Y₁ Y₂ Y₄ : α → Type*} [∀ a, Fintype (Y₀ a)] [∀ a, Fintype (Y₁ a)] [∀ a, Fintype (Y₂ a)]
  [∀ a, Fintype (Y₄ a)] [∀ a, AddAction (Site (K a)) (Y₀ a)] [∀ a, AddAction (Site (K a)) (Y₁ a)]
  [∀ a, AddAction (Site (K a)) (Y₂ a)] [∀ a, AddAction (Site (K a)) (Y₄ a)]
  {c₀ : ∀ a, FundamentalChart (Site (K a)) D₀ (Y₀ a)}
  {c₁ : ∀ a, FundamentalChart (Site (K a)) D₁ (Y₁ a)}
  {c₂ : ∀ a, FundamentalChart (Site (K a)) D₂ (Y₂ a)}
  {c₄ : ∀ a, FundamentalChart (Site (K a)) D₄ (Y₄ a)}
  {φ₀ : D₀ → StrongDual ℝ (EuclideanSpace ℝ (Fin 4))}
  {φ₁ : D₁ → StrongDual ℝ (EuclideanSpace ℝ (Fin 4))}
  {φ₂ : D₂ → StrongDual ℝ (EuclideanSpace ℝ (Fin 4))}
  {φ₄ : D₄ → StrongDual ℝ (EuclideanSpace ℝ (Fin 4))}
  {G : ∀ a, PiLp 2 (fun _ : Y₀ a ↦ E₀) →L[ℝ] PiLp 2 fun _ : Y₁ a ↦ E₀}
  {P : ∀ a, PiLp 2 (fun _ : Y₀ a ↦ E₀) →L[ℝ] PiLp 2 fun _ : Y₂ a ↦ E₀}
  {T : ∀ a, PiLp 2 (fun _ : Y₀ a ↦ E₀) →L[ℝ] PiLp 2 fun _ : Y₀ a ↦ E₀}
  {H : ∀ a, PiLp 2 (fun _ : Y₁ a ↦ E₀) →L[ℝ] PiLp 2 fun _ : Y₁ a ↦ E₀}
  {Q : ∀ a, PiLp 2 (fun _ : Y₁ a ↦ E₀) →L[ℝ] PiLp 2 fun _ : Y₄ a ↦ E₀}
  {UG : EuclideanSpace ℝ (Fin 4) →
    PiLp 2 (fun _ : D₀ ↦ e₀.WithInner) →L[ℂ] PiLp 2 fun _ : D₁ ↦ e₀.WithInner}
  {UP : EuclideanSpace ℝ (Fin 4) →
    PiLp 2 (fun _ : D₀ ↦ e₀.WithInner) →L[ℂ] PiLp 2 fun _ : D₂ ↦ e₀.WithInner}
  {UT : EuclideanSpace ℝ (Fin 4) →
    PiLp 2 (fun _ : D₀ ↦ e₀.WithInner) →L[ℂ] PiLp 2 fun _ : D₀ ↦ e₀.WithInner}
  {UH : EuclideanSpace ℝ (Fin 4) →
    PiLp 2 (fun _ : D₁ ↦ e₀.WithInner) →L[ℂ] PiLp 2 fun _ : D₁ ↦ e₀.WithInner}
  {UQ : EuclideanSpace ℝ (Fin 4) →
    PiLp 2 (fun _ : D₁ ↦ e₀.WithInner) →L[ℂ] PiLp 2 fun _ : D₄ ↦ e₀.WithInner} {r t : ℝ}

/-- **The symbol of `Δ'_𝖺`.** -/
theorem constraintLaplacianL (hG : HasPeriodicSymbol l c₀ c₁ e₀ φ₀ φ₁ G UG)
    (hP : HasPeriodicSymbol l c₀ c₂ e₀ φ₀ φ₂ P UP) :
    HasPeriodicSymbol l c₀ c₀ e₀ φ₀ φ₀ (fun a ↦ WilsonLoop.constraintLaplacianL (G a) (P a) r)
      fun p ↦ WilsonLoop.constraintLaplacianL (UG p) (UP p) r :=
  (hG.adjoint.comp hG).add ((hP.adjoint.comp hP).smul r)

/-- **The symbol of `P T⁻² Pᵀ`.** -/
theorem averageInverseSqL (hT : HasPeriodicSymbol l c₀ c₀ e₀ φ₀ φ₀ T UT)
    (hP : HasPeriodicSymbol l c₀ c₂ e₀ φ₀ φ₂ P UP) (hu : ∀ a, IsUnit (T a))
    (hu' : ∀ p, IsUnit (UT p)) :
    HasPeriodicSymbol l c₂ c₂ e₀ φ₂ φ₂ (fun a ↦ WilsonLoop.averageInverseSqL (T a) (P a))
      fun p ↦ WilsonLoop.averageInverseSqL (UT p) (UP p) :=
  hP.comp ((hT.ringInverse hu hu').comp ((hT.ringInverse hu hu').comp hP.adjoint))

/-- **The symbol of the projection `R`** of the Landau gauge. -/
theorem landauProjectionL (hG : HasPeriodicSymbol l c₀ c₁ e₀ φ₀ φ₁ G UG)
    (hP : HasPeriodicSymbol l c₀ c₂ e₀ φ₀ φ₂ P UP)
    (hu : ∀ a, IsUnit (WilsonLoop.constraintLaplacianL (G a) (P a) r))
    (hu' : ∀ p, IsUnit (WilsonLoop.constraintLaplacianL (UG p) (UP p) r))
    (hv : ∀ a, IsUnit (WilsonLoop.averageInverseSqL
      (WilsonLoop.constraintLaplacianL (G a) (P a) r) (P a)))
    (hv' : ∀ p, IsUnit (WilsonLoop.averageInverseSqL
      (WilsonLoop.constraintLaplacianL (UG p) (UP p) r) (UP p))) :
    HasPeriodicSymbol l c₀ c₀ e₀ φ₀ φ₀ (fun a ↦ WilsonLoop.landauProjectionL (G a) (P a) r)
      fun p ↦ WilsonLoop.landauProjectionL (UG p) (UP p) r := by
  have hT := hG.constraintLaplacianL hP (r := r)
  have hTi := hT.ringInverse hu hu'
  exact id.sub (hTi.comp (hP.adjoint.comp
    (((hT.averageInverseSqL hP hu hu').ringInverse hv hv').comp (hP.comp hTi))))

omit [∀ a, AddAction (Site (K a)) (Y₂ a)] in
/-- **The symbol of the Landau operator** `h + D R Dᵀ + b QᵀQ`. -/
theorem landauOperatorL (hH : HasPeriodicSymbol l c₁ c₁ e₀ φ₁ φ₁ H UH)
    (hG : HasPeriodicSymbol l c₀ c₁ e₀ φ₀ φ₁ G UG)
    (hR : HasPeriodicSymbol l c₀ c₀ e₀ φ₀ φ₀ (fun a ↦ WilsonLoop.landauProjectionL (G a) (P a) r)
      fun p ↦ WilsonLoop.landauProjectionL (UG p) (UP p) r)
    (hQ : HasPeriodicSymbol l c₁ c₄ e₀ φ₁ φ₄ Q UQ) :
    HasPeriodicSymbol l c₁ c₁ e₀ φ₁ φ₁
      (fun a ↦ WilsonLoop.landauOperatorL (H a) (G a) (Q a) (P a) r t)
      fun p ↦ WilsonLoop.landauOperatorL (UH p) (UG p) (UQ p) (UP p) r t :=
  (hH.add (hG.comp (hR.comp hG.adjoint))).add ((hQ.adjoint.comp hQ).smul t)

end Landau

end HasPeriodicSymbol

end CoreLean.WilsonLoop
