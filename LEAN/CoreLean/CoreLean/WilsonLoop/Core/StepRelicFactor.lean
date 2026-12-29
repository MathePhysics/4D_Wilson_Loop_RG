module

public import CoreLean.WilsonLoop.Core.ComponentMass
public import CoreLean.WilsonLoop.Core.StepState
public import CoreLean.WilsonLoop.Core.DensityTermZones

/-!
# The factor of a relic region after a step

A step keeps the relic regions and their terms.  A relic term reads the fluctuation fields of the
scales up to its own scale, which the step does not change, and at a field of the history set of the
new term there is a field of the history set of the old one with the same fields of the components.
So the number `e^{Ĉ}` of a relic region at the fields of a component `X` of `Z_{n+1}` is at most its
number at the fields of the component of `Z_n` in `X` which contains the region (Core, the proof of
`lem:step-component-factor`, "the measure", with `lem:component-factor-monotone`(ii)).

## Main statements

* `CoreLean.WilsonLoop.CoreTerm.relicSup_stepNewTerm_le`: the bound.

## References

* Core, `lem:step-component-factor`, `def:component-factor`.
-/

@[expose] public section

open Finset MeasureTheory

open scoped ENNReal NNReal Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop.CoreTerm

open Cubes CubeGrid GaugeGroup DensityTerm.ComponentForm HistoryTests

variable {N : ℕ} {C : CubeSystem} {G : GaugeGroup N} [CompactSpace G.carrier] [NeZero N] {n : ℕ}
  {t : CoreTerm C G n} {c : DensityConstants C G} {f : t.ComponentForm} {r : ℝ} {L : ℕ}
  {O : OldTestsConstants} {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput}
  {eMc : ℕ} {hk : n < C.k} {T : c.historyTests.StepIdentitySetting O K hr hG eMc t.label hk}
  {Ω : t.label.newRegions hk} {R : Finset (C.s (n + 1) hk).Idx} {Λ : Finset (C.r (n + 1) hk).Idx}
  {hΛ : (Label.StepChoice.ofCascade (ℓ := t.label) Ω R Λ).newΛ = Λ}
  {w : StepWeights (f := f) T (Ω := Ω) (R := R) (Λ := Λ)}
  {F : t.stepTermField c f T Ω R Λ → ℂ} {hF : Measurable F} {𝒜 : TermAction N C t.Pending}
  {S : Set (t.stepTermField c f T Ω R Λ)} {hS : MeasurableSet S} {D : DensityCouplings N C}
  {Sp : DensitySpaces N C}

/-- **The arguments of a relic term at fluctuation fields which agree up to its scale** are the same,
if both fields have their values in `𝔤`. -/
theorem relicArguments_subset (ht : t.IsDensityTerm c D Sp) {q : ℕ × Finset (Site C.size)}
    (hq : q ∈ t.label.relics) {F₁ F₂ : ScaleForms N C.size} (h : ∀ i ≤ q.1, F₁ i = F₂ i)
    (h₂ : ∀ i μ x, F₂ i μ x ∈ G.lie) (p : t.Pending) :
    t.relicArguments Sp q hq F₁ p ⊆ t.relicArguments Sp q hq F₂ p := by
  obtain ⟨ρ, hb, -⟩ := ht.relic q hq
  have hd := (hb.scale_local _ (Set.mem_singleton _) F₁ F₂ h p).1
  rintro s ⟨h1, h1', h3⟩
  refine ⟨hd ▸ h1, h1', h3.imp (fun h4 ↦ ⟨h4.1, h₂, h4.2.2⟩) ?_⟩
  rintro ⟨φ, h4, h5, h6, h7, s', h8, h9, h10⟩
  exact ⟨φ, h4, h5, hd ▸ h6, h7, s', h8, h9, h10.1, h₂, h10.2.2⟩

/-- **The factor of a relic region does not increase in a step**: at the fields of a component `X` of
`Z_{n+1}` it is at most the factor at the fields of the component `Z` of `Z_n` in `X`. -/
theorem relicSup_stepNewTerm_le (ht : t.IsDensityTerm c D Sp) (hf : f.StateLocal)
    (h𝒜 : 𝒜.relic = t.action.relic)
    (hold : ∀ y ∈ S, ∃ x ∈ t.history, (f.split x).2 = stepTermFibre y)
    (X : (stepLabel T Ω R Λ).largeComponents) (Z : t.label.largeComponents)
    (hZ : stepComp T Ω R Λ (.inl Z) = X.1) (q : t.label.relics)
    (ψ : StepCompField f T (Ω := Ω) (R := R) (Λ := Λ) X) :
    (stepNewTerm hΛ w F hF 𝒜 S hS).relicSup Sp (stepNewForm hΛ) X q ψ ≤
      t.relicSup Sp f Z q (ψ ⟨.inl Z, hZ⟩) := by
  obtain ⟨X, hX⟩ := X
  obtain rfl : stepComp T Ω R Λ (.inl Z) = X := hZ
  obtain ⟨co, RR, coll, BB, cst, rel⟩ := 𝒜
  obtain rfl : rel = t.action.relic := h𝒜
  have hsc := t.label.relic_scale q.1 q.2
  have hsup : (stepLabel T Ω R Λ).support = t.label.support :=
    Label.step_support _ T.hLR (hsc.1.trans hsc.2)
  refine iSup₂_le fun y hy ↦ iSup_le fun hψ ↦ ?_
  obtain ⟨x, hx, hxy⟩ := hold y hy
  have hbase : (f.split x).2 = (f.split (t.stepTermBase c f T Ω R Λ y)).2 := by
    rw [hxy]
    exact (congrArg Prod.snd (f.split_fibrePoint (stepTermFibre y) 1)).symm
  have hfl : ∀ i ≤ q.1.1, t.stepFluct c f T Ω R Λ y i = t.fluct x i := fun i hi ↦ by
    rw [stepFluct_of_ne y (by omega : i ≠ n + 1), hf.fluct_eq _ _ hbase]
  have hpe : t.pending (t.stepTermBase c f T Ω R Λ y) = t.pending x := (hf.pending_eq _ _ hbase).symm
  have hZψ : (f.split x).2 Z = ψ ⟨.inl Z, rfl⟩ := by
    rw [hxy, ← hψ]
    rfl
  obtain ⟨ρ, hb, -⟩ := ht.relic q.1 q.2
  refine iSup₂_le fun s hs ↦ ?_
  have hs' : s ∈ t.relicArguments Sp q.1 q.2 (t.fluct x) (t.pending x) := by
    rw [← hpe]
    refine relicArguments_subset ht q.2 hfl (ht.fluct_mem x hx) _ ?_
    obtain ⟨h1, h1', h3⟩ := hs
    refine ⟨h1, h1', h3.imp id ?_⟩
    rintro ⟨φ, h4, h5⟩
    exact ⟨φ, (Set.ext_iff.1 (congrArg (fun W ↦ Sp.relicFamiliesIn q.1.1 W
      ((t.relicTerm q.1 q.2).term.support {(t.relicTerm q.1 q.2).cube})) hsup) φ).1 h4, h5⟩
  refine le_iSup₂_of_le x hx (le_iSup_of_le hZψ (le_iSup₂_of_le s hs' (le_of_eq ?_)))
  refine congrArg (fun z : ℂ ↦ ENNReal.ofReal (Real.exp z.re)) ?_
  refine ((hb.scale_local _ (Set.mem_singleton _) (t.stepFluct c f T Ω R Λ y) (t.fluct x) hfl
    (t.pending (t.stepTermBase c f T Ω R Λ y))).2 s.1 s.2.1 s.2.2).trans ?_
  rw [hpe]

end CoreLean.WilsonLoop.CoreTerm

end

end
