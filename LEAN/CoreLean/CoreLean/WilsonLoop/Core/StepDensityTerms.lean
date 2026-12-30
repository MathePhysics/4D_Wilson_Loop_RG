module

public import CoreLean.WilsonLoop.Core.GridIsometries
public import CoreLean.WilsonLoop.Core.StepDensity

@[expose] public section

/-!
# The step on a density: the reduction to the single terms

Core (`BALABAN_CORE.tex`), the proof of `thm:step-density`: "The image `Tϱ_n` is the sum of the images of the measures of the terms of `ϱ_n`. We fix a term ... and show that each summand is the measure of a
term of a density of the order `n + 1`".

* `StepFrame.IsStepTerm`: the conditions of the class `IsStepDensity` on one term.
* `StepFrame.StepHoldsWith`, `StepFrame.StepHolds`: the conclusion of the step for one density, with given new families, and with some.
* `StepFrame.IsNewFamilies`: the conditions on the families of regular terms of the new scale.
* `StepFrame.TermSplits`: the image of one term is a finite sum of terms of the class, with the labels of a step.
* `StepFrame.stepHolds_of_terms`: **the reduction.**
-/

open Set Filter

open scoped Classical Matrix Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean.WilsonLoop

open RetainedUnit Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge RetainedVariational MultiscaleAverages
  LatticePaths RelativeAverage WalkLocal PairConcrete WalkFamilies WalkBridge RetainedSmallField SequenceOperators BlockFormDirichlet BlockFormDirichlet.LayerBump
open Cubes CubeGrid Blocks

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {C : CubeSystem}

namespace StepFrame

variable (Φ : StepFrame C G)

/-- **The conditions of the class of densities on one term.** -/
structure IsStepTerm {n : ℕ} (hn : n ≤ Φ.D₀.toSeqDom.k) (Rf : ∀ j (hj : j ≤ C.k), RTermFamily N (C.pi j hj)) (Dc : DensityCouplings N C) (t : CoreTerm C G n) : Prop where
  isTerm : t.IsDensityTerm Φ.c Dc Φ.Sp
  rTerms_eq : ∀ j (hj : j ≤ C.k), 1 ≤ j → j ≤ n → t.action.R j hj = Rf j hj
  stateLocal : ∃ f : t.ComponentForm, f.StateLocal
  integrable : MeasureTheory.Integrable t.integrand t.measure
  /-- **The weight of the term is `1`** (`CoreTerm.weight`; the stop-gap of
  `IsStepDensity.weight_one`). -/
  weight_one : t.weight = 1
  countable : t.HasCountableBoundaryTerms
  confined : t.label.ConfinedRelics
  nested : t.label.IsNested
  axial : t.HasAxialBackground Φ.c Φ.c.historyTests.𝔱
  regularLayers : t.HasRegularLayers Φ.c Φ.δd (Φ.lay n)
  /-- The fluctuation fields lie in the class `𝔉` of the formation. -/
  fluct_mem : ∀ x ∈ t.history, t.fluct x ∈ t.formation.fluctClass G Φ.s Φ.K₁ Φ.K₂
  rTerms_defined : ∀ i : FinerIdx (S := Φ.D₀.toSeqDom) hn, 1 ≤ (i.1 : ℕ) →
    ∃ r, (t.action.rFam Φ.D₀ hn i).IsDefinedOnJoined (hj := (Nat.lt_succ_iff.1 i.1.2).trans hn) r Φ.Q₀ Φ.ρ Φ.roots
  defined : t.IsDefinedOnMoves Φ.c Φ.D₀ hn Φ.Q₀ Φ.ρ Φ.roots Φ.Da Φ.θmv Φ.τr (Φ.fluct t.formation)
  evalFamilies : ∀ {R : ℕ} [NeZero R] (D : DomainSeq C.toScales C.eM C.eM_le_mT R) (hn : n ≤ D.toSeqDom.k), (∀ l ≤ n, D.Ω l = t.label.Ω l) →
    t.ContainsEvalFamilies Φ.c Φ.Sp D hn Φ.Q₀ Φ.ρ Φ.roots

variable {Φ}

/-- The terms of a density of the class satisfy the conditions on one term. -/
theorem IsStepDensity.isStepTerm {n : ℕ} {Rf : ∀ j (hj : j ≤ C.k), RTermFamily N (C.pi j hj)} {ϱ : Density C G n} (h : Φ.IsStepDensity Rf ϱ) (ℓ : ϱ.Index) :
    Φ.IsStepTerm h.le_k Rf ϱ.couplings (ϱ.term ℓ) where
  isTerm := h.isDensity.term ℓ
  rTerms_eq := h.rTerms_eq ℓ
  stateLocal := h.stateLocal ℓ
  integrable := h.integrable ℓ
  weight_one := h.weight_one ℓ
  countable := h.countable ℓ
  confined := h.confined ℓ
  nested := h.nested ℓ
  axial := h.axial ℓ
  regularLayers := h.regularLayers ℓ
  fluct_mem := h.fluct_mem ℓ
  rTerms_defined := h.rTerms_defined ℓ
  defined := h.defined ℓ
  evalFamilies := h.evalFamilies ℓ

variable (Φ)

/-- **The step `ϱ ↦ ϱ'` keeps the invariance of the terms without large fields**: if `ϱ` has such a term, so has `ϱ'`, and if the measures of those of `ϱ` are invariant under the symmetries which preserve
the grid `𝗋_n`, then those of `ϱ'` are invariant under the symmetries which preserve `𝗋_{n+1}`. -/
def _root_.CoreLean.WilsonLoop.Density.KeepsSymmetry {n : ℕ} (ϱ : Density C G n) (ϱ' : Density C G (n + 1)) : Prop :=
  ((∃ ℓ, (ϱ.term ℓ).label.NoLargeFields) → ∃ ℓ, (ϱ'.term ℓ).label.NoLargeFields) ∧
    ((∀ ℓ, (ϱ.term ℓ).label.NoLargeFields → (ϱ.term ℓ).IsSymmetric) → ∀ ℓ, (ϱ'.term ℓ).label.NoLargeFields → (ϱ'.term ℓ).IsSymmetric)

/-- **The conclusion of the step for one density with given new families** `𝐄^{(n+1)}`, `𝐄^{(n+1)}_c`, `𝐑^{(n+1)}` (Core, `thm:step-density`): the existence of their coefficients, and for all reference
coefficients the new density of the class with its fresh terms. -/
def StepHoldsWith (Φ : StepFrame C G) {n : ℕ} (hk : n < C.k) (Rf : ∀ j (hj : j ≤ C.k), RTermFamily N (C.pi j hj)) (ϱ : Density C G n)
    (E Ec : (hj : n + 1 ≤ C.k) → RegularFamily N (C.pi (n + 1) hj) (C.cells (n + 1) hj)) (Rf' : ∀ j (hj : j ≤ C.k), RTermFamily N (C.pi j hj)) : Prop :=
  ∃ hk₀ : n + 1 ≤ Φ.D₀.toSeqDom.k,
    (∀ j hj, j ≤ n → Rf' j hj = Rf j hj) ∧ (∃ β, Φ.IsCoefficient (ϱ.couplings.extend n 0 0 E Ec).E Φ.c.E₀ β (n + 1) hk₀) ∧
    (∃ βc, Φ.IsCoefficient (ϱ.couplings.extend n 0 0 E Ec).Ec (Φ.c.Ec (n + 1)) βc (n + 1) hk₀) ∧
    ∀ β βc : ℝ, Φ.IsCoefficient (ϱ.couplings.extend n 0 0 E Ec).E Φ.c.E₀ β (n + 1) hk₀ → Φ.IsCoefficient (ϱ.couplings.extend n 0 0 E Ec).Ec (Φ.c.Ec (n + 1)) βc (n + 1) hk₀ →
      ∃ ϱ' : Density C G (n + 1), ϱ'.couplings = ϱ.couplings.extend n β βc E Ec ∧ Φ.IsStepDensity Rf' ϱ' ∧ Φ.IsFresh hk Rf' ϱ' ∧
        ϱ.IsStepOf hk Φ.c.hr ((Φ.s.g n ^ 2)⁻¹ - (Φ.s.g (n + 1) ^ 2)⁻¹ - β - βc) ϱ' ∧ ϱ.KeepsSymmetry ϱ'

/-- **The conclusion of the step for one density**: there are new families with this property. -/
def StepHolds (Φ : StepFrame C G) {n : ℕ} (hk : n < C.k) (Rf : ∀ j (hj : j ≤ C.k), RTermFamily N (C.pi j hj)) (ϱ : Density C G n) : Prop :=
  ∃ E Ec Rf', Φ.StepHoldsWith hk Rf ϱ E Ec Rf'

/-- The sums of the terms which the step of the order `n` collects are invariant under the isometries of the torus. -/
def CollectedCovariant (Φ : StepFrame C G) {n : ℕ} (hk : n < C.k) (Rf : ∀ j (hj : j ≤ C.k), RTermFamily N (C.pi j hj)) : Prop :=
  ∀ j hj (h : j + Φ.c.collection.depth C j = n + 1), 1 ≤ j →
    ((Rf j hj).collectedInto h hk).SumCovariant Φ.c.hG hk Φ.c.a₀v fun Xh => (Rf j hj).fullPairs ((C.pi (n + 1) hk).unionSites Xh)

/-- **The conditions on the families of regular terms of the new scale**: those of `def:density` at the scale `n + 1`, and the higher rates. -/
structure IsNewFamilies {n : ℕ} (hk : n < C.k) (Rf : ∀ j (hj : j ≤ C.k), RTermFamily N (C.pi j hj)) (E Ec : RegularFamily N (C.pi (n + 1) hk) (C.cells (n + 1) hk)) : Prop where
  regular : E.IsRegular G (Φ.Sp.regularPairs Φ.c (n + 1) hk) Φ.c.E₀ Φ.c.κ
  regular_rate : E.IsRegular G (Φ.Sp.regularPairs Φ.c (n + 1) hk) (Real.exp (9 / 4 * Φ.c.κ) * Φ.c.E₀) (23 / 20 * Φ.c.κ)
  regular_sum : E.SumCovariant Φ.c.hG hk Φ.c.a₀v (Φ.Sp.regularPairs Φ.c (n + 1) hk)
  regular_real : E.IsRealOnReal G (Φ.Sp.regularPairs Φ.c (n + 1) hk)
  regularC : Ec.IsRegularAlong G (Φ.Sp.derivedOver (n + 1) hk) (Φ.c.Ec (n + 1)) Φ.c.κ
  regularC_rate : Ec.IsRegularAlong G (Φ.Sp.derivedOver (n + 1) hk) (Φ.c.Ec (n + 1)) (23 / 20 * Φ.c.κ)
  regularC_sum : Ec.SumCovariant Φ.c.hG hk Φ.c.a₀v (Φ.Sp.derived (n + 1) hk)
  regularC_real : Ec.IsRealOnReal G (Φ.Sp.derived (n + 1) hk)
  second : Ec.IsRegularAlong G (torusOver Φ.D₀ hk (Φ.openOver Rf (n + 1))) (Φ.c.Ec (n + 1)) Φ.c.κ
  second_sum : Ec.SumCovariant Φ.c.hG hk Φ.c.a₀v (overPairs (torusOver Φ.D₀ hk (Φ.openOver Rf (n + 1))))

/-- The bounds of the boundary terms which a step creates, with the rate `(1 + 4β)κ`, `β = 1/32`; they are defined at the pairs of `𝔈_{n+1}(X; ρ)`. -/
def HasFreshBoundary {n : ℕ} (hk : n < C.k) (t : CoreTerm C G (n + 1)) : Prop :=
  (∃ ρ : BoundaryRadii, (t.bFamily (Fin.last n)).IsBounded G (t.label.boundaryDomains (Fin.last n))
      (fun X ↦ Φ.Sp.layerPairsIn (n + 1) t.label.Ω (fun i ↦ Φ.c.fR * Φ.c.α₀ i) (fun i ↦ Φ.c.fR * Φ.c.α₁ i) t.label.support ((t.bFamily (Fin.last n)).support X))
      (t.label.rotationLayers (n + 1) hk) ρ (t.label.boundaryGeometry (n + 1) hk) t.formation.boundaryBonds
      (t.boundaryRotations Φ.c ρ (Fin.last n)) Φ.c.B₀ (9 / 8 * Φ.c.κ) ∧ ρ.rotation = Φ.c.rotationRadius ∧ ρ.field = Φ.c.boundaryFieldRadius) ∧
    t.IsDefinedLast Φ.c Φ.D₀ hk Φ.Q₀ Φ.ρ Φ.roots Φ.τr (Φ.fluct t.formation)

/-- **The term `e^{a𝒜}u` of a step from `t` keeps the invariance** (Core, `lem:collected-terms`(iii)): if `u` has no large fields, then neither has `t`, and if the measure of `t` is invariant under the
symmetries which preserve the grid `𝗋_n`, then that of the new term is invariant under those which preserve `𝗋_{n+1}`. -/
def CarriesSymmetry {n : ℕ} (a : ℝ) (t : CoreTerm C G n) (u : CoreTerm C G (n + 1)) : Prop :=
  u.label.NoLargeFields → t.label.NoLargeFields ∧ (t.IsSymmetric → (u.mulFactor a).IsSymmetric)

/-- **The image of one term** (Core, `lem:step-term` with the proof of `thm:step-density`): the image of the measure of `t` under the average is the sum of the measures of finitely many terms, the labels are
those of a step from the label of `t`, and with the factor of `a` they are terms of the class, with fresh boundary terms and with the bounds in the layers of a new term. The new terms without large fields
come from a term without large fields and keep its invariance, and such a term has one. -/
def TermSplits {n : ℕ} (hk : n < C.k) (hk₀ : n + 1 ≤ Φ.D₀.toSeqDom.k) (Rf : ∀ j (hj : j ≤ C.k), RTermFamily N (C.pi j hj)) (Dc : DensityCouplings N C) (a : ℝ) (t : CoreTerm C G n) : Prop :=
  ∃ (ι : Type) (_ : Finite ι) (u : ι → CoreTerm C G (n + 1)),
    (∀ i, ∃ (σ : t.label.StepChoice hk) (hLR : 27 < 8 * C.L * C.R (n + 1)), (u i).label = t.label.step σ hLR) ∧
    (∀ F : GField G (C.cellNum (n + 1)) → ℝ, Measurable F → (∃ b, ∀ V, |F V| ≤ b) →
      t.complexIntegral (fun V ↦ (F (stepAverage C.toScales Φ.c.hr n hk V) : ℂ)) = ∑ᶠ i, (u i).complexIntegral fun V ↦ (F V : ℂ)) ∧
    (∀ i, Φ.IsStepTerm hk₀ Rf Dc ((u i).mulFactor a) ∧ Φ.HasFreshBoundary hk ((u i).mulFactor a) ∧ ((u i).mulFactor a).HasRegularLayers Φ.c Φ.δd (Φ.layNew (n + 1))) ∧
    (∀ i, CarriesSymmetry a t (u i)) ∧ (t.label.NoLargeFields → ∃ i, (u i).label.NoLargeFields)

variable {Φ}

/-- The condition on a coefficient reads the family at the scale `j` only. -/
theorem IsCoefficient.congr {E E' : (j : ℕ) → (hj : j ≤ C.k) → RegularFamily N (C.pi j hj) (C.cells j hj)} {E₀ β : ℝ} {j : ℕ} {hj : j ≤ Φ.D₀.toSeqDom.k}
    (h : Φ.IsCoefficient E E₀ β j hj) (hE : ∀ hj, E' j hj = E j hj) : Φ.IsCoefficient E' E₀ β j hj := by
  obtain ⟨T, hT, ch, hc⟩ := h
  refine ⟨T, hT.trans ?_, ch, hc⟩
  cases j with
  | zero => rfl
  | succ j => simp only [regularTermFamily, hE]

/-- **The reduction of the step to the single terms**: the new density is indexed by the pairs of a term of the old density and a term of its image. -/
theorem stepHolds_of_terms {n : ℕ} {hk : n < C.k} {Rf Rf' : ∀ j (hj : j ≤ C.k), RTermFamily N (C.pi j hj)} {ϱ : Density C G n} (h : Φ.IsStepDensity Rf ϱ)
    {E Ec : (hj : n + 1 ≤ C.k) → RegularFamily N (C.pi (n + 1) hj) (C.cells (n + 1) hj)} (hk₀ : n + 1 ≤ Φ.D₀.toSeqDom.k) (hRf : ∀ j hj, j ≤ n → Rf' j hj = Rf j hj)
    (hO : ∀ m ≤ n + 1, Φ.openOver Rf' m = Φ.openOver Rf m) (hRn : Φ.IsRFamily hk (Rf' (n + 1) hk)) (hE : Φ.IsNewFamilies hk Rf (E hk) (Ec hk)) (hβ : ∃ β, Φ.IsCoefficient (ϱ.couplings.extend n 0 0 E Ec).E Φ.c.E₀ β (n + 1) hk₀)
    (hβc : ∃ βc, Φ.IsCoefficient (ϱ.couplings.extend n 0 0 E Ec).Ec (Φ.c.Ec (n + 1)) βc (n + 1) hk₀)
    (hR : (Rf' (n + 1) hk).IsBounded G (fun X ↦ Φ.Sp.pairs (n + 1) ((Rf' (n + 1) hk).sites X) (Φ.c.fR * Φ.c.α₀ (n + 1)) (Φ.c.fR * Φ.c.α₁ (n + 1)))
      (C.r (n + 1) hk) (Φ.c.ϱ (n + 1) / 2) (23 / 20 * Φ.c.κ))
    (hRd : ∃ r, ((Rf' (n + 1) hk).castGrid Φ.D₀.size_eq_N0 (stepGrid Φ.D₀.toSeqDom hk) rfl).IsDefinedOnJoined (hj := hk) r Φ.Q₀ Φ.ρ Φ.roots .large)
    (ht : ∀ β βc : ℝ, Φ.IsCoefficient (ϱ.couplings.extend n 0 0 E Ec).E Φ.c.E₀ β (n + 1) hk₀ → Φ.IsCoefficient (ϱ.couplings.extend n 0 0 E Ec).Ec (Φ.c.Ec (n + 1)) βc (n + 1) hk₀ →
      ∀ t : CoreTerm C G n, Φ.IsStepTerm h.le_k Rf ϱ.couplings t →
        Φ.TermSplits hk hk₀ Rf' (ϱ.couplings.extend n β βc E Ec) ((Φ.s.g n ^ 2)⁻¹ - (Φ.s.g (n + 1) ^ 2)⁻¹ - β - βc) t) :
    Φ.StepHoldsWith hk Rf ϱ E Ec Rf' := by
  refine ⟨hk₀, hRf, hβ, hβc, fun β βc hb hbc => ?_⟩
  choose ι hι u hlab hint hterm hsym hex using fun ℓ : ϱ.Index => ht β βc hb hbc (ϱ.term ℓ) (h.isStepTerm ℓ)
  have hc := ϱ.countable
  have hcι : ∀ ℓ, Countable (ι ℓ) := fun ℓ => @Finite.to_countable _ (hι ℓ)
  set a : ℝ := (Φ.s.g n ^ 2)⁻¹ - (Φ.s.g (n + 1) ^ 2)⁻¹ - β - βc
  let ϱT : Density C G (n + 1) := { Index := Σ ℓ, ι ℓ, term := fun i => u i.1 i.2, couplings := ϱ.couplings.extend n β βc E Ec }
  have hsplit : ∀ {j : ℕ}, j ≤ n + 1 → j ≠ n + 1 ∧ j ≤ n ∨ j = n + 1 := fun h₁ => by omega
  have hEo : ∀ {j} (hj : j ≤ C.k), j ≠ n + 1 → (ϱT.mulFactor a).couplings.E j hj = ϱ.couplings.E j hj := fun hj hne =>
    DensityCouplings.extend_E_of_ne ϱ.couplings β βc E Ec hne hj
  have hEco : ∀ {j} (hj : j ≤ C.k), j ≠ n + 1 → (ϱT.mulFactor a).couplings.Ec j hj = ϱ.couplings.Ec j hj := fun hj hne =>
    DensityCouplings.extend_Ec_of_ne ϱ.couplings β βc E Ec hne hj
  have hEn : (ϱT.mulFactor a).couplings.E (n + 1) hk = E hk := DensityCouplings.extend_E_self ϱ.couplings β βc E Ec hk
  have hEcn : (ϱT.mulFactor a).couplings.Ec (n + 1) hk = Ec hk := DensityCouplings.extend_Ec_self ϱ.couplings β βc E Ec hk
  refine ⟨ϱT.mulFactor a, rfl, ?_, ?_, ⟨ϱT, rfl, Sigma.fst, fun ℓ => ?_, fun i => hlab i.1 i.2, fun ℓ F hF hFb => ?_⟩,
    fun ⟨ℓ, h0⟩ => (hex ℓ h0).elim fun i hi => ⟨⟨ℓ, i⟩, hi⟩, fun hs i hi => (hsym i.1 i.2 hi).2 (hs _ (hsym i.1 i.2 hi).1)⟩
  · refine ⟨hk₀, ⟨fun j hj h1 hjn => ?_, fun j hj h1 hjn => ?_, fun j hj h1 hjn => ?_, fun j hj h1 hjn => ?_, ⟨fun j hj h1 hjn => ?_, fun j hj h1 hjn => ?_⟩,
      fun i => (hterm i.1 i.2).1.isTerm⟩, h.coupling_eq, fun j hjn h1 => ?_, fun j hjn h1 => ?_, fun i => (hterm i.1 i.2).1.rTerms_eq, fun j hj h1 hjn => ?_, fun j hj h1 hjn => ?_, fun j hj hjn => ?_, fun i => (hterm i.1 i.2).1.stateLocal,
      fun i => (hterm i.1 i.2).1.integrable, fun i => (hterm i.1 i.2).1.weight_one,
      fun i => (hterm i.1 i.2).1.countable, fun i => (hterm i.1 i.2).1.confined, fun i =>
          (hterm i.1 i.2).1.nested, fun i => (hterm i.1 i.2).1.axial, fun i =>
          (hterm i.1 i.2).1.regularLayers, fun i => (hterm i.1 i.2).1.fluct_mem,
      fun i => (hterm i.1 i.2).1.rTerms_defined, fun i => (hterm i.1 i.2).1.defined, fun i => (hterm i.1 i.2).1.evalFamilies⟩
    · obtain ⟨hne, hjn⟩ | rfl := hsplit hjn
      · rw [hEo hj hne]; exact h.isDensity.regular j hj h1 hjn
      · rw [hEn]; exact hE.regular
    · obtain ⟨hne, hjn⟩ | rfl := hsplit hjn
      · rw [hEo hj hne]; exact h.isDensity.regular_sum j hj h1 hjn
      · rw [hEn]; exact hE.regular_sum
    · obtain ⟨hne, hjn⟩ | rfl := hsplit hjn
      · rw [hEco hj hne]; exact h.isDensity.regularC j hj h1 hjn
      · rw [hEcn]; exact hE.regularC
    · obtain ⟨hne, hjn⟩ | rfl := hsplit hjn
      · rw [hEco hj hne]; exact h.isDensity.regularC_sum j hj h1 hjn
      · rw [hEcn]; exact hE.regularC_sum
    · obtain ⟨hne, hjn⟩ | rfl := hsplit hjn
      · rw [hEo hj hne]; exact h.isDensity.real.regular j hj h1 hjn
      · rw [hEn]; exact hE.regular_real
    · obtain ⟨hne, hjn⟩ | rfl := hsplit hjn
      · rw [hEco hj hne]; exact h.isDensity.real.regularC j hj h1 hjn
      · rw [hEcn]; exact hE.regularC_real
    · obtain ⟨hne, hjn⟩ | rfl := hsplit hjn
      · have hβj : (ϱT.mulFactor a).couplings.β j = ϱ.couplings.β j := DensityCouplings.extend_β_of_ne ϱ.couplings β βc E Ec hne
        rw [hβj]; exact (h.coefficient j hjn h1).congr fun hj => hEo hj hne
      · have hβj : (ϱT.mulFactor a).couplings.β (n + 1) = β := DensityCouplings.extend_β_self ϱ.couplings β βc E Ec
        rw [hβj]; exact hb
    · obtain ⟨hne, hjn⟩ | rfl := hsplit hjn
      · have hβj : (ϱT.mulFactor a).couplings.βc j = ϱ.couplings.βc j := DensityCouplings.extend_βc_of_ne ϱ.couplings β βc E Ec hne
        rw [hβj]; exact (h.coefficientC j hjn h1).congr fun hj => hEco hj hne
      · have hβj : (ϱT.mulFactor a).couplings.βc (n + 1) = βc := DensityCouplings.extend_βc_self ϱ.couplings β βc E Ec
        rw [hβj]; exact hbc
    · obtain ⟨hne, hjn⟩ | rfl := hsplit hjn
      · rw [hRf j hj hjn]; exact h.rFamilies j hj h1 hjn
      · exact hRn
    · rw [hO j hjn]
      obtain ⟨hne, hjn⟩ | rfl := hsplit hjn
      · rw [hEco hj hne]; exact h.second j hj h1 hjn
      · rw [hEcn]; exact hE.second
    · rw [hO (j + 1) hjn]
      obtain ⟨hne, hjn⟩ | h0 := hsplit hjn
      · rw [hEco hj hne]; exact h.second_sum j hj hjn
      · obtain rfl : j = n := Nat.succ_injective h0
        rw [hEcn]; exact hE.second_sum
  · refine ⟨hR, hRd, ?_, ?_, fun i => (hterm i.1 i.2).2.1.1, fun i => (hterm i.1 i.2).2.1.2, fun i => (hterm i.1 i.2).2.2⟩
    · rw [hEn]; exact hE.regular_rate
    · rw [hEcn]; exact hE.regularC_rate
  · have hr : Sigma.fst ⁻¹' {ℓ} = Set.range (Sigma.mk (β := ι) ℓ) := (Set.range_sigmaMk ℓ).symm
    have := hι ℓ
    rw [hr]; exact Set.finite_range _
  · have hr : Sigma.fst ⁻¹' {ℓ} = Set.range (Sigma.mk (β := ι) ℓ) := (Set.range_sigmaMk ℓ).symm
    rw [hint ℓ F hF hFb, hr, finsum_mem_range sigma_mk_injective]

end StepFrame

end CoreLean.WilsonLoop

end
