module

public import CoreLean.WilsonLoop.Core.GluedFamily
public import CoreLean.WilsonLoop.Core.ThirdGluedSegment
public import CoreLean.WilsonLoop.Core.ThirdGluedSetup

/-!
# The current of the glued pair on the segment

Core `eq:third-pair-entry` and `prop:membership-chain`. The cut-off formula
for the last form and the formula obtained by subtracting the first two
terms from the current agree on interior bonds. Only those bonds enter
the explicit conditions.
-/

@[expose] public section

open Filter
open scoped Topology Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop.ZoneSetup

open Lattices SeqDom SequenceAverages SequenceOperators Transports LatticePaths LatticeKappa Blocks
  WalkLocal PairConcrete RetainedSmallField RetainedVariational RetainedGauge PairTerms

variable {C : CubeSystem} {he : C.eM ≤ C.mT} {R : ℕ} [NeZero R]
  {D : DomainSeq C.toScales C.eM he R} {N : ℕ} [NeZero N] {G : GaugeGroup N}
  {P : ZoneSetup D G} {V : ℂ → Values N C.size}
  {n j h w : ℕ} {ρ : StepRadii} {θb K b q s β : ℝ}
  {W X Y : Finset (Site C.size)} {Ω : ℕ → Finset (Site C.size)} {U : Config N C.size}

/-- The four family clauses of `StepFrame.isReadPair_of_family` with
the factors of `readSize` and the additional room below the last scale.
Use `inputs_of_currentMove`, `analyticInputs_of_moves` and
`realInputs_of_moves` for the two representatives. -/
theorem IsThirdZone.thirdPairSegment (H : P.IsThirdZone W X Y w n j h ρ θb K b q s β Ω U)
    (hv : ρ.IsValid N C.L) (hj : j ≤ n)
    (hi : ∀ y ∈ Set.Icc (-1 : ℝ) 1, P.Inputs (V (y * Complex.I)))
    (ha : ∀ y ∈ Set.Icc (-1 : ℝ) 1, P.AnalyticInputs V (y * Complex.I))
    (hc : ∀ y ∈ Set.Icc (-1 : ℝ) 1, ∀ μ x,
      AnalyticAt ℂ (fun z ↦ ((V z).Wo μ x : Matrix (Fin N) (Fin N) ℂ)) (y * Complex.I) ∧
      AnalyticAt ℂ (fun z ↦ ((V z).Wi μ x : Matrix (Fin N) (Fin N) ℂ)) (y * Complex.I))
    (hr : ∀ᶠ x : ℝ in 𝓝 0, IsGField G (V x).Wo ∧ IsGField G (V x).Wi ∧ P.RealInputs (V x)) :
    let W' := fun z ↦ (P.joined (V z)).cast D.size_eq_N0
    let F := fun z ↦ P.joinedBaseForms (V z)
    let E := fun z d ↦ ExplicitConditions D.toSeqDom G β (fun i ↦ C.toTorus (Ω i)) j
      (C.toTorus X) d ρ.ρ₀ ρ.ρ₁ ρ.CJ (W' z) (current (aC D.toSeqDom) P.lie (W' z))
      (U.cast D.size_eq_N0) (F z).A (F z).K (F z).ψ (F z).p
    (∀ y ∈ Set.Icc (-1 : ℝ) 1, ∀ μ x,
      AnalyticAt ℂ (fun z ↦ (W' z μ x : Matrix (Fin N) (Fin N) ℂ)) (y * Complex.I)) ∧
    (∀ y ∈ Set.Icc (-1 : ℝ) 1, FormsAnalyticAt (S := D.toSeqDom) (C.toTorus X) F (y * Complex.I)) ∧
    (∀ᶠ x : ℝ in 𝓝 0, (∀ μ y, W' x μ y ∈ G.carrier) ∧
      FormsReal (S := D.toSeqDom) G (C.toTorus X) (F x)) ∧
    ∀ y ∈ Set.Icc (-1 : ℝ) 1, E (y * Complex.I) (ρ.factor (if j < n then .strict else .large) j) ∧
      (j < n → E (y * Complex.I) (fun i ↦ ρ.θ * layerFactor ρ.β j i -
        ρ.θ * ρ.β / 8 * 2⁻¹ ^ (n - i))) ∧
      (j = n → E (y * Complex.I) (fun i ↦ ρ.θ * layerFactorPlus ρ.θ ρ.β n i)) := by
  intro W' F E
  obtain ⟨hW,hF,hreal,hJ⟩ := P.gluedSegment (V := V) hi (fun y hy ↦
    ⟨(ha y hy).v, fun μ x ↦ (hc y hy μ x).1, fun μ x ↦ (hc y hy μ x).2,
      (ha y hy).Ao, (ha y hy).Ai, (ha y hy).Fo.K, (ha y hy).Fo.ψ,
      (ha y hy).Fi.K, (ha y hy).Fi.ψ⟩) (hr.mono fun x hx ↦
    ⟨hx.1, hx.2.1, hx.2.2.v, hx.2.2.Ao, hx.2.2.Ai, hx.2.2.Fo.K, hx.2.2.Fo.ψ,
      hx.2.2.Fi.K, hx.2.2.Fi.ψ⟩)
  rw [H.domain] at hF hreal
  refine ⟨hW, hF, hreal, ?_⟩
  intro y hy
  let z := (y : ℂ) * Complex.I
  let B := V z
  let L := (P.joinedSecond B).cast D.size_eq_N0
  have eK : L.K = (F z).K := by
    funext μ ν x
    obtain ⟨x,rfl⟩ := Site.cast_surjective D.size_eq_N0 x
    change ((P.joinedSecond B).cast D.size_eq_N0).K μ ν (x.cast D.size_eq_N0) =
      ((P.joinedFlux B).cast D.size_eq_N0).K μ ν (x.cast D.size_eq_N0)
    rw [SecondEntryForms.cast_K_apply_cast, SecondEntryForms.cast_K_apply_cast]
    rfl
  have eψ : L.ψ = (F z).ψ := by
    funext x
    obtain ⟨x,rfl⟩ := Site.cast_surjective D.size_eq_N0 x
    change ((P.joinedSecond B).cast D.size_eq_N0).ψ (x.cast D.size_eq_N0) =
      ((P.joinedFlux B).cast D.size_eq_N0).ψ (x.cast D.size_eq_N0)
    rw [SecondEntryForms.cast_ψ_apply_cast, SecondEntryForms.cast_ψ_apply_cast]
    rfl
  have entry : Form1.cast D.size_eq_N0 (P.entry (P.joined B)) =
      current (aC D.toSeqDom) P.lie (W' z) := by
    rw [ZoneSetup.entry, Form1.cast_current, D.aC_toSeqDom]
  have transfer {d : ℕ → ℝ}
      (hd : ZoneRep D G β Ω j X d ρ.ρ₀ ρ.ρ₁ ρ.CJ (P.joined B)
        (P.entry (P.joined B)) U (P.joinedFirst B) (P.joinedSecond B)) : E z d := by
    change ExplicitConditions D.toSeqDom G β (fun i ↦ C.toTorus (Ω i)) j (C.toTorus X)
      d ρ.ρ₀ ρ.ρ₁ ρ.CJ (W' z) (Form1.cast D.size_eq_N0 (P.entry (P.joined B)))
      (U.cast D.size_eq_N0) (F z).A L.K L.ψ L.p at hd
    rw [entry, eK, eψ] at hd
    have hsecond := hJ z
    rw [H.centre] at hsecond
    have ep (μ x) (hx : IsInteriorBond D.toSeqDom (fineSet D.toSeqDom (C.toTorus X)) μ x) :
        (F z).p μ x = L.p μ x :=
      add_left_cancel ((hsecond μ x).symm.trans (hd.second μ x hx))
    exact { hd with
      second := fun μ x _ ↦ hsecond μ x
      p_mem := fun μ x hx ↦ by rw [ep μ x hx]; exact hd.p_mem μ x hx
      p_sup := fun i x hx μ hμ ↦ by rw [ep μ x hμ]; exact hd.p_sup i x hx μ hμ }
  obtain ⟨h₁,h₂,h₃⟩ := H.readFactors hv hj (hi y hy).joined_explicit
  exact ⟨transfer h₁, fun h ↦ transfer (h₂ h), fun h ↦ transfer (h₃ h)⟩

end CoreLean.WilsonLoop.ZoneSetup
