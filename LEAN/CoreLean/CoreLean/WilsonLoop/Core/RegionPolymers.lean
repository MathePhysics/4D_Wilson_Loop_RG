module

public import CoreLean.WilsonLoop.Core.StepNewFamily
public import CoreLean.WilsonLoop.Core.StepWorld

@[expose] public section

/-!
# The numbers `P(X)` of a region

Core (`BALABAN_CORE.tex`), `lem:step-term` and the proof of `thm:step-density`, "The terms at scale `n + 1`". For one choice `(Ω, R, Λ)` of the regions of a step the function under the integral is the
product of the test functions, of the weights of the components, and of the exponential of a sum of numbers `P(X)`.

* `RegionPolymers`: **the numbers `P(X)` of a region**, with the values which `StepFrame.isNewSummand_of_polymers` reads: the exponential, `P(X) = 0` outside `Ω_{n+1}`, and `P(X)` is the sum of the new
  regular terms and of the new `𝐑`-term well inside `Λ_{n+1}`; and as parts of a boundary term with a bound, on the arguments and with the conditions which `exists_newFamily` reads.
-/

open Set Filter MeasureTheory

open scoped Classical Matrix Matrix.Norms.L2Operator Topology ENNReal NNReal

noncomputable section

namespace CoreLean.WilsonLoop

open RetainedUnit Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge RetainedVariational MultiscaleAverages
  LatticePaths RelativeAverage WalkLocal PairConcrete WalkFamilies WalkBridge RetainedSmallField SequenceOperators BlockFormDirichlet BlockFormDirichlet.LayerBump
open Cubes CubeGrid Blocks
open DensityTerm.ComponentForm HistoryTests CoreTerm

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {C : CubeSystem}

section Notation

set_option quotPrecheck false in
set_option hygiene false in
local notation "S₀" => refStep T Ω R Λ
set_option quotPrecheck false in
set_option hygiene false in
local notation "ℓn" => stepLabel T Ω R Λ
set_option quotPrecheck false in
set_option hygiene false in
local notation "eN" => (stepLabel T Ω R Λ).toDomainSeq.size_eq_N0
set_option quotPrecheck false in
set_option hygiene false in
local notation "kR" => C.R (n + 1) / 8 + 1
set_option quotPrecheck false in
set_option hygiene false in
local notation "Sbn" => (t.formation.step hk (.ofCascade Ω R Λ) T.hLR).boundaryBonds

/-- **The numbers `P(X)` of a region `(Ω, R, Λ)`** (see the module documentation). -/
structure RegionPolymers {Φ : StepFrame C G} {𝒲 : StepWorld Φ} {n : ℕ} {hk : n < C.k} {Rf : ∀ j (hj : j ≤ C.k), RTermFamily N (C.pi j hj)} {D : DensityCouplings N C} (𝒯 : TorusStep 𝒲 hk Rf D)
    {t : CoreTerm C G n} {f : t.ComponentForm} {r : ℝ} {L : ℕ} {O : OldTestsConstants} {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput} {eMc : ℕ}
    (T : Φ.c.historyTests.StepIdentitySetting O K hr hG eMc t.label hk) (hT : T.HasReferenceFamilies) (Ω : t.label.newRegions hk) (R : Finset (C.s (n + 1) hk).Idx)
    (Λ : Finset (C.r (n + 1) hk).Idx) (hΛ : (Label.StepChoice.ofCascade (ℓ := t.label) Ω R Λ).newΛ = Λ) (t' : ℝ≥0∞) where
  /-- The weights of the components, a set of full measure, and the constant of the exponent. -/
  w : StepWeights (f := f) T (Ω := Ω) (R := R) (Λ := Λ)
  Q : Set (t.stepTermField Φ.c f T Ω R Λ)
  ae_mem : ∀ᵐ y ∂t.stepTermMeasure Φ.c f T Ω R Λ, y ∈ Q
  cd : ℝ
  /-- The numbers `P(X)`. -/
  Pt : t.stepTermField Φ.c f T Ω R Λ → Finset (C.pi (n + 1) hk).Idx → ℂ
  /-- **The function under the integral.** -/
  value : ∀ y ∈ Q, t.stepTermIntegrand Φ.c f T hT Ω R t' Λ y =
    (Φ.c.historyTests.regionTest (n + 1) hk ((C.r (n + 1) hk).unionSites Ω) (t.stepTermToBlock Φ.c f T Ω R Λ y) * ((w.total hΛ y : ℝ≥0) : ℝ)) •
      Complex.exp (t.exponentAt Φ.c D (t.stepTermBase Φ.c f T Ω R Λ y) (fieldStep hT y).background + ∑ X ∈ domains (C.pi (n + 1) hk).num, Pt y X + (stepExponentConstant T Ω cd : ℝ))
  /-- The numbers `P(X)` are the real parts of numbers which extend to complex arguments. -/
  Pc : t.stepTermField Φ.c f T Ω R Λ → Finset (C.pi (n + 1) hk).Idx → ℂ
  Pt_eq : ∀ y ∈ stepNewHistory hT t' Q, ∀ X, Pt y X = ((Pc y X).re : ℂ)
  outside : ∀ y ∈ stepNewHistory hT t' Q, ∀ X, IsConn X → Disjoint ((C.pi (n + 1) hk).unionSites X)
      ((C.r (n + 1) hk).unionSites (Ω : Finset _)) → Pt y X = 0
  inside : ∀ y ∈ stepNewHistory hT t' Q, ∀ X, IsConn X → (C.pi (n + 1) hk).unionSites X ⊆ (C.r
      (n + 1) hk).unionSites (shrink 1 Λ) →
    Pt y X = ∑ z ∈ (C.cells (n + 1) hk).pointsIn ((C.pi (n + 1) hk).unionSites X),
        (𝒯.E + 𝒯.Eg) X (PairOn.ofCurrent (C.spacing 0) Φ.c.hG _
        (fieldStep hT y).background.toConfig) z +
      𝒯.Rn X (PairOn.ofCurrent (C.spacing 0) Φ.c.hG _ (fieldStep hT y).background.toConfig)
  /-- The numbers of the arguments. -/
  hmw : 𝒲.𝔫.mw ≤ (oldSeq (S₀).seqDom n).mM
  hC : RetainedBaseCells (oldSeq (S₀).seqDom n) 𝒲.𝔫.mw
  θ : ℝ
  θ' : ℝ
  t₀ : ℝ
  ν₁ : ℝ
  γ₀ : ℝ
  ε : ℝ
  θ_nonneg : 0 ≤ θ
  θ_lt : θ < θ'
  ε_pos : 0 < ε
  rotation_le : ∀ m, 1 ≤ m → n ≤ m → m ≤ n + 1 → Φ.c.rotationRadius m ≤ θ
  τr_le : ∀ l ≤ n + 1, Φ.τr l ≤ t₀
  ρ₁_le : ∀ l ≤ n + 1, Φ.ρ.ρ₁ l ≤ ν₁
  ρ₀_le : ∀ l ≤ n + 1, Φ.ρ.ρ₀ l / Φ.ρ.CJ ≤ γ₀
  ν₁_lt : ν₁ < 1 / 1024
  t₀_le : t₀ ≤ γ₀
  /-- The conditions on the arguments of the old terms: they are free of the pending variables without a relic region, and they hold at the joined pairs. -/
  𝒟₀ : Finset (C.pi (n + 1) hk).Idx → ScaleForms N (SequenceAverages.N0 (S₀).seqDom) → t.Pending → Set (RepArgs N (SequenceAverages.N0 (S₀).seqDom) (n + 1))
  pending_free : ∀ X, (ℓn).bdRelics (Fin.last n) X = ∅ → ∀ F p p', 𝒟₀ X F p = 𝒟₀ X F p'
  good : ∀ {X : Finset (C.pi (n + 1) hk).Idx} {fl : ScaleForms N (SequenceAverages.N0 (S₀).seqDom)}, fl ∈ Φ.fluct (t.formation.step hk (.ofCascade Ω R Λ) T.hLR) → (∀ l μ x, fl l μ x ∈ G.lie) →
      ∀ {p : t.Pending} {P : PairData Φ.D₀.toSeqDom N} {F : BaseForms N Φ.D₀.toSeqDom}, JoinedToReal G (formedSet Φ.Q₀ Φ.ρ Φ.roots .large) (P, F) → P.IsSeparated → P.j = n + 1 →
      (∀ l ≤ n + 1, P.Ω l = (S₀).seqDom.Ω l) → P.X = C.toScales.toTorus ((S₀).termSet kR X) → IsRegularIn Φ.c.hG (S₀).seqDom Φ.τr P.j P.Ω ((S₀).newMargin kR X) P.U →
    ∀ {Rb : Fin (n + 1) → Set (Fin 4 × Site (SequenceAverages.N0 (S₀).seqDom))} {Sb : ℕ → Set (Fin 4 × Site (SequenceAverages.N0 (S₀).seqDom))}
      {ad : Set (Site (SequenceAverages.N0 (S₀).seqDom) → (Matrix (Fin N) (Fin N) ℂ)ˣ)},
    (∀ (l : Fin (n + 1)) μ (x : Site C.size), (μ, x) ∈ t.formation.boundaryBonds (l + 1) →
      (∃ A ∈ (ℓn).boundaryFieldReach (n + 1) hk 0 kR X, x ∈ A ∧ x + C.L ^ (l : ℕ) • unit _ μ ∈ A) → (μ, x.cast eN) ∈ Rb l) →
    (∀ l, Rb l ⊆ Sb (l + 1)) →
    (∀ q ∈ ad, (fun x : Site C.size => q (x.cast eN)) ∈ (ℓn).anchorRotations N (n + 1) ((C.pi (n + 1) hk).unionSites (enlargeIter 0 X)) fun m => 1 * (C.anchorConst * Φ.c.collection.ρ₂ m) * 2⁻¹ ^ (n + 1 - m)) →
    IsGoodAt (S := (S₀).seqDom) (R' := Φ.D₀.toSeqDom.R) (hR' := Φ.D₀.toSeqDom.one_le_R) (Ω' := Φ.D₀.toSeqDom.Ω) (h0 := Φ.D₀.toSeqDom.Ω_zero) (h1 := Φ.D₀.toSeqDom.Ω_succ) (h2 := Φ.D₀.toSeqDom.Ω_top)
      (h3 := Φ.D₀.toSeqDom.cubes) (h4 := Φ.D₀.toSeqDom.sep) Φ.Q₀ (𝒟₀ X fl p) ((S₀).termSites kR X) (S₀).labelSites Rb ((S₀).fieldZone kR X) ((S₀).formZone kR X) t₀ ν₁ γ₀
      (fun l => ((ℓn).rotationLayers (n + 1) hk l).image (Site.cast eN)) ⟨Φ.c.rotationRadius, 1, Φ.c.boundaryFieldRadius⟩ Sb ad P F
  /-- The bounds of the outer variable. -/
  outer : ∀ fl ∈ Φ.fluct (t.formation.step hk (.ofCascade Ω R Λ) T.hLR), (∀ l μ x, fl l μ x ∈ G.lie) →
    StepOuter G (Φ.s.g n) (Φ.K₁ * (Φ.s.ϑ n / Φ.s.g n)) (Φ.K₂ * (Φ.s.ϑ n / Φ.s.g n)) (Fin.last n) ((S₀).outerRecs Λ hmw hC (Fin.last n)) ((S₀).nearRecs Λ hmw hC) (cutForms (n + 1) fl)
  /-- The pairs on the sets inside `Λ_{n+1}` lie in the spaces of the new regular terms, and in the class of the second family with a neighbourhood. -/
  read : ∀ X ∈ (ℓn).boundaryDomains (Fin.last n), ∀ hXY : (C.pi (n + 1) hk).unionSites X ⊆ (ℓn).boundarySupport (n + 1) hk 0 kR X, (C.pi (n + 1) hk).unionSites X ⊆ (ℓn).Λ (n + 1) →
    ∀ F p (s : BdArgs N C.size (n + 1) ((ℓn).boundarySupport (n + 1) hk 0 kR X)), BdArgs.cast eN (rfl : (S₀).termSites kR X = _) s ∈
      stepSet Φ.c.hG (S₀).seqDom (S₀).labelSites ((S₀).fieldZone kR X) ((S₀).formZone kR X) Φ.Q₀.βd t₀ (2 * ν₁ + ε) (γ₀ + ε) θ' ((S₀).outerRecs Λ hmw hC)
        (fun l => 2 * Φ.c.boundaryFieldRadius (l + 1)) (Φ.s.g n) (Φ.K₁ * (Φ.s.ϑ n / Φ.s.g n)) (Φ.K₂ * (Φ.s.ϑ n / Φ.s.g n)) (Fin.last n) ((S₀).nearRecs Λ hmw hC) univ
        ((S₀).newDomain Φ.Pd kR (fun i => Φ.c.fR * Φ.c.α₀ i) (fun i => Φ.c.fR * Φ.c.α₁ i) 𝒟₀ X) F p →
      s.1.restrict hXY ∈ Φ.Sp.regularPairs Φ.c (n + 1) hk X ∩ innerPairs G (torusOver Φ.D₀ hk (Φ.openOver Rf (n + 1))) X
  /-- **The numbers whose real parts are the `P(X)` are parts of a boundary term** with the bound `bP e^{-(9/8)κd}`. -/
  bP : ℝ
  part : ∀ X ∈ (ℓn).boundaryDomains (Fin.last n), HasPart G (S₀).labelSites ((S₀).readRecs Sbn kR X) (((ℓn).bdRelics (Fin.last n) X).biUnion C.relicAnchors |>.image (Site.cast eN))
    (stepSet Φ.c.hG (S₀).seqDom (S₀).labelSites ((S₀).fieldZone kR X) ((S₀).formZone kR X) Φ.Q₀.βd t₀ (2 * ν₁ + ε) (γ₀ + ε) θ' ((S₀).outerRecs Λ hmw hC)
      (fun l => 2 * Φ.c.boundaryFieldRadius (l + 1)) (Φ.s.g n) (Φ.K₁ * (Φ.s.ϑ n / Φ.s.g n)) (Φ.K₂ * (Φ.s.ϑ n / Φ.s.g n)) (Fin.last n) ((S₀).nearRecs Λ hmw hC) univ
      ((S₀).newDomain Φ.Pd kR (fun i => Φ.c.fR * Φ.c.α₀ i) (fun i => Φ.c.fR * Φ.c.α₁ i) 𝒟₀ X))
    (fun (y : stepNewHistory hT t' Q) l => Form1.cast eN (cutForms (n + 1)
        (t.stepFluct Φ.c f T Ω R Λ y) l)) (fun y => t.pending (t.stepTermBase Φ.c f T Ω R Λ y))
    (fun y => (PairOn.ofCurrent (aC (S₀).seqDom) Φ.c.hG ((S₀).termSites kR X) (Config.cast eN (fieldStep hT y.1).background.toConfig), 1,
      fun i => Form1.cast eN ((t.formation.step hk (.ofCascade Ω R Λ) T.hLR).boundaryFields Φ.c.boundaryParams (fieldStep hT y.1).background (i + 1))))
    ((ℓn).bdRelics (Fin.last n) X = ∅) (fun y => Pc y X) (bP * Real.exp (-(9 / 8 * Φ.c.κ * (C.pi (n + 1) hk).linSize X)))
  bP_nonneg : 0 ≤ bP
  bP_le : bP ≤ 𝒲.pn.bP

end Notation

end CoreLean.WilsonLoop

end
