module

public import CoreLean.WilsonLoop.Core.StepBgArg
public import CoreLean.WilsonLoop.Core.StepInnerPolymers
public import CoreLean.WilsonLoop.Core.StepOuterParts

@[expose] public section

/-!
# The terms of the determinants and of the Jacobian for a family of steps

Core, the proof of `thm:step-density` (`eq:new-boundary-term`): the terms `𝖤^d(X)`, `𝖹(X)`, and `𝖩(X)` of the numbers `P(X)` have parts on the set of the arguments of a step.
The steps of the family differ in their backgrounds and in the fields on the coarse lattice; the sequence of domains, the walks, and the bonds are the same.

* `detPolymer_family_eq`: the terms of the determinants are formed with the walks of one step of the family.
* `HasPart.detPolymer`, `HasPart.exists_jacobianFactorPolymer`, `HasPart.exists_jacobianPolymer`: the parts, with their values.
-/

open Set Filter

open scoped Classical Matrix Matrix.Norms.L2Operator Topology

noncomputable section

universe v

namespace CoreLean.WilsonLoop

open Lattices Blocks SeqDom SequenceAverages SequenceIndex WalkBridge WalkLocal PartitionUnity MultiscaleAverages RetainedGauge RetainedUnit
  RetainedVariational RetainedSmallField GaugeGroup GaugeGroup.LieSpace WalkFamilies Cubes CubeGrid DomainSeq PairConcrete
open WalkFamilies.ActStep

section Setting

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {hG : G.LieInput}
  {C : CubeSystem} {H : HistoryTests C G} {n : ℕ} {hk : n < C.k} {eM₁ R₂ : ℕ} {ℓ : Label C n} {σ : ℓ.StepChoice hk}
  {Ωs : Type*} (S : Ωs → H.BoundaryChangeStep eM₁ R₂ σ) (ω₀ : Ωs)
  {R₀ : SeqDom} {P₀ : DerivedConstants hG R₀.L} {ν : SettingNumbers} {κ mm B₃ εBF cloc ε₁ : ℝ} {ΩDs : Set (Tor (ellT (S ω₀).seqDom.L (S ω₀).seqDom.mT))}
  (hst : ∀ ω, (S ω).W.IsStepSupport H.cubeTest.hr hG H.cubeTest.a₀v H.cubeTest.a₁v B₃ εBF cloc (Data.afterStep H.cubeTest.hr n hk (S ω).V (S ω).Vn) ε₁ n ν.mc ν.mw ν.RW ΩDs)
  (hL : C.L = R₀.L) (Q : PairSetting hG (S ω₀).seqDom) (hQ : Q.HasNumbers P₀ ν κ) (OD : OldTermData (S ω₀).seqDom n)
  (hNt : IsLeast {m : ℕ | ((C.L : ℝ) ^ m)⁻¹ ≤ mm} OD.Nt) {ρ : RefNumbers} {α₀ α₁ E₀ : ℝ} {𝔫 : FluctNums} {Λ' : Finset (scaleGrid (S ω₀).seqDom (n + 1)).Idx}
  (hin : IsInner (S ω₀).seqDom n (gset (S ω₀).seqDom (n + 1) Λ'))
  {𝒞 : ∀ ω, StepCouplings ρ (((hst ω).toStepGeometry hL Q hQ OD hNt).onRegion (gset (S ω₀).seqDom (n + 1) Λ') hin) α₀ α₁ E₀}
  (X : ∀ ω, FluctStep 𝔫 (((hst ω).toStepGeometry hL Q hQ OD hNt).onRegion (gset (S ω₀).seqDom (n + 1) Λ') hin) (𝒞 ω)) {Br : ℝ} (hBr : 1 ≤ Br)

/-- **The terms of the determinants of a family of steps** are formed with the walks of one of its steps, at the quadruples of the backgrounds. -/
theorem detPolymer_family_eq (W : Finset (scaleGrid (S ω₀).seqDom (n + 1)).Idx) (ω : Ωs) :
    (X ω).detPolymer hBr W = WalkFamilies.Ed hG ((X ω₀).pset Br hBr).hmn ((X ω₀).det Br hBr).ω ((X ω₀).det Br hBr).K ((X ω₀).det Br hBr).Sset
      (((X ω₀).pset Br hBr).cen ((X ω₀).gs W)) ⟨((hst ω).toStepGeometry hL Q hQ OD hNt).D.U, 0, 0,
        _root_.CoreLean.current (aC ((X ω₀).pset Br hBr).T) hG ((hst ω).toStepGeometry hL Q hQ OD hNt).D.U⟩ := by
  have e : (X ω).qBg = ⟨((hst ω).toStepGeometry hL Q hQ OD hNt).D.U, 0, 0,
      _root_.CoreLean.current (aC ((X ω₀).pset Br hBr).T) hG ((hst ω).toStepGeometry hL Q hQ OD hNt).D.U⟩ :=
    pt_bgW (T := walkSeq (S ω₀).seqDom n 𝔫.mw (X ω).hmw (X ω).hC) hG ((hst ω).toStepGeometry hL Q hQ OD hNt).D.U_G
  unfold FluctStep.detPolymer
  exact congrArg (WalkFamilies.Ed hG ((X ω).pset Br hBr).hmn ((X ω).det Br hBr).ω ((X ω).det Br hBr).K ((X ω).det Br hBr).Sset (((X ω).pset Br hBr).cen ((X ω).gs W))) e

variable {j : ℕ} {P : Type*} {βd t n' γ₀ θ g φ₁ φ₂ : ℝ} {δ : Fin j → ℝ} {i : Fin j} {free : Prop} {pa : Ωs → P}
  {Y W : Finset (Site (SequenceAverages.N0 (S ω₀).seqDom))} {Yt Ys Ysh : Set (Tor (ellT (S ω₀).seqDom.L (S ω₀).seqDom.mT))}
  {Bo Rb : Fin j → Set (Fin 4 × Site (SequenceAverages.N0 (S ω₀).seqDom))}
  {Nb : Set (Fin 4 × Site (SequenceAverages.N0 (S ω₀).seqDom))} {𝒬 : Set (PairOn N Y)}
  {𝒟 : ScaleForms N (SequenceAverages.N0 (S ω₀).seqDom) → P → Set (RepArgs N (SequenceAverages.N0 (S ω₀).seqDom) j)}
  {An : Finset (Site (SequenceAverages.N0 (S ω₀).seqDom))} {Fl : Ωs → ScaleForms N (SequenceAverages.N0 (S ω₀).seqDom)}
  {h : Ωs → Fin j → Form1 N (SequenceAverages.N0 (S ω₀).seqDom)}

/-- **The terms `𝖤^d(X)` of the numbers `P(X)`** have parts on the set of the arguments. -/
theorem HasPart.detPolymer
    (hb : StepBg hG (S ω₀).seqDom Yt Ys βd t n' γ₀ θ Bo δ g φ₁ φ₂ i Nb 𝒟 Fl pa (fun ω => ((hst ω).toStepGeometry hL Q hQ OD hNt).D.U) h) (hGc : IsClosed G.mats)
    (hle : G.carrier ≤ G.complexified) (hδ : δ i ≤ 1 / 32) (hA : SettingAdm hG βd t n' γ₀ ((X ω₀).pset Br hBr) Yt Ys Ysh j)
    (W' : Finset (scaleGrid (S ω₀).seqDom (n + 1)).Idx) {Wf : Set (Site (SequenceAverages.N0 (S ω₀).seqDom))} (hWr : IsReadable (S ω₀).seqDom Ysh Wf)
    (hWf : ∀ ω₁ : RWalk ((X ω₀).pset Br hBr).hD ((X ω₀).pset Br hBr).RW, Xplus n ω₁ ⊆ ⋃ c ∈ ((X ω₀).pset Br hBr).cen ((X ω₀).gs W'),
      cell (piSide (S := ((X ω₀).pset Br hBr).T) ((X ω₀).pset Br hBr).m n) c → ω₁.X ⊆ Wf)
    (hC : ∀ c ∈ ((X ω₀).pset Br hBr).cen ((X ω₀).gs W'), c ∈ Lat (ellT ((X ω₀).pset Br hBr).T.L ((X ω₀).pset Br hBr).T.mT) (piSide (S := ((X ω₀).pset Br hBr).T) ((X ω₀).pset Br hBr).m n))
    (hD : ∀ y ∈ (((X ω₀).pset Br hBr).T.ef ⁻¹' ⋃ c ∈ ((X ω₀).pset Br hBr).cen ((X ω₀).gs W'), cell (piSide (S := ((X ω₀).pset Br hBr).T) ((X ω₀).pset Br hBr).m n) c) ∩
      walkZone ((X ω₀).pset Br hBr).hD ((X ω₀).pset Br hBr).RW, y ∈ Y ∩ W) :
    HasPart G W Rb An (stepSet hG (S ω₀).seqDom (Y := Y) W Yt Ys βd t n' γ₀ θ Bo δ g φ₁ φ₂ i Nb 𝒬 𝒟) Fl pa
      (fun ω => (PairOn.ofCurrent (aC (S ω₀).seqDom) hG Y ((hst ω).toStepGeometry hL Q hQ OD hNt).D.U, 1, h ω)) free (fun ω => (X ω).detPolymer hBr W')
      (((X ω₀).det Br hBr).Cdet hG * (((X ω₀).pset Br hBr).cen ((X ω₀).gs W')).card *
        Real.exp (-(((X ω₀).det Br hBr).κ₁ - 1) * (((X ω₀).pset Br hBr).cen ((X ω₀).gs W')).card)) :=
  HasPart.congr (StepBg.det (Ps := (X ω₀).pset Br hBr) hb hGc hle hδ hA ((X ω₀).det Br hBr) hWr hWf hC hD)
    (fun ω => (detPolymer_family_eq S ω₀ hst hL Q hQ OD hNt hin X hBr W' ω).symm) le_rfl

end Setting

/-- **The terms `𝖹(X)` of the numbers `P(X)`** have parts on the set of the arguments: the sum of the functions `𝗓_c` over the bonds `c` with `X_c = X`. The number `c₀` depends
on the group and on the half side of the blocks. -/
theorem HasPart.exists_jacobianFactorPolymer {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (hb₀ : ℕ) (hh : 28 ≤ 2 * hb₀ + 1) : ∃ c₀ : ℝ, 0 < c₀ ∧ ∀
    {C : CubeSystem} {H : HistoryTests C G} {n : ℕ} {hk : n < C.k} {eM₁ R₂ : ℕ} {ℓ : Label C n} {σ : ℓ.StepChoice hk}
    {Ωs : Type*} (S : Ωs → H.BoundaryChangeStep eM₁ R₂ σ) (ω₀ : Ωs)
    {R₀ : SeqDom} {P₀ : DerivedConstants hG R₀.L} {ν : SettingNumbers} {κ mm B₃ εBF cloc ε₁ : ℝ} {ΩDs : Set (Tor (ellT (S ω₀).seqDom.L (S ω₀).seqDom.mT))}
    (hst : ∀ ω, (S ω).W.IsStepSupport H.cubeTest.hr hG H.cubeTest.a₀v H.cubeTest.a₁v B₃ εBF cloc (Data.afterStep H.cubeTest.hr n hk (S ω).V (S ω).Vn) ε₁ n ν.mc ν.mw ν.RW ΩDs)
    (hL : C.L = R₀.L) (Q : PairSetting hG (S ω₀).seqDom) (hQ : Q.HasNumbers P₀ ν κ) (OD : OldTermData (S ω₀).seqDom n)
    (hNt : IsLeast {m : ℕ | ((C.L : ℝ) ^ m)⁻¹ ≤ mm} OD.Nt) {ρ : RefNumbers} {α₀ α₁ E₀ : ℝ} {𝔫 : FluctNums} {Λ' : Finset (scaleGrid (S ω₀).seqDom (n + 1)).Idx}
    (hin : IsInner (S ω₀).seqDom n (gset (S ω₀).seqDom (n + 1) Λ'))
    {𝒞 : ∀ ω, StepCouplings ρ (((hst ω).toStepGeometry hL Q hQ OD hNt).onRegion (gset (S ω₀).seqDom (n + 1) Λ') hin) α₀ α₁ E₀}
    (X : ∀ ω, FluctStep 𝔫 (((hst ω).toStepGeometry hL Q hQ OD hNt).onRegion (gset (S ω₀).seqDom (n + 1) Λ') hin) (𝒞 ω)) {Br : ℝ} (hBr : 1 ≤ Br)
    {j : ℕ} {P : Type*} {βd t n' γ₀ θ g φ₁ φ₂ : ℝ} {δ : Fin j → ℝ} {i : Fin j} {free : Prop} {pa : Ωs → P}
    {Y W : Finset (Site (SequenceAverages.N0 (S ω₀).seqDom))} {Yt Ys Ysh : Set (Tor (ellT (S ω₀).seqDom.L (S ω₀).seqDom.mT))}
    {Bo Rb : Fin j → Set (Fin 4 × Site (SequenceAverages.N0 (S ω₀).seqDom))}
    {Nb : Set (Fin 4 × Site (SequenceAverages.N0 (S ω₀).seqDom))} {𝒬 : Set (PairOn N Y)}
    {𝒟 : ScaleForms N (SequenceAverages.N0 (S ω₀).seqDom) → P → Set (RepArgs N (SequenceAverages.N0 (S ω₀).seqDom) j)}
    {An : Finset (Site (SequenceAverages.N0 (S ω₀).seqDom))} {Fl : Ωs → ScaleForms N (SequenceAverages.N0 (S ω₀).seqDom)}
    {h : Ωs → Fin j → Form1 N (SequenceAverages.N0 (S ω₀).seqDom)}, hS (S ω₀).seqDom = hb₀ →
    (∀ l, 4 * hS (S ω₀).seqDom + 4 ≤ nn (hS (S ω₀).seqDom) (S ω₀).seqDom.mT (S ω₀).seqDom.k l) →
    8 * hS (S ω₀).seqDom + 8 ≤ nn (hS (S ω₀).seqDom) (S ω₀).seqDom.mT (S ω₀).seqDom.k n → 𝔫.F.cGam ≤ c₀ → 3 ≤ (S ω₀).seqDom.R → 𝔫.rM = avgHoloRadius H.cubeTest.r C.L →
    -- the averages of the backgrounds
    ∀ {τ : Ωs → CoordSetting G (r0 (hS (S ω₀).seqDom) (avgHoloRadius H.cubeTest.r (S ω₀).seqDom.L)) (hS (S ω₀).seqDom) (S ω₀).seqDom.mT (S ω₀).seqDom.k n},
    (∀ ω, (τ ω).Vref = (X ω).avg) → (∀ ω c, c ∈ (τ ω).cset ↔ c ∈ cO (S ω₀).seqDom n) →
    (∀ ω, IsCoordinateLink ((ℓ.stepSeq (S ω).hLR σ.region).cellNum_eq_nn hk) ((ℓ.stepSeq (S ω).hLR σ.region).nn_toSeqDom_eq_L_mul_cellNum hk) (τ ω)
      (ℓ.stepCoordinateSets (S ω).hLR σ.region) (S ω).stepReference.toConfig) →
    StepBg hG (S ω₀).seqDom Yt Ys βd t n' γ₀ θ Bo δ g φ₁ φ₂ i Nb 𝒟 Fl pa (fun ω => ((hst ω).toStepGeometry hL Q hQ OD hNt).D.U) h → δ i ≤ 1 / 32 →
    SettingAdm hG βd t n' γ₀ ((X ω₀).pset Br hBr) Yt Ys Ysh j → ∀ (X' : Finset (C.pi (n + 1) hk).Idx),
    IsReadable (S ω₀).seqDom Ysh (WalkFamilies.Xminus ((X ω₀).pset Br hBr).T (gset (S ω₀).seqDom (n + 1) X')) →
    (∀ c ∈ Finset.univ.filter (fun c : Bd (S ω₀).seqDom (n + 1) => c ∈ cO (S ω₀).seqDom n ∧
      PairTerms.Xc (S ω₀).seqDom n (levelPoint (S ω₀).seqDom (n + 1) c.2) = gset (S ω₀).seqDom (n + 1) X'), ∀ x ∈ jacBox (S ω₀).seqDom n ((X ω₀).bot c), x ∈ Y ∩ W) →
    HasPart G W Rb An (stepSet hG (S ω₀).seqDom (Y := Y) W Yt Ys βd t n' γ₀ θ Bo δ g φ₁ φ₂ i Nb 𝒬 𝒟) Fl pa
      (fun ω => (PairOn.ofCurrent (aC (S ω₀).seqDom) hG Y ((hst ω).toStepGeometry hL Q hQ OD hNt).D.U, 1, h ω)) free (fun ω => ((S ω).jacobianFactorPolymer X' : ℂ))
      (∑ _c ∈ Finset.univ.filter (fun c : Bd (S ω₀).seqDom (n + 1) => c ∈ cO (S ω₀).seqDom n ∧
        PairTerms.Xc (S ω₀).seqDom n (levelPoint (S ω₀).seqDom (n + 1) c.2) = gset (S ω₀).seqDom (n + 1) X'), (Module.finrank ℝ (JacReal.VR hG) : ℝ) / 3) := by
  obtain ⟨c₀, hc₀, K⟩ := StepBg.exists_jacAt hG hGc hconn hb₀ hh
  refine ⟨c₀, hc₀, ?_⟩
  intro C H n hk eM₁ R₂ ℓ σ Ωs S ω₀ R₀ P₀ ν κ mm B₃ εBF cloc ε₁ ΩDs hst hL Q hQ OD hNt ρ α₀ α₁ E₀ 𝔫 Λ' hin 𝒞 X Br hBr j P βd t n' γ₀ θ g φ₁ φ₂ δ i free pa
    Y W Yt Ys Ysh Bo Rb Nb 𝒬 𝒟 An Fl h h1 h2 h3 hc hR hrr τ hτ hcs hlink hb hδ hA X' hX hbox
  refine HasPart.congr (HasPart.sum (z := fun c ω => jacAt hG (S ω₀).seqDom n ((X ω₀).bot c) c.1 ((hst ω).toStepGeometry hL Q hQ OD hNt).D.U) _ fun c hc' => ?_)
    (fun ω => ?_) le_rfl
  · obtain ⟨-, h4, h5⟩ := (@Finset.mem_filter _ _ (_) _ _).1 hc'
    exact K (Ps := (X ω₀).pset Br hBr) h1 h2 h3 hc hR hb hδ hA hX h4 (fun z hz => Set.mem_of_mem_of_subset (PairTerms.Xc_ball n _ z hz) h5.subset) (hbox c hc')
  · exact (HistoryTests.BoundaryChangeStep.jacobianFactorPolymer_eq_sum (S := S ω) (hst ω) hL Q hQ OD hNt hin (X ω) hconn hrr (hτ ω) (hcs ω) (hlink ω) X').symm

/-- **The terms `𝖩(X)` of the numbers `P(X)`** have parts on the set of the arguments. -/
theorem HasPart.exists_jacobianPolymer : ∃ c : ℝ, 0 < c ∧ ∀ {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {hG : G.LieInput}
    {C : CubeSystem} {H : HistoryTests C G} {n : ℕ} {hk : n < C.k} {eM₁ R₂ : ℕ} {ℓ : Label C n} {σ : ℓ.StepChoice hk}
    {Ωs : Type*} (S : Ωs → H.BoundaryChangeStep eM₁ R₂ σ) (ω₀ : Ωs) {Λ : Finset (C.r (n + 1) hk).Idx} {F hf : Ωs → ScaleForms N C.size}
    {j : ℕ} {i : Fin j} {A' : ∀ ω, σ.outerBonds Λ → LieSpace (S ω).P.hG} {P : Type v} {βd t n' γ₀ θ g φ₁ φ₂ ϑ : ℝ} {δ : Fin j → ℝ} {free : Prop} {pa : Ωs → P}
    {Y W : Finset (Site (SequenceAverages.N0 (S ω₀).seqDom))} {Yt Ys : Set (Tor (ellT (S ω₀).seqDom.L (S ω₀).seqDom.mT))}
    {Bo Rb : Fin j → Set (Fin 4 × Site (SequenceAverages.N0 (S ω₀).seqDom))}
    {Nb : Set (Fin 4 × Site (SequenceAverages.N0 (S ω₀).seqDom))} {𝒬 : Set (PairOn N Y)}
    {𝒟 : ScaleForms N (SequenceAverages.N0 (S ω₀).seqDom) → P → Set (RepArgs N (SequenceAverages.N0 (S ω₀).seqDom) j)}
    {An : Finset (Site (SequenceAverages.N0 (S ω₀).seqDom))} {U : Ωs → Config N (SequenceAverages.N0 (S ω₀).seqDom)},
    Λ ⊆ C.cascadeStart hk σ.region σ.R → (∀ ω, F ω (i + 1) = CoreTerm.fluctForm hk (σ.outerBonds Λ) (A' ω)) →
    (∀ ω, hf ω (i + 1) = (ℓ.step σ (S ω).hLR).stepBoundaryField (S ω).P n hk (S ω).background) →
    (∀ ω, ∀ b ∈ (S ω).boundaryBonds, (ℓ.step σ (S ω).hLR).toDomainSeq.covariantBoundaryField (S ω).P.toBoundaryNumbers
      ((ℓ.step σ (S ω).hLR).boundaryRegion n) n hk (S ω).background b ∈ G.lie) → (∀ ω, (S ω).g = g) → 0 < g →
    (∀ ω u, g * ‖val (A' ω u)‖ < 1 / 64) → ϑ = (H.ϑ n).toReal → 0 < ϑ → ϑ ≤ 1 / 64 → (∀ ω b, c * ‖val ((S ω).boundaryField b)‖ ≤ ϑ) → 0 ≤ δ i → c * δ i ≤ ϑ →
    ∀ X' : Finset (C.pi (n + 1) hk).Idx, (∀ u ∈ (S ω₀).jacobianBonds X', (S ω₀).unitRec u ∈ Bo i ∧ ((S ω₀).unitRec u).2 ∈ Y ∧ (S ω₀).unitRec u ∈ Rb i) →
      HasPart G W Rb An (stepSet hG (S ω₀).seqDom (Y := Y) W Yt Ys βd t n' γ₀ θ Bo δ g φ₁ φ₂ i Nb 𝒬 𝒟)
        (fun ω l => Form1.cast (ℓ.step σ (S ω₀).hLR).toDomainSeq.size_eq_N0 (F ω l)) pa
        (fun ω => (PairOn.ofCurrent (aC (S ω₀).seqDom) hG Y (U ω), 1, fun l => Form1.cast (ℓ.step σ (S ω₀).hLR).toDomainSeq.size_eq_N0 (hf ω (l + 1)))) free
        (fun ω => ((S ω).jacobianPolymer Λ (A' ω) X' : ℂ))
        (((S ω₀).jacobianBonds X').card * (c * Module.finrank ℝ (GaugeGroup.LieSpace hG) * δ i / ϑ)) := by
  obtain ⟨c₁, hc₁, K₁⟩ := StepBg.exists_jacobian
  obtain ⟨c₂, hc₂, K₂⟩ := HistoryTests.BoundaryChangeStep.exists_jacobianPolymer_eq.{v}
  refine ⟨max c₁ c₂, lt_max_of_lt_left hc₁, ?_⟩
  intro N _ G _ hG C H n hk eM₁ R₂ ℓ σ Ωs S ω₀ Λ F hf j i A' P βd t n' γ₀ θ g φ₁ φ₂ ϑ δ free pa Y W Yt Ys Bo Rb Nb 𝒬 𝒟 An U hΛ hF hhf hmem hgS hg hA hϑ hϑ0 hϑ' hB hδ hη X' hbd
  refine HasPart.congr (K₁ (b := id) (Tb := C.bondOfUnitBond n hk (S ω₀).unitBonds ⁻¹' ↑(C.fluctTestBonds hk σ.region)) hg hϑ0 hϑ'
    ((mul_le_mul_of_nonneg_right (le_max_left _ _) hδ).trans hη) hbd) (fun ω => ?_) ?_
  · have k := K₂ (S := S ω) (Y := Y) hΛ (hF ω) (hhf ω) (hmem ω) (by rw [hgS ω]; exact hg) (fun u => by rw [hgS ω]; exact hA ω u) (hϑ ▸ hϑ0) (hϑ ▸ hϑ')
      (fun b => (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)).trans ((hB ω b).trans hϑ.le)) X' (pa ω) (PairOn.ofCurrent (aC (S ω₀).seqDom) hG Y (U ω))
    rw [hgS ω, ← hϑ] at k
    exact k.symm
  · gcongr
    exact le_max_left _ _

end CoreLean.WilsonLoop

end
