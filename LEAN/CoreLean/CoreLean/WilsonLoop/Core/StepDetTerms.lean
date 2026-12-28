module

public import CoreLean.WilsonLoop.Core.StepFamilyParts
public import CoreLean.WilsonLoop.Core.StepPolymerBounds
public import CoreLean.WilsonLoop.Core.StepTermSets
public import CoreLean.WilsonLoop.Core.StepZones

@[expose] public section

/-!
# The terms of the determinants with the choice of the sets

Core (`BALABAN_CORE.tex`), the proof of `thm:step-density` (`eq:new-boundary-term`): the terms `𝖤^d(X)` of the numbers `P(X)` are parts on the set of the arguments of a step, for the
one choice of the sets `TermSets`. The polymer of `𝖤^d(X)` is the set of the centres of the cubes of `π_{n+1}` in `X`.

* `HasPart.detTerm`: **the terms `𝖤^d(X)`**, with the bound in the linear size of `X`.
-/

open Set Filter

open scoped Classical Matrix Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices Blocks SeqDom SequenceAverages SequenceIndex WalkBridge WalkLocal PartitionUnity MultiscaleAverages RetainedGauge RetainedUnit
  RetainedVariational RetainedSmallField GaugeGroup GaugeGroup.LieSpace WalkFamilies Cubes CubeGrid DomainSeq PairConcrete
open WalkFamilies.ActStep

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {hG : G.LieInput}
  {C : CubeSystem} {H : HistoryTests C G} {n : ℕ} {hk : n < C.k} {eM₁ R₂ : ℕ} {ℓ : Label C n} {σ : ℓ.StepChoice hk}
  {Ωs : Type*} (S : Ωs → H.BoundaryChangeStep eM₁ R₂ σ) (ω₀ : Ωs)
  {R₀ : SeqDom} {P₀ : DerivedConstants hG R₀.L} {ν : SettingNumbers} {κ mm B₃ εBF cloc ε₁ : ℝ}
  (hst : ∀ ω, (S ω).W.IsStepSupport H.cubeTest.hr hG H.cubeTest.a₀v H.cubeTest.a₁v B₃ εBF cloc (Data.afterStep H.cubeTest.hr n hk (S ω).V (S ω).Vn) ε₁ n ν.mc ν.mw ν.RW (S ω₀).seqDom.collarDomain)
  (hL : C.L = R₀.L) (Q : PairSetting hG (S ω₀).seqDom) (hQ : Q.HasNumbers P₀ ν κ) (OD : OldTermData (S ω₀).seqDom n)
  (hNt : IsLeast {m : ℕ | ((C.L : ℝ) ^ m)⁻¹ ≤ mm} OD.Nt) {ρ : RefNumbers} {α₀ α₁ E₀ : ℝ} {𝔫 : FluctNums} {Λ' : Finset (scaleGrid (S ω₀).seqDom (n + 1)).Idx}
  (hin : IsInner (S ω₀).seqDom n (gset (S ω₀).seqDom (n + 1) Λ'))
  {𝒞 : ∀ ω, StepCouplings ρ (((hst ω).toStepGeometry hL Q hQ OD hNt).onRegion (gset (S ω₀).seqDom (n + 1) Λ') hin) α₀ α₁ E₀}
  (X : ∀ ω, FluctStep 𝔫 (((hst ω).toStepGeometry hL Q hQ OD hNt).onRegion (gset (S ω₀).seqDom (n + 1) Λ') hin) (𝒞 ω)) {Br : ℝ} (hBr : 1 ≤ Br)

/-- **The terms `𝖤^d(X)` of the numbers `P(X)`** are parts on the set of the arguments, with the bound `C_d e^{-(κ₁ - 2)d(X)}`. -/
theorem HasPart.detTerm {j : ℕ} {P : Type*} {βd t n' γ₀ θ g φ₁ φ₂ : ℝ} {δ : Fin j → ℝ} {i : Fin j} {free : Prop} {pa : Ωs → P}
    {Y W : Finset (Site (SequenceAverages.N0 (S ω₀).seqDom))} {Yt Ys Ysh : Set (Tor (ellT (S ω₀).seqDom.L (S ω₀).seqDom.mT))}
    {Bo Rb : Fin j → Set (Fin 4 × Site (SequenceAverages.N0 (S ω₀).seqDom))} {Nb : Set (Fin 4 × Site (SequenceAverages.N0 (S ω₀).seqDom))} {𝒬 : Set (PairOn N Y)}
    {𝒟 : ScaleForms N (SequenceAverages.N0 (S ω₀).seqDom) → P → Set (RepArgs N (SequenceAverages.N0 (S ω₀).seqDom) j)}
    {An : Finset (Site (SequenceAverages.N0 (S ω₀).seqDom))} {Fl : Ωs → ScaleForms N (SequenceAverages.N0 (S ω₀).seqDom)}
    {h : Ωs → Fin j → Form1 N (SequenceAverages.N0 (S ω₀).seqDom)} [Fact ((S ω₀).seqDom.IsWide (S ω₀).seqDom.collarDomain)] {Λ : Finset (C.r (n + 1) hk).Idx} {rr R : ℝ} {m : ℕ}
    {hg' : C.eM + n ≤ C.mT + C.k} {X' : Finset (C.pi (n + 1) hk).Idx}
    (hTS : (S ω₀).TermSets (X ω₀).A Λ rr m hg' X' Y W Ysh Yt Ys (Bo i) (Rb i))
    (hb : StepBg hG (S ω₀).seqDom Yt Ys βd t n' γ₀ θ Bo δ g φ₁ φ₂ i Nb 𝒟 Fl pa (fun ω => ((hst ω).toStepGeometry hL Q hQ OD hNt).D.U) h) (hGc : IsClosed G.mats)
    (hle : G.carrier ≤ G.complexified) (hδ : δ i ≤ 1 / 32) (hR : 1 ≤ R) (hAd : StepAdm (ΩD := (S ω₀).seqDom.collarDomain) Yt Ys βd t n' γ₀ (X ω₀).A Ysh R j) (hX : IsConn X') :
    HasPart G W Rb An (stepSet hG (S ω₀).seqDom (Y := Y) W Yt Ys βd t n' γ₀ θ Bo δ g φ₁ φ₂ i Nb 𝒬 𝒟) Fl pa
      (fun ω => (PairOn.ofCurrent (aC (S ω₀).seqDom) hG Y ((hst ω).toStepGeometry hL Q hQ OD hNt).D.U, 1, h ω)) free (fun ω => (X ω).detPolymer hBr X')
      (((X ω₀).det Br hBr).Cdet hG * Real.exp (-(((X ω₀).det Br hBr).κ₁ - 2) * linearSize (S ω₀).seqDom (n + 1) (gset (S ω₀).seqDom (n + 1) X'))) := by
  have hj : n + 1 ≤ (S ω₀).seqDom.k := hk
  have hcu : IsCubeUnion ((X ω₀).pset Br hBr).S (gridSide ((X ω₀).pset Br hBr).S (((X ω₀).pset Br hBr).S.L ^ ((X ω₀).pset Br hBr).S.mM) (((X ω₀).pset Br hBr).n + 1))
      (gset (S ω₀).seqDom (n + 1) X') := isCubeUnion_gset hj X'
  have hun := fun y => ((X ω₀).pset Br hBr).mem_cen_union hcu (y := y)
  refine (HasPart.detPolymer S ω₀ hst hL Q hQ OD hNt hin X hBr (An := An) (𝒬 := 𝒬) (free := free) hb hGc hle hδ (SettingAdm.of_stepAdm (X ω₀) hBr hle hR hAd) X' hTS.det_read (fun ω₁ h1 => ?_)
    (fun c hc => (((X ω₀).pset Br hBr).mem_cen.1 hc).1) fun y hy => ?_).congr (fun ω => rfl) ?_
  · exact X_sub_Xminus fun y hy => (hun y).1 (h1 hy)
  · exact hTS.det_mem y ((hun _).1 hy.1) hy.2
  · refine PairTerms.DetData.bound_le ((X ω₀).det Br hBr) (isLocDomain_gset hj hX) ?_
    obtain ⟨c, hc⟩ := Cubes.IsConn.nonempty hX
    exact ⟨_, mem_iUnion₂.2 ⟨c, hc, refSite_mem_cell (S ω₀).seqDom (n + 1) c⟩⟩

end CoreLean.WilsonLoop

end
