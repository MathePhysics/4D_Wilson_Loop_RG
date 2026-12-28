module

public import CoreLean.WilsonLoop.Core.DensityStepUses
public import CoreLean.WilsonLoop.Core.StepInnerNums
public import CoreLean.WilsonLoop.Core.StepFamilyInner
public import CoreLean.WilsonLoop.Core.StepFamilySplit
public import CoreLean.WilsonLoop.Core.StepReadSets
public import CoreLean.WilsonLoop.Core.StepTermSets

@[expose] public section

/-!
# The terms of the inner integral with the potentials of a density

Core (`BALABAN_CORE.tex`), the proof of `thm:step-density`, `eq:new-boundary-term`: the terms `𝖤^ã(X)` of the inner integral and the outer potentials `v'(X)` of a family of steps are
parts of the new boundary term, with the potentials `𝐕°` formed from the old terms of a density and with the one choice of the sets `TermSets`.

* `HasPart.densityInner`: **the terms `𝖤^ã(X)`**; `HasPart.densityOuter`: **the outer potentials `v'(X)`.**
-/

open Set Filter

open scoped Classical Matrix Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean.WilsonLoop

open RetainedUnit Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge RetainedVariational MultiscaleAverages
  LatticePaths RelativeAverage AxialReference WalkLocal BlockFormDirichlet PairConcrete RemainderLocal BlockPaths
  AverageHolo ParamExp WalkFamilies WalkBridge RetainedSmallField SequenceOperators RetainedAdmissiblePair
open Cubes CubeGrid Blocks

open GaugeGroup GaugeGroup.LieSpace WalkFamilies.ActStep Contracted Contracted.Grid GridMaps

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {C : CubeSystem} {H : HistoryTests C G} {n : ℕ} {hk : n < C.k} {eM₁ R₂ : ℕ}
  {t : CoreTerm C G n} {σ : t.label.StepChoice hk} {c : DensityConstants C G} {Dc : DensityCouplings N C} {Sp : DensitySpaces N C}
  {Ωs : Type*} (S : Ωs → H.BoundaryChangeStep eM₁ R₂ σ) (ω₀ : Ωs)
  {R₀ : SeqDom} {P₀ : DerivedConstants (S ω₀).P.hG R₀.L} {ν : SettingNumbers} {κ mm B₃ εBF cloc ε₁ : ℝ}
  (hst : (S ω₀).W.IsStepSupport H.cubeTest.hr (S ω₀).P.hG H.cubeTest.a₀v H.cubeTest.a₁v B₃ εBF cloc (Data.afterStep H.cubeTest.hr n hk (S ω₀).V (S ω₀).Vn) ε₁ n ν.mc ν.mw ν.RW
    (S ω₀).seqDom.collarDomain) (hLR : C.L = R₀.L) (Q : PairSetting (S ω₀).P.hG (S ω₀).seqDom) (hQ : Q.HasNumbers P₀ ν κ)
  (OD : OldTermData (S ω₀).seqDom n) (hNt : IsLeast {m : ℕ | ((C.L : ℝ) ^ m)⁻¹ ≤ mm} OD.Nt)
  {ρr : RefNumbers} {α₀ α₁ E₀ : ℝ} {𝔫 : FluctNums}
  (𝒱 : LAPots 𝔫 (S ω₀).P.hG R₀ P₀ ν κ mm H.cubeTest.a₀v H.cubeTest.a₁v B₃ εBF cloc C.k n C.eM ρr α₀ α₁ E₀)
  (𝒞 : StepCouplings ρr (hst.toStepGeometry hLR Q hQ OD hNt) α₀ α₁ E₀)
  {rM : ℝ} {F : WalkNums} {hj : n < (S ω₀).seqDom.k} {mw : ℕ} {hmw' : mw ≤ (oldSeq (S ω₀).seqDom n).mM} {hC : RetainedBaseCells (oldSeq (S ω₀).seqDom n) mw}
  {γ Bv κp c₁₂ C₁₉ a₃ a₅ αb C₁₇ : ℝ}
  (O : StepObjs (S ω₀).P.hG rM F (S := (hst.toStepGeometry hLR Q hQ OD hNt).S) hj hmw' hC (hst.toStepGeometry hLR Q hQ OD hNt).ΩD
    (hst.toStepGeometry hLR Q hQ OD hNt).Q (hst.toStepGeometry hLR Q hQ OD hNt).D.U γ Bv κp c₁₂ C₁₉ a₃ a₅ αb C₁₇)
  {Λ : Finset (C.r (n + 1) hk).Idx} {Λ₀ Λ' : Finset (scaleGrid (S ω₀).seqDom (n + 1)).Idx} (X : Finset (C.pi (n + 1) hk).Idx)
  (h : t.IsDensityTerm c Dc Sp) (hL : 15 ≤ C.L) (hRn : 11 ≤ C.R (n + 1))
  (hΩ : DistGE (8 * (C.M * C.R (n + 1) * C.L ^ (n + 1))) ((t.label.step σ (S ω₀).hLR).toDomainSeq.Ω (n + 1)) (t.label.Z n))
  (lam : FinerIdx (S := (S ω₀).seqDom) (Nat.le_of_succ_le hj) ⊕ {r // r ∈ t.label.relics} → ℝ) (Ωb : ℕ → Finset (Site (SequenceAverages.N0 (S ω₀).seqDom)))
  {F' : ActNums} {CD : ℝ} [Fact ((S ω₀).seqDom.IsWide (S ω₀).seqDom.collarDomain)] (A : ActStep (S ω₀).P.hG rM F' hj hmw' hC (S ω₀).seqDom.collarDomain γ CD)
  {pa : Ωs → t.Pending} {Fl : Ωs → ScaleForms N (SequenceAverages.N0 (S ω₀).seqDom)} {hb : Ωs → Fin (n + 1) → Form1 N (SequenceAverages.N0 (S ω₀).seqDom)}
  {A' : ∀ ω, σ.outerBonds Λ → LieSpace (S ω).P.hG}
  {D : Ωs → StepData (S ω₀).P.hG (S ω₀).seqDom H.cubeTest.a₀v H.cubeTest.a₁v B₃ εBF (hst.toStepGeometry hLR Q hQ OD hNt).W} (hD : ∀ ω, B₃ * (D ω).ε₁ ≤ cloc) {γ' Bv' κp' c₁₂' C₁₉' αb' C₁₇' : ℝ}
  (O' : ∀ ω, StepObjs (S ω₀).P.hG rM F (S := (hst.toStepGeometry hLR Q hQ OD hNt).S) hj hmw' hC (hst.toStepGeometry hLR Q hQ OD hNt).ΩD
      (hst.toStepGeometry hLR Q hQ OD hNt).Q (D ω).U γ' Bv' κp' c₁₂' C₁₉' a₃ a₅ αb' C₁₇')
  {Yt Ys : Set (Tor (ellT (S ω₀).seqDom.L (S ω₀).seqDom.mT))} {βd θ φ₁ φ₂ c₀ αm β ts E t₀ n' γ₀ tI tout ε₂ tin : ℝ} {Kb : ℕ → ℝ} {𝒜r : Set (RepArgs N (SequenceAverages.N0 (S ω₀).seqDom) (n + 1))} {Bo Rb : Fin (n + 1) → Set (Fin 4 × Site (SequenceAverages.N0 (S ω₀).seqDom))}
  {δ : Fin (n + 1) → ℝ} {Nb : Set (Fin 4 × Site (SequenceAverages.N0 (S ω₀).seqDom))} {Y₀ W : Finset (Site (SequenceAverages.N0 (S ω₀).seqDom))} {An : Finset (Site (SequenceAverages.N0 (S ω₀).seqDom))}
  {𝒬 : Set (PairOn N Y₀)} {rr R : ℝ} {m : ℕ} {hg' : C.eM + n ≤ C.mT + C.k} {Ysh : Set (Tor (ellT (S ω₀).seqDom.L (S ω₀).seqDom.mT))}
  (hTS : (S ω₀).TermSets A Λ rr m hg' X Y₀ W Ysh Yt Ys (Bo (Fin.last n)) (Rb (Fin.last n)))

set_option quotPrecheck false in
set_option hygiene false in
local notation "DDs" => boundedArgs (S ω₀).P.hG (S ω₀).seqDom Yt Ys βd t₀ n' γ₀ θ Bo δ 𝒞.g φ₁ φ₂ (Fin.last n) Nb ((S ω₀).oldTermsDomain (hj := hj) (S ω₀).P.hG h hL hRn hΩ lam Ωb X c₀ αm β ts E Kb 𝒜r)
set_option quotPrecheck false in
set_option hygiene false in
local notation "VVs" => (S ω₀).densityPot hst hLR Q hQ OD hNt 𝒱 𝒞 O Λ Λ₀ X h hL hRn hΩ lam Ωb
set_option quotPrecheck false in
set_option hygiene false in
local notation "Ao" => fun ω => WalkFamilies.ActStep.formOf (S := (S ω₀).seqDom) (S ω₀).size_eq (σ.outerBonds Λ) ((S ω).outerField Λ (A' ω))
set_option quotPrecheck false in
set_option hygiene false in
local notation "Vr" => fun ω => (S ω₀).densityRest hst hLR Q hQ OD hNt 𝒞 h hL hRn hΩ lam Ωb (O' ω) (Fl ω) (pa ω) (hb ω)
set_option quotPrecheck false in
set_option hygiene false in
local notation "Vb" => fun ω => bgPotential 𝒱 ((hst.toStepGeometry hLR Q hQ OD hNt).withBg (D ω) (hD ω)) (𝒞.withBg (D ω) (hD ω))

variable (hP : StepParts 𝔫 𝒞 O Λ₀ (fun Y => coarseSet (S ω₀).seqDom hj Y ⊆ (X : Finset (stepGrid (S ω₀).seqDom hj).Idx))
    (fun Fl Y x => x.cutOuterFd (S ω₀).P.hG hmw' hC 𝒞.g (H.ϑ n).toReal {b | b ∈ (S ω₀).castBonds (S ω₀).boundaryBonds} ((S ω₀).castBonds ↑(C.fluctTestBonds hk σ.region))
      (bondsOf (S := (S ω₀).seqDom) (S ω₀).size_eq (σ.outerBonds Λ)) (S₀ (S ω₀).seqDom n (bStarO (S ω₀).seqDom n) Y) (Fin.last n) Fl)
    (t.action.rIdx t.label (t.label.step σ (S ω₀).hLR).toDomainSeq (Nat.le_of_succ_le hj)) (fun i => (t.action.rFam (t.label.step σ (S ω₀).hLR).toDomainSeq (Nat.le_of_succ_le hj) i).onPairs i.2) h.rIdx_reads
    (fun x => nearWeight ((t.label.step σ (S ω₀).hLR).toDomainSeq.Ω 1) (couplingWeight Dc.coupling t.action.cutoff n) (x.cast (t.label.step σ (S ω₀).hLR).toDomainSeq.size_eq_N0.symm))
    (TermAction.bdSet t.label (t.label.step σ (S ω₀).hLR).toDomainSeq (Nat.le_of_succ_le hj)) ((S ω₀).oldBoundaryTerm (hj := hj) (S ω₀).P.hG h hL hRn hΩ lam Ωb) ((S ω₀).innerSet Λ) Y₀ (Y₀ ∩ W) Rb An DDs t₀ n' γ₀ (5 / 3 * tI) tout ε₂)
  (hle : G.carrier ≤ G.complexified) (hM : 1 ≤ C.eM) (hM6 : 6 ≤ (C.L : ℝ) ^ C.eM) (hκ : 1 ≤ κ) (hE₁ : 1 ≤ E₀) (ht : 0 < t₀) (hn : 0 < n') (hγ : 0 < γ₀) (hs : t₀ + n' + γ₀ ≤ 𝔫.cly)
  (hC₁₀ : 0 < 𝔫.C₁₀) (hεf : 0 < 𝔫.εf) (hΛ₀ : gset (S ω₀).seqDom (n + 1) Λ₀ = (hst.toStepGeometry hLR Q hQ OD hNt).Λ) (hΛ : Λ' ⊆ Λ₀) (hSb : (S ω₀).innerSet Λ ⊆ bStarO (S ω₀).seqDom n)
  (htI : 0 < tI) (htout : 0 < tout) (hε₂ : 0 ≤ ε₂) {free : Prop} (hfree : free → (t.label.step σ (S ω₀).hLR).bdRelics (Fin.last n) X = ∅)
  (hOa : ∀ ω, (S ω).OuterArgs Λ hmw' hC (Fin.last n) (Fl ω) (hb ω) (A' ω)) (hgS : ∀ ω, (S ω).g = 𝒞.g)
  (h3L : 3 * C.L ≤ C.L ^ mw) (hR8 : 8 ≤ (S ω₀).seqDom.R) (hlev : ∀ l, 4 * hS (S ω₀).seqDom + 4 ≤ nn (hS (S ω₀).seqDom) (S ω₀).seqDom.mT (S ω₀).seqDom.k l)
  (hargs : ∀ ω, BgArgs OD 𝒞.T (D ω).U) (hin : 𝒞.g * (5 / 3 * tI) ≤ 𝔫.εf) (hout : 𝒞.g * tout ≤ 𝔫.εf)
  (hiS : (S ω₀).innerSet Λ = innerBonds (hst.toStepGeometry hLR Q hQ OD hNt) Λ')
  (hAout : ∀ ω, Ao ω ∈ SmallFd G (bStarO (S ω₀).seqDom n \ innerBonds (hst.toStepGeometry hLR Q hQ OD hNt) Λ') tout)

include hTS hP hle hM hM6 hκ hE₁ ht hn hγ hs hC₁₀ hεf hΛ₀ hΛ hSb htI htout hε₂ hfree hOa hgS h3L hR8 hlev hargs hin hout hiS hAout

/-- **The terms `𝖤^ã(X)` of the numbers `P(X)`** with the potentials of a density are a part on the set of the arguments of a step. -/
theorem HasPart.densityInner {T₂ η cA CA Cr εV' Dd E₁ εQ : ℝ}
    (hb' : StepBg (S ω₀).P.hG (S ω₀).seqDom Yt Ys βd t₀ n' γ₀ θ Bo δ 𝒞.g φ₁ φ₂ (Fin.last n) Nb DDs Fl pa (fun ω => (D ω).U) hb) (hGc : IsClosed G.mats)
    (hδ : δ (Fin.last n) ≤ 1 / 32) (hδ0 : 0 ≤ δ (Fin.last n)) (hAd : StepAdm Yt Ys βd t₀ n' γ₀ A Ysh R (n + 1)) (hRX : 32 * C.L ≤ F'.RX + 9) (hγr : 0 ≤ F'.γr)
    (I : InnerNums F' (S ω₀).seqDom (walkSeq (S ω₀).seqDom n mw hmw' hC) N (Module.finrank ℝ (HS (S ω₀).P.hG)) CD cA CA Cr κ E₀ θ φ₁ φ₂ (𝒞.g⁻¹ * δ (Fin.last n)) Dd tI T₂ η R εV')
    (hNb : ∀ b₀ ∈ bdsIn ((S ω₀).innerSet Λ) (X : Finset (stepGrid (S ω₀).seqDom hj).Idx), ∀ c : LBond (walkSeq (S ω₀).seqDom n mw hmw' hC), key (S ω₀).seqDom n b₀ = c.1 →
      ∀ b ∈ bondsOf (S := (S ω₀).seqDom) (S ω₀).size_eq (σ.outerBonds Λ), ∀ c' : LBond (walkSeq (S ω₀).seqDom n mw hmw' hC), key (S ω₀).seqDom n b = c'.1 →
        (walkSeq (S ω₀).seqDom n mw hmw' hC).dF (WalkFamilies.cm c) (WalkFamilies.cm c') < Dd → fineRec hmw' hC b ∈ Nb)
    (hκM : 2 ^ 17 * (3 * (4 / 5 * κ + 1)) ≤ F'.δI * (C.L : ℝ) ^ C.eM) (hκ₂ : 10 * PolymerGrid.kappa2 ≤ κ)
    -- the constants of the potentials and of the shifted data
    (hE₁' : 1 ≤ E₁) (hεQ : 𝔫.C₁₀ * 𝔫.εf * ((C.L : ℝ) ^ C.eM) ^ 𝔫.q ≤ εQ) (hEε : E₀ * outerPotentialConst 𝔫 ((C.L : ℝ) ^ C.eM) (5 / 3 * tI) tout ≤ E₁ * εQ)
    (hε0 : 0 ≤ εQ + (𝔫.C₁₀ * E₀ * 𝔫.εf * ((R₀.L : ℝ) ^ C.eM) ^ 𝔫.q + ε₂) / E₁)
    (hε₁ : εQ + (𝔫.C₁₀ * E₀ * 𝔫.εf * ((R₀.L : ℝ) ^ C.eM) ^ 𝔫.q + ε₂) / E₁ + F'.tailEps (walkSeq (S ω₀).seqDom n mw hmw' hC) CD ((C.L : ℝ) ^ C.eM) κ rr tI T₂ ≤ εV')
    (hε₂' : (E₁ + 32 * ((C.L : ℝ) ^ C.eM) ^ (8 : ℕ) * tI ^ 2) *
      (εQ + (𝔫.C₁₀ * E₀ * 𝔫.εf * ((R₀.L : ℝ) ^ C.eM) ^ 𝔫.q + ε₂) / E₁ + F'.tailEps (walkSeq (S ω₀).seqDom n mw hmw' hC) CD ((C.L : ℝ) ^ C.eM) κ rr tI T₂) ≤ E₀ * εV')
    -- the inner systems of the backgrounds
    {Pr : Type*} [NormedAddCommGroup Pr] [NormedSpace ℂ Pr] {𝓛 : Ωs → Set Pr} {T₂' η' : ℝ} {w₂ : Ωs → Pr → QuadCoord (S ω₀).P.hG (S := (walkSeq (S ω₀).seqDom n mw hmw' hC))}
    {f₂ : Ωs → Pr → LBond (walkSeq (S ω₀).seqDom n mw hmw' hC) → Matrix (Fin N) (Fin N) ℂ}
    (h₂ : ∀ ω, A.IsInnerSystem ((S ω₀).innerSet Λ) rr Finset.univ (𝓛 ω) CA tI T₂' η' (D ω).U (w₂ ω) (f₂ ω))
    (hP₂ : ∀ ω, IsPot G Λ' ((S ω₀).innerSet Λ) (𝓛 ω) κ E₀ ((outerPotentialConst 𝔫 ((C.L : ℝ) ^ C.eM) (5 / 3 * tI) tout + (𝔫.C₁₀ * E₀ * 𝔫.εf * ((R₀.L : ℝ) ^ C.eM) ^ 𝔫.q + ε₂) / E₀) + F'.tailEps (walkSeq (S ω₀).seqDom n mw hmw' hC) CD (((S ω₀).seqDom.L : ℝ) ^ (S ω₀).seqDom.mM) κ rr tI T₂) (5 / 3 * tI)
      (A.innerV ((S ω₀).innerSet Λ) rr Finset.univ (D ω).U (w₂ ω) (f₂ ω) (fun Y _ B => Vb ω Y (B + Ao ω) + Vr ω Y (B + Ao ω)))) {l : Ωs → Pr} (hl : ∀ ω, l ω ∈ 𝓛 ω)
    (hq : ∀ ω, @WalkFamilies.pt N G (S ω₀).P.hG (walkSeq (S ω₀).seqDom n mw hmw' hC) (D ω).U (w₂ ω (l ω)) = ⟨(D ω).U, 0, 0, _root_.CoreLean.current (aC (walkSeq (S ω₀).seqDom n mw hmw' hC)) (S ω₀).P.hG (D ω).U⟩)
    (hf : ∀ ω, f₂ ω (l ω) = A.dataOf (S ω₀).size_eq (S ω₀).unitBonds (extendFluct (S ω₀).P.hG (σ.outerBonds_subset_stepUnitBonds Λ) ((S ω).outerField Λ (A' ω)))) :
    HasPart G W Rb An (stepSet (S ω₀).P.hG (S ω₀).seqDom (Y := Y₀) W Yt Ys βd t₀ n' γ₀ θ Bo δ 𝒞.g φ₁ φ₂ (Fin.last n) Nb 𝒬 DDs) Fl pa
      (fun ω => (PairOn.ofCurrent (aC (S ω₀).seqDom) (S ω₀).P.hG Y₀ (D ω).U, 1, hb ω)) free
      (fun ω => A.innerE ((S ω).innerSet Λ) rr Finset.univ (D ω).U (w₂ ω) (f₂ ω) htI (hP₂ ω) (l ω) (X : Finset (stepGrid (S ω₀).seqDom hj).Idx))
      (2 ^ 11 * PolymerGrid.C7 * epsHm cA E₀ εV' κ (S ω₀).seqDom.L (((S ω₀).seqDom.L : ℝ) ^ (S ω₀).seqDom.mM) tI (thM F' N Cr (((S ω₀).seqDom.L : ℝ) ^ (S ω₀).seqDom.mM) η) *
        Real.exp (-(23 / 20 * κ * (scaleGrid (S ω₀).seqDom (n + 1)).d X ∅))) := by
  have h1 := fun Fv p x hx O₁ hO₁ hz => HistoryTests.BoundaryChangeStep.densityPot_isPot (𝒱 := 𝒱) hP hle hM hκ hE₁ ht hn hγ hs hC₁₀ hεf hΛ₀ hM6 hΛ hSb (by linarith only [htI]) htout hε₂ Fv p (x₀ := x) hx (𝒪 := O₁) hO₁ hz
    (E₁ := E₀) (ε := outerPotentialConst 𝔫 ((C.L : ℝ) ^ C.eM) (5 / 3 * tI) tout) hE₁ (by unfold outerPotentialConst; exact le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right (by positivity))) le_rfl
  have h1' := fun Fv p x hx O₁ hO₁ hz => HistoryTests.BoundaryChangeStep.densityPot_isPot (𝒱 := 𝒱) hP hle hM hκ hE₁ ht hn hγ hs hC₁₀ hεf hΛ₀ hM6 hΛ hSb (by linarith only [htI]) htout hε₂ Fv p (x₀ := x) hx (𝒪 := O₁) hO₁ hz
    hE₁' hεQ hEε
  have h2 := HistoryTests.BoundaryChangeStep.densityPot_potInvariant (𝒱 := 𝒱) hP hle hM ht hn hγ hs hC₁₀ hεf hΛ₀ rfl
  have h3 := fun hf F p p' => (S ω₀).densityArgs_pending hst hLR Q hQ OD hNt 𝒱 𝒞 O Λ Λ₀ X h hL hRn hΩ lam Ωb (t₀ := t₀) (n' := n') (γ₀ := γ₀) (Yt := Yt) (Ys := Ys) (βd := βd) (θ := θ) (g := 𝒞.g) (φ₁ := φ₁) (φ₂ := φ₂) (c₀ := c₀) (αm := αm) (β := β) (ts := ts) (E := E) (Kb := Kb) (𝒜r := 𝒜r) (Bo := Bo) (δ := δ) (Nb := Nb) (hfree hf) F p p'
  have h4 : ∀ ω Y, WalkFamilies.Meets Λ' Y → coarseSet (S ω₀).seqDom hj Y ⊆ X → ∀ B ∈ SmallFd G (S₀ (S ω₀).seqDom n ((S ω₀).innerSet Λ) Y) (5 / 3 * tI),
      Vb ω Y (B + Ao ω) + Vr ω Y (B + Ao ω) = VVs (Fl ω) (pa ω) (RepArgs.ofBackground (S ω₀).P.hG (aC (S ω₀).seqDom) (D ω).U (hb ω)) Y B := fun ω Y hY hYX B hB => by
    have hm : WalkFamilies.Meets Λ₀ Y := ⟨hY.1, hY.2.mono (Set.inter_subset_inter_right _ ((gset_subset_iff hj).2 hΛ))⟩
    have k := HistoryTests.BoundaryChangeStep.densityPot_ofBackground hst hLR Q hQ OD hNt 𝒱 𝒞 O Λ Λ₀ X h hL hRn hΩ lam Ωb (hD ω) (O' ω) (Λ' := Λ') (Fl := Fl ω) (p := pa ω) (hOa ω) (hgS ω) h3L hR8 hlev (hargs ω) hΛ₀ hYX hεf hin hout (hAout ω) (hiS ▸ hB)
    exact (k.trans (congrArg (fun z => z + _) (ite_eq_left hm))).symm
  refine HasPart.innerPolymer (hG := (S ω₀).P.hG) (hj := hj) (hmw := hmw') (hC := hC) (𝒟 := DDs) (free := free) (pa := pa) (i := Fin.last n) (g := 𝒞.g) (φ₁ := φ₁) (φ₂ := φ₂) (Λ₀ := Λ') (U := fun ω => (D ω).U) (h := hb) (A' := A') S ω₀ A
    (V₀ := VVs) (V₂ := fun ω Y _ B => Vb ω Y (B + Ao ω) + Vr ω Y (B + Ao ω)) (Ysh := Ysh) (R := R) (CA := CA) (D := Dd) (T₂ := T₂)
    hb' hGc hle hδ hδ0 hgS hOa hTS.outer hAd hRX hγr hSb htI hTS.near_read I.CA_ge I.CA_le I.one_lt 𝒞.g_pos I.φ₁_nonneg I.φ₂_nonneg I.θ_nonneg I.θ_le hNb I.outer I.mean I.im h1 hE₁' hε0 h1'
    hM6 hκ hκM hE₁ ?_ hε₁ hε₂' I.const I.η_nonneg I.cond I.thM_le hκ₂ I.epsHm_le hTS.near_mem hTS.near_bonds h2 h3 h₂ hP₂ hl hq hf h4
  unfold outerPotentialConst
  positivity

omit hΛ hiS in
/-- **The outer potentials `v'(X)` of the numbers `P(X)`** with the potentials of a density are a part on the set of the arguments of a step. -/
theorem HasPart.densityOuter {r κ' κ₀ tO : ℝ}
    (hb' : StepBg (S ω₀).P.hG (S ω₀).seqDom Yt Ys βd t₀ n' γ₀ θ Bo δ 𝒞.g φ₁ φ₂ (Fin.last n) Nb DDs Fl pa (fun ω => (D ω).U) hb) (hGc : IsClosed G.mats)
    (hδ : δ (Fin.last n) ≤ 1 / 32) (hδ0 : 0 ≤ δ (Fin.last n)) (hAd : StepAdm Yt Ys βd t₀ n' γ₀ A Ysh R (n + 1)) (hR : 1 ≤ R) (hRX : 32 * C.L ≤ F'.RX + 9) (hγr : 0 ≤ F'.γr)
    (hφ₂ : 0 ≤ φ₂) (hθ : 0 ≤ θ) (htO : (1 + θ) * (φ₂ + 5 * (𝒞.g⁻¹ * δ (Fin.last n))) < tO)
    (hκ' : 0 ≤ κ') (hκ₀ : 2 ^ 9 * (6 * Real.log 2 + 1) ≤ κ₀) (hκM : 2 ^ 17 * (3 * (κ' + 1 + κ₀)) ≤ F'.δI * (C.L : ℝ) ^ C.eM) :
    HasPart G W Rb An (stepSet (S ω₀).P.hG (S ω₀).seqDom (Y := Y₀) W Yt Ys βd t₀ n' γ₀ θ Bo δ 𝒞.g φ₁ φ₂ (Fin.last n) Nb 𝒬 DDs) Fl pa
      (fun ω => (PairOn.ofCurrent (aC (S ω₀).seqDom) (S ω₀).P.hG Y₀ (D ω).U, 1, hb ω)) free
      (fun ω => A.remainderTerm (stepGrid (S ω₀).seqDom hj) (A.outerPotential Λ₀ Λ' (fun Y' => Vb ω Y' (Ao ω)) (fun Y' => Vr ω Y' (Ao ω))
        (fun Y' => A.tailOuterPot ((S ω₀).innerSet Λ) r Y' ⟨(D ω).U, 0, 0, _root_.CoreLean.current (aC (walkSeq (S ω₀).seqDom n mw hmw' hC)) (S ω₀).P.hG (D ω).U⟩ (outerDataAt S ω₀ A A' ω))) (X : Finset (stepGrid (S ω₀).seqDom hj).Idx))
      (∑ Y' ∈ (Cubes.domains A.cubes.num).filter (fun Y' => CubeGrid.activityCentre A.cubes (stepGrid (S ω₀).seqDom hj) Y' = (X : Finset (stepGrid (S ω₀).seqDom hj).Idx)),
        (((E₀ * outerPotentialConst 𝔫 ((C.L : ℝ) ^ C.eM) (5 / 3 * tI) tout + (𝔫.C₁₀ * E₀ * 𝔫.εf * ((R₀.L : ℝ) ^ C.eM) ^ 𝔫.q + ε₂)) * Real.exp (-(4 / 5) * κ * (scaleGrid (S ω₀).seqDom n).d Y' ∅)) +
          A.tailBound r κ' κ₀ tO (A.cubes.linSize Y'))) := by
  have htin : 0 < 5 / 3 * tI := by linarith only [htI]
  have h1 := fun Y' (hY' : Y' ∈ Cubes.domains A.cubes.num) hX' (_ : Disjoint (gset (S ω₀).seqDom n Y') (gset (S ω₀).seqDom (n + 1) Λ')) F p =>
    HistoryTests.BoundaryChangeStep.densityPot_isArgPotential_zero (𝒱 := 𝒱) hP hle hM hκ hE₁ ht hn hγ hs hC₁₀ hεf hΛ₀ hM6 htin htout F p (Cubes.mem_domains.1 hY') hX'
  have h3 := fun hf F p p' => (S ω₀).densityArgs_pending hst hLR Q hQ OD hNt 𝒱 𝒞 O Λ Λ₀ X h hL hRn hΩ lam Ωb (t₀ := t₀) (n' := n') (γ₀ := γ₀) (Yt := Yt) (Ys := Ys) (βd := βd) (θ := θ) (g := 𝒞.g) (φ₁ := φ₁) (φ₂ := φ₂) (c₀ := c₀) (αm := αm) (β := β) (ts := ts) (E := E) (Kb := Kb) (𝒜r := 𝒜r) (Bo := Bo) (δ := δ) (Nb := Nb) (hfree hf) F p p'
  have h4 : ∀ ω, ∀ Y', CubeGrid.activityCentre A.cubes (stepGrid (S ω₀).seqDom hj) Y' = (X : Finset (stepGrid (S ω₀).seqDom hj).Idx) → Cubes.IsConn Y' → Disjoint (gset (S ω₀).seqDom n Y') (gset (S ω₀).seqDom (n + 1) Λ') →
      VVs (Fl ω) (pa ω) (RepArgs.ofBackground (S ω₀).P.hG (aC (S ω₀).seqDom) (D ω).U (hb ω)) Y' 0 = (if WalkFamilies.Meets Λ₀ Y' then Vb ω Y' (Ao ω) else 0) + Vr ω Y' (Ao ω) := fun ω Y' hX' _ _ => by
    have k := HistoryTests.BoundaryChangeStep.densityPot_ofBackground hst hLR Q hQ OD hNt 𝒱 𝒞 O Λ Λ₀ X h hL hRn hΩ lam Ωb (hD ω) (O' ω) (Λ' := Λ') (Fl := Fl ω) (p := pa ω) (hOa ω) (hgS ω) h3L hR8 hlev (hargs ω) hΛ₀
      ((coarseSet_eq_activityCentre hj Y').trans hX').subset hεf hin hout (hAout ω) (zero_mem_smallFd (S ω₀).P.hG htin)
    exact Eq.mp (congrArg (fun B => VVs (Fl ω) (pa ω) (RepArgs.ofBackground (S ω₀).P.hG (aC (S ω₀).seqDom) (D ω).U (hb ω)) Y' 0 = (if WalkFamilies.Meets Λ₀ Y' then Vb ω Y' B else 0) + Vr ω Y' B) (zero_add (Ao ω))) k
  refine HasPart.congr (HasPart.outerPolymer (hG := (S ω₀).P.hG) (hj := hj) (hmw := hmw') (hC := hC) (𝒟 := DDs) (free := free) (pa := pa) (i := Fin.last n) (g := 𝒞.g) (φ₁ := φ₁) (φ₂ := φ₂) (ϑ := (H.ϑ n).toReal) (Λ₀ := Λ₀) (Λ' := Λ')
    (U := fun ω => (D ω).U) (h := hb) (A' := A') S ω₀ A (V₀ := VVs) (bv := fun ω Y' => Vb ω Y' (Ao ω)) (Vv := fun ω Y' => Vr ω Y' (Ao ω)) (Rs := ∅) (tV := 5 / 3 * tI) (Yt := Yt) (Ys := Ys) (βd := βd) (t := t₀) (n' := n') (γ₀ := γ₀) (θ := θ) (Bo := Bo) (δ := δ) (Nb := Nb) (𝒬 := 𝒬) (r := r) (κ := κ') (κ₀ := κ₀) (tO := tO)
    (b₁ := fun Y' => (E₀ * outerPotentialConst 𝔫 ((C.L : ℝ) ^ C.eM) (5 / 3 * tI) tout + (𝔫.C₁₀ * E₀ * 𝔫.εf * ((R₀.L : ℝ) ^ C.eM) ^ 𝔫.q + ε₂)) * Real.exp (-(4 / 5) * κ * (scaleGrid (S ω₀).seqDom n).d Y' ∅))
    hb' hGc hle hδ 𝒞.g_pos hgS rfl hOa hTS.outer hRX hγr hSb htin (fun Y' => by unfold outerPotentialConst; positivity) h1 h4 h3 hκ' hκ₀ hκM
    ((mul_nonneg (by linarith only [hθ]) (add_nonneg hφ₂ (mul_nonneg (by norm_num) (mul_nonneg (inv_nonneg.2 𝒞.g_pos.le) hδ0)))).trans htO.le)
    (fun Y' hY' hX' F p x hF hx => hx.eventually_tailDom hF hle hAd hR hTS.outer 𝒞.g_pos hφ₂ hδ0 hθ (hTS.cube_read Y' hY' hX') htO) hTS.cube_mem) (fun ω => rfl) (Finset.sum_congr (Finset.ext fun Y' => by simp only [Finset.mem_filter]) fun _ _ => rfl).le

end CoreLean.WilsonLoop

end
