module

public import CoreLean.WilsonLoop.Core.DensityStepInner
public import CoreLean.WilsonLoop.Core.StepDetTerms

@[expose] public section

/-!
# The numbers `P(X)` of a family of steps with the potentials of a density

Core (`BALABAN_CORE.tex`), the proof of `thm:step-density`, `eq:new-boundary-term`: the numbers `P(X)` of a family of steps are parts of the new boundary term. The terms of the inner
integral, the determinants, and the outer potentials are formed with the potentials of a density; the terms of the two Jacobians and of the weights enter through their own theorems
(`HasPart.exists_jacobianFactorPolymer`, `HasPart.exists_jacobianPolymer`, `exists_uncutTerms`).

* `HasPart.densityPolymer`: **the numbers `P(X)` with the potentials of a density.**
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
  (hstF : ∀ ω, (S ω).W.IsStepSupport H.cubeTest.hr (S ω₀).P.hG H.cubeTest.a₀v H.cubeTest.a₁v B₃ εBF cloc (Data.afterStep H.cubeTest.hr n hk (S ω).V (S ω).Vn) ε₁ n ν.mc ν.mw ν.RW
    (S ω₀).seqDom.collarDomain) (hLR : C.L = R₀.L) (Q : PairSetting (S ω₀).P.hG (S ω₀).seqDom) (hQ : Q.HasNumbers P₀ ν κ)
  (OD : OldTermData (S ω₀).seqDom n) (hNt : IsLeast {m : ℕ | ((C.L : ℝ) ^ m)⁻¹ ≤ mm} OD.Nt)
  {ρr : RefNumbers} {α₀ α₁ E₀ : ℝ} {𝔫 : FluctNums}
  (𝒱 : LAPots 𝔫 (S ω₀).P.hG R₀ P₀ ν κ mm H.cubeTest.a₀v H.cubeTest.a₁v B₃ εBF cloc C.k n C.eM ρr α₀ α₁ E₀)
  (𝒞 : StepCouplings ρr ((hstF ω₀).toStepGeometry hLR Q hQ OD hNt) α₀ α₁ E₀)
  {𝔫' : FluctNums} {F : WalkNums} {hj : n < (S ω₀).seqDom.k} {hmw' : 𝔫'.mw ≤ (oldSeq (S ω₀).seqDom n).mM} {hC : RetainedBaseCells (oldSeq (S ω₀).seqDom n) 𝔫'.mw}
  {Bv κp c₁₂ C₁₉ a₃ a₅ αb C₁₇ : ℝ}
  (O : StepObjs (S ω₀).P.hG 𝔫'.rM F (S := ((hstF ω₀).toStepGeometry hLR Q hQ OD hNt).S) hj hmw' hC ((hstF ω₀).toStepGeometry hLR Q hQ OD hNt).ΩD
    ((hstF ω₀).toStepGeometry hLR Q hQ OD hNt).Q ((hstF ω₀).toStepGeometry hLR Q hQ OD hNt).D.U 𝔫'.γ Bv κp c₁₂ C₁₉ a₃ a₅ αb C₁₇)
  {Λ : Finset (C.r (n + 1) hk).Idx} {Λ₀ Λ' : Finset (scaleGrid (S ω₀).seqDom (n + 1)).Idx} (X : Finset (C.pi (n + 1) hk).Idx)
  (h : t.IsDensityTerm c Dc Sp) (hL : 15 ≤ C.L) (hRn : 11 ≤ C.R (n + 1))
  (hΩ : DistGE (8 * (C.M * C.R (n + 1) * C.L ^ (n + 1))) ((t.label.step σ (S ω₀).hLR).toDomainSeq.Ω (n + 1)) (t.label.Z n))
  (lam : FinerIdx (S := (S ω₀).seqDom) (Nat.le_of_succ_le hj) ⊕ {r // r ∈ t.label.relics} → ℝ) (Ωb : ℕ → Finset (Site (SequenceAverages.N0 (S ω₀).seqDom)))
  [Fact ((S ω₀).seqDom.IsWide (S ω₀).seqDom.collarDomain)] (A : ActStep (S ω₀).P.hG 𝔫'.rM 𝔫'.F hj hmw' hC (S ω₀).seqDom.collarDomain 𝔫'.γ 𝔫'.CD)
  {pa : Ωs → t.Pending} {Fl : Ωs → ScaleForms N (SequenceAverages.N0 (S ω₀).seqDom)} {hb : Ωs → Fin (n + 1) → Form1 N (SequenceAverages.N0 (S ω₀).seqDom)}
  {A' : ∀ ω, σ.outerBonds Λ → LieSpace (S ω).P.hG}
  {D : Ωs → StepData (S ω₀).P.hG (S ω₀).seqDom H.cubeTest.a₀v H.cubeTest.a₁v B₃ εBF ((hstF ω₀).toStepGeometry hLR Q hQ OD hNt).W} (hD : ∀ ω, B₃ * (D ω).ε₁ ≤ cloc) {γ' Bv' κp' c₁₂' C₁₉' αb' C₁₇' : ℝ}
  (O' : ∀ ω, StepObjs (S ω₀).P.hG 𝔫'.rM F (S := ((hstF ω₀).toStepGeometry hLR Q hQ OD hNt).S) hj hmw' hC ((hstF ω₀).toStepGeometry hLR Q hQ OD hNt).ΩD
      ((hstF ω₀).toStepGeometry hLR Q hQ OD hNt).Q (D ω).U γ' Bv' κp' c₁₂' C₁₉' a₃ a₅ αb' C₁₇')
  {Yt Ys : Set (Tor (ellT (S ω₀).seqDom.L (S ω₀).seqDom.mT))} {βd θ φ₁ φ₂ c₀ αm β ts E t₀ n' γ₀ tI tout ε₂ tin : ℝ} {Kb : ℕ → ℝ} {𝒜r : Set (RepArgs N (SequenceAverages.N0 (S ω₀).seqDom) (n + 1))} {Bo Rb : Fin (n + 1) → Set (Fin 4 × Site (SequenceAverages.N0 (S ω₀).seqDom))}
  {δ : Fin (n + 1) → ℝ} {Nb : Set (Fin 4 × Site (SequenceAverages.N0 (S ω₀).seqDom))} {Y₀ W : Finset (Site (SequenceAverages.N0 (S ω₀).seqDom))} {An : Finset (Site (SequenceAverages.N0 (S ω₀).seqDom))}
  {𝒬 : Set (PairOn N Y₀)} {rr R : ℝ} {m : ℕ} {hg' : C.eM + n ≤ C.mT + C.k} {Ysh : Set (Tor (ellT (S ω₀).seqDom.L (S ω₀).seqDom.mT))}
  (hTS : (S ω₀).TermSets A Λ rr m hg' X Y₀ W Ysh Yt Ys (Bo (Fin.last n)) (Rb (Fin.last n)))

set_option quotPrecheck false in
set_option hygiene false in
local notation "DDs" => boundedArgs (S ω₀).P.hG (S ω₀).seqDom Yt Ys βd t₀ n' γ₀ θ Bo δ 𝒞.g φ₁ φ₂ (Fin.last n) Nb ((S ω₀).oldTermsDomain (hj := hj) (S ω₀).P.hG h hL hRn hΩ lam Ωb X c₀ αm β ts E Kb 𝒜r)
set_option quotPrecheck false in
set_option hygiene false in
local notation "VVs" => (S ω₀).densityPot (hstF ω₀) hLR Q hQ OD hNt 𝒱 𝒞 O Λ Λ₀ X h hL hRn hΩ lam Ωb
set_option quotPrecheck false in
set_option hygiene false in
local notation "Ao" => fun ω => WalkFamilies.ActStep.formOf (S := (S ω₀).seqDom) (S ω₀).size_eq (σ.outerBonds Λ) ((S ω).outerField Λ (A' ω))
set_option quotPrecheck false in
set_option hygiene false in
local notation "Vr" => fun ω => (S ω₀).densityRest (hstF ω₀) hLR Q hQ OD hNt 𝒞 h hL hRn hΩ lam Ωb (O' ω) (Fl ω) (pa ω) (hb ω)
set_option quotPrecheck false in
set_option hygiene false in
local notation "Vb" => fun ω => bgPotential 𝒱 (((hstF ω₀).toStepGeometry hLR Q hQ OD hNt).withBg (D ω) (hD ω)) (𝒞.withBg (D ω) (hD ω))

variable (hP : StepParts 𝔫 𝒞 O Λ₀ (fun Y => coarseSet (S ω₀).seqDom hj Y ⊆ (X : Finset (stepGrid (S ω₀).seqDom hj).Idx))
    (fun Fl Y x => x.cutOuterFd (S ω₀).P.hG hmw' hC 𝒞.g (H.ϑ n).toReal {b | b ∈ (S ω₀).castBonds (S ω₀).boundaryBonds} ((S ω₀).castBonds ↑(C.fluctTestBonds hk σ.region))
      (bondsOf (S := (S ω₀).seqDom) (S ω₀).size_eq (σ.outerBonds Λ)) (S₀ (S ω₀).seqDom n (bStarO (S ω₀).seqDom n) Y) (Fin.last n) Fl)
    (t.action.rIdx t.label (t.label.step σ (S ω₀).hLR).toDomainSeq (Nat.le_of_succ_le hj)) (fun i => (t.action.rFam (t.label.step σ (S ω₀).hLR).toDomainSeq (Nat.le_of_succ_le hj) i).onPairs i.2) h.rIdx_reads
    (fun x => nearWeight ((t.label.step σ (S ω₀).hLR).toDomainSeq.Ω 1) (couplingWeight Dc.coupling t.action.cutoff n) (x.cast (t.label.step σ (S ω₀).hLR).toDomainSeq.size_eq_N0.symm))
    (TermAction.bdSet t.label (t.label.step σ (S ω₀).hLR).toDomainSeq (Nat.le_of_succ_le hj)) ((S ω₀).oldBoundaryTerm (hj := hj) (S ω₀).P.hG h hL hRn hΩ lam Ωb) ((S ω₀).innerSet Λ) Y₀ (Y₀ ∩ W) Rb An DDs t₀ n' γ₀ (5 / 3 * tI) tout ε₂)
  (hle : G.carrier ≤ G.complexified) (hM : 1 ≤ C.eM) (hM6 : 6 ≤ (C.L : ℝ) ^ C.eM) (hκ : 1 ≤ κ) (hE₁ : 1 ≤ E₀) (ht : 0 < t₀) (hn : 0 < n') (hγ : 0 < γ₀) (hs : t₀ + n' + γ₀ ≤ 𝔫.cly)
  (hC₁₀ : 0 < 𝔫.C₁₀) (hεf : 0 < 𝔫.εf) (hΛ₀ : gset (S ω₀).seqDom (n + 1) Λ₀ = ((hstF ω₀).toStepGeometry hLR Q hQ OD hNt).Λ) (hΛ : Λ' ⊆ Λ₀) (hSb : (S ω₀).innerSet Λ ⊆ bStarO (S ω₀).seqDom n)
  (htI : 0 < tI) (htout : 0 < tout) (hε₂ : 0 ≤ ε₂) {free : Prop} (hfree : free → (t.label.step σ (S ω₀).hLR).bdRelics (Fin.last n) X = ∅)
  (hOa : ∀ ω, (S ω).OuterArgs Λ hmw' hC (Fin.last n) (Fl ω) (hb ω) (A' ω)) (hgS : ∀ ω, (S ω).g = 𝒞.g)
  (h3L : 3 * C.L ≤ C.L ^ 𝔫'.mw) (hR8 : 8 ≤ (S ω₀).seqDom.R) (hlev : ∀ l, 4 * hS (S ω₀).seqDom + 4 ≤ nn (hS (S ω₀).seqDom) (S ω₀).seqDom.mT (S ω₀).seqDom.k l)
  (hargs : ∀ ω, BgArgs OD 𝒞.T (D ω).U) (hin : 𝒞.g * (5 / 3 * tI) ≤ 𝔫.εf) (hout : 𝒞.g * tout ≤ 𝔫.εf)
  (hiS : (S ω₀).innerSet Λ = innerBonds ((hstF ω₀).toStepGeometry hLR Q hQ OD hNt) Λ')
  (hAout : ∀ ω, Ao ω ∈ SmallFd G (bStarO (S ω₀).seqDom n \ innerBonds ((hstF ω₀).toStepGeometry hLR Q hQ OD hNt) Λ') tout)

set_option quotPrecheck false in
set_option hygiene false in
local notation "SS" => stepSet (S ω₀).P.hG (S ω₀).seqDom (Y := Y₀) W Yt Ys βd t₀ n' γ₀ θ Bo δ 𝒞.g φ₁ φ₂ (Fin.last n) Nb 𝒬 DDs

include hTS hP hle hM hM6 hκ hE₁ ht hn hγ hs hC₁₀ hεf hΛ₀ hΛ hSb htout hε₂ hfree hOa hgS h3L hR8 hlev hargs hin hout hiS hAout in
/-- **The numbers `P(X)` of a family of steps with the potentials of a density** (Core, `eq:new-boundary-term`) are a part on the set of the arguments of a step. The backgrounds `D ω` are
those of the steps, and the operator `A` is that of the steps on the inner region. -/
theorem HasPart.densityPolymer {T₂ η cA CA Cr εV' Dd E₁ εQ κ' κ₀ : ℝ}
    (hb' : StepBg (S ω₀).P.hG (S ω₀).seqDom Yt Ys βd t₀ n' γ₀ θ Bo δ 𝒞.g φ₁ φ₂ (Fin.last n) Nb DDs Fl pa (fun ω => (D ω).U) hb) (hGc : IsClosed G.mats)
    (hδ : δ (Fin.last n) ≤ 1 / 32) (hδ0 : 0 ≤ δ (Fin.last n)) (hAd : StepAdm Yt Ys βd t₀ n' γ₀ A Ysh R (n + 1)) (hRX : 32 * C.L ≤ 𝔫'.F.RX + 9) (hγr : 0 ≤ 𝔫'.F.γr)
    (I : InnerNums 𝔫'.F (S ω₀).seqDom (walkSeq (S ω₀).seqDom n 𝔫'.mw hmw' hC) N (Module.finrank ℝ (HS (S ω₀).P.hG)) 𝔫'.CD cA CA Cr κ E₀ θ φ₁ φ₂ (𝒞.g⁻¹ * δ (Fin.last n)) Dd tI T₂ η R εV')
    (hNb : ∀ b₀ ∈ bdsIn ((S ω₀).innerSet Λ) (X : Finset (stepGrid (S ω₀).seqDom hj).Idx), ∀ c : LBond (walkSeq (S ω₀).seqDom n 𝔫'.mw hmw' hC), key (S ω₀).seqDom n b₀ = c.1 →
      ∀ b ∈ bondsOf (S := (S ω₀).seqDom) (S ω₀).size_eq (σ.outerBonds Λ), ∀ c' : LBond (walkSeq (S ω₀).seqDom n 𝔫'.mw hmw' hC), key (S ω₀).seqDom n b = c'.1 →
        (walkSeq (S ω₀).seqDom n 𝔫'.mw hmw' hC).dF (WalkFamilies.cm c) (WalkFamilies.cm c') < Dd → fineRec hmw' hC b ∈ Nb)
    (hκM : 2 ^ 17 * (3 * (4 / 5 * κ + 1)) ≤ 𝔫'.F.δI * (C.L : ℝ) ^ C.eM) (hκ₂ : 10 * PolymerGrid.kappa2 ≤ κ)
    -- the constants of the potentials and of the shifted data
    (hE₁' : 1 ≤ E₁) (hεQ : 𝔫.C₁₀ * 𝔫.εf * ((C.L : ℝ) ^ C.eM) ^ 𝔫.q ≤ εQ) (hEε : E₀ * outerPotentialConst 𝔫 ((C.L : ℝ) ^ C.eM) (5 / 3 * tI) tout ≤ E₁ * εQ)
    (hε0 : 0 ≤ εQ + (𝔫.C₁₀ * E₀ * 𝔫.εf * ((R₀.L : ℝ) ^ C.eM) ^ 𝔫.q + ε₂) / E₁)
    (hε₁ : εQ + (𝔫.C₁₀ * E₀ * 𝔫.εf * ((R₀.L : ℝ) ^ C.eM) ^ 𝔫.q + ε₂) / E₁ + 𝔫'.F.tailEps (walkSeq (S ω₀).seqDom n 𝔫'.mw hmw' hC) 𝔫'.CD ((C.L : ℝ) ^ C.eM) κ rr tI T₂ ≤ εV')
    (hε₂' : (E₁ + 32 * ((C.L : ℝ) ^ C.eM) ^ (8 : ℕ) * tI ^ 2) *
      (εQ + (𝔫.C₁₀ * E₀ * 𝔫.εf * ((R₀.L : ℝ) ^ C.eM) ^ 𝔫.q + ε₂) / E₁ + 𝔫'.F.tailEps (walkSeq (S ω₀).seqDom n 𝔫'.mw hmw' hC) 𝔫'.CD ((C.L : ℝ) ^ C.eM) κ rr tI T₂) ≤ E₀ * εV')
    -- the inner systems of the backgrounds
    {Pr : Type*} [NormedAddCommGroup Pr] [NormedSpace ℂ Pr] {𝓛 : Ωs → Set Pr} {T₂' η' : ℝ} {w₂ : Ωs → Pr → QuadCoord (S ω₀).P.hG (S := (walkSeq (S ω₀).seqDom n 𝔫'.mw hmw' hC))}
    {f₂ : Ωs → Pr → LBond (walkSeq (S ω₀).seqDom n 𝔫'.mw hmw' hC) → Matrix (Fin N) (Fin N) ℂ}
    (h₂ : ∀ ω, A.IsInnerSystem ((S ω₀).innerSet Λ) rr Finset.univ (𝓛 ω) CA tI T₂' η' (D ω).U (w₂ ω) (f₂ ω))
    (hP₂ : ∀ ω, IsPot G Λ' ((S ω₀).innerSet Λ) (𝓛 ω) κ E₀ ((outerPotentialConst 𝔫 ((C.L : ℝ) ^ C.eM) (5 / 3 * tI) tout + (𝔫.C₁₀ * E₀ * 𝔫.εf * ((R₀.L : ℝ) ^ C.eM) ^ 𝔫.q + ε₂) / E₀) + 𝔫'.F.tailEps (walkSeq (S ω₀).seqDom n 𝔫'.mw hmw' hC) 𝔫'.CD (((S ω₀).seqDom.L : ℝ) ^ (S ω₀).seqDom.mM) κ rr tI T₂) (5 / 3 * tI)
      (A.innerV ((S ω₀).innerSet Λ) rr Finset.univ (D ω).U (w₂ ω) (f₂ ω) (fun Y _ B => Vb ω Y (B + Ao ω) + Vr ω Y (B + Ao ω)))) {l : Ωs → Pr} (hl : ∀ ω, l ω ∈ 𝓛 ω)
    (hq : ∀ ω, @WalkFamilies.pt N G (S ω₀).P.hG (walkSeq (S ω₀).seqDom n 𝔫'.mw hmw' hC) (D ω).U (w₂ ω (l ω)) = ⟨(D ω).U, 0, 0, _root_.CoreLean.current (aC (walkSeq (S ω₀).seqDom n 𝔫'.mw hmw' hC)) (S ω₀).P.hG (D ω).U⟩)
    (hf : ∀ ω, f₂ ω (l ω) = A.dataOf (S ω₀).size_eq (S ω₀).unitBonds (extendFluct (S ω₀).P.hG (σ.outerBonds_subset_stepUnitBonds Λ) ((S ω).outerField Λ (A' ω))))
    -- the tail
    (hR : 1 ≤ R) (hκ' : 0 ≤ κ') (hκ₀ : 2 ^ 9 * (6 * Real.log 2 + 1) ≤ κ₀) (hκM' : 2 ^ 17 * (3 * (κ' + 1 + κ₀)) ≤ 𝔫'.F.δI * (C.L : ℝ) ^ C.eM)
    -- the steps on the inner region
    (hinΛ : IsInner (S ω₀).seqDom n (gset (S ω₀).seqDom (n + 1) Λ'))
    {𝒞' : ∀ ω, StepCouplings ρr (((hstF ω).toStepGeometry hLR Q hQ OD hNt).onRegion (gset (S ω₀).seqDom (n + 1) Λ') hinΛ) α₀ α₁ E₀}
    (Xf : ∀ ω, FluctStep 𝔫' (((hstF ω).toStepGeometry hLR Q hQ OD hNt).onRegion (gset (S ω₀).seqDom (n + 1) Λ') hinΛ) (𝒞' ω)) {Br : ℝ} (hBr : 1 ≤ Br)
    (hA : (Xf ω₀).A = A) (hU : (fun ω => ((hstF ω).toStepGeometry hLR Q hQ OD hNt).D.U) = fun ω => (D ω).U) (hX : Cubes.IsConn X)
    -- the terms of the Jacobians and of the weights
    {b₃ b₅ b₆ b₇ : ℝ} {vR vW : Ωs → Finset A.cubes.Idx → ℂ}
    (h₃ : HasPart G W Rb An SS Fl pa (fun ω => (PairOn.ofCurrent (aC (S ω₀).seqDom) (S ω₀).P.hG Y₀ (D ω).U, 1, hb ω)) free (fun ω => ((S ω).jacobianFactorPolymer X : ℂ)) b₃)
    (h₅ : HasPart G W Rb An SS Fl pa (fun ω => (PairOn.ofCurrent (aC (S ω₀).seqDom) (S ω₀).P.hG Y₀ (D ω).U, 1, hb ω)) free (fun ω => A.remainderTerm (stepGrid (S ω₀).seqDom hj) (vR ω) X) b₅)
    (h₆ : HasPart G W Rb An SS Fl pa (fun ω => (PairOn.ofCurrent (aC (S ω₀).seqDom) (S ω₀).P.hG Y₀ (D ω).U, 1, hb ω)) free (fun ω => A.remainderTerm (stepGrid (S ω₀).seqDom hj) (vW ω) X) b₆)
    (h₇ : HasPart G W Rb An SS Fl pa (fun ω => (PairOn.ofCurrent (aC (S ω₀).seqDom) (S ω₀).P.hG Y₀ (D ω).U, 1, hb ω)) free (fun ω => ((S ω).jacobianPolymer Λ (A' ω) X : ℂ)) b₇) :
    HasPart G W Rb An SS Fl pa (fun ω => (PairOn.ofCurrent (aC (S ω₀).seqDom) (S ω₀).P.hG Y₀ (D ω).U, 1, hb ω)) free (fun ω => (S ω).stepPolymer Λ A (fun X => A.innerE ((S ω).innerSet Λ) rr Finset.univ (D ω).U (w₂ ω) (f₂ ω) htI (hP₂ ω) (l ω) (X : Finset (stepGrid (S ω₀).seqDom hj).Idx))
        (fun X => (Xf ω).detPolymer hBr X) Λ₀ Λ' (fun Y' => Vb ω Y' (Ao ω)) (fun Y' => Vr ω Y' (Ao ω))
        (fun Y' => A.tailOuterPot ((S ω₀).innerSet Λ) rr Y' ⟨(D ω).U, 0, 0, _root_.CoreLean.current (aC (walkSeq (S ω₀).seqDom n 𝔫'.mw hmw' hC)) (S ω₀).P.hG (D ω).U⟩ (outerDataAt S ω₀ A A' ω))
        (vR ω) (vW ω) (A' ω) X)
      (2 ^ 11 * PolymerGrid.C7 * epsHm cA E₀ εV' κ (S ω₀).seqDom.L (((S ω₀).seqDom.L : ℝ) ^ (S ω₀).seqDom.mM) tI (thM 𝔫'.F N Cr (((S ω₀).seqDom.L : ℝ) ^ (S ω₀).seqDom.mM) η) *
          Real.exp (-(23 / 20 * κ * (scaleGrid (S ω₀).seqDom (n + 1)).d X ∅)) +
        ((Xf ω₀).det Br hBr).Cdet (S ω₀).P.hG * Real.exp (-(((Xf ω₀).det Br hBr).κ₁ - 2) * linearSize (S ω₀).seqDom (n + 1) (gset (S ω₀).seqDom (n + 1) X)) + b₃ +
        (∑ Y' ∈ (Cubes.domains A.cubes.num).filter (fun Y' => CubeGrid.activityCentre A.cubes (stepGrid (S ω₀).seqDom hj) Y' = (X : Finset (stepGrid (S ω₀).seqDom hj).Idx)),
          (((E₀ * outerPotentialConst 𝔫 ((C.L : ℝ) ^ C.eM) (5 / 3 * tI) tout + (𝔫.C₁₀ * E₀ * 𝔫.εf * ((R₀.L : ℝ) ^ C.eM) ^ 𝔫.q + ε₂)) * Real.exp (-(4 / 5) * κ * (scaleGrid (S ω₀).seqDom n).d Y' ∅)) +
            A.tailBound rr κ' κ₀ T₂ (A.cubes.linSize Y'))) + b₅ + b₆ + b₇) := by
  have h₁ := HasPart.densityInner (𝒬 := 𝒬) S ω₀ (hstF ω₀) hLR Q hQ OD hNt 𝒱 𝒞 O X h hL hRn hΩ lam Ωb A hD O' hTS hP hle hM hM6 hκ hE₁ ht hn hγ hs hC₁₀ hεf hΛ₀ hΛ hSb htI htout hε₂ hfree
    hOa hgS h3L hR8 hlev hargs hin hout hiS hAout hb' hGc hδ hδ0 hAd hRX hγr I hNb hκM hκ₂ hE₁' hεQ hEε hε0 hε₁ hε₂' h₂ hP₂ hl hq hf
  have h₄ := HasPart.densityOuter (𝒬 := 𝒬) S ω₀ (hstF ω₀) hLR Q hQ OD hNt 𝒱 𝒞 O (Λ' := Λ') X h hL hRn hΩ lam Ωb A hD O' hTS hP hle hM hM6 hκ hE₁ ht hn hγ hs hC₁₀ hεf hΛ₀ hSb htI htout hε₂ hfree
    hOa hgS h3L hR8 hlev hargs hin hout hAout (r := rr) hb' hGc hδ hδ0 hAd hR hRX hγr I.φ₂_nonneg I.θ_nonneg I.outer hκ' hκ₀ hκM'
  subst hA
  have k := HasPart.detTerm S ω₀ hstF hLR Q hQ OD hNt hinΛ Xf hBr hTS (hU ▸ hb') hGc hle hδ hR hAd hX (An := An) (𝒬 := 𝒬) (free := free)
  exact HasPart.familyPolymer (ΩD := (S ω₀).seqDom.collarDomain) S ω₀ (Xf ω₀).A h₁ (Eq.mp (congrArg (fun U : Ωs → Config N (SequenceAverages.N0 (S ω₀).seqDom) => HasPart G W Rb An SS Fl pa
    (fun ω => (PairOn.ofCurrent (aC (S ω₀).seqDom) (S ω₀).P.hG Y₀ (U ω), 1, hb ω)) free (fun ω => (Xf ω).detPolymer hBr X) _) hU) k) h₃ h₄ h₅ h₆ h₇

end CoreLean.WilsonLoop

end
