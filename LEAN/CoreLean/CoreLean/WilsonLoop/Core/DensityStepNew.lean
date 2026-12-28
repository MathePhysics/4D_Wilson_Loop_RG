module

public import CoreLean.WilsonLoop.Core.DensityStepTerms
public import CoreLean.WilsonLoop.Core.StepNewFamily
public import CoreLean.WilsonLoop.Core.DensityStepBackgrounds
public import CoreLean.WilsonLoop.Core.StepBoundarySum

@[expose] public section

/-!
# The new boundary family of a density for one step

Core (`BALABAN_CORE.tex`), `thm:step-density`: the numbers `P(X)` of the steps with the fields of a density form a boundary family with every clause of a density at the last scale. The constant
`B₀` of the family is at least `E₀^{new} + 6β + 2⁹M⁴E₀' + ϱ + β_C`: the new regular terms, the small terms, the subtracted regular terms, the subtracted `𝐑`-terms, and the collected terms.

* `exists_densityFamily`: **the new boundary family from the potentials of the step.**
-/

universe u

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
  {Ωs : Type u} (S : Ωs → H.BoundaryChangeStep eM₁ R₂ σ) (ω₀ : Ωs)
  {R₀ : SeqDom} {P₀ : DerivedConstants (S ω₀).P.hG R₀.L} {ν : SettingNumbers} {κ mm B₃ εBF cloc ε₁ : ℝ}
  (hstF : ∀ ω, (S ω).W.IsStepSupport H.cubeTest.hr (S ω₀).P.hG H.cubeTest.a₀v H.cubeTest.a₁v B₃ εBF cloc (Data.afterStep H.cubeTest.hr n hk (S ω).V (S ω).Vn) ε₁ n ν.mc ν.mw ν.RW
    (S ω₀).seqDom.collarDomain) (hLR : C.L = R₀.L) (Q : PairSetting (S ω₀).P.hG (S ω₀).seqDom) (hQ : Q.HasNumbers P₀ ν κ)
  (OD : OldTermData (S ω₀).seqDom n) (hNt : IsLeast {m : ℕ | ((C.L : ℝ) ^ m)⁻¹ ≤ mm} OD.Nt)
  {ρr : RefNumbers} {α₀ α₁ E₀ εf εf' : ℝ} {𝔫 : FluctNums}
  (𝒱 : LAPots (𝔫.withThreshold εf) (S ω₀).P.hG R₀ P₀ ν κ mm H.cubeTest.a₀v H.cubeTest.a₁v B₃ εBF cloc C.k n C.eM ρr α₀ α₁ E₀)
  (𝒞 : StepCouplings ρr ((hstF ω₀).toStepGeometry hLR Q hQ OD hNt) α₀ α₁ E₀)
  {F : WalkNums} {hj : n < (S ω₀).seqDom.k} {hmw' : 𝔫.mw ≤ (oldSeq (S ω₀).seqDom n).mM} {hC : RetainedBaseCells (oldSeq (S ω₀).seqDom n) 𝔫.mw}
  {Bv κp c₁₂ C₁₉ a₃ a₅ αb C₁₇ : ℝ}
  (O : StepObjs (S ω₀).P.hG 𝔫.rM F (S := ((hstF ω₀).toStepGeometry hLR Q hQ OD hNt).S) hj hmw' hC ((hstF ω₀).toStepGeometry hLR Q hQ OD hNt).ΩD
    ((hstF ω₀).toStepGeometry hLR Q hQ OD hNt).Q ((hstF ω₀).toStepGeometry hLR Q hQ OD hNt).D.U 𝔫.γ Bv κp c₁₂ C₁₉ a₃ a₅ αb C₁₇)
  {Λ : Finset (C.r (n + 1) hk).Idx} {Λ₀ Λ' : Finset (scaleGrid (S ω₀).seqDom (n + 1)).Idx}
  (h : t.IsDensityTerm c Dc Sp) (hL : 15 ≤ C.L) (hRn : 11 ≤ C.R (n + 1))
  (hΩ : DistGE (8 * (C.M * C.R (n + 1) * C.L ^ (n + 1))) ((t.label.step σ (S ω₀).hLR).toDomainSeq.Ω (n + 1)) (t.label.Z n))
  (lam : FinerIdx (S := (S ω₀).seqDom) (Nat.le_of_succ_le hj) ⊕ {r // r ∈ t.label.relics} → ℝ) (Ωb : ℕ → Finset (Site (SequenceAverages.N0 (S ω₀).seqDom)))
  [Fact ((S ω₀).seqDom.IsWide (S ω₀).seqDom.collarDomain)] (A : ActStep (S ω₀).P.hG 𝔫.rM 𝔫.F hj hmw' hC (S ω₀).seqDom.collarDomain 𝔫.γ 𝔫.CD)
  {pa : Ωs → t.Pending} {Ff Ho : Ωs → ScaleForms N C.size} {Ub : Ωs → Config N C.size}
  {A' : ∀ ω, σ.outerBonds Λ → LieSpace (S ω).P.hG}
  {D : Ωs → StepData (S ω₀).P.hG (S ω₀).seqDom H.cubeTest.a₀v H.cubeTest.a₁v B₃ εBF ((hstF ω₀).toStepGeometry hLR Q hQ OD hNt).W} (hD : ∀ ω, B₃ * (D ω).ε₁ ≤ cloc) {γ' Bv' κp' c₁₂' C₁₉' αb' C₁₇' : ℝ}
  (O' : ∀ ω, StepObjs (S ω₀).P.hG 𝔫.rM F (S := ((hstF ω₀).toStepGeometry hLR Q hQ OD hNt).S) hj hmw' hC ((hstF ω₀).toStepGeometry hLR Q hQ OD hNt).ΩD
      ((hstF ω₀).toStepGeometry hLR Q hQ OD hNt).Q (D ω).U γ' Bv' κp' c₁₂' C₁₉' a₃ a₅ αb' C₁₇')
  {θ θr K₁ K₂ c₀ αm βF ts Ef t₀ ν₁ γr₀ ε E y τ : ℝ} {Kb : ℕ → ℝ} {𝒜r : Finset (C.pi (n + 1) hk).Idx → Set (RepArgs N (SequenceAverages.N0 (S ω₀).seqDom) (n + 1))} {rr R : ℝ}
  {R₁ : ℕ} [NeZero R₁] {D₀ : DomainSeq C.toScales C.eM C.eM_le_mT R₁} {Q₀ : PairSetting (S ω₀).P.hG D₀.toSeqDom}

set_option quotPrecheck false in
set_option hygiene false in
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ
set_option quotPrecheck false in
set_option hygiene false in
local notation "ℓn" => t.label.step σ (S ω₀).hLR
set_option quotPrecheck false in
set_option hygiene false in
local notation "eN" => (t.label.step σ (S ω₀).hLR).toDomainSeq.size_eq_N0
set_option quotPrecheck false in
set_option hygiene false in
local notation "ρc" => BoundaryRadii.mk c.rotationRadius 1 c.boundaryFieldRadius
set_option quotPrecheck false in
set_option hygiene false in
local notation "Sbn" => (t.formation.step hk σ (S ω₀).hLR).boundaryBonds
set_option quotPrecheck false in
set_option hygiene false in
local notation "adn" => fun X => (ℓn).anchorRotations N (n + 1) ((C.pi (n + 1) hk).unionSites (enlargeIter 0 X)) fun m => 1 * (C.anchorConst * c.collection.ρ₂ m) * 2⁻¹ ^ (n + 1 - m)

set_option quotPrecheck false in
set_option hygiene false in
local notation "BBn" => (ℓn).partsFamily G (Fin.last n) ρc Sbn (C.R (n + 1) / 8 + 1) (fun m => 1 * (C.anchorConst * c.collection.ρ₂ m) * 2⁻¹ ^ (n + 1 - m)) Dat val
set_option quotPrecheck false in
set_option hygiene false in
local notation "hbd" => fun ω (i : Fin (n + 1)) => Ho ω (i + 1)
set_option quotPrecheck false in
set_option hygiene false in
local notation "AN" => (((ℓn).bdRelics (Fin.last n) X).biUnion C.relicAnchors |>.image (Site.cast eN))
set_option quotPrecheck false in
set_option hygiene false in
local notation "OD₀" => fun X => (S ω₀).oldTermsDomain (hj := hj) (S ω₀).P.hG h hL hRn hΩ lam Ωb X c₀ αm βF ts Ef Kb (𝒜r X)
set_option quotPrecheck false in
set_option hygiene false in
local notation "DDs" => boundedArgs (S ω₀).P.hG (S ω₀).seqDom ((S ω₀).fieldZone (C.R (n + 1) / 8 + 1) X) ((S ω₀).formZone (C.R (n + 1) / 8 + 1) X) Q₀.βd t₀ (2 * ν₁ + ε) (γr₀ + ε) θ ((S ω₀).outerRecs Λ hmw' hC) (fun l : Fin (n + 1) => 2 * c.boundaryFieldRadius (l + 1)) 𝒞.g (K₁ * E) (K₂ * E) (Fin.last n) ((S ω₀).nearRecs Λ hmw' hC) ((S ω₀).oldTermsDomain (hj := hj) (S ω₀).P.hG h hL hRn hΩ lam Ωb X c₀ αm βF ts Ef Kb (𝒜r X))
set_option quotPrecheck false in
set_option hygiene false in
local notation "VVs" => (S ω₀).densityPot (hstF ω₀) hLR Q hQ OD hNt 𝒱 𝒞 O Λ Λ₀ X h hL hRn hΩ lam Ωb
set_option quotPrecheck false in
set_option hygiene false in
local notation "Ao" => fun ω => WalkFamilies.ActStep.formOf (S := (S ω₀).seqDom) (S ω₀).size_eq (σ.outerBonds Λ) ((S ω).outerField Λ (A' ω))
set_option quotPrecheck false in
set_option hygiene false in
local notation "Vr" => fun ω => (S ω₀).densityRest (hstF ω₀) hLR Q hQ OD hNt 𝒞 h hL hRn hΩ lam Ωb (O' ω) (fun l => Form1.cast eN (cutForms (n + 1) (Ff ω) l)) (pa ω) (fun (i : Fin (n + 1)) => Form1.cast eN (Ho ω (i + 1)))
set_option quotPrecheck false in
set_option hygiene false in
local notation "Vb" => fun ω => bgPotential 𝒱 (((hstF ω₀).toStepGeometry hLR Q hQ OD hNt).withBg (D ω) (hD ω)) (𝒞.withBg (D ω) (hD ω))
set_option quotPrecheck false in
set_option hygiene false in
local notation "SS" => stepSet (S ω₀).P.hG (S ω₀).seqDom (Y := ((S ω₀).termSites (C.R (n + 1) / 8 + 1) X)) (S ω₀).labelSites ((S ω₀).fieldZone (C.R (n + 1) / 8 + 1) X) ((S ω₀).formZone (C.R (n + 1) / 8 + 1) X) Q₀.βd t₀ (2 * ν₁ + ε) (γr₀ + ε) θ ((S ω₀).outerRecs Λ hmw' hC) (fun l : Fin (n + 1) => 2 * c.boundaryFieldRadius (l + 1)) 𝒞.g (K₁ * E) (K₂ * E) (Fin.last n) ((S ω₀).nearRecs Λ hmw' hC) univ DDs

variable (hP : ∀ X ∈ (ℓn).boundaryDomains (Fin.last n), StepParts (𝔫.withThreshold εf) 𝒞 O Λ₀ (fun Y => coarseSet (S ω₀).seqDom hj Y ⊆ (X : Finset (stepGrid (S ω₀).seqDom hj).Idx))
    (fun Fl Y x => x.cutOuterFd (S ω₀).P.hG hmw' hC 𝒞.g (H.ϑ n).toReal {b | b ∈ (S ω₀).castBonds (S ω₀).boundaryBonds} ((S ω₀).castBonds ↑(C.fluctTestBonds hk σ.region))
      (bondsOf (S := (S ω₀).seqDom) (S ω₀).size_eq (σ.outerBonds Λ)) (S₀ (S ω₀).seqDom n (bStarO (S ω₀).seqDom n) Y) (Fin.last n) Fl)
    (t.action.rIdx t.label (t.label.step σ (S ω₀).hLR).toDomainSeq (Nat.le_of_succ_le hj)) (fun i => (t.action.rFam (t.label.step σ (S ω₀).hLR).toDomainSeq (Nat.le_of_succ_le hj) i).onPairs i.2) h.rIdx_reads
    (fun x => nearWeight ((t.label.step σ (S ω₀).hLR).toDomainSeq.Ω 1) (couplingWeight Dc.coupling t.action.cutoff n) (x.cast (t.label.step σ (S ω₀).hLR).toDomainSeq.size_eq_N0.symm))
    (TermAction.bdSet t.label (t.label.step σ (S ω₀).hLR).toDomainSeq (Nat.le_of_succ_le hj)) ((S ω₀).oldBoundaryTerm (hj := hj) (S ω₀).P.hG h hL hRn hΩ lam Ωb) ((S ω₀).innerSet Λ) ((S ω₀).termSites (C.R (n + 1) / 8 + 1) X) (((S ω₀).termSites (C.R (n + 1) / 8 + 1) X) ∩ (S ω₀).labelSites) ((S ω₀).readRecs Sbn (C.R (n + 1) / 8 + 1) X) AN DDs t₀ (2 * ν₁ + ε) (γr₀ + ε) (5 / 3 * E) y τ)
  (hle : G.carrier ≤ G.complexified)  (hκ : 1 ≤ κ) (hE₁ : 1 ≤ E₀) (ht : 0 < t₀) (hn : 0 < (2 * ν₁ + ε)) (hγ : 0 < (γr₀ + ε)) (hs : t₀ + (2 * ν₁ + ε) + (γr₀ + ε) ≤ 𝔫.cly)
  (hC₁₀ : 0 < 𝔫.C₁₀) (hεf : 0 < εf) (hΛ₀ : gset (S ω₀).seqDom (n + 1) Λ₀ = ((hstF ω₀).toStepGeometry hLR Q hQ OD hNt).Λ) (hΛ : Λ' ⊆ Λ₀) (hSb : (S ω₀).innerSet Λ ⊆ bStarO (S ω₀).seqDom n)
  (htI : 0 < E) (htout : 0 < y) (hε₂ : 0 ≤ τ) 
  (hgS : ∀ ω, (S ω).g = 𝒞.g)
  (h3L : 3 * C.L ≤ C.L ^ 𝔫.mw) (hR8 : 8 ≤ (S ω₀).seqDom.R) (hlev : ∀ l, 4 * hS (S ω₀).seqDom + 4 ≤ nn (hS (S ω₀).seqDom) (S ω₀).seqDom.mT (S ω₀).seqDom.k l)
  (hargs : ∀ ω, BgArgs OD 𝒞.T (D ω).U) (hin : 𝒞.g * (5 / 3 * E) ≤ εf) (hout : 𝒞.g * y ≤ εf)
  (hiS : (S ω₀).innerSet Λ = innerBonds ((hstF ω₀).toStepGeometry hLR Q hQ OD hNt) Λ')

include hP hle hE₁ hC₁₀ hΛ₀ hΛ hSb hε₂ hgS h3L hR8 hlev hargs hiS in
/-- **The new boundary family of a step**, with every clause of a density, its values at the joined pairs, and its values at the backgrounds. -/
theorem exists_densityFamily [ConnectedSpace G.carrier] (hR₀ : 28 ≤ R₀.L) {cA CA Cr cR Crr Kj c₂ β η ε' ϑ : ℝ} {Dd tt m : ℕ}
    (Pn : PartsNums 𝔫 N (Module.finrank ℝ (HS (S ω₀).P.hG)) C.L C.eM cA CA Cr κ E₀ K₁ K₂ cR Crr jacConst.{u, 0} Kj
      ((2 * 𝔫.F.RW + 20) * C.L * (C.L : ℝ) ^ 𝔫.mw + 2 * (C.L : ℝ) ^ admExp (S ω₀).P.hG R₀ hR₀) (admRad (S ω₀).P.hG R₀ hR₀) (admDer (S ω₀).P.hG R₀ hR₀) c₂ β τ η ε' 𝒞.g ϑ E t₀ (2 * ν₁ + ε) (γr₀ + ε) θ ((fun l : Fin (n + 1) => 2 * c.boundaryFieldRadius (l + 1)) (Fin.last n)) y εf R (C.R (n + 1)))
    -- the ranges and the block sizes
    (hΛc : Λ ⊆ C.cascadeStart hk σ.region σ.R) (hΛ1 : Λ ⊆ Cubes.shrink 1 (σ.region : Finset _)) (hnew : σ.newΛ = Λ) (hrt : rr + diamC (walkSeq (S ω₀).seqDom n 𝔫.mw hmw' hC) 𝔫.F.RW ≤ tt)
    (htt1 : 1 ≤ tt) (htt : tt + 1 ≤ (C.R (n + 1) / 8 + 1) * (C.M * C.L)) (hm : m + 2 ≤ C.R (n + 1)) (hg' : C.eM + n ≤ C.mT + C.k) (hMw : (24 + 2 * 𝔫.F.RW) * C.L ^ 𝔫.mw * C.L ≤ C.L ^ C.eM)
    (hL49 : 49 ≤ C.L) (hM2 : 2 * C.L ≤ C.L ^ C.eM) (hDd : Dd + 1 ≤ C.M * C.R (n + 1) * C.L) (hκ : kappaL ≤ κ)
    (hDd' : cR * C.R (n + 1) ≤ 𝔫.F.δI / 8 * Dd) (hrr : Real.exp (-(𝔫.F.δI / 16 * rr)) ≤ Crr * Real.exp (-(cR * C.R (n + 1))))
    (hRX : 32 * C.L ≤ 𝔫.F.RX + 9) (hγr : 0 ≤ 𝔫.F.γr)
    (hκM : 2 ^ 17 * (4 * κ + 1) ≤ 𝔫.F.δI * (C.L : ℝ) ^ C.eM)
    -- the inner systems of the backgrounds
    {Pr : Type*} [NormedAddCommGroup Pr] [NormedSpace ℂ Pr] {𝓛 : Ωs → Set Pr} {T₂' η' : ℝ} {w₂ : Ωs → Pr → QuadCoord (S ω₀).P.hG (S := (walkSeq (S ω₀).seqDom n 𝔫.mw hmw' hC))}
    {f₂ : Ωs → Pr → LBond (walkSeq (S ω₀).seqDom n 𝔫.mw hmw' hC) → Matrix (Fin N) (Fin N) ℂ}
    (h₂ : ∀ ω, A.IsInnerSystem ((S ω₀).innerSet Λ) rr Finset.univ (𝓛 ω) CA E T₂' η' (D ω).U (w₂ ω) (f₂ ω))
    (hP₂ : ∀ ω, IsPot G Λ' ((S ω₀).innerSet Λ) (𝓛 ω) κ E₀ ((outerPotentialConst (𝔫.withThreshold εf) ((C.L : ℝ) ^ C.eM) (5 / 3 * E) y + (𝔫.C₁₀ * E₀ * εf * ((R₀.L : ℝ) ^ C.eM) ^ 𝔫.q + τ) / E₀) + 𝔫.F.tailEps (walkSeq (S ω₀).seqDom n 𝔫.mw hmw' hC) 𝔫.CD (((S ω₀).seqDom.L : ℝ) ^ (S ω₀).seqDom.mM) κ rr E (2 * K₂ * E + 1)) (5 / 3 * E)
      (A.innerV ((S ω₀).innerSet Λ) rr Finset.univ (D ω).U (w₂ ω) (f₂ ω) (fun Y _ B => Vb ω Y (B + Ao ω) + Vr ω Y (B + Ao ω)))) {l : Ωs → Pr} (hl : ∀ ω, l ω ∈ 𝓛 ω)
    (hq : ∀ ω, @WalkFamilies.pt N G (S ω₀).P.hG (walkSeq (S ω₀).seqDom n 𝔫.mw hmw' hC) (D ω).U (w₂ ω (l ω)) = ⟨(D ω).U, 0, 0, _root_.CoreLean.current (aC (walkSeq (S ω₀).seqDom n 𝔫.mw hmw' hC)) (S ω₀).P.hG (D ω).U⟩)
    (hf : ∀ ω, f₂ ω (l ω) = A.dataOf (S ω₀).size_eq (S ω₀).unitBonds (extendFluct (S ω₀).P.hG (σ.outerBonds_subset_stepUnitBonds Λ) ((S ω).outerField Λ (A' ω))))
    -- the steps on the inner region
    (hinΛ : IsInner (S ω₀).seqDom n (gset (S ω₀).seqDom (n + 1) Λ'))
    {𝒞' : ∀ ω, StepCouplings ρr (((hstF ω).toStepGeometry hLR Q hQ OD hNt).onRegion (gset (S ω₀).seqDom (n + 1) Λ') hinΛ) α₀ α₁ E₀}
    (Xf : ∀ ω, FluctStep (𝔫.withThreshold εf') (((hstF ω).toStepGeometry hLR Q hQ OD hNt).onRegion (gset (S ω₀).seqDom (n + 1) Λ') hinΛ) (𝒞' ω)) {Br : ℝ} (hBr : 1 ≤ Br)
    (hA : (Xf ω₀).A = A) (hU : (fun ω => ((hstF ω).toStepGeometry hLR Q hQ OD hNt).D.U) = fun ω => (D ω).U)
    -- the walks of the fluctuation integral
    (hcG' : 0 < 𝔫.F.cGam') (hcG : 𝔫.F.cGam' ≤ 𝔫.F.cGam) (hcE : 𝔫.F.cGam ≤ 𝔫.F.cE) (hcu : 𝔫.F.cE ≤ 𝔫.F.ccube) (hc48 : 𝔫.F.ccube ≤ 1 / 48) (hcJ : 𝔫.F.cGam ≤ jacFactorConst.{u, 0} (S ω₀).P.hG R₀ hR₀)
    (hγF : 0 < 𝔫.γ) (hβF : 0 < 𝔫.F.β) (hβd : 𝔫.F.β ≤ Q₀.βd) (hβ1 : Q₀.βd < 1) (hMT : 10 * C.L ^ C.eM < C.L ^ C.mT) (hm₁ : 6 * C.L * (21 * C.L) * C.L ^ admExp (S ω₀).P.hG R₀ hR₀ ≤ C.L ^ 𝔫.mw)
    -- the forms of the steps
    (hFo : ∀ ω, Ff ω (n + 1) = CoreTerm.fluctForm hk (σ.outerBonds Λ) (A' ω)) (hHo : ∀ ω, Ho ω (n + 1) = (t.label.step σ (S ω).hLR).stepBoundaryField (S ω).P n hk (S ω).background)
    (hmem : ∀ ω, ∀ b ∈ (S ω).boundaryBonds, (t.label.step σ (S ω).hLR).toDomainSeq.covariantBoundaryField (S ω).P.toBoundaryNumbers
      ((t.label.step σ (S ω).hLR).boundaryRegion n) n hk (S ω).background b ∈ G.lie) (hg0 : 0 < 𝒞.g) (hA64 : ∀ ω u, 𝒞.g * ‖val (A' ω u)‖ < 1 / 64) (hAK : ∀ ω u, ‖val (A' ω u)‖ ≤ K₂ * E)
    (hbf : ∀ ω b, ‖val ((S ω).boundaryField b)‖ ≤ (fun l : Fin (n + 1) => 2 * c.boundaryFieldRadius (l + 1)) (Fin.last n)) (hy : y = (1 + θ) * (K₂ * E + 5 * (𝒞.g⁻¹ * (fun l : Fin (n + 1) => 2 * c.boundaryFieldRadius (l + 1)) (Fin.last n)))) (hK₂ : 0 < K₂) (hϑ : ϑ = (H.ϑ n).toReal)
    -- the averages of the backgrounds
    (hrM : 𝔫.rM = avgHoloRadius H.cubeTest.r C.L) (hlev8 : 8 * hS (S ω₀).seqDom + 8 ≤ nn (hS (S ω₀).seqDom) (S ω₀).seqDom.mT (S ω₀).seqDom.k n)
    {τs : Ωs → CoordSetting G (r0 (hS (S ω₀).seqDom) (avgHoloRadius H.cubeTest.r (S ω₀).seqDom.L)) (hS (S ω₀).seqDom) (S ω₀).seqDom.mT (S ω₀).seqDom.k n}
    (hVref : ∀ ω, (τs ω).Vref = (Xf ω).avg) (hcs : ∀ ω c, c ∈ (τs ω).cset ↔ c ∈ cO (S ω₀).seqDom n)
    (hlink : ∀ ω, IsCoordinateLink ((t.label.stepSeq (S ω).hLR σ.region).cellNum_eq_nn hk) ((t.label.stepSeq (S ω).hLR σ.region).nn_toSeqDom_eq_L_mul_cellNum hk) (τs ω)
      (t.label.stepCoordinateSets (S ω).hLR σ.region) (S ω).stepReference.toConfig)
    -- the terms of the weights
    {vR vW : Ωs → Finset A.cubes.Idx → ℂ}
    (h₅ : ∀ X ∈ (ℓn).boundaryDomains (Fin.last n), HasPart G (S ω₀).labelSites ((S ω₀).readRecs Sbn (C.R (n + 1) / 8 + 1) X) AN SS (fun ω => (fun l => Form1.cast eN (cutForms (n + 1) (Ff ω) l))) pa (fun ω => (PairOn.ofCurrent (aC (S ω₀).seqDom) (S ω₀).P.hG ((S ω₀).termSites (C.R (n + 1) / 8 + 1) X) (D ω).U, 1, (fun (i : Fin (n + 1)) => Form1.cast eN (Ho ω (i + 1))))) ((ℓn).bdRelics (Fin.last n) X = ∅) (fun ω => A.remainderTerm (stepGrid (S ω₀).seqDom hj) (vR ω) (X : Finset (stepGrid (S ω₀).seqDom hj).Idx))
      (β * Real.exp (-(23 / 20 * κ * (C.pi (n + 1) hk).linSize X))))
    (h₆ : ∀ X ∈ (ℓn).boundaryDomains (Fin.last n), HasPart G (S ω₀).labelSites ((S ω₀).readRecs Sbn (C.R (n + 1) / 8 + 1) X) AN SS (fun ω => (fun l => Form1.cast eN (cutForms (n + 1) (Ff ω) l))) pa (fun ω => (PairOn.ofCurrent (aC (S ω₀).seqDom) (S ω₀).P.hG ((S ω₀).termSites (C.R (n + 1) / 8 + 1) X) (D ω).U, 1, (fun (i : Fin (n + 1)) => Form1.cast eN (Ho ω (i + 1))))) ((ℓn).bdRelics (Fin.last n) X = ∅) (fun ω => A.remainderTerm (stepGrid (S ω₀).seqDom hj) (vW ω) (X : Finset (stepGrid (S ω₀).seqDom hj).Idx))
      (β * Real.exp (-(23 / 20 * κ * (C.pi (n + 1) hk).linSize X))))
    (hKj : 8 * ((C.L : ℝ) ^ (C.eM + 1)) ^ 4 * (jacConst.{u, 0} * Module.finrank ℝ (GaugeGroup.LieSpace (S ω₀).P.hG)) ≤ Kj)
    (hUb : ∀ ω, (D ω).U = Config.cast eN (Ub ω))
    -- the new family
    {hn₀ : n ≤ D₀.toSeqDom.k} (h28 : 28 ≤ C.L)
    (hM1 : 1 ≤ C.eM) (hR24 : ∀ j ≤ n + 1, 24 ≤ C.R j) {ρ : StepRadii}
    {𝓡 : Set (Root D₀.toSeqDom N)} (hρ : ρ.IsValid N C.L) (hρ₂ : 0 < ρ.ρ₂ n) (hRM : 3 * (C.L : ℝ) ≤ (((S ω₀).seqDom.R * C.L ^ C.eM : ℕ) : ℝ)) {Da : ℕ} {θmv τr : ℕ → ℝ}
    {𝔉 : Set (ScaleForms N (SequenceAverages.N0 D₀.toSeqDom))} (h𝔉c : ∀ fl ∈ 𝔉, cutForms (n + 1) fl ∈ 𝔉)
    -- the spaces of pairs
    {Pd : PairSpaceParams N C G} (hSp : ∀ i Ω Y a₀ a₁, Sp.layerPairs i Ω Y a₀ a₁ = layerPairSpace Pd Ω i Y a₀ a₁) (hQβ : Q₀.βd = Pd.βd) (hQB : Q₀.Br = Pd.Br) {A₀ A₁ : ℕ → ℝ}
    (hα₀ : ∀ l ≤ n + 1, ρ.θ * layerFactor ρ.β (n + 1) l * ρ.ρ₀ l < layerFactor Pd.β (n + 1) l * A₀ l) (hα₁ : ∀ l ≤ n + 1, ρ.θ * layerFactor ρ.β (n + 1) l * ρ.ρ₁ l < layerFactor Pd.β (n + 1) l * A₁ l)
    (hα₂ : ∀ l ≤ n + 1, ρ.θ * ρ.ρ₀ l ≤ A₀ l)
    (hgaugeN : ∀ X (U : Config N (SequenceAverages.N0 (S ω₀).seqDom)), (∀ μ x, U μ x ∈ G.carrier) → IsRegularIn (S ω₀).P.hG (S ω₀).seqDom τr (n + 1) (S ω₀).seqDom.Ω ((S ω₀).newMargin (C.R (n + 1) / 8 + 1) X) U →
      LayerGauges (S ω₀).seqDom G Q₀.Br (S ω₀).seqDom.Ω (n + 1) (C.toScales.toTorus ((S ω₀).termSet (C.R (n + 1) / 8 + 1) X)) (fun l => ρ.θ * ρ.ρ₀ l) U)
    (hgaugeA : ∀ j ≤ n, ∀ A ⊆ t.label.support, ∀ U : Config N (SequenceAverages.N0 (S ω₀).seqDom), (∀ μ x, U μ x ∈ G.carrier) → IsRegularIn (S ω₀).P.hG (S ω₀).seqDom τr j (S ω₀).seqDom.Ω
      (extSet (S ω₀).seqDom (C.toScales.toTorus A) (24 * (((S ω₀).seqDom.L : ℝ) ^ (S ω₀).seqDom.mM * sp (S ω₀).seqDom.L (S ω₀).seqDom.k j)) ∩
        latSupport (S ω₀).seqDom (Site.cast eN '' (t.label.supportPlus : Set (Site C.size)))) U →
      LayerGauges (S ω₀).seqDom G Q₀.Br (S ω₀).seqDom.Ω j (C.toScales.toTorus A) (fun l => ρ.θ * ρ.ρ₀ l) U)
    -- the new regular terms, the new `𝐑`-terms, and the collected terms
    {Er : RegularFamily N (C.pi (n + 1) hk) (C.cells (n + 1) hk)} {𝔘E : PairSets N (C.pi (n + 1) hk)} {Er₀ κE : ℝ} (hEr : Er.IsReadRegular G 𝔘E Er₀ κE) (hE₀ : 0 ≤ Er₀)
    {Rr : RTermFamily N (C.pi (n + 1) hk)} {𝔘R : (X : Finset (C.pi (n + 1) hk).Idx) → Set (PairOn N (Rr.sites X))} {ρR : CubeGrid C.size} {ϱ κR : ℝ} (hRb : Rr.IsBounded G 𝔘R ρR ϱ κR)
    (hRo : Rr.HasOpenDomains G) (hϱ : 0 ≤ ϱ) (hw : Rr.width = 0) (hnewR : ∃ r, (Rr.castGrid D₀.size_eq_N0 (stepGrid D₀.toSeqDom hk) rfl).IsDefinedOnJoined (hj := hk) r Q₀ ρ 𝓡)
    {𝔘o : (i : Fin n) → (X : Finset (C.pi (i + 1) (Nat.succ_le_of_lt (i.2.trans hk))).Idx) → Set (PairOn N ((t.rFamily i).sites X))} {ρo : Fin n → CubeGrid C.size} {ϱo : Fin n → ℝ} {κo : ℝ}
    (ho : ∀ i, (t.rFamily i).IsBounded G (𝔘o i) (ρo i) (ϱo i) κo) (hoo : ∀ i, (t.rFamily i).HasOpenDomains G) (hϱo : ∀ i, 0 ≤ ϱo i)
    (hdefR : ∀ i : FinerIdx (S := D₀.toSeqDom) hn₀, 1 ≤ (i.1 : ℕ) → ∃ r, (t.action.rFam D₀ hn₀ i).IsDefinedOnJoined (hj := (Nat.lt_succ_iff.1 i.1.2).trans hn₀) r Q₀ ρ 𝓡)
    {bC : Finset (C.pi (n + 1) hk).Idx → Fin n → ℝ} (hbC₀ : ∀ X i, 0 ≤ bC X i)
    (hbC : ∀ X ∈ (ℓn).boundaryDomains (Fin.last n), ∀ i : Fin n, ∀ hD : ((i : ℕ) + 1) + c.collection.depth C (i + 1) = n + 1,
      IsCollectedBound C (Nat.succ_le_of_lt (i.2.trans hk)) hD hk X (ϱo i) κo (bC X i))
    -- the numbers of the arguments
    (hθ : 0 ≤ θr) (hθ' : θr < θ) (hε : 0 < ε) (hθr : ∀ m, 1 ≤ m → n ≤ m → m ≤ n + 1 → c.rotationRadius m ≤ θr) (hτ : ∀ l ≤ n + 1, τr l ≤ t₀) (hν : ∀ l ≤ n + 1, ρ.ρ₁ l ≤ ν₁)
    (hγ₀ : ∀ l ≤ n + 1, ρ.ρ₀ l / ρ.CJ ≤ γr₀) (hν1 : ν₁ < 1 / 1024) (htγ : t₀ ≤ γr₀) (hrb : (ρc).IsValid (n + 1))
    (h𝔉 : ∀ fl ∈ 𝔉, (∀ l μ x, fl l μ x ∈ G.lie) → StepOuter G 𝒞.g (K₁ * E) (K₂ * E) (Fin.last n) ((S ω₀).outerRecs Λ hmw' hC (Fin.last n)) ((S ω₀).nearRecs Λ hmw' hC) (cutForms (n + 1) fl))
    -- the conditions of the old terms
    (hgood : ∀ {X : Finset (C.pi (n + 1) hk).Idx} {fl : ScaleForms N (SequenceAverages.N0 (S ω₀).seqDom)}, fl ∈ 𝔉 → (∀ l μ x, fl l μ x ∈ G.lie) → ∀ {p : t.Pending} {P : PairData D₀.toSeqDom N}
        {Ff : BaseForms N D₀.toSeqDom}, JoinedToReal G (formedSet Q₀ ρ 𝓡 .large) (P, Ff) → P.IsSeparated → P.j = n + 1 → (∀ l ≤ n + 1, P.Ω l = (S ω₀).seqDom.Ω l) →
        P.X = C.toScales.toTorus ((S ω₀).termSet (C.R (n + 1) / 8 + 1) X) → IsRegularIn (S ω₀).P.hG (S ω₀).seqDom τr P.j P.Ω ((S ω₀).newMargin (C.R (n + 1) / 8 + 1) X) P.U →
      ∀ {Rb : Fin (n + 1) → Set (Fin 4 × Site (SequenceAverages.N0 (S ω₀).seqDom))} {Sb : ℕ → Set (Fin 4 × Site (SequenceAverages.N0 (S ω₀).seqDom))} {ad : Set (Site (SequenceAverages.N0 (S ω₀).seqDom) → GLN)},
      (∀ (l : Fin (n + 1)) μ (x : Site C.size), (μ, x) ∈ t.formation.boundaryBonds (l + 1) →
        (∃ A ∈ (ℓn).boundaryFieldReach (n + 1) hk 0 (C.R (n + 1) / 8 + 1) X, x ∈ A ∧ x + C.L ^ (l : ℕ) • unit _ μ ∈ A) → (μ, x.cast eN) ∈ Rb l) →
      (∀ l, Rb l ⊆ Sb (l + 1)) → (∀ r ∈ ad, (fun x : Site C.size => r (x.cast eN)) ∈ (adn) X) →
      IsGoodAt (S := (S ω₀).seqDom) (R' := D₀.toSeqDom.R) (hR' := D₀.toSeqDom.one_le_R) (Ω' := D₀.toSeqDom.Ω) (h0 := D₀.toSeqDom.Ω_zero) (h1 := D₀.toSeqDom.Ω_succ) (h2 := D₀.toSeqDom.Ω_top)
        (h3 := D₀.toSeqDom.cubes) (h4 := D₀.toSeqDom.sep) Q₀ (OD₀ X fl p) ((S ω₀).termSites (C.R (n + 1) / 8 + 1) X) (S ω₀).labelSites Rb ((S ω₀).fieldZone (C.R (n + 1) / 8 + 1) X) ((S ω₀).formZone (C.R (n + 1) / 8 + 1) X) t₀ ν₁ γr₀
        (fun l => ((ℓn).rotationLayers (n + 1) hk l).image (Site.cast eN)) ρc Sb ad P Ff)
    -- the backgrounds of the steps
    (hF : ∀ ω i μ x, Ff ω i μ x ∈ G.lie)
    (hF𝔉 : ∀ ω, (fun l => Form1.cast eN (Ff ω l)) ∈ 𝔉) (hUG : ∀ ω μ x, Ub ω μ x ∈ G.carrier) (hbl : ∀ ω i μ x, hbd ω i μ x ∈ G.lie) (hbb : ∀ ω, IsBoundaryField G ρc (n + 1) Sbn (hbd ω))
    (hboff : ∀ ω (l : Fin (n + 1)) μ x, (μ, x) ∉ Sbn ((l : ℕ) + 1) → hbd ω l μ x = 0)
    (hbg : ∀ ω, ∃ (P : PairData D₀.toSeqDom N) (F' : BaseForms N D₀.toSeqDom), JoinedToReal G (formedSet Q₀ ρ 𝓡 .strict) (P, F') ∧ P.j = n + 1 ∧ (∀ l ≤ n + 1, P.Ω l = (S ω₀).seqDom.Ω l) ∧
      C.toScales.toTorus (ℓn).support ⊆ P.X ∧ P.Ub = Config.cast eN (Ub ω) ∧ P.J = _root_.CoreLean.current (aC (S ω₀).seqDom) (S ω₀).P.hG (Config.cast eN (Ub ω)) ∧ P.U = Config.cast eN (Ub ω) ∧ ∀ μ y, F'.A μ y = 0)
    (hreg : ∀ ω, IsRegularIn (S ω₀).P.hG (S ω₀).seqDom τr (n + 1) (S ω₀).seqDom.Ω (latSupport (S ω₀).seqDom (Site.cast eN '' ((ℓn).supportPlus : Set (Site C.size)))) (Config.cast eN (Ub ω)))
    (hEm : ∀ X ∈ (ℓn).boundaryDomains (Fin.last n), ∀ hXY : (C.pi (n + 1) hk).unionSites X ⊆ (ℓn).boundarySupport (n + 1) hk 0 (C.R (n + 1) / 8 + 1) X, (C.pi (n + 1) hk).unionSites X ⊆ (ℓn).Λ (n + 1) →
      ∀ Ff p (s : BdArgs N C.size (n + 1) ((ℓn).boundarySupport (n + 1) hk 0 (C.R (n + 1) / 8 + 1) X)), BdArgs.cast eN (rfl : (S ω₀).termSites (C.R (n + 1) / 8 + 1) X = _) s ∈
        stepSet (S ω₀).P.hG (S ω₀).seqDom (S ω₀).labelSites ((S ω₀).fieldZone (C.R (n + 1) / 8 + 1) X) ((S ω₀).formZone (C.R (n + 1) / 8 + 1) X) Q₀.βd t₀ (2 * ν₁ + ε) (γr₀ + ε) θ ((S ω₀).outerRecs Λ hmw' hC) (fun l => 2 * c.boundaryFieldRadius (l + 1)) 𝒞.g (K₁ * E) (K₂ * E) (Fin.last n) ((S ω₀).nearRecs Λ hmw' hC)
          univ ((S ω₀).newDomain Pd (C.R (n + 1) / 8 + 1) A₀ A₁ OD₀ X) Ff p → s.1.restrict hXY ∈ 𝔘E X)
    (hκE : 9 / 8 * κ + 1 ≤ κE) (hκR : 9 / 8 * κ ≤ κR) {βC B₀ : ℝ} (hβC : 0 ≤ βC) (hbCs : ∀ X ∈ (ℓn).boundaryDomains (Fin.last n), ∑ i, bC X i ≤ βC * Real.exp (-(23 / 20 * κ * (C.pi (n + 1) hk).linSize X)))
    (hB₀ : Real.exp (2 * κ) * stepE₀ 𝔫.F (Module.finrank ℝ (JacReal.VR (S ω₀).P.hG)) C.L C.eM κ + 6 * β + 2 ^ 9 * ((C.L : ℝ) ^ C.eM) ^ 4 * Er₀ + ϱ + βC ≤ B₀) :
    ∃ Dat val, (((BBn).IsBounded G ((ℓn).boundaryDomains (Fin.last n)) (fun X ↦ Sp.layerPairsIn (n + 1) (ℓn).Ω A₀ A₁ (ℓn).support ((BBn).support X)) ((ℓn).rotationLayers (n + 1) hk) ρc
          ((ℓn).boundaryGeometry (n + 1) hk) Sbn (adn) B₀ (9 / 8 * κ) ∧
        (∀ X ∈ (ℓn).boundaryDomains (Fin.last n), ∀ Ff p, ∀ s ∈ (BBn).domain X Ff p, s.2.1 ∈ (adn) X) ∧
        (BBn).HasOpenDomains G ((ℓn).boundaryDomains (Fin.last n)) ((ℓn).rotationLayers (n + 1) hk) ρc ((ℓn).boundaryGeometry (n + 1) hk) Sbn (adn)) ∧
      (∀ X ∈ (ℓn).boundaryDomains (Fin.last n), ¬ (BBn).PendingFree X → ((ℓn).bdRelics (Fin.last n) X).Nonempty) ∧
      (BBn).ReadsOn ((ℓn).boundaryDomains (Fin.last n)) (ℓn).support ∧
      (BBn).ReadsRotatedFields G ((ℓn).boundaryDomains (Fin.last n)) (fun X => ((ℓn).bdRelics (Fin.last n) X).biUnion C.relicAnchors) ∧ (BBn).IsRealOnReal G) ∧
      (∀ X ∈ (ℓn).boundaryDomains (Fin.last n), (t.newFamilyData σ (S ω₀).hLR (BBn) X).IsDefined D₀ c Q₀ ρ 𝓡 Da θmv τr 𝔉 (ℓn).Ω (n + 1) 1) ∧
      (∀ X ∈ (ℓn).boundaryDomains (Fin.last n), ∀ F p, ∀ s ∈ (BBn).domain X F p,
        s.1 ∈ newTermPairs (Λi := (ℓn).innerΛ (n + 1) hk) Rr ℓn (c.collection.depth C) (fun i => t.rFamily i) X ((ℓn).boundarySupport (n + 1) hk 0 (C.R (n + 1) / 8 + 1) X)) ∧
      ∀ X ∈ (ℓn).boundaryDomains (Fin.last n), ∀ ω,
        (PairOn.ofCurrent (aC (S ω₀).seqDom) (S ω₀).P.hG ((ℓn).boundarySupport (n + 1) hk 0 (C.R (n + 1) / 8 + 1) X) (Ub ω), 1, hbd ω) ∈ (BBn).domain X (Ff ω) (pa ω) ∧
        (BBn) X (PairOn.ofCurrent (aC (S ω₀).seqDom) (S ω₀).P.hG ((ℓn).boundarySupport (n + 1) hk 0 (C.R (n + 1) / 8 + 1) X) (Ub ω)) (Ff ω) (pa ω) 1 (hbd ω) =
          ((newBoundaryTerm (fun X => (S ω).stepPolymer Λ A (fun X => A.innerE ((S ω).innerSet Λ) rr Finset.univ (D ω).U (w₂ ω) (f₂ ω) htI (hP₂ ω) (l ω) (X : Finset (stepGrid (S ω₀).seqDom hj).Idx))
        (fun X => (Xf ω).detPolymer hBr X) Λ₀ Λ' (fun Y' => Vb ω Y' (Ao ω)) (fun Y' => Vr ω Y' (Ao ω))
        (fun Y' => A.tailOuterPot ((S ω₀).innerSet Λ) rr Y' ⟨(D ω).U, 0, 0, _root_.CoreLean.current (aC (walkSeq (S ω₀).seqDom n 𝔫.mw hmw' hC)) (S ω₀).P.hG (D ω).U⟩ (outerDataAt S ω₀ A A' ω))
        (vR ω) (vW ω) (A' ω) X) Er Rr (aC (S ω₀).seqDom) (S ω₀).P.hG ((ℓn).Λ (n + 1)) ((ℓn).innerΛ (n + 1) hk) (Ub ω) X +
            ∑ i : Fin n, if hD : ((i : ℕ) + 1) + c.collection.depth C (i + 1) = n + 1 then
              (t.rFamily i).collectedBoundaryInto ℓn hD hk X (PairOn.ofCurrent (aC (S ω₀).seqDom) (S ω₀).P.hG ((C.pi (n + 1) hk).unionSites X) (Ub ω)) else 0).re : ℂ) := by
  have hUf : (fun ω => (D ω).U) = fun ω => Config.cast eN (Ub ω) := funext hUb
  have hδ : 2 * c.boundaryFieldRadius (n + 1) ≤ 1 / 32 := Pn.δ_lt.le
  have hBgs : ∀ X, StepBg (S ω₀).P.hG (S ω₀).seqDom ((S ω₀).fieldZone (C.R (n + 1) / 8 + 1) X) ((S ω₀).formZone (C.R (n + 1) / 8 + 1) X) Q₀.βd t₀ (2 * ν₁ + ε) (γr₀ + ε) θ ((S ω₀).outerRecs Λ hmw' hC)
      (fun l : Fin (n + 1) => 2 * c.boundaryFieldRadius (l + 1)) 𝒞.g (K₁ * E) (K₂ * E) (Fin.last n) ((S ω₀).nearRecs Λ hmw' hC) DDs (fun ω l => Form1.cast eN (cutForms (n + 1) (Ff ω) l)) pa (fun ω => (D ω).U)
      (fun ω (i : Fin (n + 1)) => Form1.cast eN (Ho ω (i + 1))) := fun X => by
    rw [hUf]
    exact HistoryTests.BoundaryChangeStep.stepBg_ofBackgrounds (S := S ω₀) (X := X) hj h28 hle hρ hRM h𝔉c Pn.θ_pos hε hτ hν hγ₀ htγ hrb hδ h𝔉 (𝒟₀ := OD₀) hgood hF hF𝔉 hUG hbl hbb hboff hbg hreg
  have hGc : IsClosed G.mats := G.isClosed_mats
  have hκ0 : 0 ≤ κ := le_trans (by norm_num [kappaL]) hκ
  refine HistoryTests.BoundaryChangeStep.exists_newFamily (S := S ω₀) (hn₀ := hn₀) hj h h28 hM1 hR24 hGc hle hρ hρ₂ hRM (Da := Da) (θmv := θmv) h𝔉c (k := C.R (n + 1) / 8 + 1) (by omega) hSp hQβ hQB hα₀ hα₁ hα₂ hgaugeN hgaugeA
    hEr hE₀ hRb hRo hϱ hw hnewR ho hoo hϱo hdefR hbC₀ hbC hnew hθ hθ' hε hθr hτ hν hγ₀ hν1 htγ hrb h𝔉 (𝒟₀ := OD₀) (fun X hX F p p' => HistoryTests.BoundaryChangeStep.oldTermsDomain_pending h hX F p p') hgood hF hF𝔉 hUG hbl hbb hboff hbg hreg hEm
    (bP := fun X => (Real.exp (2 * κ) * stepE₀ 𝔫.F (Module.finrank ℝ (JacReal.VR (S ω₀).P.hG)) C.L C.eM κ + 6 * β) * Real.exp (-(9 / 8 * κ * (C.pi (n + 1) hk).linSize X))) (fun X hX => ?_) (fun X hX => ?_)
  · have hXc : Cubes.IsConn X := Cubes.mem_domains.1 (Finset.mem_filter.1 hX).1
    have k := HasPart.densityPolymer_step S ω₀ hstF hLR Q hQ OD hNt 𝒱 𝒞 O X h hL hRn hΩ lam Ωb A hD O' (hP X hX) hle hE₁ hC₁₀ hΛ₀ hΛ hSb htI hε₂ (fun h0 => h0) hgS h3L hR8 hlev hargs hiS hR₀ Pn hΛc hΛ1 hnew
      hrt htt1 htt hm hg' hMw hL49 hM2 (Label.Formation.boundaryBonds_step_self t.formation hk σ (S ω₀).hLR) hDd hκ hDd' hrr (hBgs X) hGc hRX hγr hκM h₂ hP₂ hl hq hf hinΛ Xf hBr hA hU hXc hcG' hcG hcE hcu hc48 hcJ
      hγF hβF hβd hβ1 hMT hm₁ rfl rfl (fun ω => (cutForms_of_le le_rfl).trans (hFo ω)) hHo hmem hg0 hA64 hAK hbf hy hK₂ hϑ hrM hlev8 hVref hcs hlink (h₅ X hX) (h₆ X hX) hKj
    have hs : (fun ω => ((PairOn.ofCurrent (aC (S ω₀).seqDom) (S ω₀).P.hG ((S ω₀).termSites (C.R (n + 1) / 8 + 1) X) (D ω).U, 1, fun (i : Fin (n + 1)) => Form1.cast eN (Ho ω (i + 1))) :
          BdArgs N (SequenceAverages.N0 (S ω₀).seqDom) (n + 1) ((S ω₀).termSites (C.R (n + 1) / 8 + 1) X))) =
        fun ω => (PairOn.ofCurrent (aC (S ω₀).seqDom) (S ω₀).P.hG ((S ω₀).termSites (C.R (n + 1) / 8 + 1) X) (Config.cast eN (Ub ω)), 1, fun (i : Fin (n + 1)) => Form1.cast eN (Ho ω (i + 1))) :=
      funext fun ω => by rw [hUb ω]
    rw [hs] at k
    exact k.of_boundedArgs hGc fun F p => Set.inter_subset_left
  · have hXc : Cubes.IsConn X := Cubes.mem_domains.1 (Finset.mem_filter.1 hX).1
    have k := (S ω₀).newBoundary_sum_le hXc (A := (ℓn).innerΛ (n + 1) hk) (κ := κ) (κ' := 9 / 8 * κ) (κ₁ := 9 / 8 * κ + 2) (κE := κE) (κR := κR) (a := 0) (E₀ := Er₀) (ϱ := ϱ) (βC := βC) (bC := bC X) (β₃ := Real.exp (2 * κ) * stepE₀ 𝔫.F (Module.finrank ℝ (JacReal.VR (S ω₀).P.hG)) C.L C.eM κ + 6 * β) (β₄ := 0) (β₅ := 0) (β₆ := 0) (b₃ := (Real.exp (2 * κ) * stepE₀ 𝔫.F (Module.finrank ℝ (JacReal.VR (S ω₀).P.hG)) C.L C.eM κ + 6 * β) * Real.exp (-(9 / 8 * κ * linearSize (S ω₀).seqDom (n + 1) (gset (S ω₀).seqDom (n + 1) X)))) (b₄ := 0)
      (b₅ := 0) (b₆ := 0) (b₇ := 0) (e₁ := 0) (Cd := 0) (B₀ := B₀) (by linarith only [hκ0]) (by linarith only [hκ0]) (by linarith only) hκE hκR le_rfl le_rfl le_rfl le_rfl le_rfl hβC le_rfl hE₀ hϱ
      le_rfl (by rw [zero_mul]) (by rw [zero_mul]) (by rw [zero_mul]) (by rw [mul_zero]) (hbCs X hX) (by linarith only [hB₀])
    rw [(WalkFamilies.linearSize_gset (S := (S ω₀).seqDom) hk X).trans ((S ω₀).linSize_eq_d hXc).symm, zero_mul, zero_mul, zero_add, zero_add, add_zero, add_zero, add_zero, add_zero] at k
    exact k

end CoreLean.WilsonLoop

end
