module

public import CoreLean.WilsonLoop.Core.DensityStepPolymer
public import CoreLean.WilsonLoop.Core.StepNearBonds
public import CoreLean.WilsonLoop.Core.StepTermZones
public import CoreLean.WilsonLoop.Core.StepWeightTerms

@[expose] public section

/-!
# The numbers `P(X)` of a family of steps on the sets of a density

Core (`BALABAN_CORE.tex`), the proof of `thm:step-density`, `eq:new-boundary-term`: `HasPart.densityPolymer` with the sets of the new boundary term. The sites are those of `X^♮` with
`k = R_{n+1}/8 + 1` layers of cubes, the zones of the bounds are `formZone` and `fieldZone`, the outer bonds are those of the step, and the bonds of `𝖻^∂(Λ)` are `nearRecs`. The conditions on
the sets hold by `termSets` and `mem_nearRecs_of_dF_lt`; the bounds of the outer potentials are summed.

* `HasPart.densityPolymer_sets`: **the numbers `P(X)` on these sets.**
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
  {βd θ φ₁ φ₂ c₀ αm β ts E t₀ n' γ₀ tI tout ε₂ tin : ℝ} {Kb : ℕ → ℝ} {𝒜r : Set (RepArgs N (SequenceAverages.N0 (S ω₀).seqDom) (n + 1))} {Sb : ℕ → Set (Fin 4 × Site C.size)}
  {δ : Fin (n + 1) → ℝ} {An : Finset (Site (SequenceAverages.N0 (S ω₀).seqDom))}
  {rr R : ℝ} {𝒬 : Set (PairOn N ((S ω₀).termSites (C.R (n + 1) / 8 + 1) X))}

set_option quotPrecheck false in
set_option hygiene false in
local notation "DDs" => boundedArgs (S ω₀).P.hG (S ω₀).seqDom ((S ω₀).fieldZone (C.R (n + 1) / 8 + 1) X) ((S ω₀).formZone (C.R (n + 1) / 8 + 1) X) βd t₀ n' γ₀ θ ((S ω₀).outerRecs Λ hmw' hC) δ 𝒞.g φ₁ φ₂ (Fin.last n) ((S ω₀).nearRecs Λ hmw' hC) ((S ω₀).oldTermsDomain (hj := hj) (S ω₀).P.hG h hL hRn hΩ lam Ωb X c₀ αm β ts E Kb 𝒜r)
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
    (TermAction.bdSet t.label (t.label.step σ (S ω₀).hLR).toDomainSeq (Nat.le_of_succ_le hj)) ((S ω₀).oldBoundaryTerm (hj := hj) (S ω₀).P.hG h hL hRn hΩ lam Ωb) ((S ω₀).innerSet Λ) ((S ω₀).termSites (C.R (n + 1) / 8 + 1) X) (((S ω₀).termSites (C.R (n + 1) / 8 + 1) X) ∩ (S ω₀).labelSites) ((S ω₀).readRecs Sb (C.R (n + 1) / 8 + 1) X) An DDs t₀ n' γ₀ (5 / 3 * tI) tout ε₂)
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
local notation "SS" => stepSet (S ω₀).P.hG (S ω₀).seqDom (Y := ((S ω₀).termSites (C.R (n + 1) / 8 + 1) X)) (S ω₀).labelSites ((S ω₀).fieldZone (C.R (n + 1) / 8 + 1) X) ((S ω₀).formZone (C.R (n + 1) / 8 + 1) X) βd t₀ n' γ₀ θ ((S ω₀).outerRecs Λ hmw' hC) δ 𝒞.g φ₁ φ₂ (Fin.last n) ((S ω₀).nearRecs Λ hmw' hC) 𝒬 DDs

include hP hle hM hM6 hκ hE₁ ht hn hγ hs hC₁₀ hεf hΛ₀ hΛ hSb htout hε₂ hfree hOa hgS h3L hR8 hlev hargs hin hout hiS hAout in
/-- **The numbers `P(X)` of a family of steps on the sets of a density.** -/
theorem HasPart.densityPolymer_sets {T₂ η cA CA Cr εV' E₁ εQ κ₀ : ℝ} {Dd tt m : ℕ}
    -- the ranges and the block sizes
    (hΛc : Λ ⊆ C.cascadeStart hk σ.region σ.R) (hΛ1 : Λ ⊆ Cubes.shrink 1 (σ.region : Finset _)) (hnew : σ.newΛ = Λ) (hrt : rr + diamC (walkSeq (S ω₀).seqDom n 𝔫'.mw hmw' hC) 𝔫'.F.RW ≤ tt)
    (htt1 : 1 ≤ tt) (htt : tt + 1 ≤ (C.R (n + 1) / 8 + 1) * (C.M * C.L)) (hm : m + 2 ≤ C.R (n + 1)) (hg' : C.eM + n ≤ C.mT + C.k) (hMw : (24 + 2 * 𝔫'.F.RW) * C.L ^ 𝔫'.mw * C.L ≤ C.L ^ C.eM)
    (hL49 : 49 ≤ C.L) (hM2 : 2 * C.L ≤ C.L ^ C.eM) (hSbn : Sb (n + 1) = (t.label.step σ (S ω₀).hLR).boundaryBonds (n + 1)) (hDd : Dd + 1 ≤ C.M * C.R (n + 1) * C.L) (hκC : 5 * (kappaC + 1) ≤ κ)
    (hb' : StepBg (S ω₀).P.hG (S ω₀).seqDom ((S ω₀).fieldZone (C.R (n + 1) / 8 + 1) X) ((S ω₀).formZone (C.R (n + 1) / 8 + 1) X) βd t₀ n' γ₀ θ ((S ω₀).outerRecs Λ hmw' hC) δ 𝒞.g φ₁ φ₂ (Fin.last n) ((S ω₀).nearRecs Λ hmw' hC) DDs Fl pa (fun ω => (D ω).U) hb) (hGc : IsClosed G.mats)
    (hδ : δ (Fin.last n) ≤ 1 / 32) (hδ0 : 0 ≤ δ (Fin.last n)) (hAd : StepAdm ((S ω₀).fieldZone (C.R (n + 1) / 8 + 1) X) ((S ω₀).formZone (C.R (n + 1) / 8 + 1) X) βd t₀ n' γ₀ A ((S ω₀).boundZone (C.R (n + 1) / 8 + 1) X) R (n + 1)) (hRX : 32 * C.L ≤ 𝔫'.F.RX + 9) (hγr : 0 ≤ 𝔫'.F.γr)
    (I : InnerNums 𝔫'.F (S ω₀).seqDom (walkSeq (S ω₀).seqDom n 𝔫'.mw hmw' hC) N (Module.finrank ℝ (HS (S ω₀).P.hG)) 𝔫'.CD cA CA Cr κ E₀ θ φ₁ φ₂ (𝒞.g⁻¹ * δ (Fin.last n)) Dd tI T₂ η R εV')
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
    (hR : 1 ≤ R) (hκ₀ : 2 ^ 9 * (6 * Real.log 2 + 1) ≤ κ₀) (hκM' : 2 ^ 17 * (3 * (4 / 5 * κ + 1 + κ₀)) ≤ 𝔫'.F.δI * (C.L : ℝ) ^ C.eM)
    -- the steps on the inner region
    (hinΛ : IsInner (S ω₀).seqDom n (gset (S ω₀).seqDom (n + 1) Λ'))
    {𝒞' : ∀ ω, StepCouplings ρr (((hstF ω).toStepGeometry hLR Q hQ OD hNt).onRegion (gset (S ω₀).seqDom (n + 1) Λ') hinΛ) α₀ α₁ E₀}
    (Xf : ∀ ω, FluctStep 𝔫' (((hstF ω).toStepGeometry hLR Q hQ OD hNt).onRegion (gset (S ω₀).seqDom (n + 1) Λ') hinΛ) (𝒞' ω)) {Br : ℝ} (hBr : 1 ≤ Br)
    (hA : (Xf ω₀).A = A) (hU : (fun ω => ((hstF ω).toStepGeometry hLR Q hQ OD hNt).D.U) = fun ω => (D ω).U) (hX : Cubes.IsConn X)
    -- the terms of the Jacobians and of the weights
    {b₃ b₅ b₆ b₇ : ℝ} {vR vW : Ωs → Finset A.cubes.Idx → ℂ}
    (h₃ : HasPart G (S ω₀).labelSites ((S ω₀).readRecs Sb (C.R (n + 1) / 8 + 1) X) An SS Fl pa (fun ω => (PairOn.ofCurrent (aC (S ω₀).seqDom) (S ω₀).P.hG ((S ω₀).termSites (C.R (n + 1) / 8 + 1) X) (D ω).U, 1, hb ω)) free (fun ω => ((S ω).jacobianFactorPolymer X : ℂ)) b₃)
    (h₅ : HasPart G (S ω₀).labelSites ((S ω₀).readRecs Sb (C.R (n + 1) / 8 + 1) X) An SS Fl pa (fun ω => (PairOn.ofCurrent (aC (S ω₀).seqDom) (S ω₀).P.hG ((S ω₀).termSites (C.R (n + 1) / 8 + 1) X) (D ω).U, 1, hb ω)) free (fun ω => A.remainderTerm (stepGrid (S ω₀).seqDom hj) (vR ω) X) b₅)
    (h₆ : HasPart G (S ω₀).labelSites ((S ω₀).readRecs Sb (C.R (n + 1) / 8 + 1) X) An SS Fl pa (fun ω => (PairOn.ofCurrent (aC (S ω₀).seqDom) (S ω₀).P.hG ((S ω₀).termSites (C.R (n + 1) / 8 + 1) X) (D ω).U, 1, hb ω)) free (fun ω => A.remainderTerm (stepGrid (S ω₀).seqDom hj) (vW ω) X) b₆)
    (h₇ : HasPart G (S ω₀).labelSites ((S ω₀).readRecs Sb (C.R (n + 1) / 8 + 1) X) An SS Fl pa (fun ω => (PairOn.ofCurrent (aC (S ω₀).seqDom) (S ω₀).P.hG ((S ω₀).termSites (C.R (n + 1) / 8 + 1) X) (D ω).U, 1, hb ω)) free (fun ω => ((S ω).jacobianPolymer Λ (A' ω) X : ℂ)) b₇) :
    HasPart G (S ω₀).labelSites ((S ω₀).readRecs Sb (C.R (n + 1) / 8 + 1) X) An SS Fl pa (fun ω => (PairOn.ofCurrent (aC (S ω₀).seqDom) (S ω₀).P.hG ((S ω₀).termSites (C.R (n + 1) / 8 + 1) X) (D ω).U, 1, hb ω)) free (fun ω => (S ω).stepPolymer Λ A (fun X => A.innerE ((S ω).innerSet Λ) rr Finset.univ (D ω).U (w₂ ω) (f₂ ω) htI (hP₂ ω) (l ω) (X : Finset (stepGrid (S ω₀).seqDom hj).Idx))
        (fun X => (Xf ω).detPolymer hBr X) Λ₀ Λ' (fun Y' => Vb ω Y' (Ao ω)) (fun Y' => Vr ω Y' (Ao ω))
        (fun Y' => A.tailOuterPot ((S ω₀).innerSet Λ) rr Y' ⟨(D ω).U, 0, 0, _root_.CoreLean.current (aC (walkSeq (S ω₀).seqDom n 𝔫'.mw hmw' hC)) (S ω₀).P.hG (D ω).U⟩ (outerDataAt S ω₀ A A' ω))
        (vR ω) (vW ω) (A' ω) X)
      (2 ^ 11 * PolymerGrid.C7 * epsHm cA E₀ εV' κ (S ω₀).seqDom.L (((S ω₀).seqDom.L : ℝ) ^ (S ω₀).seqDom.mM) tI (thM 𝔫'.F N Cr (((S ω₀).seqDom.L : ℝ) ^ (S ω₀).seqDom.mM) η) *
          Real.exp (-(23 / 20 * κ * (scaleGrid (S ω₀).seqDom (n + 1)).d X ∅)) +
        ((Xf ω₀).det Br hBr).Cdet (S ω₀).P.hG * Real.exp (-(((Xf ω₀).det Br hBr).κ₁ - 2) * linearSize (S ω₀).seqDom (n + 1) (gset (S ω₀).seqDom (n + 1) X)) + b₃ +
        activitySumConst κ C.L * ((E₀ * outerPotentialConst 𝔫 ((C.L : ℝ) ^ C.eM) (5 / 3 * tI) tout + (𝔫.C₁₀ * E₀ * 𝔫.εf * ((R₀.L : ℝ) ^ C.eM) ^ 𝔫.q + ε₂)) +
            tailCst 𝔫'.F (walkSeq (S ω₀).seqDom n 𝔫'.mw hmw' hC) ((C.L : ℝ) ^ C.eM) 𝔫'.CD (4 / 5 * κ) κ₀ * Real.exp (-(𝔫'.F.δI / 16 * rr)) * T₂ ^ 2) *
          Real.exp (-(23 / 20 * κ * (C.pi (n + 1) hk).linSize X)) + b₅ + b₆ + b₇) := by
  have hTS : (S ω₀).TermSets A Λ rr m hg' X ((S ω₀).termSites (C.R (n + 1) / 8 + 1) X) (S ω₀).labelSites ((S ω₀).boundZone (C.R (n + 1) / 8 + 1) X) ((S ω₀).fieldZone (C.R (n + 1) / 8 + 1) X)
      ((S ω₀).formZone (C.R (n + 1) / 8 + 1) X) ((S ω₀).outerRecs Λ hmw' hC (Fin.last n)) ((S ω₀).readRecs Sb (C.R (n + 1) / 8 + 1) X (Fin.last n)) :=
    (S ω₀).termSets A hΛc hΛ1 hnew hrt htt1 htt hm hg' hMw (le_trans (by norm_num) hL49) hM2 hSbn X
  have hκ0 : 0 ≤ κ := zero_le_one.trans hκ
  have k := HasPart.densityPolymer S ω₀ hstF hLR Q hQ OD hNt 𝒱 𝒞 O X h hL hRn hΩ lam Ωb A hD O' hTS hP hle hM hM6 hκ hE₁ ht hn hγ hs hC₁₀ hεf hΛ₀ hΛ hSb htI htout hε₂ hfree
    hOa hgS h3L hR8 hlev hargs hin hout hiS hAout hb' hGc hδ hδ0 hAd hRX hγr I (fun b₀ hb₀ c hc b hb c' hc' hlt => HistoryTests.BoundaryChangeStep.mem_nearRecs_of_dF_lt hDd hb₀.1 hc hb hc' hlt) hκM hκ₂ hE₁' hεQ hEε hε0 hε₁ hε₂'
    h₂ hP₂ hl hq hf hR (by positivity : 0 ≤ 4 / 5 * κ) hκ₀ hκM' hinΛ Xf hBr hA hU hX h₃ h₅ h₆ h₇
  -- the sum over the outer potentials
  have hE0 : 0 ≤ E₀ := zero_le_one.trans hE₁
  have hout0 : 0 ≤ outerPotentialConst 𝔫 ((C.L : ℝ) ^ C.eM) (5 / 3 * tI) tout := by
    unfold outerPotentialConst
    positivity
  have k4 := A.sum_outer_le (hL49 : 49 ≤ (S ω₀).seqDom.L) hκC (X := X) hX (r := rr) (κ₀ := κ₀) (T₂ := T₂)
    (a := E₀ * outerPotentialConst 𝔫 ((C.L : ℝ) ^ C.eM) (5 / 3 * tI) tout + (𝔫.C₁₀ * E₀ * 𝔫.εf * ((R₀.L : ℝ) ^ C.eM) ^ 𝔫.q + ε₂)) (by positivity)
  rw [(S ω₀).linSize_pi hj hX] at k4
  exact k.congr (fun _ => rfl) (add_le_add_left (add_le_add_left (add_le_add_left (add_le_add_right
    ((Finset.sum_congr (Finset.ext fun Y' => by simp only [Finset.mem_filter]) fun _ _ => rfl).trans_le k4) _) _) _) _)

end CoreLean.WilsonLoop

end
