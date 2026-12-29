module

public import CoreLean.WilsonLoop.Core.DensityStepSets
public import CoreLean.WilsonLoop.Core.DensityGammaNums
public import CoreLean.WilsonLoop.Core.StepBoundarySum

@[expose] public section

/-!
# One bound for the numbers `P(X)` of a family of steps

Core (`BALABAN_CORE.tex`), the proof of `thm:step-density`: the seven terms of `P(X)` with the numbers `PartsNums` have together the bound `(E₀^{new} + 6β)e^{-κd(X)}`. The determinants and the
constants `𝖹` have at most the share `E₀^{new}`, the constant of the new regular terms, and each of the other terms is small.

* `HasPart.densityPolymer_sum`: **the bound.**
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
  {ρr : RefNumbers} {α₀ α₁ E₀ εf εf' : ℝ} {𝔫 : FluctNums}
  (𝒱 : LAPots (𝔫.withThreshold εf) (S ω₀).P.hG R₀ P₀ ν κ mm H.cubeTest.a₀v H.cubeTest.a₁v B₃ εBF cloc C.k n C.eM ρr α₀ α₁ E₀)
  (𝒞 : StepCouplings ρr ((hstF ω₀).toStepGeometry hLR Q hQ OD hNt) α₀ α₁ E₀)
  {F : WalkNums} {hj : n < (S ω₀).seqDom.k} {hmw' : 𝔫.mw ≤ (oldSeq (S ω₀).seqDom n).mM} {hC : RetainedBaseCells (oldSeq (S ω₀).seqDom n) 𝔫.mw}
  {Bv κp c₁₂ C₁₉ a₃ a₅ αb C₁₇ : ℝ}
  (O : StepObjs (S ω₀).P.hG 𝔫.rM F (S := ((hstF ω₀).toStepGeometry hLR Q hQ OD hNt).S) hj hmw' hC ((hstF ω₀).toStepGeometry hLR Q hQ OD hNt).ΩD
    ((hstF ω₀).toStepGeometry hLR Q hQ OD hNt).Q ((hstF ω₀).toStepGeometry hLR Q hQ OD hNt).D.U 𝔫.γ Bv κp c₁₂ C₁₉ a₃ a₅ αb C₁₇)
  {Λ : Finset (C.r (n + 1) hk).Idx} {Λ₀ Λ' : Finset (scaleGrid (S ω₀).seqDom (n + 1)).Idx} (X : Finset (C.pi (n + 1) hk).Idx)
  (h : t.IsDensityTerm c Dc Sp) (hL : 15 ≤ C.L) (hRn : 11 ≤ C.R (n + 1))
  (hΩ : DistGE (8 * (C.M * C.R (n + 1) * C.L ^ (n + 1))) ((t.label.step σ (S ω₀).hLR).toDomainSeq.Ω (n + 1)) (t.label.Z n))
  (lam : FinerIdx (S := (S ω₀).seqDom) (Nat.le_of_succ_le hj) ⊕ {r // r ∈ t.label.relics} → ℝ) (Ωb : ℕ → Finset (Site (SequenceAverages.N0 (S ω₀).seqDom)))
  [Fact ((S ω₀).seqDom.IsWide (S ω₀).seqDom.collarDomain)] (A : ActStep (S ω₀).P.hG 𝔫.rM 𝔫.F hj hmw' hC (S ω₀).seqDom.collarDomain 𝔫.γ 𝔫.CD)
  {pa : Ωs → t.Pending} {Fl : Ωs → ScaleForms N (SequenceAverages.N0 (S ω₀).seqDom)} {hb : Ωs → Fin (n + 1) → Form1 N (SequenceAverages.N0 (S ω₀).seqDom)}
  {A' : ∀ ω, σ.outerBonds Λ → LieSpace (S ω).P.hG}
  {D : Ωs → StepData (S ω₀).P.hG (S ω₀).seqDom H.cubeTest.a₀v H.cubeTest.a₁v B₃ εBF ((hstF ω₀).toStepGeometry hLR Q hQ OD hNt).W} (hD : ∀ ω, B₃ * (D ω).ε₁ ≤ cloc) {γ' Bv' κp' c₁₂' C₁₉' αb' C₁₇' : ℝ}
  (O' : ∀ ω, StepObjs (S ω₀).P.hG 𝔫.rM F (S := ((hstF ω₀).toStepGeometry hLR Q hQ OD hNt).S) hj hmw' hC ((hstF ω₀).toStepGeometry hLR Q hQ OD hNt).ΩD
      ((hstF ω₀).toStepGeometry hLR Q hQ OD hNt).Q (D ω).U γ' Bv' κp' c₁₂' C₁₉' a₃ a₅ αb' C₁₇')
  {βd θ K₁ K₂ c₀ αm βF ts Ef t₀ n' γ₀ E y τ : ℝ} {Kb : ℕ → ℝ} {𝒜r : Set (RepArgs N (SequenceAverages.N0 (S ω₀).seqDom) (n + 1))} {Sb : ℕ → Set (Fin 4 × Site C.size)}
  {δ : Fin (n + 1) → ℝ} {An : Finset (Site (SequenceAverages.N0 (S ω₀).seqDom))}
  {rr R : ℝ} {𝒬 : Set (PairOn N ((S ω₀).termSites (C.R (n + 1) / 8 + 1) X))}

set_option quotPrecheck false in
set_option hygiene false in
local notation "DDs" => boundedArgs (S ω₀).P.hG (S ω₀).seqDom ((S ω₀).fieldZone (C.R (n + 1) / 8 + 1) X) ((S ω₀).formZone (C.R (n + 1) / 8 + 1) X) βd t₀ n' γ₀ θ ((S ω₀).outerRecs Λ hmw' hC) δ 𝒞.g (K₁ * E) (K₂ * E) (Fin.last n) ((S ω₀).nearRecs Λ hmw' hC) ((S ω₀).oldTermsDomain (hj := hj) (S ω₀).P.hG h hL hRn hΩ lam Ωb X c₀ αm βF ts Ef Kb 𝒜r)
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

variable (hP : StepParts (𝔫.withThreshold εf) 𝒞 O Λ₀ (fun Y => coarseSet (S ω₀).seqDom hj Y ⊆ (X : Finset (stepGrid (S ω₀).seqDom hj).Idx))
    (fun Fl Y x => x.cutOuterFd (S ω₀).P.hG hmw' hC 𝒞.g (H.ϑ n).toReal {b | b ∈ (S ω₀).castBonds (S ω₀).boundaryBonds} ((S ω₀).castBonds ↑(C.fluctTestBonds hk σ.region))
      (bondsOf (S := (S ω₀).seqDom) (S ω₀).size_eq (σ.outerBonds Λ)) (S₀ (S ω₀).seqDom n (bStarO (S ω₀).seqDom n) Y) (Fin.last n) Fl)
    (t.action.rIdx t.label (t.label.step σ (S ω₀).hLR).toDomainSeq (Nat.le_of_succ_le hj)) (fun i => (t.action.rFam (t.label.step σ (S ω₀).hLR).toDomainSeq (Nat.le_of_succ_le hj) i).onPairs i.2) h.rIdx_reads
    (fun x => nearWeight ((t.label.step σ (S ω₀).hLR).toDomainSeq.Ω 1) (couplingWeight Dc.coupling t.action.cutoff n) (x.cast (t.label.step σ (S ω₀).hLR).toDomainSeq.size_eq_N0.symm))
    (TermAction.bdSet t.label (t.label.step σ (S ω₀).hLR).toDomainSeq (Nat.le_of_succ_le hj)) ((S ω₀).oldBoundaryTerm (hj := hj) (S ω₀).P.hG h hL hRn hΩ lam Ωb) ((S ω₀).innerSet Λ) ((S ω₀).termSites (C.R (n + 1) / 8 + 1) X) (((S ω₀).termSites (C.R (n + 1) / 8 + 1) X) ∩ (S ω₀).labelSites) ((S ω₀).readRecs Sb (C.R (n + 1) / 8 + 1) X) An DDs t₀ n' γ₀ (5 / 3 * E) y τ)
  (hle : G.carrier ≤ G.complexified) (hM : 1 ≤ C.eM) (hM6 : 6 ≤ (C.L : ℝ) ^ C.eM) (hκ : 1 ≤ κ) (hE₁ : 1 ≤ E₀) (ht : 0 < t₀) (hn : 0 < n') (hγ : 0 < γ₀) (hs : t₀ + n' + γ₀ ≤ 𝔫.cly)
  (hC₁₀ : 0 < 𝔫.C₁₀) (hεf : 0 < εf) (hΛ₀ : gset (S ω₀).seqDom (n + 1) Λ₀ = ((hstF ω₀).toStepGeometry hLR Q hQ OD hNt).Λ) (hΛ : Λ' ⊆ Λ₀) (hSb : (S ω₀).innerSet Λ ⊆ bStarO (S ω₀).seqDom n)
  (htI : 0 < E) (htout : 0 < y) (hε₂ : 0 ≤ τ) {free : Prop} (hfree : free → (t.label.step σ (S ω₀).hLR).bdRelics (Fin.last n) X = ∅)
  (hOa : ∀ ω, (S ω).OuterArgs Λ hmw' hC (Fin.last n) (Fl ω) (hb ω) (A' ω)) (hgS : ∀ ω, (S ω).g = 𝒞.g)
  (h3L : 3 * C.L ≤ C.L ^ 𝔫.mw) (hR8 : 8 ≤ (S ω₀).seqDom.R) (hlev : ∀ l, 4 * hS (S ω₀).seqDom + 4 ≤ nn (hS (S ω₀).seqDom) (S ω₀).seqDom.mT (S ω₀).seqDom.k l)
  (hargs : ∀ ω, BgArgs OD 𝒞.T (D ω).U) (hin : 𝒞.g * (5 / 3 * E) ≤ εf) (hout : 𝒞.g * y ≤ εf)
  (hiS : (S ω₀).innerSet Λ = innerBonds ((hstF ω₀).toStepGeometry hLR Q hQ OD hNt) Λ')
  (hAout : ∀ ω, Ao ω ∈ SmallFd G (bStarO (S ω₀).seqDom n \ innerBonds ((hstF ω₀).toStepGeometry hLR Q hQ OD hNt) Λ') y)

set_option quotPrecheck false in
set_option hygiene false in
local notation "SS" => stepSet (S ω₀).P.hG (S ω₀).seqDom (Y := ((S ω₀).termSites (C.R (n + 1) / 8 + 1) X)) (S ω₀).labelSites ((S ω₀).fieldZone (C.R (n + 1) / 8 + 1) X) ((S ω₀).formZone (C.R (n + 1) / 8 + 1) X) βd t₀ n' γ₀ θ ((S ω₀).outerRecs Λ hmw' hC) δ 𝒞.g (K₁ * E) (K₂ * E) (Fin.last n) ((S ω₀).nearRecs Λ hmw' hC) 𝒬 DDs

include hP hle hE₁ hC₁₀ hΛ₀ hΛ hSb hε₂ hfree hOa hgS h3L hR8 hlev hargs hiS hAout in
/-- **The numbers `P(X)` of a family of steps on the sets of a density, with one bound.** The numbers `β` are small shares; the constant is that of the new regular terms. -/
theorem HasPart.densityPolymer_sum {cA CA Cr cR Crr cJ cj Kj W c5' B2' c₂ β η ε' ϑ : ℝ} {Dd tt m : ℕ}
    (Pn : PartsNums 𝔫 N (Module.finrank ℝ (HS (S ω₀).P.hG)) C.L C.eM cA CA Cr κ E₀ K₁ K₂ cR Crr cJ Kj W c5' B2' c₂ β τ η ε' 𝒞.g ϑ E t₀ n' γ₀ θ (δ (Fin.last n)) y εf R (C.R (n + 1)))
    -- the ranges and the block sizes
    (hΛc : Λ ⊆ C.cascadeStart hk σ.region σ.R) (hΛ1 : Λ ⊆ Cubes.shrink 1 (σ.region : Finset _)) (hnew : σ.newΛ = Λ) (hrt : rr + diamC (walkSeq (S ω₀).seqDom n 𝔫.mw hmw' hC) 𝔫.F.RW ≤ tt)
    (htt1 : 1 ≤ tt) (htt : tt + 1 ≤ (C.R (n + 1) / 8 + 1) * (C.M * C.L)) (hm : m + 2 ≤ C.R (n + 1)) (hg' : C.eM + n ≤ C.mT + C.k) (hMw : (24 + 2 * 𝔫.F.RW) * C.L ^ 𝔫.mw * C.L ≤ C.L ^ C.eM)
    (hL49 : 49 ≤ C.L) (hM2 : 2 * C.L ≤ C.L ^ C.eM) (hSbn : Sb (n + 1) = (t.label.step σ (S ω₀).hLR).boundaryBonds (n + 1)) (hDd : Dd + 1 ≤ C.M * C.R (n + 1) * C.L) (hκ : kappaL ≤ κ)
    (hDd' : cR * C.R (n + 1) ≤ 𝔫.F.δI / 8 * Dd) (hrr : Real.exp (-(𝔫.F.δI / 16 * rr)) ≤ Crr * Real.exp (-(cR * C.R (n + 1))))
    (hb' : StepBg (S ω₀).P.hG (S ω₀).seqDom ((S ω₀).fieldZone (C.R (n + 1) / 8 + 1) X) ((S ω₀).formZone (C.R (n + 1) / 8 + 1) X) βd t₀ n' γ₀ θ ((S ω₀).outerRecs Λ hmw' hC) δ 𝒞.g (K₁ * E) (K₂ * E) (Fin.last n) ((S ω₀).nearRecs Λ hmw' hC) DDs Fl pa (fun ω => (D ω).U) hb) (hGc : IsClosed G.mats)
    (hAd : StepAdm ((S ω₀).fieldZone (C.R (n + 1) / 8 + 1) X) ((S ω₀).formZone (C.R (n + 1) / 8 + 1) X) βd t₀ n' γ₀ A ((S ω₀).boundZone (C.R (n + 1) / 8 + 1) X) R (n + 1)) (hRX : 32 * C.L ≤ 𝔫.F.RX + 9) (hγr : 0 ≤ 𝔫.F.γr)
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
    (hA : (Xf ω₀).A = A) (hU : (fun ω => ((hstF ω).toStepGeometry hLR Q hQ OD hNt).D.U) = fun ω => (D ω).U) (hX : Cubes.IsConn X)
    -- the terms of the Jacobians and of the weights
    {vR vW : Ωs → Finset A.cubes.Idx → ℂ}
    (h₃ : HasPart G (S ω₀).labelSites ((S ω₀).readRecs Sb (C.R (n + 1) / 8 + 1) X) An SS Fl pa (fun ω => (PairOn.ofCurrent (aC (S ω₀).seqDom) (S ω₀).P.hG ((S ω₀).termSites (C.R (n + 1) / 8 + 1) X) (D ω).U, 1, hb ω)) free (fun ω => ((S ω).jacobianFactorPolymer X : ℂ))
      (64 * ((C.L : ℝ) ^ C.eM) ^ 4 * ((Module.finrank ℝ (JacReal.VR (S ω₀).P.hG) : ℝ) / 3) * Real.exp (15 * (9 / 8 * κ)) * Real.exp (-(9 / 8 * κ * linearSize (S ω₀).seqDom (n + 1) (gset (S ω₀).seqDom (n + 1) X)))))
    (h₅ : HasPart G (S ω₀).labelSites ((S ω₀).readRecs Sb (C.R (n + 1) / 8 + 1) X) An SS Fl pa (fun ω => (PairOn.ofCurrent (aC (S ω₀).seqDom) (S ω₀).P.hG ((S ω₀).termSites (C.R (n + 1) / 8 + 1) X) (D ω).U, 1, hb ω)) free (fun ω => A.remainderTerm (stepGrid (S ω₀).seqDom hj) (vR ω) X)
      (β * Real.exp (-(23 / 20 * κ * (C.pi (n + 1) hk).linSize X))))
    (h₆ : HasPart G (S ω₀).labelSites ((S ω₀).readRecs Sb (C.R (n + 1) / 8 + 1) X) An SS Fl pa (fun ω => (PairOn.ofCurrent (aC (S ω₀).seqDom) (S ω₀).P.hG ((S ω₀).termSites (C.R (n + 1) / 8 + 1) X) (D ω).U, 1, hb ω)) free (fun ω => A.remainderTerm (stepGrid (S ω₀).seqDom hj) (vW ω) X)
      (β * Real.exp (-(23 / 20 * κ * (C.pi (n + 1) hk).linSize X))))
    (h₇ : HasPart G (S ω₀).labelSites ((S ω₀).readRecs Sb (C.R (n + 1) / 8 + 1) X) An SS Fl pa (fun ω => (PairOn.ofCurrent (aC (S ω₀).seqDom) (S ω₀).P.hG ((S ω₀).termSites (C.R (n + 1) / 8 + 1) X) (D ω).U, 1, hb ω)) free (fun ω => ((S ω).jacobianPolymer Λ (A' ω) X : ℂ))
      (((S ω₀).jacobianBonds X).card * (cj * Module.finrank ℝ (GaugeGroup.LieSpace (S ω₀).P.hG) * δ (Fin.last n) / ϑ)))
    (hcj : 0 ≤ cj) (hKj : 8 * ((C.L : ℝ) ^ (C.eM + 1)) ^ 4 * (cj * Module.finrank ℝ (GaugeGroup.LieSpace (S ω₀).P.hG)) ≤ Kj) :
    HasPart G (S ω₀).labelSites ((S ω₀).readRecs Sb (C.R (n + 1) / 8 + 1) X) An SS Fl pa (fun ω => (PairOn.ofCurrent (aC (S ω₀).seqDom) (S ω₀).P.hG ((S ω₀).termSites (C.R (n + 1) / 8 + 1) X) (D ω).U, 1, hb ω)) free (fun ω => (S ω).stepPolymer Λ A (fun X => A.innerE ((S ω).innerSet Λ) rr Finset.univ (D ω).U (w₂ ω) (f₂ ω) htI (hP₂ ω) (l ω) (X : Finset (stepGrid (S ω₀).seqDom hj).Idx))
        (fun X => (Xf ω).detPolymer hBr X) Λ₀ Λ' (fun Y' => Vb ω Y' (Ao ω)) (fun Y' => Vr ω Y' (Ao ω))
        (fun Y' => A.tailOuterPot ((S ω₀).innerSet Λ) rr Y' ⟨(D ω).U, 0, 0, _root_.CoreLean.current (aC (walkSeq (S ω₀).seqDom n 𝔫.mw hmw' hC)) (S ω₀).P.hG (D ω).U⟩ (outerDataAt S ω₀ A A' ω))
        (vR ω) (vW ω) (A' ω) X)
      ((Real.exp (2 * κ) * stepE₀ 𝔫.F (Module.finrank ℝ (JacReal.VR (S ω₀).P.hG)) C.L C.eM κ + 6 * β) * Real.exp (-(9 / 8 * κ * (C.pi (n + 1) hk).linSize X))) := by
  have hκe : (2 : ℝ) ^ 15 ≤ κ := hκ
  have hl2 := Real.log_two_lt_d9
  have hκC : 5 * (kappaC + 1) ≤ κ := by unfold kappaC; linarith only [hκe, hl2]
  have hκ1 : 1 ≤ κ := le_trans (by norm_num) hκe
  have hκ₂ : 10 * PolymerGrid.kappa2 ≤ κ := by unfold PolymerGrid.kappa2; linarith only [hκe, hl2]
  have hκM1 : 2 ^ 17 * (3 * (4 / 5 * κ + 1)) ≤ 𝔫.F.δI * (C.L : ℝ) ^ C.eM := le_trans (by linarith only [hκe]) hκM
  have hκM2 : 2 ^ 17 * (3 * (4 / 5 * κ + 1 + kappaC)) ≤ 𝔫.F.δI * (C.L : ℝ) ^ C.eM := le_trans (by unfold kappaC; linarith only [hκe, hl2]) hκM
  have hM : 1 ≤ C.eM := Nat.one_le_iff_ne_zero.2 fun h0 => by rw [h0, pow_zero] at hM2; omega
  have hM6 : 6 ≤ (C.L : ℝ) ^ C.eM := by exact_mod_cast (show 6 ≤ C.L ^ C.eM by omega)
  obtain ⟨I, ⟨E₁, k1, k2, k3, k4, k5⟩, k6⟩ := Pn.inner (S := (S ω₀).seqDom) (T := walkSeq (S ω₀).seqDom n 𝔫.mw hmw' hC) (Dd := Dd) (rr := rr) rfl rfl rfl rfl hDd' hrr
  have hLR' : ((R₀.L : ℝ) ^ C.eM) = (C.L : ℝ) ^ C.eM := by rw [hLR]
  have k := HasPart.densityPolymer_sets (𝔫' := 𝔫.withThreshold εf') S ω₀ hstF hLR Q hQ OD hNt 𝒱 𝒞 O X h hL hRn hΩ lam Ωb A hD O' hP hle hM hM6 hκ1 hE₁ Pn.t₀_pos Pn.n'_pos Pn.γ₀_pos Pn.cly hC₁₀ Pn.εf_pos hΛ₀ hΛ hSb htI Pn.y_pos hε₂
    hfree hOa hgS h3L hR8 hlev hargs Pn.in_le Pn.out_le hiS hAout hΛc hΛ1 hnew hrt htt1 htt hm hg' hMw hL49 hM2 hSbn hDd hκC hb' hGc Pn.δ_lt.le Pn.δ_pos.le hAd hRX hγr I hκM1 hκ₂ k1 le_rfl k2
    (hLR'.symm ▸ k3) (hLR'.symm ▸ k4) (hLR'.symm ▸ k5) h₂ hP₂ hl hq hf Pn.R_ge le_rfl hκM2 hinΛ Xf hBr hA hU hX h₃ h₅ h₆ h₇
  -- the constants of the determinants and of the numbers `𝖹`
  obtain ⟨dV, hdV⟩ : ∃ dV : ℝ, dV = (Module.finrank ℝ (JacReal.VR (S ω₀).P.hG) : ℝ) := ⟨_, rfl⟩
  have hdV0 : 0 ≤ dV := by rw [hdV]; positivity
  have hdet : 3 * ((Xf ω₀).det Br hBr).Cdet (S ω₀).P.hG ≤ stepE₀ 𝔫.F (Module.finrank ℝ (JacReal.VR (S ω₀).P.hG)) C.L C.eM κ := (le_max_left _ _).trans (le_max_right _ _)
  have hZ : 3 * (64 * ((C.L : ℝ) ^ C.eM) ^ 4 * (dV / 3) * Real.exp (15 * κ)) ≤ stepE₀ 𝔫.F (Module.finrank ℝ (JacReal.VR (S ω₀).P.hG)) C.L C.eM κ := by
    refine le_trans ?_ ((le_max_right _ _).trans (le_max_right _ _))
    rw [← hdV]
    have h1 : ((C.L : ℝ) ^ C.eM) ^ 4 ≤ (((C.L ^ C.eM : ℕ) : ℝ) + 1) ^ 4 := pow_le_pow_left₀ (by positivity) (by push_cast; linarith) 4
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 64 * dV * Real.exp (15 * κ))
    have h3 : 0 ≤ dV * (((C.L ^ C.eM : ℕ) : ℝ) + 1) ^ 4 * Real.exp (15 * κ) := by positivity
    linarith only [h2, h3]
  have hSe : stepE₀ 𝔫.F (Module.finrank ℝ (JacReal.VR (S ω₀).P.hG)) C.L C.eM κ ≤ Real.exp (2 * κ) * stepE₀ 𝔫.F (Module.finrank ℝ (JacReal.VR (S ω₀).P.hG)) C.L C.eM κ :=
    le_mul_of_one_le_left (zero_le_one.trans (le_max_left _ _)) (Real.one_le_exp (by linarith only [hκ1]))
  have hZ' : 3 * (64 * ((C.L : ℝ) ^ C.eM) ^ 4 * (dV / 3) * Real.exp (15 * (9 / 8 * κ))) ≤ Real.exp (2 * κ) * stepE₀ 𝔫.F (Module.finrank ℝ (JacReal.VR (S ω₀).P.hG)) C.L C.eM κ := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hZ (Real.exp_pos (2 * κ)).le)
    have h1 : Real.exp (15 * (9 / 8 * κ)) ≤ Real.exp (2 * κ) * Real.exp (15 * κ) := by
      rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith only [hκ1])
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 3 * (64 * ((C.L : ℝ) ^ C.eM) ^ 4 * (dV / 3)))
    linarith only [h2]
  have hCd0 : 0 ≤ ((Xf ω₀).det Br hBr).Cdet (S ω₀).P.hG := by
    have hC : 0 ≤ ((Xf ω₀).det Br hBr).C := 𝔫.F.CL_nonneg
    unfold PairTerms.DetData.Cdet countND
    positivity
  have hS0 : 1 ≤ stepE₀ 𝔫.F (Module.finrank ℝ (JacReal.VR (S ω₀).P.hG)) C.L C.eM κ := le_max_left _ _
  have hβ0 : 0 ≤ β := (mul_nonneg ((by positivity : (0 : ℝ) ≤ 8 * ((C.L : ℝ) ^ (C.eM + 1)) ^ 4 * (cj * Module.finrank ℝ (GaugeGroup.LieSpace (S ω₀).P.hG))).trans hKj) (div_nonneg Pn.δ_pos.le Pn.ϑ_pos.le)).trans Pn.jac_le
  obtain ⟨av, hav⟩ : ∃ av : ℝ, av = cj * Module.finrank ℝ (GaugeGroup.LieSpace (S ω₀).P.hG) * δ (Fin.last n) / ϑ := ⟨_, rfl⟩
  have hav0 : 0 ≤ av := by rw [hav]; exact div_nonneg (mul_nonneg (by positivity) Pn.δ_pos.le) Pn.ϑ_pos.le
  have hJ : 8 * ((C.L : ℝ) ^ (C.eM + 1)) ^ 4 * av ≤ β := by
    refine le_trans (le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_right hKj (div_nonneg Pn.δ_pos.le Pn.ϑ_pos.le))) Pn.jac_le
    rw [hav]
    ring
  rw [← hdV, ← hav] at k
  have hc := Pn.act_le
  have k7 := (S ω₀).newBoundary_sum_le hX (A := ∅) (κ := κ) (κ' := 9 / 8 * κ) (κ₁ := ((Xf ω₀).det Br hBr).κ₁) (κE := 9 / 8 * κ + 1) (κR := 9 / 8 * κ) (a := av) (E₀ := 0) (ϱ := 0) (βC := 0) (bC := fun _ => 0) (β₄ := 2 * β) (β₅ := β) (β₆ := β)
    (e₁ := 2 ^ 11 * PolymerGrid.C7 * epsHm cA E₀ ε' κ (S ω₀).seqDom.L (((S ω₀).seqDom.L : ℝ) ^ (S ω₀).seqDom.mM) E (thM 𝔫.F N Cr (((S ω₀).seqDom.L : ℝ) ^ (S ω₀).seqDom.mM) η))
    (Cd := ((Xf ω₀).det Br hBr).Cdet (S ω₀).P.hG) (B₀ := Real.exp (2 * κ) * stepE₀ 𝔫.F (Module.finrank ℝ (JacReal.VR (S ω₀).P.hG)) C.L C.eM κ + 6 * β) (by linarith only [hκ1]) (by linarith only [hκ1])
    (show 9 / 8 * κ ≤ 23 / 20 * κ + 2 - 2 by linarith only [hκ1]) le_rfl le_rfl
    (mul_nonneg (mul_nonneg (by norm_num) PolymerGrid.C7_pos.le) (epsHm_nonneg (E₀ := E₀) I.const I.cond _)) hCd0 (by linarith only [hβ0]) hβ0 hβ0 le_rfl hav0 le_rfl le_rfl
    (le_refl (64 * ((C.L : ℝ) ^ C.eM) ^ 4 * (dV / 3) * Real.exp (15 * (9 / 8 * κ)) * _)) (mul_le_mul_of_nonneg_right k6 (Real.exp_pos _).le) le_rfl le_rfl le_rfl
    (by rw [Finset.sum_const_zero, zero_mul]) (by
      have hc' : 2 ^ 11 * PolymerGrid.C7 * epsHm cA E₀ ε' κ (S ω₀).seqDom.L (((S ω₀).seqDom.L : ℝ) ^ (S ω₀).seqDom.mM) E (thM 𝔫.F N Cr (((S ω₀).seqDom.L : ℝ) ^ (S ω₀).seqDom.mM) η) ≤ β := hc
      linarith only [hc', hdet, hZ', hJ, hS0, hSe])
  rw [Finset.sum_const_zero, add_zero, zero_mul, mul_zero, add_zero, zero_mul, add_zero] at k7
  refine k.congr (fun _ => rfl) ?_
  rw [hLR']
  exact k7.trans_eq (by rw [neg_mul])

end CoreLean.WilsonLoop

end
