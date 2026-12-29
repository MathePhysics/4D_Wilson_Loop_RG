module

public import CoreLean.WilsonLoop.Core.DensityStepSum
public import CoreLean.WilsonLoop.Core.StepOuterSmall
public import CoreLean.WilsonLoop.Core.StepZones

@[expose] public section

/-!
# The numbers `P(X)` of a family of steps at the backgrounds of a density

Core (`BALABAN_CORE.tex`), the proof of `thm:step-density`: the outer fields of the steps are small, the arguments of the new boundary term are admissible for the walks, and the two Jacobian
terms are parts of it. With these facts the bound `(E₀^{new} + 6β)e^{-κd(X)}` holds for one step whose numbers are `PartsNums`.

* `jacConst`, `jacFactorConst`, `admRad`, `admDer`, `admExp`: the constants of the Jacobian terms and of the admissibility, which are fixed before the block sizes.
* `HasPart.densityPolymer_step`: **the numbers `P(X)` with the fields of a density.**
-/

universe u v

open Set Filter

open scoped Classical Matrix Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean.WilsonLoop

open RetainedUnit Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge RetainedVariational MultiscaleAverages
  LatticePaths RelativeAverage AxialReference WalkLocal BlockFormDirichlet PairConcrete RemainderLocal BlockPaths
  AverageHolo ParamExp WalkFamilies WalkBridge RetainedSmallField SequenceOperators RetainedAdmissiblePair
open Cubes CubeGrid Blocks

open GaugeGroup GaugeGroup.LieSpace WalkFamilies.ActStep Contracted Contracted.Grid GridMaps

/-- The number of `HasPart.exists_jacobianPolymer`, the bound of the Jacobian of the boundary fields. -/
def jacConst : ℝ := (HasPart.exists_jacobianPolymer.{v, u}).choose

theorem jacConst_pos : 0 < jacConst.{u, v} := (HasPart.exists_jacobianPolymer.{v, u}).choose_spec.1

section Constants

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] [ConnectedSpace G.carrier] (hG : G.LieInput) (R₀ : SeqDom) (hR₀ : 28 ≤ R₀.L)

/-- The number of `HasPart.exists_jacobianFactorPolymer`, the bound of the parameters of the walks for the constants `𝖹`. -/
def jacFactorConst : ℝ :=
  (HasPart.exists_jacobianFactorPolymer.{u, v} hG G.isClosed_mats G.isConnected_carrier (hS R₀) (by have := SequenceAverages.L_eq (S := R₀); omega)).choose

theorem jacFactorConst_pos : 0 < jacFactorConst.{u, v} hG R₀ hR₀ :=
  (HasPart.exists_jacobianFactorPolymer.{u, v} hG G.isClosed_mats G.isConnected_carrier (hS R₀) (by have := SequenceAverages.L_eq (S := R₀); omega)).choose_spec.1

/-- The number `c₅'` of `exists_stepAdm`, the bound of the regularity. -/
def admRad : ℝ := (exists_stepAdm G hG G.isClosed_mats G.isConnected_carrier R₀ hR₀).choose

/-- The number `B₂'` of `exists_stepAdm`, the constant of the derivatives. -/
def admDer : ℝ := (exists_stepAdm G hG G.isClosed_mats G.isConnected_carrier R₀ hR₀).choose_spec.choose

/-- The exponent `m₁` of `exists_stepAdm`, the lower bound of the reach of the walks. -/
def admExp : ℕ := (exists_stepAdm G hG G.isClosed_mats G.isConnected_carrier R₀ hR₀).choose_spec.choose_spec.choose

theorem admRad_pos : 0 < admRad hG R₀ hR₀ := (exists_stepAdm G hG G.isClosed_mats G.isConnected_carrier R₀ hR₀).choose_spec.choose_spec.choose_spec.1

theorem admDer_nonneg : 0 ≤ admDer hG R₀ hR₀ := (exists_stepAdm G hG G.isClosed_mats G.isConnected_carrier R₀ hR₀).choose_spec.choose_spec.choose_spec.2.1

end Constants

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
  {Λ : Finset (C.r (n + 1) hk).Idx} {Λ₀ Λ' : Finset (scaleGrid (S ω₀).seqDom (n + 1)).Idx} (X : Finset (C.pi (n + 1) hk).Idx)
  (h : t.IsDensityTerm c Dc Sp) (hL : 15 ≤ C.L) (hRn : 11 ≤ C.R (n + 1))
  (hΩ : DistGE (8 * (C.M * C.R (n + 1) * C.L ^ (n + 1))) ((t.label.step σ (S ω₀).hLR).toDomainSeq.Ω (n + 1)) (t.label.Z n))
  (lam : FinerIdx (S := (S ω₀).seqDom) (Nat.le_of_succ_le hj) ⊕ {r // r ∈ t.label.relics} → ℝ) (Ωb : ℕ → Finset (Site (SequenceAverages.N0 (S ω₀).seqDom)))
  [Fact ((S ω₀).seqDom.IsWide (S ω₀).seqDom.collarDomain)] (A : ActStep (S ω₀).P.hG 𝔫.rM 𝔫.F hj hmw' hC (S ω₀).seqDom.collarDomain 𝔫.γ 𝔫.CD)
  {pa : Ωs → t.Pending} {Fo Ho : Ωs → ScaleForms N C.size} {Fl : Ωs → ScaleForms N (SequenceAverages.N0 (S ω₀).seqDom)} {hb : Ωs → Fin (n + 1) → Form1 N (SequenceAverages.N0 (S ω₀).seqDom)}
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
  (hgS : ∀ ω, (S ω).g = 𝒞.g)
  (h3L : 3 * C.L ≤ C.L ^ 𝔫.mw) (hR8 : 8 ≤ (S ω₀).seqDom.R) (hlev : ∀ l, 4 * hS (S ω₀).seqDom + 4 ≤ nn (hS (S ω₀).seqDom) (S ω₀).seqDom.mT (S ω₀).seqDom.k l)
  (hargs : ∀ ω, BgArgs OD 𝒞.T (D ω).U) (hin : 𝒞.g * (5 / 3 * E) ≤ εf) (hout : 𝒞.g * y ≤ εf)
  (hiS : (S ω₀).innerSet Λ = innerBonds ((hstF ω₀).toStepGeometry hLR Q hQ OD hNt) Λ')

set_option quotPrecheck false in
set_option hygiene false in
local notation "SS" => stepSet (S ω₀).P.hG (S ω₀).seqDom (Y := ((S ω₀).termSites (C.R (n + 1) / 8 + 1) X)) (S ω₀).labelSites ((S ω₀).fieldZone (C.R (n + 1) / 8 + 1) X) ((S ω₀).formZone (C.R (n + 1) / 8 + 1) X) βd t₀ n' γ₀ θ ((S ω₀).outerRecs Λ hmw' hC) δ 𝒞.g (K₁ * E) (K₂ * E) (Fin.last n) ((S ω₀).nearRecs Λ hmw' hC) 𝒬 DDs

include hP hle hE₁ hC₁₀ hΛ₀ hΛ hSb hε₂ hfree hgS h3L hR8 hlev hargs hiS in
/-- **The numbers `P(X)` of a family of steps at the backgrounds of a density.** The outer fields, the admissibility of the
arguments, and the two Jacobian terms are supplied from the fields of the density; the terms of the weights `ℜ`, `𝔚` come from `exists_gamma_uncutTerms`. -/
theorem HasPart.densityPolymer_step [ConnectedSpace G.carrier] (hR₀ : 28 ≤ R₀.L) {cA CA Cr cR Crr Kj c₂ β η ε' ϑ : ℝ} {Dd tt m : ℕ}
    (Pn : PartsNums 𝔫 N (Module.finrank ℝ (HS (S ω₀).P.hG)) C.L C.eM cA CA Cr κ E₀ K₁ K₂ cR Crr jacConst.{u, 0} Kj
      ((2 * 𝔫.F.RW + 20) * C.L * (C.L : ℝ) ^ 𝔫.mw + 2 * (C.L : ℝ) ^ admExp (S ω₀).P.hG R₀ hR₀) (admRad (S ω₀).P.hG R₀ hR₀) (admDer (S ω₀).P.hG R₀ hR₀) c₂ β τ η ε' 𝒞.g ϑ E t₀ n' γ₀ θ (δ (Fin.last n)) y εf R (C.R (n + 1)))
    -- the ranges and the block sizes
    (hΛc : Λ ⊆ C.cascadeStart hk σ.region σ.R) (hΛ1 : Λ ⊆ Cubes.shrink 1 (σ.region : Finset _)) (hnew : σ.newΛ = Λ) (hrt : rr + diamC (walkSeq (S ω₀).seqDom n 𝔫.mw hmw' hC) 𝔫.F.RW ≤ tt)
    (htt1 : 1 ≤ tt) (htt : tt + 1 ≤ (C.R (n + 1) / 8 + 1) * (C.M * C.L)) (hm : m + 2 ≤ C.R (n + 1)) (hg' : C.eM + n ≤ C.mT + C.k) (hMw : (24 + 2 * 𝔫.F.RW) * C.L ^ 𝔫.mw * C.L ≤ C.L ^ C.eM)
    (hL49 : 49 ≤ C.L) (hM2 : 2 * C.L ≤ C.L ^ C.eM) (hSbn : Sb (n + 1) = (t.label.step σ (S ω₀).hLR).boundaryBonds (n + 1)) (hDd : Dd + 1 ≤ C.M * C.R (n + 1) * C.L) (hκ : kappaL ≤ κ)
    (hDd' : cR * C.R (n + 1) ≤ 𝔫.F.δI / 8 * Dd) (hrr : Real.exp (-(𝔫.F.δI / 16 * rr)) ≤ Crr * Real.exp (-(cR * C.R (n + 1))))
    (hb' : StepBg (S ω₀).P.hG (S ω₀).seqDom ((S ω₀).fieldZone (C.R (n + 1) / 8 + 1) X) ((S ω₀).formZone (C.R (n + 1) / 8 + 1) X) βd t₀ n' γ₀ θ ((S ω₀).outerRecs Λ hmw' hC) δ 𝒞.g (K₁ * E) (K₂ * E) (Fin.last n) ((S ω₀).nearRecs Λ hmw' hC) DDs Fl pa (fun ω => (D ω).U) hb) (hGc : IsClosed G.mats)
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
    (hA : (Xf ω₀).A = A) (hU : (fun ω => ((hstF ω).toStepGeometry hLR Q hQ OD hNt).D.U) = fun ω => (D ω).U) (hX : Cubes.IsConn X)
    -- the walks of the fluctuation integral
    (hcG' : 0 < 𝔫.F.cGam') (hcG : 𝔫.F.cGam' ≤ 𝔫.F.cGam) (hcE : 𝔫.F.cGam ≤ 𝔫.F.cE) (hcu : 𝔫.F.cE ≤ 𝔫.F.ccube) (hc48 : 𝔫.F.ccube ≤ 1 / 48) (hcJ : 𝔫.F.cGam ≤ jacFactorConst.{u, 0} (S ω₀).P.hG R₀ hR₀)
    (hγF : 0 < 𝔫.γ) (hβF : 0 < 𝔫.F.β) (hβd : 𝔫.F.β ≤ βd) (hβ1 : βd < 1) (hMT : 10 * C.L ^ C.eM < C.L ^ C.mT) (hm₁ : 6 * C.L * (21 * C.L) * C.L ^ admExp (S ω₀).P.hG R₀ hR₀ ≤ C.L ^ 𝔫.mw)
    -- the forms of the steps
    (hFl : Fl = fun ω l => Form1.cast (t.label.step σ (S ω₀).hLR).toDomainSeq.size_eq_N0 (Fo ω l)) (hHb : hb = fun ω (l : Fin (n + 1)) => Form1.cast (t.label.step σ (S ω₀).hLR).toDomainSeq.size_eq_N0 (Ho ω (l + 1)))
    (hFo : ∀ ω, Fo ω (n + 1) = CoreTerm.fluctForm hk (σ.outerBonds Λ) (A' ω)) (hHo : ∀ ω, Ho ω (n + 1) = (t.label.step σ (S ω).hLR).stepBoundaryField (S ω).P n hk (S ω).background)
    (hmem : ∀ ω, ∀ b ∈ (S ω).boundaryBonds, (t.label.step σ (S ω).hLR).toDomainSeq.covariantBoundaryField (S ω).P.toBoundaryNumbers
      ((t.label.step σ (S ω).hLR).boundaryRegion n) n hk (S ω).background b ∈ G.lie) (hg0 : 0 < 𝒞.g) (hA64 : ∀ ω u, 𝒞.g * ‖val (A' ω u)‖ < 1 / 64) (hAK : ∀ ω u, ‖val (A' ω u)‖ ≤ K₂ * E)
    (hbf : ∀ ω b, ‖val ((S ω).boundaryField b)‖ ≤ δ (Fin.last n)) (hy : y = (1 + θ) * (K₂ * E + 5 * (𝒞.g⁻¹ * δ (Fin.last n)))) (hK₂ : 0 < K₂) (hϑ : ϑ = (H.ϑ n).toReal)
    -- the averages of the backgrounds
    (hrM : 𝔫.rM = avgHoloRadius H.cubeTest.r C.L) (hlev8 : 8 * hS (S ω₀).seqDom + 8 ≤ nn (hS (S ω₀).seqDom) (S ω₀).seqDom.mT (S ω₀).seqDom.k n)
    {τs : Ωs → CoordSetting G (r0 (hS (S ω₀).seqDom) (avgHoloRadius H.cubeTest.r (S ω₀).seqDom.L)) (hS (S ω₀).seqDom) (S ω₀).seqDom.mT (S ω₀).seqDom.k n}
    (hVref : ∀ ω, (τs ω).Vref = (Xf ω).avg) (hcs : ∀ ω c, c ∈ (τs ω).cset ↔ c ∈ cO (S ω₀).seqDom n)
    (hlink : ∀ ω, IsCoordinateLink ((t.label.stepSeq (S ω).hLR σ.region).cellNum_eq_nn hk) ((t.label.stepSeq (S ω).hLR σ.region).nn_toSeqDom_eq_L_mul_cellNum hk) (τs ω)
      (t.label.stepCoordinateSets (S ω).hLR σ.region) (S ω).stepReference.toConfig)
    -- the terms of the weights
    {vR vW : Ωs → Finset A.cubes.Idx → ℂ}
    (h₅ : HasPart G (S ω₀).labelSites ((S ω₀).readRecs Sb (C.R (n + 1) / 8 + 1) X) An SS Fl pa (fun ω => (PairOn.ofCurrent (aC (S ω₀).seqDom) (S ω₀).P.hG ((S ω₀).termSites (C.R (n + 1) / 8 + 1) X) (D ω).U, 1, hb ω)) free (fun ω => A.remainderTerm (stepGrid (S ω₀).seqDom hj) (vR ω) X)
      (β * Real.exp (-(23 / 20 * κ * (C.pi (n + 1) hk).linSize X))))
    (h₆ : HasPart G (S ω₀).labelSites ((S ω₀).readRecs Sb (C.R (n + 1) / 8 + 1) X) An SS Fl pa (fun ω => (PairOn.ofCurrent (aC (S ω₀).seqDom) (S ω₀).P.hG ((S ω₀).termSites (C.R (n + 1) / 8 + 1) X) (D ω).U, 1, hb ω)) free (fun ω => A.remainderTerm (stepGrid (S ω₀).seqDom hj) (vW ω) X)
      (β * Real.exp (-(23 / 20 * κ * (C.pi (n + 1) hk).linSize X))))
    (hKj : 8 * ((C.L : ℝ) ^ (C.eM + 1)) ^ 4 * (jacConst.{u, 0} * Module.finrank ℝ (GaugeGroup.LieSpace (S ω₀).P.hG)) ≤ Kj) :
    HasPart G (S ω₀).labelSites ((S ω₀).readRecs Sb (C.R (n + 1) / 8 + 1) X) An SS Fl pa (fun ω => (PairOn.ofCurrent (aC (S ω₀).seqDom) (S ω₀).P.hG ((S ω₀).termSites (C.R (n + 1) / 8 + 1) X) (D ω).U, 1, hb ω)) free (fun ω => (S ω).stepPolymer Λ A (fun X => A.innerE ((S ω).innerSet Λ) rr Finset.univ (D ω).U (w₂ ω) (f₂ ω) htI (hP₂ ω) (l ω) (X : Finset (stepGrid (S ω₀).seqDom hj).Idx))
        (fun X => (Xf ω).detPolymer hBr X) Λ₀ Λ' (fun Y' => Vb ω Y' (Ao ω)) (fun Y' => Vr ω Y' (Ao ω))
        (fun Y' => A.tailOuterPot ((S ω₀).innerSet Λ) rr Y' ⟨(D ω).U, 0, 0, _root_.CoreLean.current (aC (walkSeq (S ω₀).seqDom n 𝔫.mw hmw' hC)) (S ω₀).P.hG (D ω).U⟩ (outerDataAt S ω₀ A A' ω))
        (vR ω) (vW ω) (A' ω) X)
      ((Real.exp (2 * κ) * stepE₀ 𝔫.F (Module.finrank ℝ (JacReal.VR (S ω₀).P.hG)) C.L C.eM κ + 6 * β) * Real.exp (-(9 / 8 * κ * (C.pi (n + 1) hk).linSize X))) := by
  subst hFl hHb
  have hκe : (2 : ℝ) ^ 15 ≤ κ := hκ
  have hκ1 : 1 ≤ κ := le_trans (by norm_num) hκe
  have hδ0 := Pn.δ_pos
  have hL49' : 49 ≤ R₀.L := hLR ▸ hL49
  have hTS : (S ω₀).TermSets A Λ rr m hg' X ((S ω₀).termSites (C.R (n + 1) / 8 + 1) X) (S ω₀).labelSites ((S ω₀).boundZone (C.R (n + 1) / 8 + 1) X) ((S ω₀).fieldZone (C.R (n + 1) / 8 + 1) X)
      ((S ω₀).formZone (C.R (n + 1) / 8 + 1) X) ((S ω₀).outerRecs Λ hmw' hC (Fin.last n)) ((S ω₀).readRecs Sb (C.R (n + 1) / 8 + 1) X (Fin.last n)) :=
    (S ω₀).termSets A hΛc hΛ1 hnew hrt htt1 htt hm hg' hMw (le_trans (by norm_num) hL49) hM2 hSbn X
  -- the outer fields
  have hOa : ∀ ω, (S ω).OuterArgs Λ hmw' hC (Fin.last n) (fun l => Form1.cast (t.label.step σ (S ω₀).hLR).toDomainSeq.size_eq_N0 (Fo ω l))
      (fun l => Form1.cast (t.label.step σ (S ω₀).hLR).toDomainSeq.size_eq_N0 (Ho ω (l + 1))) (A' ω) := fun ω =>
    (S ω).outerArgs_of (A' ω) (F := Fo ω) (hf := Ho ω) (i := Fin.last n) (hFo ω) (hHo ω) (hmem ω) ((hgS ω).symm ▸ hg0) (fun u => (hgS ω).symm ▸ hA64 ω u) fun b => (hbf ω b).trans_lt Pn.δ_lt
  have hy' : K₂ * E + 5 * (𝒞.g⁻¹ * δ (Fin.last n)) < y := by
    have h1 : 0 < K₂ * E := mul_pos hK₂ Pn.E_pos
    have h2 : 0 < 𝒞.g⁻¹ * δ (Fin.last n) := mul_pos (inv_pos.2 hg0) hδ0
    have h3 : 0 < θ * (K₂ * E + 5 * (𝒞.g⁻¹ * δ (Fin.last n))) := mul_pos Pn.θ_pos (by linarith only [h1, h2])
    linarith only [hy, h3]
  have hAout : ∀ ω, Ao ω ∈ SmallFd G (bStarO (S ω₀).seqDom n \ innerBonds ((hstF ω₀).toStepGeometry hLR Q hQ OD hNt) Λ') y := fun ω => by
    have h1 := (hOa ω).outerField_mem_smallFd (hAK ω) (hbf ω) Pn.y_pos (by rw [hgS ω]; exact hy')
    rw [← hiS]
    exact h1
  -- the arguments are admissible for the walks
  have hΩ2 : (S ω₀).seqDom.Ω (n + 2) = ∅ := by
    change C.toScales.toTorus ((t.label.step σ (S ω₀).hLR).Ω (n + 2)) = ∅
    rw [(t.label.step σ (S ω₀).hLR).Ω_of_lt (n + 2) (Nat.lt_succ_self _)]
    exact Scales.toTorus_empty
  have hAd : StepAdm ((S ω₀).fieldZone (C.R (n + 1) / 8 + 1) X) ((S ω₀).formZone (C.R (n + 1) / 8 + 1) X) βd t₀ n' γ₀ A ((S ω₀).boundZone (C.R (n + 1) / 8 + 1) X) R (n + 1) :=
    (exists_stepAdm G (S ω₀).P.hG G.isClosed_mats G.isConnected_carrier R₀ hR₀).choose_spec.choose_spec.choose_spec.2.2 A hLR hΩ2 hMT hm₁ hcG' hcG hcE hcu hc48 hγF hβF hβd hβ1
      (isCubeUnion_readZone (S := (S ω₀).seqDom) hk.le _) ((t.label.step σ (S ω₀).hLR).isWalkSupport_support (Nat.succ_pos n) hk.le hMw) Pn.adm₁ (zero_le_one.trans Pn.R_ge) Pn.adm₂ Pn.adm₃ (n + 1)
  -- the constants `𝖹`
  have hR3 : 3 ≤ (S ω₀).seqDom.R := le_trans (by norm_num) hR8
  have h₃ := (HasPart.exists_jacobianFactorPolymer.{u, 0} (S ω₀).P.hG G.isClosed_mats G.isConnected_carrier (hS R₀) (by have := SequenceAverages.L_eq (S := R₀); omega)).choose_spec.2 S ω₀ hstF hLR Q hQ OD hNt
    hinΛ Xf hBr (An := An) (Rb := (S ω₀).readRecs Sb (C.R (n + 1) / 8 + 1) X) (𝒬 := 𝒬) (free := free) (by unfold hS; exact congrArg (fun m => (m - 1) / 2) hLR) hlev hlev8 hcJ hR3 hrM hVref hcs hlink
    (by rw [hU]; exact hb') Pn.δ_lt.le (SettingAdm.of_stepAdm (Xf ω₀) hBr hle Pn.R_ge (by rw [hA]; exact hAd)) X hTS.det_read
    fun c hc x hx => hTS.jac_mem c (Finset.mem_filter.1 hc).2.1 (Finset.mem_filter.1 hc).2.2 x hx
  have hs3 : (fun ω => ((PairOn.ofCurrent (aC (S ω₀).seqDom) (S ω₀).P.hG ((S ω₀).termSites (C.R (n + 1) / 8 + 1) X) ((hstF ω).toStepGeometry hLR Q hQ OD hNt).D.U, 1,
        fun (l : Fin (n + 1)) => Form1.cast (t.label.step σ (S ω₀).hLR).toDomainSeq.size_eq_N0 (Ho ω (l + 1))) : BdArgs N (SequenceAverages.N0 (S ω₀).seqDom) (n + 1) ((S ω₀).termSites (C.R (n + 1) / 8 + 1) X))) =
      fun ω => (PairOn.ofCurrent (aC (S ω₀).seqDom) (S ω₀).P.hG ((S ω₀).termSites (C.R (n + 1) / 8 + 1) X) (D ω).U, 1, fun (l : Fin (n + 1)) => Form1.cast (t.label.step σ (S ω₀).hLR).toDomainSeq.size_eq_N0 (Ho ω (l + 1))) :=
    funext fun ω => by rw [show ((hstF ω).toStepGeometry hLR Q hQ OD hNt).D.U = (D ω).U from congrFun hU ω]
  rw [hs3] at h₃
  -- the Jacobian of the boundary fields
  have h₇ : HasPart G (S ω₀).labelSites ((S ω₀).readRecs Sb (C.R (n + 1) / 8 + 1) X) An SS (fun ω l => Form1.cast (t.label.step σ (S ω₀).hLR).toDomainSeq.size_eq_N0 (Fo ω l)) pa
      (fun ω => (PairOn.ofCurrent (aC (S ω₀).seqDom) (S ω₀).P.hG ((S ω₀).termSites (C.R (n + 1) / 8 + 1) X) (D ω).U, 1, fun (l : Fin (n + 1)) => Form1.cast (t.label.step σ (S ω₀).hLR).toDomainSeq.size_eq_N0 (Ho ω (l + 1)))) free
      (fun ω => ((S ω).jacobianPolymer Λ (A' ω) X : ℂ)) (((S ω₀).jacobianBonds X).card * (jacConst.{u, 0} * Module.finrank ℝ (GaugeGroup.LieSpace (S ω₀).P.hG) * δ (Fin.last n) / ϑ)) :=
    (HasPart.exists_jacobianPolymer.{0, u}).choose_spec.2 (hG := (S ω₀).P.hG) S ω₀ (Λ := Λ) (F := Fo) (hf := Ho) (i := Fin.last n) (A' := A') (ϑ := ϑ) (g := 𝒞.g) (pa := pa) (An := An) (𝒬 := 𝒬) (free := free) (δ := δ) (j := n + 1) (Y := (S ω₀).termSites (C.R (n + 1) / 8 + 1) X)
    (W := (S ω₀).labelSites) (Yt := (S ω₀).fieldZone (C.R (n + 1) / 8 + 1) X) (Ys := (S ω₀).formZone (C.R (n + 1) / 8 + 1) X) (βd := βd) (t := t₀) (n' := n') (γ₀ := γ₀) (θ := θ) (φ₁ := K₁ * E) (φ₂ := K₂ * E)
    (Bo := (S ω₀).outerRecs Λ hmw' hC) (Rb := (S ω₀).readRecs Sb (C.R (n + 1) / 8 + 1) X) (Nb := (S ω₀).nearRecs Λ hmw' hC) (𝒟 := DDs) (U := fun ω => (D ω).U)
    hΛc hFo hHo hmem hgS hg0 hA64 hϑ Pn.ϑ_pos Pn.ϑ_le (fun ω b => (mul_le_mul_of_nonneg_left (hbf ω b) jacConst_pos.le).trans Pn.jac) hδ0.le Pn.jac X hTS.field_mem
  exact HasPart.densityPolymer_sum S ω₀ hstF hLR Q hQ OD hNt 𝒱 𝒞 O X h hL hRn hΩ lam Ωb A hD O' hP hle hE₁ hC₁₀ hΛ₀ hΛ hSb htI hε₂ hfree hOa hgS h3L hR8 hlev hargs hiS hAout Pn hΛc hΛ1 hnew hrt htt1
    htt hm hg' hMw hL49 hM2 hSbn hDd hκ hDd' hrr hb' hGc hAd hRX hγr hκM h₂ hP₂ hl hq hf hinΛ Xf hBr hA hU hX
    (h₃.congr (fun _ => rfl) (sum_const_Xc_le ((Xf ω₀).pset Br hBr) (κ := 9 / 8 * κ) (by linarith only [hκ1]) (by positivity))) h₅ h₆ h₇ jacConst_pos.le hKj

end CoreLean.WilsonLoop

end
