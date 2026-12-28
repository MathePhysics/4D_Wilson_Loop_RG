module

public import CoreLean.WilsonLoop.Core.DensityStepValue

@[expose] public section

/-!
# The properties of the potentials of a step which its boundary term uses

Core, `prop:inner-pairs` and `eq:outer-potentials`: the potentials of a step with the old terms of a density enter the exponent of the inner integral and, for the domains outside the inner region,
the outer potentials.

* `HistoryTests.BoundaryChangeStep.densityPot_isPot`: the potentials for the inner integral.
* `HistoryTests.BoundaryChangeStep.densityPot_potInvariant`: their invariance.
* `HistoryTests.BoundaryChangeStep.densityPot_isArgPotential_zero`: the potentials at the outer field.
* `HistoryTests.BoundaryChangeStep.densityArgs_pending`: the set of the arguments and the potentials do not depend on the pending variables away from the relic regions.
-/

open Set Filter

open scoped Classical Matrix Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean.WilsonLoop

open RetainedUnit Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge RetainedVariational MultiscaleAverages
  LatticePaths RelativeAverage AxialReference WalkLocal BlockFormDirichlet PairConcrete RemainderLocal BlockPaths
  AverageHolo ParamExp WalkFamilies WalkBridge RetainedSmallField SequenceOperators RetainedAdmissiblePair
open Cubes CubeGrid Blocks

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

variable [CompactSpace G.carrier] {C : CubeSystem} {H : HistoryTests C G} {n : ℕ} {hk : n < C.k} {eM₁ R₂ : ℕ}
  {t : CoreTerm C G n} {σ : t.label.StepChoice hk} {S : H.BoundaryChangeStep eM₁ R₂ σ} {c : DensityConstants C G} {Dc : DensityCouplings N C} {Sp : DensitySpaces N C}

namespace HistoryTests.BoundaryChangeStep

variable {R₀ : SeqDom} {P₀ : DerivedConstants S.P.hG R₀.L} {ν : SettingNumbers} {κ mm B₃ εBF cloc ε₁ : ℝ}
  (hst : S.W.IsStepSupport H.cubeTest.hr S.P.hG H.cubeTest.a₀v H.cubeTest.a₁v B₃ εBF cloc (Data.afterStep H.cubeTest.hr n hk S.V S.Vn) ε₁ n ν.mc ν.mw ν.RW
    S.seqDom.collarDomain) (hLR : C.L = R₀.L) (Q : PairSetting S.P.hG S.seqDom) (hQ : Q.HasNumbers P₀ ν κ)
  (OD : OldTermData S.seqDom n) (hNt : IsLeast {m : ℕ | ((C.L : ℝ) ^ m)⁻¹ ≤ mm} OD.Nt)
  {ρr : RefNumbers} {α₀ α₁ E₀ : ℝ} {𝔫 : FluctNums}
  (𝒱 : LAPots 𝔫 S.P.hG R₀ P₀ ν κ mm H.cubeTest.a₀v H.cubeTest.a₁v B₃ εBF cloc C.k n C.eM ρr α₀ α₁ E₀)
  (𝒞 : StepCouplings ρr (hst.toStepGeometry hLR Q hQ OD hNt) α₀ α₁ E₀)
  {rM : ℝ} {F : WalkNums} {hj : n < S.seqDom.k} {mw : ℕ} {hmw' : mw ≤ (oldSeq S.seqDom n).mM} {hC : RetainedBaseCells (oldSeq S.seqDom n) mw}
  {γ Bv κp c₁₂ C₁₉ a₃ a₅ αb C₁₇ : ℝ}
  (O : StepObjs S.P.hG rM F (S := (hst.toStepGeometry hLR Q hQ OD hNt).S) hj hmw' hC (hst.toStepGeometry hLR Q hQ OD hNt).ΩD
    (hst.toStepGeometry hLR Q hQ OD hNt).Q (hst.toStepGeometry hLR Q hQ OD hNt).D.U γ Bv κp c₁₂ C₁₉ a₃ a₅ αb C₁₇)
  (Λ : Finset (C.r (n + 1) hk).Idx) (Λ₀ : Finset (scaleGrid (hst.toStepGeometry hLR Q hQ OD hNt).S (n + 1)).Idx) (X : Finset (C.pi (n + 1) hk).Idx)
  (h : t.IsDensityTerm c Dc Sp) (hL : 15 ≤ C.L) (hRn : 11 ≤ C.R (n + 1))
  (hΩ : DistGE (8 * (C.M * C.R (n + 1) * C.L ^ (n + 1))) ((t.label.step σ S.hLR).toDomainSeq.Ω (n + 1)) (t.label.Z n))
  (lam : FinerIdx (S := S.seqDom) (Nat.le_of_succ_le hj) ⊕ {r // r ∈ t.label.relics} → ℝ) (Ωb : ℕ → Finset (Site (SequenceAverages.N0 S.seqDom)))

variable {Sb : Set (Bd S.seqDom n)} {Y₀ D₀ : Finset (Site (SequenceAverages.N0 S.seqDom))} {Rb : Fin (n + 1) → Set (Fin 4 × Site (SequenceAverages.N0 S.seqDom))}
  {An : Finset (Site (SequenceAverages.N0 S.seqDom))} {𝒟 : ScaleForms N (SequenceAverages.N0 S.seqDom) → t.Pending → Set (RepArgs N (SequenceAverages.N0 S.seqDom) (n + 1))}
  {t₀ n' γ₀ t₁ tout ε₂ : ℝ}

section Uses

variable {hst hLR Q hQ OD hNt 𝒱 𝒞 O Λ Λ₀ X h hL hRn hΩ lam Ωb}
  (hP : StepParts 𝔫 𝒞 O Λ₀ (fun Y => coarseSet S.seqDom hj Y ⊆ (X : Finset (stepGrid S.seqDom hj).Idx))
    (fun Fl Y x => x.cutOuterFd S.P.hG hmw' hC 𝒞.g (H.ϑ n).toReal {b | b ∈ S.castBonds S.boundaryBonds} (S.castBonds ↑(C.fluctTestBonds hk σ.region))
      (bondsOf (S := S.seqDom) S.size_eq (σ.outerBonds Λ)) (S₀ S.seqDom n (bStarO S.seqDom n) Y) (Fin.last n) Fl)
    (t.action.rIdx t.label (t.label.step σ S.hLR).toDomainSeq (Nat.le_of_succ_le hj)) (fun i => (t.action.rFam (t.label.step σ S.hLR).toDomainSeq (Nat.le_of_succ_le hj) i).onPairs i.2) h.rIdx_reads
    (fun x => nearWeight ((t.label.step σ S.hLR).toDomainSeq.Ω 1) (couplingWeight Dc.coupling t.action.cutoff n) (x.cast (t.label.step σ S.hLR).toDomainSeq.size_eq_N0.symm))
    (TermAction.bdSet t.label (t.label.step σ S.hLR).toDomainSeq (Nat.le_of_succ_le hj)) (S.oldBoundaryTerm (hj := hj) S.P.hG h hL hRn hΩ lam Ωb) Sb Y₀ D₀ Rb An 𝒟 t₀ n' γ₀ t₁ tout ε₂)
  (hle : G.carrier ≤ G.complexified) (hM : 1 ≤ C.eM) (hκ : 1 ≤ κ) (hE₁ : 1 ≤ E₀) (ht : 0 < t₀) (hn : 0 < n') (hγ : 0 < γ₀) (hs : t₀ + n' + γ₀ ≤ 𝔫.cly)
  (hC₁₀ : 0 < 𝔫.C₁₀) (hεf : 0 < 𝔫.εf) (hΛ₀ : gset S.seqDom (n + 1) Λ₀ = (hst.toStepGeometry hLR Q hQ OD hNt).Λ)

include hP hle hM ht hn hγ hs hC₁₀ hεf hΛ₀

include hκ hE₁ in
/-- **The potentials of a step in the inner integral** (`def:fluctuation-data`(ii)). -/
theorem densityPot_isPot (hM6 : 6 ≤ (C.L : ℝ) ^ C.eM) {Λ₁ : Finset (scaleGrid S.seqDom (n + 1)).Idx} (hΛ : Λ₁ ⊆ Λ₀) (hSb : Sb ⊆ bStarO S.seqDom n) (ht₁ : 0 < t₁) (htout : 0 < tout) (hε₂ : 0 ≤ ε₂)
    (Fl : ScaleForms N (SequenceAverages.N0 S.seqDom)) (p : t.Pending) {x₀ : RepArgs N (SequenceAverages.N0 S.seqDom) (n + 1)} (h₀ : x₀.IsBase G)
    {𝒪 : Set (RepCoords S.P.hG (SequenceAverages.N0 S.seqDom) (n + 1))} (hO : IsOpen 𝒪) (hz : ∀ z ∈ 𝒪, x₀.ofCoords z ∈ 𝒟 Fl p)
    {E₁ ε : ℝ} (hE₁' : 1 ≤ E₁) (hε : 𝔫.C₁₀ * 𝔫.εf * ((C.L : ℝ) ^ C.eM) ^ 𝔫.q ≤ ε) (hEε : E₀ * outerPotentialConst 𝔫 ((C.L : ℝ) ^ C.eM) t₁ tout ≤ E₁ * ε) :
    IsPot G Λ₁ Sb 𝒪 κ E₁ (ε + (𝔫.C₁₀ * E₀ * 𝔫.εf * ((R₀.L : ℝ) ^ C.eM) ^ 𝔫.q + ε₂) / E₁) t₁
      (fun Y z B => S.densityPot hst hLR Q hQ OD hNt 𝒱 𝒞 O Λ Λ₀ X h hL hRn hΩ lam Ωb Fl p (x₀.ofCoords z) Y B) :=
  hP.isPot (𝒱 := 𝒱) rfl hle hM hM6 hκ hE₁ ht hn hγ hs hC₁₀ hεf hΛ₀ hΛ hSb ht₁ htout hε₂ Fl p h₀ hO hz hE₁' hε hEε

/-- **The potentials of a step are invariant** (`PotInvariant`). -/
theorem densityPot_potInvariant {tI : ℝ} (htI : t₁ = 5 / 3 * tI) :
    PotInvariant G hj hmw' hC Y₀ D₀ Rb An Sb (X : Finset (stepGrid S.seqDom hj).Idx) tI (S.densityPot hst hLR Q hQ OD hNt 𝒱 𝒞 O Λ Λ₀ X h hL hRn hΩ lam Ωb) 𝒟 :=
  hP.potInvariant (𝒱 := 𝒱) rfl hle hM ht hn hγ hs hC₁₀.le hεf.le hΛ₀ (fun _ hY => hY) htI

include hκ hE₁ in
/-- **The potentials of a step at the outer field** (`eq:outer-potentials`), for the domains collected into `X`. -/
theorem densityPot_isArgPotential_zero (hM6 : 6 ≤ (C.L : ℝ) ^ C.eM) (ht₁ : 0 < t₁) (htout : 0 < tout) (Fl : ScaleForms N (SequenceAverages.N0 S.seqDom)) (p : t.Pending)
    {Y : Finset (scaleGrid S.seqDom n).Idx} (hY : Cubes.IsConn Y) (hYX : CubeGrid.activityCentre (stepGrid S.seqDom (Nat.le_of_succ_le hj)) (stepGrid S.seqDom hj) Y = (X : Finset (stepGrid S.seqDom hj).Idx)) :
    IsArgPotential S.P.hG Y₀ D₀ Rb An Fl (𝒟 Fl p) ∅ t₁ (fun x => S.densityPot hst hLR Q hQ OD hNt 𝒱 𝒞 O Λ Λ₀ X h hL hRn hΩ lam Ωb Fl p x Y)
      ((E₀ * outerPotentialConst 𝔫 ((C.L : ℝ) ^ C.eM) t₁ tout + (𝔫.C₁₀ * E₀ * 𝔫.εf * ((R₀.L : ℝ) ^ C.eM) ^ 𝔫.q + ε₂)) * Real.exp (-(4 / 5) * κ * (scaleGrid S.seqDom n).d Y ∅)) :=
  hP.isArgPotential_zero (𝒱 := 𝒱) rfl hle hM hM6 hκ hE₁ ht hn hγ hs hC₁₀ hεf hΛ₀ ht₁ htout Fl p hY ((coarseSet_eq_activityCentre hj Y).trans hYX).subset

end Uses

/-- **The set of the arguments and the potentials do not depend on the pending variables**, if no relic region is near the domain. -/
theorem densityArgs_pending {Yt Ys : Set (Tor (ellT S.seqDom.L S.seqDom.mT))} {βd θ g φ₁ φ₂ c₀ αm β ts E : ℝ} {Kb : ℕ → ℝ} {𝒜r : Set (RepArgs N (SequenceAverages.N0 S.seqDom) (n + 1))} {Bo : Fin (n + 1) → Set (Fin 4 × Site (SequenceAverages.N0 S.seqDom))}
    {δ : Fin (n + 1) → ℝ} {Nb : Set (Fin 4 × Site (SequenceAverages.N0 S.seqDom))} (hfree : (t.label.step σ S.hLR).bdRelics (Fin.last n) X = ∅) (Fl : ScaleForms N (SequenceAverages.N0 S.seqDom)) (p p' : t.Pending) :
    boundedArgs S.P.hG S.seqDom Yt Ys βd t₀ n' γ₀ θ Bo δ g φ₁ φ₂ (Fin.last n) Nb (S.oldTermsDomain (hj := hj) S.P.hG h hL hRn hΩ lam Ωb X c₀ αm β ts E Kb 𝒜r) Fl p =
        boundedArgs S.P.hG S.seqDom Yt Ys βd t₀ n' γ₀ θ Bo δ g φ₁ φ₂ (Fin.last n) Nb (S.oldTermsDomain (hj := hj) S.P.hG h hL hRn hΩ lam Ωb X c₀ αm β ts E Kb 𝒜r) Fl p' ∧
      S.densityPot hst hLR Q hQ OD hNt 𝒱 𝒞 O Λ Λ₀ X h hL hRn hΩ lam Ωb Fl p = S.densityPot hst hLR Q hQ OD hNt 𝒱 𝒞 O Λ Λ₀ X h hL hRn hΩ lam Ωb Fl p' :=
  ⟨boundedArgs_congr (oldTermsDomain_pending h hfree Fl p p'), S.densityPot_pending hst hLR Q hQ OD hNt 𝒱 𝒞 O Λ Λ₀ X h hL hRn hΩ lam Ωb hfree Fl p p'⟩

end HistoryTests.BoundaryChangeStep

end CoreLean.WilsonLoop

end
