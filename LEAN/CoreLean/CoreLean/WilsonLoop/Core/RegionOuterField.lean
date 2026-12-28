module

public import CoreLean.WilsonLoop.Core.OuterFieldHolo
public import CoreLean.WilsonLoop.Core.RegionExist
public import CoreLean.WilsonLoop.Core.RegionPart

@[expose] public section

/-!
# The boundary terms of a step which contain the outer field are holomorphic in it

Core (`BALABAN_CORE.tex`), **the last clause of `thm:step-density`(iii)**: "those which contain the outer field of the step are holomorphic in it on the set of the fields `A^out = A₀^out + ζ` of
`prop:inner-pairs`", for the terms of the numbers `P(X)` of a step of a density in a region.

* `RegionObjs.innerE_freeOuter_holo`: **the terms of the inner integral**, with the bound of the step.
* `RegionObjs.outerPot_freeOuter_holo`: the potentials of the outer domains.
* `RegionObjs.freePot_withOuter`, `RegionObjs.withOuter_mem_freeSet`: at the outer field `σ(r, h)` of the step these are the terms of the step, and the arguments of the step belong to the set.
* `HistoryTests.BoundaryChangeStep.oldBoundaryTerm_last`, `HistoryTests.BoundaryChangeStep.mem_oldTermsDomain_last`: the old terms do not read the argument which carries the outer field.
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

namespace HistoryTests.BoundaryChangeStep

variable {H : HistoryTests C G} {n : ℕ} {hk : n < C.k} {eM₁ R₂ : ℕ} {t : CoreTerm C G n} {σ : t.label.StepChoice hk} {S : H.BoundaryChangeStep eM₁ R₂ σ} {c : DensityConstants C G}
  {Dc : DensityCouplings N C} {Sp : DensitySpaces N C} {hj : n + 1 ≤ S.seqDom.k} {hG : G.LieInput} {h : t.IsDensityTerm c Dc Sp} {hL : 15 ≤ C.L} {hRn : 11 ≤ C.R (n + 1)}
  {hΩ : DistGE (8 * (C.M * C.R (n + 1) * C.L ^ (n + 1))) ((t.label.step σ S.hLR).toDomainSeq.Ω (n + 1)) (t.label.Z n)}
  {lam : FinerIdx (S := S.seqDom) (Nat.le_of_succ_le hj) ⊕ {r // r ∈ t.label.relics} → ℝ} {Ωb : ℕ → Finset (Site (SequenceAverages.N0 S.seqDom))}

/-- The data of an old term do not contain the boundary field of the new scale. -/
theorem moveBase_last (x : RepArgs N (SequenceAverages.N0 S.seqDom) (n + 1)) {h' : Fin (n + 1) → Form1 N (SequenceAverages.N0 S.seqDom)} (he : ∀ i, i ≠ Fin.last n → h' i = x.h i)
    {l : FinerIdx (S := S.seqDom) (Nat.le_of_succ_le hj) ⊕ {r // r ∈ t.label.relics} → ℝ} (i : FinerIdx (S := S.seqDom) (Nat.le_of_succ_le hj) ⊕ {r // r ∈ t.label.relics}) :
    RepArgs.moveBase hG (oldTerm_scale_le (S := S) (c := c) (hj := hj) (lam := l i) (Ωb := Ωb) i) { x with h := h' } = RepArgs.moveBase hG (oldTerm_scale_le (S := S) (c := c) (hj := hj) (lam := l i) (Ωb := Ωb) i) x := by
  have hn : (t.oldTerm c (t.label.step σ S.hLR).toDomainSeq (Nat.le_of_succ_le hj) (l i) Ωb i).j ≤ n :=
    Nat.lt_succ_iff.1 (t.action.bdIdx t.label (t.label.step σ S.hLR).toDomainSeq (Nat.le_of_succ_le hj) i).1.2
  have e : (fun i₁ => h' (Fin.castLE (oldTerm_scale_le (S := S) (c := c) (hj := hj) (lam := l i) (Ωb := Ωb) i) i₁)) =
      fun i₁ => x.h (Fin.castLE (oldTerm_scale_le (S := S) (c := c) (hj := hj) (lam := l i) (Ωb := Ωb) i) i₁) := funext fun i₁ => he _ fun h0 => by
    have h1 : (i₁ : ℕ) = n := congrArg Fin.val h0
    have h2 := i₁.2
    omega
  exact congrArg (MoveBase.mk x.U x.A (RepArgs.moveBase hG (oldTerm_scale_le (S := S) (c := c) (hj := hj) (lam := l i) (Ωb := Ωb) i) x).D x.r) e

/-- **The old boundary and relic terms do not read the boundary field of the new scale.** -/
theorem oldBoundaryTerm_last (fl : ScaleForms N (SequenceAverages.N0 S.seqDom)) (p : t.Pending) (x : RepArgs N (SequenceAverages.N0 S.seqDom) (n + 1))
    {h' : Fin (n + 1) → Form1 N (SequenceAverages.N0 S.seqDom)} (he : ∀ i, i ≠ Fin.last n → h' i = x.h i) :
    S.oldBoundaryTerm (hj := hj) hG h hL hRn hΩ lam Ωb fl p { x with h := h' } = S.oldBoundaryTerm (hj := hj) hG h hL hRn hΩ lam Ωb fl p x := by
  funext i
  have e := moveBase_last (S := S) (c := c) (hj := hj) (hG := hG) (Ωb := Ωb) x he (l := lam) i
  unfold oldBoundaryTerm OldTerm.fn
  congr 1
  rw [e]

/-- **The set of the arguments at which the old terms are defined does not restrict the boundary field of the new scale.** -/
theorem mem_oldTermsDomain_last {fl : ScaleForms N (SequenceAverages.N0 S.seqDom)} {p : t.Pending} {x : RepArgs N (SequenceAverages.N0 S.seqDom) (n + 1)}
    {h' : Fin (n + 1) → Form1 N (SequenceAverages.N0 S.seqDom)} (he : ∀ i, i ≠ Fin.last n → h' i = x.h i) {X : Finset (C.pi (n + 1) hk).Idx} {c₀ αm β ts E : ℝ} {Kb : ℕ → ℝ}
    {𝒜r : Set (RepArgs N (SequenceAverages.N0 S.seqDom) (n + 1))} (h𝒜 : x ∈ 𝒜r → { x with h := h' } ∈ 𝒜r)
    (hx : x ∈ S.oldTermsDomain (hj := hj) hG h hL hRn hΩ lam Ωb X c₀ αm β ts E Kb 𝒜r fl p) :
    { x with h := h' } ∈ S.oldTermsDomain (hj := hj) hG h hL hRn hΩ lam Ωb X c₀ αm β ts E Kb 𝒜r fl p := by
  refine ⟨⟨⟨fun i hi => ?_, fun r hr => ?_⟩, hx.1.2⟩, h𝒜 hx.2⟩
  · have k := hx.1.1.1 i hi
    unfold OldTerm.IsRead at k ⊢
    rw [moveBase_last (S := S) (c := c) (hj := hj) (hG := hG) (Ωb := Ωb) x he (l := lam) i]
    exact k
  · have k := hx.1.1.2 r hr
    unfold OldTerm.IsLe OldTerm.fn at k ⊢
    rw [moveBase_last (S := S) (c := c) (hj := hj) (hG := hG) (Ωb := Ωb) x he (l := lam) (.inr r)]
    exact k

end HistoryTests.BoundaryChangeStep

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


variable {Φ : StepFrame C G} {𝒲 : StepWorld Φ} {n : ℕ} {hk : n < C.k} {Rf : ∀ j (hj : j ≤ C.k), RTermFamily N (C.pi j hj)} {D : DensityCouplings N C} {t : CoreTerm C G n} {f : t.ComponentForm}
  {T : Φ.c.historyTests.StepIdentitySetting 𝒲.O Φ.c.minimiser Φ.c.hr Φ.c.hG Φ.c.eMc t.label hk}
  {t' : ℝ≥0∞} {Ω : t.label.newRegions hk} {R : Finset (C.s (n + 1) hk).Idx} {Λ : Finset (C.r (n + 1) hk).Idx}

set_option quotPrecheck false in
set_option hygiene false in
local notation "𝒮" => fun y : goodFields f h.split.reference Ω R Λ t' Q => fieldStep h.split.reference y.1

namespace RegionObjs

variable {h : IsRegionStep 𝒲 D f T t' Ω R Λ} {hn₀ : n ≤ Φ.D₀.toSeqDom.k} {ht : Φ.IsStepTerm hn₀ Rf D t} {Q : Set (t.stepTermField Φ.c f T Ω R Λ)} {ω₀ : goodFields f h.split.reference Ω R Λ t' Q}
  [ConnectedSpace G.carrier] [Fact ((refStep T Ω R Λ).seqDom.IsWide (refStep T Ω R Λ).seqDom.collarDomain)] {b : ℝ} {ba : RegionBase (T := T) ht Ω R Λ b} (o : RegionObjs ba h.split.reference t' Q ω₀)

local notation "𝗍" => Φ.s.ϑ n / Φ.s.g n

set_option quotPrecheck false in
set_option hygiene false in
local notation "Bₒ" => WalkFamilies.bondsOf (S := (S₀).seqDom) (S₀).size_eq ((Label.StepChoice.ofCascade (ℓ := t.label) Ω R Λ).outerBonds Λ)

variable (h) in
/-- **The potentials of the step with a free outer field** `A^out`: those of the step (`densityPot`) with the argument `h_{n+1}` as the outer field in the place of `σ(r, h)`. -/
def freePot (X : Finset (C.pi (n + 1) hk).Idx) : ScaleForms N (SequenceAverages.N0 (S₀).seqDom) → t.Pending → RepArgs N (SequenceAverages.N0 (S₀).seqDom) (n + 1) → Finset (scaleGrid (S₀).seqDom n).Idx →
    Fd N (S₀).seqDom n → ℂ :=
  cutStepPot (𝒢 := o.geo ω₀) (𝒲.potO hk) o.𝒞 o.O ba.Λ₀ (fun Y => coarseSet (S₀).seqDom ba.hj Y ⊆ (X : Finset (stepGrid (S₀).seqDom ba.hj).Idx))
    (fun _ Y x => x.freeOuterFd ba.hmw ba.hC Bₒ (WalkFamilies.S₀ (S₀).seqDom n (bStarO (S₀).seqDom n) Y) (Fin.last n))
    (t.action.rIdx t.label (ℓn).toDomainSeq (Nat.le_of_succ_le ba.hj)) (fun i => (t.action.rFam (ℓn).toDomainSeq (Nat.le_of_succ_le ba.hj) i).onPairs i.2) ht.isTerm.rIdx_reads
    (fun x => nearWeight ((ℓn).toDomainSeq.Ω 1) (couplingWeight D.coupling t.action.cutoff n) (x.cast (ℓn).toDomainSeq.size_eq_N0.symm))
    (TermAction.bdSet t.label (ℓn).toDomainSeq (Nat.le_of_succ_le ba.hj))
    ((fieldStep h.split.reference ω₀.1).oldBoundaryTerm (hj := ba.hj) Φ.c.hG ht.isTerm ba.fifteen_le ba.eleven_le ba.hΩ ba.lam ba.Ωb)

variable (ba) in
/-- **The arguments with a free outer field** of at most the size `y₀`: the bounds of a step, and the set at which the old terms are defined. -/
def freeSet (X : Finset (C.pi (n + 1) hk).Idx) (Fl : ScaleForms N (SequenceAverages.N0 (S₀).seqDom)) (p : t.Pending) : Set (RepArgs N (SequenceAverages.N0 (S₀).seqDom) (n + 1)) :=
  freeArgs Φ.c.hG (S₀).seqDom ba.hmw ba.hC ((S₀).fieldZone kR X) ((S₀).formZone kR X) Φ.Q₀.βd ba.u.t₀ (2 * ba.u.ν₁ + ba.u.ε) (ba.u.γ₀ + ba.u.ε) ba.u.y₀ Bₒ (Fin.last n) (ba.oldDom (ba.𝒜r X) X Fl p)

/-- **The terms of the inner integral of a step are holomorphic in the outer field** (Core, the last clause of `thm:step-density`(iii)), jointly with the pair, the rotation, and the other boundary fields. On
an open set `𝒪` of the arguments the quadruples are admissible, and the outer field is `A₀^out + ζ` with the bounds of `prop:inner-pairs`; its part of the mean in `i𝔤` is at most `η`. The bound is that of
the term of the step. -/
theorem innerE_freeOuter_holo (hba : ba.IsGood) (hcb : ∀ j < n, |(D.coupling j ^ 2)⁻¹ - (D.coupling (j + 1) ^ 2)⁻¹| ≤ b) (X : Finset (C.pi (n + 1) hk).Idx)
    (Fl : ScaleForms N (SequenceAverages.N0 (S₀).seqDom)) (p : t.Pending) {x₀ : RepArgs N (SequenceAverages.N0 (S₀).seqDom) (n + 1)} (h₀ : x₀.IsBase G)
    {𝒪 : Set (RepCoords Φ.c.hG (SequenceAverages.N0 (S₀).seqDom) (n + 1))} (hO : IsOpen 𝒪) (hz : ∀ z ∈ 𝒪, x₀.ofCoords z ∈ freeSet ba X Fl p)
    -- the quadruples
    (hadm : ∀ z ∈ 𝒪, ∀ s : ℂ, ‖s‖ ≤ ba.u.Rr → WalkFamilies.Admissible ba.A.hD 𝒲.𝔫.F.RW (𝒲.𝔫.F.dom G 𝒲.𝔫.γ (T := ba.walk) n (hM := ba.A.hM) (hR := ba.A.hR)) (ba.A.nearX ((S₀).innerSet Λ) ba.u.rr X)
      (WalkFamilies.pt Φ.c.hG x₀.U (mixW Φ.c.hG s ((x₀.ofCoords z).quadCoord Φ.c.hG))))
    -- the outer field
    {f₀ ζ : RepCoords Φ.c.hG (SequenceAverages.N0 (S₀).seqDom) (n + 1) → LBond ba.walk → Matrix (Fin N) (Fin N) ℂ} {t₁ t₂ r₁ r₂ Dw : ℝ}
    (ht₁ : 0 ≤ t₁) (ht₂ : 0 ≤ t₂) (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂) (hsum : ∀ z ∈ 𝒪, ba.A.lif ((x₀.ofCoords z).freeOuterFd ba.hmw ba.hC Bₒ Set.univ (Fin.last n)) = f₀ z + ζ z)
    (hnear : ∀ z ∈ 𝒪, ∀ b ∈ bdsIn ((S₀).innerSet Λ) X, ∀ c : LBond ba.walk, WalkFamilies.ActStep.key (S₀).seqDom n b = c.1 → ∀ c' ∈ ulpS (S₀).seqDom 𝒲.𝔫.mw ba.hmw ba.hC (bStarO (S₀).seqDom n \ (S₀).innerSet Λ),
      (ba.walk).dF (WalkFamilies.cm c) (WalkFamilies.cm c') < Dw → ‖f₀ z c'‖ ≤ t₁ ∧ ‖ζ z c'‖ ≤ r₁)
    (hall : ∀ z ∈ 𝒪, ∀ c' ∈ ulpS (S₀).seqDom 𝒲.𝔫.mw ba.hmw ba.hC (bStarO (S₀).seqDom n \ (S₀).innerSet Λ), ‖f₀ z c'‖ ≤ t₂ ∧ ‖ζ z c'‖ ≤ r₂)
    (hf₀ : 𝒲.𝔫.F.meanBd ba.walk 𝒲.𝔫.CD * (t₁ + Real.exp (-(𝒲.𝔫.F.δI / 8 * Dw)) * t₂) ≤ 1 / 4 * 𝗍)
    (hmove : 𝒲.𝔫.F.meanBd ba.walk 𝒲.𝔫.CD * (r₁ + Real.exp (-(𝒲.𝔫.F.δI / 8 * Dw)) * r₂) ≤ 1 / 12 * 𝗍)
    (him : ∀ z ∈ 𝒪, ∀ b ∈ ba.A.actIn ((S₀).innerSet Λ) ba.u.rr X, ∀ c : LBond ba.walk, WalkFamilies.ActStep.key (S₀).seqDom n b = c.1 →
      ‖ba.A.localMean ((S₀).innerSet Λ) ba.u.rr (WalkFamilies.pt Φ.c.hG x₀.U ((x₀.ofCoords z).quadCoord Φ.c.hG)) (ba.A.lif ((x₀.ofCoords z).freeOuterFd ba.hmw ba.hC Bₒ Set.univ (Fin.last n))) c -
        (ba.A.localMean ((S₀).innerSet Λ) ba.u.rr (WalkFamilies.pt Φ.c.hG x₀.U ((x₀.ofCoords z).quadCoord Φ.c.hG)) (ba.A.lif ((x₀.ofCoords z).freeOuterFd ba.hmw ba.hC Bₒ Set.univ (Fin.last n))) c)ᴴ‖ ≤
          2 * ba.u.η) :
    ∃ (ε : ℝ) (hV : IsPot G ba.Λ' ((S₀).innerSet Λ) 𝒪 Φ.c.κ 𝒲.E₁ ε (5 / 3 * 𝗍)
        (ba.A.innerV ((S₀).innerSet Λ) ba.u.rr X x₀.U (fun z => (x₀.ofCoords z).quadCoord Φ.c.hG) (fun z => ba.A.lif ((x₀.ofCoords z).freeOuterFd ba.hmw ba.hC Bₒ Set.univ (Fin.last n)))
          fun Y z B => o.freePot h X Fl p (x₀.ofCoords z) Y B)),
      ba.A.IsInnerSystem ((S₀).innerSet Λ) ba.u.rr X 𝒪 ba.u.CA 𝗍 (2 * Φ.K₂ * 𝗍 + 1) ba.u.η x₀.U (fun z => (x₀.ofCoords z).quadCoord Φ.c.hG)
        (fun z => ba.A.lif ((x₀.ofCoords z).freeOuterFd ba.hmw ba.hC Bₒ Set.univ (Fin.last n))) ∧
      AnalyticOnNhd ℂ (fun z => ba.A.innerE ((S₀).innerSet Λ) ba.u.rr X x₀.U (fun z => (x₀.ofCoords z).quadCoord Φ.c.hG)
        (fun z => ba.A.lif ((x₀.ofCoords z).freeOuterFd ba.hmw ba.hC Bₒ Set.univ (Fin.last n))) ba.nums.parts.E_pos hV z X) 𝒪 ∧
      ∀ z ∈ 𝒪, ‖ba.A.innerE ((S₀).innerSet Λ) ba.u.rr X x₀.U (fun z => (x₀.ofCoords z).quadCoord Φ.c.hG)
        (fun z => ba.A.lif ((x₀.ofCoords z).freeOuterFd ba.hmw ba.hC Bₒ Set.univ (Fin.last n))) ba.nums.parts.E_pos hV z X‖ ≤
          ba.u.β * Real.exp (-(23 / 20 * Φ.c.κ * (scaleGrid (S₀).seqDom (n + 1)).d X ∅)) := by
  have hu := ba.nums
  have hP := hu.parts
  have hL : 49 ≤ C.L := 𝒲.L_eq ▸ 𝒲.L49
  have hκe : (2 : ℝ) ^ 15 ≤ Φ.c.κ := hu.κ_kappaL
  have hκ1 : 1 ≤ Φ.c.κ := le_trans (by norm_num) hκe
  have hκ₂ : 10 * PolymerGrid.kappa2 ≤ Φ.c.κ := by unfold PolymerGrid.kappa2; linarith only [hκe, Real.log_two_lt_d9]
  have hκM : 2 ^ 17 * (3 * (4 / 5 * Φ.c.κ + 1)) ≤ 𝒲.𝔫.F.δI * (C.L : ℝ) ^ C.eM := le_trans (by linarith only [hκe]) hu.κM
  have hM2 : 2 * C.L ≤ C.L ^ C.eM := by
    have h1 : 1 ≤ C.L ^ 𝒲.ν.mc := Nat.one_le_pow _ _ C.L_pos
    have h2 := Nat.mul_le_mul_left (2 * (27 + C.L)) h1
    have h3 := 𝒲.block_le
    omega
  have hM : 1 ≤ C.eM := Nat.one_le_iff_ne_zero.2 fun h0 => by rw [h0, pow_zero] at hM2; omega
  have hM6 : 6 ≤ (C.L : ℝ) ^ C.eM := by exact_mod_cast (show 6 ≤ C.L ^ C.eM by omega)
  have hLR' : ((𝒲.R₀.L : ℝ) ^ C.eM) = (C.L : ℝ) ^ C.eM := by rw [𝒲.L_eq]
  obtain ⟨I, ⟨E₃, k1, k2, k3, k4, k5⟩, -⟩ := hP.inner (S := (S₀).seqDom) (T := ba.walk) (Dd := ba.u.Dd) (rr := ba.u.rr) rfl rfl rfl rfl hu.Dd_ge hu.rr_ge
  have kP := (o.stepParts (h := h) hba hcb X).2
  have hw : Fact ((o.geo ω₀).S.IsWide (S₀).seqDom.collarDomain) := inferInstanceAs (Fact ((S₀).seqDom.IsWide (S₀).seqDom.collarDomain))
  obtain ⟨hV, h1, h2, h3⟩ := StepParts.innerE_freeOuter_holo (𝒢 := o.geo ω₀) (𝒱 := 𝒲.potO hk) (A := ba.A) (ΩA := (S₀).seqDom.collarDomain) (tI := 𝗍) (rr := ba.u.rr)
    (βd := Φ.Q₀.βd) (Yt := (S₀).fieldZone kR X) (Ys := (S₀).formZone kR X) (Bw := Bₒ) (i := Fin.last n) (𝒟 := ba.oldDom (ba.𝒜r X) X) kP rfl 𝒲.classes.complex hM hM6 hκ1 hu.E₁_ge hP.t₀_pos hP.n'_pos
    hP.γ₀_pos hP.cly hu.C₁₀_pos hP.εf_pos ba.gset_Λ₀ hP.E_pos hP.y_pos ba.Λ'_subset ba.innerSet_subset hu.τ_nonneg Fl p h₀ hO hz I.CA_ge I.CA_le hP.R_ge hadm hu.γr_nonneg hP.y_le ht₁ ht₂ hr₁ hr₂ hsum
    hnear hall hf₀ hmove him (E₁ := 𝒲.E₁) (ε := outerPotentialConst (𝒲.𝔫.withThreshold ((8 / 3 + 2 * Φ.K₂) * Φ.s.ϑ n)) ((C.L : ℝ) ^ C.eM) (5 / 3 * 𝗍) ba.u.y₀) (E₃ := E₃) hu.E₁_ge (by
      have := hu.C₁₀_pos
      have := hP.εf_pos
      have := hP.E_pos
      have := hP.y_pos
      unfold outerPotentialConst
      exact le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right (by positivity))) le_rfl k1 le_rfl k2 hκM (hLR'.symm ▸ k4) (hLR'.symm ▸ k5) I.const I.η_nonneg I.cond I.thM_le hκ₂ I.epsHm_le
  exact ⟨_, hV, h1, h2, fun z hz' => (h3 z hz').trans (mul_le_mul_of_nonneg_right hP.act_le (Real.exp_pos _).le)⟩

/-- **The potentials of the outer domains of a step are holomorphic in the outer field**, jointly with the other arguments, with their bound. -/
theorem outerPot_freeOuter_holo (hba : ba.IsGood) (hcb : ∀ j < n, |(D.coupling j ^ 2)⁻¹ - (D.coupling (j + 1) ^ 2)⁻¹| ≤ b) {X : Finset (C.pi (n + 1) hk).Idx}
    (Fl : ScaleForms N (SequenceAverages.N0 (S₀).seqDom)) (p : t.Pending) {Y : Finset (scaleGrid (S₀).seqDom n).Idx} (hY : Cubes.IsConn Y)
    (hYX : coarseSet (S₀).seqDom ba.hj Y ⊆ (X : Finset (stepGrid (S₀).seqDom ba.hj).Idx)) {x₀ : RepArgs N (SequenceAverages.N0 (S₀).seqDom) (n + 1)} (h₀ : x₀.IsBase G)
    {𝒪 : Set (RepCoords Φ.c.hG (SequenceAverages.N0 (S₀).seqDom) (n + 1))} (hO : IsOpen 𝒪) (hz : ∀ z ∈ 𝒪, x₀.ofCoords z ∈ freeSet ba X Fl p) :
    AnalyticOnNhd ℂ (fun z => o.freePot h X Fl p (x₀.ofCoords z) Y 0) 𝒪 ∧ ∀ z ∈ 𝒪, ‖o.freePot h X Fl p (x₀.ofCoords z) Y 0‖ ≤
      (𝒲.E₁ * outerPotentialConst (𝒲.𝔫.withThreshold ((8 / 3 + 2 * Φ.K₂) * Φ.s.ϑ n)) ((C.L : ℝ) ^ C.eM) (5 / 3 * 𝗍) ba.u.y₀ +
        (𝒲.𝔫.C₁₀ * 𝒲.E₁ * ((8 / 3 + 2 * Φ.K₂) * Φ.s.ϑ n) * ((𝒲.R₀.L : ℝ) ^ C.eM) ^ 𝒲.𝔫.q + ba.u.τ)) * Real.exp (-(4 / 5) * Φ.c.κ * (scaleGrid (S₀).seqDom n).d Y ∅) := by
  have hu := ba.nums
  have hP := hu.parts
  have hL : 49 ≤ C.L := 𝒲.L_eq ▸ 𝒲.L49
  have hκ1 : 1 ≤ Φ.c.κ := le_trans (by norm_num) (show (2 : ℝ) ^ 15 ≤ Φ.c.κ from hu.κ_kappaL)
  have hM2 : 2 * C.L ≤ C.L ^ C.eM := by
    have h1 : 1 ≤ C.L ^ 𝒲.ν.mc := Nat.one_le_pow _ _ C.L_pos
    have h2 := Nat.mul_le_mul_left (2 * (27 + C.L)) h1
    have h3 := 𝒲.block_le
    omega
  have hM : 1 ≤ C.eM := Nat.one_le_iff_ne_zero.2 fun h0 => by rw [h0, pow_zero] at hM2; omega
  have hM6 : 6 ≤ (C.L : ℝ) ^ C.eM := by exact_mod_cast (show 6 ≤ C.L ^ C.eM by omega)
  have kP := (o.stepParts (h := h) hba hcb X).2
  exact StepParts.outerPot_freeOuter_holo (𝒢 := o.geo ω₀) (𝒱 := 𝒲.potO hk) (tI := 𝗍) (βd := Φ.Q₀.βd) (Yt := (S₀).fieldZone kR X) (Ys := (S₀).formZone kR X) (Bw := Bₒ) (i := Fin.last n) (𝒟 := ba.oldDom (ba.𝒜r X) X) kP rfl 𝒲.classes.complex hM hM6 hκ1 hu.E₁_ge hP.t₀_pos hP.n'_pos hP.γ₀_pos hP.cly hu.C₁₀_pos
    hP.εf_pos ba.gset_Λ₀ hP.E_pos hP.y_pos Fl p hY hYX h₀ hO hz

/-- The argument with the outer field `σ(r, h)` in the place of `h_{n+1}`. -/
theorem withOuter_h_ne {x₀ : RepArgs N (SequenceAverages.N0 (S₀).seqDom) (n + 1)} {z : RepCoords Φ.c.hG (SequenceAverages.N0 (S₀).seqDom) (n + 1)} {a : Fd N (S₀).seqDom n}
    (ha : ∀ μ y, a μ y ∈ G.lieC) (i : Fin (n + 1)) (hi : i ≠ Fin.last n) : (x₀.ofCoords (RepCoords.withOuter ba.hmw ba.hC Bₒ (Fin.last n) z a ha)).h i = (x₀.ofCoords z).h i := by
  funext μ y
  change ((Function.update z.2.2.2 (Fin.last n) _ i μ y : G.lieCSubmodule Φ.c.hG) : Matrix (Fin N) (Fin N) ℂ) = _
  rw [Function.update_of_ne hi]
  rfl

/-- **The potentials of the step are the potentials with a free outer field at `A^out = σ(r, h)`.** -/
theorem freePot_withOuter (X : Finset (C.pi (n + 1) hk).Idx) (Fl : ScaleForms N (SequenceAverages.N0 (S₀).seqDom)) (p : t.Pending) {x₀ : RepArgs N (SequenceAverages.N0 (S₀).seqDom) (n + 1)}
    {z : RepCoords Φ.c.hG (SequenceAverages.N0 (S₀).seqDom) (n + 1)} {Sc Tc : Set (Bd (S₀).seqDom n)}
    (hSc : Sc = {b | b ∈ (fieldStep h.split.reference ω₀.1).castBonds (fieldStep h.split.reference ω₀.1).boundaryBonds})
    (hTc : Tc = (fieldStep h.split.reference ω₀.1).castBonds ↑(C.fluctTestBonds hk (Label.StepChoice.ofCascade (ℓ := t.label) Ω R Λ).region))
    (ha : ∀ μ y, (x₀.ofCoords z).outerFd Φ.c.hG ba.hmw ba.hC o.𝒞.g (Φ.c.historyTests.ϑ n).toReal Sc Tc Bₒ (Fin.last n) Fl μ y ∈ G.lieC)
    (Y : Finset (scaleGrid (S₀).seqDom n).Idx) (B : Fd N (S₀).seqDom n) :
    o.freePot h X Fl p (x₀.ofCoords (RepCoords.withOuter ba.hmw ba.hC Bₒ (Fin.last n) z _ ha)) Y B =
      (fieldStep h.split.reference ω₀.1).densityPot (o.hst ω₀) 𝒲.L_eq o.Qp o.hQp o.OD o.hNt (𝒲.potO hk) o.𝒞 o.O Λ ba.Λ₀ X ht.isTerm ba.fifteen_le ba.eleven_le ba.hΩ ba.lam ba.Ωb Fl p
        (x₀.ofCoords z) Y B := by
  subst hSc hTc
  exact cutStepPot_withOuter (𝒢 := o.geo ω₀) (𝒲.potO hk) o.𝒞 o.O ba.Λ₀ _ _ _ _ _ _ _ Bₒ (Fin.last n) Fl p ha
    (HistoryTests.BoundaryChangeStep.oldBoundaryTerm_last (S := fieldStep h.split.reference ω₀.1) (hj := ba.hj) Fl p (x₀.ofCoords z)
      (h' := (x₀.ofCoords (RepCoords.withOuter ba.hmw ba.hC Bₒ (Fin.last n) z _ ha)).h) (withOuter_h_ne (ba := ba) ha)) Y B

/-- **The arguments of the step are arguments with a free outer field**: with the outer field `σ(r, h)` they lie in the set `freeSet`. -/
theorem withOuter_mem_freeSet (hba : ba.IsGood) {X : Finset (C.pi (n + 1) hk).Idx}
    (Fl : ScaleForms N (SequenceAverages.N0 (S₀).seqDom)) (p : t.Pending) {x₀ : RepArgs N (SequenceAverages.N0 (S₀).seqDom) (n + 1)}
    {z : RepCoords Φ.c.hG (SequenceAverages.N0 (S₀).seqDom) (n + 1)} {Sc Tc : Set (Bd (S₀).seqDom n)} {θ φ₁ φ₂ : ℝ} {Nb : Set (Fin 4 × Site (SequenceAverages.N0 (S₀).seqDom))}
    (hx : x₀.ofCoords z ∈ boundedArgs Φ.c.hG (S₀).seqDom ((S₀).fieldZone kR X) ((S₀).formZone kR X) Φ.Q₀.βd ba.u.t₀ (2 * ba.u.ν₁ + ba.u.ε) (ba.u.γ₀ + ba.u.ε) θ ((S₀).outerRecs Λ ba.hmw ba.hC)
      (fun l => 2 * Φ.c.boundaryFieldRadius (l + 1)) o.𝒞.g φ₁ φ₂ (Fin.last n) Nb (ba.oldDom (ba.𝒜r X) X) Fl p)
    (hφ : 0 ≤ φ₂) (hθ : 0 ≤ θ) (hy : (1 + θ) * (φ₂ + 5 * (o.𝒞.g⁻¹ * (2 * Φ.c.boundaryFieldRadius (n + 1)))) ≤ ba.u.y₀)
    (ha : ∀ μ y, (x₀.ofCoords z).outerFd Φ.c.hG ba.hmw ba.hC o.𝒞.g (Φ.c.historyTests.ϑ n).toReal Sc Tc Bₒ (Fin.last n) Fl μ y ∈ G.lieC) :
    x₀.ofCoords (RepCoords.withOuter ba.hmw ba.hC Bₒ (Fin.last n) z _ ha) ∈ freeSet ba X Fl p := by
  refine ⟨HistoryTests.BoundaryChangeStep.mem_oldTermsDomain_last (S := fieldStep h.split.reference ω₀.1) (hj := ba.hj) (x := x₀.ofCoords z) (withOuter_h_ne (ba := ba) ha) (hba.last X _ _) hx.2.1, hx.2.2.1,
    fun l μ y => ((RepCoords.withOuter ba.hmw ba.hC Bₒ (Fin.last n) z _ ha).2.2.2 l μ y).2, fun b hb => ?_⟩
  have e : (x₀.ofCoords (RepCoords.withOuter ba.hmw ba.hC Bₒ (Fin.last n) z _ ha)).freeOuterFd ba.hmw ba.hC Bₒ Set.univ (Fin.last n) b.1 b.2 =
      (x₀.ofCoords z).cutOuterFd Φ.c.hG ba.hmw ba.hC o.𝒞.g (Φ.c.historyTests.ϑ n).toReal Sc Tc Bₒ Set.univ (Fin.last n) Fl b.1 b.2 :=
    congrFun (congrFun (freeOuterFd_withOuter (Nat.le_of_succ_le ba.hj) fun b hb => ite_eq_right hb) b.1) b.2
  have k := norm_cutOuterFd_le (hmw := ba.hmw) (hC := ba.hC) (ϑ := (Φ.c.historyTests.ϑ n).toReal) (Sc := Sc) (Tc := Tc) (Rc := Set.univ) (Bw := Bₒ) (Bo := (S₀).outerRecs Λ ba.hmw ba.hC) o.𝒞.g_pos ba.nums.parts.δ_lt.le ba.nums.parts.δ_pos.le hφ hθ
    (fun b hb => ⟨rfl, b, hb, rfl⟩) hx b.1 b.2
  rw [← e] at k
  refine le_trans (le_of_eq (congrArg norm ?_)) (k.trans hy)
  exact (ite_eq_left ⟨Set.mem_univ _, hb⟩).symm

variable (h) in
/-- The potentials of the step in the domain `X`. -/
abbrev stepPot (X : Finset (C.pi (n + 1) hk).Idx) : ScaleForms N (SequenceAverages.N0 (S₀).seqDom) → t.Pending → RepArgs N (SequenceAverages.N0 (S₀).seqDom) (n + 1) → Finset (scaleGrid (S₀).seqDom n).Idx →
    Fd N (S₀).seqDom n → ℂ :=
  (fieldStep h.split.reference ω₀.1).densityPot (o.hst ω₀) 𝒲.L_eq o.Qp o.hQp o.OD o.hNt (𝒲.potO hk) o.𝒞 o.O Λ ba.Λ₀ X ht.isTerm ba.fifteen_le ba.eleven_le ba.hΩ ba.lam ba.Ωb

/-- **The term of the inner integral of the step is the term with a free outer field at `A^out = σ(r, h)`**: in a system of the step for the domain `X` (`InnerSys`, with the potentials `densityPot`) its
value at the arguments `z` is the value of the holomorphic function of `innerE_freeOuter_holo` at the arguments in which `σ(r, h)` is the outer field. -/
theorem innerSysE_eq_innerE_freeOuter {X : Finset (C.pi (n + 1) hk).Idx} {Fl : ScaleForms N (SequenceAverages.N0 (S₀).seqDom)} {p : t.Pending} {x₀ : RepArgs N (SequenceAverages.N0 (S₀).seqDom) (n + 1)}
    (h₀ : x₀.IsBase G) {𝒪 𝒪' : Set (RepCoords Φ.c.hG (SequenceAverages.N0 (S₀).seqDom) (n + 1))} {Sc Tc : Set (Bd (S₀).seqDom n)}
    (hSc : Sc = {b | b ∈ (fieldStep h.split.reference ω₀.1).castBonds (fieldStep h.split.reference ω₀.1).boundaryBonds})
    (hTc : Tc = (fieldStep h.split.reference ω₀.1).castBonds ↑(C.fluctTestBonds hk (Label.StepChoice.ofCascade (ℓ := t.label) Ω R Λ).region))
    {T₂ T₂' η η' ε εV' : ℝ} {𝒟' : ScaleForms N (SequenceAverages.N0 (S₀).seqDom) → t.Pending → Set (RepArgs N (SequenceAverages.N0 (S₀).seqDom) (n + 1))}
    -- the system of the step
    (hs : InnerSys ba.A ((S₀).innerSet Λ) o.𝒞.g (Φ.c.historyTests.ϑ n).toReal Sc Tc Bₒ (Fin.last n) X ba.u.rr ba.u.CA 𝗍 T₂ η Φ.c.κ 𝒲.E₁ ε εV' ba.Λ'
      (o.stepPot h X) 𝒟' ba.nums.parts.E_pos Fl p x₀ 𝒪)
    {z : RepCoords Φ.c.hG (SequenceAverages.N0 (S₀).seqDom) (n + 1)} (hz : z ∈ 𝒪)
    (ha : ∀ μ y, (x₀.ofCoords z).outerFd Φ.c.hG ba.hmw ba.hC o.𝒞.g (Φ.c.historyTests.ϑ n).toReal Sc Tc Bₒ (Fin.last n) Fl μ y ∈ G.lieC)
    -- the system with a free outer field
    (hf : ba.A.IsInnerSystem ((S₀).innerSet Λ) ba.u.rr X 𝒪' ba.u.CA 𝗍 T₂' η' x₀.U (fun z => (x₀.ofCoords z).quadCoord Φ.c.hG)
      (fun z => ba.A.lif ((x₀.ofCoords z).freeOuterFd ba.hmw ba.hC Bₒ Set.univ (Fin.last n))))
    (hV : IsPot G ba.Λ' ((S₀).innerSet Λ) 𝒪' Φ.c.κ 𝒲.E₁ ε (5 / 3 * 𝗍)
      (ba.A.innerV ((S₀).innerSet Λ) ba.u.rr X x₀.U (fun z => (x₀.ofCoords z).quadCoord Φ.c.hG) (fun z => ba.A.lif ((x₀.ofCoords z).freeOuterFd ba.hmw ba.hC Bₒ Set.univ (Fin.last n)))
        fun Y z B => o.freePot h X Fl p (x₀.ofCoords z) Y B))
    (hz' : RepCoords.withOuter ba.hmw ba.hC Bₒ (Fin.last n) z _ ha ∈ 𝒪') :
    innerSysE (A := ba.A) (Sb := (S₀).innerSet Λ) (g := o.𝒞.g) (ϑ := (Φ.c.historyTests.ϑ n).toReal) (Sc := Sc) (Tc := Tc) (Bo := Bₒ) (i := Fin.last n) (X := X) (r := ba.u.rr) (CA := ba.u.CA) (t := 𝗍)
        (T₂ := T₂) (η := η) (κ := Φ.c.κ) (E₀ := 𝒲.E₁) (ε := ε) (εV' := εV') (Λ := ba.Λ') (V₀ := o.stepPot h X) (𝒟 := 𝒟') ba.nums.parts.E_pos Fl p x₀ 𝒪 hs z =
      ba.A.innerE ((S₀).innerSet Λ) ba.u.rr X x₀.U (fun z => (x₀.ofCoords z).quadCoord Φ.c.hG) (fun z => ba.A.lif ((x₀.ofCoords z).freeOuterFd ba.hmw ba.hC Bₒ Set.univ (Fin.last n)))
        ba.nums.parts.E_pos hV (RepCoords.withOuter ba.hmw ba.hC Bₒ (Fin.last n) z _ ha) X := by
  have hu := ba.nums
  obtain ⟨I, -, -⟩ := hu.parts.inner (S := (S₀).seqDom) (T := ba.walk) (Dd := ba.u.Dd) (rr := ba.u.rr) rfl rfl rfl rfl hu.Dd_ge hu.rr_ge
  have hw : Fact ((o.geo ω₀).S.IsWide (S₀).seqDom.collarDomain) := inferInstanceAs (Fact ((S₀).seqDom.IsWide (S₀).seqDom.collarDomain))
  have hτ := HistoryTests.BoundaryChangeStep.oldBoundaryTerm_last (S := fieldStep h.split.reference ω₀.1) (hG := Φ.c.hG) (h := ht.isTerm) (hL := ba.fifteen_le) (hRn := ba.eleven_le) (hΩ := ba.hΩ)
    (lam := ba.lam) (Ωb := ba.Ωb) (hj := ba.hj) Fl p (x₀.ofCoords z) (h' := (x₀.ofCoords (RepCoords.withOuter ba.hmw ba.hC Bₒ (Fin.last n) z _ ha)).h) (withOuter_h_ne (ba := ba) ha)
  subst hSc hTc
  exact innerSysE_eq_freeOuter (𝒢 := o.geo ω₀) (𝒱 := 𝒲.potO hk) (𝒞 := o.𝒞) (O := o.O) (A := ba.A) (ΩA := (S₀).seqDom.collarDomain) 𝒲.classes.complex hu.RX_ge hu.γr_nonneg ba.innerSet_subset I.CA_ge ba.nums.parts.E_pos
    hs h₀ hz ha hτ hf hV hz'

/-- **The terms of `ℜ`, of `𝔚`, and of the outer field alone are holomorphic in the outer field** (Core, the last clause of `thm:step-density`(iii)). At the background of a field `y` there are functions
`VR`, `VW`, and `VT` of the outer field and of the outer variable, the forms of the cut and of the uncut walks and of the tails; their values at the fields of `y` are the terms of the numbers `P(X)`, and
the terms are holomorphic along every holomorphic family of outer fields `f` and outer variables `a`. -/
theorem weights_holo_outer {i : o.Inner} (hi : o.IsGoodInner i) {X : Finset (C.pi (n + 1) hk).Idx} (hX : IsConn X) (y : goodFields f h.split.reference Ω R Λ t' Q) :
    ∃ (Ψ : ba.A.outerI ((S₀).innerSet Λ) → Quad ba.walk N) (u : ba.A.outerI ((S₀).innerSet Λ) → Site (SequenceAverages.N0 ba.walk) → (Matrix (Fin N) (Fin N) ℂ)ˣ),
      let q : Quad ba.walk N := ⟨(o.Dy y).U, 0, 0, _root_.CoreLean.current (aC ba.walk) (S₀).P.hG (o.Dy y).U⟩
      let VR : (LBond ba.walk → Matrix (Fin N) (Fin N) ℂ) → Finset ba.A.cubes.Idx → ℂ := fun f Y =>
        ba.A.cutPot ((S₀).innerSet Λ) ((S₀).bondComp Λ) ((S₀).compRegion ba.u.m) Y q f + ba.A.uncutPot ((S₀).innerSet Λ) ((S₀).bondComp Λ) ((S₀).compRegion ba.u.m) Y q Ψ u f
      let VW : (LBond ba.walk → Matrix (Fin N) (Fin N) ℂ) → (LBond ba.walk → Matrix (Fin N) (Fin N) ℂ) → Finset ba.A.cubes.Idx → ℂ := fun f a Y =>
        ba.A.changePot ((S₀).innerSet Λ) ((S₀).bondComp Λ) ((S₀).compRegion ba.u.m) Y Ψ u a (f - a)
      let VT : (LBond ba.walk → Matrix (Fin N) (Fin N) ℂ) → Finset ba.A.cubes.Idx → ℂ := fun f Y => ba.A.tailOuterPot ((S₀).innerSet Λ) ba.u.rr Y q f
      let fy := outerDataAt 𝒮 ω₀ ba.A (fun y => stepTermAout y.1) y
      let ay := outerVarAt 𝒮 ω₀ ba.A (fun y => stepTermAout y.1) y
      (i.vR y = VR fy ∧ i.vW y = VW fy ay) ∧
      ∀ {Pr : Type} [NormedAddCommGroup Pr] [NormedSpace ℂ Pr] (f a : Pr → LBond ba.walk → Matrix (Fin N) (Fin N) ℂ) (l₀ : Pr), AnalyticAt ℂ f l₀ → AnalyticAt ℂ a l₀ →
        AnalyticAt ℂ (fun l => ba.A.remainderTerm (stepGrid (S₀).seqDom ba.hj) (VR (f l)) X) l₀ ∧ AnalyticAt ℂ (fun l => ba.A.remainderTerm (stepGrid (S₀).seqDom ba.hj) (VW (f l) (a l)) X) l₀ ∧
          AnalyticAt ℂ (fun l => ba.A.remainderTerm (stepGrid (S₀).seqDom ba.hj) (VT (f l)) X) l₀ := by
  obtain ⟨Ψ, u, h1, h2, h3⟩ := hi.forms
  refine ⟨Ψ y, u y, ⟨h1 y, h2 y⟩, fun f a l₀ hf ha => ⟨?_, ?_, ?_⟩⟩
  · exact Finset.analyticAt_fun_sum _ fun Y' hY' => (h3 X hX y Y' ((@Finset.mem_filter _ _ (_) _ _).1 hY').1 ((@Finset.mem_filter _ _ (_) _ _).1 hY').2 f a l₀ hf ha).1
  · exact Finset.analyticAt_fun_sum _ fun Y' hY' => (h3 X hX y Y' ((@Finset.mem_filter _ _ (_) _ _).1 hY').1 ((@Finset.mem_filter _ _ (_) _ _).1 hY').2 f a l₀ hf ha).2
  · exact Finset.analyticAt_fun_sum _ fun Y' _ => ba.A.tailOuterPot_field_analyticAt ba.γr_nonneg ba.innerSet_subset ((hi.bg y _ ba.innerSet_subset).good.1.mono (Set.subset_univ _)) hf

end RegionObjs

end Notation

end CoreLean.WilsonLoop

end
