module

public import CoreLean.WilsonLoop.Core.RemainderBackground
public import CoreLean.WilsonLoop.Core.StepInnerValue
public import CoreLean.WilsonLoop.Core.StepPolymerParts

@[expose] public section

/-!
# The potentials of the outer field and the Gaussian integral of a step as sums over polymers

Core, the proof of `thm:step-density`, "The terms at scale `n + 1`": the number `Θ^out` and the potentials `𝐍^t(Y; A^out)` are collected into the domains of the
next scale (the numbers `v'(X)` of `eq:new-boundary-term`), and the logarithm of the Gaussian integral of the inner fields is the sum of the terms `𝖤^d(X)`.

* `quadPair_of_not_isConn`, `ActStep.tailOuterPot_of_not_isConn`: the potentials are placed on domains.
* `ActStep.sum_remainderTerm_of_not_isConn`: potentials on domains, collected on the grid of the next scale.
* `ActStep.sum_outerPolymer`: the sum of the outer potentials.
* `StepGeometry.onRegion`: the setting of a step with a smaller region of the fluctuation field (Core, the proof of `thm:step-density`, "The boundary terms vanish
  away from `Z_{n+1}`": "the region `Λ' = Λ_{n+1}`").
* `FluctStep.detPolymer`: the terms `𝖤^d(W)`; `HistoryTests.BoundaryChangeStep.log_integral_innerGaussForm`: the logarithm of the Gaussian integral.
-/

open Finset MeasureTheory
open scoped Classical Matrix Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkBridge WalkLocal PartitionUnity MultiscaleAverages
  RetainedGauge RetainedUnit SequenceOperators CompressedInverse ConcretePairing RetainedSmallField RetainedVariational
open CoreLean.WilsonLoop CoreLean.WilsonLoop.Cubes CoreLean.WilsonLoop.CubeGrid

variable {N : ℕ} [NeZero N]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- The pairings of two placed families vanish at a union which is not a domain. -/
theorem quadPair_of_not_isConn {S : SeqDom} {g : CubeGrid (SequenceAverages.N0 S)} {P₁ P₂ : Finset g.Idx → LBond S → Matrix (Fin N) (Fin N) ℂ}
    {Y : Finset g.Idx} (h₁ : IsPlaced P₁ Y) (h₂ : IsPlaced P₂ Y) (hY : ¬ IsConn Y) : quadPair P₁ P₂ Y = 0 := by
  unfold quadPair
  rw [sum_eq_zero fun q hq => sum_eq_zero fun c _ => ?_, neg_zero]
  have hq' := (mem_filter.1 hq).2
  have h0 : P₁ q.1 c * P₂ q.2 c = 0 := by
    by_contra h0
    have a1 := h₁ _ (hq' ▸ subset_union_left) _ (left_ne_zero_of_mul h0)
    have a2 := h₂ _ (hq' ▸ subset_union_right) _ (right_ne_zero_of_mul h0)
    exact hY (hq' ▸ a1.1.union a2.1 ⟨_, mem_inter.2 ⟨a1.2, a2.2⟩⟩)
  rw [h0, ntr, Matrix.trace_zero, mul_zero]

set_option hygiene false in
local notation "TT" => walkSeq S n mw hmw hC

namespace ActStep

variable {G : GaugeGroup N} {hG : G.LieInput} {rM : ℝ} {F : ActNums} {S : SeqDom} {n : ℕ} {hj : n + 1 ≤ S.k}
  {mw : ℕ} {hmw : mw ≤ (oldSeq S n).mM} {hC : RetainedBaseCells (oldSeq S n) mw} {γ CD : ℝ}
  {ΩD : Set (Tor (ellT S.L S.mT))} [Fact (S.IsWide ΩD)] (A : ActStep hG rM F hj hmw hC ΩD γ CD) {Sb : Set (Bd S n)} {r : ℝ}

/-- The potentials of the tail at the outer field are placed on domains. -/
theorem tailOuterPot_of_not_isConn (hγr : 0 ≤ F.γr) (hSb : Sb ⊆ bStarO S n) {Y : Finset A.cubes.Idx} {Φ : Quad (TT) N} (hΦ : A.AdmOn Y Φ)
    (hY : ¬ IsConn Y) (f : LBond (TT) → Matrix (Fin N) (Fin N) ℂ) : A.tailOuterPot Sb r Y Φ f = 0 :=
  quadPair_of_not_isConn (A.head_isPlaced hγr hSb hΦ) (A.gammaTail_isPlaced hγr hSb hΦ) hY

/-- **Potentials on domains, collected on the grid of the next scale** (Core, `lem:potential-collection`). -/
theorem sum_remainderTerm_of_not_isConn {H : CubeGrid (SequenceAverages.N0 (TT))} (hH : A.cubes.side ∣ H.side) {v : Finset A.cubes.Idx → ℂ}
    (hv : ∀ Y, ¬ IsConn Y → v Y = 0) : ∑ X ∈ domains H.num, A.remainderTerm H v X = ∑ Y, v Y := by
  unfold remainderTerm
  rw [sum_collectedPotential hH fun Y hY => mem_domains.1 hY]
  exact sum_subset (subset_univ _) fun Y _ hY => hv Y fun h => hY (mem_domains.2 h)

/-- **The numbers `v(Y)`** (Core, the proof of `thm:step-density`): the potentials `b(Y)` of the localised action and `V(Y)` of the further part at the domains
which do not meet the region `Λ'`, and the potentials `T(Y)` of the tail. -/
def outerPotential (_ : ActStep hG rM F hj hmw hC ΩD γ CD) (Λ₀ Λ' : Finset (scaleGrid S (n + 1)).Idx) (b V T : Finset (scaleGrid S n).Idx → ℂ) (Y : Finset (scaleGrid S n).Idx) : ℂ :=
  (if Meets Λ₀ Y ∧ Disjoint (gset S n Y) (gset S (n + 1) Λ') then b Y else 0) +
    (if IsConn Y ∧ Disjoint (gset S n Y) (gset S (n + 1) Λ') then V Y else 0) + T Y

/-- **The sum of the outer potentials over the domains of the next scale.** -/
theorem sum_outerPolymer {H : CubeGrid (SequenceAverages.N0 (TT))} (hH : A.cubes.side ∣ H.side) {Λ₀ Λ' : Finset (scaleGrid S (n + 1)).Idx}
    {b V T : Finset (scaleGrid S n).Idx → ℂ} (hT : ∀ Y, ¬ IsConn Y → T Y = 0) :
    ∑ X ∈ domains H.num, A.remainderTerm H (A.outerPotential Λ₀ Λ' b V T) X =
      (∑ Y ∈ univ.filter (fun Y => Meets Λ₀ Y ∧ Disjoint (gset S n Y) (gset S (n + 1) Λ')), b Y +
        ∑ Y ∈ (domains (scaleCells S n)).filter (fun Y => Disjoint (gset S n Y) (gset S (n + 1) Λ')), V Y) + ∑ Y, T Y := by
  have h0 : ∀ Y : Finset A.cubes.Idx, ¬ IsConn Y → A.outerPotential Λ₀ Λ' b V T Y = 0 := fun Y hY => by
    unfold outerPotential
    rw [ite_eq_right fun h => hY h.1.1, ite_eq_right fun h => hY h.1, hT Y hY, add_zero, add_zero]
  rw [A.sum_remainderTerm_of_not_isConn hH h0]
  have h1 : (univ : Finset (Finset (scaleGrid S n).Idx)).filter (fun Y => IsConn Y ∧ Disjoint (gset S n Y) (gset S (n + 1) Λ')) =
      (domains (scaleCells S n)).filter (fun Y => Disjoint (gset S n Y) (gset S (n + 1) Λ')) := Finset.ext fun Y =>
    ⟨fun h => mem_filter.2 ⟨mem_domains.2 (mem_filter.1 h).2.1, (mem_filter.1 h).2.2⟩,
      fun h => mem_filter.2 ⟨mem_univ _, mem_domains.1 (mem_filter.1 h).1, (mem_filter.1 h).2⟩⟩
  rw [← h1, sum_filter, sum_filter, ← sum_add_distrib, ← sum_add_distrib]
  rfl

end ActStep

end WalkFamilies

namespace RetainedUnit

open Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge RetainedVariational RetainedSmallField MultiscaleAverages

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {hG : G.LieInput} {R₀ : SeqDom} {P₀ : DerivedConstants hG R₀.L} {ν : SettingNumbers}
  {κ mm aV0 aV1 B₃ εBF cloc : ℝ} {k n mM : ℕ}

/-- **The setting with the fluctuation field on the bonds of a smaller region `Λ`** (Core, the proof of `thm:step-density`). -/
@[simps! -fullyApplied S Q ΩD W D OD Λ bs]
def StepGeometry.onRegion (𝒢 : StepGeometry hG R₀ P₀ ν κ mm aV0 aV1 B₃ εBF cloc k n mM) (Λ : Set 𝒢.Tr) (h : IsInner 𝒢.S n Λ) :
    StepGeometry hG R₀ P₀ ν κ mm aV0 aV1 B₃ εBF cloc k n mM :=
  { 𝒢 with Λ := Λ, bs := bStarΛ 𝒢.S n Λ, region := .inl ⟨h, rfl⟩ }

end RetainedUnit

namespace WalkFamilies.FluctStep

open Lattices SeqDom SequenceAverages SequenceIndex WalkBridge WalkLocal PartitionUnity MultiscaleAverages RetainedGauge RetainedUnit
  RetainedVariational RetainedSmallField WalkFamilies

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {hG : G.LieInput} {R₀ : SeqDom} {P₀ : DerivedConstants hG R₀.L} {ν : SettingNumbers}
  {κ mm aV0 aV1 B₃ εBF cloc : ℝ} {k n mM : ℕ} {ρ : RefNumbers} {α₀ α₁ E₀ : ℝ} {𝔫 : FluctNums}
  {𝒢 : StepGeometry hG R₀ P₀ ν κ mm aV0 aV1 B₃ εBF cloc k n mM} {𝒞 : StepCouplings ρ 𝒢 α₀ α₁ E₀} (X : FluctStep 𝔫 𝒢 𝒞)

/-- **The terms `𝖤^d(W)`** of `lem:determinant-polymers` at the background quadruple. -/
def detPolymer {Br : ℝ} (hBr : 1 ≤ Br) (W : Finset (scaleGrid 𝒢.S (n + 1)).Idx) : ℂ :=
  WalkFamilies.Ed hG (X.pset Br hBr).hmn (X.det Br hBr).ω (X.det Br hBr).K (X.det Br hBr).Sset ((X.pset Br hBr).cen (X.gs W)) X.qBg

/-- **The logarithm of the Gaussian integral over the functions on a set of bonds** (Core, `lem:determinant-polymers`(iii)): `½ N_S log(2π/γ_r) + ∑_W 𝖤^d(W)`. -/
theorem log_integral_unitRealForm {L m : ℕ} [NeZero (L * m)] (e : nn (hS 𝒢.S) 𝒢.S.mT 𝒢.S.k n = L * m) {d : WilsonLoop.StepForms hG (L * m)}
    {T : Finset (Fin 4 × Site (L * m))} (hT : bondsOf (S := 𝒢.S) e T = 𝒢.bs) (hLk : IsFormLink hG e 𝒢.ΩD d X.qBg.U X.qBg.J X.σ) {Br : ℝ} (hBr : 1 ≤ Br) :
    0 < ∫ Y, Real.exp (-WilsonLoop.unitRealForm hG d T Y / 2) ∧ ((Real.log (∫ Y, Real.exp (-WilsonLoop.unitRealForm hG d T Y / 2)) : ℝ) : ℂ) =
      ((((Module.finrank ℝ (JacReal.VR hG) * X.nBonds : ℕ) : ℝ) / 2 * Real.log (2 * Real.pi / 𝔫.F.γr) : ℝ) : ℂ) +
        ∑ W ∈ univ.filter fun W => (scaleGrid 𝒢.S (n + 1)).Conn W, X.detPolymer hBr W := by
  have hb : X.A.Bg (bondsOf (S := 𝒢.S) e T) X.qBg X.σ := hT ▸ X.bg
  have hSb : bondsOf (S := 𝒢.S) e T ⊆ bStarO 𝒢.S n := by rw [hT]; exact X.bs_sub
  have h2 : ∫ Y, Real.exp (-WilsonLoop.unitRealForm hG d T Y / 2) = X.gauss := (X.A.integral_exp_unitRealForm e hLk hSb hb).trans (by rw [hT]; rfl)
  rw [h2]
  exact X.sum_Ed hBr

end WalkFamilies.FluctStep

namespace WilsonLoop

open Lattices SeqDom SequenceAverages SequenceIndex WalkBridge WalkLocal PartitionUnity MultiscaleAverages RetainedGauge RetainedUnit
  RetainedVariational RetainedSmallField GaugeGroup GaugeGroup.LieSpace WalkFamilies Cubes CubeGrid DomainSeq
open WalkFamilies.ActStep

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {C : CubeSystem} {H : HistoryTests C G} {n : ℕ} {hk : n < C.k} {eM₁ R₂ : ℕ}
  {ℓ : Label C n} {σ : ℓ.StepChoice hk} (S : H.BoundaryChangeStep eM₁ R₂ σ) {Λ : Finset (C.r (n + 1) hk).Idx}
  {R₀ : SeqDom} {P₀ : DerivedConstants S.P.hG R₀.L} {ν : SettingNumbers} {κ mm B₃ εBF cloc ε₁ : ℝ} {ΩDs : Set (Tor (ellT S.seqDom.L S.seqDom.mT))}
  (hst : S.W.IsStepSupport H.cubeTest.hr S.P.hG H.cubeTest.a₀v H.cubeTest.a₁v B₃ εBF cloc (Data.afterStep H.cubeTest.hr n hk S.V S.Vn) ε₁ n ν.mc ν.mw ν.RW
    ΩDs) (hL : C.L = R₀.L) (Q : PairSetting S.P.hG S.seqDom) (hQ : Q.HasNumbers P₀ ν κ) (OD : OldTermData S.seqDom n)
  (hNt : IsLeast {m : ℕ | ((C.L : ℝ) ^ m)⁻¹ ≤ mm} OD.Nt) {ρ : RefNumbers} {α₀ α₁ E₀ : ℝ} {𝔫 : FluctNums}

/-- **The logarithm of the Gaussian integral of the inner fields** (Core, the proof of `thm:step-density`, "The terms at scale `n + 1`"):
`½ N_S log(2π/γ_r) + ∑_X 𝖤^d(X)`, for the setting of the step with the region `Λ_{n+1}`. -/
theorem HistoryTests.BoundaryChangeStep.log_integral_innerGaussForm {Λ' : Finset (scaleGrid S.seqDom (n + 1)).Idx}
    (hset : ∀ z : Site C.size, C.toScales.emb z ∈ gset S.seqDom (n + 1) Λ' ↔ z ∈ (C.r (n + 1) hk).unionSites Λ)
    (hin : IsInner S.seqDom n (gset S.seqDom (n + 1) Λ'))
    {𝒞 : StepCouplings ρ ((hst.toStepGeometry hL Q hQ OD hNt).onRegion (gset S.seqDom (n + 1) Λ') hin) α₀ α₁ E₀}
    (X : FluctStep 𝔫 ((hst.toStepGeometry hL Q hQ OD hNt).onRegion (gset S.seqDom (n + 1) Λ') hin) 𝒞)
    (hLk : IsFormLink S.P.hG S.size_eq ΩDs S.unitForms X.qBg.U X.qBg.J X.σ) {Br : ℝ} (hBr : 1 ≤ Br) :
    0 < ∫ Y, Real.exp (-S.innerGaussForm Λ Y / 2) ∧ ((Real.log (∫ Y, Real.exp (-S.innerGaussForm Λ Y / 2)) : ℝ) : ℂ) =
      ((((Module.finrank ℝ (JacReal.VR S.P.hG) * X.nBonds : ℕ) : ℝ) / 2 * Real.log (2 * Real.pi / 𝔫.F.γr) : ℝ) : ℂ) +
        ∑ W ∈ domains (C.pi (n + 1) hk).num, X.detPolymer hBr W := by
  obtain ⟨h1, h2⟩ := X.log_integral_unitRealForm S.size_eq (T := σ.innerBonds Λ) (S.innerSet_eq hset) hLk hBr
  refine ⟨h1, h2.trans (congrArg _ (Finset.sum_congr (Finset.ext fun W => ?_) fun _ _ => rfl))⟩
  exact ⟨fun h => mem_domains.2 (mem_filter.1 h).2, fun h => mem_filter.2 ⟨mem_univ _, mem_domains.1 h⟩⟩

end WilsonLoop

end CoreLean

end
