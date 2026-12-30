module

public import CoreLean.WilsonLoop.Core.StepBackgroundIn

@[expose] public section

/-!
# The new boundary family of a region

Core, `prop:boundary-potentials`, `prop:membership-background`, the proof of `thm:step-density`: the terms at the scale `n + 1` which are neither regular terms nor `𝐑`-terms form a family of boundary terms
with every clause of the class.

* `RTermFamily.collectedBoundaryInto_im_of_mem`: the collected terms are real at a real pair in the domains.
* `collected_mem_of_newTermPairs`: the pairs of the new terms lie in the domains of the terms which are collected at the scale `n + 1`.
* `newBoundary_bound_le`: the bound `B₀` with the rate `(9/8)κ`.
* `RegionPolymers.exists_boundaryFamily`: **the new boundary family**.
-/

open Set Filter MeasureTheory

open scoped Classical Matrix Matrix.Norms.L2Operator Topology ENNReal NNReal

noncomputable section

namespace CoreLean.WilsonLoop

open RetainedUnit Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge RetainedVariational MultiscaleAverages
  LatticePaths RelativeAverage WalkLocal PairConcrete WalkFamilies WalkBridge RetainedSmallField SequenceOperators BlockFormDirichlet BlockFormDirichlet.LayerBump
open Cubes CubeGrid Blocks
open DensityTerm.ComponentForm HistoryTests CoreTerm

section Collected

variable {N : ℕ} {G : GaugeGroup N} {C : CubeSystem}

/-- The collected boundary terms of a family of real terms are real at the pair of a gauge field which lies in the domains of the terms. -/
theorem RTermFamily.collectedBoundaryInto_im_of_mem {j : ℕ} {hj : j ≤ C.k} {R : RTermFamily N (C.pi j hj)} (hR : R.IsRealOnReal G) {n' : ℕ} (ℓ : Label C n') {m d : ℕ} (h : j + d = m)
    (hm : m ≤ C.k) (Xh : Finset (C.pi m hm).Idx) {a : ℂ} (ha : a.im = 0) (hG : G.LieInput) {U : Config N C.size} (hU : LatticeKappa.IsGField G U)
    (hmem : ∀ X, IsConn X → (C.pi j hj).unionSites X ⊆ ℓ.innerΛ j hj → PairOn.ofCurrent a hG (R.sites X) U ∈ R.domain X) :
    (R.collectedBoundaryInto ℓ h hm Xh (PairOn.ofCurrent a hG _ U)).im = 0 := by
  subst h
  show ((ℓ.collectedWeight (j + d) hm Xh : ℂ) * ∑ X ∈ (CubeSystem.collectedFrom C j d hm Xh).filter fun X ↦ (C.pi j hj).unionSites X ⊆ ℓ.innerΛ j hj, R.valueOn X (PairOn.ofCurrent a hG _ U)).im = 0
  rw [Complex.im_ofReal_mul, Complex.im_sum, Finset.sum_eq_zero fun X hX => ?_, mul_zero]
  obtain ⟨hX1, hX2⟩ := Finset.mem_filter.1 hX
  by_cases hs : R.sites X ⊆ (C.pi (j + d) hm).unionSites Xh
  · rw [R.valueOn_eq hs]
    exact hR X _ (hmem X (CubeSystem.mem_collectedFrom.1 hX1).1 hX2) (PairOn.isReal_ofCurrent hG ha hU)
  · rw [RTermFamily.valueOn, dite_eq_right hs, Complex.zero_im]

/-- **The pairs of the new terms lie in the domains of the terms which are collected** at the scale `n + 1` (`def:density`(iii), last clause). -/
theorem collected_mem_of_newTermPairs {n : ℕ} {hk : n < C.k} {ρ : CollectionRadii} {ℓ : Label C (n + 1)} {Λi : Finset (Site C.size)} {R : RTermFamily N (C.pi (n + 1) hk)}
    {Ro : (i : Fin n) → RTermFamily N (C.pi (i + 1) (Nat.succ_le_of_lt (i.2.trans hk)))} (hw : ∀ i, (Ro i).width = 0 ∨ (Ro i).width = 3) (hD : ∀ j, 1 ≤ j → j + ρ.depth C j ≤ C.k → 2 ≤ ρ.depth C j)
    {Xh : Finset (C.pi (n + 1) hk).Idx} {Y : Finset (Site C.size)} (hY : (C.pi (n + 1) hk).unionSites Xh ⊆ Y) {q : PairOn N Y} (hq : q ∈ newTermPairs (Λi := Λi) R ℓ (ρ.depth C) Ro Xh Y) (i : Fin n)
    (h : ρ.collectScale C ((i : ℕ) + 1) = n + 1) {X : Finset (C.pi (i + 1) (Nat.succ_le_of_lt (i.2.trans hk))).Idx} (hX : X ∈ Cubes.domains (C.pi (i + 1) (Nat.succ_le_of_lt (i.2.trans hk))).num)
    (hXΛ : (C.pi (i + 1) (Nat.succ_le_of_lt (i.2.trans hk))).unionSites X ⊆ ℓ.innerΛ (i + 1) (Nat.succ_le_of_lt (i.2.trans hk)))
    (hXh : (C.pi (n + 1) hk).unionSites Xh = ℓ.collectSites ρ h.le X) : ∃ hs : (Ro i).sites X ⊆ Y, q.restrict hs ∈ (Ro i).domain X := by
  have hk' : ((i : ℕ) + 1) + ρ.depth C (i + 1) ≤ C.k := h.le.trans hk
  have h1 : (Ro i).sites X ⊆ (C.pi (n + 1) hk).unionSites Xh := by
    rw [hXh]
    refine (CubeSystem.unionSites_enlargeIter_subset_contractIter ((hw i).imp id fun e => ⟨e.le, hD _ (Nat.succ_pos _) hk'⟩) hk' X).trans_eq ?_
    rw [CubeSystem.contractIter_eq_contractTo]
    rfl
  exact ⟨h1.trans hY, mem_iInter.1 (mem_iInter.1 hq.2 i) X (h1.trans hY) ⟨h, hX, hXΛ, h1⟩⟩

end Collected

section Family

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {C : CubeSystem}

/-- **The bound of the new boundary terms** (`prop:boundary-potentials`): the numbers `P(X)`, the regular terms, the `𝐑`-term, and the collected terms together, with the rate `(9/8)κ`. -/
theorem newBoundary_bound_le {H : HistoryTests C G} {n : ℕ} {hk : n < C.k} {eM₁ R₂ : ℕ} {ℓ : Label C n} {σ : ℓ.StepChoice hk} (S : H.BoundaryChangeStep eM₁ R₂ σ) {X : Finset (C.pi (n + 1) hk).Idx} (hX : IsConn X)
    {A : Finset (Site C.size)} {κ bP E₀ ϱ βC B₀ : ℝ} {bC : Fin n → ℝ} (hκ : 40 ≤ κ) (hE₀ : 0 ≤ E₀) (hϱ : 0 ≤ ϱ) (hβC : 0 ≤ βC)
    (hC : ∑ i, bC i ≤ βC * Real.exp (-(23 / 20 * κ * (C.pi (n + 1) hk).linSize X))) (hB : bP + 2 ^ 9 * ((C.L : ℝ) ^ C.eM) ^ 4 * E₀ + ϱ + βC ≤ B₀) :
    bP * Real.exp (-(9 / 8 * κ * (C.pi (n + 1) hk).linSize X)) + ((C.cells (n + 1) hk).pointsIn ((C.pi (n + 1) hk).unionSites X ∩ A)).card * (E₀ * Real.exp (-(23 / 20 * κ) * (C.pi (n + 1) hk).linSize X)) +
      ϱ * Real.exp (-(23 / 20 * κ) * (C.pi (n + 1) hk).linSize X) + ∑ i, bC i ≤ B₀ * Real.exp (-(9 / 8 * κ) * (C.pi (n + 1) hk).linSize X) := by
  have hl : linearSize S.seqDom (n + 1) (gset S.seqDom (n + 1) X) = (C.pi (n + 1) hk).linSize X := (WalkFamilies.linearSize_gset (S := S.seqDom) hk X).trans (S.linSize_eq_d hX).symm
  have h := S.newBoundary_sum_le hX (A := A) (κ := κ) (κ' := 9 / 8 * κ) (κ₁ := 9 / 8 * κ + 2) (κE := 23 / 20 * κ) (κR := 23 / 20 * κ) (e₁ := 0) (Cd := 0) (b₃ := bP * Real.exp (-(9 / 8 * κ * (C.pi (n + 1) hk).linSize X)))
    (b₄ := 0) (b₅ := 0) (b₆ := 0) (b₇ := 0) (β₃ := bP) (β₄ := 0) (β₅ := 0) (β₆ := 0) (βC := βC) (a := 0) (E₀ := E₀) (ϱ := ϱ) (B₀ := B₀) (bC := bC) (by linarith only [hκ]) (by linarith only [hκ]) (by linarith only [])
    (by linarith only [hκ]) (by linarith only [hκ]) le_rfl le_rfl le_rfl le_rfl le_rfl hβC le_rfl hE₀ hϱ (by rw [hl]) (by rw [zero_mul]) (by rw [zero_mul]) (by rw [zero_mul]) (by rw [mul_zero]) hC (by linarith only [hB])
  linarith only [h]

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

/-- The clauses at the last scale for a term whose last families are `R` and `B`. -/
theorem lastClauses_of_eq {c : DensityConstants C G} {Sp : DensitySpaces N C} {u : CoreTerm C G (n + 1)} {φ : Site C.size → ℝ} {R : RTermFamily N (C.pi ((Fin.last n : Fin (n + 1)) + 1) (u.label.succ_le_k (Fin.last n)))}
    {B : BoundaryFamily N (C.pi ((Fin.last n : Fin (n + 1)) + 1) (u.label.succ_le_k (Fin.last n))) ((Fin.last n : Fin (n + 1)) + 1) u.Pending} {ad : Finset (C.pi ((Fin.last n : Fin (n + 1)) + 1) (u.label.succ_le_k (Fin.last n))).Idx → Set (Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ)}
    (eφ : u.action.cutoff (n + 1) = φ) (eR : u.rFamily (Fin.last n) = R) (eB : u.bFamily (Fin.last n) = B)
    (hφ : u.label.IsCutoff (n + 1) u.label.ord_le φ)
    (hR : R.IsBounded G (fun X ↦ Sp.pairs (n + 1) (R.sites X) (c.fR * c.α₀ (n + 1)) (c.fR * c.α₁ (n + 1))) (C.r (n + 1) u.label.ord_le) (c.ϱ (n + 1)) c.κ)
    (hRo : R.HasOpenDomains G) (hRr : R.IsRealOnReal G)
    (hB : ∃ ρ : BoundaryRadii, B.IsBounded G (u.label.boundaryDomains (Fin.last n)) (fun X ↦ Sp.layerPairsIn (n + 1) u.label.Ω (fun i ↦ c.fR * c.α₀ i) (fun i ↦ c.fR * c.α₁ i) u.label.support (B.support X))
        (u.label.rotationLayers (n + 1) u.label.ord_le) ρ (u.label.boundaryGeometry (n + 1) u.label.ord_le) u.formation.boundaryBonds ad c.B₀ c.κ ∧
      (∀ X ∈ u.label.boundaryDomains (Fin.last n), ∀ F p, ∀ s ∈ B.domain X F p, s.2.1 ∈ ad X) ∧
      B.HasOpenDomains G (u.label.boundaryDomains (Fin.last n)) (u.label.rotationLayers (n + 1) u.label.ord_le) ρ (u.label.boundaryGeometry (n + 1) u.label.ord_le) u.formation.boundaryBonds ad ∧
      ρ.rotation = c.rotationRadius ∧ ρ.field = c.boundaryFieldRadius ∧ ad = u.boundaryRotations c ρ (Fin.last n))
    (hBp : ∀ X ∈ u.label.boundaryDomains (Fin.last n), ¬ B.PendingFree X → (u.label.nearRelics (n + 1) ((C.pi (n + 1) u.label.ord_le).unionSites (Cubes.enlargeIter B.width X))).Nonempty)
    (hBs : B.ReadsOn (u.label.boundaryDomains (Fin.last n)) u.label.support)
    (hBr : B.ReadsRotatedFields G (u.label.boundaryDomains (Fin.last n)) fun X ↦ (u.label.nearRelics (n + 1) ((C.pi (n + 1) u.label.ord_le).unionSites (Cubes.enlargeIter B.width X))).biUnion C.relicAnchors)
    (hBc : ∀ (j : Fin (n + 1)) (h : c.collection.collectScale C ((j : ℕ) + 1) = n + 1), ∀ X ∈ Cubes.domains (C.pi (j + 1) (u.label.succ_le_k j)).num,
      (C.pi (j + 1) (u.label.succ_le_k j)).unionSites X ⊆ u.label.innerΛ (j + 1) (u.label.succ_le_k j) →
        ∀ Xh ∈ u.label.boundaryDomains (Fin.last n), (C.pi (n + 1) u.label.ord_le).unionSites Xh = u.label.collectSites c.collection h.le X →
          ¬ (C.pi (n + 1) u.label.ord_le).unionSites Xh ⊆ u.label.innerΛ (n + 1) u.label.ord_le → ∀ F p, ∀ s ∈ B.domain Xh F p,
            ∃ hX : (u.rFamily j).sites X ⊆ B.support Xh, s.1.restrict hX ∈ (u.rFamily j).domain X)
    (hBre : B.IsRealOnReal G) : u.LastClauses c Sp := by
  subst eφ eR eB
  obtain ⟨ρ, b1, b2, b3, b4, b5, rfl⟩ := hB
  exact ⟨hφ, hR, hRo, ⟨ρ, b1, b2, b3, b4, b5⟩, hBp, hBs, hBr, hBc, hRr, hBre⟩

/-- The bound of the last boundary family for a term whose last family is `B`. -/
theorem hasFreshBoundary_of_eq {Φ : StepFrame C G} {hk : n < C.k} {u : CoreTerm C G (n + 1)} {B : BoundaryFamily N (C.pi ((Fin.last n : Fin (n + 1)) + 1) (u.label.succ_le_k (Fin.last n))) ((Fin.last n : Fin (n + 1)) + 1) u.Pending} {ρ : BoundaryRadii}
    {ad : Finset (C.pi ((Fin.last n : Fin (n + 1)) + 1) (u.label.succ_le_k (Fin.last n))).Idx → Set (Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ)} (eB : u.bFamily (Fin.last n) = B)
    (hB : B.IsBounded G (u.label.boundaryDomains (Fin.last n)) (fun X ↦ Φ.Sp.layerPairsIn (n + 1) u.label.Ω (fun i ↦ Φ.c.fR * Φ.c.α₀ i) (fun i ↦ Φ.c.fR * Φ.c.α₁ i) u.label.support (B.support X))
      (u.label.rotationLayers (n + 1) hk) ρ (u.label.boundaryGeometry (n + 1) hk) u.formation.boundaryBonds ad Φ.c.B₀ (9 / 8 * Φ.c.κ))
    (had : ad = u.boundaryRotations Φ.c ρ (Fin.last n)) (h1 : ρ.rotation = Φ.c.rotationRadius) (h2 : ρ.field = Φ.c.boundaryFieldRadius)
    (hd : u.IsDefinedLast Φ.c Φ.D₀ hk Φ.Q₀ Φ.ρ Φ.roots Φ.τr (Φ.fluct u.formation)) : Φ.HasFreshBoundary hk u := by
  subst eB had
  exact ⟨⟨ρ, hB, h1, h2⟩, hd⟩

/-- **The background of the step lies in the domains of all terms of the new action** (`prop:membership-background`), for new families `R` and `B` whose terms are defined at the joined pairs. -/
theorem backgroundIn_newTerm (hs : StepFrame.IsSplitSetting Φ.c D f T 𝒲.B t') {Q : Set (t.stepTermField Φ.c f T Ω R Λ)} {hn₀ : n ≤ Φ.D₀.toSeqDom.k} (ht : Φ.IsStepTerm hn₀ Rf D t)
    (hf : f.StateLocal) (hΛ : (Label.StepChoice.ofCascade (ℓ := t.label) Ω R Λ).newΛ = Λ) (hR : R ⊆ t.label.regionInnerCubes Ω) (hW : (stepLabel T Ω R Λ).supportPlus ⊆ (T.W Ω).sites)
    (hε : Φ.c.historyTests.newDataConstant T.ε ≤ Φ.c.cubeTest.a₁v) (hεb : Φ.c.historyTests.newDataConstant T.ε ≤ 𝒲.cb) (h0 : n = 0 → Φ.c.historyTests.newDataConstant T.ε ≤ Φ.δd 0)
    (hm : Measurable (t.stepTermIntegrand Φ.c f T hs.reference Ω R t' Λ)) (φ : Site C.size → ℝ)
        (Rn : (hj : n + 1 ≤ C.k) → RTermFamily N (C.pi (n + 1) hj))
    (Bn : (hj : n + 1 ≤ C.k) → BoundaryFamily N (C.pi (n + 1) hj) (n + 1) t.Pending) (e a : ℝ) (w : StepWeights (f := f) T (Ω := Ω) (R := R) (Λ := Λ))
    (hRd : (Rn hk).IsDefinedOnDeep Φ.D₀ Φ.Q₀ Φ.ρ Φ.roots) (hRw : (Rn hk).width = 0 ∨ (Rn hk).width = 3) (hRt : ∀ X ∈ Cubes.domains (C.pi (n + 1) hk).num, PairOn.trivial ∈ (Rn hk).domain X)
    (hBd : ∀ X ∈ (stepLabel T Ω R Λ).boundaryDomains (Fin.last n), ∃ lam : ℝ, (lam = 7 / 8 ∨ lam = 1) ∧
      (t.newFamilyData (.ofCascade Ω R Λ) T.hLR (Bn hk) X).IsDefined Φ.D₀ Φ.c Φ.Q₀ Φ.ρ Φ.roots Φ.Da Φ.θmv Φ.τr (Φ.fluct (t.formation.step hk (.ofCascade Ω R Λ) T.hLR)) (stepLabel T Ω R Λ).Ω (n + 1) lam)
    (hBr : BoundaryFamily.ReadsOn (π := C.pi ((Fin.last n : Fin (n + 1)) + 1) ((stepLabel T Ω R Λ).succ_le_k (Fin.last n))) (Bn hk) ((stepLabel T Ω R Λ).boundaryDomains (Fin.last n)) (stepLabel T Ω R Λ).support)
    {y : t.stepTermField Φ.c f T Ω R Λ} (hy : y ∈ stepNewHistory hs.reference t' Q)
        {F h : ScaleForms N C.size} (p : t.Pending)
    (hF : (fun l => Form1.cast eN (F l)) ∈ Φ.fluct (t.formation.step hk (.ofCascade Ω R Λ) T.hLR)) (hFl : ∀ l μ x, F l μ x ∈ G.lie)
    (hh : ∀ l, 1 ≤ l → l ≤ n + 1 → ∀ μ x, h l μ x ∈ G.lie ∧ ‖h l μ x‖ < Φ.c.boundaryFieldRadius l / 2) :
    (t.action.extend (stepLabel T Ω R Λ) Φ.c.collection φ Rn Bn e).BackgroundIn (stepLabel T Ω R Λ) (C.spacing 0) Φ.c.hG (Φ.Sp.regularPairs Φ.c) Φ.Sp.derived
      (fieldStep hs.reference y).background.toConfig F p h := by
  have hne : ∀ j : Fin n, (j : ℕ) + 1 ≠ n + 1 := fun j => by have := j.isLt; omega
  have eR : ∀ j : Fin n, (t.action.extend (stepLabel T Ω R Λ) Φ.c.collection φ Rn Bn e).R (j + 1) (t.label.succ_le_k j) = t.rFamily j := fun j => TermAction.extend_R_of_ne _ _ _ _ _ _ _ (hne j) _
  have eB : ∀ j : Fin n, (t.action.extend (stepLabel T Ω R Λ) Φ.c.collection φ Rn Bn e).B (j + 1) (t.label.succ_le_k j) = t.bFamily j := fun j => TermAction.extend_B_of_ne _ _ _ _ _ _ _ (hne j) _
  have eR' : (t.action.extend (stepLabel T Ω R Λ) Φ.c.collection φ Rn Bn e).R (n + 1) hk = Rn hk := TermAction.extend_R_self _ _ _ _ _ _ _ hk
  have eB' : (t.action.extend (stepLabel T Ω R Λ) Φ.c.collection φ Rn Bn e).B (n + 1) hk = Bn hk := TermAction.extend_B_self _ _ _ _ _ _ _ hk
  have eD : ∀ j : Fin n, (stepLabel T Ω R Λ).boundaryDomains j.castSucc = t.label.boundaryDomains j := boundaryDomains_stepLabel
  have eS : 1 ≤ n → (stepLabel T Ω R Λ).support = t.label.support := Label.step_support _ _
  -- the `𝐑`-terms
  have hRr : ∀ j : Fin (n + 1), ((t.action.extend (stepLabel T Ω R Λ) Φ.c.collection φ Rn Bn e).R (j + 1) ((stepLabel T Ω R Λ).succ_le_k j)).IsDefinedOnDeep Φ.D₀ Φ.Q₀ Φ.ρ Φ.roots ∧
      ((t.action.extend (stepLabel T Ω R Λ) Φ.c.collection φ Rn Bn e).R (j + 1) ((stepLabel T Ω R Λ).succ_le_k j)).width ≤ 3 ∧
      ∀ X ∈ Cubes.domains (C.pi (j + 1) ((stepLabel T Ω R Λ).succ_le_k j)).num, PairOn.trivial ∈ ((t.action.extend (stepLabel T Ω R Λ) Φ.c.collection φ Rn Bn e).R (j + 1) ((stepLabel T Ω R Λ).succ_le_k j)).domain X := fun j => by
    rcases Fin.eq_castSucc_or_eq_last j with ⟨j, rfl⟩ | rfl
    · have key : ∀ R' : RTermFamily N (C.pi (j + 1) (t.label.succ_le_k j)), R' = t.rFamily j →
          R'.IsDefinedOnDeep Φ.D₀ Φ.Q₀ Φ.ρ Φ.roots ∧ R'.width ≤ 3 ∧ ∀ X ∈ Cubes.domains (C.pi (j + 1) (t.label.succ_le_k j)).num, PairOn.trivial ∈ R'.domain X := by
        rintro _ rfl
        obtain ⟨r, hr⟩ := ht.rTerms_defined ⟨j.succ, ∅⟩ (Nat.succ_pos _)
        exact ⟨RTermFamily.IsDefinedOnJoined.deep Φ.D₀ (t.label.succ_le_k j) hr, by rcases (ht.isTerm.rTerm j).width_eq with h | h <;> omega, (ht.isTerm.rTerm j).trivial_mem⟩
      exact key _ (eR j)
    · have key : ∀ R' : RTermFamily N (C.pi (n + 1) hk), R' = Rn hk → R'.IsDefinedOnDeep Φ.D₀ Φ.Q₀ Φ.ρ Φ.roots ∧ R'.width ≤ 3 ∧ ∀ X ∈ Cubes.domains (C.pi (n + 1) hk).num, PairOn.trivial ∈ R'.domain X := by
        rintro _ rfl
        exact ⟨hRd, by rcases hRw with h | h <;> omega, hRt⟩
      exact key _ eR'
  -- the boundary terms and the relic terms
  have hdef : (newTerm hΛ hm φ Rn Bn e a w Q).IsDefinedOnMoves Φ.c Φ.D₀ hk Φ.Q₀ Φ.ρ Φ.roots Φ.Da Φ.θmv Φ.τr (Φ.fluct (t.formation.step hk (.ofCascade Ω R Λ) T.hLR)) :=
    isDefinedOnMoves_stepNewTerm hΛ Φ.c.collection φ Rn Bn e (fun _ h => h.1) ht.defined hBd
  have hyo := hasOldField_of_mem ht.isTerm hs hR hy
  have hJ := fun j (hj : j ≤ n + 1) A => strict_fieldStep_below (Λ := Λ) hs ht hf hR hW hε hεb h0 hyo hj A
  have hB := hdef.background_mem (U := (fieldStep hs.reference y).background.toConfig) (F := F) (h := h) (Ω := (stepLabel T Ω R Λ).toDomainSeq.toSeqDom.Ω)
    (fun j => by
      rcases Fin.eq_castSucc_or_eq_last j with ⟨j, rfl⟩ | rfl
      · have key : ∀ B' : BoundaryFamily N (C.pi (j + 1) (t.label.succ_le_k j)) (j + 1) t.Pending, B' = t.bFamily j → ∀ 𝒟' : Finset (Finset (C.pi (j + 1) (t.label.succ_le_k j)).Idx), 𝒟' = t.label.boundaryDomains j →
            ∀ W', W' = t.label.support → B'.ReadsOn 𝒟' W' := by
          rintro _ rfl _ rfl _ rfl
          exact ht.isTerm.boundary_readsOn j
        exact key _ (eB j) _ (eD j) _ (eS (Nat.one_le_of_lt j.2))
      · have key : ∀ B' : BoundaryFamily N (C.pi (n + 1) hk) (n + 1) t.Pending, B' = Bn hk → BoundaryFamily.ReadsOn (π := C.pi ((Fin.last n : Fin (n + 1)) + 1) ((stepLabel T Ω R Λ).succ_le_k (Fin.last n))) B' ((stepLabel T Ω R Λ).boundaryDomains (Fin.last n)) (stepLabel T Ω R Λ).support := by
          rintro _ rfl
          exact hBr
        exact key _ eB')
    (fun r hr => by
      have h1 : 1 ≤ n := (t.label.relic_scale r hr).1.trans (t.label.relic_scale r hr).2
      have h2 := ht.isTerm.relic_readsOn r hr
      rw [← eS h1] at h2
      exact h2)
    𝒲.pn.θmv_nonneg (fun m => (Φ.c.collection.ρ₂_pos m).le) (fun m h1 hm => (𝒲.pn.rotation_mem m h1 (hm.trans hk)).1.le) hF hFl p (fun _ _ => rfl) hh (fun j hj A => ⟨_, (hJ j hj A).1⟩)
    (fun j hj A Zs => (hJ j hj A).2 _ Zs) (isRegularIn_fieldStep (Λ := Λ) hs ht hf hR hW hε hεb h0 hyo)
  exact backgroundIn_fieldStep hs ht hf hR hW hε hεb h0 hyo (fun j => (hRr j).1) (fun j => (hRr j).2.1) (fun j => (hRr j).2.2) hB.1 hB.2

/-- **The new boundary family of a region**: with the cut-off of the new scale it has the clauses of the class at the scale `n + 1`, its values at the backgrounds of the step are those of `P(X)` without
the regular terms and the `𝐑`-terms, and the backgrounds lie in the domains. -/
theorem RegionPolymers.exists_boundaryFamily {𝒯 : TorusStep 𝒲 hk Rf D} {hs : StepFrame.IsSplitSetting Φ.c D f T 𝒲.B t'} {hΛ : (Label.StepChoice.ofCascade (ℓ := t.label) Ω R Λ).newΛ = Λ}
    (P : RegionPolymers (f := f) 𝒯 T hs.reference Ω R Λ hΛ t') {hn₀ : n ≤ Φ.D₀.toSeqDom.k} (ht : Φ.IsStepTerm hn₀ Rf D t) (hf : f.StateLocal)
    (hRf : ∀ j (hj : j ≤ C.k), 1 ≤ j → j ≤ n → Φ.IsRFamily hj (Rf j hj)) (hR : R ⊆ t.label.regionInnerCubes Ω) (hεb : Φ.c.historyTests.newDataConstant T.ε ≤ 𝒲.cb)
    (hW : (stepLabel T Ω R Λ).supportPlus ⊆ (T.W Ω).sites) (hε : Φ.c.historyTests.newDataConstant T.ε ≤ Φ.c.cubeTest.a₁v)
    (h0 : n = 0 → Φ.c.historyTests.newDataConstant T.ε ≤ Φ.δd 0)
    (hfl : ∀ y ∈ stepNewHistory hs.reference t' P.Q, t.stepFluct Φ.c f T Ω R Λ y ∈
        (t.formation.step hk (.ofCascade Ω R Λ) T.hLR).fluctClass G Φ.s Φ.K₁ Φ.K₂)
    (hm : Measurable (t.stepTermIntegrand Φ.c f T hs.reference Ω R t' Λ)) (a : ℝ) :
    ∃ (φ : Site C.size → ℝ) (Bn : (hj : n + 1 ≤ C.k) → BoundaryFamily N (C.pi (n + 1) hj) (n + 1) t.Pending),
      let u := newTerm hΛ hm φ (fun _ => 𝒯.Rn) Bn (stepNewConst T Ω R Λ Φ.c.collection
          (𝒯.E + 𝒯.Eg) 𝒯.Rn P.cd) a P.w P.Q
      (∀ y ∈ stepNewHistory hs.reference t' P.Q, ∀ X ∈ (stepLabel T Ω R Λ).boundaryDomains
          (Fin.last n), (Bn hk X (PairOn.ofCurrent (C.spacing 0) Φ.c.hG _
          (fieldStep hs.reference y).background.toConfig)
          (t.stepFluct Φ.c f T Ω R Λ y) (t.pending (t.stepTermBase Φ.c f T Ω R Λ y)) 1
          fun i ↦ (t.formation.step hk (.ofCascade Ω R Λ) T.hLR).boundaryFields Φ.c.boundaryParams (fieldStep hs.reference y).background (i + 1)) =
        newBoundaryTerm (P.Pt y) (𝒯.E + 𝒯.Eg) 𝒯.Rn (C.spacing 0) Φ.c.hG ((stepLabel T Ω R Λ).Λ
            (n + 1)) ((stepLabel T Ω R Λ).innerΛ (n + 1) hk)
            (fieldStep hs.reference y).background.toConfig X +
          ∑ j : Fin n, if h' : (j + 1 : ℕ) + Φ.c.collection.depth C (j + 1) = n + 1 then
            (t.action.R (j + 1) (t.label.succ_le_k j)).collectedBoundaryInto (stepLabel T Ω R Λ) h' hk X
              (PairOn.ofCurrent (C.spacing 0) Φ.c.hG _ (fieldStep hs.reference y).background.toConfig) else 0) ∧
      u.LastClauses Φ.c Φ.Sp ∧ Φ.HasFreshBoundary hk u ∧
      (∀ y ∈ stepNewHistory hs.reference t' P.Q, (t.action.extend (stepLabel T Ω R Λ) Φ.c.collection
          φ (fun _ => 𝒯.Rn) Bn
        (stepNewConst T Ω R Λ Φ.c.collection (𝒯.E + 𝒯.Eg) 𝒯.Rn P.cd)).BackgroundIn
            (stepLabel T Ω R Λ) (C.spacing 0) Φ.c.hG (Φ.Sp.regularPairs Φ.c) Φ.Sp.derived
          (fieldStep hs.reference y).background.toConfig (t.stepFluct Φ.c f T Ω R Λ y) (t.pending (t.stepTermBase Φ.c f T Ω R Λ y))
          ((t.formation.step hk (.ofCascade Ω R Λ) T.hLR).boundaryFields Φ.c.boundaryParams (fieldStep hs.reference y).background)) ∧
      ∀ X ∈ (stepLabel T Ω R Λ).boundaryDomains (Fin.last n), ∃ lam : ℝ, (lam = 7 / 8 ∨ lam = 1) ∧
        (t.newFamilyData (.ofCascade Ω R Λ) T.hLR (Bn hk) X).IsDefined Φ.D₀ Φ.c Φ.Q₀ Φ.ρ Φ.roots Φ.Da Φ.θmv Φ.τr (Φ.fluct (t.formation.step hk (.ofCascade Ω R Λ) T.hLR)) (stepLabel T Ω R Λ).Ω (n + 1) lam := by
  have hU : ∀ y : t.stepTermField Φ.c f T Ω R Λ, LatticeKappa.IsGField G (fieldStep hs.reference y).background.toConfig := fun _ => GField.isGField_toConfig _
  have hϑ := hs.threshold
  have hb := boundaryFields_step_lt (hT := hs.reference) (Q := P.Q) (Λ := Λ) ht hf hs hR hεb
  have hold₁ : ∀ y ∈ stepNewHistory hs.reference t' P.Q, HasOldField hs.reference y := fun y hy =>
      hasOldField_of_mem ht.isTerm hs hR hy
  have hbg := fun y hy => strict_fieldStep (Λ := Λ) hs ht hf hR hW hε hεb h0 (hold₁ y hy)
  have hreg := fun y hy => isRegularIn_fieldStep (Λ := Λ) hs ht hf hR hW hε hεb h0 (hold₁ y hy)
  have hRn := 𝒯.Rn_isBounded hRf hk
  have hEc := 𝒲.Ec_nonneg (n + 1) hk
  have hE₀ : 0 ≤ Φ.c.E₀ + Φ.c.Ec (n + 1) / 2 := by linarith only [hEc, 𝒲.E₀_pos]
  have hϱn : 0 ≤ Φ.c.ϱ (n + 1) / 2 := div_nonneg (𝒲.classes.ϱ_nonneg _) zero_le_two
  have hM1 : 1 ≤ C.eM := Nat.one_le_iff_ne_zero.2 fun h => by
    have h2 := 𝒲.block_le
    rw [h, pow_zero] at h2
    have h3 : 1 ≤ C.L ^ 𝒲.ν.mc := Nat.one_le_pow _ _ C.L_pos
    have h4 := Nat.mul_le_mul_left (2 * (27 + C.L)) h3
    omega
  have hF : ∀ y ∈ stepNewHistory hs.reference t' P.Q, ∀ i μ x, t.stepFluct Φ.c f T Ω R Λ y i μ x ∈
      G.lie := fun y hy => by
    obtain ⟨x, hx, hx'⟩ := exists_fluct_stepTermBase hf hs.isBoundaryChange hs.numbers (hs.outer Ω) hR hϑ (hold₁ y hy)
    exact stepFluct_mem_lie y (hx' ▸ ht.isTerm.fluct_mem x hx)
  have hcast : ∀ {m : ℕ} (e : C.size = m) (e' : m = C.size) (A : Form1 N C.size), Form1.cast e' (Form1.cast e A) = A := by rintro _ rfl _ A; rfl
  have hF𝔉 : ∀ y ∈ stepNewHistory hs.reference t' P.Q, (fun l => Form1.cast eN
      (t.stepFluct Φ.c f T Ω R Λ y l)) ∈ Φ.fluct (t.formation.step hk
      (.ofCascade Ω R Λ) T.hLR) := fun y hy =>
    show (fun l => Form1.cast Φ.D₀.size_eq_N0.symm (Form1.cast eN (t.stepFluct Φ.c f T Ω R Λ y l))) ∈ (t.formation.step hk (.ofCascade Ω R Λ) T.hLR).fluctClass G Φ.s Φ.K₁ Φ.K₂ from
      Set.mem_of_eq_of_mem (funext fun l => hcast eN Φ.D₀.size_eq_N0.symm (t.stepFluct Φ.c f T Ω R Λ y l)) (hfl y hy)
  have hb' : ∀ y ∈ stepNewHistory hs.reference t' P.Q, ∀ l, 1 ≤ l → l ≤ n + 1 → ∀ μ x,
      (t.formation.step hk (.ofCascade Ω R Λ) T.hLR).boundaryFields Φ.c.boundaryParams
      (fieldStep hs.reference y).background l μ x ∈ G.lie ∧
      ‖(t.formation.step hk (.ofCascade Ω R Λ) T.hLR).boundaryFields Φ.c.boundaryParams (fieldStep hs.reference y).background l μ x‖ < Φ.c.boundaryFieldRadius l / 2 := fun y hy l h1 hl μ x => by
    refine ⟨(hb y hy l μ x).1, ?_⟩
    by_cases hx : (μ, x) ∈ Sbn l
    · exact (hb y hy l μ x).2 hx h1 (hl.trans hk)
    · rw [Label.Formation.boundaryFields_eq_zero_of_notMem _ _ hx, norm_zero]
      exact half_pos (𝒲.pn.field_mem l h1 (hl.trans hk)).1
  have hrbv : BoundaryRadii.IsValid ⟨Φ.c.rotationRadius, 1, Φ.c.boundaryFieldRadius⟩ (n + 1) :=
    ⟨fun i h1 hi => 𝒲.pn.rotation_mem i h1 (hi.trans hk), Or.inr rfl, fun i h1 hi => 𝒲.pn.field_mem i h1 (hi.trans hk)⟩
  -- the bounds of the collected terms
  let bC : Finset (C.pi (n + 1) hk).Idx → Fin n → ℝ := fun X i => if (i + 1 : ℕ) + Φ.c.collection.depth C (i + 1) = n + 1 then
    collectedConst C Φ.c.κ (Φ.c.collection.depth C) Φ.c.ϱ (i + 1) * Real.exp (-(23 / 20 * Φ.c.κ * (C.pi (n + 1) hk).linSize X)) else 0
  have hcc : ∀ j, 0 ≤ collectedConst C Φ.c.κ (Φ.c.collection.depth C) Φ.c.ϱ j := fun j => by
    unfold collectedConst
    exact mul_nonneg (by positivity) (𝒲.classes.ϱ_nonneg j)
  have hbC₀ : ∀ X i, 0 ≤ bC X i := fun X i => by
    change 0 ≤ ite _ _ _
    split_ifs
    exacts [mul_nonneg (hcc _) (Real.exp_pos _).le, le_rfl]
  have hbC : ∀ X, ∑ i, bC X i ≤ Φ.c.Ec (n + 1) / 2 * Real.exp (-(23 / 20 * Φ.c.κ * (C.pi (n + 1) hk).linSize X)) := fun X => by
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right (𝒲.classes.collected_le n hk) (Real.exp_pos _).le)
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by rw [ite_mul, zero_mul]
  obtain ⟨Dat, val, ⟨⟨h1, h2, h3⟩, h4, h5, h6, h7⟩, h8, hT, h9⟩ := HistoryTests.BoundaryChangeStep.exists_newFamily (S := S₀) (D₀ := Φ.D₀) (hn₀ := hn₀) (k := kR) (Q := Φ.Q₀) (ρ := Φ.ρ) (𝓡 := Φ.roots)
    (τ := Φ.τr) (𝔉 := Φ.fluct (t.formation.step hk (.ofCascade Ω R Λ) T.hLR)) (Pd := Φ.Pd) (A₀ := fun i => Φ.c.fR * Φ.c.α₀ i) (A₁ := fun i => Φ.c.fR * Φ.c.α₁ i)
    (hj := hk) (h := ht.isTerm) (h28 := 𝒲.classes.le_L) (hM1 := hM1) (hR24 := fun j hj => 𝒲.R24 j (hj.trans hk)) (hGc := G.isClosed_mats) (hle := 𝒲.classes.complex) (hρ := 𝒲.classes.valid)
    (hρ₂ := 𝒲.pn.ρ₂_pos n hk) (hRM := 𝒲.three_mul_L_le)
    (h𝔉c := fun fl hl => Label.Formation.mem_fluctClass_congr (t.formation.step hk (.ofCascade Ω R Λ) T.hLR) (fun i hi => (congrArg (Form1.cast Φ.D₀.size_eq_N0.symm) (cutForms_of_le hi)).symm) hl)
    (hkR := by omega) (hSp := 𝒲.pn.layerPairs_eq) (hQβ := rfl) (hQB := rfl) (hα₀ := 𝒲.pn.radii₀ n hk) (hα₁ := 𝒲.pn.radii₁ n hk) (hα₂ := fun l hl => 𝒲.pn.gauge₀ l (hl.trans hk))
    (hgaugeN := fun X U hU hr => by
      have h := LayerGauges.mono_radii (zero_le_one.trans Φ.Q₀.one_le_Br)
        (𝒲.pn.gauges (stepLabel T Ω R Λ) le_rfl hk ((stepLabel T Ω R Λ).boundarySupport (n + 1) hk 0 kR X) (fun _ _ => rfl) hU ⟨hr.plaq, hr.current⟩)
        (r' := fun l => Φ.ρ.gaugeFactor .large * Φ.ρ.ρ₀ l) fun l _ => mul_le_mul_of_nonneg_right 𝒲.classes.valid.lt_one.le (𝒲.classes.valid.ρ₀_nonneg l)
      exact ⟨h.box_class, h.box_top⟩)
    (hgaugeA := fun j hj A hA U hU hr => by
      have h := 𝒲.pn.gauges t.label hj (hj.trans hk.le) A (Ω := (S₀).seqDom.Ω) (fun l hl => congrArg C.toScales.toTorus (Label.step_Ω_of_ne (.ofCascade Ω R Λ) T.hLR (by omega))) hU ⟨hr.plaq, hr.current⟩
      rw [Finset.inter_eq_left.2 hA] at h
      exact ⟨h.box_class, h.box_top⟩)
    (hE := 𝒯.E_add_Eg_isReadRegular hRf) (hE₀ := hE₀) (hRb := hRn.1) (hRo := hRn.2.1) (hϱ := hϱn) (hw := rfl) (hnew := ⟨_, hRn.2.2⟩)
    (ho := ht.isTerm.rTerm) (hoo := ht.isTerm.rTerm_open) (hϱo := fun i => 𝒲.classes.ϱ_nonneg _) (hdefR := ht.rTerms_defined) (bC := bC) (hbC₀ := hbC₀)
    (hbC := fun X hX i hD => by
      have h := isCollectedBound_const 𝒲.classes.le_L (ϱ := Φ.c.ϱ) 𝒲.classes.rate (i := (i : ℕ) + 1) (D := Φ.c.collection.depth C) (𝒲.classes.ϱ_nonneg _) (Φ.c.collection.one_le_depth _) (Nat.succ_le_of_lt (i.2.trans hk)) hD hk
        (Xh := X) (Cubes.mem_domains.1 (Finset.mem_filter.1 hX).1)
      rwa [show bC X i = _ from ite_eq_left hD])
    (hΛ := hΛ) (hmw := P.hmw) (hC := P.hC) (hθ := P.θ_nonneg) (hθ' := P.θ_lt) (hε := P.ε_pos) (hθr := P.rotation_le) (hτ := P.τr_le) (hν := P.ρ₁_le) (hγ₀ := P.ρ₀_le) (hν1 := P.ν₁_lt) (htγ := P.t₀_le)
    (hrb := hrbv) (h𝔉 := P.outer) (𝒟₀ := P.𝒟₀) (h𝒟f := P.pending_free) (hgood := P.good)
    (Ωs := stepNewHistory hs.reference t' P.Q) (F := fun y => t.stepFluct Φ.c f T Ω R Λ y) (p :=
        fun y => t.pending (t.stepTermBase Φ.c f T Ω R Λ y))
    (U := fun y => (fieldStep hs.reference y.1).background.toConfig)
    (hb := fun y i => (t.formation.step hk (.ofCascade Ω R Λ) T.hLR).boundaryFields Φ.c.boundaryParams (fieldStep hs.reference y.1).background (i + 1))
    (hF := fun y => hF y.1 y.2) (hF𝔉 := fun y => hF𝔉 y.1 y.2) (hU := fun y => hU y.1) (hbl := fun y i μ x => (hb y.1 y.2 _ μ x).1)
    (hbb := fun y i μ x _ => ⟨G.lie_subset_lieC (hb y.1 y.2 _ μ x).1, (hb' y.1 y.2 (i + 1) (Nat.succ_pos _) i.2 μ x).2.trans_le (div_le_div_of_nonneg_right
      (le_mul_of_one_le_right (𝒲.pn.field_mem (i + 1) (Nat.succ_pos _) ((Nat.succ_le_of_lt i.2).trans hk)).1.le (le_add_of_nonneg_right (by positivity))) zero_le_two)⟩)
    (hboff := fun y l μ x hx => Label.Formation.boundaryFields_eq_zero_of_notMem _ _ hx) (hbg := fun y => hbg y.1 y.2) (hreg := fun y => ⟨(hreg y.1 y.2).plaq, (hreg y.1 y.2).current⟩) (Pt := fun y => P.Pc y)
    (hEm := P.read) (hP := P.part) (B₀ := Φ.c.B₀) (κ := 9 / 8 * Φ.c.κ)
    (hB := fun X hX => newBoundary_bound_le S₀ (Cubes.mem_domains.1 (Finset.mem_filter.1 hX).1) 𝒲.pn.κ_ge hE₀ hϱn (div_nonneg hEc zero_le_two) (hbC X) (by linarith only [𝒲.pn.B₀_ge n hk, P.bP_le]))
  have e : PairConcrete.aC (S₀).seqDom = ((C.spacing 0 : ℝ) : ℂ) := congrArg _ (stepLabel T Ω R Λ).toDomainSeq.a0_toSeqDom
  rw [e] at h9
  -- the old `𝐑`-terms at the backgrounds
  have hdeep : ∀ i : Fin n, (t.rFamily i).IsDefinedOnDeep Φ.D₀ Φ.Q₀ Φ.ρ Φ.roots := fun i => by
    obtain ⟨r, hr⟩ := ht.rTerms_defined ⟨i.succ, ∅⟩ (Nat.succ_pos _)
    exact RTermFamily.IsDefinedOnJoined.deep Φ.D₀ (t.label.succ_le_k i) hr
  have hold : ∀ y ∈ stepNewHistory hs.reference t' P.Q, ∀ (i : Fin n) X,
      IsConn X → (C.pi (i + 1) (t.label.succ_le_k i)).unionSites X ⊆ (stepLabel T Ω R Λ).innerΛ
      (i + 1) (t.label.succ_le_k i) →
      PairOn.ofCurrent (aC Φ.D₀.toSeqDom) Φ.c.hG ((t.rFamily i).sites X) (fieldStep hs.reference y).background.toConfig ∈ (t.rFamily i).domain X := fun y hy i X hX hXΛ =>
    mem_rTerm_fieldStep hs ht hf hR hW hε hεb h0 (hold₁ _ hy) (Nat.succ_pos _) (Nat.succ_le_succ i.2.le) (hdeep i) (by rcases (ht.isTerm.rTerm i).width_eq with h | h <;> omega) hX hXΛ
  -- the sum is real at the backgrounds
  have him : ∀ y ∈ stepNewHistory hs.reference t' P.Q, ∀ X, (newBoundaryTerm (P.Pt y)
      (𝒯.E + 𝒯.Eg) 𝒯.Rn (aC (S₀).seqDom) Φ.c.hG ((stepLabel T Ω R Λ).Λ (n + 1))
      ((stepLabel T Ω R Λ).innerΛ (n + 1) hk)
      (fieldStep hs.reference y).background.toConfig X + ∑ i : Fin n, if hD : ((i : ℕ) + 1) + Φ.c.collection.depth C (i + 1) = n + 1 then
        (t.rFamily i).collectedBoundaryInto (stepLabel T Ω R Λ) hD hk X (PairOn.ofCurrent (aC (S₀).seqDom) Φ.c.hG ((C.pi (n + 1) hk).unionSites X) (fieldStep hs.reference y).background.toConfig) else 0).im = 0 := fun y hy X => by
    have hr : ∀ Y, (PairOn.ofCurrent (aC (S₀).seqDom) Φ.c.hG Y (fieldStep hs.reference y).background.toConfig).IsReal G := fun Y => PairOn.isReal_ofCurrent Φ.c.hG (Complex.ofReal_im _) (hU y)
    rw [Complex.add_im, Complex.im_sum, Finset.sum_eq_zero fun i _ => ?_, add_zero]
    · unfold newBoundaryTerm
      rw [Complex.sub_im, Complex.sub_im, P.Pt_eq y hy X, Complex.ofReal_im]
      have a1 : (if (C.pi (n + 1) hk).unionSites X ⊆ (stepLabel T Ω R Λ).Λ (n + 1) then ∑ z ∈ (C.cells (n + 1) hk).pointsIn ((C.pi (n + 1) hk).unionSites X ∩ (stepLabel T Ω R Λ).innerΛ (n + 1) hk),
          (𝒯.E + 𝒯.Eg) X (PairOn.ofCurrent (aC (S₀).seqDom) Φ.c.hG ((C.pi (n + 1) hk).unionSites X)
              (fieldStep hs.reference y).background.toConfig) z else 0).im = 0 := by
        split_ifs
        · rw [Complex.im_sum]
          refine Finset.sum_eq_zero fun z _ => ?_
          change (𝒯.E X _ z + 𝒯.Eg X _ z).im = 0
          rw [Complex.add_im, 𝒯.E_im (hr _), 𝒯.Eg_im (hr _), add_zero]
        · exact Complex.zero_im
      have a2 : (if (C.pi (n + 1) hk).unionSites X ⊆ (stepLabel T Ω R Λ).innerΛ (n + 1) hk then 𝒯.Rn X (PairOn.ofCurrent (aC (S₀).seqDom) Φ.c.hG (𝒯.Rn.sites X) (fieldStep hs.reference y).background.toConfig) else 0).im = 0 := by
        split_ifs
        exacts [𝒯.Rn_im (hr _), Complex.zero_im]
      rw [a1, a2, sub_zero, sub_zero]
    · split_ifs with hD
      · exact RTermFamily.collectedBoundaryInto_im_of_mem (ht.isTerm.real.rTerm _ _ (Nat.succ_pos _) i.2) _ hD hk X (Complex.ofReal_im _) Φ.c.hG (hU y) (hold y hy i)
      · exact Complex.zero_im
  rw [e] at him
  -- the numbers `P(X)` are the real parts of the parts
  have hre : ∀ y ∈ stepNewHistory hs.reference t' P.Q, ∀ (a : ℂ) X (q : ℂ),
      (newBoundaryTerm (P.Pc y) (𝒯.E + 𝒯.Eg) 𝒯.Rn a Φ.c.hG ((stepLabel T Ω R Λ).Λ (n + 1))
      ((stepLabel T Ω R Λ).innerΛ (n + 1) hk)
      (fieldStep hs.reference y).background.toConfig X + q).re = (newBoundaryTerm (P.Pt y)
          (𝒯.E + 𝒯.Eg) 𝒯.Rn a Φ.c.hG ((stepLabel T Ω R Λ).Λ (n + 1))
          ((stepLabel T Ω R Λ).innerΛ (n + 1) hk)
        (fieldStep hs.reference y).background.toConfig X + q).re := fun y hy a X q => by
    unfold newBoundaryTerm
    rw [Complex.add_re, Complex.add_re, Complex.sub_re, Complex.sub_re, Complex.sub_re, Complex.sub_re, P.Pt_eq y hy X, Complex.ofReal_re]
  -- the cut-off function of the new scale
  obtain ⟨φ, hφ⟩ : ∃ φ : Site C.size → ℝ, (stepLabel T Ω R Λ).IsCutoff (n + 1) hk φ := by
    refine ⟨fun x => if x ∈ (stepLabel T Ω R Λ).Λ (n + 1) then 1 else 0, fun x => ?_, fun x => ?_, fun x hx => ite_eq_right hx, fun x hx => ite_eq_left ?_⟩
    · split_ifs <;> norm_num
    · split_ifs <;> norm_num
    · exact CubeGrid.unionSites_inner_subset _ (CubeGrid.mem_unionSites_of_mem_shrink hx ((dinf_self x).trans_le (Nat.zero_le _)))
  -- the rotations at the anchors
  have hrot : ∀ (Bn' : (hj : n + 1 ≤ C.k) → BoundaryFamily N (C.pi (n + 1) hj) (n + 1) t.Pending) (e' : ℝ) (hw0 : (Bn' hk).width = 0),
      (fun X => (stepLabel T Ω R Λ).anchorRotations N (n + 1) ((C.pi (n + 1) hk).unionSites (enlargeIter 0 X)) fun m => 1 * (C.anchorConst * Φ.c.collection.ρ₂ m) * 2⁻¹ ^ (n + 1 - m)) =
        (newTerm hΛ hm φ (fun _ => 𝒯.Rn) Bn' e' a P.w P.Q).boundaryRotations Φ.c ⟨Φ.c.rotationRadius, 1, Φ.c.boundaryFieldRadius⟩ (Fin.last n) := fun Bn' e' hw0 => by
    funext X
    have key : ∀ B' : BoundaryFamily N (C.pi (n + 1) hk) (n + 1) t.Pending, B'.width = 0 →
        ((stepLabel T Ω R Λ).anchorRotations N (n + 1) ((C.pi (n + 1) hk).unionSites (enlargeIter 0 X)) fun m => 1 * (C.anchorConst * Φ.c.collection.ρ₂ m) * 2⁻¹ ^ (n + 1 - m)) =
          {r | ∀ i ∈ (stepLabel T Ω R Λ).nearRelics (n + 1) ((C.pi (n + 1) hk).unionSites (Cubes.enlargeIter B'.width X)),
            ∀ y ∈ C.relicAnchors i, AnchorBound (r y) (1 * (C.anchorConst * Φ.c.collection.ρ₂ i.1) * 2⁻¹ ^ (n + 1 - i.1))} := fun B' h => by rw [h]; rfl
    exact key _ ((congrArg BoundaryFamily.width (TermAction.extend_B_self _ _ _ _ _ _ _ hk)).trans hw0)
  have hκ : Φ.c.κ ≤ 9 / 8 * Φ.c.κ := by linarith only [𝒲.κ_nonneg]
  have hB₀ : 0 ≤ Φ.c.B₀ := by
    have h := 𝒲.pn.B₀_ge n hk
    have h' : 0 ≤ 2 ^ 9 * ((C.L : ℝ) ^ C.eM) ^ 4 * (Φ.c.E₀ + Φ.c.Ec (n + 1) / 2) := mul_nonneg (by positivity) hE₀
    linarith only [h, h', P.bP_nonneg, P.bP_le, hEc, hϱn]
  refine ⟨φ, fun _ => _, fun y hy X hX => ((h9 X hX ⟨y, hy⟩).2).trans (Complex.ext ((Complex.ofReal_re _).trans (hre y hy _ X _)) ((Complex.ofReal_im _).trans (him y hy X).symm)), ?_,
    hasFreshBoundary_of_eq (TermAction.extend_B_self _ _ _ _ _ _ _ hk) h1 ?_ rfl rfl
      (isDefinedLast_stepNewTerm hΛ Φ.c.collection φ (fun _ => 𝒯.Rn) _ _ fun X hX => h8 X hX .large), fun y hy => ?_, fun X hX => ⟨1, Or.inr rfl, (h8 X hX .strict).isDefined _ _ _⟩⟩
  · refine lastClauses_of_eq (TermAction.extend_cutoff_self _ _ _ _ _ _ _) (TermAction.extend_R_self _ _ _ _ _ _ _ hk) (TermAction.extend_B_self _ _ _ _ _ _ _ hk) hφ
      { hRn.1 with norm_le := fun X hX q hq => (hRn.1.norm_le X hX q hq).trans (mul_exp_linSize_le _ (half_le_self (𝒲.classes.ϱ_nonneg _)) (𝒲.classes.ϱ_nonneg _) (by linarith only [𝒲.κ_nonneg]) X) }
      hRn.2.1 (fun X q _ hr => 𝒯.Rn_im hr) (ad := fun X => (stepLabel T Ω R Λ).anchorRotations N (n + 1) ((C.pi (n + 1) hk).unionSites (enlargeIter 0 X)) fun m => 1 * (C.anchorConst * Φ.c.collection.ρ₂ m) * 2⁻¹ ^ (n + 1 - m))
      ⟨⟨Φ.c.rotationRadius, 1, Φ.c.boundaryFieldRadius⟩, { h1 with norm_le := fun X hX F p s hsd => (h1.norm_le X hX F p s hsd).trans (mul_exp_linSize_le _ le_rfl hB₀ hκ X) }, h2, h3, rfl, rfl, hrot _ _ rfl⟩ h4 h5 h6 ?_ h7
    intro j h X hX hXin Xh hXh hXs hnot F p s hsd
    rcases Fin.eq_castSucc_or_eq_last j with ⟨j, rfl⟩ | rfl
    · have key : ∀ R' : RTermFamily N (C.pi (j + 1) (t.label.succ_le_k j)), R' = t.rFamily j → ∃ hX' : R'.sites X ⊆ (stepLabel T Ω R Λ).boundarySupport (n + 1) hk 0 kR Xh, s.1.restrict hX' ∈ R'.domain X := by
        rintro _ rfl
        exact collected_mem_of_newTermPairs (Ro := fun i => t.rFamily i) (fun i => (ht.isTerm.rTerm i).width_eq) 𝒲.classes.two_le_depth ((stepLabel T Ω R Λ).enlargeIter_subset_boundarySupport (n + 1) hk 0 kR Xh)
          (hT Xh hXh F p s hsd) j h hX hXin hXs
      exact key _ (TermAction.extend_R_of_ne _ _ _ _ _ _ _ (by have := j.isLt; simp only [Fin.val_castSucc]; omega) _)
    · exact absurd h (by have := Φ.c.collection.one_le_depth (C := C) (n + 1); change ¬ (n + 1) + Φ.c.collection.depth C (n + 1) = n + 1; omega)
  · exact hrot _ _ rfl
  · exact backgroundIn_newTerm (Q := P.Q) hs ht hf hΛ hR hW hε hεb h0 hm φ (fun _ => 𝒯.Rn) _ _ a P.w (RTermFamily.IsDefinedOnJoined.deep Φ.D₀ hk (hRn.2.2.of_large 𝒲.classes.valid .strict)) hRn.1.width_eq hRn.1.trivial_mem (fun X hX => ⟨1, Or.inr rfl, (h8 X hX .strict).isDefined _ _ _⟩) h5 hy _ (hF𝔉 y hy) (hF y hy) (hb' y hy)

end Family

end CoreLean.WilsonLoop

end
