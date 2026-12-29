module

public import CoreLean.WilsonLoop.Core.DensityStepValue
public import CoreLean.WilsonLoop.Core.DensityClassRead
public import CoreLean.WilsonLoop.Core.CreatedInvariance
public import CoreLean.WilsonLoop.Core.ArgOldRTerms
public import CoreLean.WilsonLoop.Core.OldTermsLink
public import CoreLean.WilsonLoop.Core.OldPotentialsAtBackground
public import CoreLean.WilsonLoop.Core.RegionIdentity

@[expose] public section

/-!
# The old terms well inside the region of a step

Core, the proof of `thm:step-density` (`BALABAN_CORE.tex`): for a set `X` in `Ω_{n+1}`, the domains `Y` of the scale `n` with `Ŷ^{∼3} ⊂ X` contain no boundary term, no relic term,
and no site at which the coupling weight differs from zero, and their old `𝐑`-terms are the terms which are not yet collected.

* `HistoryTests.BoundaryChangeStep.sites_subset_of_hat`: the domains of the old terms which contribute to `Y` lie in `X`.
* `HistoryTests.BoundaryChangeStep.bdIdx_not_hat`, `cutWeight_eq_zero_inside`: no boundary or relic term contributes to `Y`, and the coupling weight vanishes there.
* `HistoryTests.BoundaryChangeStep.mem_rIdx_inside`: the terms of the `𝐑`-part.
* `HistoryTests.BoundaryChangeStep.densityRest_inside`: **the potentials of the old terms inside the region** are those of the `𝐑`-terms which are not yet collected.
-/

/-- A domain of a boundary term meets `Z_j^∼`. -/
theorem CoreLean.WilsonLoop.Label.not_disjoint_of_mem_boundaryDomains {C : CoreLean.WilsonLoop.CubeSystem} {m : ℕ} {ℓ : CoreLean.WilsonLoop.Label C m} {j : Fin m}
    {X : Finset (C.pi (j + 1) (ℓ.succ_le_k j)).Idx} (h : X ∈ ℓ.boundaryDomains j) : ¬ Disjoint ((C.pi (j + 1) (ℓ.succ_le_k j)).unionSites X) (ℓ.enlargedZ (j + 1) (ℓ.succ_le_k j)) :=
  (Finset.mem_filter.1 h).2.2

open Set Filter

open scoped Classical Matrix Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean.WilsonLoop

open RetainedUnit Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge RetainedVariational MultiscaleAverages
  LatticePaths RelativeAverage AxialReference WalkLocal PairConcrete RemainderLocal BlockPaths AverageHolo ParamExp WalkFamilies WalkBridge RetainedSmallField SequenceOperators BlockFormDirichlet BlockFormDirichlet.LayerBump
open Cubes CubeGrid Blocks

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

section Pot

variable {S : SeqDom} {n : ℕ} {hG : G.LieInput} {rM : ℝ} {F : WalkNums} {hj : n < S.k} {mw : ℕ} {hmw' : mw ≤ (oldSeq S n).mM} {hC : RetainedBaseCells (oldSeq S n) mw} {Q : PairSetting hG S}
  {U : Config N (SequenceAverages.N0 S)} {γ B κp c₁₂ C₁₉ a₃ a₅ αb C₁₇ : ℝ} {ΩD : Set (Tor (ellT S.L S.mT))} [Fact (S.IsWide ΩD)]
  (O : StepObjs hG rM F hj hmw' hC ΩD Q U γ B κp c₁₂ C₁₉ a₃ a₅ αb C₁₇)

/-- The potentials of functions which vanish are zero. -/
theorem layerPot_eq_zero_of_terms (q : Quad (walkSeq S n mw hmw' hC) N) (g : ℝ) (A : Fd N S n) (T : Finset (FinerIdx hj.le)) (Φ : FinerIdx hj.le → Form1 N (SequenceAverages.N0 S) → ℂ)
    (hT : ∀ i ∈ T, Cubes.IsConn i.2 ∧ FormReads i.dom (Φ i)) (Y : Finset (scaleGrid S n).Idx) (h : ∀ i ∈ T, i.hat ⊆ Y → Φ i = fun _ => 0) : layerPot O q g A T Φ hT Y = 0 := by
  rw [layerPot_eq_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  by_cases hi : i.1.hat ⊆ Y
  · unfold constituentPot rangedPotential
    refine Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun σ _ => ?_
    have h0 : cauchyConstituent (Φ i.1) (StepCubes.stepZeta S n k) = fun _ => 0 := funext fun H => by
      unfold cauchyConstituent
      rw [h i.1 i.2 hi]
      simp only [deriv_const, intervalIntegral.integral_zero]
    have h1 : ((layerCauchyTerm i.1 (hT i.1 i.2).1 (Φ i.1) (hT i.1 i.2).2).constituent (mem_stepSupp hj.le) k).fn O q g A Y = fun _ => 0 := funext fun s => congrFun h0 _
    exact (congrArg (fun f => _ • term Finset.univ.toList σ f 0) h1).trans ((congrArg (_ • ·) (term_zero _ _ _)).trans (smul_zero _))
  · exact constituentPot_eq_zero q fun _ _ hY => hi hY

/-- **Two families of old terms with the same terms in `Y` have the same potential of `Y`.** -/
theorem layerPot_congr_terms {q q' : Quad (walkSeq S n mw hmw' hC) N} (hq : q = q') {g g' : ℝ} (hg : g = g') (A : Fd N S n) {T T' : Finset (FinerIdx hj.le)}
    {Φ Φ' : FinerIdx hj.le → Form1 N (SequenceAverages.N0 S) → ℂ} (hΦ : Φ = Φ') (hT : ∀ i ∈ T, Cubes.IsConn i.2 ∧ FormReads i.dom (Φ i)) (hT' : ∀ i ∈ T', Cubes.IsConn i.2 ∧ FormReads i.dom (Φ' i))
    {Y : Finset (scaleGrid S n).Idx} (h : ∀ i, i.hat ⊆ Y → (i ∈ T ↔ i ∈ T')) : layerPot O q g A T Φ hT Y = layerPot O q' g' A T' Φ' hT' Y := by
  subst hq hg hΦ
  exact (layerPot_filter q g A T Φ hT Y (T' := T.filter fun i => i.hat ⊆ Y) (Finset.filter_subset _ _) fun i hi hY => Finset.mem_filter.2 ⟨hi, hY⟩).trans
    (layerPot_filter q g A T' Φ hT' Y (T' := T.filter fun i => i.hat ⊆ Y) (fun i hi => (h i (Finset.mem_filter.1 hi).2).1 (Finset.mem_filter.1 hi).1)
      fun i hi hY => Finset.mem_filter.2 ⟨(h i hY).2 hi, hY⟩).symm

/-- The potentials of the terms in several layers depend on the functions of the given domains only. -/
theorem layerPot_congr_on (q : Quad (walkSeq S n mw hmw' hC) N) (g : ℝ) (A : Fd N S n) {T : Finset (FinerIdx hj.le)} {Φ Φ' : FinerIdx hj.le → Form1 N (SequenceAverages.N0 S) → ℂ} (h : ∀ i ∈ T, Φ i = Φ' i)
    (hT : ∀ i ∈ T, Cubes.IsConn i.2 ∧ FormReads i.dom (Φ i)) (hT' : ∀ i ∈ T, Cubes.IsConn i.2 ∧ FormReads i.dom (Φ' i)) (Y : Finset (scaleGrid S n).Idx) : layerPot O q g A T Φ hT Y = layerPot O q g A T Φ' hT' Y := by
  rw [layerPot_eq_sum, layerPot_eq_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have key : ∀ (F F' : Form1 N (SequenceAverages.N0 S) → ℂ) (_ : F = F') (k : Cubes.IsConn i.1.2 ∧ FormReads i.1.dom F) (k' : Cubes.IsConn i.1.2 ∧ FormReads i.1.dom F'),
      constituentPot O q g A (stepActive S n i.1.natural) (fun m => (layerCauchyTerm i.1 k.1 F k.2).constituent (mem_stepSupp hj.le) m) Y =
        constituentPot O q g A (stepActive S n i.1.natural) (fun m => (layerCauchyTerm i.1 k'.1 F' k'.2).constituent (mem_stepSupp hj.le) m) Y := by
    rintro F _ rfl k k'
    rfl
  exact key _ _ (h i.1 i.2) (hT i.1 i.2) (hT' i.1 i.2)

/-- The potential of a weight which vanishes on the sets of the terms with the centre in `Y`. -/
theorem weightedPot_eq_zero_of_cutWeight (q : Quad (walkSeq S n mw hmw' hC) N) (g : ℝ) (A : Fd N S n) {w : Site (SequenceAverages.N0 S) → ℝ} {Y : Finset (scaleGrid S n).Idx}
    (h : ∀ i : FinerIdx hj.le, i.hat ⊆ Y → cutWeight S n mw hmw' hC w i = fun _ => 0) : weightedPot O q g A w Y = 0 :=
  layerPot_eq_zero_of_terms O q g A _ _ _ Y fun i _ hiY => funext fun H => by
    unfold weightTerm actionW
    rw [h i hiY]
    simp only [Complex.ofReal_zero, zero_mul, ite_self, Finset.sum_const_zero, neg_zero]

/-- **The sum of the three potentials of the old terms** at a domain to which neither the weight nor a boundary term contributes: the potential of the `𝐑`-terms at the pair of the quadruple. -/
theorem restPot_eq {q q' : Quad (walkSeq S n mw hmw' hC) N} (hq : q' = q) {V : Config N (SequenceAverages.N0 S)} (hV : V = q.U) (hJ : q.J = _root_.CoreLean.current (aC S) hG q.U) {g : ℝ} {A : Fd N S n}
    {T T' : Finset (FinerIdx hj.le)} {f : FinerIdx hj.le → Config N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S) → ℂ} (hT : ∀ i ∈ T, Cubes.IsConn i.2 ∧ ReadsOn i.dom (f i))
    {Φ : FinerIdx hj.le → Form1 N (SequenceAverages.N0 S) → ℂ} (hΦ : Φ = fun i => pairFn hG (WilsonLoop.quadPair q) (f i)) (hT' : ∀ i ∈ T', Cubes.IsConn i.2 ∧ FormReads i.dom (Φ i))
    {Y : Finset (scaleGrid S n).Idx} (h : ∀ i, i.hat ⊆ Y → (i ∈ T ↔ i ∈ T')) {w : Site (SequenceAverages.N0 S) → ℝ} (hw : ∀ i : FinerIdx hj.le, i.hat ⊆ Y → cutWeight S n mw hmw' hC w i = fun _ => 0) {ι : Type*} {T₂ : Finset ι}
    {τ : ι → BoundaryTerm N S n hj.le} (hb : ∀ i ∈ T₂, ¬ (τ i).idx.hat ⊆ Y) :
    finerPot O q' g A V T f hT Y + weightedPot O q' g A w Y + boundaryPot O q' g A T₂ τ Y = layerPot O q g A T' Φ hT' Y := by
  subst hq hV hΦ
  have e3 : boundaryPot O q' g A T₂ τ Y = 0 := reachPot_eq_zero _ fun j hj' hjY => hb j.1 (Finset.mem_sigma.1 hj').1 hjY
  have hT₁ : ∀ i ∈ T, Cubes.IsConn i.2 ∧ FormReads i.dom (pairFn hG (WilsonLoop.quadPair q') (f i)) := fun i hi => ⟨(hT i hi).1, (hT i hi).2.formReads_pairFn hG _⟩
  rw [weightedPot_eq_zero_of_cutWeight O q' g A hw, e3, add_zero, add_zero]
  exact (layerPot_background (O := O) (q := q') (Y := Y) (g := g) (A := A) hT hT₁ fun _ _ μ x _ => congrFun (congrFun hJ μ) x).symm.trans (layerPot_congr_terms O rfl rfl A rfl hT₁ hT' h)

end Pot

variable [CompactSpace G.carrier] {C : CubeSystem} {H : HistoryTests C G} {n : ℕ} {hk : n < C.k} {eM₁ R₂ : ℕ} {t : CoreTerm C G n} {σ : t.label.StepChoice hk}

namespace HistoryTests.BoundaryChangeStep

variable {S : H.BoundaryChangeStep eM₁ R₂ σ} {hj : n + 1 ≤ S.seqDom.k} {X : Finset (C.pi (n + 1) hk).Idx} {Y : Finset (scaleGrid S.seqDom n).Idx}

/-- **The domains of the old terms which contribute to `Y` lie in `X`.** -/
theorem sites_subset_of_hat (hY : coarseSet S.seqDom hj Y ⊆ (X : Finset (stepGrid S.seqDom hj).Idx)) {i : FinerIdx (S := S.seqDom) (Nat.le_of_succ_le hj)} (hi : i.hat ⊆ Y) {x : Site C.size}
    (hx : (C.pi i.1 ((Nat.lt_succ_iff.1 i.1.2).trans hk.le)).cubeOf x ∈ i.2) : x ∈ (C.pi (n + 1) hk).unionSites X := by
  have hxY : (stepGrid S.seqDom (Nat.le_of_succ_le hj)).cubeOf (x.cast (t.label.step σ S.hLR).toDomainSeq.size_eq_N0) ∈ (Y : Finset (stepGrid S.seqDom (Nat.le_of_succ_le hj)).Idx) := by
    refine hi (CubeGrid.mem_cover.2 ⟨_, hx, ?_⟩)
    rw [← cubeOf_stepGrid (t.label.step σ S.hLR).toDomainSeq ((Nat.lt_succ_iff.1 i.1.2).trans hk.le) x]
    exact CubeGrid.parent_cubeOf (side_dvd (S := S.seqDom) (hn := Nat.le_of_succ_le hj) i.1) _
  have h1 : S.seqDom.ef (x.cast (t.label.step σ S.hLR).toDomainSeq.size_eq_N0) ∈ gset S.seqDom n (Cubes.enlargeIter 3 Y) :=
    (gset_subset_iff (Nat.le_of_succ_le hj)).2 (Cubes.subset_enlargeIter 3 Y) ((ef_mem_gset_iff (Nat.le_of_succ_le hj)).2 hxY)
  have h2 := (gset_subset_iff hj).2 hY (gset_enlarge_subset hj _ h1)
  rw [DomainSeq.ef_cast_eq_emb, gset_eq_toTorus (t.label.step σ S.hLR).toDomainSeq hk] at h2
  exact Scales.emb_mem_toTorus.1 h2

/-- `Ω_{n+1} ⊂ Λ_j^{∼-1}` for `j ≤ n`. -/
theorem Ω_subset_innerΛ (hnest : t.label.IsNested) {j : ℕ} (hjn : j ≤ n) : (t.label.step σ S.hLR).Ω (n + 1) ⊆ t.label.innerΛ j (hjn.trans hk.le) :=
  ((t.label.step σ S.hLR).toDomainSeq.Ω_anti (Nat.succ_le_succ hjn)).trans (t.label.step_Ω_succ_subset_innerΛ hnest σ S.hLR hjn)

variable (hnest : t.label.IsNested) (hXΩ : (C.pi (n + 1) hk).unionSites X ⊆ (t.label.step σ S.hLR).Ω (n + 1)) (hY : coarseSet S.seqDom hj Y ⊆ (X : Finset (stepGrid S.seqDom hj).Idx))

include hnest hXΩ hY in
/-- **No boundary term and no relic term contributes to `Y`.** -/
theorem bdIdx_not_hat (hcube : ∀ r (hr : r ∈ t.label.relics), C.IsMarkedCube r.1 (t.label.relic_scale_le_k hr) r.2 (t.action.relic r (t.label.relic_scale_le_k hr)).cube) {i : FinerIdx (S := (t.label.step σ S.hLR).toDomainSeq.toSeqDom) (Nat.le_of_succ_le hj) ⊕ {r // r ∈ t.label.relics}}
    (hi : i ∈ TermAction.bdSet t.label (t.label.step σ S.hLR).toDomainSeq (Nat.le_of_succ_le hj)) : ¬ (t.action.bdIdx t.label (t.label.step σ S.hLR).toDomainSeq (Nat.le_of_succ_le hj) i).hat ⊆ Y := by
  intro hh
  have key : ∀ {x : Site C.size}, (C.pi (t.action.bdIdx t.label (t.label.step σ S.hLR).toDomainSeq (Nat.le_of_succ_le hj) i).1
      ((Nat.lt_succ_iff.1 (t.action.bdIdx t.label (t.label.step σ S.hLR).toDomainSeq (Nat.le_of_succ_le hj) i).1.2).trans hk.le)).cubeOf x ∈ (t.action.bdIdx t.label (t.label.step σ S.hLR).toDomainSeq (Nat.le_of_succ_le hj) i).2 →
      ∀ j (hjn : j ≤ n), x ∈ t.label.innerΛ j (hjn.trans hk.le) := fun hx j hjn => S.Ω_subset_innerΛ hnest hjn (hXΩ (sites_subset_of_hat hY hh hx))
  rcases i with ⟨⟨j, hjn⟩, Z⟩ | ⟨r, hr⟩
  · have h1 : (⟨⟨j, hjn⟩, Z⟩ : FinerIdx (S := (t.label.step σ S.hLR).toDomainSeq.toSeqDom) (Nat.le_of_succ_le hj)) ∈ TermAction.bIdx t.label (t.label.step σ S.hLR).toDomainSeq (Nat.le_of_succ_le hj) :=
      Finset.inl_mem_disjSum.1 hi
    have h2 := (Finset.mem_sigma.1 h1).2
    rcases j with _ | j
    · exact absurd h2 (Finset.notMem_empty _)
    · have h3 : Z ∈ t.label.boundaryDomains ⟨j, Nat.lt_of_succ_lt_succ hjn⟩ := h2
      obtain ⟨x, hx, hx'⟩ := Finset.not_disjoint_iff.1 (Label.not_disjoint_of_mem_boundaryDomains h3)
      rw [← Label.compl_innerΛ, Finset.mem_compl] at hx'
      exact hx' (key (CubeGrid.mem_unionSites.1 hx) (j + 1) (Nat.lt_succ_iff.1 hjn))
  · obtain ⟨c, hc⟩ : ∃ c, c = (t.action.relic r (t.label.relic_scale_le_k hr)).cube := ⟨_, rfl⟩
    have h1 : c ∈ (C.pi r.1 (t.label.relic_scale_le_k hr)).inner r.2 := hc ▸ (hcube r hr).1
    have h2 : (C.pi r.1 (t.label.relic_scale_le_k hr)).centre c ∈ r.2 := CubeGrid.unionSites_inner_subset r.2 (CubeGrid.mem_unionSites.2 ((CubeGrid.cubeOf_centre c).symm ▸ h1))
    have h3 := key (x := (C.pi r.1 (t.label.relic_scale_le_k hr)).centre c) (Finset.mem_singleton.2 ((CubeGrid.cubeOf_centre c).trans hc)) r.1 (t.label.relic_scale r hr).2
    exact Finset.disjoint_left.1 (t.label.relic_disjoint_Λ r hr) h2 (CubeGrid.shrinkSites_subset _ _ h3)

include hnest hXΩ hY in
/-- **The coupling weight vanishes on the sets of the terms which contribute to `Y`**, if the cut-offs are one on the sets `Λ_j^{∼-1}`. -/
theorem cutWeight_eq_zero_inside {mw : ℕ} {hmw' : mw ≤ (oldSeq S.seqDom n).mM} {hC : RetainedBaseCells (oldSeq S.seqDom n) mw} {φ : ℕ → Site C.size → ℝ}
    (hφ : ∀ j (hj : j ≤ n), 1 ≤ j → ∀ x ∈ t.label.innerΛ j (hj.trans hk.le), φ j x = 1) (gc : ℕ → ℝ) (Ω₁ : Finset (Site C.size)) {i : FinerIdx (S := S.seqDom) (Nat.le_of_succ_le hj)} (hiY : i.hat ⊆ Y) :
    cutWeight S.seqDom n mw hmw' hC (fun x => nearWeight Ω₁ (couplingWeight gc φ n) (x.cast (t.label.step σ S.hLR).toDomainSeq.size_eq_N0.symm)) i = fun _ => 0 := funext fun x => by
    unfold cutWeight
    split_ifs with hx
    · obtain ⟨x, rfl⟩ := exists_cast_eq (t.label.step σ S.hLR).toDomainSeq x
      have h1 : (C.pi i.1 ((Nat.lt_succ_iff.1 i.1.2).trans hk.le)).cubeOf x ∈ i.2 :=
        Set.mem_of_eq_of_mem (s := {c | c ∈ i.2}) (cubeOf_stepGrid (t.label.step σ S.hLR).toDomainSeq ((Nat.lt_succ_iff.1 i.1.2).trans hk.le) x).symm (Finset.mem_filter.1 hx).2.2
      have h2 := hXΩ (sites_subset_of_hat hY hiY h1)
      have h3 : couplingWeight gc φ n x = 0 := by
        unfold couplingWeight
        rw [Pi.sub_apply, invCouplingSq_eq, add_sub_cancel_left]
        refine Finset.sum_eq_zero fun j hj => ?_
        rw [hφ (j + 1) (Finset.mem_range.1 hj) (Nat.succ_pos j) x (S.Ω_subset_innerΛ hnest (Finset.mem_range.1 hj) h2), sub_self, mul_zero]
      change nearWeight Ω₁ (couplingWeight gc φ n) ((x.cast (t.label.step σ S.hLR).toDomainSeq.size_eq_N0).cast (t.label.step σ S.hLR).toDomainSeq.size_eq_N0.symm) = 0
      rw [Site.cast_symm_cast]
      unfold nearWeight
      rw [h3, ite_self]
    · rfl

include hnest hXΩ hY in
/-- **The terms of the `𝐑`-part which contribute to `Y`** are the connected sets of the scales `1 ≤ j ≤ n` which are collected after the step `n`. -/
theorem mem_rIdx_inside {ρ : CollectionRadii} (hcol : t.action.IsCollection t.label ρ) {i : FinerIdx (S := (t.label.step σ S.hLR).toDomainSeq.toSeqDom) (Nat.le_of_succ_le hj)} (hi : i.hat ⊆ Y) :
    i ∈ t.action.rIdx t.label (t.label.step σ S.hLR).toDomainSeq (Nat.le_of_succ_le hj) ↔ IsConn i.2 ∧ 1 ≤ (i.1 : ℕ) ∧ n < i.1 + ρ.depth C i.1 := by
  have key : ∀ {x : Site C.size}, x ∈ (C.pi i.1 ((Nat.lt_succ_iff.1 i.1.2).trans hk.le)).unionSites i.2 → x ∈ (t.label.step σ S.hLR).Ω (n + 1) := fun hx =>
    hXΩ (sites_subset_of_hat hY hi (CubeGrid.mem_unionSites.1 hx))
  rw [TermAction.mem_rIdx]
  refine and_congr_right fun h1 => and_congr_right fun h2 => ?_
  refine (and_congr_right fun _ => not_congr (Set.ext_iff.1 (hcol i.1 ((Nat.lt_succ_iff.1 i.1.2).trans hk.le) h2 (Nat.lt_succ_iff.1 i.1.2)) i.2)).trans ?_
  refine ⟨fun h => not_le.1 fun hle => h.2 ⟨hle, ?_⟩, fun h => ⟨fun x hx => S.Ω_subset_innerΛ hnest (Nat.lt_succ_iff.1 i.1.2) (key hx), Label.not_isCollected_of_lt (hj := (Nat.lt_succ_iff.1 i.1.2).trans hk.le) h⟩⟩
  obtain ⟨c, hc⟩ := h1.nonempty
  have hx : (C.pi i.1 ((Nat.lt_succ_iff.1 i.1.2).trans hk.le)).centre c ∈ (C.pi i.1 ((Nat.lt_succ_iff.1 i.1.2).trans hk.le)).unionSites i.2 :=
    CubeGrid.mem_unionSites.2 (Set.mem_of_eq_of_mem (s := {c | c ∈ i.2}) (CubeGrid.cubeOf_centre (g := C.pi i.1 ((Nat.lt_succ_iff.1 i.1.2).trans hk.le)) c) hc)
  exact Finset.not_disjoint_iff.2 ⟨_, C.unionSites_subset_contractTo (ρ.self_le_collectScale C _) (hle.trans hk.le) i.2 hx, t.label.Λ_subset_Ω _ (CubeGrid.shrinkSites_subset _ _ (S.Ω_subset_innerΛ hnest hle (key hx)))⟩

section Rest

variable {S : H.BoundaryChangeStep eM₁ R₂ σ} {c : DensityConstants C G} {Dc : DensityCouplings N C} {Sp : DensitySpaces N C} {R₀ : SeqDom} {P₀ : DerivedConstants S.P.hG R₀.L} {ν : SettingNumbers} {κ mm B₃ εBF cloc ε₁ : ℝ}
  (hst : S.W.IsStepSupport H.cubeTest.hr S.P.hG H.cubeTest.a₀v H.cubeTest.a₁v B₃ εBF cloc (Data.afterStep H.cubeTest.hr n hk S.V S.Vn) ε₁ n ν.mc ν.mw ν.RW S.seqDom.collarDomain)
  (hLR : C.L = R₀.L) (Q : PairSetting S.P.hG S.seqDom) (hQ : Q.HasNumbers P₀ ν κ) (OD : OldTermData S.seqDom n) (hNt : IsLeast {m : ℕ | ((C.L : ℝ) ^ m)⁻¹ ≤ mm} OD.Nt)
  {ρr : RefNumbers} {α₀ α₁ E₀ : ℝ} (𝒞 : StepCouplings ρr (hst.toStepGeometry hLR Q hQ OD hNt) α₀ α₁ E₀)
  {rM : ℝ} {F : WalkNums} {hj : n < S.seqDom.k} {mw : ℕ} {hmw' : mw ≤ (oldSeq S.seqDom n).mM} {hC : RetainedBaseCells (oldSeq S.seqDom n) mw} {a₃ a₅ : ℝ}
  (h : t.IsDensityTerm c Dc Sp) (hL : 15 ≤ C.L) (hRn : 11 ≤ C.R (n + 1)) (hΩ : DistGE (8 * (C.M * C.R (n + 1) * C.L ^ (n + 1))) ((t.label.step σ S.hLR).toDomainSeq.Ω (n + 1)) (t.label.Z n))
  (lam : FinerIdx (S := S.seqDom) (Nat.le_of_succ_le hj) ⊕ {r // r ∈ t.label.relics} → ℝ) (Ωb : ℕ → Finset (Site (SequenceAverages.N0 S.seqDom)))
  {D : StepData S.P.hG S.seqDom H.cubeTest.a₀v H.cubeTest.a₁v B₃ εBF (hst.toStepGeometry hLR Q hQ OD hNt).W} {γ' Bv' κp' c₁₂' C₁₉' αb' C₁₇' : ℝ}
  (O' : StepObjs S.P.hG rM F (S := (hst.toStepGeometry hLR Q hQ OD hNt).S) hj hmw' hC (hst.toStepGeometry hLR Q hQ OD hNt).ΩD
    (hst.toStepGeometry hLR Q hQ OD hNt).Q D.U γ' Bv' κp' c₁₂' C₁₉' a₃ a₅ αb' C₁₇')

/-- **The potentials of the old terms at a domain inside the region** are those of the `𝐑`-terms which are collected after the step, at the pair of the background. -/
theorem densityRest_inside (hnest : t.label.IsNested) {X : Finset (C.pi (n + 1) hk).Idx} (hXΩ : (C.pi (n + 1) hk).unionSites X ⊆ (t.label.step σ S.hLR).Ω (n + 1)) {Y : Finset (scaleGrid S.seqDom n).Idx}
    (hY : coarseSet S.seqDom hj Y ⊆ (X : Finset (stepGrid S.seqDom hj).Idx)) (Fl : ScaleForms N (SequenceAverages.N0 S.seqDom)) (p : t.Pending) (hb : Fin (n + 1) → Form1 N (SequenceAverages.N0 S.seqDom))
    (A : Fd N S.seqDom n) {T' : Finset (FinerIdx (S := S.seqDom) (Nat.le_of_succ_le hj))}
    (hmem : ∀ j : FinerIdx (S := S.seqDom) (Nat.le_of_succ_le hj), j.hat ⊆ Y → (j ∈ T' ↔ IsConn j.2 ∧ 1 ≤ (j.1 : ℕ) ∧ n < j.1 + c.collection.depth C j.1)) {q : Quad (walkSeq S.seqDom n mw hmw' hC) N}
    (hq : q = ⟨D.U, 0, 0, _root_.CoreLean.current (aC (walkSeq S.seqDom n mw hmw' hC)) S.P.hG D.U⟩) {f : FinerIdx (S := S.seqDom) (Nat.le_of_succ_le hj) → Form1 N (SequenceAverages.N0 S.seqDom) → ℂ}
    (hf : f = fun j => pairFn S.P.hG (WilsonLoop.quadPair q) ((t.action.rFam (t.label.step σ S.hLR).toDomainSeq (Nat.le_of_succ_le hj) j).onPairs j.2))
    (hT' : ∀ j ∈ T', Cubes.IsConn j.2 ∧ FormReads j.dom (f j)) :
    S.densityRest hst hLR Q hQ OD hNt 𝒞 h hL hRn hΩ lam Ωb O' Fl p hb Y A = layerPot O' q 𝒞.g A T' f hT' Y := by
  have : Fact (S.seqDom.IsWide (hst.toStepGeometry hLR Q hQ OD hNt).ΩD) := ⟨(hst.toStepGeometry hLR Q hQ OD hNt).isWide⟩
  have hb₂ : ∀ j ∈ TermAction.bdSet t.label (t.label.step σ S.hLR).toDomainSeq (Nat.le_of_succ_le hj),
      ¬ (S.oldBoundaryTerm (hj := hj) S.P.hG h hL hRn hΩ lam Ωb Fl p (RepArgs.ofBackground S.P.hG (PairConcrete.aC S.seqDom) D.U hb) j).idx.hat ⊆ Y := fun j hj' => by
    have h1 : (S.oldBoundaryTerm (hj := hj) S.P.hG h hL hRn hΩ lam Ωb Fl p (RepArgs.ofBackground S.P.hG (PairConcrete.aC S.seqDom) D.U hb) j).idx = t.action.bdIdx t.label (t.label.step σ S.hLR).toDomainSeq (Nat.le_of_succ_le hj) j :=
      (congrArg BoundaryTerm.idx (h.bdTerm_eq (hn1 := hj) (hL := hL) (hR := hRn) (hΩ := hΩ) hj')).trans rfl
    rw [h1]
    exact bdIdx_not_hat hnest hXΩ hY h.relic_cube hj'
  exact restPot_eq O' ((move_bgV S.P.hG (walkSeq S.seqDom n mw hmw' hC) D.U).trans hq.symm) (by rw [hq]) (by rw [hq]; exact quad_J_of_zero (S := walkSeq S.seqDom n mw hmw' hC) _ _) h.rIdx_reads hf hT'
    (fun j hjY => (mem_rIdx_inside hnest hXΩ hY h.collection hjY).trans (hmem j hjY).symm)
    (fun j hjY => cutWeight_eq_zero_inside hnest hXΩ hY (φ := t.action.cutoff) (fun j hj' h1 x hx => (h.cutoff j (hj'.trans hk.le) h1 hj').eq_one x hx) Dc.coupling ((t.label.step σ S.hLR).toDomainSeq.Ω 1) hjY)
    hb₂

end Rest

end HistoryTests.BoundaryChangeStep

end CoreLean.WilsonLoop

end
