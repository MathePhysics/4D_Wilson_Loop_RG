module

public import CoreLean.WilsonLoop.Core.StepBackgroundPair
public import CoreLean.WilsonLoop.Core.StepDensityGaps
public import CoreLean.WilsonLoop.Core.OldTermMembership
public import CoreLean.WilsonLoop.Core.LabelInterior

@[expose] public section

/-!
# The background of a step lies in the domains of the terms

Core, `prop:membership-background`, the clause `def:density`(v) for the new term of a step.

* `StepWorld.mem_regular_derived`: the pairs of the space of the regular terms and of the constructions, on the lattice of the density.
* `isInterior_step`, `isSeparated_step`: the pairs on the subsets of a region `Λ_j` of the new label.
* `mem_regular_derived_fieldStep`: **the background in the spaces of the regular terms of both families**, at every scale.
* `mem_rTerm_fieldStep`: the background in the domains of the `𝐑`-terms.
* `backgroundIn_fieldStep`: **the clause `BackgroundIn`**, from the domains of the `𝐑`-terms, the boundary terms, and the relic terms.
-/

open Set Filter MeasureTheory

open scoped Classical Matrix Matrix.Norms.L2Operator Topology ENNReal NNReal

noncomputable section

namespace CoreLean.WilsonLoop

open RetainedUnit Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge RetainedVariational MultiscaleAverages
  LatticePaths RelativeAverage WalkLocal PairConcrete WalkFamilies WalkBridge RetainedSmallField SequenceOperators BlockFormDirichlet BlockFormDirichlet.LayerBump
open Cubes CubeGrid Blocks
open DensityTerm.ComponentForm HistoryTests CoreTerm

section Gauges

variable {N : ℕ} {G : GaugeGroup N} {S : SeqDom}

/-- The gauges (E2) with larger radii. -/
theorem LayerGauges.mono_radii {Br : ℝ} (hBr : 0 ≤ Br) {j : ℕ} {Ω : ℕ → Set (Tor (ellT S.L S.mT))} {X : Set (Tor (ellT S.L S.mT))} {r r' : ℕ → ℝ} {U : Config N (SequenceAverages.N0 S)}
    (h : LayerGauges S G Br Ω j X r U) (hr : ∀ i ≤ j, r i ≤ r' i) : LayerGauges S G Br Ω j X r' U := by
  have key : ∀ i ≤ j, ∀ B : CoverBox, (B.side : ℝ) * SequenceAverages.a0 S / sp S.L S.k i * Br * r i ≤ B.side * SequenceAverages.a0 S / sp S.L S.k i * Br * r' i := fun i hi B =>
    mul_le_mul_of_nonneg_left (hr i hi) (mul_nonneg (div_nonneg (mul_nonneg (Nat.cast_nonneg _) (SequenceAverages.a0_pos S).le) (Lattices.sp_pos S.Lpos i).le) hBr)
  have hs := fun i => Lattices.sp_pos (k := S.k) S.Lpos i
  exact ⟨fun i hi B hB => (h.box_class i hi B hB).scale (hs i) le_rfl (by rw [div_self (hs i).ne', one_mul]; exact key i hi.le B),
    fun B hB hB' => (h.box_top B hB hB').scale (hs j) le_rfl (by rw [div_self (hs j).ne', one_mul]; exact key j le_rfl B)⟩

end Gauges

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {C : CubeSystem} {Φ : StepFrame C G} {𝒲 : StepWorld Φ} {n : ℕ} {hk : n < C.k}
  {Rf : ∀ j (hj : j ≤ C.k), RTermFamily N (C.pi j hj)} {D : DensityCouplings N C} {t : CoreTerm C G n} {f : t.ComponentForm}
  {T : Φ.c.historyTests.StepIdentitySetting 𝒲.O Φ.c.minimiser Φ.c.hr Φ.c.hG Φ.c.eMc t.label hk}
  {t' : ℝ≥0∞} {Ω : t.label.newRegions hk} {R : Finset (C.s (n + 1) hk).Idx} {Λ : Finset (C.r (n + 1) hk).Idx}

/-- **The pair of a gauge field in the spaces of the regular terms of both families**, on the lattice of the density, from the pair on the lattice of the reference sequence. -/
theorem StepWorld.mem_regular_derived (𝒲 : StepWorld Φ) {j : ℕ} (hj : j ≤ C.k) (h1 : 1 ≤ j) (F : Finset (C.pi j hj).Idx) {V : Config N C.size}
    (hV : currentPair Φ.D₀.toSeqDom Φ.c.hG (C.toTorus ((C.pi j hj).unionSites F)) (V.cast Φ.D₀.size_eq_N0) ∈ pairSpace₂ Φ.Q₀ j (C.toTorus ((C.pi j hj).unionSites F)) Φ.c.ᾱ₀ Φ.c.ᾱ₁)
    (hV' : (currentPair Φ.D₀.toSeqDom Φ.c.hG (C.toTorus ((C.pi j hj).unionSites F)) (V.cast Φ.D₀.size_eq_N0),
      restrictSupport Φ.D₀.toSeqDom (RetainedSmallField.fineSet Φ.D₀.toSeqDom (C.toTorus ((C.pi j hj).unionSites F))) (V.cast Φ.D₀.size_eq_N0)) ∈
        orbitOver Φ.Q₀ Φ.ρ Φ.r₀ Φ.r₁ Φ.cD Φ.roots Φ.roots j Φ.c.ᾱ₀ Φ.c.ᾱ₁ (C.toTorus ((C.pi j hj).unionSites F))) :
    PairOn.ofCurrent (aC Φ.D₀.toSeqDom) Φ.c.hG ((C.pi j hj).unionSites F) V ∈ Φ.Sp.regularPairs Φ.c j hj F ∧
      PairOn.ofCurrent (aC Φ.D₀.toSeqDom) Φ.c.hG ((C.pi j hj).unionSites F) V ∈ Φ.Sp.derived j hj F := by
  rw [← pairOnEquiv_symm_currentPair (D := Φ.D₀) Φ.c.hG (Φ.D₀.ef_preimage_toTorus ((C.pi j hj).unionSites F)) V]
  constructor
  · rw [𝒲.regularPairs_eq j hj h1 F]
    exact (exists_mem_pairSpace_of_upstream G Φ.c.hG G.isClosed_mats 𝒲.connected 𝒲.R₀ 𝒲.P₀ 𝒲.good 𝒲.L_half 𝒲.one_le_hL 𝒲.pairGrid).choose_spec.2 Φ.Pd Φ.D₀ 𝒲.L_eq 𝒲.numbers.P_eq
      (by have := 𝒲.block_le; rwa [← 𝒲.numbers.mc_eq] at this) 𝒲.ᾱ₀_pos.le 𝒲.ᾱ₁_pos (𝒲.pair_le₀.trans (min_le_right _ _)) (𝒲.pair_le₁.trans (min_le_right _ _)) Φ.c.hr 𝒲.pair_exp _ hV
  · obtain ⟨W, hW⟩ := exists_config_of_supported (Φ.D₀.ef_preimage_toTorus ((C.pi j hj).unionSites F))
      (restrictSupport Φ.D₀.toSeqDom (RetainedSmallField.fineSet Φ.D₀.toSeqDom (C.toTorus ((C.pi j hj).unionSites F))) (V.cast Φ.D₀.size_eq_N0))
    refine ⟨W, ?_⟩
    rw [𝒲.classes.derivedOver_eq j hj]
    exact (mem_torusOver_iff rfl (Φ.D₀.ef_preimage_toTorus _) hW).2 hV'

/-- **The pairs on the subsets of a region `Λ_j` of the new label are interior.** -/
theorem isInterior_step (𝒲 : StepWorld Φ) {j : ℕ} (hj : j ≤ n + 1) {A : Finset (Site C.size)} (hA : A ⊆ (stepLabel T Ω R Λ).Λ j) {P : PairData Φ.D₀.toSeqDom N} (hPj : P.j = j)
    (hPΩ : P.Ω = (stepLabel T Ω R Λ).toDomainSeq.toSeqDom.Ω) (hPX : P.X = C.toScales.toTorus A) : P.IsInterior := by
  obtain ⟨j', Ω', X', Ub, J, U⟩ := P
  obtain rfl : j' = j := hPj
  obtain rfl : Ω' = _ := hPΩ
  obtain rfl : X' = _ := hPX
  exact fun x hx z hz => (t.formation.step hk (.ofCascade Ω R Λ) T.hLR).mem_Ω_of_dist_le (fun i hi => 𝒲.R24 i (hi.trans hk)) hj Φ.D₀ (Scales.toTorus_mono hA hx) hz

/-- The blocks are large against the blocking factor, for the separation `27` of the domains of a label. -/
theorem StepWorld.three_mul_L_le (𝒲 : StepWorld Φ) : 3 * (C.L : ℝ) ≤ ((27 * C.L ^ C.eM : ℕ) : ℝ) := by
  have h2 := 𝒲.block_le
  have h3 : 1 ≤ C.L ^ 𝒲.ν.mc := Nat.one_le_pow _ _ C.L_pos
  have h4 := Nat.mul_le_mul_left (2 * (27 + C.L)) h3
  exact_mod_cast (by omega : 3 * C.L ≤ 27 * C.L ^ C.eM)

/-- **The pairs with the domains of the new label are separated.** -/
theorem isSeparated_step (𝒲 : StepWorld Φ) {j : ℕ} (hj : j ≤ n + 1) {P : PairData Φ.D₀.toSeqDom N} (hPj : P.j = j) (hPΩ : P.Ω = (stepLabel T Ω R Λ).toDomainSeq.toSeqDom.Ω) : P.IsSeparated :=
  PairData.IsSeparated.of_seq (S := Φ.D₀.toSeqDom) 𝒲.three_mul_L_le (hj.trans hk) hPj (fun l _ => congrFun hPΩ l) (stepLabel T Ω R Λ).toDomainSeq.toSeqDom.Ω_zero (stepLabel T Ω R Λ).toDomainSeq.toSeqDom.sep

/-- **The background of the step and the trivial configuration lie in the spaces of the regular terms of both families** (`prop:membership-background`) at every scale `1 ≤ j ≤ n + 1`, on the domains in the
region `Λ_j` of the new label. -/
theorem mem_regular_derived_fieldStep (hs : StepFrame.IsSplitSetting Φ.c D f T 𝒲.B t') {hn₀ : n ≤ Φ.D₀.toSeqDom.k} (ht : Φ.IsStepTerm hn₀ Rf D t)
    (hf : f.StateLocal) (hR : R ⊆ t.label.regionInnerCubes Ω) (hW : (stepLabel T Ω R Λ).supportPlus ⊆ (T.W Ω).sites)
    (hε : Φ.c.historyTests.newDataConstant T.ε ≤ Φ.c.cubeTest.a₁v) (hεb : Φ.c.historyTests.newDataConstant T.ε ≤ 𝒲.cb) (h0 : n = 0 → Φ.c.historyTests.newDataConstant T.ε ≤ Φ.δd 0)
    {y : t.stepTermField Φ.c f T Ω R Λ} (hy : HasOldField hs.reference y) {j : ℕ} (h1 : 1 ≤ j) (hj : j ≤ n + 1) (hjk : j ≤ C.k) (F : Finset (C.pi j hjk).Idx)
    (hF : (C.pi j hjk).unionSites F ⊆ (stepLabel T Ω R Λ).Λ j) {V : Config N C.size} (hV : V ∈ ({(fieldStep hs.reference y).background.toConfig, 1} : Set (Config N C.size))) :
    PairOn.ofCurrent (aC Φ.D₀.toSeqDom) Φ.c.hG ((C.pi j hjk).unionSites F) V ∈ Φ.Sp.regularPairs Φ.c j hjk F ∧
      PairOn.ofCurrent (aC Φ.D₀.toSeqDom) Φ.c.hG ((C.pi j hjk).unionSites F) V ∈ Φ.Sp.derived j hjk F := by
  obtain rfl | rfl := hV
  · have hAs : (C.pi j hjk).unionSites F ⊆ (stepLabel T Ω R Λ).support := hF.trans ((stepLabel T Ω R Λ).Λ_subset_support h1 hj)
    have hXs : ∀ x : Site (SequenceAverages.N0 Φ.D₀.toSeqDom), Φ.D₀.toSeqDom.ef x ∈ C.toTorus ((C.pi j hjk).unionSites F) → x ∈ Site.cast (stepLabel T Ω R Λ).toDomainSeq.size_eq_N0 '' ((stepLabel T Ω R Λ).supportPlus : Set (Site C.size)) := fun x hx => by
      have h2 : x ∈ Φ.D₀.toSeqDom.ef ⁻¹' C.toScales.toTorus ((C.pi j hjk).unionSites F) := hx
      rw [Φ.D₀.ef_preimage_toTorus] at h2
      exact Set.image_mono (Finset.coe_subset.2 (hAs.trans (stepLabel T Ω R Λ).support_subset_supportPlus)) h2
    have hr := selfRoot_fieldStep (Λ := Λ) hs ht hf hR hW hε hεb h0 hy hXs
    have hUl := isLayerRegular_fieldStep (Λ := Λ) hs ht hf hR hW hε hεb h0 hy hXs
    have hreg := 𝒲.pn.roots_regular _ hr
    have hb : IsBelow (selfRoot Φ.c.hG Φ.D₀.toSeqDom (n + 1) (stepLabel T Ω R Λ).toDomainSeq.toSeqDom.Ω (C.toTorus ((C.pi j hjk).unionSites F))
        ((fieldStep hs.reference y).background.toConfig.cast Φ.D₀.size_eq_N0)).P j (stepLabel T Ω R Λ).toDomainSeq.toSeqDom.Ω (C.toTorus ((C.pi j hjk).unionSites F)) :=
      ⟨hj, (stepLabel T Ω R Λ).toDomainSeq.toSeqDom.Ω_zero, fun i _ => (stepLabel T Ω R Λ).toDomainSeq.toSeqDom.Ω_succ i, fun _ _ => subset_rfl, subset_rfl⟩
    have hint := isInterior_step (T := T) (R := R) 𝒲 hj hF (P := PairData.restrict (selfRoot Φ.c.hG Φ.D₀.toSeqDom (n + 1) (stepLabel T Ω R Λ).toDomainSeq.toSeqDom.Ω (C.toTorus ((C.pi j hjk).unionSites F))
      ((fieldStep hs.reference y).background.toConfig.cast Φ.D₀.size_eq_N0)).P j (stepLabel T Ω R Λ).toDomainSeq.toSeqDom.Ω (C.toTorus ((C.pi j hjk).unionSites F))) rfl rfl rfl
    have hsep := isSeparated_step (T := T) (R := R) (Λ := Λ) 𝒲 hj (P := PairData.restrict (selfRoot Φ.c.hG Φ.D₀.toSeqDom (n + 1) (stepLabel T Ω R Λ).toDomainSeq.toSeqDom.Ω (C.toTorus ((C.pi j hjk).unionSites F))
      ((fieldStep hs.reference y).background.toConfig.cast Φ.D₀.size_eq_N0)).P j (stepLabel T Ω R Λ).toDomainSeq.toSeqDom.Ω (C.toTorus ((C.pi j hjk).unionSites F))) rfl rfl
    have hrep := 𝒲.pn.roots_rep _ hr h1 hjk hb hint
    have hnum := 𝒲.classes.numbers j hjk
    have hE2 : LayerGauges Φ.D₀.toSeqDom G Φ.Q₀.Br (stepLabel T Ω R Λ).toDomainSeq.toSeqDom.Ω j (C.toTorus ((C.pi j hjk).unionSites F)) (fun _ => Φ.ρ.θ * Φ.r₀)
        ((fieldStep hs.reference y).background.toConfig.cast Φ.D₀.size_eq_N0) := by
      have hg := 𝒲.pn.gauges (stepLabel T Ω R Λ) hj hjk ((C.pi j hjk).unionSites F) (fun _ _ => rfl) hreg.real
        ((isRegularIn_fieldStep (Λ := Λ) hs ht hf hR hW hε hεb h0 hy).mono hj (fun _ _ => subset_rfl) inter_subset_right)
      rw [Finset.inter_eq_left.2 hAs] at hg
      refine hg.mono_radii (zero_le_one.trans 𝒲.Br_eq) fun i hi => mul_le_mul_of_nonneg_left ?_ (by linarith only [𝒲.classes.valid.half_le])
      linarith only [𝒲.classes.third₀ i (hi.trans hjk), 𝒲.classes.valid.ρ₀_nonneg i]
    obtain ⟨F', -, hF'⟩ := exists_joined_of_real (Q := Φ.Q₀) (ρ := Φ.ρ) (r₀ := Φ.r₀) (r₁ := Φ.r₁) (c := Φ.cD) (𝓡 := Φ.roots) 𝒲.classes.complex hnum.valid hnum.scale hnum.torus hr hb hint hsep hreg.real rfl rfl
      (fun μ x => current_mem_lie Φ.c.hG (SequenceAverages.a0 Φ.D₀.toSeqDom) hreg.real μ x) hUl hE2 hrep hnum.α₀_le hnum.α₁_le
    exact 𝒲.mem_regular_derived hjk h1 F ⟨_, _, hrep⟩ (derivedOver_subset_orbitOver ⟨_, F', hF', rfl, fun _ _ => rfl, rfl, _, hrep⟩)
  · have e1 : (1 : Config N C.size).cast Φ.D₀.size_eq_N0 = fun _ _ => 1 := Config.cast_one _
    refine 𝒲.mem_regular_derived hjk h1 F ?_ ?_
    · rw [e1]; exact 𝒲.classes.trivial_rep j hjk _
    · rw [e1]; exact 𝒲.classes.trivial_over j hjk _

/-- **The background of the step lies in the domains of the `𝐑`-terms** which are defined at the pairs of the constructions, on the domains in `Λ_j^{∼-1}` of the new label. -/
theorem mem_rTerm_fieldStep (hs : StepFrame.IsSplitSetting Φ.c D f T 𝒲.B t') {hn₀ : n ≤ Φ.D₀.toSeqDom.k} (ht : Φ.IsStepTerm hn₀ Rf D t)
    (hf : f.StateLocal) (hR : R ⊆ t.label.regionInnerCubes Ω) (hW : (stepLabel T Ω R Λ).supportPlus ⊆ (T.W Ω).sites)
    (hε : Φ.c.historyTests.newDataConstant T.ε ≤ Φ.c.cubeTest.a₁v) (hεb : Φ.c.historyTests.newDataConstant T.ε ≤ 𝒲.cb) (h0 : n = 0 → Φ.c.historyTests.newDataConstant T.ε ≤ Φ.δd 0)
    {y : t.stepTermField Φ.c f T Ω R Λ} (hy : HasOldField hs.reference y) {j : ℕ} (h1 : 1 ≤ j) (hj : j ≤ n + 1) {hjk : j ≤ C.k} {Ro : RTermFamily N (C.pi j hjk)}
    (hd : Ro.IsDefinedOnDeep Φ.D₀ Φ.Q₀ Φ.ρ Φ.roots) (hw : Ro.width ≤ 3) {X : Finset (C.pi j hjk).Idx} (hX : IsConn X) (hXΛ : (C.pi j hjk).unionSites X ⊆ (stepLabel T Ω R Λ).innerΛ j hjk) :
    PairOn.ofCurrent (aC Φ.D₀.toSeqDom) Φ.c.hG (Ro.sites X) (fieldStep hs.reference y).background.toConfig ∈ Ro.domain X := by
  have hAΛ := (stepLabel T Ω R Λ).unionSites_enlargeIter_subset_Λ hjk (𝒲.R24 _ hjk) hXΛ hw
  have h2 := (strict_fieldStep_below (Λ := Λ) hs ht hf hR hW hε hεb h0 hy hj (Ro.sites X)).1
  rw [Finset.inter_eq_left.2 (hAΛ.trans ((stepLabel T Ω R Λ).Λ_subset_support h1 hj))] at h2
  have h3 := hd X hX _ _ h2 (isInterior_step (T := T) (R := R) 𝒲 hj hAΛ rfl rfl rfl) (isSeparated_step (T := T) (R := R) (Λ := Λ) 𝒲 hj rfl rfl) rfl rfl
  exact Set.mem_of_eq_of_mem (pairOnEquiv_symm_currentPair (D := Φ.D₀) Φ.c.hG (Φ.D₀.ef_preimage_toTorus _) _).symm h3

/-- **The background of the step lies in the domains of the terms of the new action** (`def:density`(v), `prop:membership-background`): in the spaces of the regular terms and in the domains of the `𝐑`-terms at
every scale; the domains of the boundary terms and of the relic terms are the hypotheses `hbd`, `hrel` (`CoreTerm.IsDefinedOnMoves.background_mem`). -/
theorem backgroundIn_fieldStep (hs : StepFrame.IsSplitSetting Φ.c D f T 𝒲.B t') {hn₀ : n ≤ Φ.D₀.toSeqDom.k} (ht : Φ.IsStepTerm hn₀ Rf D t)
    (hf : f.StateLocal) (hR : R ⊆ t.label.regionInnerCubes Ω) (hW : (stepLabel T Ω R Λ).supportPlus ⊆ (T.W Ω).sites)
    (hε : Φ.c.historyTests.newDataConstant T.ε ≤ Φ.c.cubeTest.a₁v) (hεb : Φ.c.historyTests.newDataConstant T.ε ≤ 𝒲.cb) (h0 : n = 0 → Φ.c.historyTests.newDataConstant T.ε ≤ Φ.δd 0)
    {y : t.stepTermField Φ.c f T Ω R Λ} (hy : HasOldField hs.reference y) {A : TermAction N C t.Pending}
    (hAd : ∀ j : Fin (n + 1), (A.R (j + 1) ((stepLabel T Ω R Λ).succ_le_k j)).IsDefinedOnDeep Φ.D₀ Φ.Q₀ Φ.ρ Φ.roots)
    (hAw : ∀ j : Fin (n + 1), (A.R (j + 1) ((stepLabel T Ω R Λ).succ_le_k j)).width ≤ 3)
    (hAt : ∀ j : Fin (n + 1), ∀ X ∈ Cubes.domains (C.pi (j + 1) ((stepLabel T Ω R Λ).succ_le_k j)).num, PairOn.trivial ∈ (A.R (j + 1) ((stepLabel T Ω R Λ).succ_le_k j)).domain X)
    {F : ScaleForms N C.size} {p : t.Pending} {h : ScaleForms N C.size}
    (hbd : ∀ j : Fin (n + 1), ∀ X ∈ (stepLabel T Ω R Λ).boundaryDomains j, (PairOn.ofCurrent (aC Φ.D₀.toSeqDom) Φ.c.hG _ (fieldStep hs.reference y).background.toConfig, 1, fun i : Fin _ => h (i + 1)) ∈
      (A.B (j + 1) ((stepLabel T Ω R Λ).succ_le_k j)).domain X F p)
    (hrel : ∀ r (hr : r ∈ (stepLabel T Ω R Λ).relics), (PairOn.ofCurrent (aC Φ.D₀.toSeqDom) Φ.c.hG _ (fieldStep hs.reference y).background.toConfig, 1, fun i : Fin _ => h (i + 1)) ∈
      (A.relic r ((stepLabel T Ω R Λ).relic_scale_le_k hr)).term.domain {(A.relic r ((stepLabel T Ω R Λ).relic_scale_le_k hr)).cube} F p) :
    A.BackgroundIn (stepLabel T Ω R Λ) (C.spacing 0) Φ.c.hG (Φ.Sp.regularPairs Φ.c) Φ.Sp.derived (fieldStep hs.reference y).background.toConfig F p h := by
  rw [show ((C.spacing 0 : ℝ) : ℂ) = aC Φ.D₀.toSeqDom from (congrArg _ Φ.D₀.a0_toSeqDom).symm]
  refine ⟨fun j X _ hXΛ V hV => mem_regular_derived_fieldStep hs ht hf hR hW hε hεb h0 hy (Nat.succ_pos _) (Nat.succ_le_succ (Nat.lt_succ_iff.1 j.2)) _ X hXΛ hV, fun j X hX V hV => ?_, hbd, hrel⟩
  obtain ⟨hXd, hXΛ, -⟩ := Finset.mem_filter.1 hX
  obtain rfl | rfl := hV
  · exact mem_rTerm_fieldStep hs ht hf hR hW hε hεb h0 hy (Nat.succ_pos _) (Nat.succ_le_succ (Nat.lt_succ_iff.1 j.2)) (hAd j) (hAw j) (Cubes.mem_domains.1 hXd) hXΛ
  · rw [PairOn.ofCurrent_one]
    exact hAt j X hXd

end CoreLean.WilsonLoop

end
