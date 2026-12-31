module

public import CoreLean.WilsonLoop.Core.RegionPolymers
public import CoreLean.WilsonLoop.Core.StepFrameSeq
public import CoreLean.WilsonLoop.Core.StepTorusRTerms
public import CoreLean.WilsonLoop.Core.StepBoundaryBound
public import CoreLean.WilsonLoop.Core.StepFluctBound
public import CoreLean.WilsonLoop.Core.StepLayerBackground
public import CoreLean.WilsonLoop.Core.StepCollected
public import CoreLean.WilsonLoop.Core.CollectedStep
public import CoreLean.WilsonLoop.Core.OpenStepClass
public import CoreLean.WilsonLoop.Core.SmallMinimiserRoots
public import CoreLean.WilsonLoop.Core.TermsOnLink
public import CoreLean.CoverInfinite
public import CoreLean.PolarisationChart

@[expose] public section

/-!
# The parts of the proof of `thm:step-density`

Core (`BALABAN_CORE.tex`), the proof of `thm:step-density`: each theorem of this file is one part of the proof, in the form in which `step_density` uses it.
-/

open Set Filter MeasureTheory

open scoped Classical Matrix Matrix.Norms.L2Operator Topology ENNReal NNReal

noncomputable section

namespace CoreLean.WilsonLoop

open RetainedUnit Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge RetainedVariational MultiscaleAverages
  LatticePaths RelativeAverage WalkLocal PairConcrete WalkFamilies WalkBridge RetainedSmallField SequenceOperators BlockFormDirichlet BlockFormDirichlet.LayerBump
open Cubes CubeGrid Blocks
open DensityTerm.ComponentForm HistoryTests CoreTerm

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {C : CubeSystem} {Φ : StepFrame C G}

omit [NeZero N] in
/-- The weight of the initial density is integrable. -/
theorem integrable_initialWeight (g₀ : ℝ) : Integrable (Density.initialWeight (C := C) (G := G) g₀) (haarField G (C.cellNum 0)) := by
  have hc : Continuous (Density.initialWeight (C := C) (G := G) g₀) :=
    Complex.continuous_exp.comp ((continuous_weightedAction _).neg.comp (GField.continuous_toConfig.comp (GField.continuous_cast _)))
  obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
  exact Integrable.of_bound (Density.measurable_initialWeight g₀).aestronglyMeasurable B (ae_of_all _ fun V => hB V (Set.mem_univ V))

/-- **The initial density** lies in the class. -/
theorem isStepDensity_initial (Φ : StepFrame C G) (Rf : ∀ j (hj : j ≤ C.k), RTermFamily N (C.pi j hj)) : Φ.IsStepDensity Rf (Density.initial (C := C) (G := G) Φ.s.g) where
  le_k := Nat.zero_le _
  isDensity := Density.isDensity_initial _ _ _
  coupling_eq _ _ := rfl
  coefficient _ hj h1 := absurd (h1.trans hj) (by norm_num)
  coefficientC _ hj h1 := absurd (h1.trans hj) (by norm_num)
  rTerms_eq _ _ _ h1 h0 := absurd (h1.trans h0) (by norm_num)
  rFamilies _ _ h1 h0 := absurd (h1.trans h0) (by norm_num)
  second _ _ h1 h0 := absurd (h1.trans h0) (by norm_num)
  second_sum _ _ h0 := absurd h0 (by norm_num)
  stateLocal _ := ⟨_, Density.stateLocal_initialTerm _⟩
  integrable _ := integrable_initialWeight _
  weight_one _ := rfl
  countable := Density.hasCountableBoundaryTerms_initial _
  confined _ := ⟨fun _ h0 h1 => absurd (h1.trans h0) (by norm_num), fun _ hr => absurd hr (Finset.notMem_empty _)⟩
  nested _ _ hj := absurd hj (Nat.not_lt_zero _)
  axial _ hn := absurd hn (by norm_num)
  regularLayers _ h1 := absurd h1 (by norm_num)
  fluct_mem _ _ _ := Set.mem_univ _
  rTerms_defined _ i h1 := absurd (h1.trans (Nat.lt_succ_iff.1 i.1.2)) (by norm_num)
  defined _ i hi := by
    exfalso
    rcases Finset.mem_disjSum.1 hi with ⟨⟨j, X⟩, h1, -⟩ | ⟨r, -, -⟩
    · obtain ⟨-, h2⟩ := Finset.mem_sigma.1 h1
      obtain rfl : j = 0 := Fin.ext (Nat.lt_one_iff.1 j.2)
      exact Finset.notMem_empty _ h2
    · exact Finset.notMem_empty _ r.2
  evalFamilies _ _ _ _ _ _ _ _ r := absurd r.2 (Finset.notMem_empty _)

variable {𝒲 : StepWorld Φ} {n : ℕ} {hk : n < C.k} {Rf : ∀ j (hj : j ≤ C.k), RTermFamily N (C.pi j hj)}

/-- **The step on the torus exists** for a density of the class, over the reference sequence of the step. -/
theorem StepWorld.exists_torusStep (𝒲 : StepWorld Φ) (hk : n < C.k) (hD : Φ.D₀ = .torus C.toScales C.eM C.eM_le_mT Φ.R₁ (n + 1) hk) {ϱ : Density C G n} (h : Φ.IsStepDensity Rf ϱ) :
    ∃ _ : n + 1 ≤ Φ.D₀.toSeqDom.k, Nonempty (TorusStep 𝒲 hk Rf ϱ.couplings) :=
  ⟨hk, 𝒲.exists_torusStep_of hk hD h⟩

omit [NeZero N] [CompactSpace G.carrier] in
/-- The collected boundary terms of a family of real terms, which are defined at the trivial pair, are real there. -/
theorem RTermFamily.collectedBoundaryInto_im {j : ℕ} {hj : j ≤ C.k} {R : RTermFamily N (C.pi j hj)} (hR : R.IsRealOnReal G) (h1 : ∀ X ∈ Cubes.domains (C.pi j hj).num, PairOn.trivial ∈ R.domain X)
    {n' : ℕ} (ℓ : Label C n') {m d : ℕ} (h : j + d = m) (hm : m ≤ C.k) (Xh : Finset (C.pi m hm).Idx) (a : ℂ) (hG : G.LieInput) :
    (R.collectedBoundaryInto ℓ h hm Xh (PairOn.ofCurrent a hG _ 1)).im = 0 := by
  subst h
  rw [PairOn.ofCurrent_one]
  show ((ℓ.collectedWeight (j + d) hm Xh : ℂ) * ∑ X ∈ (CubeSystem.collectedFrom C j d hm Xh).filter fun X ↦ (C.pi j hj).unionSites X ⊆ ℓ.innerΛ j hj, R.valueOn X PairOn.trivial).im = 0
  rw [Complex.im_ofReal_mul, Complex.im_sum, Finset.sum_eq_zero fun X hX => ?_, mul_zero]
  by_cases hs : R.sites X ⊆ (C.pi (j + d) hm).unionSites Xh
  · rw [R.valueOn_eq hs]
    exact hR X _ (h1 X (Cubes.mem_domains.2 (CubeSystem.mem_collectedFrom.1 (Finset.mem_filter.1 hX).1).1)) PairOn.trivial_isReal
  · rw [RTermFamily.valueOn, dite_eq_right hs, Complex.zero_im]

/-- **A family of old terms with real sums has a real reference coefficient**: the coefficient of the family on the torus itself (Core, `def:polarisation`(iii)). -/
theorem StepWorld.exists_refCoefficient (𝒲 : StepWorld Φ) {j : ℕ} (h1 : 1 ≤ j) (hj : j ≤ Φ.D₀.toSeqDom.k) {E₀ : ℝ} (hE₀ : 0 < E₀) (F : OldFamily Φ.Q₀ j Φ.c.ᾱ₀ Φ.c.ᾱ₁ E₀ Φ.c.κ)
    (hreal : RealSums Φ.c.hG Φ.D₀.toSeqDom Φ.Q₀.P.aV0 j hj F.E) :
    ∃ (β : ℝ) (ch : ZoneChart Φ.D₀.toSeqDom Φ.Q₀ univ j hj), Cover.IsRefCoefficient Φ.ref.a₆ Φ.ref.C₂₀ Φ.ref.δ₆ Φ.ref.Ct Φ.ref.Cs Φ.D₀.toSeqDom Φ.Q₀ hj ch F (β / N) Φ.ℓr := by
  have hsimple := 𝒲.simple
  have hα₀ := 𝒲.ᾱ₀_pos
  have hα₁ := 𝒲.ᾱ₁_pos
  have ha := 𝒲.ᾱ_le_beta
  have hκ : 2 ^ 9 * (6 * Real.log 2 + 1) + 2 ≤ Φ.c.κ := by
    have h1 := 𝒲.classes.rate
    have h2 := Real.log_pos one_lt_two
    have h3 := 𝒲.κ_nonneg
    linarith only [h1, h2, h3]
  have hs := 𝒲.numbers.P_eq
  have hL : Φ.D₀.toSeqDom.L = 𝒲.R₀.L := 𝒲.L_eq
  have h2 : Φ.Q₀.P.ϱ ≤ Φ.Q₀.layer.ϱb := by
    rw [hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, 𝒲.numbers.layer_eq]
    exact 𝒲.ϱ_le
  have h3 : 2 * (27 + Φ.D₀.toSeqDom.L) * Φ.D₀.toSeqDom.L ^ Φ.Q₀.mc ≤ Φ.D₀.toSeqDom.L ^ Φ.D₀.toSeqDom.mM := by
    rw [𝒲.numbers.mc_eq]
    exact 𝒲.block_le
  have h4 : Φ.Q₀.βd ≤ Φ.Q₀.P.βb := by
    rw [hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2, 𝒲.numbers.βd_eq]
    exact 𝒲.βd_le
  obtain ⟨ch⟩ := zone_chart_univ Φ.c.hG G.isClosed_mats 𝒲.R₀ 𝒲.P₀ 𝒲.good Φ.D₀.toSeqDom Φ.Q₀ hL hs h2 h3 h1 hj
  obtain ⟨a₆, C₂₀, δ, Ct, Cs, -, -, -, -, -, hpol, -⟩ := Cover.infinite_volume_coefficient G Φ.c.hG G.isClosed_mats 𝒲.connected 𝒲.R₀ 𝒲.P₀ 𝒲.good (hsimple.simpleLie Φ.c.hG)
  have hbeta := (beta_real_old G Φ.c.hG G.isClosed_mats 𝒲.connected (hsimple.simpleLie Φ.c.hG) 𝒲.R₀ 𝒲.P₀ 𝒲.good).choose_spec.2
  obtain ⟨P, hP, huniq, -, hsymm, -⟩ := hpol Φ.D₀.toSeqDom Φ.Q₀ hL hs h2 h3 h4 h1 hj ch hα₀ hα₁ hE₀ hκ F
  have him := (hbeta Φ.D₀.toSeqDom Φ.Q₀ hL hs h2 h3 h4 h1 hj ch hα₀ hα₁ ha.1 ha.2 F hreal P hP hsymm).2
  refine ⟨N * (Cover.polBeta Φ.D₀.toSeqDom Φ.Q₀ hj P).re, ch, 𝒲.ℓr_le, fun P' hP' => ?_⟩
  rw [huniq P' hP', mul_div_cancel_left₀ _ (Nat.cast_ne_zero.2 (NeZero.ne N)), Complex.ext (Complex.ofReal_re _) ((Complex.ofReal_im _).trans him.symm), sub_self, norm_zero]
  have h9 := polC9_nonneg (a₆ := Φ.ref.a₆) (C₂₀ := Φ.ref.C₂₀) (δ := Φ.ref.δ₆) (α₀ := Φ.c.ᾱ₀) (α₁ := Φ.c.ᾱ₁) (M := (Φ.D₀.toSeqDom.L : ℝ) ^ Φ.D₀.toSeqDom.mM) 𝒲.Ct_nonneg hE₀.le
  have hCs := 𝒲.Cs_nonneg
  positivity

/-- **The sums of a family on the torus are real** if its terms are real at the pairs of the minimal configurations for small data. -/
theorem StepWorld.realSums_regularTermFamily (𝒲 : StepWorld Φ) {a : ℝ} {j : ℕ} (hj : j + 1 ≤ C.k) {E : (j : ℕ) → (hj : j ≤ C.k) → RegularFamily N (C.pi j hj) (C.cells j hj)} {ε : ℝ} (hε : 0 < ε)
    (h : ∀ W, SmallMin Φ.c.hG Φ.D₀.toSeqDom a (j + 1) hj ε W → ∀ F, IsLocDomain Φ.D₀.toSeqDom (j + 1) (C.toTorus ((C.pi (j + 1) hj).unionSites F)) → ∀ c,
      let q := (pairOnEquiv (Φ.D₀.ef_preimage_toTorus ((C.pi (j + 1) hj).unionSites F))).symm (currentPair Φ.D₀.toSeqDom Φ.c.hG (C.toTorus ((C.pi (j + 1) hj).unionSites F)) W)
      q.IsReal G → (E (j + 1) hj F q c).im = 0) :
    RealSums Φ.c.hG Φ.D₀.toSeqDom a (j + 1) hj (regularTermFamily Φ.D₀ E (j + 1)) := by
  refine realSums_of_real hε fun W hW Z hZ z hz => ?_
  obtain ⟨F, hF, rfl, c, -, rfl⟩ := exists_domain_point hj hZ hz
  rw [regularTermFamily_apply Φ.D₀ hj E hF rfl (Φ.D₀.ef_preimage_toTorus _) _ c rfl]
  refine h W hW F hZ c ?_
  obtain ⟨B, -, -, hB⟩ := hW
  have hWG : LatticeKappa.IsGField G W := hB.1.1
  have hV : (W.cast Φ.D₀.size_eq_N0.symm).cast Φ.D₀.size_eq_N0 = W := (Config.cast_cast _ _ W).trans (Config.cast_rfl W)
  have hVG : LatticeKappa.IsGField G (W.cast Φ.D₀.size_eq_N0.symm) := fun μ x => (Config.cast_apply_eq _ W μ x).symm ▸ hWG μ _
  have h1 := pairOnEquiv_symm_currentPair (D := Φ.D₀) Φ.c.hG (Φ.D₀.ef_preimage_toTorus ((C.pi (j + 1) hj).unionSites F)) (W.cast Φ.D₀.size_eq_N0.symm)
  rw [hV] at h1
  exact h1.symm ▸ PairOn.isReal_ofCurrent Φ.c.hG (Complex.ofReal_im _) hVG

namespace TorusStep

variable {Dc : DensityCouplings N C} (𝒯 : TorusStep 𝒲 hk Rf Dc)

/-- The new regular terms are real at the real pairs. -/
theorem E_im {X : Finset (C.pi (n + 1) hk).Idx} {q : PairOn N ((C.pi (n + 1) hk).unionSites X)} (h : q.IsReal G) (z : (C.cells (n + 1) hk).Idx) : (𝒯.E X q z).im = 0 :=
  (congrArg Complex.im (RegularFamily.realPart_of_isReal _ h z)).trans (Complex.ofReal_im _)

/-- The gain is real at the real pairs. -/
theorem Eg_im {X : Finset (C.pi (n + 1) hk).Idx} {q : PairOn N ((C.pi (n + 1) hk).unionSites X)} (h : q.IsReal G) (z : (C.cells (n + 1) hk).Idx) : (𝒯.Eg X q z).im = 0 :=
  (congrArg Complex.im (RegularFamily.realPart_of_isReal _ h z)).trans (Complex.ofReal_im _)

/-- The new `𝐑`-terms are real at the real pairs. -/
theorem Rn_im {X : Finset (C.pi (n + 1) hk).Idx} {q : PairOn N (𝒯.Rn.sites X)} (h : q.IsReal G) : (𝒯.Rn X q).im = 0 :=
  (congrArg Complex.im (RTermFamily.realPart_of_isReal (RTermFamily.ofRead (C.r (n + 1) hk) G 0 (FluctStepRead.createdDat 𝒯.X₁ hk (FluctStep.createdInput 𝒯.old 𝒯.source 𝒯.nums)
      Φ.Q₀.one_le_Br (Φ.c.fR / 2 * Φ.c.α₀ (n + 1)) (Φ.c.fR / 2 * Φ.c.α₁ (n + 1)))
    (FluctStepRead.createdVal 𝒯.X₁ (𝒲.pot hk) hk (FluctStep.createdInput 𝒯.old 𝒯.source 𝒯.nums))) h)).trans (Complex.ofReal_im _)

/-- The new regular terms are regular, with the higher rate. -/
theorem E_isRegular : 𝒯.E.IsRegular G (Φ.Sp.regularPairs Φ.c (n + 1) hk) Φ.c.E₀ (23 / 20 * Φ.c.κ) :=
  (regularFamilyOf_isRegular (D := Φ.D₀) (hk := hk) 𝒯.terms₀ fun F q hq => 𝒲.classes.regular_mem _ _ F q hq).realPart fun X q hq => 𝒲.classes.regular_conj _ _ X q hq

/-- The sums of the new regular terms are covariant. -/
theorem E_sumCovariant : 𝒯.E.SumCovariant Φ.c.hG hk Φ.c.a₀v (Φ.Sp.regularPairs Φ.c (n + 1) hk) :=
  ((regularFamilyOf_sumCovariant (D := Φ.D₀) (hk := hk) (𝔇 := fun X => pairSpace₂ Φ.Q₀ (n + 1) X Φ.c.ᾱ₀ Φ.c.ᾱ₁) 𝒯.terms₀.sum_covariant (fun F q hq => 𝒲.classes.regular_mem _ _ F q hq)
    fun q => Set.mem_of_eq_of_mem (pairOn_empty_eq Φ hk q _) (𝒲.classes.trivial_rep (n + 1) hk _)).realPart).change_const
    (𝒲.smallMinimal_change (Nat.le_add_left 1 n) hk Φ.c.minimiser.a₀v_pos 𝒲.aV0_pos)

/-- The new regular terms are read at the interior bonds and are invariant. -/
theorem E_readsInner : 𝒯.E.ReadsInner G (Φ.Sp.regularPairs Φ.c (n + 1) hk) := by
  refine RegularFamily.ReadsInner.realPart (fun F hF z hz q hq w hw q' hq' he => ?_) fun X q hq => 𝒲.classes.regular_conj _ _ X q hq
  have h1 := 𝒲.classes.regular_mem _ _ F q hq
  have h2 : gaugePair Φ.D₀.toSeqDom (fun x => w (x.cast Φ.D₀.size_eq_N0.symm)) (pairOnEquiv (Φ.D₀.ef_preimage_toTorus ((C.pi (n + 1) hk).unionSites F)) q) ∈
      pairSpace₂ Φ.Q₀ (n + 1) (C.toTorus ((C.pi (n + 1) hk).unionSites F)) Φ.c.ᾱ₀ Φ.c.ᾱ₁ := by
    obtain ⟨U, A', h3⟩ := h1
    obtain ⟨A'', h4⟩ := 𝒲.classes.repGauge (n + 1) hk _ _ U A' h3 (fun x => w (x.cast Φ.D₀.size_eq_N0.symm)) fun x => hw _
    exact ⟨_, A'', h4⟩
  have e1 := pairOnEquiv_gauge (Φ.D₀.ef_preimage_toTorus ((C.pi (n + 1) hk).unionSites F)) w q
  have h5 := pairOnEquiv_eqInner (Φ.D₀.ef_preimage_toTorus ((C.pi (n + 1) hk).unionSites F)) he
  rw [e1] at h5
  have hl := isLocDomain_toTorus Φ.D₀ hk hF
  have hz' := emb_mem_TL_inter Φ.D₀ hk hz
  exact (𝒯.terms₀.interior_local _ hl _ hz' _ (𝒲.classes.regular_mem _ _ F q' hq') _ h2 h5.1 h5.2).trans (𝒯.terms₀.gauge_inv _ hl _ hz' _ h1 _ fun x => hw _)

section Second

variable (hRf : ∀ j (hj : j ≤ C.k), 1 ≤ j → j ≤ n → Φ.IsRFamily hj (Rf j hj))

/-- The values of the gain on the open class. -/
theorem gain_eq (F : Finset (C.pi (n + 1) hk).Idx) (hF : F ∈ Cubes.domains (C.pi (n + 1) hk).num) {q : PairOn N ((C.pi (n + 1) hk).unionSites F)}
    (hq : q ∈ overPairs (torusOver Φ.D₀ hk (Φ.openOver Rf (n + 1))) F) (z : (C.cells (n + 1) hk).Idx) :
    regularFamilyOf Φ.D₀ hk (gain (𝒢 := 𝒯.geo) 𝒯.X₀ 𝒯.X₁ (𝒲.pot hk) Φ.Q₀.Br 𝒲.Br_eq) F q z = regularFamilyOf Φ.D₀ hk 𝒯.Tg.E F q z :=
  hq.elim fun _ hU => (𝒯.Tg_eq _ (isLocDomain_toTorus Φ.D₀ hk hF) (toTorus_nonempty hk hF) _ _ hU _).symm

include hRf in
/-- **The gain is regular along the open class.** -/
theorem Eg_isRegularAlong : 𝒯.Eg.IsRegularAlong G (torusOver Φ.D₀ hk (Φ.openOver Rf (n + 1))) (Φ.c.Ec (n + 1) / 2) (23 / 20 * Φ.c.κ) :=
  ((regularFamilyOf_isRegularAlong (D := Φ.D₀) (hk := hk) 𝒯.Tg).congr fun F hF _ hq z => 𝒯.gain_eq F hF hq z).realPart
    (𝒲.classes.torusOver_conj hk fun j hj h1 h2 => hRf j hj h1 (Nat.lt_succ_iff.1 h2))

include hRf in
/-- **The terms of the second family are regular along the open class**, with the higher rate. -/
theorem Ec_isRegularAlong : 𝒯.Ec.IsRegularAlong G (torusOver Φ.D₀ hk (Φ.openOver Rf (n + 1))) (Φ.c.Ec (n + 1)) (23 / 20 * Φ.c.κ) := by
  have hr : ∀ {j m : ℕ} (hj : j ≤ C.k) (hm : m ≤ C.k) (_ : j + Φ.c.collection.depth C j = m), 1 ≤ j → (C.r j hj).side ∣ (C.pi m hm).side := by
    rintro j _ hj hm rfl h1
    exact 𝒲.classes.r_dvd j hj hm h1
  have h1 := RegularFamily.IsRegularAlong.sum (G := G) (𝔒 := torusOver Φ.D₀ hk (Φ.openOver Rf (n + 1))) (κ := 23 / 20 * Φ.c.κ)
    (E := fun j : Fin n => if h : (j + 1 : ℕ) + Φ.c.collection.depth C (j + 1) = n + 1 then (Rf (j + 1) (j.2.trans hk)).collectedInto h hk else ⟨fun _ _ _ => 0⟩)
    (e := fun j : Fin n => if (j + 1 : ℕ) + Φ.c.collection.depth C (j + 1) = n + 1 then collectedConst C Φ.c.κ (Φ.c.collection.depth C) Φ.c.ϱ (j + 1) else 0) fun j => by
      split_ifs with h
      · have h1 : 1 ≤ (j + 1 : ℕ) := Nat.le_add_left 1 j
        have hR := hRf (j + 1) (j.2.trans hk) h1 j.2
        exact hR.bounded.collectedInto_isRegularAlong 𝒲.classes.le_L (𝒲.classes.ϱ_nonneg _) 𝒲.classes.rate (𝒲.classes.two_le_depth _ h1 (h.le.trans hk)) h hk
          (hr _ hk h h1) fun F => StepFrame.overPairs_subset_fullPairs (j.2.trans hk) hk h1 h F
      · exact RegularFamily.isRegularAlong_zero _ _
  refine ((𝒯.Eg_isRegularAlong hRf).add h1).weaken ?_ (𝒲.Ec_nonneg _ hk) le_rfl
  have h2 := 𝒲.classes.collected_le n hk
  linarith only [h2]

include hRf in
/-- The sums of the second family are covariant if those of the collected terms are. -/
theorem Ec_sumCovariant (hcol : Φ.CollectedCovariant hk Rf) : 𝒯.Ec.SumCovariant Φ.c.hG hk Φ.c.a₀v (overPairs (torusOver Φ.D₀ hk (Φ.openOver Rf (n + 1)))) := by
  have h1 := regularFamilyOf_sumCovariant (D := Φ.D₀) (hk := hk) (𝔇 := pairsOver (Φ.openOver Rf (n + 1))) 𝒯.Tg.sum_covariant
    (𝔘 := overPairs (torusOver Φ.D₀ hk (Φ.openOver Rf (n + 1)))) (fun F q hq => mem_overPairs_torusOver hq)
    (𝒲.classes.empty_mem hk fun j hj h1 h2 => hRf j hj h1 (Nat.lt_succ_iff.1 h2))
  refine RegularFamily.SumCovariant.add ((h1.congr fun F hF _ hq z => 𝒯.gain_eq F hF hq z).realPart.change_const
    (𝒲.smallMinimal_change (Nat.le_add_left 1 n) hk Φ.c.minimiser.a₀v_pos 𝒲.aV0_pos)) (RegularFamily.sumCovariant_sum fun j => ?_)
  split_ifs with h
  · exact (hcol (j + 1) (j.2.trans hk) h (Nat.le_add_left 1 j)).mono fun F => StepFrame.overPairs_subset_fullPairs (j.2.trans hk) hk (Nat.le_add_left 1 j) h F
  · exact RegularFamily.sumCovariant_zero _ _ _ _

include hRf in
/-- The second family is real at the real pairs. -/
theorem Ec_isRealOnReal : 𝒯.Ec.IsRealOnReal G (overPairs (torusOver Φ.D₀ hk (Φ.openOver Rf (n + 1)))) := fun X z q hq hr => by
  show (𝒯.Eg X q z + (RegularFamily.sum _) X q z).im = 0
  rw [Complex.add_im, 𝒯.Eg_im hr z, zero_add]
  simp only [RegularFamily.sum]
  rw [Complex.im_sum]
  refine Finset.sum_eq_zero fun j _ => ?_
  split_ifs with h
  · exact RTermFamily.collectedInto_im (hRf (j + 1) (j.2.trans hk) (Nat.le_add_left 1 j) j.2).real h hk X
      (StepFrame.overPairs_subset_fullPairs (j.2.trans hk) hk (Nat.le_add_left 1 j) h X hq) hr z
  · rfl

include hRf in
/-- **The sum of the new terms and of the gain** has the properties which a boundary term reads, at the pairs of the spaces of the regular terms which lie in the open class with a
neighbourhood. -/
theorem E_add_Eg_isReadRegular : (𝒯.E + 𝒯.Eg).IsReadRegular G (fun X => Φ.Sp.regularPairs Φ.c
    (n + 1) hk X ∩ innerPairs G (torusOver Φ.D₀ hk (Φ.openOver Rf (n + 1))) X)
    (Φ.c.E₀ + Φ.c.Ec (n + 1) / 2) (23 / 20 * Φ.c.κ) :=
  (𝒯.E_isRegular.isReadRegular 𝒯.E_readsInner).add ((𝒯.Eg_isRegularAlong hRf).isReadRegular fun F _ _ hq _ hw =>
    𝒲.classes.overPairs_gauge hk (fun j hj h1 h2 => hRf j hj h1 (Nat.lt_succ_iff.1 h2)) F hq hw)

end Second

/-- The new regular terms have a reference coefficient. -/
theorem exists_coefficient {E Ec : (hj : n + 1 ≤ C.k) → RegularFamily N (C.pi (n + 1) hj) (C.cells (n + 1) hj)} (hE : E hk = 𝒯.E) (hk₀ : n + 1 ≤ Φ.D₀.toSeqDom.k) :
    ∃ β, Φ.IsCoefficient (Dc.extend n 0 0 E Ec).E Φ.c.E₀ β (n + 1) hk₀ := by
  have e : (Dc.extend n 0 0 E Ec).E (n + 1) hk = 𝒯.E := (DensityCouplings.extend_E_self Dc 0 0 E Ec hk).trans hE
  have hsp : Φ.Sp.regularPairs Φ.c (n + 1) hk = fun F => pairSpace Φ.Pd (n + 1) ((C.pi (n + 1) hk).unionSites F) Φ.c.ᾱ₀ Φ.c.ᾱ₁ Φ.c.ᾱ₀ :=
    funext fun F => 𝒲.regularPairs_eq (n + 1) hk (Nat.le_add_left 1 n) F
  have h1 : ((Dc.extend n 0 0 E Ec).E (n + 1) hk).IsRegular G (fun F => pairSpace Φ.Pd (n + 1) ((C.pi (n + 1) hk).unionSites F) Φ.c.ᾱ₀ Φ.c.ᾱ₁ Φ.c.ᾱ₀) Φ.c.E₀ Φ.c.κ := by
    rw [e, ← hsp]
    exact 𝒯.E_isRegular.weaken le_rfl 𝒲.E₀_pos.le (by linarith only [𝒲.κ_nonneg])
  have h2 : ((Dc.extend n 0 0 E Ec).E (n + 1) hk).SumCovariant Φ.c.hG hk Φ.Pd.setting.pair.P.aV0 (fun F => pairSpace Φ.Pd (n + 1) ((C.pi (n + 1) hk).unionSites F) Φ.c.ᾱ₀ Φ.c.ᾱ₁ Φ.c.ᾱ₀) := by
    rw [e, ← hsp]
    exact 𝒯.E_sumCovariant.change_const (𝒲.smallMinimal_change (Nat.le_add_left 1 n) hk 𝒲.aV0_pos Φ.c.minimiser.a₀v_pos)
  obtain ⟨T, hT⟩ := (exists_regularTerms G Φ.c.hG G.isClosed_mats 𝒲.connected 𝒲.R₀ 𝒲.P₀ 𝒲.good 𝒲.L_half 𝒲.one_le_hL 𝒲.pairGrid).choose_spec.2 Φ.Pd Φ.D₀ 𝒲.L_eq 𝒲.numbers.P_eq
    (by have := 𝒲.block_le; rwa [← 𝒲.numbers.mc_eq] at this) 𝒲.ᾱ₀_pos.le 𝒲.ᾱ₁_pos (𝒲.pair_le₀.trans (min_le_left _ _)) (𝒲.pair_le₁.trans (min_le_left _ _)) Φ.c.hr 𝒲.pair_exp (Dc.extend n 0 0 E Ec).E hk
    h1 h2
  obtain ⟨β, ch, hβ⟩ := 𝒲.exists_refCoefficient (Nat.le_add_left 1 n) hk₀ 𝒲.E₀_pos T.toOldFamily
    (hT.symm.rec (motive := fun E' _ => RealSums Φ.c.hG Φ.D₀.toSeqDom Φ.Q₀.P.aV0 (n + 1) hk₀ E') (𝒲.realSums_regularTermFamily hk (one_pos : (0 : ℝ) < 1) fun W _ F _ c hq => by rw [e]; exact 𝒯.E_im hq c))
  exact ⟨β, T.toOldFamily, hT, ch, hβ⟩

include 𝒯 in
/-- **The pairs of the minimal configurations for small data lie in the class** of the second family at the new scale. -/
theorem smallMin_mem_openOver (hRf : ∀ j (hj : j ≤ C.k), 1 ≤ j → j ≤ n → Φ.IsRFamily hj (Rf j hj)) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ W, SmallMin Φ.c.hG Φ.D₀.toSeqDom Φ.Q₀.P.aV0 (n + 1) hk ε W → ∀ Z, IsLocDomain Φ.D₀.toSeqDom (n + 1) Z →
      (currentPair Φ.D₀.toSeqDom Φ.c.hG Z W, restrictSupport Φ.D₀.toSeqDom (fineSet Φ.D₀.toSeqDom Z) W) ∈ Φ.openOver Rf (n + 1) Z := by
  have hs := 𝒲.numbers.P_eq
  have h2 : Φ.Q₀.P.ϱ ≤ Φ.Q₀.layer.ϱb := by
    rw [hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, 𝒲.numbers.layer_eq]
    exact 𝒲.ϱ_le
  have h3 : 2 * (27 + Φ.D₀.toSeqDom.L) * Φ.D₀.toSeqDom.L ^ Φ.Q₀.mc ≤ Φ.D₀.toSeqDom.L ^ Φ.D₀.toSeqDom.mM := by
    rw [𝒲.numbers.mc_eq]
    exact 𝒲.block_le
  have h4 : Φ.Q₀.βd ≤ Φ.Q₀.P.βb := by
    rw [hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2, 𝒲.numbers.βd_eq]
    exact 𝒲.βd_le
  obtain ⟨ε₃, hε₃, h𝓡⟩ := hasSmallMinimisers_layerRoots G Φ.c.hG G.isClosed_mats 𝒲.connected 𝒲.R₀ 𝒲.P₀ 𝒲.good Φ.D₀.toSeqDom Φ.Q₀ 𝒲.L_eq ((by norm_num : 4 ≤ 28).trans 𝒲.classes.le_L) hs h2 h3 h4
    (Nat.le_add_left 1 n) hk (α := Φ.αr) (fun l hl => 𝒲.αr_pos l (hl.trans hk)) (rootBases_support_univ Φ.c.minimiser Φ.c.hr Φ.c.hG Φ.nb Φ.ρ.Kreg Φ.ρ.reg Φ.D₀ hk)
  obtain ⟨ε, hε, H⟩ := HasSmallMinimisers.mem_orbitOver G G.isClosed_mats 𝒲.connected 𝒲.good (𝒢 := 𝒯.toTorus.geo) 𝒲.ϱ_le (𝒲.L_eq ▸ 𝒲.block_le) 𝒲.βd_le (𝓡 := Φ.roots) (𝓡₀ := Φ.roots)
    𝒲.classes.complex (𝒲.classes.numbers (n + 1) hk) 𝒲.θr₀_pos 𝒯.selfReps hε₃ (h𝓡.mono fun r hr => ⟨Φ.criticalFields_subset_roots hr, 𝒲.pn.criticalFields_regular r hr⟩)
  exact ⟨ε, hε, fun W hW Z hZ => 𝒲.classes.orbitOver_subset hk (fun j hj h1 h2 => hRf j hj h1 (Nat.lt_succ_iff.1 h2)) Z (H W hW Z hZ)⟩

/-- The second family has a reference coefficient. -/
theorem exists_coefficientC (hRf : ∀ j (hj : j ≤ C.k), 1 ≤ j → j ≤ n → Φ.IsRFamily hj (Rf j hj)) (hcol : Φ.CollectedCovariant hk Rf) {E Ec : (hj : n + 1 ≤ C.k) → RegularFamily N (C.pi (n + 1) hj) (C.cells (n + 1) hj)} (hEc : Ec hk = 𝒯.Ec)
    (hk₀ : n + 1 ≤ Φ.D₀.toSeqDom.k) : ∃ βc, Φ.IsCoefficient (Dc.extend n 0 0 E Ec).Ec (Φ.c.Ec (n + 1)) βc (n + 1) hk₀ := by
  have hEc₀ := 𝒲.Ec_pos (n + 1) hk (Nat.le_add_left 1 n)
  have e : (Dc.extend n 0 0 E Ec).Ec (n + 1) hk = 𝒯.Ec := (DensityCouplings.extend_Ec_self Dc 0 0 E Ec hk).trans hEc
  have hO : OpenClassData Φ.Q₀ Φ.ρ Φ.r₀ Φ.r₁ Φ.cD Φ.roots Φ.roots (Φ.collected Rf) (n + 1) Φ.c.ᾱ₀ Φ.c.ᾱ₁ :=
    𝒲.classes.openClassData hk fun j hj h1 h2 => hRf j hj h1 (Nat.lt_succ_iff.1 h2)
  have h1 : ((Dc.extend n 0 0 E Ec).Ec (n + 1) hk).IsRegularAlong G (torusOver Φ.D₀ hk (Φ.openOver Rf (n + 1))) (Φ.c.Ec (n + 1)) Φ.c.κ :=
    e ▸ (𝒯.Ec_isRegularAlong hRf).weaken le_rfl hEc₀.le (by linarith only [𝒲.κ_nonneg])
  have h2 : ((Dc.extend n 0 0 E Ec).Ec (n + 1) hk).SumCovariant Φ.c.hG hk Φ.Q₀.P.aV0 (overPairs (torusOver Φ.D₀ hk (Φ.openOver Rf (n + 1)))) :=
    e ▸ (𝒯.Ec_sumCovariant hRf hcol).change_const (𝒲.smallMinimal_change (Nat.le_add_left 1 n) hk 𝒲.aV0_pos Φ.c.minimiser.a₀v_pos)
  let T := (termsOnOfRegularAlong (E := (Dc.extend n 0 0 E Ec).Ec) (Q := Φ.Q₀) Φ.D₀ (hj := hk) (𝔒 := Φ.openOver Rf (n + 1)) h1 h2 fun F q U V hq hV =>
    (mem_torusOver_iff rfl (Φ.D₀.ef_preimage_toTorus ((C.pi (n + 1) hk).unionSites F)) hV).2 hq).toOldFamilyOn (hO.termClass (n + 1) le_rfl)
  obtain ⟨ε, hε, H⟩ := 𝒯.smallMin_mem_openOver hRf
  obtain ⟨β, ch, hβ⟩ := 𝒲.exists_refCoefficient (Nat.le_add_left 1 n) hk₀ hEc₀ T
    (𝒲.realSums_regularTermFamily hk hε fun W hW F hF c hq => by
      rw [e]
      obtain ⟨V, hV⟩ := exists_config_of_supported (Φ.D₀.ef_preimage_toTorus ((C.pi (n + 1) hk).unionSites F)) (restrictSupport Φ.D₀.toSeqDom (fineSet Φ.D₀.toSeqDom _) W)
      exact 𝒯.Ec_isRealOnReal hRf F c _ ⟨V, (mem_torusOver_iff rfl (Φ.D₀.ef_preimage_toTorus _) hV).2 (H W hW _ hF)⟩ hq)
  exact ⟨β, T, rfl, ch, hβ⟩

/-- The domains of the new `𝐑`-terms are closed under the conjugation. -/
theorem Rn_conj_mem (X : Finset (C.pi (n + 1) hk).Idx) (q : PairOn N (𝒯.Rn.sites X)) (hq : q ∈ 𝒯.Rn.domain X) : q.conj ∈ 𝒯.Rn.domain X :=
  RTermFamily.conj_mem_realPart (RTermFamily.ofRead (C.r (n + 1) hk) G 0 (FluctStepRead.createdDat 𝒯.X₁ hk (FluctStep.createdInput 𝒯.old 𝒯.source 𝒯.nums)
      Φ.Q₀.one_le_Br (Φ.c.fR / 2 * Φ.c.α₀ (n + 1)) (Φ.c.fR / 2 * Φ.c.α₁ (n + 1)))
    (FluctStepRead.createdVal 𝒯.X₁ (𝒲.pot hk) hk (FluctStep.createdInput 𝒯.old 𝒯.source 𝒯.nums))) X q hq

/-- **The sets at which the new `𝐑`-terms are formed** lie in the domains of the new terms of the step. -/
theorem localDom_sub (hRf : ∀ j (hj : j ≤ C.k), 1 ≤ j → j ≤ n → Φ.IsRFamily hj (Rf j hj)) {Z : Finset (scaleGrid Φ.D₀.toSeqDom (n + 1)).Idx} (hZ : Z ⊆ 𝒯.X₁.ΛF) :
    ∀ q ∈ FluctStep.localDom (FluctStep.createdInput 𝒯.old 𝒯.source 𝒯.nums) Φ.Q₀.one_le_Br (Φ.c.fR / 2 * Φ.c.α₀ (n + 1)) (Φ.c.fR / 2 * Φ.c.α₁ (n + 1)) Z,
      q ∈ FluctStep.createdDom (FluctStep.createdInput 𝒯.old 𝒯.source 𝒯.nums) Z :=
  (𝒲.newR.2.2.2.2.2.2.2.1 𝒯.X₁ 𝒯.old 𝒯.source 𝒯.nums 𝒲.γR_le 𝒯.grid.ϱ_le 𝒯.grid.mc_le
    ((𝒲.classes.openClassData hk.le fun j hj h1 h2 => hRf j hj h1 h2.le).isPairClass_arg 𝒯.args₁) Φ.Q₀.one_le_Br le_rfl 𝒯.spaces_new 𝒯.radii (𝒯.exp_tA.trans 𝒲.rn.r₀_le)).1 hZ

/-- **The new `𝐑`-terms** have the bound `½ϱ_{n+1}` with the higher rate and open domains, and they are defined at the pairs of the constructions, also with the larger radii `ρ`. -/
theorem Rn_isBounded (hRf : ∀ j (hj : j ≤ C.k), 1 ≤ j → j ≤ n → Φ.IsRFamily hj (Rf j hj)) (hk₀ : n + 1 ≤ Φ.D₀.toSeqDom.k) :
    𝒯.Rn.IsBounded G (fun X ↦ Φ.Sp.pairs (n + 1) (𝒯.Rn.sites X) (Φ.c.fR * Φ.c.α₀ (n + 1)) (Φ.c.fR * Φ.c.α₁ (n + 1))) (C.r (n + 1) hk) (Φ.c.ϱ (n + 1) / 2) (23 / 20 * Φ.c.κ) ∧
      𝒯.Rn.HasOpenDomains G ∧ (𝒯.Rn.castGrid Φ.D₀.size_eq_N0 (stepGrid Φ.D₀.toSeqDom hk₀) rfl).IsDefinedOnJoined (hj := hk₀) (Φ.rGrid (n + 1) hk₀) Φ.Q₀ Φ.ρ Φ.roots .large := by
  have hcd := 𝒲.classes.openClassData hk.le fun j hj h1 h2 => hRf j hj h1 h2.le
  have h𝒟 : ∀ ρ' : CubeGrid (SequenceAverages.N0 Φ.D₀.toSeqDom), ρ'.side = (C.r (n + 1) hk).side → ∀ {W : Finset (scaleGrid Φ.D₀.toSeqDom (n + 1)).Idx}
      {h : LatticeSymm (stepGrid Φ.D₀.toSeqDom hk).num}, h ∈ (stepGrid Φ.D₀.toSeqDom hk).gridSymms ρ' →
      h.shift = 0 ∨ FitsHalfTorus ((stepGrid Φ.D₀.toSeqDom hk).unionSites W) → ∀ m ≤ n, CarriedOn (gridLatSym hk h) (gset Φ.D₀.toSeqDom (n + 1) W) m (Φ.collected Rf m) :=
    fun ρ' hρ' _ _ hh hc m hm => 𝒲.classes.carriedOn_collected hk hRf hρ' hh hc hm
  have hΛF : ∀ c, c ∈ 𝒯.X₁.ΛF := fun c => (gset_subset_iff (S := Φ.D₀.toSeqDom) hk).1
    ((subset_univ _).trans (𝒯.X₁.gset_ΛF.trans 𝒯.isTorus.Λ).superset) (Finset.mem_singleton_self c)
  obtain ⟨-, -, -, -, -, -, -, -, H⟩ := 𝒲.newR
  have hpair : ∀ (X : Finset (Site C.size)) (Y : Set (Tor (ellT C.L C.mT))) (h : RetainedSmallField.fineSet Φ.D₀.toSeqDom Y = Site.cast Φ.D₀.size_eq_N0 '' (X : Set (Site C.size)))
      (_ : Y = C.toTorus X) (q : PairOn N X), pairOnEquiv h q ∈ RetainedSmallField.pairSpace Φ.Q₀ (n + 1) Y (Φ.c.fR * Φ.c.α₀ (n + 1)) (Φ.c.fR * Φ.c.α₁ (n + 1)) (Φ.c.fR * Φ.c.α₀ (n + 1)) →
        q ∈ Φ.Sp.pairs (n + 1) X (Φ.c.fR * Φ.c.α₀ (n + 1)) (Φ.c.fR * Φ.c.α₁ (n + 1)) := by
    rintro X _ h rfl q hq
    have h1 := 𝒲.pairs_of (n + 1) hk (Nat.le_add_left 1 n) X _ hq
    rwa [Equiv.symm_apply_apply] at h1
  obtain ⟨h1, h2, -, h3⟩ := H 𝒯.X₁ (𝒲.pot hk) hk 𝒯.old 𝒯.source 𝒯.nums 𝒲.γR_le 𝒯.grid 𝒯.isTorus.Λ hΛF 𝒯.cut_same 𝒯.spaces_old (hcd.isPairClass_arg 𝒯.args₁) 𝒯.walks
    (fun i hi Y hY => (𝒯.old_T _).2 ⟨hY, hY.nonempty, ((𝒯.old_T i).1 hi).2.2⟩)
    (rg := fun j => Φ.rGrid j ((Nat.lt_succ_iff.1 j.2).trans hk.le)) 𝒯.old_side
    (fun j => by rw [Φ.rGrid_side]; exact CubeSystem.r_side_dvd_r_of_le j.2.le hk)
    (fun ρ' hρ' => overSymmetric_of_collected 𝒯.X₁ 𝒯.over₁ 𝒯.set₁ (h𝒟 ρ' hρ'))
    (fun ρ' hρ' => argsSymmetric_of_collected 𝒯.X₁ (𝒲.pot hk) 𝒯.isTorus.OD 𝒯.args₁ (h𝒟 ρ' hρ'))
    (ρs := Φ.ρ) (𝓡 := Φ.roots)
    (fun i hi => by rw [𝒯.old_R i.1]; exact (hRf i.1 _ ((𝒯.old_T i).1 hi).2.2.1 (Nat.lt_succ_iff.1 i.1.2)).defined)
    𝒲.regularRoots (trivialRoot_mem_stepRoots _ Φ.c.hG le_rfl) hk₀
    (fun Z p hp hint hsep hj hX => by
      have h := hcd.pairArgs_of_large 𝒲.classes.le_L 𝒲.classes.valid (fun i hi => 𝒲.classes.third₀ i (hi.trans hk.le)) (fun i hi => 𝒲.classes.third₁ i (hi.trans hk.le))
        𝒯.args₁ 𝒯.OD hp hint hsep hj
      rw [hX] at h
      exact h)
    Φ.Q₀.one_le_Br le_rfl 𝒯.spaces_new 𝒯.radii_lt 𝒯.sets 𝒯.radii (𝒯.exp_tA.trans 𝒲.rn.r₀_le) 𝒯.lt_tJ
    (𝔘 := fun X ↦ Φ.Sp.pairs (n + 1) (termSites (C.pi (n + 1) hk) 0 X) (Φ.c.fR * Φ.c.α₀ (n + 1)) (Φ.c.fR * Φ.c.α₁ (n + 1)))
    (fun Z q hq => hpair _ _ _ (gset_eq_toTorus Φ.D₀ hk Z) q (by rw [𝒯.b₀_eq, 𝒯.b₁_eq] at hq; exact hq))
    (ϱ' := Φ.c.ϱ (n + 1) / 2) (κ' := 23 / 20 * Φ.c.κ) (by rw [𝒯.κr_eq]; linarith only [𝒲.κ_ge]) 𝒯.bound_le (div_nonneg (𝒲.classes.ϱ_nonneg _) zero_le_two)
  exact ⟨h1, h2, h3 (Φ.rGrid_side _ _)⟩

end TorusStep

/-- **The setting of the step for one term** of the class: a component form and a setting of the step identity with the conditions of the reduction to the regions, with the coupling `g_n` and with the
collars of the first domains as the sets of the Dirichlet conditions; at the order `0` the constant of the data is that of the class. -/
theorem StepWorld.exists_splitSetting (𝒲 : StepWorld Φ) (hk : n < C.k) {ϱ : Density C G n} (h : Φ.IsStepDensity Rf ϱ) {t : CoreTerm C G n} (ht : Φ.IsStepTerm h.le_k Rf ϱ.couplings t) :
    ∃ (f : t.ComponentForm) (_ : f.StateLocal) (T : Φ.c.historyTests.StepIdentitySetting 𝒲.O Φ.c.minimiser Φ.c.hr Φ.c.hG Φ.c.eMc t.label hk) (t' : ℝ≥0∞),
      StepFrame.IsSplitSetting Φ.c ϱ.couplings f T 𝒲.B t' ∧ (∀ Ω R Λ, (stepLabel T Ω R Λ).supportPlus ⊆ (T.W Ω).sites) ∧ Φ.c.historyTests.newDataConstant T.ε ≤ Φ.c.cubeTest.a₁v ∧
        Φ.c.historyTests.newDataConstant T.ε ≤ 𝒲.cb ∧ Φ.c.historyTests.newDataConstant T.ε ≤ 𝒲.cs ∧ T.g = Φ.s.g n ∧ (∀ Ω R Λ, T.ΩD Ω = (stepLabel T Ω R Λ).toDomainSeq.toSeqDom.collarDomain) ∧
        (n = 0 → Φ.c.historyTests.newDataConstant T.ε ≤ Φ.δd 0) ∧ t' = ENNReal.ofReal (Φ.K₁ * Φ.s.ϑ n) := by
  obtain ⟨f, hf⟩ := ht.stateLocal
  have P := 𝒲.split n hk
  have hS := 𝒲.setting
  have d0 := P.data_le.trans (min_le_left _ _)
  have d1 : Φ.c.historyTests.newDataConstant P.ε ≤ Φ.c.cubeTest.a₁v := d0.trans ((min_le_left _ _).trans (min_le_left _ _))
  have d2 : Φ.c.historyTests.newDataConstant P.ε ≤ 𝒲.cb := d0.trans ((min_le_left _ _).trans (min_le_right _ _))
  have d3 : Φ.c.historyTests.newDataConstant P.ε ≤ 𝒲.cr := d0.trans ((min_le_right _ _).trans (min_le_left _ _))
  have d4 : Φ.c.historyTests.newDataConstant P.ε ≤ 𝒲.cd := d0.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hd0 : 0 ≤ Φ.c.historyTests.newDataConstant P.ε := (mul_nonneg zero_le_two ENNReal.toReal_nonneg).trans P.bare_le
  have hC := (Nat.le_add_right _ 2).trans Φ.c.eMc_add_two_le
  have heM : Φ.c.minimiser.eM₁ ≤ C.eM := (Φ.c.minimiser.eM₁_le_of_mul_le hS.R₂_mul_M₁_le).trans hC
  have hRM : Φ.c.minimiser.R₂ * C.L ^ Φ.c.minimiser.eM₁ ≤ C.M := hS.R₂_mul_M₁_le.trans (Nat.pow_le_pow_right C.L_pos hC)
  have hLR := P.hyp.numbers.lt_eight_mul_L_mul_R
  let W : ∀ Ω : t.label.newRegions hk, (t.label.stepSeq hLR Ω).Support Φ.c.minimiser.eM₁ hS.eM₁_le Φ.c.minimiser.R₂ := fun Ω => t.label.regionSupport hLR hS.eM₁_le heM hRM Ω
  have hdat : 1 ≤ n → t.DataRegular Φ.c (Φ.c.historyTests.newDataConstant P.ε) := fun hn => ht.regularLayers.dataRegular hn P.layer_le
  have href : ∀ (Ω : t.label.newRegions hk) (Vo : GField G (C.cellNum n)) (V : Data G C.toScales),
      Φ.c.historyTests.IsStepReferenceFamily t.label hLR Ω (W Ω).sites V P.ε Vo := fun Ω Vo V => 𝒲.isReference _ hS 𝒲.mean t.label hLR Ω (W Ω) V Vo d3
  let T : Φ.c.historyTests.StepIdentitySetting 𝒲.O Φ.c.minimiser Φ.c.hr Φ.c.hG Φ.c.eMc t.label hk :=
    { minimiserSetting := hS, isOldTestsConstants := 𝒲.isOldTests, g := Φ.s.g n, a₈ := P.a₈, hyp := P.hyp, W := W, ΩD := fun Ω => (t.label.stepSeq hLR Ω).toSeqDom.collarDomain
      V := fun _ _ => 1, F := fun _ => 1, ε := P.ε
      oldTestsParams := fun σ => { enlarge_subset := t.label.enlarge_subset_regionSupport (hLR := hLR) (h1 := heM) (h2 := hRM), ε_le := P.ε_le, le_c₈ := P.le_c₈, tailBound_mul_le := P.tail_le, usesMeanTransports := 𝒲.mean }
      isStepReferenceFamily := fun Ω Vout => href Ω _ _ }
  refine ⟨f, hf, T, ENNReal.ofReal (Φ.K₁ * Φ.s.ϑ n), ⟨?_, ?_, fun V F Ω Vout => href Ω _ V, ?_, fun Ω => t.label.regionSupport_subset (hLR := hLR) (h1 := heM) (h2 := hRM), 𝒲.isBoundaryChange, P.numbers, fun Ω => t.label.stepOuter_subset_regionSupport (hLR := hLR) (h1 := heM) (h2 := hRM),
    P.threshold, P.region_le⟩, fun Ω R Λ => t.label.step_supportPlus_subset_regionSupport (hLR := hLR) (h1 := heM) (h2 := hRM) ((by norm_num : 3 ≤ 24).trans (𝒲.R24 (n + 1) hk)) (.ofCascade Ω R Λ) rfl, d1, d2, P.data_le.trans (min_le_right _ _), rfl, fun Ω R Λ => ?_, P.le_layer, rfl⟩
  · -- the exponent is bounded: the density with the single term `t`
    exact Density.IsDensity.exists_norm_expExponent_le (ϱ := { Index := Unit, term := fun _ => t, couplings := ϱ.couplings })
      ⟨h.isDensity.regular, h.isDensity.regular_sum, h.isDensity.regularC, h.isDensity.regularC_sum, h.isDensity.real, fun _ => ht.isTerm⟩ ()
  · exact CoreTerm.isStepGaugeInvariant_of_setting ht.isTerm h.isDensity.regular
      h.isDensity.regularC hf ht.axial
      ht.weight_one hS 𝒲.isOldTests 𝒲.mean.usesAxialOrMeanTransports (𝒲.oldTests₀
          (Nat.zero_lt_of_lt hk)) 𝒲.isBoundaryDefined hd0 d4 d1
      P.bare_le hdat hk
  · rcases Nat.eq_zero_or_pos n with h0 | hn
    · refine CoreTerm.dataRegularAtStep_zero hS 𝒲.isOldTests
        𝒲.mean.usesAxialOrMeanTransports h0 P.hyp.numbers (fun Ω =>
            (t.label.regionSupport_sites_zero (hLR := hLR) (h1 := heM) (h2 := hRM) h0).le) ?_
      exact (congrArg (fun m => 2 * (Φ.c.historyTests.ε m).toReal) h0).trans_le P.bare_le
    · exact (hdat hn).atStep fun Ω => t.label.regionSupport_subset (hLR := hLR) (h1 := heM) (h2 := hRM)
  · have key : ∀ D D' : DomainSeq C.toScales C.eM C.eM_le_mT 27, D = D' → (show Set (Tor (Lattices.ellT C.L C.mT)) from D.toSeqDom.collarDomain) = D'.toSeqDom.collarDomain := by
      rintro _ _ rfl
      rfl
    exact key _ _ (Label.toDomainSeq_step (hLR := hLR) (.ofCascade Ω R Λ)).symm

section Region

variable {D : DensityCouplings N C} {t : CoreTerm C G n} {f : t.ComponentForm} {T : Φ.c.historyTests.StepIdentitySetting 𝒲.O Φ.c.minimiser Φ.c.hr Φ.c.hG Φ.c.eMc t.label hk}
  {t' : ℝ≥0∞} {Ω : t.label.newRegions hk} {R : Finset (C.s (n + 1) hk).Idx} {Λ : Finset (C.r (n + 1) hk).Idx}

/-- **The regions which the cascade does not give**: there the function under the integral vanishes. -/
theorem stepTermIntegrand_eq_zero_or (hT : T.HasReferenceFamilies) (hR : R ⊆ t.label.regionInnerCubes Ω) :
    (∀ y, t.stepTermIntegrand Φ.c f T hT Ω R t' Λ y = 0) ∨ (Label.StepChoice.ofCascade (ℓ :=
        t.label) Ω R Λ).newΛ = Λ ∧ Λ ⊆ C.cascadeStart hk Ω R := by
  by_cases h0 : ∀ y, t.stepTermIntegrand Φ.c f T hT Ω R t' Λ y = 0
  · exact Or.inl h0
  push Not at h0
  obtain ⟨y, hy⟩ := h0
  obtain ⟨a, ha⟩ : ∃ a, C.regionIndicator hk Ω R t' Λ a ≠ 0 := by
    by_contra hc
    push Not at hc
    refine hy ?_
    unfold CoreTerm.stepTermIntegrand StepIdentitySetting.stepTermIntegrand
    split_ifs
    · unfold BoundaryChangeStep.regionOuterFactor BoundaryChangeStep.regionChangeWeight
      rw [show ∀ a, C.regionIndicator hk (Label.StepChoice.ofCascade (ℓ := t.label) Ω R Λ).region R t' Λ a = 0 from hc]
      simp only [zero_mul, mul_zero, zero_smul]
    · rfl
  exact Or.inr ⟨Label.StepChoice.newΛ_ofCascade_of_subset_of_regionIndicator_ne_zero hR ha, CubeSystem.subset_cascadeStart_of_regionIndicator_ne_zero ha⟩

/-- The new families and the collected boundary terms are real at the trivial background. -/
theorem TorusStep.trivialSum_im (𝒯 : TorusStep 𝒲 hk Rf D) {hn₀ : n ≤ Φ.D₀.toSeqDom.k} (ht : Φ.IsStepTerm hn₀ Rf D t)
    (T : Φ.c.historyTests.StepIdentitySetting 𝒲.O Φ.c.minimiser Φ.c.hr Φ.c.hG Φ.c.eMc t.label hk) :
        (trivialSum T Ω R Λ Φ.c.collection (𝒯.E + 𝒯.Eg) 𝒯.Rn).im = 0 := by
  have h1 : ∀ Y : Finset (Site C.size), (PairOn.ofCurrent (C.spacing 0) Φ.c.hG Y (1 : Config N C.size)).IsReal G := fun Y => by
    rw [PairOn.ofCurrent_one]; exact PairOn.trivial_isReal
  have h2 : ∀ z, ((𝒯.E + 𝒯.Eg).sumIn (C.spacing 0) Φ.c.hG ((stepLabel T Ω R Λ).Λ
      (n + 1)) 1 z).im = 0 := fun z => by
    rw [RegularFamily.sumIn_add, Complex.add_im]
    unfold RegularFamily.sumIn
    rw [Complex.im_sum, Complex.im_sum, Finset.sum_eq_zero fun X _ => 𝒯.E_im (h1 _) z, Finset.sum_eq_zero fun X _ => 𝒯.Eg_im (h1 _) z, add_zero]
  have h3 : ∀ X, (𝒯.Rn X (PairOn.ofCurrent (C.spacing 0) Φ.c.hG _ 1)).im = 0 := fun X => 𝒯.Rn_im (h1 _)
  unfold trivialSum
  rw [Complex.sub_im, Complex.add_im, Complex.im_sum, Complex.im_sum, Complex.im_sum, Finset.sum_eq_zero fun z _ => h2 z, Finset.sum_eq_zero fun X _ => h3 X, add_zero, zero_sub, neg_eq_zero]
  refine Finset.sum_eq_zero fun j _ => ?_
  split_ifs with h'
  · rw [Complex.im_sum]
    refine Finset.sum_eq_zero fun X _ => RTermFamily.collectedBoundaryInto_im (ht.isTerm.real.rTerm _ _ (Nat.succ_le_succ (Nat.zero_le _)) j.2) (fun Y hY => ?_) _ h' hk X _ _
    exact (ht.isTerm.rTerm j).trivial_mem Y hY
  · rfl

/-- There is a field of the old term over the fields of the history of the new term. -/
theorem hasOldField_of_mem {S : DensitySpaces N C} (ht : t.IsDensityTerm Φ.c D S)
    (hs : StepFrame.IsSplitSetting Φ.c D f T 𝒲.B t') {Q : Set (t.stepTermField Φ.c f T Ω R Λ)}
    (hR : R ⊆ t.label.regionInnerCubes Ω) {hT : T.HasReferenceFamilies}
    {y : t.stepTermField Φ.c f T Ω R Λ} (hy : y ∈ stepNewHistory hT t' Q) : HasOldField hT y :=
  exists_old_field ht hs.isBoundaryChange hs.numbers (hs.outer Ω) hR hs.threshold
      (mem_of_mem_stepNewHistory hy).1

/-- **The boundary fields of the new label at the backgrounds of the step** have their values in `𝔤`, and on the bonds of `𝖲_i` they are smaller than half the radius of the class. -/
theorem boundaryFields_step_lt {hT : T.HasReferenceFamilies} {Q : Set (t.stepTermField Φ.c f T Ω R Λ)} {hn₀ : n ≤ Φ.D₀.toSeqDom.k} (ht : Φ.IsStepTerm hn₀ Rf D t) (hf : f.StateLocal)
    (hs : StepFrame.IsSplitSetting Φ.c D f T 𝒲.B t') (hR : R ⊆ t.label.regionInnerCubes Ω) (hεb : Φ.c.historyTests.newDataConstant T.ε ≤ 𝒲.cb) :
    ∀ y ∈ stepNewHistory hT t' Q, ∀ i μ x, (t.formation.step hk
        (.ofCascade Ω R Λ) T.hLR).boundaryFields Φ.c.boundaryParams
        (fieldStep hT y).background i μ x ∈ G.lie ∧
      ((μ, x) ∈ (t.formation.step hk (.ofCascade Ω R Λ) T.hLR).boundaryBonds i → 1 ≤ i → i ≤ C.k →
        ‖(t.formation.step hk (.ofCascade Ω R Λ) T.hLR).boundaryFields Φ.c.boundaryParams (fieldStep hT y).background i μ x‖ < Φ.c.boundaryFieldRadius i / 2) := by
  intro y hy i μ x
  have h1 := boundaryFields_fieldStep (hT := hT) 𝒲.isBoundaryField ht.isTerm hf hs.isBoundaryChange hs.numbers (hs.outer Ω) hR hs.threshold hεb (𝒲.oldTests₀ ((Nat.zero_le n).trans_lt hk))
    𝒲.ε₀_le 𝒲.R50 (hasOldField_of_mem ht.isTerm hs hR hy) i μ x
  refine ⟨?_, fun hx hi hi' => (h1 hx).2.1.trans_lt (𝒲.field_lt i hi hi')⟩
  by_cases hx : (μ, x) ∈ (t.formation.step hk (.ofCascade Ω R Λ) T.hLR).boundaryBonds i
  · exact (h1 hx).1
  · rw [Label.Formation.boundaryFields_eq_zero_of_notMem _ _ hx]
    exact G.zero_mem_lie

/-- **The data and the background of the new term are regular in every layer** (Core, `prop:history-regular`, the step): the layers `j ≤ n` of the data are those of the old term, and the new layer is that of
the tests of the new cubes; the background is compared with that of the old term. -/
theorem regularLayers_newTerm {hs : StepFrame.IsSplitSetting Φ.c D f T 𝒲.B t'} {hΛ : (Label.StepChoice.ofCascade (ℓ := t.label) Ω R Λ).newΛ = Λ} {w : StepWeights (f := f) T (Ω := Ω) (R := R) (Λ := Λ)}
    {Q : Set (t.stepTermField Φ.c f T Ω R Λ)} {hn₀ : n ≤ Φ.D₀.toSeqDom.k} (ht : Φ.IsStepTerm hn₀ Rf D t) (hf : f.StateLocal) (hR : R ⊆ t.label.regionInnerCubes Ω)
    (hW : (stepLabel T Ω R Λ).supportPlus ⊆ (T.W Ω).sites) (hε : Φ.c.historyTests.newDataConstant T.ε ≤ Φ.c.cubeTest.a₁v) (hεb : Φ.c.historyTests.newDataConstant T.ε ≤ 𝒲.cb)
    (h0 : n = 0 → Φ.c.historyTests.newDataConstant T.ε ≤ Φ.δd 0) (hm : Measurable
        (t.stepTermIntegrand Φ.c f T hs.reference Ω R t' Λ)) (φ : Site C.size → ℝ) (Rn :
        (hj : n + 1 ≤ C.k) → RTermFamily N (C.pi (n + 1) hj))
    (Bn : (hj : n + 1 ≤ C.k) → BoundaryFamily N (C.pi (n + 1) hj) (n + 1) t.Pending) (e a : ℝ) : (newTerm hΛ hm φ Rn Bn e a w Q).HasRegularLayers Φ.c Φ.δd (Φ.layNew (n + 1)) := by
  intro _ y hy _
  have hy' := hasOldField_of_mem ht.isTerm hs hR hy
  have hwr := hy'.1
  refine ⟨plaqDev_stepTermData_le (X := (stepLabel T Ω R Λ).supportPlus) hf hs.isBoundaryChange hs.numbers (hs.outer Ω) hR hs.threshold (fun x hx hχ hTP j hj hjn p hp hpX => ?_)
    (𝒲.data_new n hk) hy', ?_⟩
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · obtain rfl : j = 0 := Nat.le_zero.1 hjn
      exact (hs.regular x hx hχ (.ofCascade Ω R Λ) hTP 0 hj p hp (hpX.trans hW)).trans (h0 rfl)
    · exact (ht.regularLayers hn x hx hχ).1 j hj hjn p hp (by rwa [← Label.step_supportPlus (.ofCascade Ω R Λ) T.hLR hn])
  · have h1 := lowestPlaq_fieldStep (Λ := Λ) (hT := hs.reference) 𝒲.isLayerPlaq ht.isTerm hf hs.isBoundaryChange hs.numbers (hs.outer Ω) hR hs.threshold hW
      (Φ.c.historyTests.newDataConstant_nonneg (by linarith only [T.hyp.numbers.κs_pos]) ((T.oldTestsParams (.ofCascade Ω R Λ)).pos T.hyp.numbers).le) hε (hεb.trans 𝒲.cb_le) ht.regularLayers (fun j hj => 𝒲.data_le j (hj.trans hk.le)) (𝒲.dev_le n hk)
      (𝒲.lay_step n hk) (fun h => (mul_le_mul_of_nonneg_left (h0 h) Φ.c.minimiser.B₃_nonneg).trans (by subst h; exact 𝒲.lay_zero hk)) (𝒲.lay_top n hk) hy'
    rw [← backgroundField_stepTermData hW hε hwr] at h1
    exact h1

end Region

end CoreLean.WilsonLoop

end
