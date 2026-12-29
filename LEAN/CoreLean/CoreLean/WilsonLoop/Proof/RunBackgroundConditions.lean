module

public import CoreLean.WilsonLoop.Core.BackgroundLayerConditions
public import CoreLean.WilsonLoop.Core.BoundarySupport
public import CoreLean.WilsonLoop.Core.ConstructionPairs
public import CoreLean.WilsonLoop.Proof.RunBackgroundPair
public import CoreLean.WilsonLoop.Proof.TermDataRuns

/-!
# The background pair along the runs — Core `prop:chain-membership`(i)

## Main definitions

* `ParameterConstants.TubeSetting.backgroundRadii` forms the radii of the proposition at
  any fixed divisor `f ≥ 1`, with `θ = 8/9`.

## Main statements

* `ParameterConstants.ChainRunSetting.eventually_hasExplicitConditions_background` gives
  (E1)–(E4) at half the smaller radii, for every term before and after the operation.
* `ParameterConstants.ChainRunSetting.eventually_isConstructionPair_background` gives kind (i)
  at the smaller radii, given membership in the supplied class of minimisers.

## Implementation notes

A field here is in the history set with nonvanishing test (Core `def:density`(iv)).
We use the history results directly so this includes fields where the integrand vanishes.
On a domain `X` the pair is read on `X ∩ W`, with the actual continuation of the background
off `W⁺`. The current bound reads only interior bonds. The input `lem:layer-gauge-condition`
is the same as for `prop:membership-background`.

## References

Core, `lem:cascade-factor`(i), `prop:history-regular`, `prop:membership-background`,
`def:evaluation-pairs`, `prop:chain-membership`(i). [WL], `app:constants`.
-/

@[expose] public section

noncomputable section

open Filter
open scoped Topology

namespace CoreLean.WilsonLoop

variable {N L : ℕ} {G : GaugeGroup N} [NeZero N]

/-- **Kind (i) from the half-radius bound** (Core `prop:chain-membership`(i)). The first
representative at zero data is the pair itself. Membership of this pair with this base
in the given minimiser class is the remaining input from `def:evaluation-pairs`(i). -/
theorem HasExplicitConditions.minimiser_of_half {C : CubeSystem} {P : PairSpaceParams N C G}
    {R : EvaluationRadii} {n j : ℕ} {ℓ : Label C n} {X : Finset (Site C.size)}
    {q : PairOn N X} {U : SupportField G X} {𝓚 : ConstructionClasses C G}
    (h : HasExplicitConditions P ℓ.Ω (R.scaledBy P.β j (R.θ / 2)) j q U)
    (hj : j ≤ n) (hX : X ∈ ℓ.supportDomains j) (hr : (q, U) ∈ 𝓚.minimiser ℓ.Ω j X) :
    IsConstructionPair P ℓ.supportDomains R 𝓚 ⊤ .minimiser ℓ.Ω j X q U 0 ∧
      HasScaledConditions P ℓ.Ω R .minimiser j q U 0 := by
  have hθ := half_le_self R.θ_pos.le
  have he : HasExplicitConditions P ℓ.Ω (R.scaledBounds P.β j) j q U := by
    obtain ⟨A, F, hF⟩ := h
    exact ⟨A, F, hF.mono P.Br_nonneg (LayerBounds.leUpTo_explicit
      (fun i _ ↦ (R.ρ₀_pos i).le) (fun i _ ↦ (R.ρ₁_pos i).le) (zero_le_one.trans R.one_le_CJ)
      (fun i _ ↦ mul_le_mul_of_nonneg_right hθ (layerFactor_nonneg P.β_lt_one.le j i)) hθ)⟩
  exact ⟨.minimiser hX (hj.trans ℓ.ord_le) hr he.plusBounds_of_scaledBounds, he,
    fun hκ ↦ by simp [ConstructionKind.ReadsBaseCurrent] at hκ⟩

variable [CompactSpace G.carrier] {PC : ParameterConstants L} {f CJ cE εStar : ℝ}

/-- **The radii of Core `prop:chain-membership`** at a tube setting. The thresholds at each
reference coupling are the two `α`'s of the parameter system, independently of the history. -/
def ParameterConstants.TubeSetting.backgroundRadii (S : PC.TubeSetting)
    (hf : 1 ≤ f) (hJ : 1 ≤ CJ) (hc : 0 < cE) : EvaluationRadii where
  ρ₀ i := couplingThreshold PC.Cα₀ PC.q₀ (S.ref i) / f
  ρ₁ i := couplingThreshold PC.Cα₁ PC.q₁ (S.ref i) / f
  ρ₂ i := cE * (couplingThreshold PC.Cα₀ PC.q₀ (S.ref i) / f)
  ρ₀_pos i := div_pos (S.couplingThreshold_ref_pos PC.Cα₀_pos _ i) (zero_lt_one.trans_le hf)
  ρ₁_pos i := div_pos (S.couplingThreshold_ref_pos PC.Cα₁_pos _ i) (zero_lt_one.trans_le hf)
  ρ₂_pos i := mul_pos hc (div_pos (S.couplingThreshold_ref_pos PC.Cα₀_pos _ i)
    (zero_lt_one.trans_le hf))
  CJ := CJ
  one_le_CJ := hJ
  θ := 8 / 9
  half_le_θ := by norm_num
  θ_lt_one := by norm_num

/-- **Axial backgrounds before the operation** (Core `def:density`(i), `lem:step-term`).
A missing step gives the empty density. -/
theorem RunData.hasAxialBackground_term_fresh {C : CubeSystem} (𝔇 : RunData C G)
    {n : ℕ} {ϱ : Density C G n} (F : ∀ i, (ϱ.term i).ComponentForm) (hn : n < C.k) (a : ℝ) :
    ∀ i, ((𝔇.fresh F hn a).term i).HasAxialBackground 𝔇.c 𝔇.c.𝔱 := by
  unfold fresh
  cases 𝔇.stepData F hn with
  | none => exact fun i ↦ i.elim
  | some σ => exact fun _ _ _ ↦ rfl

open Finset Cubes in
/-- **The boundary support belongs to 𝐃_j** (Core `def:other-terms`(ii), `def:localisation`).
Each large-field neighbourhood meets the enlarged domain at its centre. Each enlarged
relic box meets it because the closed cells of the two sets touch. -/
theorem Label.boundarySupport_mem_domainSites {C : CubeSystem} {n j : ℕ} (ℓ : Label C n)
    (hj : j ≤ C.k) (w k : ℕ) {X : Finset (C.pi j hj).Idx} (hX : IsConn X) :
    ℓ.boundarySupport j hj w k X ∈ C.domainSites j := by
  let Y := enlargeIter w X
  let Z := Y ∩ enlargeIter k (ℓ.largeCubes j hj)
  let R := ℓ.nearRelics j ((C.pi j hj).unionSites Y)
  have hY : IsConn (Y ∪ enlargeIter k Z) := by
    have he : enlargeIter k Z = Z.biUnion fun c ↦ enlargeIter k {c} := by
      ext
      simp [mem_enlargeIter]
    rw [he]
    exact (hX.enlargeIter w).union_biUnion (fun c _ ↦ (isConn_singleton c).enlargeIter k)
      fun c hc ↦ ⟨c, mem_inter.2 ⟨(mem_inter.1 hc).1,
        subset_enlargeIter k _ (mem_singleton_self c)⟩⟩
  refine CubeSystem.mem_domainSites.2 ⟨hj, CubeGrid.mem_domainSites.2
    ⟨Y ∪ enlargeIter k Z ∪ R.biUnion (fun r ↦ enlargeIter (w + 3) (C.relicCubes j hj r)),
      hY.union_biUnion ?_ ?_, ?_⟩⟩
  · intro r hr
    obtain ⟨hr', hm, -⟩ := ℓ.mem_nearRelics.1 hr
    obtain ⟨hm', c, l, hl, he⟩ := ℓ.relic_box r hr'
    have hb : IsConn (box c l) := isConn_box ⟨c, mem_box.2 fun μ ↦ mem_arc.2
      (by rw [sub_self, ZMod.val_zero]; exact (hl μ).1)⟩
    have hp : C.relicPlus r ∈ (C.r r.1 hm').domainSites := by
      rw [CubeSystem.relicPlus, dite_eq_left hm', he, CubeGrid.inner_unionSites]
      exact CubeGrid.unionSites_mem_domainSites.2 (hb.enlargeIter 2)
    obtain ⟨T, hT, ht⟩ := CubeGrid.mem_domainSites.1
      (CubeGrid.domainSites_subset_of_dvd (C.pi_side_dvd_r hm') hp)
    have hd := C.pi_side_dvd_pi_of_le hm hj
    have heq : C.relicCubes j hj r = (C.pi r.1 hm').cover (C.pi j hj) T := by
      refine Subset.antisymm ?_ (CubeGrid.cover_subset_meeting hd ht.le)
      intro q hq
      obtain ⟨x, hx, rfl⟩ := CubeGrid.mem_meeting_iff_exists_cubeOf_eq.1 hq
      exact CubeGrid.mem_cover.2 ⟨_, CubeGrid.mem_unionSites.1 (ht.symm ▸ hx),
        CubeGrid.parent_cubeOf hd x⟩
    rw [heq]
    exact (CubeGrid.IsConn.cover hd hT).enlargeIter _
  · intro r hr
    have h := (ℓ.mem_nearRelics.1 hr).2.2
    unfold DistGE at h
    push Not at h
    obtain ⟨x, hx, y, hy, hxy⟩ := h
    have hn : Near 1 ((C.pi j hj).cubeOf x) ((C.pi j hj).cubeOf y) :=
      CubeGrid.near_of_dinf_le (by have := (C.pi j hj).side_pos; omega)
    exact ⟨_, mem_inter.2 ⟨mem_union_left _ (CubeGrid.mem_unionSites.1 hx),
      mem_enlargeIter.2 ⟨_, CubeGrid.mem_meeting_iff_exists_cubeOf_eq.2 ⟨y, hy, rfl⟩,
        hn.symm.mono (by omega)⟩⟩⟩
  · ext
    simp only [CubeGrid.mem_unionSites, mem_union, mem_biUnion, Label.boundarySupport,
      Label.largeLayers, R, Z, Y]

namespace ParameterConstants.ChainRunSetting

variable {P : ZeroCouplingSetting G L} {eMc : ℕ} {O : OldTestsConstants}
  {Hc : HistoryPlaquetteConstants}

/-- Both densities of Core `prop:chain-membership`(i) have the three properties needed
to apply the history estimates at every field of a term. -/
private theorem background_hypotheses (Z : PC.ChainRunSetting G P eMc O Hc)
    {n : ℕ} (hn : n < Z.k) {t : CoreTerm Z.setting.cubeSystem G (n + 1)}
    (ht : t ∈ Set.range (Z.density (n + 1) hn).term ∪
      Set.range (Z.setting.historyFresh Z.runData Z.run.β Z.run.x hn).term) :
    ∃ F : t.ComponentForm, F.StateLocal ∧ t.HasHistories Z.runData.c ∧
      t.HasAxialBackground Z.runData.c Z.runData.c.𝔱 := by
  rcases ht with ⟨i, rfl⟩ | ⟨i, rfl⟩
  · exact ⟨_, Z.setting.stateLocal_historyForm Z.runData Z.run.β Z.run.x _ hn i,
      Z.setting.hasHistories_historyDensity Z.runData Z.run.β Z.run.x hn i,
      Z.runData.hasAxialBackground_term_run _ _ _ hn i⟩
  · exact ⟨_, Z.runData.stateLocal_freshForm
      (Z.setting.stateLocal_historyForm Z.runData Z.run.β Z.run.x n hn.le) hn _ i,
      Z.runData.hasHistories_fresh
        (Z.setting.stateLocal_historyForm Z.runData Z.run.β Z.run.x n hn.le)
        (Z.setting.hasHistories_historyDensity Z.runData Z.run.β Z.run.x hn.le) _ i,
      Z.runData.hasAxialBackground_term_fresh _ hn _ i⟩

/-- The smallness threshold of `eq:layer-gauge-room` is positive. -/
private theorem threshold_pos (P : ZeroCouplingSetting G L) (m : ℕ) (hε : 0 < εStar) :
    0 < P.K.layerGaugeThreshold (L ^ m) εStar := by
  have hL := P.K.L_pos
  have hM := P.K.M₁_pos
  have hR := P.K.R₂_pos
  have hv := P.K.a₁v_pos
  have hc := P.K.a₀v_pos.trans_le P.K.a₀v_le_regAvgSmallConst
  exact lt_min hε (lt_min (by positivity) (by positivity))

/-- **Room uniformly in the reference coupling** (Core `eq:background-room`). We reserve
`α₀/(3f)` since `(θ/2)(1 - β) ≥ 1/3`. The divisor and all other constants are fixed before
choosing the coupling. The third bound is for criticality also at the last order. -/
private theorem eventually_backgroundRoom (C : PreCouplingConstants L)
    (hq : C.p₀ + C.cascadeExponent + 1 < C.q₀) (P : ZeroCouplingSetting G L)
    (B CJ : ℝ) (hf : 1 ≤ f) (hε : 0 < εStar) :
    ∀ᶠ g in 𝓝[>] (0 : ℝ),
      2 * (L : ℝ) ^ 5 * P.K.B₃ *
        (B * couplingThreshold (C.cascadeCoeff * C.A₀) (C.p₀ + C.cascadeExponent + 1) g) * CJ ≤
        1 / 3 * (couplingThreshold C.Cα₀ C.q₀ g / f) ∧
      2 * (L : ℝ) ^ 2 *
        (B * couplingThreshold (C.cascadeCoeff * C.A₀) (C.p₀ + C.cascadeExponent + 1) g) ≤
          P.K.layerGaugeThreshold (L ^ C.m) εStar ∧
      couplingThreshold (C.cascadeCoeff * C.A₀) (C.p₀ + C.cascadeExponent) g ≤ P.K.a₁v := by
  set c := C.cascadeCoeff * C.A₀
  set p := C.p₀ + C.cascadeExponent + 1
  have hf' := zero_lt_one.trans_le hf
  have hs := (tendsto_couplingThreshold c p).const_mul (2 * (L : ℝ) ^ 2 * B)
  rw [mul_zero] at hs
  filter_upwards [eventually_couplingThreshold_lt
    ((2 * (L : ℝ) ^ 5 * P.K.B₃ * B * CJ) * c)
    (div_pos C.Cα₀_pos (by positivity : 0 < 3 * f)) hq,
    hs.eventually (ge_mem_nhds (threshold_pos P C.m hε)),
    (tendsto_couplingThreshold c (C.p₀ + C.cascadeExponent)).eventually
      (ge_mem_nhds P.K.a₁v_pos)] with g hr hsmall hδ
  refine ⟨?_, by rwa [← mul_assoc], hδ⟩
  rw [← mul_couplingThreshold] at hr
  convert hr.le using 1
  · ring
  · unfold couplingThreshold
    ring

/-- **The half-radius bound given the gauge and current estimates** (Core
`prop:chain-membership`(i)). This form allows any fixed positive threshold for which the
estimates hold. The run below uses the threshold at its localisation block size. -/
theorem eventually_hasExplicitConditions_background_of_estimates (C : PreCouplingConstants L)
    (hC : C.toConstructionExponents.IsStageZero) (P : ZeroCouplingSetting G L)
    (eMc : ℕ) (O : OldTestsConstants) (Hc : HistoryPlaquetteConstants)
    (hf : 1 ≤ f) (hJ : 1 ≤ CJ) (hc : 0 < cE) (hε : 0 < εStar) :
    ∀ᶠ γ in 𝓝[>] (0 : ℝ), ∀ (hγ : C.IsSmallCoupling γ)
      (Z : (C.toParameterConstants γ hγ).ChainRunSetting G P eMc O Hc)
      (Q : PairSpaceParams N Z.setting.cubeSystem G), Q.β ≤ 1 / 4 →
      P.K.LayerGaugeEstimates Q εStar →
      ∀ (n : ℕ) (hn : n < Z.k), ∀ t ∈ Set.range (Z.density (n + 1) hn).term ∪
        Set.range (Z.setting.historyFresh Z.runData Z.run.β Z.run.x hn).term,
      ∀ y ∈ t.history, t.testFunction Z.runData.c y ≠ 0 →
      ∀ j ≤ n + 1, ∀ X ∈ Z.setting.cubeSystem.domainSites j,
        HasExplicitConditions Q t.label.Ω
          ((Z.setting.backgroundRadii hf hJ hc).scaledBy Q.β j
            ((Z.setting.backgroundRadii hf hJ hc).θ / 2)) j
          (PairOn.ofCurrent (Z.scales.spacing 0) Q.setting.hG (X ∩ t.label.support)
            (t.backgroundConfig y))
          (SupportField.restrict (X ∩ t.label.support) (t.backgroundField y)) := by
  -- HistoryPlaquetteConstants leaves the sign of C₃₄ free.
  set B := max (Hc.Kb P.K.B₃) 1
  have hB : 0 < B := zero_lt_one.trans_le (le_max_right _ _)
  have hq := C.p₀_add_cascadeExponent_add_one_lt_q₀ hC
  filter_upwards [C.eventually_forall_chainRunSetting_ref P eMc O Hc
    (eventually_backgroundRoom C hq P B CJ hf hε)]
    with γ hsmall hγ Z Q hβ hG n hn t ht y hy hχ j hj X hX
  obtain ⟨F, hF, hh, hax⟩ := background_hypotheses Z hn ht
  have hd := CoreTerm.dataRegular_of_hasHistory hF hh
    (Z.hasRegularHistories.historyRegular Z.isRunData) n.succ_pos
    (fun _ hi ↦ Z.hasRegularHistories.δ_le Z.isRunData hi)
  have hδ : Z.runData.δ (n + 1) ≤ Z.runData.c.a₁v := by
    rw [Z.isRunData.δ_eq, AdmissibleConstants.cascadeThreshold_eq_couplingThreshold
      (Z.setting.ref_pos _) (Z.setting.ref_lt_one _), Z.a₁v_eq]
    exact (hsmall hγ Z _).2.2
  have hcrit := hax.isCritical_background Z.isMinimalOrbit n.succ_pos hδ hd hy hχ
  set ε := (C.toParameterConstants γ hγ).admissibleConstants.cascadeBackgroundThreshold L
    Z.setting.ref
  have hpos (i : ℕ) : 0 < ε i :=
    AdmissibleConstants.cascadeBackgroundThreshold_pos C.odd_L.pos (Z.setting.ref_pos i)
      (Z.setting.ref_lt_one i)
  have heq (i : ℕ) : ε i = couplingThreshold (C.cascadeCoeff * C.A₀)
      (C.p₀ + C.cascadeExponent + 1) (Z.setting.ref i) :=
    AdmissibleConstants.cascadeBackgroundThreshold_eq_couplingThreshold (Z.setting.ref_pos i)
      (Z.setting.ref_lt_one i)
  have hnum : Z.runData.HasPreCouplingNumbers P.K eMc O := Z.hasPreCouplingNumbers
  have hp : t.label.LayerPlaquettesLE (t.backgroundField y) (fun i ↦ B * ε i) := by
    refine (t.layerPlaquettesLE_backgroundField hF hh hax
      (Z.hasPlaquetteHistories.historyLayerPlaquettes Z.isRunData) n.succ_pos hy hχ).mono ?_
    intro i _
    rw [hnum.B₃_eq]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (hpos i).le
  refine hp.hasExplicitConditions hG ?_ ?_ (fun i _ ↦ mul_pos hB (hpos i)) ?_ ?_ ?_ ?_ ?_ ?_
    n.succ_pos le_rfl (fun _ _ ↦ Finset.Subset.refl _) hj hX
  · rw [t.backgroundField_eq, SupportField.restrict_extend, ← hnum.a₀v_eq]
    exact hcrit.1.1
  · rw [t.backgroundField_eq, SupportField.restrict_extend]
    exact hcrit.isStationary
  · exact fun _ _ _ _ hil ↦ mul_le_mul_of_nonneg_left
      (Z.hasPlaquetteHistories.2.cascadeBackgroundThreshold_le hil) hB.le
  · intro i hi
    have hL : (2 : ℝ) ≤ (L : ℝ) ^ 2 := by
      have : (3 : ℝ) ≤ L := by exact_mod_cast C.three_le_L
      nlinarith
    have hnext : ε (i + 1) ≤ 2 * ε i := by
      rw [heq, heq]
      exact Z.setting.couplingThreshold_ref_succ_le_two_mul
        (mul_nonneg (zero_le_one.trans C.one_le_cascadeCoeff) C.A₀_pos.le)
        (by linarith [C.p₀_nonneg, C.cascadeExponent_pos]) (hi.trans_le hn)
    change B * ε (i + 1) ≤ (L : ℝ) ^ 2 * (B * ε i)
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left
      (hnext.trans (mul_le_mul_of_nonneg_right hL (hpos i).le)) hB.le
  · exact half_pos (Z.setting.backgroundRadii hf hJ hc).θ_pos
  · exact (half_le_self (Z.setting.backgroundRadii hf hJ hc).θ_pos.le).trans
      (Z.setting.backgroundRadii hf hJ hc).θ_lt_one.le
  · intro i _
    rw [heq i]
    refine (hsmall hγ Z i).1.trans (mul_le_mul_of_nonneg_right ?_
      ((Z.setting.backgroundRadii hf hJ hc).ρ₀_pos i).le)
    change 1 / 3 ≤ (8 / 9 : ℝ) / 2 * (1 - Q.β)
    linarith
  · intro i _
    rw [heq i]
    exact (hsmall hγ Z i).2.1

/-- **The explicit conditions along the runs**, Core `prop:chain-membership`(i), second
statement. Fix the constants before choosing `γ`, including any divisor `f ≥ 1` and the
numbers of `thm:background-field` at block size `L^eMc`. The same smallness of `γ` works at
every order `n + 1 ≤ k`, for every field of every term before and after the operation, every
`j ≤ n + 1` and every `X ∈ 𝐃_j`. This includes the sets of `def:other-terms` before cutting
by the support of the label. For an 𝐑-term use `CubeSystem.unionSites_mem_domainSites`
with `Cubes.IsConn.enlargeIter` at width 0 or 3. For a boundary term use
`Label.boundarySupport_mem_domainSites`. -/
theorem eventually_hasExplicitConditions_background (C : PreCouplingConstants L)
    (hC : C.toConstructionExponents.IsStageZero) (P : ZeroCouplingSetting G L)
    (eMc : ℕ) (O : OldTestsConstants) (Hc : HistoryPlaquetteConstants)
    (hf : 1 ≤ f) (hJ : 1 ≤ CJ) (hc : 0 < cE) (Kd : BackgroundFieldNumbers) :
    ∀ᶠ γ in 𝓝[>] (0 : ℝ), ∀ (hγ : C.IsSmallCoupling γ)
      (Z : (C.toParameterConstants γ hγ).ChainRunSetting G P eMc O Hc)
      (Q : PairSpaceParams N Z.setting.cubeSystem G), Q.β ≤ 1 / 4 →
      P.K.LayerGaugeCondition Q Kd eMc →
      ∀ (n : ℕ) (hn : n < Z.k), ∀ t ∈ Set.range (Z.density (n + 1) hn).term ∪
        Set.range (Z.setting.historyFresh Z.runData Z.run.β Z.run.x hn).term,
      ∀ y ∈ t.history, t.testFunction Z.runData.c y ≠ 0 →
      ∀ j ≤ n + 1, ∀ X ∈ Z.setting.cubeSystem.domainSites j,
        HasExplicitConditions Q t.label.Ω
          ((Z.setting.backgroundRadii hf hJ hc).scaledBy Q.β j
            ((Z.setting.backgroundRadii hf hJ hc).θ / 2)) j
          (PairOn.ofCurrent (Z.scales.spacing 0) Q.setting.hG (X ∩ t.label.support)
            (t.backgroundConfig y))
          (SupportField.restrict (X ∩ t.label.support) (t.backgroundField y)) := by
  filter_upwards [eventually_hasExplicitConditions_background_of_estimates C hC P eMc O Hc
    hf hJ hc (P.K.εStar_pos Kd eMc)] with γ he hγ Z Q hβ hG
  have hnum : Z.runData.HasPreCouplingNumbers P.K eMc O := Z.hasPreCouplingNumbers
  have hMc := Z.runData.c.L_mul_R₂_add_one_mul_M₁_le
  rw [hnum.R₂_eq, hnum.M₁_eq, hnum.eMc_eq] at hMc
  have heMc := Z.runData.c.eMc_add_two_le
  rw [hnum.eMc_eq] at heMc
  exact he hγ Z Q hβ (hG Z.runData.hL heMc hMc)

/-- **The minimiser formation along the runs**, Core `prop:chain-membership`(i), first
statement. At `B = 0` the background itself is the first representative. All content of
kind (i) of `def:evaluation-pairs` beyond the explicit conditions is assumed through
membership of the representative and its base in the given minimiser class.
The order `⊤` means that the formation uses no chain. -/
theorem eventually_isConstructionPair_background (C : PreCouplingConstants L)
    (hC : C.toConstructionExponents.IsStageZero) (P : ZeroCouplingSetting G L)
    (eMc : ℕ) (O : OldTestsConstants) (Hc : HistoryPlaquetteConstants)
    (hf : 1 ≤ f) (hJ : 1 ≤ CJ) (hc : 0 < cE) (Kd : BackgroundFieldNumbers) :
    ∀ᶠ γ in 𝓝[>] (0 : ℝ), ∀ (hγ : C.IsSmallCoupling γ)
      (Z : (C.toParameterConstants γ hγ).ChainRunSetting G P eMc O Hc)
      (Q : PairSpaceParams N Z.setting.cubeSystem G), Q.β ≤ 1 / 4 →
      P.K.LayerGaugeCondition Q Kd eMc →
      ∀ (n : ℕ) (hn : n < Z.k), ∀ t ∈ Set.range (Z.density (n + 1) hn).term ∪
        Set.range (Z.setting.historyFresh Z.runData Z.run.β Z.run.x hn).term,
      ∀ y ∈ t.history, t.testFunction Z.runData.c y ≠ 0 →
      ∀ j ≤ n + 1, ∀ X ∈ Z.setting.cubeSystem.domainSites j,
      ∀ 𝓚 : ConstructionClasses Z.setting.cubeSystem G,
        (PairOn.ofCurrent (Z.scales.spacing 0) Q.setting.hG (X ∩ t.label.support)
            (t.backgroundConfig y), SupportField.restrict (X ∩ t.label.support)
            (t.backgroundField y)) ∈ 𝓚.minimiser t.label.Ω j (X ∩ t.label.support) →
        IsConstructionPair Q t.label.supportDomains (Z.setting.backgroundRadii hf hJ hc)
          𝓚 ⊤ .minimiser t.label.Ω j (X ∩ t.label.support)
          (PairOn.ofCurrent (Z.scales.spacing 0) Q.setting.hG _ (t.backgroundConfig y))
          (SupportField.restrict _ (t.backgroundField y)) 0 ∧
        HasScaledConditions Q t.label.Ω (Z.setting.backgroundRadii hf hJ hc) .minimiser j
          (PairOn.ofCurrent (Z.scales.spacing 0) Q.setting.hG (X ∩ t.label.support)
            (t.backgroundConfig y)) (SupportField.restrict _ (t.backgroundField y)) 0 := by
  filter_upwards [eventually_hasExplicitConditions_background C hC P eMc O Hc hf hJ hc Kd]
    with γ he hγ Z Q hβ hG n hn t ht y hy hχ j hj X hX 𝓚 hr
  exact (he hγ Z Q hβ hG n hn t ht y hy hχ j hj X hX).minimiser_of_half hj
    (t.label.inter_support_mem_supportDomains hX) hr

end ParameterConstants.ChainRunSetting
end CoreLean.WilsonLoop
