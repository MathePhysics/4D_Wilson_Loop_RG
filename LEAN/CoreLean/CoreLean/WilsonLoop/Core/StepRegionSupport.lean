module

public import CoreLean.WilsonLoop.Core.DensityTermZones
public import CoreLean.WilsonLoop.Core.HistoryBareField
public import CoreLean.WilsonLoop.Core.LayerPlaquettes
public import CoreLean.WilsonLoop.Core.StepReferenceFamily
public import CoreLean.WilsonLoop.Core.TermStepIdentity

/-!
# The support of a step and the regularity of the data on it

Core, `thm:step-identity`, `lem:step-term`: the setting of a step for a term of a density is formed on a support `W(Ω_{n+1})`. For `n ≥ 1` it is the set `W⁺` of the term, which a step does not change;
for `n = 0` it is `Ω_1^∼`, formed with the cubes of `𝗋_1`, on which the tests of the step make the datum `V_0` regular.

## Main definitions

* `Label.regionSupport`: the support `W(Ω_{n+1})`.
* `MinimiserConstants.IsReferenceConst`, `MinimiserConstants.IsBoundaryDefinedConst`: the numbers of `exists_forall_hasReferenceFamilies` and of `exists_isBoundaryDefinedConst`.

## Main statements

* `HistoryTests.StepTestsPass.plaqDev_le`: where the tests of a step pass, the plaquettes of `V_n` with a corner in `Ω^∼_{n+1}` are at most `2ε_n`.
* `CoreTerm.dataRegularAtStep_zero`: the data of a term of the order `0` are regular where the tests of the step pass.
* `CoreTerm.bareRegular`: the bare field of a term is regular near the first region of small fields.
* `CoreTerm.isStepGaugeInvariant_of_setting`: the exponent of a term is invariant under the gauge transformations of the step.

## References

* Core, `lem:old-tests`(i), `thm:step-identity`, `lem:step-term`, `def:density`(i).
-/

@[expose] public section

open scoped ENNReal NNReal Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

namespace WilsonLoop

open Cubes CubeGrid Finset

variable {N : ℕ} [NeZero N] {C : CubeSystem} {G : GaugeGroup N} [CompactSpace G.carrier]

namespace Label

variable {n : ℕ} (ℓ : Label C n) {hk : n < C.k}

/-- **The support of a step with the new domain `Ω`** (Core, `thm:step-identity`): the set `W⁺` of the label for `n ≥ 1`, and `Ω^∼`, formed with the cubes of `𝗋_1`, for `n = 0`. -/
def regionSupport (hLR : 27 < 8 * C.L * C.R (n + 1)) {eM₁ R₂ : ℕ} (heM₁ : eM₁ ≤ C.mT + C.k) (h1 : eM₁ ≤ C.eM) (h2 : R₂ * C.L ^ eM₁ ≤ C.M) (Ω : ℓ.newRegions hk) :
    (ℓ.stepSeq hLR Ω).Support eM₁ heM₁ R₂ where
  sites := if n = 0 then (C.r (n + 1) hk).unionSites (enlarge ↑Ω) else ℓ.supportPlus
  isUnion := by
    split_ifs with h0
    · exact (isUnion_unionSites _).of_dvd (Scales.grid_side_dvd _ _ (by omega))
    · exact (ℓ.supportPlusSupport heM₁ h1 h2).isUnion
  mem_of_dinf_le x y hy h := by
    have h3 : R₂ * C.L ^ eM₁ * C.L ≤ C.M * C.L := Nat.mul_le_mul_right _ h2
    split_ifs with h0
    · subst h0
      have hy' : y ∈ (C.r 1 hk).unionSites (Ω : Finset _) := by
        have e := ℓ.stepSeq_Ω_succ (hLR := hLR) Ω
        rw [← e]; exact hy
      refine mem_unionSites.2 (mem_enlarge.2 ⟨_, mem_unionSites.1 hy', near_of_dinf_le_mul_side ?_⟩)
      rw [Blocks.dinf_comm, one_mul, C.r_side, pow_one]
      exact h.trans (h3.trans (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (pow_pos C.L_pos _))))
    · have hy' : y ∈ ℓ.Ω 1 := by
        rw [← ℓ.stepSeq_Ω_of_ne (hLR := hLR) Ω (by omega : 1 ≠ n + 1)]; exact hy
      exact ℓ.mem_supportPlus_of_dinf_le hy' (h.trans (h3.trans (Nat.le_mul_of_pos_left _ two_pos)))

variable {hLR : 27 < 8 * C.L * C.R (n + 1)} {eM₁ R₂ : ℕ} {heM₁ : eM₁ ≤ C.mT + C.k} {h1 : eM₁ ≤ C.eM} {h2 : R₂ * C.L ^ eM₁ ≤ C.M} {Ω : ℓ.newRegions hk}

theorem regionSupport_sites_zero (h0 : n = 0) : (ℓ.regionSupport hLR heM₁ h1 h2 Ω).sites = (C.r (n + 1) hk).unionSites (enlarge ↑Ω) := ite_eq_left h0

theorem regionSupport_sites_pos (h0 : n ≠ 0) : (ℓ.regionSupport hLR heM₁ h1 h2 Ω).sites = ℓ.supportPlus := ite_eq_right h0

/-- The neighbourhood `Ω^∼` lies in the old region `Λ_n`. -/
theorem unionSites_enlarge_newRegion_subset_Λ : (C.r (n + 1) hk).unionSites (enlarge (Ω : Finset _)) ⊆ ℓ.Λ n := by
  obtain ⟨P, -, Q, -, hPQ⟩ := Label.mem_newRegions.1 Ω.2
  rw [← hPQ]
  exact ℓ.unionSites_enlarge_newΩ_subset_Λ hk (P := P) (Q := Q)

/-- The old region `Λ_n` lies in `W⁺`. -/
theorem Λ_subset_supportPlus : ℓ.Λ n ⊆ ℓ.supportPlus := fun x hx => by
  rcases Nat.eq_zero_or_pos n with h0 | hn
  · rw [ℓ.supportPlus_of_ord_eq_zero h0]; exact mem_univ x
  · refine ℓ.mem_supportPlus_of_dinf_le (y := x) (ℓ.toDomainSeq.Ω_anti hn (ℓ.Λ_subset_Ω n hx)) ?_
    rw [Blocks.dinf_self]; exact Nat.zero_le _

theorem regionSupport_subset : (ℓ.regionSupport hLR heM₁ h1 h2 Ω).sites ⊆ ℓ.supportPlus := by
  by_cases h0 : n = 0
  · rw [ℓ.supportPlus_of_ord_eq_zero h0]; exact subset_univ _
  · rw [ℓ.regionSupport_sites_pos h0]

theorem enlarge_subset_regionSupport : (C.r (n + 1) hk).unionSites (enlarge (Ω : Finset _)) ⊆ (ℓ.regionSupport hLR heM₁ h1 h2 Ω).sites := by
  by_cases h0 : n = 0
  · rw [ℓ.regionSupport_sites_zero h0]
  · rw [ℓ.regionSupport_sites_pos h0]
    exact ℓ.unionSites_enlarge_newRegion_subset_Λ.trans ℓ.Λ_subset_supportPlus

theorem stepOuter_subset_regionSupport : ℓ.stepOuter Ω ⊆ (ℓ.regionSupport hLR heM₁ h1 h2 Ω).sites := by
  unfold stepOuter
  by_cases h0 : n = 0
  · rw [ite_eq_left h0, ℓ.regionSupport_sites_zero h0, enlargeIter_one]
  · rw [ite_eq_right h0, ℓ.regionSupport_sites_pos h0]
    exact ℓ.Λ_subset_supportPlus

/-- **The set `W⁺` of the label of the step lies in the support of the step.** -/
theorem step_supportPlus_subset_regionSupport (hR : 3 ≤ C.R (n + 1)) (σ : ℓ.StepChoice hk) (hσ : σ.region = Ω) : (ℓ.step σ hLR).supportPlus ⊆ (ℓ.regionSupport hLR heM₁ h1 h2 Ω).sites := by
  subst hσ
  by_cases h0 : n = 0
  · rw [ℓ.regionSupport_sites_zero h0]
    subst h0
    intro x hx
    rw [(ℓ.step σ hLR).supportPlus_of_one_le le_rfl, mem_unionSites, mem_enlargeIter] at hx
    obtain ⟨c, hc, hcx⟩ := hx
    have hy : (C.pi 1 hk).cubeOf ((C.pi 1 hk).centre c) = c := (C.pi 1 hk).cubeOf_centre c
    have hyΩ : (C.pi 1 hk).centre c ∈ (ℓ.step σ hLR).Ω 1 := mem_inner.1 hc (mem_sites.2 hy)
    rw [ℓ.step_Ω_succ σ hLR] at hyΩ
    refine mem_unionSites.2 (mem_enlarge.2 ⟨_, mem_unionSites.1 hyΩ, near_of_dinf_le_mul_side ?_⟩)
    have h3 := (C.pi 1 hk).dinf_lt_of_near (x := (C.pi 1 hk).centre c) (y := x) (r := 2) (hy.symm ▸ hcx)
    rw [C.pi_side] at h3
    rw [C.r_side, one_mul]
    exact h3.le.trans ((le_of_eq (mul_comm _ _)).trans ((Nat.mul_le_mul_left _ hR).trans_eq (mul_right_comm _ _ _)))
  · rw [ℓ.regionSupport_sites_pos h0, ℓ.step_supportPlus σ hLR (Nat.one_le_iff_ne_zero.2 h0)]

end Label

/-! ### The tests of a step -/

/-- **Where the tests of a step pass, the plaquettes of `V_n` with a corner in `Ω^∼_{n+1}` are at most `2ε_n`** (Core, `lem:old-tests`(i)). -/
theorem HistoryTests.StepTestsPass.plaqDev_le {H : HistoryTests C G} {O : OldTestsConstants} {eM₁ R₂ : ℕ} {B₃ : ℝ} (hO : O.Holds H eM₁ R₂ B₃) {n : ℕ} {hk : n < C.k} (hnum : H.OldTestsNumbers O n)
    (hM₁ : H.cubeTest.M₁ ≤ C.L ^ H.cubeTest.eMc) (ha₀ : 0 ≤ H.cubeTest.a₀v) (hc : H.cubeTest.a₀v ≤ regAvgSmallConst G H.cubeTest.r C.L) {ℓ : Label C n} {σ : ℓ.StepChoice hk}
    {Vn : GField G (C.cellNum n)} (hT : H.StepTestsPass ℓ σ Vn) {p : Site (C.cellNum n) × Fin 4 × Fin 4} (hp : p.2.1 ≠ p.2.2) {x : Site C.size}
    (hx : x ∈ DomainSeq.plaqCornerSites n hk.le p) (hxE : x ∈ (C.r (n + 1) hk).unionSites (enlarge (σ.region : Finset _))) : (plaqDev Vn p : ℝ) ≤ 2 * (H.ε n).toReal := by
  have hEU : (C.s n hk.le).IsUnion ((C.r (n + 1) hk).unionSites (enlarge (σ.region : Finset _))) := (isUnion_unionSites _).of_dvd (CubeSystem.s_side_dvd_r_of_le n.le_succ hk)
  have hεR : H.ε n = ENNReal.ofReal (H.ε n).toReal := (ENNReal.ofReal_toReal hnum.ε_ne_top).symm
  have hR20 : 20 ≤ C.R n := (by norm_num : 20 ≤ 50).trans (hnum.fifty_le_R.trans (Nat.pow_le_pow_right C.L_pos (C.eR_succ_le n hk)))
  have hdist : ∀ y ∈ DomainSeq.plaqCornerSites n hk.le p, Blocks.dinf x y ≤ C.L ^ n := fun y hy => by
    have hex : ∀ z ∈ DomainSeq.plaqCornerSites n hk.le p, ∃ u, z = (C.cells n hk.le).centre u := fun z hz => by
      simp only [DomainSeq.plaqCornerSites, mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl | rfl | rfl <;> exact ⟨_, rfl⟩
    obtain ⟨u, rfl⟩ := hex x hx
    obtain ⟨v, rfl⟩ := hex y hy
    have h1 := DomainSeq.touch_of_mem_plaqCornerSites hp hx hy
    exact (Scales.dinf_centre_cells hk.le u v).trans_le ((Nat.mul_le_mul_left _ h1).trans_eq (mul_one _))
  have hM₂R : C.L ^ n ≤ C.M₂ * C.R n * C.L ^ n := Nat.le_mul_of_pos_left _ (Nat.mul_pos (pow_pos C.L_pos _) (by omega))
  have hcor : DomainSeq.plaqCornerSites n hk.le p ⊆ cubeSupport C n hk.le ((C.s n hk.le).cubeOf x) 1 := fun y hy => by
    by_contra hn
    have h1 := distGE_unionSites_enlargeIter (C.m n hk.le) (refine (C.m n hk.le) (C.s n hk.le) {(C.s n hk.le).cubeOf x}) 0 1 x
      (sites_subset_cubeSupport n hk.le _ 0 (mem_sites_cubeOf x)) y (mem_compl.2 hn)
    have h2 := hdist y hy
    have h3 : 0 < C.L ^ n := pow_pos C.L_pos _
    rw [C.m_side, one_mul] at h1
    omega
  exact CubeTestParams.plaqDev_le_of_plaquetteTest_le hnum.eMc_le_eM₂ hM₁ hR20 ENNReal.toReal_nonneg ha₀ hc
    ((hO.plaquetteTest_le n hk ℓ σ Vn hnum hT _ (mem_inner.2 (hEU x hxE))).trans_eq hεR) hcor

/-! ### The numbers of the reference families and of the boundary fields -/

namespace MinimiserConstants

variable {r : ℝ} {L : ℕ} (K : MinimiserConstants G r L) (hr : G.IsLogRadius r) (hG : G.LieInput)

/-- **The number below which the reference families exist** (`exists_forall_hasReferenceFamilies`). -/
def IsReferenceConst (c : ℝ) : Prop :=
  ∀ {eMc : ℕ} {C : CubeSystem} (H : HistoryTests C G), H.MinimiserSetting K hr hG eMc → H.UsesMeanTransports →
    ∀ {n : ℕ} (ℓ : Label C n) {hk : n < C.k} (hLR : 27 < 8 * C.L * C.R (n + 1)) (Ω : ℓ.newRegions hk) {heM₁ : K.eM₁ ≤ C.mT + C.k}
      (W : (ℓ.stepSeq hLR Ω).Support K.eM₁ heM₁ K.R₂) (V : Data G C.toScales) {ε : ℝ} (Vo : GField G (C.cellNum n)), H.newDataConstant ε ≤ c →
      H.IsStepReferenceFamily ℓ hLR Ω W.sites V ε Vo

theorem exists_isReferenceConst [ConnectedSpace G.carrier] (L : ℕ) : ∃ e₀ R₀ : ℕ, ∀ K : MinimiserConstants G r L, ∃ c > (0 : ℝ), e₀ ≤ K.eM₁ → R₀ ≤ K.R₂ → K.IsReferenceConst hr hG c :=
  HistoryTests.exists_isStepReferenceFamily hr hG L

/-- **The number below which the boundary fields of a formation are defined at the minimiser of its label** (Core, `def:boundary-field`, `def:density`(i)): for data which are regular with a constant
`ε ≤ ε₀` on a support `W` and near `Ω_1` in the set `𝖸` of the first step, the boundary fields of every formation of the label are defined at the minimiser for the data in the axial gauge. -/
def IsBoundaryDefinedConst (eMc : ℕ) (ε₀ : ℝ) : Prop :=
  ∀ {C : CubeSystem}, C.L = L → ∀ P : BoundaryParams C G, P.r = r → P.eMc = eMc → P.M₁ = K.M₁ → P.a₀v = K.a₀v → P.a₁v = K.a₁v → ∀ {n : ℕ} {ℓ : Label C n} (f : ℓ.Formation)
    {W : Finset (Site C.size)}, ℓ.toDomainSeq.ContainsLayerBlocks W → ℓ.toDomainSeq.ContainsΩOneBonds W → MinimalOrbit P.hr ℓ.toDomainSeq W P.hG P.a₀v P.a₁v K.B₃ →
    (∀ x ∈ ℓ.Ω 1, ∀ z, Touch x z → z ∈ W) → ∀ {𝔱 : TransportRule G C.toScales} {V : Data G C.toScales} {ε : ℝ}, 0 ≤ ε → ε ≤ ε₀ → IsRegularData P.hr ℓ.toDomainSeq W V ε →
    (∀ p ∈ plaquettesIn (f.stepSets 1 \ ℓ.Ω 1), (plaqDev V.background p : ℝ) ≤ ε) →
    f.IsBoundaryDefined P ((axialMinimiser P.hr ℓ.toDomainSeq W P.hG 𝔱 P.a₀v P.a₁v V).extend V.background)

theorem exists_isBoundaryDefinedConst (hK : K.IsMinimalOrbit hr hG) : ∃ eMc₀ : ℕ, ∀ eMc, eMc₀ ≤ eMc → ∃ ε₀ : ℝ, 0 < ε₀ ∧ K.IsBoundaryDefinedConst eMc ε₀ := by
  obtain ⟨eMc₀, H⟩ := exists_isBoundaryDefined hr hG L K hK
  refine ⟨eMc₀, fun eMc heMc => ?_⟩
  obtain ⟨c₀, hc₀, H⟩ := H eMc heMc
  have hN : (1 : ℝ) ≤ N := by exact_mod_cast NeZero.one_le
  have hB : 0 < K.B₃ + 1 := by linarith only [K.one_le_B₃]
  have hsq : 0 < Real.sqrt N := Real.sqrt_pos.2 (one_pos.trans_le hN)
  have hq1 : 0 < 14 * N * (K.B₃ + 1) := by positivity
  have hq2 : 0 < 48 * (Real.sqrt N * (K.B₃ + 1)) := by positivity
  refine ⟨min K.a₁v (min (c₀ / (14 * N * (K.B₃ + 1))) (1 / (48 * (Real.sqrt N * (K.B₃ + 1))))), lt_min K.a₁v_pos (lt_min (div_pos hc₀ hq1) (div_pos one_pos hq2)), ?_⟩
  intro C hCL P hPr hPe hPM hPa₀ hPa₁ n ℓ f W hWL hW₁ hO hW 𝔱 V ε hε hεc hreg hbare
  have h1 : ε ≤ P.a₁v := (hεc.trans (min_le_left _ _)).trans_eq hPa₁.symm
  have h2 := (le_div_iff₀ hq1).1 ((hεc.trans (min_le_right _ _)).trans (min_le_left _ _))
  have h3 := (le_div_iff₀ hq2).1 ((hεc.trans (min_le_right _ _)).trans (min_le_right _ _))
  have hB₃ : 0 ≤ K.B₃ * ε := mul_nonneg (zero_le_one.trans K.one_le_B₃) hε
  have hE : 0 ≤ 14 * N * (K.B₃ * ε + ε) := by positivity
  refine H hCL P hPr hPe hPM hPa₀ hPa₁ hE (le_trans (le_of_eq (by ring)) h2) f fun i _ => ?_
  refine restrict_extend_mem_regularFields (hr := P.hr) P.hG hB₃ hε (axialMinimiser_mem_regularFields C.two_mul_L_le_mul_pow_eM hWL hW₁ hO hε h1 hreg)
    (isMinimal_axialMinimiser C.two_mul_L_le_mul_pow_eM hWL hW₁ hO (hε.trans h1) (hreg.mono h1)).1.2 hW (fun p hp => ?_) (by
      rw [le_div_iff₀ (by norm_num)]
      exact le_trans (le_of_eq (by ring)) h3)
  -- the plaquettes off `Ω_1` are those of the first step
  have h4 := Finset.mem_sdiff.1 ((mem_plaquettesIn.1 hp).2 (mem_plaqCorners_self _ _ _))
  rcases Nat.lt_trichotomy i 1 with hi | rfl | hi
  · obtain rfl : i = 0 := by omega
    rw [f.stepSets_zero] at h4
    exact absurd h4.1 (Finset.notMem_empty _)
  · exact hbare p hp
  · exact absurd (f.stepSets_subset_Ω_one hi h4.1) h4.2

/-- The boundary fields of a formation of a label of the order `0` are defined at every field: there is no step. -/
theorem _root_.CoreLean.WilsonLoop.Label.Formation.isBoundaryDefined_of_ord_eq_zero {C : CubeSystem} (P : BoundaryParams C G) {n : ℕ} {ℓ : Label C n} (f : ℓ.Formation) (F : GField G C.size) (h0 : n = 0) :
    f.IsBoundaryDefined P F := by
  induction f with
  | zero => exact trivial
  | step => exact absurd h0 (Nat.succ_ne_zero _)
  | operation _ _ _ ih => exact ih h0

/-- **The boundary fields of a term are defined at its background**, if its data are regular on `W⁺` and its bare field is regular near `Ω_1`. -/
theorem IsBoundaryDefinedConst.backgroundField {eMc : ℕ} {ε₀ : ℝ} (hK : K.IsBoundaryDefinedConst eMc ε₀) {C : CubeSystem} (hCL : C.L = L) {n : ℕ} (t : CoreTerm C G n) (c : DensityConstants C G)
    (hcr : c.boundaryParams.r = r) (hce : c.boundaryParams.eMc = eMc) (hcM : c.boundaryParams.M₁ = K.M₁) (hca₀ : c.a₀v = K.a₀v) (hca₁ : c.a₁v = K.a₁v) {𝔱 : TransportRule G C.toScales}
    (hax : t.HasAxialBackground c 𝔱) (hWL : t.label.toDomainSeq.ContainsLayerBlocks t.label.supportPlus) (hO : MinimalOrbit c.hr t.label.toDomainSeq t.label.supportPlus c.hG c.a₀v c.a₁v K.B₃)
    {ε : ℝ} (hε : 0 ≤ ε) (hε₀ : ε ≤ ε₀) (hdat : 1 ≤ n → t.DataRegular c ε) (hbare : 1 ≤ n → t.BareRegular c ε) (x : t.Field) (hx : x ∈ t.history) (hx0 : t.testFunction c x ≠ 0) :
    t.formation.IsBoundaryDefined c.boundaryParams (t.backgroundField x) := by
  rcases Nat.eq_zero_or_pos n with hn | hn
  · exact t.formation.isBoundaryDefined_of_ord_eq_zero _ _ hn
  · rw [t.backgroundField_eq, hax.background_eq_axialMinimiser hWL hO hn x]
    exact hK hCL c.boundaryParams hcr hce hcM hca₀ hca₁ t.formation hWL t.label.containsΩOneBonds_supportPlus hO (fun y hy z hz => t.label.mem_supportPlus_of_touch hn hy hz) hε hε₀
      (hdat hn x hx hx0) (hbare hn x hx hx0)

end MinimiserConstants

/-! ### The data and the exponent of a term -/

/-- The bound of the bare plaquettes which meet a set `Y` and have no corner in `Z`, for the plaquettes in `Y \ Z` of the datum of the layer `0` on the lattice of the label. -/
theorem plaqDev_background_le_of_corners {V : Data G C.toScales} {Y Z : Finset (Site C.size)} {ε : ℝ}
    (H : ∀ p : Site (C.cellNum 0) × Fin 4 × Fin 4, p.2.1 ≠ p.2.2 → (∃ y ∈ DomainSeq.plaqCornerSites 0 (Nat.zero_le C.k) p, y ∈ Y) →
      (∀ y ∈ DomainSeq.plaqCornerSites 0 (Nat.zero_le C.k) p, y ∉ Z) → (plaqDev (V 0) p : ℝ) ≤ ε) : ∀ p ∈ plaquettesIn (Y \ Z), (plaqDev V.background p : ℝ) ≤ ε := by
  rintro ⟨y, μ, ν⟩ hp
  obtain ⟨hμ, hsub⟩ := mem_plaquettesIn.1 hp
  have hcor : DomainSeq.plaqCornerSites 0 (Nat.zero_le C.k) (y.cast C.cellNum_zero.symm, μ, ν) = plaqCorners y μ ν :=
    congrArg₂ insert (C.centre_cells_zero_cast y) (congrArg₂ insert (C.centre_cells_zero_cast_add_unit y μ) (congrArg₂ insert (C.centre_cells_zero_cast_add_unit y ν) (congrArg singleton
      ((congrArg (fun z : Site (C.cellNum 0) => (C.cells 0 (Nat.zero_le _)).centre (z + unit (C.cellNum 0) ν)) (Site.cast_add_unit C.cellNum_zero.symm y μ).symm).trans (C.centre_cells_zero_cast_add_unit _ ν)))))
  have h1 := H (y.cast C.cellNum_zero.symm, μ, ν) (ne_of_lt hμ) ⟨y, hcor ▸ mem_plaqCorners_self y μ ν, (Finset.mem_sdiff.1 (hsub (mem_plaqCorners_self y μ ν))).1⟩
    fun z hz => (Finset.mem_sdiff.1 (hsub (hcor ▸ hz))).2
  have h2 := plaqDev_cast_apply_cast (e := C.cellNum_zero) (V 0) (y.cast C.cellNum_zero.symm) μ ν
  rw [Site.cast_cast_symm] at h2
  exact (congrArg NNReal.toReal h2).trans_le h1

namespace CoreTerm

variable {n : ℕ} {t : CoreTerm C G n} {c : DensityConstants C G} {D : DensityCouplings N C} {S : DensitySpaces N C} {O : OldTestsConstants}

/-- **The data of a term of the order `0` are regular where the tests of the step pass** (Core, `thm:step-identity`, `lem:old-tests`(i)), on supports which lie in `Ω_1^∼`. -/
theorem dataRegularAtStep_zero (hS : c.historyTests.MinimiserSetting c.minimiser c.hr c.hG c.eMc) (hO : c.minimiser.IsOldTestsConstants c.hr c.hG c.eMc O) {hk : n < C.k} (h0 : n = 0)
    (hnum : c.historyTests.OldTestsNumbers O n) {W : t.label.newRegions hk → Finset (Site C.size)} (hW : ∀ Ω, W Ω ⊆ (C.r (n + 1) hk).unionSites (enlarge (Ω : Finset _))) {ε₁ : ℝ}
    (hε : 2 * (c.historyTests.ε n).toReal ≤ ε₁) : t.DataRegularAtStep c W ε₁ := by
  intro x _ _ σ hT j hj p hp hpW
  subst h0
  obtain ⟨hp0, ⟨y, hy, hyΩ⟩, -⟩ := t.label.toDomainSeq.mem_layerPlaquettes.1 hp
  obtain rfl : j = 0 := by
    by_contra hj0
    have h1 : y ∈ t.label.Ω j := hyΩ
    rw [t.label.Ω_of_lt j (Nat.pos_of_ne_zero hj0)] at h1
    exact notMem_empty _ h1
  exact (hT.plaqDev_le (hS.holds hO) hnum c.M₁_le c.minimiser.a₀v_pos.le c.minimiser.a₀v_le_regAvgSmallConst (ne_of_lt hp0) hy (hW σ.region (hpW hy))).trans hε

/-- **The bare field of a term is regular near the first region of small fields.** -/
theorem bareRegular (ht : t.IsDensityTerm c D S) (hS : c.historyTests.MinimiserSetting c.minimiser c.hr c.hG c.eMc) (hO : c.minimiser.IsOldTestsConstants c.hr c.hG c.eMc O)
    (hnum : c.historyTests.OldTestsNumbers O 0) {ε : ℝ} (hε : 2 * (c.historyTests.ε 0).toReal ≤ ε) : t.BareRegular c ε := by
  intro x hx _
  exact plaqDev_background_le_of_corners fun p hp h1 h2 => (Label.Formation.HasHistory.plaqDev_zero_le (hS.holds hO) hnum c.M₁_le c.minimiser.a₀v_pos.le c.minimiser.a₀v_le_regAvgSmallConst
    t.formation (ht.hasHistory_of_mem x hx) hp h1 h2).trans hε

/-- **The exponent of a term is invariant under the gauge transformations of the step** (Core, `lem:step-term`), in the setting of `thm:minimiser`: the background is the axial minimiser of the
data, and the boundary fields are defined at it. -/
theorem isStepGaugeInvariant_of_setting (ht : t.IsDensityTerm c D S) (hE : ∀ j (hj : j ≤ C.k), 1 ≤ j → j ≤ n → (D.E j hj).IsRegular G (S.regularPairs c j hj) c.E₀ c.κ)
    (hEc : ∀ j (hj : j ≤ C.k), 1 ≤ j → j ≤ n → (D.Ec j hj).IsRegularAlong G (S.derivedOver j hj) (c.Ec j) c.κ) {f : t.ComponentForm} (hf : f.StateLocal)
    (hax : t.HasAxialBackground c c.historyTests.𝔱) (hS : c.historyTests.MinimiserSetting c.minimiser c.hr c.hG c.eMc) (hO : c.minimiser.IsOldTestsConstants c.hr c.hG c.eMc O)
    (hnum : c.historyTests.OldTestsNumbers O 0) {ε ε₀ : ℝ} (hK : c.minimiser.IsBoundaryDefinedConst c.eMc ε₀) (hε : 0 ≤ ε) (hε₀ : ε ≤ ε₀) (hε₁ : ε ≤ c.a₁v)
    (hbare : 2 * (c.historyTests.ε 0).toReal ≤ ε) (hreg : 1 ≤ n → t.DataRegular c ε) (hk : n < C.k) : f.IsStepGaugeInvariant c D hk := by
  have heM : c.minimiser.eM₁ ≤ C.eM := (c.minimiser.eM₁_le_of_mul_le hS.R₂_mul_M₁_le).trans ((Nat.le_add_right _ 2).trans c.eMc_add_two_le)
  have hRM : c.minimiser.R₂ * C.L ^ c.minimiser.eM₁ ≤ C.M := hS.R₂_mul_M₁_le.trans (Nat.pow_le_pow_right C.L_pos ((Nat.le_add_right _ 2).trans c.eMc_add_two_le))
  have hyp := hS.minimiserHyp hS.eMc_le_eM t.label.toDomainSeq (t.label.supportPlusSupport hS.eM₁_le heM hRM)
  exact ht.isStepGaugeInvariant hE hEc hf hax hyp.containsLayerBlocks hyp.minimalOrbit (fun hn x hx hχ => (hreg hn x hx hχ).mono hε₁)
    (hK.backgroundField _ rfl t c rfl rfl rfl rfl rfl hax hyp.containsLayerBlocks hyp.minimalOrbit hε hε₀ hreg fun _ => bareRegular ht hS hO hnum hbare) hk

end CoreTerm

end WilsonLoop

end CoreLean

end
