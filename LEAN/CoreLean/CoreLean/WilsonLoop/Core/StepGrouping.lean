module

public import CoreLean.WilsonLoop.Core.StepGaugeFixing
public import CoreLean.WilsonLoop.Core.StepTests
public import CoreLean.WilsonLoop.Core.StepTestsPass
public import CoreLean.WilsonLoop.ForMathlib.Algebra.BigOperators.PowersetBiUnion

@[expose] public section

/-!
# The grouping of the step by the new region — the first part of `thm:step-identity`

The proof of `thm:step-identity` (Core) inserts into `∫ f(M(V_n)) χ_n(Ω_n) Φ(V_n) dV_n` the
decomposition of unity of the plaquette tests (over `𝖯`), the gauge fixing at the points `𝖯¹`, and
the decomposition of unity of the deviation tests (over `𝖰`), and collects the pairs `(𝖯, 𝖰)` with
the same region `Ω_{n+1}` of `eq:new-omega`.

## Main statements

* `Label.containsBondsAt_haarBonds`: the gauge fixing does not touch the bonds with an end in a
  relic region.
* `HistoryTests.sum_pairs_eq_sum_newRegions`: the grouping, at every pair of fields.
* `HistoryTests.StepIdentitySetting.integral_labelTest_eq_sum_grouped`: the integral is the sum
  over the regions of the integrals with the weight `groupedWeight`,
  `χ_{n+1}(Ω) χ'_n(Ω) z_n^{-(L⁴-1)#Γ} χ_Ax(Γ) e^{-g_n⁻² 𝐆(Γ)} ζ(Ω^c)`, `Γ = Ω^{(n+1)}`.

## References

* Core, `thm:step-identity`, proof, "The plaquettes of the new field", "The gauge fixing", "The
  deviation from the reference field", "The grouping by the new region".
-/

open Finset MeasureTheory

open scoped ENNReal Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

namespace WilsonLoop

open Cubes CubeGrid GaugeGroup GaugeGroup.LieSpace

variable {N : ℕ}

/-! ### The factors are products over the cubes and the points -/

/-- A soft term splits off the soft test functions of a set `t` of passed cubes. -/
theorem softTerm_eq_softProduct_mul_sdiff {ι : Type*} [DecidableEq ι] (κ : ℝ) (τ : ℝ≥0∞)
    (f : ι → ℝ≥0∞) {s P t : Finset ι} (ht : t ⊆ s) (hP : Disjoint t P) :
    softTerm κ τ f s P = softProduct κ τ f t * softTerm κ τ f (s \ t) (P \ t) := by
  have h1 : P \ t = P := sdiff_eq_self_of_disjoint hP.symm
  have h2 : s \ P = t ∪ ((s \ t) \ P) := by
    ext i
    simp only [mem_sdiff, mem_union]
    refine ⟨fun h ↦ ?_, fun h ↦ h.elim (fun hi ↦ ⟨ht hi, disjoint_left.1 hP hi⟩) fun hi ↦ ⟨hi.1.1, hi.2⟩⟩
    by_cases hi : i ∈ t
    · exact Or.inl hi
    · exact Or.inr ⟨⟨h.1, hi⟩, h.2⟩
  have h3 : Disjoint t ((s \ t) \ P) :=
    disjoint_left.2 fun i hi hi' ↦ (mem_sdiff.1 (mem_sdiff.1 hi').1).2 hi
  rw [h1, softTerm_eq_softProduct_mul, softTerm_eq_softProduct_mul, h2, softProduct_union _ _ _ h3,
    mul_assoc]

namespace TransportRule

variable {G : GaugeGroup N} {S : Scales} (𝔱 : TransportRule G S) {n : ℕ} {hn : n + 1 ≤ S.k}

/-- **The weight of the gauge fixing is multiplicative** in the set of the points. -/
theorem gaugeFixingWeight_union [CompactSpace G.carrier] (g ε : ℝ)
    {P Q : Finset (S.cells (n + 1) hn).Idx} (h : Disjoint P Q) (V : GField G (S.cellNum n)) :
    𝔱.gaugeFixingWeight n hn g ε (P ∪ Q) V =
      𝔱.gaugeFixingWeight n hn g ε P V * 𝔱.gaugeFixingWeight n hn g ε Q V := by
  have hu : S.offCentrePoints n hn (P ∪ Q) = S.offCentrePoints n hn P ∪ S.offCentrePoints n hn Q := by
    ext z
    simp only [Scales.mem_offCentrePoints, mem_union, or_and_right]
  have hd : Disjoint (S.offCentrePoints n hn P) (S.offCentrePoints n hn Q) :=
    disjoint_left.2 fun z hz hz' ↦ disjoint_left.1 h (Scales.mem_offCentrePoints.1 hz).1
      (Scales.mem_offCentrePoints.1 hz').1
  unfold gaugeFixingWeight axialCutoff gaugeFixingFunction
  rw [hu, prod_union hd, sum_union hd, card_union_of_disjoint h, mul_add, pow_add, mul_inv, mul_add,
    Real.exp_add]
  ring

end TransportRule

/-! ### The gauge fixing does not touch the relic regions -/

namespace Label

variable {C : CubeSystem} {n : ℕ} (ℓ : Label C n) (hk : n < C.k)

/-- **The bonds at the points of the gauge fixing are Haar distributed** (Core, the proof of
`thm:step-identity`): the blocks of the points of `T^{(n+1)}` in `𝕋 \ Z'^{∼5}_n` lie in `Λ_n`, at a
distance of more than `a_n` from `Z_n`, which contains the relic regions of the scale `n`. -/
theorem containsBondsAt_haarBonds (P : Finset (C.s (n + 1) hk).Idx) :
    GField.ContainsBondsAt ℓ.haarBonds
      (C.offCentrePoints n hk (ℓ.gaugePoints hk P) : Set (Site (C.cellNum n))) := by
  have hZ := (C.r (n + 1) hk).distGE_unionSites (r := 5) (X := (enlargeIter 5 (ℓ.Zp hk))ᶜ)
    (Y := ℓ.Zp hk) fun c hc c' hc' h ↦ (mem_compl.1 hc) (mem_enlargeIter.2 ⟨c', hc', h.symm⟩)
  have hd : DistGE (C.L ^ n + 1) ((C.r (n + 1) hk).unionSites (enlargeIter 5 (ℓ.Zp hk))ᶜ) (ℓ.Z n) := by
    refine hZ.mono ?_ Subset.rfl (ℓ.Z_subset_unionSites_Zp hk)
    rw [C.r_side hk]
    have h1 := C.L_pos
    have hM : 1 ≤ C.M := Nat.one_le_iff_ne_zero.2 (by simp [CubeSystem.M]; omega)
    have hR : 1 ≤ C.R (n + 1) := Nat.one_le_iff_ne_zero.2 (by simp [CubeSystem.R]; omega)
    have h2 : C.L ^ n < C.L ^ (n + 1) :=
      Nat.pow_lt_pow_right (by have := C.three_le_L; omega) n.lt_succ_self
    have h3 : C.L ^ (n + 1) ≤ C.M * C.R (n + 1) * C.L ^ (n + 1) :=
      Nat.le_mul_of_pos_left _ (by positivity)
    exact (Nat.succ_le_of_lt h2).trans (h3.trans (Nat.le_mul_of_pos_left _ (by norm_num)))
  -- the points of the blocks lie in the region
  have hpt : ∀ z ∈ C.offCentrePoints n hk (ℓ.gaugePoints hk P), (C.cells n hk.le).centre z ∈
      (C.r (n + 1) hk).unionSites (enlargeIter 5 (ℓ.Zp hk))ᶜ := fun z hz ↦ by
    have h1 := ℓ.mem_gaugePoints_empty.1 (ℓ.gaugePoints_subset_gaugePoints_empty P
      (Scales.mem_offCentrePoints.1 hz).1)
    have hU : (C.cells (n + 1) hk).IsUnion ((C.r (n + 1) hk).unionSites (enlargeIter 5 (ℓ.Zp hk))ᶜ) :=
      (isUnion_unionSites _).of_dvd (C.cells_side_dvd_r hk)
    have h2 : parent (C.cells n hk.le) (C.cells (n + 1) hk) z =
        (C.cells (n + 1) hk).cubeOf ((C.cells n hk.le).centre z) :=
      (congrArg (parent (C.cells n hk.le) (C.cells (n + 1) hk))
        (cubeOf_centre (g := C.cells n hk.le) z)).symm.trans
        (parent_cubeOf (Scales.cells_side_dvd_cells hk.le hk (Nat.le_succ n)) _)
    rw [hU.mem_iff_centre, ← h2]
    exact h1
  have hmem : ∀ b : Fin 4 × Site (C.cellNum n), ∀ x : Site C.size,
      (x = (C.cells n hk.le).centre b.2 ∨ x = (C.cells n hk.le).centre (b.2 + unit _ b.1)) →
      x ∈ (C.r (n + 1) hk).unionSites (enlargeIter 5 (ℓ.Zp hk))ᶜ → b ∈ ℓ.haarBonds := by
    intro b x hx hxU
    have hxΛ : x ∈ ℓ.Λ n := by
      by_contra h
      have := hd _ hxU _ (mem_compl.2 h)
      rw [Blocks.dinf_self] at this
      omega
    refine ℓ.mem_haarBonds.2 ⟨Scales.mem_bondsMeeting.2 ?_, fun hr ↦ ?_⟩
    · rcases hx with rfl | rfl
      · exact Or.inl (ℓ.Λ_subset_Ω n hxΛ)
      · exact Or.inr (ℓ.Λ_subset_Ω n hxΛ)
    obtain ⟨p, hp, hpn, hbp⟩ := ℓ.mem_relicBonds.1 hr
    have hpZ : p.2 ⊆ ℓ.Z n := fun x hx ↦ mem_compl.2 fun h ↦
      Finset.disjoint_left.1 (ℓ.relic_disjoint_Λ p hp) hx (hpn ▸ h)
    have hnear : Blocks.dinf ((C.cells n hk.le).centre b.2)
        ((C.cells n hk.le).centre (b.2 + unit (C.cellNum n) b.1)) ≤ C.L ^ n :=
      (C.cells_side n hk.le) ▸ (C.cells n hk.le).dinf_centre_add_unit_le b.2 b.1
    rcases Scales.mem_bondsMeeting.1 hbp with h₂ | h₂ <;> have h3 := hd _ hxU _ (hpZ h₂) <;>
      rcases hx with rfl | rfl
    · rw [Blocks.dinf_self] at h3; omega
    · rw [Blocks.dinf_comm] at h3; omega
    · omega
    · rw [Blocks.dinf_self] at h3; omega
  refine GField.containsBondsAt_iff.2 fun b hb ↦ hb.elim (fun h ↦ ?_) fun h ↦ ?_
  · exact hmem b _ (Or.inl rfl) (hpt _ (mem_coe.1 h))
  · exact hmem b _ (Or.inr rfl) (hpt _ (mem_coe.1 h))

end Label

/-! ### The grouping -/

namespace HistoryTests

variable {G : GaugeGroup N} [CompactSpace G.carrier] {C : CubeSystem} (H : HistoryTests C G)
  {n : ℕ} (ℓ : Label C n) (hk : n < C.k)

/-- **The factors of the integrand which belong to a region `Ω_{n+1}`** before the change of
variables (Core, the proof of `thm:step-identity`, "The grouping by the new region"):
`χ_{n+1}(Ω) χ'_n(Ω) z_n^{-(L⁴-1)#Γ} χ_Ax(Γ, V_n) e^{-g_n⁻² 𝐆(Γ, V_n)} ζ(Ω^c)` with
`Γ = Ω^{(n+1)}`, at `V_n = V` and `V_{n+1} = W`. -/
def groupedWeight (g : ℝ) (Ω : Finset (C.r (n + 1) hk).Idx) (V : GField G (C.cellNum n))
    (W : GField G (C.cellNum (n + 1))) : ℝ :=
  H.regionTest (n + 1) hk ((C.r (n + 1) hk).unionSites Ω) W *
    H.deviationTestProduct n hk ((C.r (n + 1) hk).unionSites Ω) V *
    H.𝔱.gaugeFixingWeight n hk g (H.ε n).toReal
      ((C.cells (n + 1) hk).pointsIn ((C.r (n + 1) hk).unionSites Ω)) V *
    H.stepZeta ℓ hk g Ω V W

/-- **The factors of a pair `(𝖯, 𝖰)`**, split along its region. -/
theorem pair_eq_mul_zetaTerm (g : ℝ) (P Q : Finset (C.s (n + 1) hk).Idx) (V : GField G (C.cellNum n))
    (W : GField G (C.cellNum (n + 1))) :
    softTerm H.κs (H.ε (n + 1)) (fun c ↦ H.cubeTest.test (n + 1) hk c W)
        (refine (C.s (n + 1) hk) (C.r (n + 1) hk) (ℓ.D₁ hk)) P *
      H.𝔱.gaugeFixingWeight n hk g (H.ε n).toReal (ℓ.gaugePoints hk P) V *
      softTerm H.κs (2 * H.ϑ n) (fun c ↦ H.deviation n hk c V)
        (refine (C.s (n + 1) hk) (C.r (n + 1) hk) (ℓ.D₃ hk P)) Q =
      H.regionTest (n + 1) hk ((C.r (n + 1) hk).unionSites (ℓ.newΩ hk P Q)) W *
        H.deviationTestProduct n hk ((C.r (n + 1) hk).unionSites (ℓ.newΩ hk P Q)) V *
        H.𝔱.gaugeFixingWeight n hk g (H.ε n).toReal
          ((C.cells (n + 1) hk).pointsIn ((C.r (n + 1) hk).unionSites (ℓ.newΩ hk P Q))) V *
        H.zetaTerm ℓ hk g (ℓ.newΩ hk P Q) P Q V W := by
  have hP : Disjoint (refine (C.s (n + 1) hk) (C.r (n + 1) hk) (ℓ.newΩ hk P Q)) P :=
    disjoint_left.2 fun c hc ↦ Label.notMem_of_parent_mem_D₂ (ℓ.newΩ_subset_D₂ hk (mem_refine.1 hc))
  have hQ : Disjoint (refine (C.s (n + 1) hk) (C.r (n + 1) hk) (ℓ.newΩ hk P Q)) Q :=
    disjoint_left.2 fun c hc ↦ Label.notMem_of_parent_mem_enlargeIter_two_newΩ (P := P)
      (subset_enlargeIter 2 _ (mem_refine.1 hc))
  have h1 : refine (C.s (n + 1) hk) (C.r (n + 1) hk) (ℓ.newΩ hk P Q) ⊆
      refine (C.s (n + 1) hk) (C.r (n + 1) hk) (ℓ.D₁ hk) :=
    fun c hc ↦ mem_refine.2 (ℓ.newΩ_subset_D₁ hk (mem_refine.1 hc))
  have h3 : refine (C.s (n + 1) hk) (C.r (n + 1) hk) (ℓ.newΩ hk P Q) ⊆
      refine (C.s (n + 1) hk) (C.r (n + 1) hk) (ℓ.D₃ hk P) :=
    fun c hc ↦ mem_refine.2 (ℓ.newΩ_subset_D₃ hk (mem_refine.1 hc))
  have hg : ℓ.gaugePoints hk P = (C.cells (n + 1) hk).pointsIn
      ((C.r (n + 1) hk).unionSites (ℓ.newΩ hk P Q)) ∪ ℓ.gaugePointsOff hk P (ℓ.newΩ hk P Q) := by
    ext y
    simp only [mem_union, mem_pointsIn, Label.gaugePointsOff, mem_filter]
    refine ⟨fun h ↦ (em _).imp id fun h' ↦ ⟨h, h'⟩, fun h ↦ h.elim (fun h' ↦ ?_) fun h' ↦ h'.1⟩
    exact mem_filter.2 ⟨mem_univ _, unionSites_mono (ℓ.newΩ_subset_D₂ hk) h'⟩
  have hgd : Disjoint ((C.cells (n + 1) hk).pointsIn
      ((C.r (n + 1) hk).unionSites (ℓ.newΩ hk P Q))) (ℓ.gaugePointsOff hk P (ℓ.newΩ hk P Q)) :=
    disjoint_left.2 fun y hy hy' ↦ (mem_filter.1 hy').2 (mem_pointsIn.1 hy)
  rw [softTerm_eq_softProduct_mul_sdiff _ _ _ h1 hP, softTerm_eq_softProduct_mul_sdiff _ _ _ h3 hQ,
    hg, H.𝔱.gaugeFixingWeight_union _ _ hgd, H.regionTest_of_ne_zero (Nat.succ_ne_zero n),
    CubeTestParams.testProduct_eq_softProduct, deviationTestProduct,
    inner_unionSites_of_dvd (C.s_side_dvd_r hk), zetaTerm]
  simp only [TransportRule.gaugeFixingWeight]
  ring

/-- **The grouping of the pairs `(𝖯, 𝖰)` by their region** (Core, the proof of
`thm:step-identity`, "The grouping by the new region"), at every pair of fields. -/
theorem sum_pairs_eq_sum_newRegions (g : ℝ) (V : GField G (C.cellNum n))
    (W : GField G (C.cellNum (n + 1))) :
    ∑ P ∈ (refine (C.s (n + 1) hk) (C.r (n + 1) hk) (ℓ.D₁ hk)).powerset,
        softTerm H.κs (H.ε (n + 1)) (fun c ↦ H.cubeTest.test (n + 1) hk c W)
            (refine (C.s (n + 1) hk) (C.r (n + 1) hk) (ℓ.D₁ hk)) P *
          H.𝔱.gaugeFixingWeight n hk g (H.ε n).toReal (ℓ.gaugePoints hk P) V =
      ∑ Ω : ℓ.newRegions hk, H.groupedWeight ℓ hk g Ω V W := by
  rw [Finset.sum_coe_sort (ℓ.newRegions hk) fun Ω ↦ H.groupedWeight ℓ hk g Ω V W]
  simp only [groupedWeight, stepZeta, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun P hP ↦ ?_
  rw [← mul_one (softTerm _ _ _ _ _ * _), ← sum_powerset_softTerm H.κs (2 * H.ϑ n)
    (fun c ↦ H.deviation n hk c V) (refine (C.s (n + 1) hk) (C.r (n + 1) hk) (ℓ.D₃ hk P)), mul_sum,
    ← sum_fiberwise_of_maps_to (t := ℓ.newRegions hk) (g := fun Q ↦ ℓ.newΩ hk P Q) fun Q hQ ↦
      ℓ.newΩ_mem_newRegions hk (mem_powerset.1 hP) (mem_powerset.1 hQ)]
  refine sum_congr rfl fun Ω _ ↦ sum_congr rfl fun Q hQ ↦ ?_
  obtain ⟨-, rfl⟩ := mem_filter.1 hQ
  exact H.pair_eq_mul_zetaTerm ℓ hk g P Q V W

theorem groupedWeight_nonneg (g : ℝ) (Ω : Finset (C.r (n + 1) hk).Idx) (V : GField G (C.cellNum n))
    (W : GField G (C.cellNum (n + 1))) : 0 ≤ H.groupedWeight ℓ hk g Ω V W :=
  mul_nonneg (mul_nonneg (mul_nonneg (H.regionTest_mem_Icc ..).1 (H.deviationTestProduct_mem_Icc ..).1)
    (H.𝔱.gaugeFixingWeight_nonneg ..)) (H.stepZeta_nonneg ..)

/-- The factors which belong to a region are bounded, uniformly in the fields. -/
theorem exists_groupedWeight_le (g : ℝ) : ∃ B : ℝ, ∀ (Ω : ℓ.newRegions hk) (V : GField G (C.cellNum n))
    (W : GField G (C.cellNum (n + 1))), H.groupedWeight ℓ hk g Ω V W ≤ B := by
  refine ⟨∑ P ∈ (refine (C.s (n + 1) hk) (C.r (n + 1) hk) (ℓ.D₁ hk)).powerset,
    (gaugeNormalisation G g (H.ε n).toReal ^ ((C.L ^ 4 - 1) * #(ℓ.gaugePoints hk P)))⁻¹,
    fun Ω V W ↦ ?_⟩
  refine (single_le_sum (f := fun Ω : ℓ.newRegions hk ↦ H.groupedWeight ℓ hk g Ω V W)
    (fun Ω _ ↦ H.groupedWeight_nonneg ℓ hk g Ω V W) (mem_univ Ω)).trans ?_
  rw [← H.sum_pairs_eq_sum_newRegions ℓ hk g V W]
  refine sum_le_sum fun P _ ↦ ?_
  exact (mul_le_of_le_one_left (H.𝔱.gaugeFixingWeight_nonneg ..) (softTerm_le_one ..)).trans
    (H.𝔱.gaugeFixingWeight_le ..)

/-- The factors which belong to a region are a Borel function of `(V_n, V_{n+1})`, in the setting
of `thm:minimiser`. -/
theorem measurable_groupedWeight [NeZero N] {r : ℝ} {L : ℕ} {K : MinimiserConstants G r L}
    {hr : G.IsLogRadius r} {hG : G.LieInput} {eMc : ℕ} (hS : H.MinimiserSetting K hr hG eMc)
    (g : ℝ) (Ω : Finset (C.r (n + 1) hk).Idx) :
    Measurable fun p : GField G (C.cellNum n) × GField G (C.cellNum (n + 1)) ↦
      H.groupedWeight ℓ hk g Ω p.1 p.2 :=
  ((((H.measurable_regionTest (n + 1) hk _).comp measurable_snd).mul
    ((hS.measurable_deviationTestProduct hk _).comp measurable_fst)).mul
    ((H.𝔱.measurable_gaugeFixingWeight g _ _).comp measurable_fst)).mul
    (hS.measurable_stepZeta ℓ hk g Ω)

namespace StepIdentitySetting

variable {H ℓ hk} [NeZero N] {r : ℝ} {L : ℕ} {O : OldTestsConstants} {K : MinimiserConstants G r L}
  {hr : G.IsLogRadius r} {hG : G.LieInput} {eMc : ℕ} {E : Type*} [NormedAddCommGroup E]
  [NormedSpace ℝ E] (T : H.StepIdentitySetting O K hr hG eMc ℓ hk)

/-- **The first part of `thm:step-identity`** (Core, its proof, from "The plaquettes of the new
field" to "The grouping by the new region"): the integral is the sum over the regions `Ω_{n+1}` of
the integrals with the factors `groupedWeight` of the region. -/
theorem integral_labelTest_eq_sum_grouped {Φ : GField G (C.cellNum n) → E} (hΦ : StronglyMeasurable Φ)
    (hΦb : ∃ c, ∀ V', ‖Φ V'‖ ≤ c) (hΦu : ℓ.IsStepGaugeInvariant hk T.F Φ)
    {f : GField G (C.cellNum (n + 1)) → ℝ} (hf : Measurable f) (hfb : ∃ c, ∀ V', |f V'| ≤ c) :
    ∫ Vj : ℓ.haarBonds → G.carrier,
        (f (stepAverage C.toScales H.cubeTest.hr n hk (GField.glue ℓ.haarBonds Vj T.F)) *
          H.labelTest ℓ (GField.glue ℓ.haarBonds Vj T.F)) • Φ (GField.glue ℓ.haarBonds Vj T.F)
        ∂(Measure.pi fun _ ↦ haar G) =
      ∑ Ω : ℓ.newRegions hk, ∫ Vj : ℓ.haarBonds → G.carrier,
        H.groupedWeight ℓ hk T.g Ω (GField.glue ℓ.haarBonds Vj T.F)
            (stepAverage C.toScales H.cubeTest.hr n hk (GField.glue ℓ.haarBonds Vj T.F)) •
          ((f (stepAverage C.toScales H.cubeTest.hr n hk (GField.glue ℓ.haarBonds Vj T.F)) *
            H.labelTest ℓ (GField.glue ℓ.haarBonds Vj T.F)) • Φ (GField.glue ℓ.haarBonds Vj T.F))
        ∂(Measure.pi fun _ ↦ haar G) := by
  have hM := measurable_stepAverage (G := G) C.toScales H.cubeTest.hr n hk
  have hgl : Measurable fun Vj : ℓ.haarBonds → G.carrier ↦ GField.glue ℓ.haarBonds Vj T.F :=
    (GField.continuous_glue_left ℓ.haarBonds T.F).measurable
  obtain ⟨cΦ, hcΦ⟩ := hΦb
  obtain ⟨cf, hcf⟩ := hfb
  set Ψ : GField G (C.cellNum n) → E := fun V ↦
    (f (stepAverage C.toScales H.cubeTest.hr n hk V) * H.labelTest ℓ V) • Φ V with hΨ
  have hΨm : StronglyMeasurable Ψ :=
    ((hf.comp hM).mul (H.measurable_labelTest ℓ)).stronglyMeasurable.smul hΦ
  have hΨb : ∀ V, ‖Ψ V‖ ≤ cf * cΦ := fun V ↦ by
    have h1 := H.labelTest_mem_Icc ℓ V
    have h2 := (abs_nonneg _).trans (hcf (stepAverage C.toScales H.cubeTest.hr n hk V))
    rw [hΨ, norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg h1.1]
    exact mul_le_mul ((mul_le_of_le_one_right (abs_nonneg _) h1.2).trans (hcf _)) (hcΦ V)
      (norm_nonneg _) h2
  have hint : Integrable (fun Vj ↦ Ψ (GField.glue ℓ.haarBonds Vj T.F))
      (Measure.pi fun _ ↦ haar G) :=
    .of_bound (hΨm.comp_measurable hgl).aestronglyMeasurable (cf * cΦ) (.of_forall fun _ ↦ hΨb _)
  set s₁ := refine (C.s (n + 1) hk) (C.r (n + 1) hk) (ℓ.D₁ hk)
  set σ : Finset (C.s (n + 1) hk).Idx → GField G (C.cellNum n) → ℝ := fun P V ↦
    softTerm H.κs (H.ε (n + 1)) (fun c ↦ H.cubeTest.test (n + 1) hk c
      (stepAverage C.toScales H.cubeTest.hr n hk V)) s₁ P with hσ
  have hσm : ∀ P, Measurable (σ P) := fun P ↦
    measurable_softTerm (fun c ↦ (H.cubeTest.measurable_test (n + 1) hk c).comp hM) _ _
  have hintσ : ∀ P, Integrable (fun Vj ↦ σ P (GField.glue ℓ.haarBonds Vj T.F) •
      Ψ (GField.glue ℓ.haarBonds Vj T.F)) (Measure.pi fun _ ↦ haar G) := fun P ↦
    hint.smul_of_mem_Icc ((hσm P).comp hgl).aestronglyMeasurable
      (.of_forall fun _ ↦ softTerm_mem_Icc ..)
  have hw : ∀ P V, H.𝔱.gaugeFixingWeight n hk T.g (H.ε n).toReal (ℓ.gaugePoints hk P) V ∈
      Set.Icc (0 : ℝ) (gaugeNormalisation G T.g (H.ε n).toReal ^
        ((C.L ^ 4 - 1) * #(ℓ.gaugePoints hk P)))⁻¹ :=
    fun P V ↦ ⟨H.𝔱.gaugeFixingWeight_nonneg .., H.𝔱.gaugeFixingWeight_le ..⟩
  have hintw : ∀ P, Integrable (fun Vj ↦ H.𝔱.gaugeFixingWeight n hk T.g (H.ε n).toReal
      (ℓ.gaugePoints hk P) (GField.glue ℓ.haarBonds Vj T.F) • (σ P (GField.glue ℓ.haarBonds Vj T.F) •
      Ψ (GField.glue ℓ.haarBonds Vj T.F))) (Measure.pi fun _ ↦ haar G) := fun P ↦
    (hintσ P).smul_of_mem_Icc
      ((H.𝔱.measurable_gaugeFixingWeight T.g _ (ℓ.gaugePoints hk P)).comp hgl).aestronglyMeasurable
      (.of_forall fun _ ↦ hw P _)
  have hε : 0 < (H.ε n).toReal := ENNReal.toReal_pos T.hyp.numbers.ε_pos.ne' T.hyp.numbers.ε_ne_top
  obtain ⟨B, hB⟩ := H.exists_groupedWeight_le ℓ hk T.g
  calc ∫ Vj, Ψ (GField.glue ℓ.haarBonds Vj T.F) ∂(Measure.pi fun _ ↦ haar G)
      = ∑ P ∈ s₁.powerset, ∫ Vj, σ P (GField.glue ℓ.haarBonds Vj T.F) •
          Ψ (GField.glue ℓ.haarBonds Vj T.F) ∂(Measure.pi fun _ ↦ haar G) := by
        rw [← integral_finsetSum _ fun P _ ↦ hintσ P]
        refine integral_congr_ae (.of_forall fun Vj ↦ ?_)
        simp only
        rw [← sum_smul, hσ, sum_powerset_softTerm, one_smul]
    _ = ∑ P ∈ s₁.powerset, ∫ Vj, H.𝔱.gaugeFixingWeight n hk T.g (H.ε n).toReal (ℓ.gaugePoints hk P)
          (GField.glue ℓ.haarBonds Vj T.F) • (σ P (GField.glue ℓ.haarBonds Vj T.F) •
          Ψ (GField.glue ℓ.haarBonds Vj T.F)) ∂(Measure.pi fun _ ↦ haar G) := by
        refine sum_congr rfl fun P _ ↦ ?_
        refine H.𝔱.integral_eq_integral_gaugeFixingWeight_smul_of_pos (Φ := fun V ↦ σ P V • Ψ V) T.g hε
          (ℓ.gaugePoints hk P) (ℓ.containsBondsAt_haarBonds hk P) T.F ((hΦu P).mono fun Vj hVj ↦ hVj.mono fun u hu ↦ ?_) (hintσ P)
        simp only [hσ, hΨ]
        rw [stepAverage_gauge_extendOne, H.labelTest_gauge, hu]
    _ = ∫ Vj, ∑ Ω : ℓ.newRegions hk, H.groupedWeight ℓ hk T.g Ω (GField.glue ℓ.haarBonds Vj T.F)
            (stepAverage C.toScales H.cubeTest.hr n hk (GField.glue ℓ.haarBonds Vj T.F)) •
          Ψ (GField.glue ℓ.haarBonds Vj T.F) ∂(Measure.pi fun _ ↦ haar G) := by
        rw [← integral_finsetSum _ fun P _ ↦ hintw P]
        refine integral_congr_ae (.of_forall fun Vj ↦ ?_)
        simp only
        rw [← sum_smul, ← H.sum_pairs_eq_sum_newRegions ℓ hk T.g, sum_smul]
        refine sum_congr rfl fun P _ ↦ ?_
        rw [smul_smul, mul_comm]
    _ = _ := integral_finsetSum _ fun Ω _ ↦ hint.smul_of_mem_Icc
        ((H.measurable_groupedWeight ℓ hk T.minimiserSetting T.g Ω).comp
          (hgl.prodMk (hM.comp hgl))).aestronglyMeasurable
        (.of_forall fun _ ↦ ⟨H.groupedWeight_nonneg .., hB Ω _ _⟩)

end StepIdentitySetting

end HistoryTests

end WilsonLoop

end CoreLean
