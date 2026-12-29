module

public import CoreLean.WilsonLoop.Core.OuterBound
public import CoreLean.WilsonLoop.Core.StepRegularFactor

@[expose] public section

/-!
# The regular set of the block field where the new plaquette tests do not vanish

Where `χ_{n+1}(Ω_{n+1})` does not vanish, the regularity of the data of the new sequence is that of the layers `j ≤ n` (Core, the proof of `lem:step-term`,
"The change of variables": "The plaquettes of the top layer satisfy the bound ... using only the new plaquette test functions. Thus `𝟏_reg` implements the
restriction"). A plaquette of the top layer has a corner in a cube `□ ⊂ Ω_{n+1}` of `𝗌_{n+1}` and lies in `□^∼`, so that it is at most
`2 (1 + κ_s) ε_{n+1}`.

* `HistoryTests.StepIdentitySetting.plaqDev_stepNewField_le`: the plaquettes of the block field with a corner in `Ω_{n+1}`.
* `CoreTerm.mem_regularSet_iff_isLowerRegular`: the regular set.
-/

open Finset MeasureTheory

open scoped ENNReal NNReal Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

namespace WilsonLoop

open Cubes CubeGrid GaugeGroup GaugeGroup.LieSpace

variable {N : ℕ} [NeZero N] {C : CubeSystem} {G : GaugeGroup N} [CompactSpace G.carrier]

/-- The corners of a plaquette with a corner in a cube `□` lie in `□^∼`. -/
theorem plaqCornerSites_subset_cubeSupport {j : ℕ} {hj : j ≤ C.k} (hR : 0 < C.R j) {p : Site (C.cellNum j) × Fin 4 × Fin 4} (hp : p.2.1 ≠ p.2.2)
    {x : Site C.size} (hx : x ∈ DomainSeq.plaqCornerSites j hj p) : DomainSeq.plaqCornerSites j hj p ⊆ cubeSupport C j hj ((C.s j hj).cubeOf x) 1 := fun y hy => by
  have hdist : Blocks.dinf x y ≤ C.L ^ j := by
    have hex : ∀ z ∈ DomainSeq.plaqCornerSites j hj p, ∃ u, z = (C.cells j hj).centre u := fun z hz => by
      simp only [DomainSeq.plaqCornerSites, mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl | rfl | rfl <;> exact ⟨_, rfl⟩
    obtain ⟨u, rfl⟩ := hex x hx
    obtain ⟨v, rfl⟩ := hex y hy
    exact (Scales.dinf_centre_cells hj u v).trans_le
      ((Nat.mul_le_mul_left _ (DomainSeq.touch_of_mem_plaqCornerSites hp hx hy)).trans_eq (mul_one _))
  have hM₂R : C.L ^ j ≤ C.M₂ * C.R j * C.L ^ j := Nat.le_mul_of_pos_left _ (Nat.mul_pos (pow_pos C.L_pos _) hR)
  by_contra hn
  have h1 := distGE_unionSites_enlargeIter (C.m j hj) (refine (C.m j hj) (C.s j hj) {(C.s j hj).cubeOf x}) 0 1 x
    (sites_subset_cubeSupport j hj _ 0 (mem_sites_cubeOf x)) y (mem_compl.2 hn)
  have h3 : 0 < C.L ^ j := pow_pos C.L_pos _
  rw [C.m_side, one_mul] at h1
  omega

/-- **On the plaquettes of the new layer the data are the new field**: `W` on the bonds with an end in `Ω_{n+1}` and the averages of the field of the scale `n` on the others. -/
theorem HistoryTests.dataPlaqField_stepNewData_top (H : HistoryTests C G) {n : ℕ} {ℓ : Label C n} {hk : n < C.k} {hLR : 27 < 8 * C.L * C.R (n + 1)} {Ω : ℓ.newRegions hk}
    {V : Data G C.toScales} {w : (ℓ.stepCoordinateSets hLR Ω).coarse → G.carrier} {Vo : GField G (C.cellNum n)} :
    dataPlaqField H.cubeTest.hr (ℓ.stepSeq hLR Ω) (H.stepNewData ℓ hLR Ω V w Vo) (n + 1) hk = H.stepNewField ℓ hLR Ω w Vo := by
  funext μ y
  have hc : (μ, y) ∈ (ℓ.stepCoordinateSets hLR Ω).coarse ↔ (C.cells (n + 1) hk).centre y ∈ (ℓ.stepSeq hLR Ω).Ω (n + 1) ∨
      (C.cells (n + 1) hk).centre (y + unit _ μ) ∈ (ℓ.stepSeq hLR Ω).Ω (n + 1) := by
    rw [Label.stepCoordinateSets, DomainSeq.coarse_stepCoordinateSets, Scales.mem_bondsMeeting]
  simp only [dataPlaqField, stepNewData, Data.withStep_self, Data.withStep_succ, stepNewField]
  split_ifs with hy
  · rfl
  · rw [GField.glue_of_notMem (mt hc.1 hy)]
    rfl

namespace HistoryTests.StepIdentitySetting

variable {H : HistoryTests C G} {r : ℝ} {L : ℕ} {O : OldTestsConstants} {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput}
  {eMc n : ℕ} {ℓ : Label C n} {hk : n < C.k} (T : H.StepIdentitySetting O K hr hG eMc ℓ hk)

include T in
/-- **The plaquettes of the new field near `Ω_{n+1}`** where the factors of the tests of the new cubes do not vanish: they are at most `2(1 + κ_s)ε_{n+1}` (Core, `prop:history-regular`, the top layer). -/
theorem plaqDev_le_threshold_of_regionTest_ne_zero {Ω : ℓ.newRegions hk} {V : GField G (C.cellNum (n + 1))}
    (hχ : H.regionTest (n + 1) hk ((C.r (n + 1) hk).unionSites Ω) V ≠ 0) {p : Site (C.cellNum (n + 1)) × Fin 4 × Fin 4} (hp : p.2.1 ≠ p.2.2)
    {x : Site C.size} (hx : x ∈ DomainSeq.plaqCornerSites (n + 1) hk p) (hxΩ : x ∈ (C.r (n + 1) hk).unionSites (Ω : Finset _)) :
    (plaqDev V p : ℝ) ≤ 2 * ((1 + H.κs) * (H.ε (n + 1)).toReal) := by
  have hmin := T.minimiserSetting.minimiserHyp T.minimiserSetting.eMc_le_eM _ (T.support (.ofCascade Ω ∅ ∅))
  have hM₁ : H.cubeTest.M₁ ≤ C.L ^ H.cubeTest.eMc := by
    rw [T.minimiserSetting.cubeTest_eq]
    exact (Nat.le_mul_of_pos_left _ K.R₂_pos).trans T.minimiserSetting.R₂_mul_M₁_le
  have hκ := T.hyp.numbers.κs_pos
  have hR := T.hyp.numbers.fifty_le_R
  rw [HistoryTests.regionTest_of_ne_zero _ n.succ_ne_zero] at hχ
  have h1 : softChi H.κs (H.cubeTest.test (n + 1) hk ((C.s (n + 1) hk).cubeOf x) V / H.ε (n + 1)) ≠ 0 :=
    prod_ne_zero_iff.1 hχ _ (mem_inner.2 (((isUnion_unionSites _).of_dvd (C.s_side_dvd_r hk)) x hxΩ))
  rw [Ne, softChi_eq_zero_iff hκ, not_le] at h1
  have hε0 : H.ε (n + 1) ≠ 0 := fun h0 => by
    have h2 := T.hyp.numbers.ε_le_two_mul_succ
    rw [h0, mul_zero] at h2
    exact absurd T.hyp.numbers.ε_pos h2.not_gt
  have hεt : H.ε (n + 1) ≠ ⊤ := T.hyp.numbers.ε_succ_ne_top
  have h2 := (ENNReal.div_le_iff hε0 hεt).1 h1.le
  have h3 : (1 + ENNReal.ofReal H.κs) * H.ε (n + 1) = ENNReal.ofReal ((1 + H.κs) * (H.ε (n + 1)).toReal) := by
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_add zero_le_one hκ.le, ENNReal.ofReal_one, ENNReal.ofReal_toReal hεt]
  exact plaqDev_le_of_cubeTest_le T.hyp.numbers.eMc_le_eM₂ hM₁ (by omega) (by positivity) hmin.a₀v_nonneg hmin.a₀v_le (h2.trans_eq h3)
    (plaqCornerSites_subset_cubeSupport (by omega) hp hx)

/-- **The plaquettes with a corner in `Ω_{n+1}` of a field at which `χ_{n+1}(Ω_{n+1})` does not vanish** are at most the constant of the regular data. -/
theorem plaqDev_le_of_regionTest_ne_zero {Ω : ℓ.newRegions hk} {V : GField G (C.cellNum (n + 1))}
    (hχ : H.regionTest (n + 1) hk ((C.r (n + 1) hk).unionSites Ω) V ≠ 0) {p : Site (C.cellNum (n + 1)) × Fin 4 × Fin 4} (hp : p.2.1 ≠ p.2.2)
    {x : Site C.size} (hx : x ∈ DomainSeq.plaqCornerSites (n + 1) hk p) (hxΩ : x ∈ (C.r (n + 1) hk).unionSites (Ω : Finset _)) :
    (plaqDev V p : ℝ) ≤ H.newDataConstant T.ε := by
  have h4 := T.plaqDev_le_threshold_of_regionTest_ne_zero hχ hp hx hxΩ
  have hκ := T.hyp.numbers.κs_pos
  have hpar := T.oldTestsParams (.ofCascade Ω ∅ ∅)
  have h5 : (H.ε (n + 1)).toReal ≤ 2 * (H.ε n).toReal := by
    have h6 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofNat_ne_top T.hyp.numbers.ε_ne_top) T.hyp.numbers.ε_succ_le
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofNat] at h6
  have hεp : 0 < T.ε := hpar.pos T.hyp.numbers
  have h6 : (H.ε n).toReal ≤ T.ε := (ENNReal.toReal_mono ENNReal.ofReal_ne_top hpar.ε_le).trans_eq (ENNReal.toReal_ofReal hεp.le)
  have h7 : (3 : ℝ) ^ 2 ≤ (C.L : ℝ) ^ 2 := pow_le_pow_left₀ (by norm_num) (by exact_mod_cast C.three_le_L) 2
  have h8 : 0 ≤ (1 + H.κs) * T.ε := by positivity
  have h9 : (1 + H.κs) * (H.ε (n + 1)).toReal ≤ (1 + H.κs) * (2 * T.ε) := mul_le_mul_of_nonneg_left (by linarith only [h5, h6]) (by positivity)
  have h10 := mul_le_mul_of_nonneg_right h7 h8
  unfold newDataConstant
  linarith only [h4, h9, h10, h8]

end HistoryTests.StepIdentitySetting

namespace CoreTerm

open DensityTerm.ComponentForm HistoryTests

variable {n : ℕ} {t : CoreTerm C G n} {c : DensityConstants C G} {f : t.ComponentForm} {r : ℝ} {L : ℕ} {O : OldTestsConstants}
  {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput} {eMc : ℕ} {hk : n < C.k}
  {T : c.historyTests.StepIdentitySetting O K hr hG eMc t.label hk} {Ω : t.label.newRegions hk}

/-- **Where `χ_{n+1}(Ω_{n+1})` does not vanish, `𝒲` is given by `𝟏_reg`** (Core, the proof of `lem:step-term`, "The change of variables"). -/
theorem mem_regularSet_iff_isLowerRegular (hT : T.HasReferenceFamilies) {φ : f.Fields} {v : t.label.stepOutBonds Ω → G.carrier}
    {w : (t.label.stepCoordinateSets T.hLR Ω).coarse → G.carrier}
    (hχ : c.historyTests.regionTest (n + 1) hk ((C.r (n + 1) hk).unionSites Ω) (c.historyTests.stepNewField t.label T.hLR Ω w (outAt f Ω φ v)) ≠ 0) :
    w ∈ (T.componentFibre hT f φ).regularSet Ω v ↔ IsLowerRegular T φ v univ := by
  have hlow : ∀ j (hj : j ≤ n), dataPlaqField c.historyTests.cubeTest.hr (t.label.stepSeq T.hLR Ω)
      (c.historyTests.stepNewData t.label T.hLR Ω (f.fibreData φ) w (outAt f Ω φ v)) j (hj.trans hk.le) =
        dataPlaqField c.historyTests.cubeTest.hr (t.label.stepSeq T.hLR Ω) (lowerData f Ω φ v) j (hj.trans hk.le) := fun j hj =>
    dataPlaqField_congr_seq _ rfl fun i hi => by
      unfold lowerData
      rcases (hi.trans hj).eq_or_lt with rfl | hin
      · rw [stepNewData, Data.withStep_self, Function.update_self]
      · exact (Data.withStep_of_lt hin).trans (Function.update_of_ne hin.ne ..).symm
  refine ⟨fun h j hj p hp hpW _ => ?_, fun h j hj p hp hpW => ?_⟩
  · have h1 := h j (hj.trans hk.le) p hp hpW
    rwa [← hlow j hj]
  · obtain ⟨hp0, ⟨x, hx, hxΩ⟩, -⟩ := (t.label.stepSeq T.hLR Ω).mem_layerPlaquettes.1 hp
    rcases Nat.lt_trichotomy j (n + 1) with hjn | rfl | hjn
    · have h1 := h j (Nat.lt_succ_iff.1 hjn) p hp hpW (subset_univ _)
      rwa [← hlow j (Nat.lt_succ_iff.1 hjn)] at h1
    · have htop := c.historyTests.dataPlaqField_stepNewData_top (hLR := T.hLR) (Ω := Ω) (V := f.fibreData φ) (w := w) (Vo := outAt f Ω φ v)
      have h1 := T.plaqDev_le_of_regionTest_ne_zero hχ (ne_of_lt hp0) hx (Label.stepSeq_Ω_succ (hLR := T.hLR) Ω ▸ hxΩ)
      rwa [← htop] at h1
    · rw [Label.stepSeq_Ω_of_ne Ω hjn.ne', t.label.Ω_of_lt j (by omega)] at hxΩ
      exact absurd hxΩ (notMem_empty x)

end CoreTerm

end WilsonLoop

end CoreLean

end
