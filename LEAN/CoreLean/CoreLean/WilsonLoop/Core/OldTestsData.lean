module

public import CoreLean.WilsonLoop.Core.OldDataRegular
public import CoreLean.WilsonLoop.Core.StepCubeCompare
public import CoreLean.WilsonLoop.Core.StepRegularSet

@[expose] public section

/-!
# The tests of a step as bounds on its data

Core, the proof of `lem:old-tests`: where the factors of the tests of `def:step-regions` do not vanish, every cube of `𝗌_{n+1}` in `Ω^{∼2}_{n+1}` passes its tests, and the plaquettes of `V_n` and of
`M(V_n)` with a corner in `Ω^{∼2}_{n+1}` and the transports of `V_n` there are small.
-/

open scoped Classical Matrix Matrix.Norms.L2Operator ENNReal NNReal

noncomputable section

namespace CoreLean

namespace WilsonLoop

open Blocks CubeGrid DomainSeq Cubes

variable {N : ℕ}

local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

variable {G : GaugeGroup N} [CompactSpace G.carrier]

/-! ### The numbers -/

/-- The hypotheses on the numbers of a step, as inequalities between real numbers. -/
theorem HistoryTests.OldTestsNumbers.real {C : CubeSystem} {H : HistoryTests C G} {O : OldTestsConstants} {n : ℕ} (h : H.OldTestsNumbers O n) :
    0 < (H.ε n).toReal ∧ (H.ε n).toReal ≤ 2 * (H.ε (n + 1)).toReal ∧ (H.ε (n + 1)).toReal ≤ 2 * (H.ε n).toReal ∧ 0 < (H.ϑ n).toReal ∧ (H.ϑ n).toReal ≤ O.c₈ * (H.ε n).toReal ∧
      2 * (H.ε n).toReal ≤ O.c₈ ∧ O.tailBound C (n + 1) * (H.ε n).toReal ≤ (H.ϑ n).toReal ∧ H.ϑ n ≠ ⊤ := by
  have h0 := h.ε_ne_top
  have h1 := h.ε_succ_ne_top
  have hϑ : H.ϑ n ≠ ⊤ := ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top h0) h.ϑ_le
  have h2 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofNat_ne_top h1) h.ε_le_two_mul_succ
  have h3 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofNat_ne_top h0) h.ε_succ_le
  have h4 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top h0) h.ϑ_le
  have h5 := ENNReal.toReal_mono ENNReal.ofReal_ne_top h.two_mul_ε_le
  have h6 := ENNReal.toReal_mono hϑ h.tailBound_mul_le
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofNat] at h2 h3 h5
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal O.c₈_pos.le] at h4
  rw [ENNReal.toReal_ofReal O.c₈_pos.le] at h5
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (O.tailBound_nonneg C (n + 1))] at h6
  exact ⟨ENNReal.toReal_pos h.ε_pos.ne' h0, h2, h3, ENNReal.toReal_pos h.ϑ_pos.ne' hϑ, h4, h5, h6, hϑ⟩

/-- Where the soft test function does not vanish, the tested number is below its threshold. -/
theorem le_ofReal_of_softChi_ne_zero {κ : ℝ} (hκ : 0 < κ) (hκ' : κ ≤ 1 / 4) {x ε : ℝ≥0∞} (h0 : ε ≠ 0) (ht : ε ≠ ⊤) (h : softChi κ (x / ε) ≠ 0) : x ≤ ENNReal.ofReal (5 / 4 * ε.toReal) := by
  rw [Ne, softChi_eq_zero_iff hκ, not_le] at h
  refine ((ENNReal.div_le_iff h0 ht).1 h.le).trans ?_
  rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_toReal ht, ← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one hκ.le]
  exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (by linarith only [hκ'])) _

/-! ### Cubes -/

/-- The cube of `𝗌_n` of a site lies in its cube of `𝗌_{n+1}`. -/
theorem sites_cubeOf_subset_succ {C : CubeSystem} {n : ℕ} {hk : n < C.k} (x : Site C.size) :
    (C.s n hk.le).sites ((C.s n hk.le).cubeOf x) ⊆ (C.s (n + 1) hk).sites ((C.s (n + 1) hk).cubeOf x) := fun y hy => by
  have hdvd : (C.s n hk.le).side ∣ (C.s (n + 1) hk).side := by
    rw [C.s_side, C.s_side, CubeSystem.M₂, CubeSystem.R, CubeSystem.R, ← pow_succ', ← pow_add, ← pow_add, ← pow_add, ← pow_add]
    exact pow_dvd_pow _ (by have := C.eR_le_succ n hk; omega)
  rw [mem_sites] at hy ⊢
  rw [← parent_cubeOf hdvd y, hy, parent_cubeOf hdvd]

/-- The corners of a plaquette of the fine lattice with a corner in a cube `□` lie in `□^∼`. -/
theorem plaqCorners_subset_cubeSupport {C : CubeSystem} {j : ℕ} {hj : j ≤ C.k} (hR : 0 < C.R j) {x y : Site C.size} {μ ν : Fin 4} (hμν : μ ≠ ν) (hy : y ∈ plaqCorners x μ ν) :
    plaqCorners x μ ν ⊆ cubeSupport C j hj ((C.s j hj).cubeOf y) 1 := fun z hz => by
  have h1 := distGE_unionSites_enlargeIter (C.m j hj) (refine (C.m j hj) (C.s j hj) {(C.s j hj).cubeOf y}) 0 1
  rw [C.m_side, one_mul] at h1
  have h2 : 1 ≤ C.M₂ * C.R j * C.L ^ j := Nat.mul_pos (Nat.mul_pos (pow_pos C.L_pos _) hR) (pow_pos C.L_pos _)
  exact h1.symm.mem_of_dinf_le h2 (sites_subset_cubeSupport j hj _ 0 (mem_sites_cubeOf y)) (le_trans (touch_of_corners (y := x) hμν (by simpa [plaqCorners] using hz) (by simpa [plaqCorners] using hy)) h2)

/-- `□^{∼l}` lies in `Y^∼` for a cube `□` in a union `Y` of cubes of `𝗋_j`, `l ≤ 6`. -/
theorem cubeSupport_subset_unionSites_enlarge_of_subset {C : CubeSystem} {j : ℕ} {hj : j ≤ C.k} {c : (C.s j hj).Idx} {Y : Finset (C.r j hj).Idx}
    (hc : (C.s j hj).sites c ⊆ (C.r j hj).unionSites Y) {l : ℕ} (hl : l ≤ 6) : cubeSupport C j hj c l ⊆ (C.r j hj).unionSites (enlarge Y) := by
  have hL : C.L + l ≤ C.L ^ 2 := by
    have h1 := Nat.mul_le_mul_right C.L C.three_le_L
    have h2 := C.three_le_L
    rw [sq]; omega
  refine (cubeSupport_subset_unionSites_enlarge C j hj c hL).trans (unionSites_mono (enlarge_mono (Finset.singleton_subset_iff.2 ?_)))
  have h1 := mem_unionSites.1 (hc (mem_sites.2 ((C.s j hj).cubeOf_centre c)))
  rwa [cubeOf_centre_eq_parent (C.s_side_dvd_r hj)] at h1

/-- The bonds of `T^{(n)}` with an end in `□'^{∼l}` lie in `□'^{∼l+1}`. -/
theorem bondsMeeting_cubeSupport_subset {C : CubeSystem} {n : ℕ} {hk : n < C.k} (hR : 0 < C.R (n + 1)) (c : (C.s (n + 1) hk).Idx) (l : ℕ) :
    C.bondsMeeting n hk.le (cubeSupport C (n + 1) hk c l) ⊆ C.bondsWithin n hk.le (cubeSupport C (n + 1) hk c (l + 1)) := by
  have h1 := distGE_unionSites_enlargeIter (C.m (n + 1) hk) (refine (C.m (n + 1) hk) (C.s (n + 1) hk) {c}) l 1
  rw [C.m_side, one_mul] at h1
  exact Scales.bondsMeeting_subset_bondsWithin hk.le (cubeSupport_mono C (n + 1) hk c l.le_succ) h1
    ((Nat.pow_le_pow_right C.L_pos n.le_succ).trans (Nat.le_mul_of_pos_left _ (Nat.mul_pos (pow_pos C.L_pos _) hR)))

/-- **The plaquette test at the scale `0`** is bounded by the plaquettes in `□^∼`. -/
theorem plaquetteTest_zero_le {C : CubeSystem} {P : CubeTestParams C G} {hj : 0 ≤ C.k} {c : (C.s 0 hj).Idx} {V : GField G (C.cellNum 0)} {a : ℝ}
    (h : ∀ p : Site (C.cellNum 0) × Fin 4 × Fin 4, p.2.1 ≠ p.2.2 → plaqCornerSites 0 hj p ⊆ cubeSupport C 0 hj c 1 → (plaqDev V p : ℝ) ≤ a) (ha : 0 ≤ a) :
    P.plaquetteTest 0 hj c V ≤ ENNReal.ofReal a := by
  rw [P.plaquetteTest_zero]
  have h0 : C.cellNum 0 = C.size := C.cellNum_zero
  refine ENNReal.coe_le_coe.2 (Finset.sup_le fun q hq => ?_)
  obtain ⟨hlt, hq'⟩ := mem_plaquettesIn.1 hq
  obtain ⟨x, μ, ν⟩ := q
  have e1 : (x.cast h0.symm).cast h0 = x := Site.cast_cast_symm _ _
  have h1 := h (x.cast h0.symm, μ, ν) hlt.ne fun z hz => by
    simp only [plaqCornerSites, Finset.mem_insert, Finset.mem_singleton] at hz
    refine hq' ?_
    simp only [plaqCorners, Finset.mem_insert, Finset.mem_singleton]
    rcases hz with h | h | h | h
    · exact Or.inl (h.trans (C.toScales.centre_cells_zero_cast x))
    · exact Or.inr (Or.inl (h.trans (C.toScales.centre_cells_zero_cast_add_unit x μ)))
    · exact Or.inr (Or.inr (Or.inl (h.trans (C.toScales.centre_cells_zero_cast_add_unit x ν))))
    · refine Or.inr (Or.inr (Or.inr (h.trans (Eq.trans ?_ (C.toScales.centre_cells_zero_cast_add_unit (x + unit _ μ) ν)))))
      exact congrArg (fun w : Site (C.cellNum 0) => (C.cells 0 hj).centre (w + unit (C.cellNum 0) ν : Site (C.cellNum 0))) (Site.cast_add_unit h0.symm x μ).symm
  rw [← plaqDev_cast_apply_cast h0 V (x.cast h0.symm) μ ν, e1] at h1
  exact_mod_cast (h1.trans_eq (Real.coe_toNNReal a ha).symm)

/-! ### The tests of a step -/

namespace MinimiserConstants

variable [NeZero N] {r : ℝ} {L : ℕ}

/-- **The bounds which the tests of a step give** (see the head of the file), on a union `X` of cubes of `𝗌_{n+1}` whose tests pass. -/
theorem exists_forall_isTested_bounds [ConnectedSpace G.carrier] (hr : G.IsLogRadius r) (hG : G.LieInput) (L : ℕ) :
    ∃ c₀ C₀ : ℝ, 0 < c₀ ∧ 1 ≤ C₀ ∧ ∀ {K : MinimiserConstants G r L}, K.IsMinimalOrbit hr hG → ∀ {C : CubeSystem} {eMc : ℕ}, K.FitsCubes C eMc → ∀ {heMc : eMc ≤ C.mT} {n : ℕ} {hk : n < C.k},
      20 ≤ C.R (n + 1) → ∀ {X : Finset (Site C.size)}, (C.s (n + 1) hk).IsUnion X → ∀ {V : GField G (C.cellNum n)} {a t : ℝ}, 0 ≤ a → a ≤ c₀ → 0 ≤ t → t ≤ c₀ →
      (∀ c ∈ (C.s (n + 1) hk).inner X, K.IsTested hr hG C eMc heMc n hk c V a t) →
      (∀ p : Site (C.cellNum n) × Fin 4 × Fin 4, p.2.1 ≠ p.2.2 → (∃ x ∈ plaqCornerSites n hk.le p, x ∈ X) → (plaqDev V p : ℝ) ≤ 2 * (a / (C.L : ℝ) ^ 2) + 4 * (C₀ * t)) ∧
      (∀ z ∈ X, ‖(((TransportRule.mean C.toScales hr hG).transport n hk V ((C.cells n hk.le).cubeOf z) : GLN) : Mat) - 1‖ ≤ C₀ * t) ∧
      ∀ c ∈ (C.s (n + 1) hk).inner X, ∀ b ∈ C.bondsWithin n hk.le (cubeSupport C (n + 1) hk c 1), ‖((V b.1 b.2 : GLN) : Mat) -
        (fieldAverage C.toScales hr n hk.le (K.cubeField hr hG C eMc heMc (n + 1) hk c (stepAverage C.toScales hr n hk V)) b.1 b.2 : GLN)‖ ≤ C₀ * t := by
  obtain ⟨c₀, C₀, hc₀, hC₀, H⟩ := exists_isTested_bounds (G := G) hr hG L
  refine ⟨c₀, C₀, hc₀, hC₀, fun {K} hK {C eMc} hF {heMc n hk} hR {X} hX {V a t} ha hac ht htc hT => ?_⟩
  have hin : ∀ x ∈ X, (C.s (n + 1) hk).cubeOf x ∈ (C.s (n + 1) hk).inner X := fun x hx => mem_inner.2 (hX x hx)
  have hRn : 0 < C.R n := pow_pos C.L_pos _
  refine ⟨fun p hp ⟨x, hx, hxX⟩ => ?_, fun z hz => ?_, fun c hc => (H hK hF hR ha hac ht htc (hT c hc)).2.2⟩
  · exact (H hK hF hR ha hac ht htc (hT _ (hin x hxX))).1 p ((plaqCornerSites_subset_cubeSupport hRn hp hx).trans (cubeSupport_subset_cubeSupport_succ (sites_cubeOf_subset_succ x) 1))
  · have hdvd := C.cells_side_dvd_cells hk.le hk n.le_succ
    have hds : (C.cells (n + 1) hk).side ∣ (C.s (n + 1) hk).side := by
      rw [C.cells_side, C.s_side]; exact Dvd.intro_left _ rfl
    refine (H hK hF hR ha hac ht htc (hT _ (hin z hz))).2.1 _ (mem_sites.2 ?_)
    rw [parent_cubeOf hdvd, cubeOf_centre_eq_parent hds, parent_cubeOf hds]

/-- **Where the factors of the tests of a step do not vanish, the cubes are tested** with the constants `(1 + κ_s) ε_{n+1}` and `(1 + κ_s) 2ϑ_n`. -/
theorem isTested_of_ne_zero {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput} {C : CubeSystem} {eMc : ℕ} {heMc : eMc ≤ C.mT} {H : HistoryTests C G}
    (hP : H.cubeTest = K.cubeTestParams hr hG C eMc heMc) {O : OldTestsConstants} {n : ℕ} {hk : n < C.k} (hnum : H.OldTestsNumbers O n) {X : Finset (Site C.size)}
    {V : GField G (C.cellNum n)} (h1 : H.plaquetteTestProduct n hk X V ≠ 0) (h2 : H.deviationTestProduct n hk X V ≠ 0) :
    ∀ c ∈ (C.s (n + 1) hk).inner X, K.IsTested hr hG C eMc heMc n hk c V (5 / 4 * (H.ε (n + 1)).toReal) (5 / 4 * (2 * (H.ϑ n).toReal)) := fun c hc => by
  obtain ⟨hn1, hn2, -, hn4, -, -, -, hn8⟩ := hnum.real
  have h3 := le_ofReal_of_softChi_ne_zero hnum.κs_pos hnum.κs_le (fun h => by rw [h, ENNReal.toReal_zero] at hn2; linarith only [hn1, hn2]) hnum.ε_succ_ne_top
    ((HistoryTests.plaquetteTestProduct_ne_zero_iff H).1 h1 c hc)
  have h4 := le_ofReal_of_softChi_ne_zero hnum.κs_pos hnum.κs_le (mul_ne_zero two_ne_zero hnum.ϑ_pos.ne') (ENNReal.mul_ne_top ENNReal.ofNat_ne_top hn8)
    ((HistoryTests.deviationTestProduct_ne_zero_iff H).1 h2 c hc)
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofNat] at h4
  have h5 := (CubeTestParams.le_of_deviationTest_le ENNReal.ofReal_ne_top h4).2
  have h6 := hnum.usesMean
  obtain ⟨P, κs, ε, ϑ, 𝔱⟩ := H
  obtain rfl : P = _ := hP
  obtain rfl : 𝔱 = TransportRule.mean C.toScales hr hG := h6
  refine ⟨h3, fun b hb => ?_⟩
  have h7 := h5 b hb
  rwa [CubeTestParams.cubeReferenceField_eq_fieldAverage] at h7

/-- **The plaquettes of `M(V_n)` with a corner in the tested set** are at most `2 (1 + κ_s) ε_{n+1}`. -/
theorem plaqDev_stepAverage_le_of_ne_zero {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput} {C : CubeSystem} {eMc : ℕ} {heMc : eMc ≤ C.mT}
    {H : HistoryTests C G} (hP : H.cubeTest = K.cubeTestParams hr hG C eMc heMc) (hF : K.FitsCubes C eMc) {O : OldTestsConstants} {n : ℕ} {hk : n < C.k}
    (hnum : H.OldTestsNumbers O n) {X : Finset (Site C.size)} (hX : (C.s (n + 1) hk).IsUnion X) {V : GField G (C.cellNum n)} (h1 : H.plaquetteTestProduct n hk X V ≠ 0)
    {p : Site (C.cellNum (n + 1)) × Fin 4 × Fin 4} (hp : p.2.1 ≠ p.2.2) {x : Site C.size} (hx : x ∈ plaqCornerSites (n + 1) hk p) (hxX : x ∈ X) :
    (plaqDev (stepAverage C.toScales hr n hk V) p : ℝ) ≤ 2 * ((1 + H.κs) * (H.ε (n + 1)).toReal) := by
  obtain rfl := hF.L_eq
  obtain ⟨hn1, hn2, -, -, -, -, -, -⟩ := hnum.real
  have h0 : H.ε (n + 1) ≠ 0 := fun h => by rw [h, ENNReal.toReal_zero] at hn2; linarith only [hn1, hn2]
  have h3 := (HistoryTests.plaquetteTestProduct_ne_zero_iff H).1 h1 _ (mem_inner.2 (hX x hxX))
  rw [Ne, softChi_eq_zero_iff hnum.κs_pos, not_le] at h3
  have hκ := hnum.κs_pos
  have h4 : H.cubeTest.test (n + 1) hk ((C.s (n + 1) hk).cubeOf x) (stepAverage C.toScales H.cubeTest.hr n hk V) ≤ ENNReal.ofReal ((1 + H.κs) * (H.ε (n + 1)).toReal) := by
    refine ((ENNReal.div_le_iff h0 hnum.ε_succ_ne_top).1 h3.le).trans (le_of_eq ?_)
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_toReal hnum.ε_succ_ne_top, ENNReal.ofReal_add zero_le_one hκ.le, ENNReal.ofReal_one]
  have hM₁ : K.M₁ ≤ C.L ^ eMc := (Nat.le_mul_of_pos_left _ K.R₂_pos).trans hF.mul_le
  obtain ⟨P, κs, ε, ϑ, 𝔱⟩ := H
  obtain rfl : P = _ := hP
  exact plaqDev_le_of_cubeTest_le hF.le_eM₂ hM₁ ((by norm_num : 20 ≤ 50).trans hnum.fifty_le_R) (by positivity) K.a₀v_pos.le K.a₀v_le_regAvgSmallConst h4
    (plaqCornerSites_subset_cubeSupport (by have := hnum.fifty_le_R; omega) hp hx)

end MinimiserConstants

end WilsonLoop

end CoreLean

end
