module

public import CoreLean.WilsonLoop.Core.History
public import CoreLean.WilsonLoop.Core.Minimiser
public import CoreLean.WilsonLoop.Core.ScalesDilation
public import CoreLean.WilsonLoop.Core.StraightAverages
public import CoreLean.WilsonLoop.Core.ZeroCouplingStep

@[expose] public section

/-!
# The test functions are one near the trivial field

Core (`BALABAN_CORE.tex`), proof of `lem:collected-terms`(iii): "Shrink the ball so that `χ_j(𝕋) = 1` by continuity of the cube minimisers". For a field
`V_j` near `1` the data of a cube are regular with a small constant `ε`; by `thm:minimiser`(i) they have a minimal configuration in `𝔘(B₃ε)`, whose
plaquettes give the value `f_□(V_j) ≤ B₃ε (a_j/a₀)²` of the plaquette test. So the tests of the finitely many cubes pass.

* `eventually_isRegularData_cubeData`: the data of a cube are regular with every constant `ε > 0` near `V_j = 1`.
* `MinimiserConstants.IsMinimalOrbit.eventually_cubeTest_le`: `f_□(V_j) ≤ t` near `V_j = 1`, for every `t > 0`.
* `HistoryTests.eventually_regionTest_eq_one`: `χ_j(X) = 1` near `V_j = 1`.
-/

open Filter Topology
open scoped ENNReal NNReal

noncomputable section

namespace CoreLean

namespace WilsonLoop

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ} {C : CubeSystem} {hr : G.IsLogRadius r} {j : ℕ} {hj : j ≤ C.k}

omit [NeZero N] in
/-- The averages of the straight extension of the trivial field are trivial. -/
theorem cubeData_one (hr : G.IsLogRadius r) (hj : j ≤ C.k) : cubeData C hr j hj 1 = 1 := by
  have h1 : straightExt (G := G) C.toScales j hj 1 = 1 := by
    funext μ x
    exact ite_self 1
  funext i
  unfold cubeData
  split_ifs with hi
  · rw [h1, fieldAverage_one]
    rfl
  · rfl

/-- **The data of a cube are regular with every constant `ε > 0` near the trivial field.** -/
theorem eventually_isRegularData_cubeData (hr : G.IsLogRadius r) (hj : j ≤ C.k) {e : ℕ} {he : e ≤ C.mT} {R : ℕ} (D : DomainSeq C.toScales e he R)
    (hD : ∀ i, j < i → D.Ω i = ∅) (W : Finset (Site C.size)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ V in 𝓝 (1 : GField G (C.cellNum j)), IsRegularData hr D W (cubeData C hr j hj V) ε := by
  -- the data up to the scale `j`, which are continuous in the field
  set T : GField G (C.cellNum j) → Data G C.toScales := fun V i => if i ≤ j then cubeData C hr j hj V i else 1 with hT
  have hTc : Continuous T := by
    refine continuous_pi fun i => ?_
    by_cases hi : i ≤ j
    · simp only [hT, hi, ↓reduceIte]
      exact continuous_cubeData_of_le C hr hj hi
    · simp only [hT, hi, ↓reduceIte]
      exact continuous_const
  have hT1 : T 1 = 1 := funext fun i => by
    simp only [hT, cubeData_one hr hj]
    exact ite_self _
  have h1 : ∀ᶠ V' in 𝓝 (T 1), IsRegularData hr D W V' ε := by
    rw [hT1]
    exact (isRegularData_one (hr := hr) (D := D) (W := W)).eventually_nhds hε fun i hi => D.continuousAt_dataPlaqField_one hr i hi
  refine (hTc.continuousAt.eventually h1).mono fun V hV => ?_
  refine (isRegularData_congr (hr := hr) (D := D) (W := W) fun i hi p hp => ?_).1 hV
  rcases le_or_gt i j with hij | hij
  · have h2 : ∀ i ≤ j, T V i = cubeData C hr j hj V i := fun i hi => by simp only [hT, hi, ↓reduceIte]
    have h3 : dataPlaqField hr D (T V) i hi = dataPlaqField hr D (cubeData C hr j hj V) i hi := by
      cases i with
      | zero => exact h2 0 hij
      | succ i =>
        have h4 : ∀ {A A' : GField G (C.cellNum (i + 1))} {B B' : GField G (C.cellNum i)}, A = A' → B = B' → ∀ μ y,
            (if (C.cells (i + 1) hi).centre y ∈ D.Ω (i + 1) ∨ (C.cells (i + 1) hi).centre (y + unit _ μ) ∈ D.Ω (i + 1) then A μ y
              else blockAverage G hr C.L (B.cast (C.L_mul_cellNum_succ (by omega)).symm) μ y) =
            if (C.cells (i + 1) hi).centre y ∈ D.Ω (i + 1) ∨ (C.cells (i + 1) hi).centre (y + unit _ μ) ∈ D.Ω (i + 1) then A' μ y
              else blockAverage G hr C.L (B'.cast (C.L_mul_cellNum_succ (by omega)).symm) μ y := by
          rintro A _ B _ rfl rfl μ y; rfl
        exact funext fun μ => funext fun y => h4 (h2 _ hij) (h2 i (Nat.le_of_succ_le hij)) μ y
    rw [h3]
  · rw [D.layerPlaquettes_eq_empty_of_Ω_eq_empty hi (hD i hij)] at hp
    exact absurd hp (Finset.notMem_empty _)

variable {L : ℕ} {K : MinimiserConstants G r L} {eMc : ℕ} {heMc : eMc ≤ C.mT} {c : (C.s j hj).Idx} {hG : G.LieInput}

/-- **The plaquette test of a cube is small near the trivial field** (Core, proof of `lem:collected-terms`(iii)). -/
theorem MinimiserConstants.IsMinimalOrbit.eventually_cubeTest_le (h : K.IsMinimalOrbit hr hG) (hL : C.L = L) (hMc : K.R₂ * K.M₁ ≤ C.L ^ eMc)
    (hM₂ : eMc ≤ C.eM₂) {t : ℝ≥0∞} (ht : 0 < t) :
    ∀ᶠ V in 𝓝 (1 : GField G (C.cellNum j)), cubeTest C hr eMc K.M₁ heMc j hj c hG K.a₀v K.a₁v V ≤ t := by
  obtain ⟨t', ht', htt⟩ : ∃ t' : ℝ, 0 < t' ∧ ENNReal.ofReal t' ≤ t := by
    rcases eq_or_ne t ⊤ with rfl | htop
    · exact ⟨1, one_pos, le_top⟩
    · exact ⟨t.toReal, ENNReal.toReal_pos ht.ne' htop, ENNReal.ofReal_toReal_le⟩
  have hB : 0 < K.B₃ := zero_lt_one.trans_le K.one_le_B₃
  have hs : 0 < (C.spacing j / C.spacing 0) ^ 2 := by
    have := C.spacing_pos j; have := C.spacing_pos 0; positivity
  obtain ⟨ε, hε, hε1, hε2⟩ : ∃ ε : ℝ, 0 < ε ∧ ε ≤ K.a₁v ∧ (C.spacing j / C.spacing 0) ^ 2 * (K.B₃ * ε) ≤ t' := by
    refine ⟨min K.a₁v (t' / ((C.spacing j / C.spacing 0) ^ 2 * K.B₃)), lt_min K.a₁v_pos (div_pos ht' (mul_pos hs hB)), min_le_left _ _, ?_⟩
    rw [← mul_assoc]
    exact (le_div_iff₀' (mul_pos hs hB)).1 (min_le_right _ _)
  have hO := h.minimalOrbit_cubeSeq (heMc := heMc) (hj := hj) (c := c) hL hMc hM₂
  have hD : ∀ i, j < i → (cubeSeq C eMc K.M₁ heMc j hj c).Ω i = ∅ := fun i hi =>
    Finset.subset_empty.1 ((DomainSeq.Ω_anti _ hi).trans_eq (cubeSeq_Ω_succ C eMc K.M₁ heMc j hj c))
  refine (eventually_isRegularData_cubeData hr hj (cubeSeq C eMc K.M₁ heMc j hj c) hD (cubeSupport C j hj c 4) hε).mono fun V hV => ?_
  obtain ⟨U, hU, hmin, -⟩ := hO.criticalOrbit _ ε hε.le hε1 hV
  rw [h.cubeTest_eq_of_isMinimal hL hMc hM₂ (hV.mono hε1) hmin]
  refine (ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_left ?_ hs.le).trans hε2)).trans htt
  have hBε : 0 ≤ K.B₃ * ε := (mul_pos hB hε).le
  refine (NNReal.coe_le_coe.2 (Finset.sup_le (a := (⟨K.B₃ * ε, hBε⟩ : ℝ≥0)) fun p hp => ?_)).trans_eq rfl
  have h1 := hU.1 0 (Nat.zero_le _) p (by
    rw [DomainSeq.Ω_zero, Finset.inter_univ]
    exact plaquettesIn_mono (cubeSupport_mono C j hj c (by norm_num : 1 ≤ 4)) hp)
  rw [div_self (C.spacing_pos 0).ne', one_pow, mul_one] at h1
  exact NNReal.coe_le_coe.1 h1

/-- **The test function of a region is one near the trivial field.** -/
theorem HistoryTests.eventually_regionTest_eq_one {H : HistoryTests C G} {K : MinimiserConstants G H.cubeTest.r L}
    (h : K.IsMinimalOrbit H.cubeTest.hr H.cubeTest.hG) (hL : C.L = L) (hMc : K.R₂ * K.M₁ ≤ C.L ^ H.cubeTest.eMc) (hM₂ : H.cubeTest.eMc ≤ C.eM₂)
    (hM₁ : H.cubeTest.M₁ = K.M₁) (ha₀ : H.cubeTest.a₀v = K.a₀v) (ha₁ : H.cubeTest.a₁v = K.a₁v) (hκ : 0 < H.κs) (hj : j ≤ C.k)
    (hε : 0 < H.ε j) (X : Finset (Site C.size)) :
    ∀ᶠ V in 𝓝 (1 : GField G (C.cellNum j)), H.regionTest j hj X V = 1 := by
  have h1 : ∀ᶠ V in 𝓝 (1 : GField G (C.cellNum j)), ∀ c : (C.s j hj).Idx, H.cubeTest.test j hj c V ≤ H.ε j := by
    refine eventually_all.2 fun c => ?_
    have h2 := h.eventually_cubeTest_le (heMc := H.cubeTest.heMc) (hj := hj) (c := c) hL hMc hM₂ hε
    unfold CubeTestParams.test
    rw [hM₁, ha₀, ha₁]
    exact h2
  refine h1.mono fun V hV => ?_
  rcases eq_or_ne j 0 with rfl | hj0
  · exact H.regionTest_zero hj X V
  rw [H.regionTest_of_ne_zero hj0, CubeTestParams.testProduct_eq_softProduct, softProduct]
  exact Finset.prod_eq_one fun c _ => softChi_eq_one hκ (ENNReal.div_le_of_le_mul ((one_mul (H.ε j)).symm ▸ hV c))

end WilsonLoop

end CoreLean
