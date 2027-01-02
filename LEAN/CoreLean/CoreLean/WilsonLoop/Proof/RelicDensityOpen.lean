module

public import CoreLean.WilsonLoop.Proof.BoxContinuity
public import CoreLean.WilsonLoop.Proof.SoftShells
public import CoreLean.WilsonLoop.Core.BoxTests
public import CoreLean.WilsonLoop.Core.GaugeFixingAnalytic
public import CoreLean.WilsonLoop.Core.RelicDensity

/-!
# The density of a relic region is positive on an open set of the slice

The new field near a component `X` of the second class has the density
`κ_X = (1 - χ_n(X^{∼-6})) 1{χ_{n,Λ} ≠ 0} w^r_X/𝒩^r_X` (Core `lem:r-term`, `eq:r-term`;
`Label.relicDensity`).  It vanishes at the trivial field, whose tests all pass.  This file finds a
field on the slice `V = 1` on `G_r`, equal to `1` off the box `Λ_X`, near which `κ_X` does not
vanish, for `𝔤 ≠ 0`.

The field is `e^{itA}` at one bond `b` of the box off the gauge tree `G_r`, and `1` elsewhere.

* The tests `f_□` of the cubes are continuous in `t` and vanish at `t = 0`.  While all of them are
  below `(1 + κ_s) ε_n`, a plaquette through `b` bounds `‖e^{itA} - 1‖` by a multiple of `ε_n`, so
  that for some `t` the largest test is between `ε_n` and `(1 + κ_s) ε_n`.  Then every soft test is
  positive, and one is below `1`.
* A test reads the field on `□^{∼4}` only, so that the cube of the largest test is near the box, and
  lies in `X^{∼-6}`.
* `χ_{n,Λ}` and the background `V^r_Λ` read the field off the box only, where it is `1`: the
  background is `1` (`prop:free-data` at the trivial field), and the cut-offs of the weight are
  `1`, their scale `M₀ ε_n` being larger than the field.

## Main statements

* `Label.IsSmallOld.exists_vary_componentTest_lt_one`: the field, in the setting of `thm:minimiser`.
* `Label.IsSmallOld.boxBackgroundAt_one`: the background of the box at the trivial field is `1`.
* `IsTestedOperationNumbers.exists_isOpen_relicDensity_ne_zero`: the open set, along a history.

## References

* Core, `def:cube-minimiser`, `def:box-background`, `def:box-weight`, `prop:free-data`,
  `prop:box-denominator`, `lem:box-tests`, `lem:r-term`, `eq:r-term`.
-/

@[expose] public section

open Finset Filter Topology

open scoped ENNReal Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

variable {N : ℕ} {G : GaugeGroup N}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-! ### A bond of the box off the gauge tree -/

/-- **A forest which spans `Q` misses a positive bond which starts in `Q`**, for a nonempty finite
set `Q`: it has as many bonds as `Q` has points, and four positive bonds start at each point. -/
theorem RootedForest.exists_notMem {m : ℕ} {Q : Finset (Site m)} {T : Finset (Fin 4 × Site m)}
    (F : RootedForest (Q : Set (Site m)) (T : Set (Fin 4 × Site m))) (hQ : Q.Nonempty) :
    ∃ b ∉ T, b.2 ∈ Q := by
  have hcard : #T = #Q := by simpa only [Set.ncard_coe_finset] using F.ncard_eq
  obtain ⟨b, hb, hbT⟩ := exists_mem_notMem_of_card_lt_card
    (s := T) (t := (univ : Finset (Fin 4)) ×ˢ Q) (by
      rw [card_product, card_univ, Fintype.card_fin, hcard]
      have := hQ.card_pos
      omega)
  exact ⟨b, hbT, (mem_product.1 hb).2⟩

/-- **The box of a region of `prop:free-data` has a bond off its gauge tree** (Core,
`def:box-background`(ii)). -/
theorem CubeSystem.IsFreeDataRegion.exists_mem_bondsMeeting_notMem_gaugeTree {C : CubeSystem}
    {n : ℕ} {hn : n ≤ C.k} {Z Λ : Finset (Site C.size)} (h : C.IsFreeDataRegion n hn Z Λ)
    (S : LatticeSymm (C.cellNum n)) :
    ∃ b ∈ C.bondsMeeting n hn Λ, b ∉ gaugeTree S ((C.cells n hn).pointsIn Λ) := by
  obtain ⟨F⟩ := h.nonempty_gaugeTreeForest S
  obtain ⟨x, hx⟩ := h.nonempty
  obtain ⟨b, hbT, hb⟩ := F.exists_notMem ⟨(C.cells n hn).cubeOf x, CubeGrid.mem_pointsIn.2
    (((h.isUnion_box.of_dvd (C.cells_side_dvd_pi hn)).mem_iff_centre x).1 hx)⟩
  exact ⟨b, Scales.mem_bondsMeeting.2 (.inl (CubeGrid.mem_pointsIn.1 hb)), hbT⟩

/-! ### A field which differs from `1` at one bond -/

namespace GField

variable {m : ℕ} (b : Fin 4 × Site m) (A : G.lie) (t : ℝ)

/-- The variation of the trivial field at one bond is `e^{itA}` there. -/
theorem vary_singleton_one_self :
    vary {b} (fun _ ↦ A) t 1 b.1 b.2 = G.oneParam A.2 t := by
  rw [vary_of_mem _ _ _ (mem_singleton_self b)]
  exact mul_one _

/-- The variation of the trivial field at one bond is `1` at the other bonds. -/
theorem vary_singleton_one_of_ne {c : Fin 4 × Site m} (h : c ≠ b) :
    vary {b} (fun _ ↦ A) t 1 c.1 c.2 = 1 :=
  vary_of_notMem _ _ _ (mt mem_singleton.1 h)

/-- **The variation of the trivial field at one bond is within `t ‖A‖` of `1`**, for `t ≥ 0` (Core,
`lem:logarithm`). -/
theorem norm_vary_singleton_one_sub_one_le (ht : 0 ≤ t) (μ : Fin 4) (x : Site m) :
    ‖((vary {b} (fun _ ↦ A) t (1 : GField G m) μ x : GLN) : Mat) - 1‖ ≤ t * ‖(A : Mat)‖ := by
  by_cases h : (μ, x) = b
  · subst h
    have h := norm_expU_I_smul_sub_one_le (G.smul_mem_lie A.2 t).1
    rw [vary_singleton_one_self (μ, x), GaugeGroup.coe_oneParam, mul_smul]
    rwa [norm_smul, Complex.norm_real, Real.norm_of_nonneg ht] at h
  · rw [vary_singleton_one_of_ne b A t h]
    simpa using mul_nonneg ht (norm_nonneg _)

/-- **A plaquette through the bond of a one-bond variation** (Core, `def:group`,
`lem:logarithm`(iii)): in the normalised Hilbert–Schmidt norm it is at least `(2/π) ‖A‖/√N` at
`t = 1`, for `‖A‖ ≤ π`. -/
theorem norm_le_plaqDev_vary_singleton_one [NeZero m] (hm : 2 ≤ m) (hA : ‖(A : Mat)‖ ≤ Real.pi)
    {ν : Fin 4} (hν : ν ≠ b.1) :
    ‖(A : Mat)‖ ≤ Real.pi / 2 *
      (√N * plaqDev (vary {b} (fun _ ↦ A) 1 (1 : GField G m)) (b.2, b.1, ν)) := by
  have : Fact (1 < m) := ⟨hm⟩
  have hne : b.2 + unit m ν ≠ b.2 := fun h ↦ one_ne_zero
    ((Pi.single_eq_same (M := fun _ ↦ ZMod m) ν 1).symm.trans
      (congrFun (add_eq_left.1 h) ν))
  have hplaq : plaq (vary {b} (fun _ ↦ A) 1 (1 : GField G m)).toConfig b.1 ν b.2 =
      expU (Complex.I • (A : Mat)) := by
    have h₁ := vary_singleton_one_of_ne b A 1 (c := (ν, b.2 + unit m b.1)) fun h ↦
      hν (congrArg Prod.fst h)
    have h₂ := vary_singleton_one_of_ne b A 1 (c := (b.1, b.2 + unit m ν)) fun h ↦
      hne (congrArg Prod.snd h)
    have h₃ := vary_singleton_one_of_ne b A 1 (c := (ν, b.2)) fun h ↦ hν (congrArg Prod.fst h)
    simp only [plaq_eq, toConfig, vary_singleton_one_self, h₁, h₂, h₃]
    simp
  have h := mul_norm_le_norm_expU_sub_expU A.2.1 hA zero_le_one le_rfl
  rw [one_mul, sub_self, zero_smul, smul_zero, norm_sub_rev] at h
  simp only [expU_zero, Units.val_one] at h
  refine h.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  rw [coe_plaqDev, hplaq]
  exact opNorm_le_sqrt_mul_hs _

/-- The one-bond variation is continuous in `t`. -/
theorem continuous_vary_singleton_one :
    Continuous fun t ↦ vary {b} (fun _ ↦ A) t (1 : GField G m) :=
  (continuous_vary fun _ ↦ A).comp (continuous_id.prodMk continuous_const)

end GField

/-- **For `𝔤 ≠ 0` there are elements of `𝔤` of every operator norm.** -/
theorem _root_.CoreLean.GaugeGroup.LieSpace.exists_norm_coe_eq (hG : G.LieInput)
    [Nontrivial (GaugeGroup.LieSpace hG)] {τ : ℝ} (hτ : 0 ≤ τ) :
    ∃ A : G.lie, ‖(A : Mat)‖ = τ := by
  obtain ⟨X, hX⟩ := exists_ne (0 : GaugeGroup.LieSpace hG)
  have hX' : GaugeGroup.LieSpace.val X ≠ 0 := fun h ↦
    hX (GaugeGroup.LieSpace.ext (h.trans (map_zero _).symm))
  refine ⟨⟨GaugeGroup.LieSpace.val ((τ / ‖GaugeGroup.LieSpace.val X‖) • X),
    GaugeGroup.LieSpace.val_mem _⟩, ?_⟩
  change ‖GaugeGroup.LieSpace.val ((τ / ‖GaugeGroup.LieSpace.val X‖) • X)‖ = τ
  rw [map_smul, norm_smul, Real.norm_of_nonneg (by positivity),
    div_mul_cancel₀ _ (norm_ne_zero_iff.2 hX')]

/-! ### A field whose tests pass, one of them in part -/

section Tests

variable [CompactSpace G.carrier] {C : CubeSystem} {n : ℕ} {ℓ : Label C n}
  {X : Finset (C.pi n ℓ.ord_le).Idx}

/-- **The test function of the top label does not vanish** iff the tests of all cubes of `𝗌_n` are
below the cut-off `(1 + κ_s) ε_n` (Core, `def:density`, `def:soft-test`). -/
theorem HistoryTests.labelTest_top_ne_zero_iff {H : HistoryTests C G} (hn₀ : n ≠ 0) (hn : n ≤ C.k)
    (hκ : 0 < H.κs) (hε : H.ε n ≠ 0) (hε' : H.ε n ≠ ∞) {V : GField G (C.cellNum n)} :
    H.labelTest (Label.top C n hn) V ≠ 0 ↔
      ∀ c, H.cubeTest.test n hn c V < (1 + ENNReal.ofReal H.κs) * H.ε n := by
  have hT : (Label.top C n hn).densityTestRegion = univ := by
    rw [Label.densityTestRegion_eq_Ω _ (by simp [Label.relicsAt])]
    simp
  rw [HistoryTests.labelTest, H.regionTest_of_ne_zero hn₀, hT,
    CubeTestParams.testProduct_eq_softProduct, softProduct_ne_zero_iff hκ hε hε']
  simp [CubeGrid.mem_inner]

/-- **A cube of `𝗌_n` whose test sees the box lies in `X^{∼-6}`** (Core, the proof of
`lem:box-tests`): if `f_□` takes different values at two fields which agree off the box `Λ_X`, the
set `□^{∼4}` meets `Λ_X`, and the centre of `□` lies in `W_{n-1}^{∼1} ⊂ W_{n-1}^{∼4} ⊂ X^{∼-6}`. -/
theorem Label.IsSmallOld.mem_inner_componentCore_of_test_ne {Q : OperationParams}
    (hX : ℓ.IsSmallOld Q X) (T : CubeTestParams C G) {c : (C.s n ℓ.ord_le).Idx}
    {V W : GField G (C.cellNum n)}
    (hVW : V ∈ GField.extensions (C.bondsMeeting n ℓ.ord_le (ℓ.treatedBox Q X)) W)
    (h : T.test n ℓ.ord_le c V ≠ T.test n ℓ.ord_le c W) :
    c ∈ (C.s n ℓ.ord_le).inner (ℓ.componentCore X) := by
  have hc : (C.s n ℓ.ord_le).centre c ∈ ℓ.oldNbhd X (n - 1) 1 := by
    by_contra hc
    refine h (T.test_congr fun b hb ↦ hVW b fun hb' ↦ ?_)
    have hd := disjoint_left.1 (hX.disjoint_cubeSupport_treatedBox_of_notMem hc)
    obtain ⟨h₁, h₂⟩ := mem_bondsIn.1 hb
    exact (Scales.mem_bondsMeeting.1 hb').elim (hd (CubeGrid.mem_pointsIn.1 h₁))
      (hd (CubeGrid.mem_pointsIn.1 h₂))
  refine CubeGrid.mem_inner.2 (((hX.isUnion_s_oldNbhd 1).centre_mem_iff c).1 hc |>.trans ?_)
  exact (ℓ.oldNbhd_mono (by norm_num)).trans hX.oldNbhd_subset_shrinkSites

variable [NeZero N] {r : ℝ} {L : ℕ} {K : MinimiserConstants G r L} {hr : G.IsLogRadius r}
  {hG : G.LieInput} {eMc : ℕ}

/-- **The largest test of a one-bond variation passes every value below `(1 + κ_s) ε_n`** (Core,
`def:cube-minimiser`(ii), `def:soft-test`), at a value `θ` between `ε_n` and the cut-off, for
`4 √N ε_n ≤ ‖A‖` and `15 ‖A‖ < a^v_1`: the tests are continuous in `t`, as the data stay regular,
and vanish at `t = 0`; if all of them were below the cut-off at `t = 1`, a plaquette through the
bond would be at most `2 (1 + κ_s) ε_n`. -/
theorem HistoryTests.MinimiserSetting.exists_vary_sup_test_eq {H : HistoryTests C G}
    (hS : H.MinimiserSetting K hr hG eMc) (hn₀ : n ≠ 0) (hn : n ≤ C.k) (hR : 7 ≤ C.R n)
    (hκ : 0 < H.κs) (hκ' : H.κs ≤ 1 / 4) (hε : 0 < (H.ε n).toReal)
    (b : Fin 4 × Site (C.cellNum n)) {A : G.lie} (hA : 4 * √N * (H.ε n).toReal ≤ ‖(A : Mat)‖)
    (hA' : 15 * ‖(A : Mat)‖ < H.cubeTest.a₁v) {θ : ℝ≥0∞}
    (hθ : θ < (1 + ENNReal.ofReal H.κs) * H.ε n) :
    ∃ t ∈ Set.Icc (0 : ℝ) 1, (univ.sup fun c ↦
      H.cubeTest.test n hn c (GField.vary {b} (fun _ ↦ A) t 1)) = θ := by
  have ht := ENNReal.toReal_pos_iff.1 hε
  have ha₁ : H.cubeTest.a₁v < 1 := by
    rw [hS.cubeTest_eq]
    exact K.a₁v_le_r.trans_lt hr.lt_one
  have hA₀ := norm_nonneg (A : Mat)
  have hcont : ContinuousOn (fun t ↦ univ.sup fun c ↦
      H.cubeTest.test n hn c (GField.vary {b} (fun _ ↦ A) t 1)) (Set.Icc 0 1) := by
    refine ContinuousOn.finset_sup_apply fun c _ t ht ↦ ContinuousAt.continuousWithinAt ?_
    refine ContinuousAt.comp (f := fun t ↦ GField.vary {b} (fun _ ↦ A) t 1)
      (hS.continuousAt_test c (ε₀ := 15 * ‖(A : Mat)‖) ?_ hA')
      (GField.continuous_vary_singleton_one b A).continuousAt
    refine H.isRegularData_cubeData_of_plaqSmallOn (by positivity) fun p _ ↦ ?_
    exact GField.plaqDev_le_of_norm_sub_one_le (fun μ x ↦
      (GField.norm_vary_singleton_one_sub_one_le b A t ht.1 μ x).trans
        (mul_le_of_le_one_left hA₀ ht.2)) (by linarith) p
  refine intermediate_value_Icc zero_le_one hcont ⟨?_, ?_⟩
  · simp [hS.test_one]
  by_contra! hlt
  have hV := (H.labelTest_top_ne_zero_iff hn₀ hn hκ ht.1.ne' ht.2.ne).2 fun c ↦
    ((le_sup (f := fun c ↦ H.cubeTest.test n hn c (GField.vary {b} (fun _ ↦ A) 1 1))
      (mem_univ c)).trans_lt hlt).trans hθ
  obtain ⟨ν, hν⟩ := exists_ne b.1
  have h₁ := GField.norm_le_plaqDev_vary_singleton_one b A (C.two_le_cellNum n)
    (by linarith [Real.pi_gt_three]) hν
  have h₂ := HistoryTests.plaqDev_le_of_regionTest_ne_zero hS.parameterBounds hn₀ hR hκ ht.1.ne'
    ht.2.ne hV (p := (b.2, b.1, ν)) hν.symm
    (DomainSeq.centre_mem_plaqCornerSites hn b.2 b.1 ν).1 (by
      rw [Label.densityTestRegion_eq_Ω _ (by simp [Label.relicsAt])]
      simp [CubeGrid.mem_inner])
  have hN : 0 < √(N : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast NeZero.pos N)
  have h₃ : (plaqDev (GField.vary {b} (fun _ ↦ A) 1 1) (b.2, b.1, ν) : ℝ) ≤
      5 / 2 * (H.ε n).toReal := h₂.trans (by nlinarith)
  have h₄ := h₁.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h₃ hN.le)
    (by positivity))
  have h₅ := mul_pos hN hε
  nlinarith [Real.pi_lt_d2]

/-- **A field on the slice at which every test of the top label passes, and one of `X^{∼-6}` fails
in part** (Core, the proof of `lem:r-term`, where `1 - χ_n(X^{∼-6})` and `χ_n` are factors of the
density): the variation `e^{itA}` of the trivial field at a bond `b` with an end in the box `Λ_X`,
at some `t ∈ [0, 1]`, for `4 √N ε_n ≤ ‖A‖` and `15 ‖A‖ < a^v_1`. -/
theorem Label.IsSmallOld.exists_vary_componentTest_lt_one {Q : OperationParams}
    (hX : ℓ.IsSmallOld Q X) {H : HistoryTests C G} (hS : H.MinimiserSetting K hr hG eMc)
    (hR : 7 ≤ C.R n) (hκ : 0 < H.κs) (hκ' : H.κs ≤ 1 / 4) (hε : 0 < (H.ε n).toReal)
    {b : Fin 4 × Site (C.cellNum n)} (hb : b ∈ C.bondsMeeting n ℓ.ord_le (ℓ.treatedBox Q X))
    {A : G.lie} (hA : 4 * √N * (H.ε n).toReal ≤ ‖(A : Mat)‖)
    (hA' : 15 * ‖(A : Mat)‖ < H.cubeTest.a₁v) :
    ∃ t ∈ Set.Icc (0 : ℝ) 1,
      H.labelTest (Label.top C n ℓ.ord_le) (GField.vary {b} (fun _ ↦ A) t 1) ≠ 0 ∧
        ℓ.componentTest X H (GField.vary {b} (fun _ ↦ A) t 1) < 1 := by
  have ht := ENNReal.toReal_pos_iff.1 hε
  have hn₀ := Nat.ne_zero_of_lt hX.oldOrder_lt
  have h₁ : H.ε n < (1 + ENNReal.ofReal H.κs) * H.ε n := by
    rw [add_mul, one_mul]
    exact ENNReal.lt_add_right ht.2.ne (mul_ne_zero (ENNReal.ofReal_pos.2 hκ).ne' ht.1.ne')
  obtain ⟨θ, hεθ, hθ⟩ := exists_between h₁
  obtain ⟨t, htI, hsup⟩ := hS.exists_vary_sup_test_eq hn₀ ℓ.ord_le hR hκ hκ' hε b hA hA' hθ
  refine ⟨t, htI, (H.labelTest_top_ne_zero_iff hn₀ _ hκ ht.1.ne' ht.2.ne).2 fun c ↦
    (le_sup (mem_univ c)).trans_lt (hsup.trans_lt hθ), ?_⟩
  obtain ⟨c, -, hc⟩ := exists_mem_eq_sup _
    ⟨(C.s n ℓ.ord_le).cubeOf 0, mem_univ _⟩
    fun c ↦ H.cubeTest.test n ℓ.ord_le c (GField.vary {b} (fun _ ↦ A) t 1)
  have hcε : H.ε n < H.cubeTest.test n ℓ.ord_le c (GField.vary {b} (fun _ ↦ A) t 1) :=
    hεθ.trans_eq (hsup.symm.trans hc)
  have hext := GField.extensions_mono (singleton_subset_iff.2 hb) 1
    (GField.vary_mem_extensions (T := {b}) (fun _ ↦ A) t 1)
  have hcX := hX.mem_inner_componentCore_of_test_ne H.cubeTest hext (c := c) <| by
    rw [hS.test_one]
    exact (pos_of_gt hcε).ne'
  rw [Label.componentTest, H.regionTest_of_ne_zero hn₀, CubeTestParams.testProduct_eq_softProduct,
    ← sub_pos]
  exact (one_sub_softProduct_pos_iff hκ ht.1.ne' ht.2.ne).2 ⟨c, hcX, hcε⟩

/-! ### The background of the box at the trivial field -/

/-- **The background of the box at the trivial field is `1`** (Core, `def:box-background`(iii),
`prop:free-data`(i), (ii) with the extension `V^e = 1` and `ε = 0`): the critical orbit has an
element which agrees with `1` on the entry bonds, and it is `e^{iB}` with `‖B‖_∞ ≤ 0`. -/
theorem Label.IsSmallOld.boxBackgroundAt_one {P : ROperationParams}
    (hX : ℓ.IsSmallOld P.toOperationParams X) {𝔫 : StageNumbers C G}
    (hS : 𝔫.MinimiserSetting K hr hG eMc) {c₉ B₈ : ℝ}
    (hF : K.IsFreeDataConstants hr hG eMc c₉ B₈) (R : SignedPerm (Fin 4)) :
    𝔫.cubeTest.HasBoxBackground 𝔫.𝔱 n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X)
        (ℓ.treatedBox P.toOperationParams X) (c₉ * (C.M : ℝ)⁻¹ ^ 10)
        (LatticeSymm.ofSignedPerm R) 1 ∧
      ℓ.boxBackgroundAt P X 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) 1 = 1 := by
  have hreg := hX.isFreeDataRegion
  rw [boxBackgroundAt_def, hS.cubeTest_eq]
  have H := hF.property C hS.L_eq hS.eMc_le_mT hS.eMc_le_eM₂ 𝔫.𝔱 n ℓ.ord_le hX.one_le _ _ hreg
    1 1 0 (GField.self_mem_extensions _ 1)
    (fun p _ ↦ (congrArg NNReal.toReal (plaqDev_one (n := C.cellNum n) p)).le)
    (by simpa using hF.pos.le)
    (by simpa using hF.pos.le)
  have hbg := H.orbit.hasBoxBackground_of_isFreeDataRegion hreg (LatticeSymm.ofSignedPerm R)
  refine ⟨hbg, CubeTestParams.boxBackground_eq_of_mem hbg ⟨?_, fun _ _ ↦ rfl⟩⟩
  obtain ⟨W, hW, hWe⟩ := H.exists_eq_on_entryBonds
  obtain ⟨B, hB, rfl⟩ := H.eq_vary W hW hWe
  have hB₀ : B = fun _ ↦ ⟨0, G.zero_mem_lie⟩ := funext fun c ↦ Subtype.ext <|
    norm_le_zero_iff.1 (by simpa using hB c)
  rwa [hB₀, GField.vary_zero_left] at hW

omit [NeZero N] in
/-- **The weight of the box does not vanish at a field near `1` which is `1` off the box** (Core,
`def:box-weight`(i), `eq:box-weight`), where the background at the trivial field is `1`: then it is
`1` at this field, `V' = V`, and every cut-off is `1` if `‖V(b) - 1‖ ≤ t/2` with `t ≤ M₀ ε_n`. -/
theorem Label.boxWeight_ne_zero_of_mem_extensions_one {P : ROperationParams}
    {𝔫 : StageNumbers C G} {R : SignedPerm (Fin 4)} {s t : ℝ} {V : GField G (C.cellNum n)}
    (hκ : 0 < 𝔫.κs) (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) (ht : t ≤ P.M₀ * (𝔫.ε n).toReal)
    (hbg : 𝔫.cubeTest.HasBoxBackground 𝔫.𝔱 n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X)
      (ℓ.treatedBox P.toOperationParams X) s (LatticeSymm.ofSignedPerm R) 1)
    (hbg₁ : ℓ.boxBackgroundAt P X 𝔫 R s 1 = 1)
    (hV : V ∈ GField.extensions (ℓ.treatedBoxBonds P X) 1)
    (hV₁ : ∀ b, bondDeviation V 1 b ≤ ENNReal.ofReal (t / 2))
    (hdef : 𝔫.cubeTest.IsFreeDefined 𝔫.𝔱 n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X) V) :
    ℓ.boxWeight P X 𝔫 R s V ≠ 0 := by
  have hV₂ : ℓ.boxBackgroundAt P X 𝔫 R s V = 1 :=
    (CubeTestParams.boxBackground_eq_of_mem_extensions hbg hV).trans hbg₁
  refine boxWeight_ne_zero_iff.2
    ⟨⟨(CubeTestParams.hasBoxBackground_iff_of_mem_extensions hV).2 hbg, fun b _ ↦ ?_, hdef⟩,
      CubeTestParams.boxWeightCutoff_ne_zero_iff.2 fun b _ ↦ ?_⟩
  · rw [← boxBackgroundAt_def, hV₂]
    exact (hV₁ b).trans_lt (ENNReal.ofReal_lt_one.2 (by linarith))
  · rw [← boxBackgroundAt_def, hV₂, softChiReal_eq_one hκ]
    · exact one_ne_zero
    · exact div_le_one_of_le₀ ((norm_bondLog_le_of_bondDeviation_le ht₀ ht₁ (hV₁ b)).trans ht)
        (ht₀.trans ht)

omit [NeZero N] in
/-- **The test of the box reads the outer field only** (Core, `def:box-background`(i)): `f_{n,Λ}` is
an infimum over the extensions. -/
theorem CubeTestParams.boxTestFactor_eq_of_mem_extensions {T : CubeTestParams C G}
    {𝔱 : TransportRule G C.toScales} {hn : n ≤ C.k} {Z Λ S : Finset (Site C.size)} {κ ε : ℝ}
    {V W : GField G (C.cellNum n)} (h : W ∈ GField.extensions (C.bondsMeeting n hn Λ) V) :
    T.boxTestFactor 𝔱 n hn Z Λ κ ε S W = T.boxTestFactor 𝔱 n hn Z Λ κ ε S V := by
  rw [boxTestFactor, boxTestFactor, boxTest, boxTest, GField.extensions_eq_of_mem h]

/-- **The tests of the box pass at a field which is `1` off the box and passes the tests of the top
label** (Core, `def:box-background`(i), `prop:box-background`): `χ_{n,Λ}` has its value at the
trivial field (`isBoxTested_one`). -/
theorem Label.IsSmallOld.isBoxTested_of_mem_extensions_one {P : ROperationParams}
    (hX : ℓ.IsSmallOld P.toOperationParams X) {𝔫 : StageNumbers C G}
    (hS : 𝔫.MinimiserSetting K hr hG eMc) (hκ : 0 < 𝔫.κs) (h𝔱 : 𝔫.𝔱.TransportsOne)
    (hε : 0 < (𝔫.ε n).toReal) {V : GField G (C.cellNum n)}
    (hV : V ∈ GField.extensions (ℓ.treatedBoxBonds P X) 1)
    (htop : 𝔫.labelTest (Label.top C n ℓ.ord_le) V ≠ 0) : ℓ.IsBoxTested P X 𝔫 V where
  boxTestFactorAt_ne_zero := by
    rw [Label.boxTestFactorAt, CubeTestParams.boxTestFactor_eq_of_mem_extensions hV]
    exact (hX.isBoxTested_one hS hκ h𝔱).boxTestFactorAt_ne_zero
  testProduct_ne_zero := by
    have ht := ENNReal.toReal_pos_iff.1 hε
    rw [CubeTestParams.testProduct_eq_softProduct, softProduct_ne_zero_iff hκ ht.1.ne' ht.2.ne]
    exact fun c _ ↦ (HistoryTests.labelTest_top_ne_zero_iff (Nat.ne_zero_of_lt hX.oldOrder_lt)
      ℓ.ord_le hκ ht.1.ne' ht.2.ne).1 htop c

/-- **Where `κ_X` does not vanish** (Core, `lem:r-term`, `eq:r-term`), if the weight of the box is a
Borel function: none of its four factors does. -/
theorem Label.relicDensity_ne_zero_iff {P : ROperationParams} {𝔫 : StageNumbers C G}
    {R : SignedPerm (Fin 4)} {s : ℝ} (H : ℓ.IsBoxWeightMeasurable P X 𝔫 R s)
    {V : GField G (C.cellNum n)} :
    ℓ.relicDensity P X 𝔫 R s V ≠ 0 ↔ ℓ.componentTest X 𝔫.toHistoryTests V < 1 ∧
      ℓ.boxTestFactorAt P X 𝔫 V ≠ 0 ∧ ℓ.boxWeight P X 𝔫 R s V ≠ 0 ∧
        ℓ.boxNormaliser P X 𝔫 R s V ≠ 0 := by
  have h₁ : (1 - ℓ.componentTest X 𝔫.toHistoryTests V ≠ 0) ↔
      ℓ.componentTest X 𝔫.toHistoryTests V < 1 := by
    rw [sub_ne_zero, ne_comm, (ℓ.componentTest_mem_Icc X _ V).2.lt_iff_ne]
  rw [← NNReal.coe_ne_zero, relicDensity_eq H, mul_ne_zero_iff, h₁, Set.indicator_apply_ne_zero]
  simp [Function.mem_support, ENNReal.toReal_eq_zero_iff, boxNormaliser_ne_top]

end Tests

/-! ### The open set along a history -/

namespace ParameterConstants.TubeSetting.IsTestedOperationNumbers

variable [CompactSpace G.carrier] [NeZero N] {L : ℕ} {PC : ParameterConstants L}
  {S : PC.TubeSetting} {𝔇 : RunData S.cubeSystem G}

/-- **The size of the field `e^{itA}` against the thresholds** (Core `eq:relic-data-room`, the
remark after `lem:box-cutoffs`): `60 √N ε_n` is at most `M₀ ε_n` and at most `δ̄_n`, for
`M₀ ≥ 4.4 · 10⁸ √N B₈ M⁹`. -/
theorem _root_.CoreLean.WilsonLoop.RunData.IsTestedBoxNumbers.sixty_mul_sqrt_mul_ε_le
    {n : ℕ} {b : 𝔇.BoxConstants}
    (hn : 𝔇.IsTestedBoxNumbers PC.admissibleConstants S.ref PC.γ b n) (hR : S.IsRunData 𝔇)
    (hM₀ : ∀ j, (𝔇.op j).M₀ = b.cutoffScale N S.cubeSystem.M) (hκ : 0 ≤ 𝔇.c.κs) :
    60 * √N * (𝔇.c.ε n).toReal ≤ (𝔇.op n).M₀ * (𝔇.c.ε n).toReal ∧
      60 * √N * (𝔇.c.ε n).toReal ≤ 𝔇.δ n := by
  have hε := (𝔇.c.ε n).toReal_nonneg
  have hM : (1 : ℝ) ≤ S.cubeSystem.M := by
    exact_mod_cast pow_pos S.cubeSystem.L_pos S.cubeSystem.eM
  have hB := b.one_le_B₈
  have h₁ : 60 * √N ≤ (𝔇.op n).M₀ := by
    rw [hM₀]
    refine le_trans ?_ (b.le_cutoffScale_right N _)
    have h₂ : 1 ≤ b.B₈ * (S.cubeSystem.M : ℝ) ^ 9 := one_le_mul_of_one_le_of_one_le hB
      (one_le_pow₀ hM)
    have h₃ := le_mul_of_one_le_right (Real.sqrt_nonneg N) h₂
    nlinarith [Real.sqrt_nonneg N]
  have h₂ := mul_le_mul_of_nonneg_right h₁ hε
  refine ⟨h₂, le_trans ?_ (hn.plaquette_bound_le_δ hR)⟩
  have h₃ : 0 ≤ 5 * b.B₈ * (S.cubeSystem.M : ℝ) ^ 6 * (𝔇.c.ε n).toReal := by positivity
  have h₄ := mul_nonneg hκ (mul_nonneg (𝔇.op n).M₀_pos.le hε)
  nlinarith [mul_nonneg (𝔇.op n).M₀_pos.le hε]

/-- **Continuity of the weight of the box in the new field** (Core `def:box-weight`(i),
`prop:box-background`) along a history, at fields at which the tests of the top label and of the
box do not vanish. -/
theorem continuousAt_boxWeight (h : S.IsTestedOperationNumbers 𝔇) (hR : S.IsRunData 𝔇)
    (hop : S.IsOperationNumbers 𝔇) {x : ℕ → ℝ} (hx : S.tube.IsHistory S.K S.k x) {n : ℕ}
    {ℓ : Label S.cubeSystem n} {X : Finset (S.cubeSystem.pi n ℓ.ord_le).Idx}
    (hX : ℓ.IsSmallOld (𝔇.op n).toOperationParams X) (R : SignedPerm (Fin 4))
    {V₀ : GField G (S.cubeSystem.cellNum n)}
    (hV : 𝔇.c.historyTests.labelTest (Label.top S.cubeSystem n ℓ.ord_le) V₀ ≠ 0)
    (hbox : ℓ.IsBoxTested (𝔇.op n) X (𝔇.c.stageNumbers (S.parameterSystem x).coupling) V₀) :
    ContinuousAt (ℓ.boxWeight (𝔇.op n) X
      (𝔇.c.stageNumbers (S.parameterSystem x).coupling) R 𝔇.s) V₀ := by
  obtain ⟨b, c, H⟩ := h.exists_isBoxNumbersAt hR hop hx ℓ.ord_le
  obtain ⟨hclosed, hbg⟩ :=
    h.isClosed_criticalSmallSet_and_eventually_boxBackgroundProperty hR hop hx hX hV hbox H
  have hB := b.one_le_B₈
  have ha := (H.box.plaquette_bound_le_δ hR).trans_lt (h.δ_lt n ℓ.ord_le)
  have ha₁ : 𝔇.c.a₁v < 1 := 𝔇.c.minimiser.a₁v_le_r.trans_lt 𝔇.c.hr.lt_one
  refine hX.continuousAt_boxWeight H.stage.minimiserSetting H.stage.κs_pos H.ε_pos ?_ ha hclosed
    (hbg.mono fun V h ↦ ⟨h.hasBoxBackground_of_isFreeDataRegion hX.isFreeDataRegion _,
      h.plaqSmallOn R.perm fun μ ↦ decide (R.sign μ = 1)⟩)
  have h₁ : 0 ≤ 5 * b.B₈ * (S.cubeSystem.M : ℝ) ^ 6 * (𝔇.c.ε n).toReal := by positivity
  have h₂ := mul_pos (add_pos one_pos H.stage.κs_pos) (mul_pos (𝔇.op n).M₀_pos H.ε_pos)
  change 0 < (1 + 𝔇.c.κs) * ((𝔇.op n).M₀ * (𝔇.c.ε n).toReal) at h₂
  change (1 + 𝔇.c.κs) * ((𝔇.op n).M₀ * (𝔇.c.ε n).toReal) < 1
  linarith

/-- **A field on the slice near which the density of a relic region will not vanish** (Core,
`lem:r-term`), for `𝔤 ≠ 0`: it is `1` on `G_r` and off the bonds with an end in the box `Λ_X`, its
values are within `4 √N ε_n` of `1`, every test of the top label passes, and `χ_n(X^{∼-6}) < 1`. -/
theorem exists_field_componentTest_lt_one [Nontrivial (GaugeGroup.LieSpace 𝔇.c.hG)]
    (h : S.IsTestedOperationNumbers 𝔇) (hR : S.IsRunData 𝔇)
    (hop : S.IsOperationNumbers 𝔇) {x : ℕ → ℝ} (hx : S.tube.IsHistory S.K S.k x) {n : ℕ}
    {ℓ : Label S.cubeSystem n} {X : Finset (S.cubeSystem.pi n ℓ.ord_le).Idx}
    (hX : ℓ.IsSmallOld (𝔇.op n).toOperationParams X) (R : SignedPerm (Fin 4)) :
    ∃ E : GField G (S.cubeSystem.cellNum n),
      (∀ c ∈ ℓ.boxGaugeTreeAt (𝔇.op n) X R, E c.1 c.2 = 1) ∧
      E ∈ GField.extensions (ℓ.treatedBoxBonds (𝔇.op n) X) 1 ∧
      (∀ μ y, ‖((E μ y : GLN) : Mat) - 1‖ ≤ 4 * √N * (𝔇.c.ε n).toReal) ∧
      𝔇.c.historyTests.labelTest (Label.top S.cubeSystem n ℓ.ord_le) E ≠ 0 ∧
      ℓ.componentTest X 𝔇.c.historyTests E < 1 := by
  obtain ⟨B, c, H⟩ := h.exists_isBoxNumbersAt hR hop hx ℓ.ord_le
  have hτδ := (H.box.sixty_mul_sqrt_mul_ε_le hR H.M₀_eq H.stage.κs_pos.le).2
  obtain ⟨A, hA⟩ := GaugeGroup.LieSpace.exists_norm_coe_eq 𝔇.c.hG
    (τ := 4 * √N * (𝔇.c.ε n).toReal) (by positivity)
  obtain ⟨b, hb, hbT⟩ := hX.isFreeDataRegion.exists_mem_bondsMeeting_notMem_gaugeTree
    (LatticeSymm.ofSignedPerm R)
  obtain ⟨t, ht, htop, hcore⟩ := hX.exists_vary_componentTest_lt_one
    (H := 𝔇.c.historyTests) H.stage.minimiserSetting H.box.seven_le_R H.stage.κs_pos
    H.stage.κs_le H.ε_pos hb hA.ge
    (by rw [hA]; exact (by linarith : _ ≤ 𝔇.δ n).trans_lt (h.δ_lt n ℓ.ord_le))
  refine ⟨_, fun c hc ↦ ?_, fun c hc ↦ ?_, fun μ y ↦ ?_, htop, hcore⟩
  · exact GField.vary_singleton_one_of_ne b A t fun hcb ↦ hbT (hcb ▸ hc)
  · exact GField.vary_singleton_one_of_ne b A t fun hcb ↦ hc (hcb ▸ hb)
  · exact (GField.norm_vary_singleton_one_sub_one_le b A t ht.1 μ y).trans
      ((mul_le_of_le_one_left (norm_nonneg _) ht.2).trans hA.le)

/-- **The weight of the box is positive at a field within `4 √N ε_n` of `1` which is `1` off the
box** (Core, `def:box-weight`(i), `eq:box-weight`), along a history: the background is `1`, and the
cut-offs are `1` as `8 √N ε_n ≤ M₀ ε_n`. -/
theorem boxWeight_ne_zero_of_mem_extensions_one
    (h : S.IsTestedOperationNumbers 𝔇) (hR : S.IsRunData 𝔇)
    (hop : S.IsOperationNumbers 𝔇) {x : ℕ → ℝ} (hx : S.tube.IsHistory S.K S.k x) {n : ℕ}
    {ℓ : Label S.cubeSystem n} {X : Finset (S.cubeSystem.pi n ℓ.ord_le).Idx}
    (hX : ℓ.IsSmallOld (𝔇.op n).toOperationParams X) (R : SignedPerm (Fin 4))
    {E : GField G (S.cubeSystem.cellNum n)}
    (hext : E ∈ GField.extensions (ℓ.treatedBoxBonds (𝔇.op n) X) 1)
    (hE : ∀ μ y, ‖((E μ y : GLN) : Mat) - 1‖ ≤ 4 * √N * (𝔇.c.ε n).toReal) :
    ℓ.boxWeight (𝔇.op n) X (𝔇.c.stageNumbers (S.parameterSystem x).coupling) R 𝔇.s E ≠ 0 := by
  obtain ⟨B, c, H⟩ := h.exists_isBoxNumbersAt hR hop hx ℓ.ord_le
  have hS := H.stage.minimiserSetting
  have hδ := h.δ_lt n ℓ.ord_le
  have ha₁ : 𝔇.c.a₁v < 1 := 𝔇.c.minimiser.a₁v_le_r.trans_lt 𝔇.c.hr.lt_one
  obtain ⟨hτM, hτδ⟩ := H.box.sixty_mul_sqrt_mul_ε_le hR H.M₀_eq H.stage.κs_pos.le
  have hτ : 0 ≤ 4 * √N * (𝔇.c.ε n).toReal := by positivity
  obtain ⟨hbg, hbg₁⟩ := hX.boxBackgroundAt_one hS B.isFreeDataConstants R
  rw [H.s_eq]
  refine Label.boxWeight_ne_zero_of_mem_extensions_one (t := 2 * (4 * √N * (𝔇.c.ε n).toReal))
    H.stage.κs_pos (by positivity) (by linarith) (le_trans (by linarith) hτM) hbg hbg₁ hext
    (fun c ↦ ?_) ?_
  · rw [mul_div_cancel_left₀ _ two_ne_zero]
    exact (bondDeviation_le_ofReal_iff_norm_sub_le hτ).2 (hE c.1 c.2)
  · exact hX.isFreeDataRegion.isFreeDefined_of_plaqSmallOn
      (hS.minimiserHyp_freeSeq ℓ.ord_le
        ((S.cubeSystem.pi n ℓ.ord_le).isUnion_unionSites X)).toMinimiserUniquenessHyp
      (fun p _ ↦ GField.plaqDev_le_of_norm_sub_one_le hE (by linarith) p)
      (by linarith : _ ≤ 𝔇.c.a₁v)

/-- **The test function of `X^{∼-6}` is continuous at a field within `4 √N ε_n` of `1`** (Core,
`def:cube-minimiser`(ii), `thm:minimiser`), along a history: its data are regular. -/
theorem continuousAt_componentTest
    (h : S.IsTestedOperationNumbers 𝔇) (hR : S.IsRunData 𝔇)
    (hop : S.IsOperationNumbers 𝔇) {x : ℕ → ℝ} (hx : S.tube.IsHistory S.K S.k x) {n : ℕ}
    {ℓ : Label S.cubeSystem n} (X : Finset (S.cubeSystem.pi n ℓ.ord_le).Idx)
    {E : GField G (S.cubeSystem.cellNum n)}
    (hE : ∀ μ y, ‖((E μ y : GLN) : Mat) - 1‖ ≤ 4 * √N * (𝔇.c.ε n).toReal) :
    ContinuousAt (ℓ.componentTest X 𝔇.c.historyTests) E := by
  obtain ⟨B, c, H⟩ := h.exists_isBoxNumbersAt hR hop hx ℓ.ord_le
  have hδ := h.δ_lt n ℓ.ord_le
  have ha₁ : 𝔇.c.a₁v < 1 := 𝔇.c.minimiser.a₁v_le_r.trans_lt 𝔇.c.hr.lt_one
  have hτδ := (H.box.sixty_mul_sqrt_mul_ε_le hR H.M₀_eq H.stage.κs_pos.le).2
  refine 𝔇.c.historyTests.continuousAt_regionTest (V := id) H.stage.κs_pos
    (ENNReal.toReal_pos_iff.1 H.ε_pos).1.ne' fun c _ ↦ H.stage.minimiserSetting.continuousAt_test c
      (𝔇.c.historyTests.isRegularData_cubeData_of_plaqSmallOn
        (ε := 15 * (4 * √N * (𝔇.c.ε n).toReal)) (by positivity) fun p _ ↦ ?_)
      (by linarith : _ < 𝔇.c.a₁v)
  exact GField.plaqDev_le_of_norm_sub_one_le hE (by linarith) p

/-- **The density of a relic region does not vanish on an open set which meets the slice** (Core,
`lem:r-term`, `eq:r-term`, `prop:box-denominator`), along every history, for `𝔤 ≠ 0`: for every
small and old component `X` and every `η > 0` there is an open set `U` of fields which contains a
field equal to `1` on the gauge tree `G_r` and off the bonds with an end in the box `Λ_X`, such that
at the fields of `U` the density `κ_X` does not vanish, every bond is within `δ̄_n` of `1`, and the
bonds off the box are within `η` of `1`.

For the trivial group the density vanishes everywhere: every test passes, so that
`χ_n(X^{∼-6}) = 1`. -/
theorem exists_isOpen_relicDensity_ne_zero [Nontrivial (GaugeGroup.LieSpace 𝔇.c.hG)]
    (h : S.IsTestedOperationNumbers 𝔇) (hR : S.IsRunData 𝔇)
    (hop : S.IsOperationNumbers 𝔇) {x : ℕ → ℝ} (hx : S.tube.IsHistory S.K S.k x) {n : ℕ}
    {ℓ : Label S.cubeSystem n} {X : Finset (S.cubeSystem.pi n ℓ.ord_le).Idx}
    (hX : ℓ.IsSmallOld (𝔇.op n).toOperationParams X) (R : SignedPerm (Fin 4)) {η : ℝ≥0∞}
    (hη : 0 < η) :
    ∃ U : Set (GField G (S.cubeSystem.cellNum n)), IsOpen U ∧
      (∃ E ∈ U, (∀ b ∈ ℓ.boxGaugeTreeAt (𝔇.op n) X R, E b.1 b.2 = 1) ∧
        ∀ b ∉ ℓ.treatedBoxBonds (𝔇.op n) X, E b.1 b.2 = 1) ∧
      ∀ V ∈ U, ℓ.relicDensity (𝔇.op n) X
          (𝔇.c.stageNumbers (S.parameterSystem x).coupling) R 𝔇.s V ≠ 0 ∧
        (∀ b, bondDeviation V 1 b ≤ ENNReal.ofReal (𝔇.δ n)) ∧
        ∀ b ∉ ℓ.treatedBoxBonds (𝔇.op n) X, bondDeviation V 1 b ≤ η := by
  obtain ⟨E, htree, hext, hE, htop, hcore⟩ := h.exists_field_componentTest_lt_one hR hop hx hX R
  obtain ⟨B, c, H⟩ := h.exists_isBoxNumbersAt hR hop hx ℓ.ord_le
  have hS := H.stage.minimiserSetting
  have hτ : 0 < √N * (𝔇.c.ε n).toReal :=
    mul_pos (Real.sqrt_pos.2 (by exact_mod_cast NeZero.pos N)) H.ε_pos
  have hτδ := (H.box.sixty_mul_sqrt_mul_ε_le hR H.M₀_eq H.stage.κs_pos.le).2
  have hbox := hX.isBoxTested_of_mem_extensions_one hS H.stage.κs_pos
    (H.stage.usesMeanTransports.transport_eq ▸ TransportRule.mean_transportsOne _ _) H.ε_pos hext
    htop
  have hweight := h.boxWeight_ne_zero_of_mem_extensions_one hR hop hx hX R hext hE
  have hdev (c) {τ : ℝ≥0∞} (hc : bondDeviation E 1 c < τ) :
      ∀ᶠ V in 𝓝 E, bondDeviation V 1 c ≤ τ := by
    have hcont := (continuous_bondDeviation (G := G) c).comp
      (continuous_id.prodMk (continuous_const (y := (1 : GField G (S.cubeSystem.cellNum n)))))
    exact hcont.continuousAt.eventually (ge_mem_nhds hc)
  have hlt : 4 * √N * (𝔇.c.ε n).toReal < 𝔇.δ n := by linarith
  have hnear : ∀ᶠ V in 𝓝 E, ∀ c, bondDeviation V 1 c ≤ ENNReal.ofReal (𝔇.δ n) := by
    refine eventually_all.2 fun c ↦ hdev c ?_
    rw [bondDeviation_eq_ofReal_norm_sub]
    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (norm_nonneg _)).2 ((hE c.1 c.2).trans_lt hlt)
  have hoff : ∀ᶠ V in 𝓝 E, ∀ c ∈ (ℓ.treatedBoxBonds (𝔇.op n) X)ᶜ, bondDeviation V 1 c ≤ η :=
    (eventually_all_finset _).2 fun c hc ↦ hdev c <| by
      rwa [bondDeviation_congr (V' := 1) (W' := 1) (hext c (mem_compl.1 hc)) rfl,
        bondDeviation_self]
  have hmeas := hop.hasCoreNumbers.isBoxWeightMeasurable hS hX (S.parameterSystem x).coupling R
  have hev : ∀ᶠ V in 𝓝 E, ℓ.relicDensity (𝔇.op n) X
      (𝔇.c.stageNumbers (S.parameterSystem x).coupling) R 𝔇.s V ≠ 0 := by
    filter_upwards [(h.continuousAt_componentTest hR hop hx X hE).eventually (gt_mem_nhds hcore),
      h.eventually_isBoxTested hR hop hx hX htop hbox,
      (h.continuousAt_boxWeight hR hop hx hX R htop hbox).eventually_ne hweight] with V h₁ h₂ h₃
    exact (Label.relicDensity_ne_zero_iff hmeas).2 ⟨h₁, h₂.boxTestFactorAt_ne_zero, h₃,
      hop.boxNormaliser_ne_zero hR hx ℓ.ord_le hX h₂ R⟩
  obtain ⟨U, hU, hUo, hEU⟩ := mem_nhds_iff.1 (hev.and (hnear.and hoff))
  exact ⟨U, hUo, ⟨E, hEU, htree, hext⟩, fun V hV ↦
    ⟨(hU hV).1, (hU hV).2.1, fun c hc ↦ (hU hV).2.2 c (mem_compl.2 hc)⟩⟩

end ParameterConstants.TubeSetting.IsTestedOperationNumbers

end CoreLean.WilsonLoop
