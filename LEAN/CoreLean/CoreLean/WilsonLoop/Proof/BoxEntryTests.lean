module

public import CoreLean.WilsonLoop.Core.AdmissibleDepthBound
public import CoreLean.WilsonLoop.Core.BoxDenominatorDefs
public import CoreLean.WilsonLoop.Core.BoxPlaquettes
public import CoreLean.WilsonLoop.Core.MinimiserRegime
public import CoreLean.WilsonLoop.Core.PlaquetteTestAction
public import CoreLean.WilsonLoop.Core.PreparatoryTests

/-!
# A field which passes the test of a component passes the tests of its box

Let `X` be a small and old component of a label of the order `n`, and let the test function
`χ_n(X)`, the product over the cubes of `𝗌_n` in `X`, not vanish at a field `V` of `T^{(n)}`.
Then the two tests of the box of `X` (Core, `prop:box-background`) do not vanish at `V`:

* the test function on the cubes of `X ∩ Ω_n^{∼4}` is a product over fewer cubes;
* the test `f_{n,Λ}` of the box is an infimum over the extensions of the outer field into the box,
  and `V` is one of them, so that it is enough to bound the plaquettes of `U_{n,X}(V)` in
  `X ∖ Ω_n`.  Each of them lies in `□^∼` for a cube `□` of `𝗌_n` in `X` with `□^{∼4}` in `X`, where
  `U_{n,X}(V)` is compared with the minimal configuration `U_{n,□}(V)` of the test `f_□(V)`.

The comparison is `lem:two-minimisers`(ii) with the minimal configuration of the cube as the first
configuration (`TwoMinimisersComparison.plaqDev_freeMinimiser_le_of_cube`).  This is the direction
opposite to `lem:cube-comparison`, which bounds the plaquettes of `U_{n,□}(V)`.

## Main definitions

* `MinimiserConstants.IsBoxEntryConstants`: a field which passes the test of `X` passes the tests
  of the box of `X`, for the couplings of at most `γ₀`.

## Main statements

* `Label.IsSmallOld.isBoxTested_of_plaqTestValue_le`: the tests of the box do not vanish at a field
  which passes the test of `X` and whose `U_{n,X}(V)` has plaquettes of at most `2 ε_n` in
  `X ∖ Ω_n`.
* `MinimiserConstants.TwoMinimisersComparison.exists_plaqTestValue_freeMinimiser_le`: the plaquettes
  of `U_{n,X}(V)` in `X^{∼-1}` are at most `(1 + κ_s + A e^{-δ₂ M₂ R_n}) ε_n`, where
  `χ_n(X)(V) ≠ 0`.
* `MinimiserConstants.eventually_exists_isBoxEntryConstants`: there is such a `γ₀ > 0`.

## References

* Core, `def:box-background`(i), `prop:box-background`(i), `lem:box-plaquettes`,
  `lem:cube-comparison`, `lem:two-minimisers`(ii), `def:cube-minimiser`, `cor:axial-straight`.
-/

@[expose] public section

open Filter Finset

open scoped ENNReal Topology Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]

/-! ### The field on the component, and the tests of the box -/

/-- **The plaquettes of a field which passes the test of `X`** (Core, the proof of
`prop:box-background`(i)): for `X` small and old, `κ ≤ ¼` and `R_n ≥ 7`, where the test function of
the cubes of `𝗌_n` in `X` at the threshold `ε` does not vanish, the plaquettes of `V` in `X` are at
most `5/2 ε`. -/
theorem Label.IsSmallOld.plaqSmallOn_of_testProduct_ne_zero {C : CubeSystem} {n : ℕ}
    {ℓ : Label C n} {O : OperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx}
    (hX : ℓ.IsSmallOld O X) {P : CubeTestParams C G} (hP : P.ParameterBounds) (hR : 7 ≤ C.R n)
    {κ ε : ℝ} (hκ : 0 < κ) (hκ' : κ ≤ 1 / 4) (hε : 0 < ε) {V : GField G (C.cellNum n)}
    (hV : P.testProduct n ℓ.ord_le κ (ENNReal.ofReal ε) ((C.pi n ℓ.ord_le).unionSites X) V ≠ 0) :
    C.PlaqSmallOn n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X) (5 / 2 * ε) V := by
  refine Scales.plaqSmallOn_iff.2 fun p hp hpX ↦ ?_
  have hz := (DomainSeq.centre_mem_plaqCornerSites ℓ.ord_le p.1 p.2.1 p.2.2).1
  refine (CubeTestParams.plaqDev_le_of_testProduct_ne_zero hP.M₁_le hP.eMc_le_eM₂ hR hκ
    (ENNReal.ofReal_pos.2 hε).ne' ENNReal.ofReal_ne_top (.inr ⟨hP.a₀v_nonneg, hP.a₀v_le⟩) hV
    (CubeGrid.mem_inner.2 (hX.isUnion_r.of_dvd (C.s_side_dvd_r ℓ.ord_le) _ (hpX hz)))
    (C.plaqCornerSites_subset_cubeSupport_cubeOf hp.ne hz)).trans ?_
  rw [ENNReal.toReal_ofReal hε.le]
  nlinarith

omit [NeZero N] in
/-- **The tests of the box from the minimal configuration at the field itself** (Core,
`def:box-background`(i)): let `χ_n(X)` not vanish at `V`, and let `U_{n,X}(V)` be defined with
plaquettes of at most `2 ε_n` in `X ∖ Ω_n`, in the units of the order `n`.  Then the tests of the
box do not vanish at `V`, as `V` is an extension of its outer field, and the cubes of
`X ∩ Ω_n^{∼4}` are cubes of `X`. -/
theorem Label.IsSmallOld.isBoxTested_of_plaqTestValue_le {C : CubeSystem} {n : ℕ} {ℓ : Label C n}
    {P : ROperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx}
    (hX : ℓ.IsSmallOld P.toOperationParams X) {𝔫 : StageNumbers C G} (hκ : 0 < 𝔫.κs)
    {V : GField G (C.cellNum n)}
    (hV : 𝔫.toHistoryTests.regionTest n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X) V ≠ 0)
    (hdef : 𝔫.cubeTest.IsFreeDefined 𝔫.𝔱 n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X) V)
    (hT : C.plaqTestValue n ((C.pi n ℓ.ord_le).unionSites X \ ℓ.Ω n)
      (𝔫.cubeTest.freeMinimiser 𝔫.𝔱 n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X) V) ≤
        ENNReal.ofReal (2 * (𝔫.ε n).toReal)) : ℓ.IsBoxTested P X 𝔫 V where
  boxTestFactorAt_ne_zero := by
    refine ne_of_eq_of_ne (softChi_eq_one hκ (ENNReal.div_le_of_le_mul ?_)) one_ne_zero
    rw [one_mul]
    exact (CubeTestParams.boxTest_le (GField.self_mem_extensions _ V) hdef).trans hT
  testProduct_ne_zero := by
    rw [← 𝔫.regionTest_of_ne_zero (Nat.one_le_iff_ne_zero.1 hX.one_le)]
    exact 𝔫.regionTest_ne_zero_of_inner_subset (CubeGrid.inner_mono inter_subset_left)
      (fun _ _ _ _ ↦ rfl) hV

/-- **Large cubes for small couplings** (Core, `def:admissible`(iii)): `b ≤ R_n` at every order of
every admissible system with a small last coupling, as `R_n ≥ (log ĝ_n⁻²)^r` with `r ≥ 2`. -/
theorem AdmissibleConstants.eventually_forall_le_R
    (a : AdmissibleConstants) (b : ℝ) :
    ∀ᶠ γ in 𝓝[>] (0 : ℝ), ∀ ⦃S : ParameterSystem⦄ ⦃ĝ : ℕ → ℝ⦄, S.IsAdmissible a ĝ →
      ĝ S.k ≤ γ → ∀ n ≤ S.k, b ≤ S.R n := by
  filter_upwards [a.eventually_forall_log_ref
    ((tendsto_rpow_atTop (two_pos.trans_le a.two_le_r)).eventually_ge_atTop b)]
    with γ hγ S ĝ hS hg n hn
  exact (hγ hS hg n hn).trans (hS.log_rpow_le_R hn)

namespace MinimiserConstants

variable {r : ℝ} {L : ℕ} {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput}
  {eMc : ℕ}

/-! ### The minimal configuration of the component -/

/-- **The minimal configuration of a component at a field which passes its test** (Core,
`prop:box-background`, `lem:box-plaquettes`; `lem:two-minimisers`(ii)): there are numbers `c > 0`
and `A ≥ 0` such that for `X` small and old, `R_n ≥ 21`, `κ ≤ ¼` and `ε ≤ c`, where the test
function of the cubes of `𝗌_n` in `X` at the threshold `ε` does not vanish, `U_{n,X}(V)` is defined,
and for the plaquettes `p` of `T^{(0)}` in `X^{∼-1}`

`(a_n/a_0)² |U_{n,X}(V)(∂p) - 1| ≤ (1 + κ + A e^{-δ₂ M₂ R_n}) ε`.

The plaquette lies in `□^∼` for a cube `□` of `𝗌_n` in `X` with `□^{∼4}` in `X`.  In `□^{∼4}` both
`U_{n,X}(V)` and the minimal configuration of the test `f_□(V) < (1 + κ) ε` have the averages `V` on
the top layer, and on the lower layers, far from `□^∼`, their averages differ by a multiple of `ε`
(`cor:axial-straight`). -/
theorem TwoMinimisersComparison.exists_plaqTestValue_freeMinimiser_le {Kd : BackgroundFieldNumbers}
    {Q : LocalisedBackgroundConstants} (h : K.TwoMinimisersComparison hr hG eMc Kd Q)
    (hK : K.IsMinimalOrbit hr hG) (hMc : K.R₂ * K.M₁ ≤ L ^ eMc) :
    ∃ c > (0 : ℝ), ∃ A : ℝ, 0 ≤ A ∧ ∀ (C : CubeSystem), C.L = L → ∀ (heMc : eMc ≤ C.mT),
      eMc ≤ C.eM₂ → ∀ (t : RetainedGauge.TransportRule) (n : ℕ) (ℓ : Label C n)
      (O : OperationParams) (X : Finset (C.pi n ℓ.ord_le).Idx), ℓ.IsSmallOld O X → 21 ≤ C.R n →
      ∀ κ : ℝ, 0 < κ → κ ≤ 1 / 4 → ∀ ε : ℝ, 0 < ε → ε ≤ c → ∀ V : GField G (C.cellNum n),
      (K.cubeTestParams hr hG C eMc heMc).testProduct n ℓ.ord_le κ (ENNReal.ofReal ε)
        ((C.pi n ℓ.ord_le).unionSites X) V ≠ 0 →
      (K.cubeTestParams hr hG C eMc heMc).IsFreeDefined
        (TransportRule.ofRetained C.toScales hr hG t) n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X)
        V ∧
      ∀ T ⊆ ℓ.componentInterior X,
        C.plaqTestValue n T ((K.cubeTestParams hr hG C eMc heMc).freeMinimiser
          (TransportRule.ofRetained C.toScales hr hG t) n ℓ.ord_le
          ((C.pi n ℓ.ord_le).unionSites X) V) ≤
        ENNReal.ofReal ((1 + κ + A * Real.exp (-(Q.δ₂ * (C.M₂ * C.R n)))) * ε) := by
  obtain ⟨Ca, hCa, ca, hca, Hax⟩ := exists_bondDeviation_fieldAverage_freeMinimiser_le hr hG
  have hB₃ := K.B₃_pos
  have hCa₀ : 0 < Ca := zero_lt_one.trans_le hCa
  have hCc := Q.Cc_nonneg
  have hroom : 0 < 8 * Q.Cs * K.B₃ * Q.aCirc := by
    have := Q.Cs_pos; have := Q.aCirc_pos; positivity
  -- the numbers, with the bound `α = 5/2 B₃ ε` of the plaquettes of `U_{n,X}(V)`
  obtain ⟨c, hc, hεs, ha₁, hcp, hαc, hβr, hβs⟩ :=
    ((eventually_mem_nhdsWithin (s := Set.Ioi (0 : ℝ))).and <|
      (eventually_const_mul_le_nhdsGT_zero (5 / 2) (K.εStar_pos Kd eMc)).and <|
      (eventually_const_mul_le_nhdsGT_zero (5 / 2) K.a₁v_pos).and <|
      (eventually_const_mul_le_nhdsGT_zero (5 / 4) (twoMinimisersThreshold_pos (N := N))).and <|
      (eventually_const_mul_le_nhdsGT_zero (K.B₃ * (5 / 2)) hca).and <|
      (eventually_const_mul_le_nhdsGT_zero (Ca * (K.B₃ * (5 / 2))) hr.pos).and
      (eventually_const_mul_le_nhdsGT_zero (4 * (Ca * (K.B₃ * (5 / 2)))) hroom)).exists
  refine ⟨c, hc, 100 * Q.Cc * Ca * K.B₃, by positivity, ?_⟩
  intro C hL heMc hM₂ t n ℓ O X hX hR κ hκ hκ' ε hε hεc V hV
  subst hL
  set P := K.cubeTestParams hr hG C eMc heMc
  have hle {a b : ℝ} (ha : 0 ≤ a) (hab : a * c ≤ b) : a * ε ≤ b :=
    (mul_le_mul_of_nonneg_left hεc ha).trans hab
  have hM₁ : K.M₁ ≤ C.L ^ eMc := (Nat.le_mul_of_pos_left _ K.R₂_pos).trans hMc
  have hZ := (C.pi n ℓ.ord_le).isUnion_unionSites X
  have hVX := hX.plaqSmallOn_of_testProduct_ne_zero
    (K.parameterBounds_cubeTestParams hr hG rfl hMc hM₂) (by omega) hκ hκ' hε hV
  have H := hK.minimiserHyp_freeSeq rfl heMc hMc hM₂ ℓ.ord_le hZ
  have hdef : P.IsFreeDefined (TransportRule.ofRetained C.toScales hr hG t) n ℓ.ord_le
      ((C.pi n ℓ.ord_le).unionSites X) V :=
    hX.isFreeDataRegion.isFreeDefined_of_plaqSmallOn H.toMinimiserUniquenessHyp hVX
      (hle (by norm_num) ha₁)
  have hreg := CubeTestParams.freeMinimiser_mem_regularFields H.minimalOrbit hB₃.le K.a₁v_pos.le
    hdef hVX (by positivity) (hZ.of_dvd (C.cells_side_dvd_pi ℓ.ord_le))
  refine ⟨hdef, fun T hT ↦ C.plaqTestValue_le_of_forall_plaqDev_le n (by positivity)
    fun p hp ↦ ?_⟩
  obtain ⟨hlt, hpT⟩ := mem_plaquettesIn.1 hp
  have hz := hT (hpT (mem_plaqCorners_self p.1 p.2.1 p.2.2))
  -- the cube `□` of a corner of the plaquette, and its test
  have hp1 : plaqCorners p.1 p.2.1 p.2.2 ⊆
      cubeSupport C n ℓ.ord_le ((C.s n ℓ.ord_le).cubeOf p.1) 1 := by
    have hsub := C.plaqCornerSites_subset_cubeSupport_cubeOf_of_le (hj := ℓ.ord_le)
      (Nat.zero_le n) (p := (p.1.cast C.cellNum_zero.symm, p.2.1, p.2.2)) hlt.ne (z := p.1)
    rw [C.plaqCornerSites_zero_cast (Nat.zero_le _)] at hsub
    exact hsub (mem_plaqCorners_self p.1 p.2.1 p.2.2)
  have hcW := hX.cubeSupport_four_subset (heMc := heMc) hM₁ hM₂ (by omega) hz
  have htest := CubeTestParams.test_lt_of_testProduct_ne_zero hκ (ENNReal.ofReal_pos.2 hε).ne'
    ENNReal.ofReal_ne_top hV (CubeGrid.mem_inner.2
      (hX.isUnion_r.of_dvd (C.s_side_dvd_r ℓ.ord_le) _ (Label.componentInterior_subset X hz)))
  rw [← ofReal_softThreshold hκ.le ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hε.le] at htest
  have key := h.plaqDev_freeMinimiser_le_of_cube hK rfl hMc hM₂ hZ hR hcW hdef
    (fun _ _ ↦ rfl) (ε := 5 / 2 * ε) (by positivity)
    (fun q hq ↦ hVX q (plaquettesIn_mono
      (CubeGrid.pointsIn_mono (hcW.trans inter_subset_left)) hq))
    (hle (by norm_num) hεs) (a := (1 + κ) * ε) (by positivity) htest.le
    ((mul_le_mul_of_nonneg_right (by linarith) hε.le).trans (hle (by norm_num) hcp))
    (β := Ca * (K.B₃ * (5 / 2 * ε))) (by positivity) (fun i hi hin b hb ↦ ?_)
    ((le_of_eq (by ring)).trans (hle (by positivity) hβr))
    ((le_of_eq (by ring)).trans (hle (by positivity) hβs)) hp1
  · rw [C.le_mul_spacing_zero_div_sq_iff']
    exact key.trans_eq (by ring)
  · rw [bondDeviation_comm]
    exact Hax C.L K C eMc heMc t n ℓ.ord_le _ V hdef _ (by positivity)
      ((le_of_eq (by ring)).trans (hle (by positivity) hαc)) hreg i hi hin.le b
      (Scales.mem_bondsWithin.2 ((Scales.mem_bondsWithin.1 hb).imp (hcW ·) (hcW ·)))

/-! ### The numbers -/

variable (K hr hG eMc) in
/-- **A field which passes the test of `X` passes the tests of the box** (Core,
`prop:box-background`, the hypotheses on `V_n`; `def:box-background`(i)): for the admissible systems
with the block size `M` and the couplings `ĝ_k ≤ γ₀`, `κ_s ≤ ¼`, and `X` small and old, where the
test function `χ_n(X)` of the cubes of `𝗌_n` in `X` does not vanish at `V`, neither `χ_{n,Λ}` nor
the test function of the cubes of `X ∩ Ω_n^{∼4}` does (`Label.IsBoxTested`).  There is such a `γ₀`
which serves every `M` (`eventually_exists_isBoxEntryConstants`). -/
def IsBoxEntryConstants (a : AdmissibleConstants) (M : ℕ) (γ₀ : ℝ) : Prop :=
  ∀ (S : ParameterSystem) (ĝ : ℕ → ℝ), S.IsAdmissible a ĝ → S.M = M → ĝ S.k ≤ γ₀ → 28 ≤ S.L →
  ∀ (𝔫 : StageNumbers S.toCubeSystem G),
    𝔫.MinimiserSetting K hr hG eMc → 𝔫.UsesMeanTransports →
  ∀ (n : ℕ) (ℓ : Label S.toCubeSystem n) (P : ROperationParams)
    (X : Finset (S.pi n ℓ.ord_le).Idx), ℓ.IsSmallOld P.toOperationParams X →
    𝔫.HasSystemNumbers n → S.κs ≤ 1 / 4 →
  ∀ V : GField G (S.cellNum n),
    𝔫.toHistoryTests.regionTest n ℓ.ord_le ((S.pi n ℓ.ord_le).unionSites X) V ≠ 0 →
      ℓ.IsBoxTested P X 𝔫 V

/-- **The numbers of `IsBoxEntryConstants` exist** (Core, `prop:box-background`,
`lem:two-minimisers`(ii), `sec:constants`): for the numbers `K` of `thm:minimiser` beyond
thresholds, every large block size `M_c = L^{eMc}` and all constants `a` of `def:admissible` there
is `γ₀ > 0`, the same for all block sizes `M`. -/
theorem eventually_exists_isBoxEntryConstants [ConnectedSpace G.carrier] (hr : G.IsLogRadius r)
    (hG : G.LieInput) :
    ∀ᶠ K in orbitRegime (G := G) L hr hG, ∀ᶠ eMc in atTop, ∀ a : AdmissibleConstants,
      ∃ γ₀ > (0 : ℝ), ∀ M : ℕ, K.IsBoxEntryConstants hr hG eMc a M γ₀ := by
  filter_upwards [eventually_isMinimalOrbit, eventually_exists_twoMinimisersComparison hr hG]
    with K hK ⟨Kd, _, hQ⟩
  filter_upwards [hQ, eventually_ge_atTop (K.eM₁ + K.R₂)] with eMc ⟨Q, _, _, _, h⟩ he a
  obtain ⟨c, hc, A, hA, H⟩ :=
    h.exists_plaqTestValue_freeMinimiser_le hK (K.R₂_mul_M₁_le_pow he)
  -- the decay of the lower layers beats `A` for large `R_n`
  have hlim : Tendsto (fun x : ℝ ↦ A * Real.exp (-(Q.δ₂ * x))) atTop (𝓝 0) := by
    simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_id.const_mul_atTop Q.δ₂_pos)).const_mul A
  obtain ⟨b, hb⟩ := eventually_atTop.1
    (hlim.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 3 / 4)))
  obtain ⟨γ₁, hγ₁, hε⟩ := a.exists_mul_ε_le 1 hc
  obtain ⟨γ₂, hγ₂, hR⟩ :=
    (eventually_mem_nhdsWithin.and (a.eventually_forall_le_R (max 21 b))).exists
  refine ⟨min γ₁ γ₂, lt_min hγ₁ hγ₂, fun M S ĝ hS _ hg _ 𝔫 h𝔫 h𝔱 n ℓ P X hX hnum hκ V hV ↦ ?_⟩
  have hn := ℓ.ord_le
  have hεn := S.ε_pos n hn
  have hRn := max_le_iff.1 (hR hS (hg.trans (min_le_right _ _)) n hn)
  have hMR : (S.R n : ℝ) ≤ S.M₂ * S.R n := by
    exact_mod_cast Nat.le_mul_of_pos_left _ (pow_pos S.L_pos _)
  have hκ₀ : 0 < 𝔫.κs := hnum.κs_eq ▸ S.κs_pos
  have hκ' : 𝔫.κs ≤ 1 / 4 := hnum.κs_eq ▸ hκ
  obtain ⟨t, ht⟩ := h𝔫.exists_ofRetained_eq h𝔱.usesAxialOrMeanTransports
  have hV' := hV
  rw [𝔫.regionTest_of_ne_zero (Nat.one_le_iff_ne_zero.1 hX.one_le), hnum.ε_eq n le_rfl,
    h𝔫.cubeTest_eq] at hV'
  obtain ⟨hdef, hT⟩ := H S.toCubeSystem h𝔫.L_eq h𝔫.eMc_le_mT h𝔫.eMc_le_eM₂ t n ℓ _ X hX
    (by exact_mod_cast hRn.1) 𝔫.κs hκ₀ hκ' (S.ε n) hεn
    (by simpa using hε hS (hg.trans (min_le_left _ _)) n hn) V hV'
  have hsub := hX.unionSites_sdiff_Ω_subset_componentInterior (i := n - 1)
    (by have := hX.one_le; omega)
  rw [Nat.sub_add_cancel hX.one_le] at hsub
  rw [← h𝔫.cubeTest_eq, ht] at hdef hT
  refine hX.isBoxTested_of_plaqTestValue_le hκ₀ hV hdef
    ((hT _ hsub).trans (ENNReal.ofReal_le_ofReal ?_))
  rw [hnum.ε_eq n le_rfl, ENNReal.toReal_ofReal hεn.le]
  have := hb _ (hRn.2.trans hMR)
  exact mul_le_mul_of_nonneg_right (by linarith) hεn.le

end MinimiserConstants

end CoreLean.WilsonLoop
