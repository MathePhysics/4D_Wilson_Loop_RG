module

public import CoreLean.WilsonLoop.Core.OldTestsNewMinimiser

/-!
# `lem:old-tests`(ii): the averages of the new minimal configuration near a cube

The paragraph "The function `B`" of the proof of Core `lem:old-tests`(ii) (`Continuum Limit
Drafts/BALABAN_CORE.tex`).  Let `□'` be a cube of `𝗌_{n+1}` in `Ω_{n+1}`,
`U' = U_{n+1,□'}(V_{n+1})` its minimal configuration (`HistoryTests.stepCubeField`) and `U_{n+1}`
the minimal configuration of the new sequence of the step (`HistoryTests.stepMinimiser`).  In
`□'^{∼3} ⊆ Ω^∼_{n+1}` the averages of the order `n + 1` of the two are `V_{n+1} = M(V_n)`, and the
transports of their averages of the order `n` are `1` for `U'`, and `1` or those of `V_n` for
`U_{n+1}`.  So the averages of the order `n` of the two fields are close
(`exists_bondDeviation_le_of_stepAverage`), and with them the averages of the lower orders, by
`cor:axial-straight`.

## Main statements

* `HistoryTests.exists_bondDeviation_fieldAverage_stepMinimiser_le`: the averages of an order
  `l ≤ n` of the two fields deviate by at most `K₂ (τ + α + α')` in a union `R ⊆ □'^{∼3}` of blocks
  of `T^{(n+1)}`, where the plaquettes of the two fields in `R` are at most `α (a₀/a_n)²` and
  `α' (a₀/a_{n+1})²` and the transports of `V_n` are within `τ` of `1`.
* `MinimiserConstants.IsMinimalOrbit.exists_eventually_bondDeviation_fieldAverage_stepMinimiser_le`:
  the bound `K₂ ε̂` in `□'^{∼3}` under the hypotheses of `lem:old-tests`(ii).

## Implementation notes

* **No gauge transformation of the fine lattice.**  The Core moves `U_{n+1}` by the transformation
  `u` with the values `V_{n,𝔱}(y, x)` on the blocks `B^n(x)`, so that both fields are in the axial
  gauge up to the scale `n + 1`, and applies `cor:axial-straight` with `j = n + 1`.  Here `u` is
  taken for the average `V^{(n)} = M^n(U_{n+1})` on `T^{(n)}` only
  (`exists_bondDeviation_straightExt_stepAverage_le`), and `cor:axial-straight` is applied with
  `j = n`, up to which both fields are in the axial gauge.
* **All bonds.**  The Core bounds `B` in this way at the bonds of the layers near the complement of
  `□'^{∼2}`; the bound holds at all bonds of `T^{(l)}` in `□'^{∼3}`, `l ≤ n`.

## References

* Core, `lem:old-tests`(ii) and its proof; `cor:axial-straight`, `lem:axial-smallness`,
  `thm:minimiser`.
-/

@[expose] public section

open Filter (atTop eventually_ge_atTop)

open Finset

open scoped ENNReal NNReal Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

namespace WilsonLoop

open Cubes CubeGrid

variable {N : ℕ} {G : GaugeGroup N} [CompactSpace G.carrier] [NeZero N]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

namespace HistoryTests

/-- **The averages of the new minimal configuration and of that of a cube are close** (Core, the
proof of `lem:old-tests`(ii), "The function `B`"): for numbers `K` of `thm:minimiser` there are
numbers `K₂ ≥ 0` and `c > 0` with the following property.  In the setting of `thm:minimiser` for
the tests (`MinimiserSetting`), whose transport rule is `ax` or `m`, let the data of the new
sequence be regular with a constant `ε₁ ≤ a^v_1` on a support `W ⊇ Ω^∼_{n+1}`, and, for a cube `□'`
of `𝗌_{n+1}` and `R_{n+1} ≥ 20`, let the plaquettes of `V_{n+1} = M(V_n)` in `□'^{∼4}` be at most
`β ∈ [0, a^v_1]`.  Let `R ⊆ □'^{∼3} ∩ Ω^∼_{n+1}` be a union of blocks of points of `T^{(n+1)}`, on
which the plaquettes of `U_{n+1}` are at most `α (a₀/a_n)²`, those of `U' = U_{n+1,□'}(V_{n+1})` at
most `α' (a₀/a_{n+1})²`, `0 ≤ α, α' ≤ c`, and the transports of `V_n` within `τ ≥ 0` of `1`.  Then
`‖M^l(U_{n+1})(b) M^l(U')(b)⁻¹ - 1‖ ≤ K₂ (τ + α + α')` for `l ≤ n` and the bonds `b` of `T^{(l)}`
in `R`. -/
theorem exists_bondDeviation_fieldAverage_stepMinimiser_le {r : ℝ} {L : ℕ}
    (K : MinimiserConstants G r L) (hr : G.IsLogRadius r) (hG : G.LieInput) :
    ∃ K₂ ≥ (0 : ℝ), ∃ c > (0 : ℝ), ∀ {C : CubeSystem} {H : HistoryTests C G} {eMc : ℕ},
      H.MinimiserSetting K hr hG eMc → H.UsesAxialOrMeanTransports →
      ∀ {n : ℕ} {ℓ : Label C n} {hk : n < C.k} {σ : ℓ.StepChoice hk}
        {hLR : 27 < 8 * C.L * C.R (n + 1)} {heM₁ : K.eM₁ ≤ C.mT + C.k}
        (W : (ℓ.step σ hLR).toDomainSeq.Support K.eM₁ heM₁ K.R₂) {V : Data G C.toScales}
        {Vn : GField G (C.cellNum n)} {ε₁ : ℝ},
      (C.r (n + 1) hk).unionSites (enlarge ↑σ.region) ⊆ W.sites →
      ε₁ ≤ H.cubeTest.a₁v →
      IsRegularData H.cubeTest.hr (ℓ.step σ hLR).toDomainSeq W.sites
        (Data.afterStep H.cubeTest.hr n hk V Vn) ε₁ →
      ∀ {q : (C.s (n + 1) hk).Idx} {β : ℝ}, 20 ≤ C.R (n + 1) → 0 ≤ β → β ≤ H.cubeTest.a₁v →
      C.PlaqSmallOn (n + 1) hk (cubeSupport C (n + 1) hk q 4) β
        (stepAverage C.toScales H.cubeTest.hr n hk Vn) →
      ∀ {R : Finset (Site C.size)}, (C.cells (n + 1) hk).IsUnion R →
      R ⊆ cubeSupport C (n + 1) hk q 3 →
      R ⊆ (C.r (n + 1) hk).unionSites (enlarge ↑σ.region) →
      ∀ {α α' τ : ℝ}, 0 ≤ α → α ≤ c → 0 ≤ α' → α' ≤ c → 0 ≤ τ →
      (∀ x ν ρ, plaqCorners x ν ρ ⊆ R →
        (plaqDev (H.stepMinimiser ℓ σ hLR W.sites V Vn) (x, ν, ρ) : ℝ) ≤
          α * (C.spacing 0 / C.spacing n) ^ 2) →
      (∀ x ν ρ, plaqCorners x ν ρ ⊆ R →
        (plaqDev (H.stepCubeField n hk q Vn) (x, ν, ρ) : ℝ) ≤
          α' * (C.spacing 0 / C.spacing (n + 1)) ^ 2) →
      (∀ z, (C.cells n hk.le).centre z ∈ R →
        ‖((H.𝔱.transport n hk Vn z : GLN) : Mat) - 1‖ ≤ τ) →
      ∀ ⦃i : ℕ⦄ (hin : i ≤ n), ∀ b ∈ C.bondsWithin i (hin.trans hk.le) R,
        bondDeviation
          (fieldAverage C.toScales H.cubeTest.hr i (hin.trans hk.le)
            (H.stepMinimiser ℓ σ hLR W.sites V Vn))
          (fieldAverage C.toScales H.cubeTest.hr i (hin.trans hk.le) (H.stepCubeField n hk q Vn))
          b ≤ ENNReal.ofReal (K₂ * (τ + α + α')) := by
  obtain ⟨c₁, hc₁, h₁⟩ := WilsonLoop.exists_bondDeviation_le_of_stepAverage hr hG
  obtain ⟨Cs, hCs, cs, hcs, h₂⟩ :=
    WilsonLoop.exists_bondDeviation_fieldAverage_le_of_chainStep_eq_one hr hG
  have hL₀ : (1 : ℝ) ≤ (L : ℝ) ^ 2 := one_le_pow₀ (by exact_mod_cast K.L_pos)
  refine ⟨2 + 118 * √N * (L : ℝ) ^ 2 + Cs, by positivity,
    min (regAvgUniformConst G r) (min cs (c₁ / (2 * (L : ℝ) ^ 2))),
    lt_min (regAvgUniformConst_pos G hr.pos) (lt_min hcs (by positivity)), ?_⟩
  intro C H eMc hS h𝔱 n ℓ hk σ hLR heM₁ W V Vn ε₁ hW hε₁ hV q β hR hβ hβ₁ hVβ R hRu hRq hRΩ α α' τ
    hα hαc hα' hαc' hτ hUp hUp' hVτ i hin b hb
  have hL : C.L = L := hS.L_eq
  -- the rule of the tests is one of the Core's, at the radius `r = r_G` of the tests
  obtain ⟨t, ht⟩ := hS.exists_ofRetained_eq h𝔱
  obtain rfl := hS.r_eq
  obtain ⟨hα₁, hα₂⟩ := le_min_iff.1 hαc
  obtain ⟨hα₂, hα₃⟩ := le_min_iff.1 hα₂
  obtain ⟨hα₁', hα₂'⟩ := le_min_iff.1 hαc'
  obtain ⟨hα₂', hα₃'⟩ := le_min_iff.1 hα₂'
  have hα₃ : 2 * α * (L : ℝ) ^ 2 ≤ c₁ := by
    have := (le_div_iff₀ (by positivity)).1 hα₃
    linarith
  have hα₃' : 2 * α' ≤ c₁ := by
    have := (le_div_iff₀ (by positivity)).1 hα₃'
    nlinarith
  have hRn : (C.cells n hk.le).IsUnion R :=
    hRu.of_dvd (C.cells_side_dvd_cells hk.le hk n.le_succ)
  set U := H.stepMinimiser ℓ σ hLR W.sites V Vn with hUdef
  set U' := H.stepCubeField n hk q Vn with hU'def
  -- the averages of the order `n`
  have htop : ∀ e ∈ C.bondsWithin n hk.le R,
      bondDeviation (fieldAverage C.toScales H.cubeTest.hr n hk.le U)
        (fieldAverage C.toScales H.cubeTest.hr n hk.le U') e ≤
        ENNReal.ofReal (2 * τ + 118 * √N * (L : ℝ) ^ 2 * (α + α')) := fun e he ↦ by
    refine (h₁ t hk hRu _ _ (α := 2 * α * (L : ℝ) ^ 2) (α' := 2 * α') (τ := τ)
      (τ' := 0) (by positivity) hα₃ (by positivity) hα₃' ?_ ?_ (fun z hz ↦ ?_) (fun z hz ↦ ?_)
      (d := 0) (fun e he ↦ ?_) e he).trans ?_
    · refine Scales.plaqSmallOn_iff.2 fun p _ hpR ↦ ?_
      refine (plaqDev_fieldAverage_le_two_mul_pow_of_le H.cubeTest.hr hk.le hRn le_rfl hα
        hα₁ hUp p hpR).trans_eq ?_
      rw [Nat.sub_self, pow_zero, mul_one, hL, mul_inv_cancel_right₀ (by positivity)]
    · refine Scales.plaqSmallOn_iff.2 fun p _ hpR ↦ ?_
      refine (plaqDev_fieldAverage_le_two_mul_pow_of_le H.cubeTest.hr hk hRu n.le_succ hα'
        hα₁' hUp' p hpR).trans_eq ?_
      rw [Nat.succ_sub le_rfl, Nat.sub_self, pow_one]
    · rw [ht, hUdef, ← H.stepEvaluationField_eq]
      exact hS.norm_transport_stepEvaluationField_sub_one_le hW hε₁ hV (hRΩ hz) (hVτ z hz)
    · rw [ht, ← H.𝔱.chainStep_centre_self H.cubeTest.hr _ hk z, hU'def,
        HistoryTests.stepCubeField,
        hS.chainStep_cubeField_eq_one hR hβ hβ₁ hVβ (hRq hz) n.lt_succ_self]
      simp
    · rw [← fieldAverage_succ_eq_stepAverage, ← fieldAverage_succ_eq_stepAverage]
      refine (bondDeviation_congr (hS.fieldAverage_succ_stepMinimiser_apply hW hε₁ hV
        (Scales.bondsWithin_mono hRΩ he)) (hS.fieldAverage_cubeField_eq hR hβ hβ₁ hVβ
        (Scales.bondsWithin_mono hRq he))).trans_le ?_
      rw [bondDeviation_self]
    · rw [add_zero, ← ENNReal.ofReal_add (by positivity) (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have : 0 ≤ √N * α' := by positivity
      nlinarith [mul_le_mul_of_nonneg_left hL₀ this]
  -- the averages of the lower orders
  refine (h₂ t hk.le hRn U U' hα hα₂ hα' hα₂' hUp
    (fun x ν ρ hx ↦ (hUp' x ν ρ hx).trans
      (mul_le_mul_of_nonneg_left (C.antitone_spacing_div_sq n.le_succ) hα'))
    (fun x hx m hm ↦ ht ▸ hS.chainStep_stepMinimiser_eq_one hε₁ hV
      (Label.unionSites_enlarge_region_subset_step_Ω (hRΩ hx)) hm)
    (fun x hx m hm ↦ ht ▸ hS.chainStep_cubeField_eq_one hR hβ hβ₁ hVβ (hRq hx)
      (hm.trans n.lt_succ_self))
    (fun e he ↦ htop e (Scales.mem_bondsWithin.2
      ((mem_bondsIn.1 he).imp mem_pointsIn.1 mem_pointsIn.1))) hin b
    (Scales.mem_bondsWithin.1 hb).1 (Scales.mem_bondsWithin.1 hb).2).trans ?_
  have hCs₀ : 0 ≤ Cs := zero_le_one.trans hCs
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have : 0 ≤ (118 * √N * (L : ℝ) ^ 2 + Cs) * τ + 2 * (α + α') := by positivity
  linarith

end HistoryTests

namespace MinimiserConstants

/-- **The averages of the new minimal configuration near a cube of `Ω_{n+1}`** (Core, the proof of
`lem:old-tests`(ii), "The function `B`"): there is a number `K₂ ≥ 0` such that for every large block
size `M_c = L^{eMc}`, at all small numbers `O` at which the first assertion of (ii) and the second
statement of (i) hold, for the tests of every cube system with the numbers `K` and `M_c`, at every
step under the hypotheses of `lem:old-tests`(ii) where the tests of the step pass, and for a cube
`□'` of `𝗌_{n+1}` in `Ω_{n+1}`, `‖M^l(U_{n+1})(b) M^l(U')(b)⁻¹ - 1‖ ≤ K₂ ε̂` for `l ≤ n` and the
bonds `b` of `T^{(l)}` in `□'^{∼3}`, with `U' = U_{n+1,□'}(V_{n+1})`. -/
theorem IsMinimalOrbit.exists_eventually_bondDeviation_fieldAverage_stepMinimiser_le
    {r : ℝ} {L : ℕ} {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput}
    (hK : K.IsMinimalOrbit hr hG) :
    ∃ K₂ ≥ (0 : ℝ), ∀ᶠ eMc : ℕ in atTop, ∀ᶠ O in OldTestsConstants.atSmall,
      ∀ (C : CubeSystem) (H : HistoryTests C G), H.UsesMinimiserConstants K hr hG eMc →
        O.NewDataRegular H K.eM₁ K.R₂ → O.TransportsHold H →
        ∀ (n : ℕ) (hk : n < C.k) (ℓ : Label C n) (σ : ℓ.StepChoice hk)
          (hLR : 27 < 8 * C.L * C.R (n + 1)) (Vn : GField G (C.cellNum n)) (V : Data G C.toScales)
          (heM₁ : K.eM₁ ≤ C.mT + C.k)
          (W : (ℓ.step σ hLR).toDomainSeq.Support K.eM₁ heM₁ K.R₂) (ε : ℝ),
          H.OldTestsNumbers O n → H.StepTestsPass ℓ σ Vn → H.OldTestsRegular O ℓ σ hLR Vn V W ε →
          ∀ q ∈ (C.s (n + 1) hk).inner ((C.r (n + 1) hk).unionSites σ.region),
            ∀ ⦃i : ℕ⦄ (hin : i ≤ n),
              ∀ b ∈ C.bondsWithin i (hin.trans hk.le) (cubeSupport C (n + 1) hk q 3),
              bondDeviation
                  (fieldAverage C.toScales H.cubeTest.hr i (hin.trans hk.le)
                    (H.stepMinimiser ℓ σ hLR W.sites V Vn))
                  (fieldAverage C.toScales H.cubeTest.hr i (hin.trans hk.le)
                    (H.stepCubeField n hk q Vn)) b ≤ ENNReal.ofReal (K₂ * ε) := by
  obtain ⟨K₂, hK₂, c, hc, h⟩ :=
    HistoryTests.exists_bondDeviation_fieldAverage_stepMinimiser_le K hr hG
  have hB : 0 < K.B₃ := zero_lt_one.trans_le K.one_le_B₃
  refine ⟨K₂ * (1 + 5 * K.B₃ * (L : ℝ) ^ 2), by positivity, ?_⟩
  filter_upwards [hK.eventually_plaqSmallOn_stepAverage, eventually_ge_atTop (K.eM₁ + K.R₂)]
    with eMc hplaq he
  filter_upwards [hplaq, OldTestsConstants.eventually_mul_c₈_le (3 * (L : ℝ) ^ 2)
    (lt_min K.a₁v_pos (div_pos hc hB))] with O hplaq hsmall C H hU hdata htr n hk ℓ σ hLR Vn V heM₁
      W ε hnum hT hreg q hq i hin b hb
  have hS := hK.minimiserSetting he hU (hU.eMc_eq ▸ hnum.eMc_le_eM₂)
  have hP := hreg.toOldTestsParams
  have hε := hP.pos hnum
  have hκ := hnum.κs_pos
  have hκ₄ := hnum.κs_le
  have hR : 20 ≤ C.R (n + 1) := by have := hnum.fifty_le_R; omega
  -- the constants `ε'` and `β = 2 (1 + κ_s) ε_{n+1} ≤ ε'`
  set β := 2 * (1 + H.κs) * (H.ε (n + 1)).toReal with hβ
  have hβ₀ : 0 ≤ β := by positivity
  have hε₀' := hP.newDataConstant_nonneg hnum
  have hβε : β ≤ H.newDataConstant ε := by
    have := hP.two_mul_ε_succ_le_newDataConstant hnum
    rwa [hβ, mul_assoc]
  have hε' : H.newDataConstant ε ≤ min K.a₁v (c / K.B₃) :=
    (hU.L_eq ▸ hP.newDataConstant_le hnum).trans hsmall
  have hε'a : H.newDataConstant ε ≤ H.cubeTest.a₁v := hU.a₁v_eq ▸ hε'.trans (min_le_left _ _)
  have hε'c : K.B₃ * H.newDataConstant ε ≤ c :=
    (le_div_iff₀' hB).1 (hε'.trans (min_le_right _ _))
  have hε'ε : H.newDataConstant ε ≤ 5 / 2 * (L : ℝ) ^ 2 * ε := by
    have : 0 ≤ (L : ℝ) ^ 2 * ε := by positivity
    rw [HistoryTests.newDataConstant, hU.L_eq]
    nlinarith
  -- the sets
  have h34 : cubeSupport C (n + 1) hk q 3 ⊆ cubeSupport C (n + 1) hk q 4 :=
    cubeSupport_mono C (n + 1) hk q (by norm_num)
  have hΩ := cubeSupport_four_subset_unionSites_enlarge hq
  have hq' : q ∈ (C.s (n + 1) hk).inner ((C.r (n + 1) hk).unionSites (enlarge ↑σ.region)) :=
    mem_inner.2 ((mem_inner.1 hq).trans (unionSites_mono (subset_enlarge _)))
  have hV' := hplaq C H hU n hk ℓ σ Vn hnum hT q hq'
  have hV := hdata.isRegularData n hk ℓ σ hLR Vn V heM₁ W ε hnum hT.1 hreg
  have hRu := isUnion_cubeSupport C (n + 1) hk q 3
  refine (h hS (.inr hP.usesMeanTransports) W hP.enlarge_subset hε'a hV hR hβ₀ (hβε.trans hε'a) hV'
    hRu subset_rfl (h34.trans hΩ) (τ := (H.ε n).toReal) (mul_nonneg hB.le hε₀') hε'c
    (mul_nonneg hB.le hβ₀) ((mul_le_mul_of_nonneg_left hβε hB.le).trans hε'c)
    ENNReal.toReal_nonneg
    (fun x ν ρ hx ↦ hS.plaqDev_stepMinimiser_le hP.enlarge_subset hε₀' hε'a hV
      (hx.trans (h34.trans hΩ)))
    (fun x ν ρ hx ↦ hS.plaqDev_cubeField_le hR hβ₀ (hβε.trans hε'a) hV' hx)
    (fun z hz ↦ ?_) hin b hb).trans (ENNReal.ofReal_le_ofReal ?_)
  · have hz' : (C.cells (n + 1) hk).centre (parent (C.cells n hk.le) (C.cells (n + 1) hk) z) ∈
        cubeSupport C (n + 1) hk q 3 := hRu _ hz (mem_sites.2 ((cubeOf_centre _).trans
      (cubeOf_centre_eq_parent (C.cells_side_dvd_cells hk.le hk n.le_succ) z).symm))
    have hlt := htr.transport_lt n hk ℓ σ Vn hnum hT z (hΩ (h34 hz'))
    have := ENNReal.toReal_mono hnum.ε_ne_top hlt.le
    rwa [ENNReal.coe_toReal, coe_nnNorm] at this
  · have hεn : (H.ε n).toReal ≤ ε := ENNReal.toReal_le_of_le_ofReal hε.le hP.ε_le
    rw [mul_assoc K₂]
    refine mul_le_mul_of_nonneg_left ?_ hK₂
    have h₁ := mul_le_mul_of_nonneg_left hβε hB.le
    have h₂ := mul_le_mul_of_nonneg_left hε'ε hB.le
    linarith

end MinimiserConstants

end WilsonLoop

end CoreLean
