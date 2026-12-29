module

public import CoreLean.WilsonLoop.Core.OldTestsSmallData
public import CoreLean.WilsonLoop.Core.AveragesRegularData
public import CoreLean.WilsonLoop.Core.CubeCollar
public import CoreLean.WilsonLoop.Core.FieldAverageLocality
public import CoreLean.WilsonLoop.Core.LocalisedSequence
public import CoreLean.WilsonLoop.Core.OldTestsCubes

/-!
# `lem:old-tests`(i): the two configurations on a neighbourhood of a cube, and the top layer

The first part of the paragraph "The two configurations on `Y`", and the paragraph "The top layer",
of the proof of the first statement of Core `lem:old-tests`(i)
(`Continuum Limit Drafts/BALABAN_CORE.tex`).  Let `□` be a cube of `𝗌_n` and `□' ⊇ □` a cube of
`𝗌_i`, `i ≥ n` (the Core has `i = n + 1`; `i = n` and `□' = □` is the case of the configuration
`U_{n,□}(V_n)`).  Let `Y = □^{∼2}`, with its minimal sequence `Ω_l(Y)`, `l ≤ n`. Since `Y ⊆ □'^{∼3}`
lies in the top domain of the minimal sequence of `□'^{∼4}`, the domains `Ω_l(Y)` lie in those of
that sequence, and the averages on their layers of a configuration of `𝔘_{□'^{∼4}}(α)` are regular
data (`lem:two-minimisers`(i)).  Moreover `M^n(U_{n,□}(V_n)) = V_n` on the bonds of `T^{(n)}` in
`Y`.

With `prop:comparison`(i) this makes the restrictions to `Y` of the two configurations of
`eq:old-tests-regular` minimal configurations of the sequence of `Y` for their averages.

On the top layer of the sequence of `Y` these averages, for `i = n + 1`, are `V_n` and
`V^{(n)}_{□'} = M^n(U')`.  They differ by at most `K₀ ϑ_n` at all bonds of `T^{(n)}` in
`□'^{∼2} ⊇ Y`: the bonds which are not central are bonds of the deviation test, and the central ones
are bounded by `eq:old-tests-central`, which needs the plaquettes of `V^{(n)}_{□'}` in `□'^{∼2}` to
be small; they are, since `U'` is regular.

## Main statements

* `CoreLean.WilsonLoop.minimalSeq_Ω_subset_cubeSeq_Ω`: the domains of the minimal sequence of a set
  in `□'^{∼3}` lie in those of the minimal sequence of `□'^{∼4}`.
* `CoreLean.WilsonLoop.HistoryTests.TestedCube.exists_bondDeviation_le_of_mem`,
  `MinimiserConstants.IsMinimalOrbit.exists_eventually_bondDeviation_le`:
  `‖V_n(b) V^{(n)}_{□'}(b)⁻¹ - 1‖ ≤ K₀ ϑ_n` for the bonds `b` of `T^{(n)}` in `□'^{∼2}`.

## Implementation notes

* **The central bonds near the complement of `Y`.**  The Core claims the bound `K₀ ϑ_n` for the
  central bonds of the bonds of `T^{(n+1)}` with blocks in `Y`, and bounds the other central bonds
  of the top layer, which are near the complement of `Y`, with the lower layers.  Here the bound is
  claimed for all bonds in `□'^{∼2}`, a union of blocks of order `n + 1`, so that no bond is left
  aside.

## References

* Core, `lem:old-tests` and its proof of (i); `lem:two-minimisers`(i), `def:minimal-sequence` and
  the remark after it, `def:support`, `def:cube-minimiser`(ii).
-/

@[expose] public section

open Filter (atTop eventually_ge_atTop)

open Finset

noncomputable section

namespace CoreLean

namespace WilsonLoop

open Blocks Cubes CubeGrid

variable {N : ℕ} {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ} {hr : G.IsLogRadius r}
  {C : CubeSystem} {eMc : ℕ} {heMc : eMc ≤ C.mT} {j : ℕ} {hj : j ≤ C.k} {c : (C.s j hj).Idx}
  {l M₁ i : ℕ} {hi : i ≤ C.k} {c' : (C.s i hi).Idx}

/-- **The domains of the minimal sequence of a set in `□'^{∼3}` lie in those of the minimal sequence
of `□'^{∼4}`** (Core, the proof of `lem:old-tests`(i), "The two configurations on `Y`"), for a cube
`□'` of `𝗌_i` and the order `j ≤ i`: `□'^{∼3}` lies in the top domain of the second sequence
(`cubeSupport_subset_cubeSeq_Ω`). -/
theorem minimalSeq_Ω_subset_cubeSeq_Ω (hM₁ : M₁ ≤ C.L ^ eMc) (hM₂ : eMc ≤ C.eM₂)
    (hR : 20 ≤ C.R i) (hji : j ≤ i) {X : Finset (Site C.size)} (hX : X ⊆ cubeSupport C i hi c' 3)
    (m : ℕ) :
    (minimalSeq C.toScales eMc M₁ X heMc j hj).Ω m ⊆ (cubeSeq C eMc M₁ heMc i hi c').Ω m := by
  rw [← DomainSeq.localisedSeq_eq_minimalSeq (D := cubeSeq C eMc M₁ heMc i hi c')
    (heMc_le := le_rfl) (hR := le_rfl) (hX.trans
      ((cubeSupport_subset_cubeSeq_Ω C hM₁ hM₂ (l := 3) (by simpa using hR)).trans
        (DomainSeq.Ω_anti _ hji)))]
  exact DomainSeq.localisedSeq_Ω_subset m

/-! ### The top layer -/

namespace HistoryTests

variable {H : HistoryTests C G} {n : ℕ} {hk : n < C.k} {q : (C.s (n + 1) hk).Idx}
  {Vn : GField G (C.cellNum n)}

/-- **The plaquettes of `V^{(n)}_{□'}` in `□'^{∼3}`** (Core, the proof of `lem:old-tests`(i), "The
top layer": "the bound `2 B₃ α_t` of the plaquettes of `V^{(n)}_{□'}` which `eq:old-tests-regular`
and `prop:regular-averages`(ii) give on `□'^{∼3}`"): if `U' ∈ 𝔘_{□'^{∼4}}(β)`,
`0 ≤ β ≤ regAvgUniformConst G r_G` (at least the Core's `c₂`), they are at most `2 β L⁻²`. -/
theorem plaqDev_stepReferenceField_le_of_mem_regularFields [NeZero N] (H : HistoryTests C G)
    (hM₁ : H.cubeTest.M₁ ≤ C.L ^ H.cubeTest.eMc) (hM₂ : H.cubeTest.eMc ≤ C.eM₂)
    (hR : 20 ≤ C.R (n + 1)) {β : ℝ} (hβ : 0 ≤ β) (hβc : β ≤ regAvgUniformConst G H.cubeTest.r)
    (hU : axialMinimiser H.cubeTest.hr
        (cubeSeq C H.cubeTest.eMc H.cubeTest.M₁ H.cubeTest.heMc (n + 1) hk q)
        (cubeSupport C (n + 1) hk q 4) H.cubeTest.hG H.𝔱 H.cubeTest.a₀v H.cubeTest.a₁v
        (cubeData C H.cubeTest.hr (n + 1) hk (stepAverage C.toScales H.cubeTest.hr n hk Vn)) ∈
      regularFields (cubeSeq C H.cubeTest.eMc H.cubeTest.M₁ H.cubeTest.heMc (n + 1) hk q)
        (cubeSupport C (n + 1) hk q 4) H.cubeTest.hG β)
    {p : Site (C.cellNum n) × Fin 4 × Fin 4}
    (hp : DomainSeq.plaqCornerSites n hk.le p ⊆ cubeSupport C (n + 1) hk q 3) :
    (plaqDev (H.stepReferenceField n hk q Vn) p : ℝ) ≤ 2 * β / (C.L : ℝ) ^ 2 := by
  have hsub := cubeSupport_subset_inter_cubeSeq_Ω C hM₁ hM₂ (l := 3) (by simpa using hR) (c := q)
    (heMc := H.cubeTest.heMc)
  refine (plaqDev_fieldAverage_le_two_mul_pow_of_le H.cubeTest.hr hk
    (isUnion_cubeSupport C (n + 1) hk q 3) n.le_succ hβ hβc (fun x ν ρ hx ↦
      plaqDev_extend_le_of_mem_regularFields _ H.cubeTest.hG hβ hU _ hk (hx.trans hsub))
    p hp).trans_eq ?_
  rw [Nat.succ_sub le_rfl, Nat.sub_self, pow_one, ← div_eq_mul_inv]

/-- **`V_n` is close to `V^{(n)}_{□'}` at all bonds of `T^{(n)}` in `□'^{∼2}`** (Core, the proof of
`lem:old-tests`(i), "The top layer"): `‖V_n(b) V^{(n)}_{□'}(b)⁻¹ - 1‖ ≤ K₀ ϑ_n` for the bonds `b`
with both ends in `□'^{∼2}`, for a tested cube `□'`, with the numbers `c₀` and `K₀ ≥ 3` of
`eq:old-tests-central`, when `3 ϑ_n ≤ c₀` and the plaquettes of `V^{(n)}_{□'}` in `□'^{∼2}` are at
most `c₀`.  A bond which is not central belongs to `(□'^{∼2})^*`.  A central bond is that of a bond
of `T^{(n+1)}` whose ends lie in `□'^{∼2}`, a union of blocks
(`Scales.centralBondAt_mem_bondsWithin_iff`).

The Core claims this away from the complement of `Y = □^{∼2} ⊆ □'^{∼2}`, and bounds the central
bonds near the complement by a plaquette; this is not needed. -/
theorem TestedCube.exists_bondDeviation_le_of_mem {r : ℝ} (hr : G.IsLogRadius r) (L : ℕ) :
    ∃ c₀ > 0, ∃ K₀ ≥ (3 : ℝ), ∀ {C : CubeSystem} {H : HistoryTests C G}, C.L = L →
      H.cubeTest.r = r → H.cubeTest.M₁ ≤ C.L ^ H.cubeTest.eMc → H.cubeTest.eMc ≤ C.eM₂ →
      ∀ {n : ℕ} {hk : n < C.k} {q : (C.s (n + 1) hk).Idx} {Vn : GField G (C.cellNum n)},
        H.TestedCube hk q Vn → 20 ≤ C.R (n + 1) → H.ϑ n ≠ ⊤ → 3 * (H.ϑ n).toReal ≤ c₀ →
        (∀ p : Site (C.cellNum n) × Fin 4 × Fin 4,
          DomainSeq.plaqCornerSites n hk.le p ⊆ cubeSupport C (n + 1) hk q 2 →
            (plaqDev (H.stepReferenceField n hk q Vn) p : ℝ) ≤ c₀) →
        ∀ b ∈ C.bondsWithin n hk.le (cubeSupport C (n + 1) hk q 2),
          (bondDeviation Vn (H.stepReferenceField n hk q Vn) b).toReal ≤ K₀ * (H.ϑ n).toReal := by
  obtain ⟨c₀, hc₀, K₀, hK₀, h⟩ := exists_bondDeviation_centralBondAt_le hr L
  refine ⟨c₀, hc₀, K₀, hK₀, ?_⟩
  intro C H hL hr' hM₁ hM₂ n hk q Vn hq hR hϑ hϑc hP b hbY
  have hX := isUnion_cubeSupport C (n + 1) hk q 2
  by_cases hb : ∃ e, C.centralBondAt n hk e = b
  · obtain ⟨e, rfl⟩ := hb
    have he := (Scales.centralBondAt_mem_bondsWithin_iff hX).1 hbY
    exact h hL hr' hM₁ hM₂ hq hR hϑ hϑc e he fun p hp ↦ hP p (hp.trans
      (C.bondCells_subset hk hX (Scales.mem_bondsWithin.1 he).1 (Scales.mem_bondsWithin.1 he).2))
  · refine (hq.toReal_bondDeviation_le hϑ (Scales.mem_stepStarBonds.2
      ⟨Scales.bondsWithin_subset_bondsMeeting _ hbY, fun e _ he ↦ hb ⟨e, he⟩⟩)).trans ?_
    exact mul_le_mul_of_nonneg_right hK₀ ENNReal.toReal_nonneg

end HistoryTests

/-- **`V_n` is close to `V^{(n)}_{□'}` at the bonds of `T^{(n)}` in `□'^{∼2}`** (Core, the proof of
`lem:old-tests`(i), "The top layer"; `HistoryTests.TestedCube.exists_bondDeviation_le_of_mem`), in
the form of the parts of `lem:old-tests`: there is a number `K₀ ≥ 3` such that for every large block
size `M_c = L^{eMc}`, at all small numbers `O`, for the tests of every cube system with the numbers
`K` and `M_c`, where the tests of the step pass, and for a cube `□'` of `𝗌_{n+1}` in `Ω^∼_{n+1}`,
`‖V_n(b) V^{(n)}_{□'}(b)⁻¹ - 1‖ ≤ K₀ ϑ_n` for the bonds `b` of `T^{(n)}` with both ends in
`□'^{∼2}`. -/
theorem MinimiserConstants.IsMinimalOrbit.exists_eventually_bondDeviation_le [NeZero N] {r : ℝ}
    {L : ℕ} {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput}
    (hK : K.IsMinimalOrbit hr hG) :
    ∃ K₀ ≥ (3 : ℝ), ∀ᶠ eMc : ℕ in atTop, ∀ᶠ O in OldTestsConstants.atSmall,
      ∀ (C : CubeSystem) (H : HistoryTests C G), H.UsesMinimiserConstants K hr hG eMc →
        ∀ (n : ℕ) (hk : n < C.k) (ℓ : Label C n) (σ : ℓ.StepChoice hk)
          (Vn : GField G (C.cellNum n)), H.OldTestsNumbers O n → H.StepTestsPass ℓ σ Vn →
          ∀ q ∈ (C.s (n + 1) hk).inner ((C.r (n + 1) hk).unionSites (enlarge ↑σ.region)),
            ∀ b ∈ C.bondsWithin n hk.le (cubeSupport C (n + 1) hk q 2),
              (bondDeviation Vn (H.stepReferenceField n hk q Vn) b).toReal ≤
                K₀ * (H.ϑ n).toReal := by
  obtain ⟨c₀, hc₀, K₀, hK₀, h⟩ := HistoryTests.TestedCube.exists_bondDeviation_le_of_mem hr L
  have hB : 0 < K.B₃ := zero_lt_one.trans_le K.one_le_B₃
  have hc₂ := regAvgUniformConst_pos G hr.pos
  set a := min (regAvgUniformConst G r / K.B₃) (c₀ / (2 * K.B₃))
  have ha : 0 < a := lt_min (div_pos hc₂ hB) (div_pos hc₀ (by positivity))
  refine ⟨K₀, hK₀, ?_⟩
  filter_upwards [hK.eventually_testedCube,
    hK.eventually_axialMinimiser_stepAverage_mem_regularFields,
    eventually_ge_atTop (K.eM₁ + K.R₂)] with eMc ht hreg he
  filter_upwards [ht, hreg, OldTestsConstants.eventually_plaq_bounds_le (N := N) le_rfl ha,
    OldTestsConstants.eventually_plaq_bounds_le (N := N) le_rfl hc₀]
    with O ht hreg hα hϑ C H hU n hk ℓ σ Vn hnum hT q hq b hb
  have hS := hK.minimiserSetting he hU (hU.eMc_eq ▸ hnum.eMc_le_eM₂)
  have hR : 20 ≤ C.R (n + 1) := by have := hnum.fifty_le_R; omega
  have hκ := hnum.κs_pos
  have hα₀ : 0 ≤ 2 * (1 + H.κs) * (H.ε (n + 1)).toReal := by positivity
  have hα₁ := (hα hnum).1
  have hL : (1 : ℝ) ≤ C.L := by exact_mod_cast C.L_pos
  refine h hU.L_eq hU.r_eq hS.M₁_le hnum.eMc_le_eM₂ (ht C H hU n hk ℓ σ Vn hnum hT q ?_) hR
    hnum.ϑ_ne_top ?_ (fun p hp ↦ ?_) b hb
  · exact mem_inner.2 ((mem_inner.1 hq).trans (unionSites_mono
      (enlargeIter_mono_left one_le_two _)))
  · have := (hϑ hnum).2
    have : 0 ≤ 2 * (1 + H.κs) * (H.ε (n + 1)).toReal / (C.L : ℝ) ^ 2 := by positivity
    have := ENNReal.toReal_nonneg (a := H.ϑ n)
    linarith
  · refine (H.plaqDev_stepReferenceField_le_of_mem_regularFields hS.M₁_le hnum.eMc_le_eM₂ hR
      (mul_nonneg hB.le hα₀) ?_ (hreg C H hU n hk ℓ σ Vn hnum hT q hq H.𝔱)
      (hp.trans (cubeSupport_mono C (n + 1) hk q (by norm_num)))).trans ?_
    · rw [hU.r_eq, mul_comm]
      exact (le_div_iff₀ hB).1 (hα₁.trans (min_le_left _ _))
    · refine (div_le_self (by positivity) (one_le_pow₀ hL)).trans ?_
      have := (le_div_iff₀ (by positivity)).1 (hα₁.trans (min_le_right _ _))
      linarith

end WilsonLoop

end CoreLean
