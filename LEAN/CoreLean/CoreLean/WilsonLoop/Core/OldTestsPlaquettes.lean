module

public import CoreLean.WilsonLoop.Core.CentralBondClose
public import CoreLean.WilsonLoop.Core.CentralBondPlaquettes
public import CoreLean.WilsonLoop.Core.CloseFieldAverages
public import CoreLean.WilsonLoop.Core.CubeSupportParent
public import CoreLean.WilsonLoop.Core.OldTestsTestedCube

/-!
# `lem:old-tests`(i): the central bonds and the plaquettes of `V_n` near a tested cube

The paragraphs "The central bonds" and "The plaquettes of `V_n`" of the proof of the first statement
of Core `lem:old-tests`(i) (`Continuum Limit Drafts/BALABAN_CORE.tex`), and the case `n = 0` of the
statement.  Let `□''` be a tested cube (`HistoryTests.TestedCube`), `V_{n+1} = M(V_n)`,
`U'' = U_{n+1,□''}(V_{n+1})` and `V^{(n)}_{□''} = M^n(U'')`.

* `M^{n+1}(U'') = M(V^{(n)}_{□''}) = V_{n+1}` on the bonds of `T^{(n+1)}` in `□''^{∼3}`: they are
  bonds of the top layer of the determining set of `□''^{∼4}`.
* `eq:old-tests-central`: `‖V_n(b_0) V^{(n)}_{□''}(b_0)⁻¹ - 1‖ ≤ K₀ ϑ_n` for the central bond `b_0`
  of a bond of `T^{(n+1)}` in `□''^{∼2}`.  The deviation test bounds the other bonds of `T^{(n)}` in
  `□''^{∼2}` by `3 ϑ_n`, and the central bond is determined by them and by the average
  (`lem:central-bond`, `exists_norm_centralBondAt_sub_one_le_of_stepAverage_eq`).
* `eq:old-tests-data`: `|V_n(∂p') - 1| ≤ α_t + (9 + K₀) ϑ_n` for the plaquettes `p'` of `T^{(n)}`
  whose blocks lie in `□''^∼`, since at most one bond of `p'` is central.
* For a cube `□` of `𝗌_n` in `Ω^∼_{n+1}`, the cube `□'` of `𝗌_{n+1}` which contains it is tested,
  and `□^{∼l} ⊆ □'^{∼l}` (`CubeSystem.cubeSupport_subset_cubeSupport_parent`).  For `n = 0`,
  where `f_□(V_0)` is the supremum of `|V_0(∂p) - 1|` over the plaquettes in `□^∼`, this gives
  `f_□(V_0) ≤ ε_0`.

## Main statements

* `CoreLean.WilsonLoop.HistoryTests.TestedCube.stepAverage_stepReferenceField_eq`:
  `M(V^{(n)}_{□''}) = V_{n+1}`.
* `CoreLean.WilsonLoop.HistoryTests.TestedCube.exists_bondDeviation_centralBondAt_le`:
  `eq:old-tests-central`.
* `CoreLean.WilsonLoop.HistoryTests.TestedCube.exists_plaqDev_le`: `eq:old-tests-data`.
* `CoreLean.WilsonLoop.OldTestsConstants.eventually_plaq_bounds_le`: the bounds of the plaquettes
  of `V_n` and `V_{n+1}` are small with `c₈`.
* `CoreLean.WilsonLoop.MinimiserConstants.IsMinimalOrbit.eventually_plaquetteTest_zero_le`: the
  first statement of (i) for `n = 0`.

## Implementation notes

* **The tested cube of a plaquette.**  The Core takes for `eq:old-tests-data` a plaquette with a
  corner in a tested cube, and chooses the cube by the bond `c''` whose central bond lies in the
  plaquette.  Here the plaquettes are those whose blocks lie in `□''^∼`, for one tested cube `□''`:
  the ends of `c''` are then centres in `□''^∼`, a union of cells of `T^{(n+1)}`, and there is no
  choice.  The plaquettes in `□^∼`, for a cube `□` of `𝗌_n` in `Ω^∼_{n+1}`, are of this kind for the
  cube `□' ⊇ □` of `𝗌_{n+1}`.
* **The number `K₀`** is `max 3 (3 C)` for the number `C` of
  `exists_norm_centralBondAt_sub_one_le_of_stepAverage_eq`; the Core has `max 3 (6 π L⁵ C'_3)`.

## References

* Core, `lem:old-tests` and its proof of (i), `eq:old-tests-central`, `eq:old-tests-data`;
  `lem:central-bond`, `def:step-setting`(ii), `def:cube-minimiser`(ii).
-/

@[expose] public section

open Filter (atTop eventually_ge_atTop)

open Finset

open scoped ENNReal

noncomputable section

namespace CoreLean

namespace WilsonLoop

open Blocks Cubes CubeGrid

variable {N : ℕ}

/-! ### The central bonds near a tested cube -/

namespace HistoryTests

variable {G : GaugeGroup N} [CompactSpace G.carrier] {C : CubeSystem} {H : HistoryTests C G}
  {n : ℕ} {hk : n < C.k} {c : (C.s (n + 1) hk).Idx} {Vn : GField G (C.cellNum n)}

namespace TestedCube

/-- **`M^{n+1}(U'') = M(V^{(n)}_{□''}) = V_{n+1}` on the bonds of `T^{(n+1)}` in `□''^{∼3}`** (Core,
the first paragraph of the proof of `lem:old-tests`(i), for the bonds in `□''^{∼2}`): "the average
of the order `n + 1` of `U''` is `V_{n+1}` on the bonds of `T^{(n+1)}` in `□''^{∼2}`, which are
bonds of the top layer of its determining set".  The numbers are `M₁ ≤ M_c ≤ M₂` and
`R_{n+1} ≥ 20` (`fieldAverage_extend_eq_of_mem_cubeConstraintSet_of_le`). -/
theorem stepAverage_stepReferenceField_eq (hc : H.TestedCube hk c Vn)
    (hM₁ : H.cubeTest.M₁ ≤ C.L ^ H.cubeTest.eMc) (hM₂ : H.cubeTest.eMc ≤ C.eM₂)
    (hR : 20 ≤ C.R (n + 1)) {b : Fin 4 × Site (C.cellNum (n + 1))}
    (hb : b ∈ C.bondsWithin (n + 1) hk (cubeSupport C (n + 1) hk c 3)) :
    stepAverage C.toScales H.cubeTest.hr n hk (H.stepReferenceField n hk c Vn) b.1 b.2 =
      stepAverage C.toScales H.cubeTest.hr n hk Vn b.1 b.2 := by
  rw [stepReferenceField_eq_fieldAverage, ← fieldAverage_succ_eq_stepAverage]
  exact fieldAverage_extend_eq_of_mem_cubeConstraintSet_of_le hM₁ hM₂ (by simpa using hR)
    (axialMinimiser_spec hc.isAxialMinimiserDefined.1 hc.isAxialMinimiserDefined.2).1.1 _ hb

/-- **The central bonds** (Core, the proof of `lem:old-tests`(i), `eq:old-tests-central`):
`‖V_n(b_0) V^{(n)}_{□''}(b_0)⁻¹ - 1‖ ≤ K₀ ϑ_n` for the central bond `b_0` of a bond `b` of
`T^{(n+1)}` with both ends in `□''^{∼2}`, for a tested cube `□''`.  There are numbers `c₀ > 0` and
`K₀ ≥ 3`, which depend on `G`, `r_G` and `L` only, for which this holds when `3 ϑ_n ≤ c₀` and the
plaquettes of `V^{(n)}_{□''}` with corners in the two blocks of `b` are at most `c₀`.

The deviation test bounds the bonds of the two blocks other than `b_0` by `3 ϑ_n`: they are bonds
of `(□''^{∼2})^*`, since `b_0` is the only central bond in the two blocks
(`Scales.centralBondAt_mem_bondsWithin_bondCells_iff`).  The averages of `V_n` and of
`V^{(n)}_{□''}` agree at `b` (`stepAverage_stepReferenceField_eq`), so that `lem:central-bond`
applies. -/
theorem exists_bondDeviation_centralBondAt_le {r : ℝ} (hr : G.IsLogRadius r) (L : ℕ) :
    ∃ c₀ > 0, ∃ K₀ ≥ (3 : ℝ), ∀ {C : CubeSystem} {H : HistoryTests C G}, C.L = L →
      H.cubeTest.r = r → H.cubeTest.M₁ ≤ C.L ^ H.cubeTest.eMc → H.cubeTest.eMc ≤ C.eM₂ →
      ∀ {n : ℕ} {hk : n < C.k} {c : (C.s (n + 1) hk).Idx} {Vn : GField G (C.cellNum n)},
        H.TestedCube hk c Vn → 20 ≤ C.R (n + 1) → H.ϑ n ≠ ⊤ → 3 * (H.ϑ n).toReal ≤ c₀ →
        ∀ b ∈ C.bondsWithin (n + 1) hk (cubeSupport C (n + 1) hk c 2),
          (∀ p : Site (C.cellNum n) × Fin 4 × Fin 4,
            DomainSeq.plaqCornerSites n hk.le p ⊆ C.bondCells hk b →
              (plaqDev (H.stepReferenceField n hk c Vn) p : ℝ) ≤ c₀) →
          (bondDeviation Vn (H.stepReferenceField n hk c Vn) (C.centralBondAt n hk b)).toReal ≤
            K₀ * (H.ϑ n).toReal := by
  obtain ⟨c₀, hc₀, K, hK, h⟩ := exists_norm_centralBondAt_sub_one_le_of_stepAverage_eq hr L
  refine ⟨c₀, hc₀, max 3 (3 * K), le_max_left _ _, ?_⟩
  intro C H hL hr' hM₁ hM₂ n hk c Vn hc hR hϑ hϑc b hb hP
  subst hr'
  have hϑ₀ := ENNReal.toReal_nonneg (a := H.ϑ n)
  have hsub : C.bondCells hk b ⊆ cubeSupport C (n + 1) hk c 2 :=
    C.bondCells_subset hk (isUnion_cubeSupport C (n + 1) hk c 2)
      (Scales.mem_bondsWithin.1 hb).1 (Scales.mem_bondsWithin.1 hb).2
  refine (h hL hk b Vn (H.stepReferenceField n hk c Vn) (by positivity) hϑc (fun b' h₁ hb' ↦ ?_)
    hP (hc.stepAverage_stepReferenceField_eq hM₁ hM₂ hR (Scales.bondsWithin_mono
      (cubeSupport_mono C (n + 1) hk c (by norm_num)) hb)).symm).trans ?_
  · have hmem : b' ∈ deviationBonds n hk c := Scales.mem_stepStarBonds.2
      ⟨Scales.mem_bondsMeeting.2 (.inl (hsub (Scales.mem_bondsWithin.1 h₁).1)),
        fun e _ he ↦ hb' (by
          subst he
          rw [Scales.centralBondAt_mem_bondsWithin_bondCells_iff.1 h₁])⟩
    exact hc.toReal_bondDeviation_le hϑ hmem
  · rw [← mul_assoc, mul_comm K 3]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) hϑ₀

/-- The plaquettes of `V_n` near a tested cube, from the bounds of the deviation at the central
bonds: if `‖V_n(b_0) V^{(n)}_{□''}(b_0)⁻¹ - 1‖ ≤ K₀ ϑ_n`, `K₀ ≥ 3`, for the central bonds of the
bonds of `T^{(n+1)}` with both ends in `□''^∼`, then `|V_n(∂p') - 1| ≤ α_t + (9 + K₀) ϑ_n` for the
plaquettes `p'` whose blocks lie in `□''^∼`: at most one of the four bonds of `p'` is central
(`Scales.sum_plaquette_le_of_centralBondAt`), and the others are bonds of `(□''^{∼2})^*`. -/
theorem plaqDev_le_of_centralBondAt_le [NeZero N] (hc : H.TestedCube hk c Vn) (hϑ : H.ϑ n ≠ ⊤)
    {K₀ : ℝ} (hK₀ : 3 ≤ K₀)
    (h : ∀ b ∈ C.bondsWithin (n + 1) hk (cubeSupport C (n + 1) hk c 1),
      (bondDeviation Vn (H.stepReferenceField n hk c Vn) (C.centralBondAt n hk b)).toReal ≤
        K₀ * (H.ϑ n).toReal)
    {x : Site (C.cellNum n)} {μ ν : Fin 4} (hμν : μ ≠ ν)
    (hp : DomainSeq.plaqCornerSites n hk.le (x, μ, ν) ⊆ cubeSupport C (n + 1) hk c 1) :
    (plaqDev Vn (x, μ, ν) : ℝ) ≤ 2 * (1 + H.κs) * (H.ε (n + 1)).toReal / (C.L : ℝ) ^ 2 +
      (9 + K₀) * (H.ϑ n).toReal := by
  have hϑ₀ := ENNReal.toReal_nonneg (a := H.ϑ n)
  have h12 := cubeSupport_mono C (n + 1) hk c one_le_two
  -- the ends of the bonds of the plaquette
  have hcorner : ∀ b ∈ ({(μ, x), (ν, x + unit _ μ), (μ, x + unit _ ν), (ν, x)} :
      Finset (Fin 4 × Site (C.cellNum n))),
      b ∈ C.bondsWithin n hk.le (cubeSupport C (n + 1) hk c 1) := by
    simp only [DomainSeq.plaqCornerSites, insert_subset_iff, singleton_subset_iff] at hp
    obtain ⟨h₁, h₂, h₃, h₄⟩ := hp
    simp only [mem_insert, mem_singleton, forall_eq_or_imp, forall_eq, Scales.mem_bondsWithin]
    exact ⟨⟨h₁, h₂⟩, ⟨h₂, h₄⟩, ⟨h₃, (congrArg (fun z ↦ (C.cells n hk.le).centre z ∈ _)
      (add_right_comm x _ _)).mpr h₄⟩, h₁, h₃⟩
  have hsum := Scales.sum_plaquette_le_of_centralBondAt (hn := hk) (x := x) hμν
    (f := fun b ↦ (bondDeviation Vn (H.stepReferenceField n hk c Vn) b).toReal)
    (a := 3 * (H.ϑ n).toReal) (K := K₀ * (H.ϑ n).toReal) (by nlinarith)
    (fun b hb hb' ↦ ?_) fun e he ↦ ?_
  · refine (GField.plaqDev_le_add_sum_bondDeviation Vn (H.stepReferenceField n hk c Vn) x μ
      ν).trans (add_le_add (hc.plaqDev_stepReferenceField_le _ hp) (hsum.trans_eq (by ring)))
  · exact hc.toReal_bondDeviation_le hϑ (Scales.mem_stepStarBonds.2
      ⟨Scales.mem_bondsMeeting.2 (.inl (h12 (Scales.mem_bondsWithin.1 (hcorner b hb)).1)),
        fun e _ ↦ hb' e⟩)
  · exact h e ((Scales.centralBondAt_mem_bondsWithin_iff
      (isUnion_cubeSupport C (n + 1) hk c 1)).1 (hcorner _ he))

/-- **The plaquettes of `V_n` near a tested cube** (Core, the proof of `lem:old-tests`(i),
`eq:old-tests-data`): `|V_n(∂p') - 1| ≤ α_t + (9 + K₀) ϑ_n`, `α_t = 2 (1 + κ_s) ε_{n+1} L⁻²`, for
the plaquettes `p'` of `T^{(n)}` whose blocks lie in `□''^∼`, for a tested cube `□''`.  There are
numbers `c₀ > 0` and `K₀ ≥ 3`, which depend on `G`, `r_G` and `L` only, for which this holds when
`3 ϑ_n ≤ c₀` and `α_t ≤ c₀`: `eq:old-tests-central` (`exists_bondDeviation_centralBondAt_le`) with
`plaqDev_le_of_centralBondAt_le`. -/
theorem exists_plaqDev_le [NeZero N] {r : ℝ} (hr : G.IsLogRadius r) (L : ℕ) :
    ∃ c₀ > 0, ∃ K₀ ≥ (3 : ℝ), ∀ {C : CubeSystem} {H : HistoryTests C G}, C.L = L →
      H.cubeTest.r = r → H.cubeTest.M₁ ≤ C.L ^ H.cubeTest.eMc → H.cubeTest.eMc ≤ C.eM₂ →
      ∀ {n : ℕ} {hk : n < C.k} {c : (C.s (n + 1) hk).Idx} {Vn : GField G (C.cellNum n)},
        H.TestedCube hk c Vn → 20 ≤ C.R (n + 1) → H.ϑ n ≠ ⊤ → 3 * (H.ϑ n).toReal ≤ c₀ →
        2 * (1 + H.κs) * (H.ε (n + 1)).toReal / (C.L : ℝ) ^ 2 ≤ c₀ →
        ∀ {x : Site (C.cellNum n)} {μ ν : Fin 4}, μ ≠ ν →
          DomainSeq.plaqCornerSites n hk.le (x, μ, ν) ⊆ cubeSupport C (n + 1) hk c 1 →
          (plaqDev Vn (x, μ, ν) : ℝ) ≤
            2 * (1 + H.κs) * (H.ε (n + 1)).toReal / (C.L : ℝ) ^ 2 +
              (9 + K₀) * (H.ϑ n).toReal := by
  obtain ⟨c₀, hc₀, K₀, hK₀, h⟩ := exists_bondDeviation_centralBondAt_le hr L
  refine ⟨c₀, hc₀, K₀, hK₀, ?_⟩
  intro C H hL hr' hM₁ hM₂ n hk c Vn hc hR hϑ hϑc hα x μ ν hμν hp
  have h12 := cubeSupport_mono C (n + 1) hk c one_le_two
  exact hc.plaqDev_le_of_centralBondAt_le hϑ hK₀ (fun b hb ↦
    h hL hr' hM₁ hM₂ hc hR hϑ hϑc b (Scales.bondsWithin_mono h12 hb) fun p hp' ↦
      (hc.plaqDev_stepReferenceField_le p (hp'.trans
        (C.bondCells_subset hk (isUnion_cubeSupport C (n + 1) hk c 1)
          (Scales.mem_bondsWithin.1 hb).1 (Scales.mem_bondsWithin.1 hb).2))).trans hα) hμν hp

end TestedCube

end HistoryTests

/-! ### At every large block size and all small numbers -/

/-- **The bounds of the plaquettes of `V_n` and `V_{n+1}` are small with `c₈`** (Core, the proof of
`lem:old-tests`(i)): for given numbers `K₀ ≥ 0` and `a > 0`, at all small numbers `O`, under the
hypotheses of the lemma on the numbers, `2 (1 + κ_s) ε_{n+1} ≤ a` and
`α_d = 2 (1 + κ_s) ε_{n+1} L⁻² + (9 + K₀) ϑ_n ≤ a`. -/
theorem OldTestsConstants.eventually_plaq_bounds_le {K₀ : ℝ} (hK₀ : 0 ≤ K₀) {a : ℝ} (ha : 0 < a) :
    ∀ᶠ O in OldTestsConstants.atSmall, ∀ {G : GaugeGroup N} [CompactSpace G.carrier]
      {C : CubeSystem} {H : HistoryTests C G} {n : ℕ}, H.OldTestsNumbers O n →
        2 * (1 + H.κs) * (H.ε (n + 1)).toReal ≤ a ∧
          2 * (1 + H.κs) * (H.ε (n + 1)).toReal / (C.L : ℝ) ^ 2 +
            (9 + K₀) * (H.ϑ n).toReal ≤ a := by
  filter_upwards [OldTestsConstants.eventually_mul_c₈_le (5 / 2) (half_pos ha),
    OldTestsConstants.eventually_mul_c₈_le (9 + K₀) (half_pos ha),
    OldTestsConstants.eventually_mul_c₈_le 1 one_pos] with O hα hϑc hc₈ G _ C H n hnum
  have hL : (1 : ℝ) ≤ C.L := by exact_mod_cast C.L_pos
  have hc₈₀ := O.c₈_pos
  have hεc := hnum.two_mul_toReal_ε_le
  have hϑ := hnum.toReal_ϑ_le
  have hε₀ := ENNReal.toReal_nonneg (a := H.ε n)
  have hε' := hnum.one_add_κs_mul_ε_succ_le
  have hα₀ : 0 ≤ 2 * (1 + H.κs) * (H.ε (n + 1)).toReal := by
    have := hnum.κs_pos
    positivity
  have hα₁ : 2 * (1 + H.κs) * (H.ε (n + 1)).toReal ≤ a / 2 := by linarith
  have hϑ₁ : (H.ϑ n).toReal ≤ O.c₈ := by nlinarith
  have hαt := div_le_self hα₀ (one_le_pow₀ (n := 2) hL)
  exact ⟨by linarith, by nlinarith⟩


namespace MinimiserConstants

variable {G : GaugeGroup N} [CompactSpace G.carrier] [NeZero N] {r : ℝ} {L : ℕ}
  {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput}

/-- **The plaquettes of `V_n` near a tested cube** (Core, the proof of `lem:old-tests`(i),
`eq:old-tests-data`; `HistoryTests.TestedCube.exists_plaqDev_le`), in the form of the parts of
`lem:old-tests`: there is a number `K₀ ≥ 3` such that for every large block size `M_c = L^{eMc}`, at
all small numbers `O`, for the tests of every cube system with the numbers `K` and `M_c`,
`|V_n(∂p') - 1| ≤ α_t + (9 + K₀) ϑ_n` for the plaquettes `p'` of `T^{(n)}` whose blocks lie in
`□''^∼` for a cube `□''` of `𝗌_{n+1}` in `Ω^{∼2}_{n+1}`, where the tests of the step pass. -/
theorem IsMinimalOrbit.exists_eventually_plaqDev_le (hK : K.IsMinimalOrbit hr hG) :
    ∃ K₀ ≥ (3 : ℝ), ∀ᶠ eMc : ℕ in atTop, ∀ᶠ O in OldTestsConstants.atSmall,
      ∀ (C : CubeSystem) (H : HistoryTests C G), H.UsesMinimiserConstants K hr hG eMc →
        ∀ (n : ℕ) (hk : n < C.k) (ℓ : Label C n) (σ : ℓ.StepChoice hk)
          (Vn : GField G (C.cellNum n)), H.OldTestsNumbers O n → H.StepTestsPass ℓ σ Vn →
          ∀ c ∈ (C.s (n + 1) hk).inner (ℓ.stepTestRegion σ.region),
            ∀ {x : Site (C.cellNum n)} {μ ν : Fin 4}, μ ≠ ν →
              DomainSeq.plaqCornerSites n hk.le (x, μ, ν) ⊆ cubeSupport C (n + 1) hk c 1 →
              (plaqDev Vn (x, μ, ν) : ℝ) ≤
                2 * (1 + H.κs) * (H.ε (n + 1)).toReal / (C.L : ℝ) ^ 2 +
                  (9 + K₀) * (H.ϑ n).toReal := by
  obtain ⟨c₀, hc₀, K₀, hK₀, h⟩ := HistoryTests.TestedCube.exists_plaqDev_le hr L
  refine ⟨K₀, hK₀, ?_⟩
  filter_upwards [hK.eventually_testedCube, eventually_ge_atTop (K.eM₁ + K.R₂)] with eMc ht he
  filter_upwards [ht, OldTestsConstants.eventually_plaq_bounds_le (K₀ := 0) le_rfl hc₀]
    with O ht hb C H hU n hk ℓ σ Vn hnum hT c hc x μ ν hμν hp
  have hR := hnum.fifty_le_R
  have hα := (hb hnum).2
  have hϑ₀ := ENNReal.toReal_nonneg (a := H.ϑ n)
  have hα₀ : 0 ≤ 2 * (1 + H.κs) * (H.ε (n + 1)).toReal / (C.L : ℝ) ^ 2 := by
    have := hnum.κs_pos
    positivity
  exact h hU.L_eq hU.r_eq (hK.minimiserSetting he hU (hU.eMc_eq ▸ hnum.eMc_le_eM₂)).M₁_le
    hnum.eMc_le_eM₂ (ht C H hU n hk ℓ σ Vn hnum hT c hc) (by omega) hnum.ϑ_ne_top (by linarith)
    (by linarith) hμν hp

/-- **`lem:old-tests`(i), first statement, for `n = 0`** (Core, the proof, "For `n = 0` this is the
first statement of (i)"): for every large block size `M_c = L^{eMc}`, at all small numbers `O`, for
the tests of every cube system with the numbers `K` and `M_c`, `f_□(V_0) ≤ ε_0` for the cubes `□` of
`𝗌_0` in `Ω^∼_1`, where the tests of the step pass.  The test `f_□(V_0)` is the supremum of
`|V_0(∂p) - 1|` over the plaquettes in `□^∼ ⊆ □'^∼`, for the tested cube `□' ⊇ □` of `𝗌_1`, and
`α_t + (9 + K₀) ϑ_0 ≤ ε_0` when `(9 + K₀) c₈ ≤ 4/9` (`OldTestsArith.alpha_d_zero`). -/
theorem IsMinimalOrbit.eventually_plaquetteTest_zero_le (hK : K.IsMinimalOrbit hr hG) :
    ∀ᶠ eMc : ℕ in atTop, ∀ᶠ O in OldTestsConstants.atSmall,
      ∀ (C : CubeSystem) (H : HistoryTests C G), H.UsesMinimiserConstants K hr hG eMc →
        ∀ (hk : 0 < C.k) (ℓ : Label C 0) (σ : ℓ.StepChoice hk) (V : GField G (C.cellNum 0)),
          H.OldTestsNumbers O 0 → H.StepTestsPass ℓ σ V →
          ∀ c ∈ (C.s 0 hk.le).inner ((C.r (0 + 1) hk).unionSites (enlarge ↑σ.region)),
            H.cubeTest.plaquetteTest 0 hk.le c V ≤ H.ε 0 := by
  obtain ⟨K₀, hK₀, h⟩ := hK.exists_eventually_plaqDev_le
  filter_upwards [h] with eMc h
  filter_upwards [h, OldTestsConstants.eventually_mul_c₈_le (9 + K₀)
    (show (0 : ℝ) < 4 / 9 by norm_num)] with O h hc₈ C H hU hk ℓ σ V hnum hT c hc
  refine (CubeTestParams.plaquetteTest_zero_le_iff _ c V).2 fun x μ ν hμν hp ↦ ?_
  -- the plaquette, on `T^{(0)}`, has its blocks in `□'^∼` for the cube `□' ⊇ □` of `𝗌₁`
  have hcorners : DomainSeq.plaqCornerSites 0 hk.le (x.cast C.cellNum_zero.symm, μ, ν) ⊆
      cubeSupport C (0 + 1) hk (CubeGrid.parent (C.s 0 hk.le) (C.s (0 + 1) hk) c) 1 := by
    rw [C.plaqCornerSites_zero_cast hk.le x μ ν]
    exact hp.trans (CubeSystem.cubeSupport_subset_cubeSupport_parent (Nat.zero_le 1) hk c 1)
  have hV := h C H hU 0 hk ℓ σ V hnum hT _ (ℓ.inner_subset_inner_stepTestRegion σ.region
    (parent_mem_inner_unionSites (CubeSystem.s_side_dvd_s_of_le (Nat.zero_le 1) hk)
      (C.s_side_dvd_r hk) hc)) hμν.ne hcorners
  have hle := hV.trans (OldTestsArith.alpha_d_zero hnum.κs_pos.le hnum.κs_le
    (by exact_mod_cast C.three_le_L) ENNReal.toReal_nonneg hnum.toReal_ε_succ_le (by linarith)
    hnum.toReal_ϑ_le hc₈)
  exact (ENNReal.toReal_le_toReal ENNReal.coe_ne_top hnum.ε_ne_top).1 hle

end MinimiserConstants

end WilsonLoop

end CoreLean
