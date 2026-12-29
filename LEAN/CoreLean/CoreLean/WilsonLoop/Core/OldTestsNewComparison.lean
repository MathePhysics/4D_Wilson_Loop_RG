module

public import CoreLean.WilsonLoop.Core.OldTestsComparison
public import CoreLean.WilsonLoop.Core.OldTestsNewAverages

/-!
# `lem:old-tests`(ii): the comparison of the new minimal configuration with that of a cube

The paragraphs "The sequence on a neighbourhood of a cube" and "The comparison" of the proof of Core
`lem:old-tests`(ii) (`Continuum Limit Drafts/BALABAN_CORE.tex`).  Let `□'` be a cube of `𝗌_{n+1}` in
`Ω_{n+1}`, `U' = U_{n+1,□'}(V_{n+1})` its minimal configuration, and `U_{n+1}` the minimal
configuration of the new sequence of the step.  The new sequence localised to `Y' = □'^{∼2}`
(`def:localised-sequence`: the domains `Ω_l ∩ Ω_l(Y')`, `l ≤ n + 1`) has its domains in those of the
new sequence and of the minimal sequence of `□'^{∼4}`, so that `prop:comparison` applies to the
restrictions of `U_{n+1}` and `U'` to `Y'`.

## Main statements

* `MinimiserConstants.IsMinimalOrbit.exists_eventually_plaqDev_stepMinimiser_le`: the plaquettes of
  `U_{n+1}` in `□'^∼`, from those of `U'` and the deviations of the averages of the two in `Y'`.

## References

* Core, `lem:old-tests`(ii) and its proof; `prop:comparison`, `eq:comparison`,
  `cor:moved-plaquette`, `def:localised-sequence`, `def:minimal-sequence`, `def:distance`.
-/

@[expose] public section

open Filter (atTop eventually_ge_atTop)

open Finset

open scoped ENNReal Topology

noncomputable section

namespace CoreLean

namespace WilsonLoop

open Blocks Cubes CubeGrid

variable {N : ℕ} {G : GaugeGroup N} [CompactSpace G.carrier] [NeZero N] {r : ℝ} {L : ℕ}
  {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput}

/-! ### The comparison -/

namespace MinimiserConstants

/-- **The plaquettes of the new minimal configuration near a cube of `Ω_{n+1}`** (Core, the proof of
`lem:old-tests`(ii), "The comparison" and "The plaquettes of `U_{n+1}`"): for numbers `Q` at which
`prop:comparison` holds at the block size and the width of `K` (`ComparisonConstants.ComparesAt`)
there are numbers `C_c ≥ 0` and `a > 0` such that for every large block size `M_c = L^{eMc} ≤ M₂`
the following holds for the tests of every cube system with the numbers `K` and `M_c`.  At a step
with `R_{n+1} ≥ 50`, let the data of the new sequence be regular with the constant `a` on a support
`W ⊇ Ω^∼_{n+1}`, and the plaquettes of `V_{n+1} = M(V_n)` in `□'^{∼4}` be at most `a`, for a cube
`□'` of `𝗌_{n+1}` in `Ω_{n+1}`, with the minimal configuration `U'`.  If

* `‖M^l(U_{n+1})(b) M^l(U')(b)⁻¹ - 1‖ ≤ β' ≤ a` for `l ≤ n` and the bonds `b` of `T^{(l)}` in
  `□'^{∼2}`,
* `‖V_n(b) M^n(U')(b)⁻¹ - 1‖ ≤ β ≤ a` for the bonds of `T^{(n)}` in `□'^{∼2}`,
* `|U'(∂p) - 1| ≤ γ (a₀/a_m)²`, `γ ≤ a`, for a plaquette `p` of `T^{(0)}` in `□'^∼` and in the
  domain `Ω_m` of the new sequence, `m ≤ n + 1`,

then `|U_{n+1}(∂p) - 1| ≤ (γ + C_c (β + e^{-¼ δ₂ M₂ R_{n+1}} β'))(a₀/a_m)²`, with the rate `δ₂`
of `Q`.

The averages agree on the layer `n + 1` of the localised sequence.  On its bonds of the layer `n`
which are bonds of the layer `n` of the new sequence the average of `U_{n+1}` is `V_n`.  All other
bonds of its layers have an end within `20 M_c a_{n+1}` of the complement of `□'^{∼2}`
(`DomainSeq.layerBonds_localisedSeq_sdiff_subset`), at a weighted distance `≥ ½ M₂ R_{n+1}` from
`□'^∼`. -/
theorem IsMinimalOrbit.exists_eventually_plaqDev_stepMinimiser_le (hK : K.IsMinimalOrbit hr hG)
    {Q : ComparisonConstants} (hQ : Q.ComparesAt hG hr L K.eM₁ K.R₂) :
    ∃ Cc ≥ (0 : ℝ), ∃ a > (0 : ℝ), ∀ᶠ eMc : ℕ in atTop,
      ∀ (C : CubeSystem) (H : HistoryTests C G), H.UsesMinimiserConstants K hr hG eMc →
        eMc ≤ C.eM₂ →
      ∀ ⦃n : ℕ⦄ ⦃hk : n < C.k⦄ ⦃ℓ : Label C n⦄ ⦃σ : ℓ.StepChoice hk⦄
        ⦃hLR : 27 < 8 * C.L * C.R (n + 1)⦄ ⦃heM₁ : K.eM₁ ≤ C.mT + C.k⦄
        (W : (ℓ.step σ hLR).toDomainSeq.Support K.eM₁ heM₁ K.R₂) ⦃V : Data G C.toScales⦄
        ⦃Vn : GField G (C.cellNum n)⦄, 50 ≤ C.R (n + 1) →
      (C.r (n + 1) hk).unionSites (enlarge ↑σ.region) ⊆ W.sites →
      IsRegularData H.cubeTest.hr (ℓ.step σ hLR).toDomainSeq W.sites
        (Data.afterStep H.cubeTest.hr n hk V Vn) a →
      ∀ q ∈ (C.s (n + 1) hk).inner ((C.r (n + 1) hk).unionSites σ.region),
        C.PlaqSmallOn (n + 1) hk (cubeSupport C (n + 1) hk q 4) a
          (stepAverage C.toScales H.cubeTest.hr n hk Vn) →
      ∀ ⦃β β' γ : ℝ⦄, 0 ≤ β → β ≤ a → 0 ≤ β' → β' ≤ a → 0 ≤ γ → γ ≤ a →
        (∀ l (hl : l ≤ n), ∀ b ∈ C.bondsWithin l (hl.trans hk.le) (cubeSupport C (n + 1) hk q 2),
          bondDeviation
              (fieldAverage C.toScales H.cubeTest.hr l (hl.trans hk.le)
                (H.stepMinimiser ℓ σ hLR W.sites V Vn))
              (fieldAverage C.toScales H.cubeTest.hr l (hl.trans hk.le)
                (H.stepCubeField n hk q Vn)) b ≤ ENNReal.ofReal β') →
        (∀ b ∈ C.bondsWithin n hk.le (cubeSupport C (n + 1) hk q 2),
          bondDeviation Vn (H.stepReferenceField n hk q Vn) b ≤ ENNReal.ofReal β) →
      ∀ ⦃m : ℕ⦄, m ≤ n + 1 → ∀ ⦃x : Site C.size⦄ ⦃μ ν : Fin 4⦄,
        plaqCorners x μ ν ⊆ cubeSupport C (n + 1) hk q 1 →
        plaqCorners x μ ν ⊆ (ℓ.step σ hLR).toDomainSeq.Ω m →
        (plaqDev (H.stepCubeField n hk q Vn) (x, μ, ν) : ℝ) ≤
          γ * (C.spacing 0 / C.spacing m) ^ 2 →
        (plaqDev (H.stepMinimiser ℓ σ hLR W.sites V Vn) (x, μ, ν) : ℝ) ≤
          (γ + Cc * (β + Real.exp (-(1 / 4) * Q.δ₂ * (C.M₂ * C.R (n + 1))) * β')) *
            (C.spacing 0 / C.spacing m) ^ 2 := by
  have hL := K.one_lt_L
  have hR₂ := K.twentyOne_mul_le_R₂
  obtain ⟨Cc, hCc, a, ha, m₀, hcomp⟩ := hK.exists_plaqDev_stepBackgroundField_le hQ
  refine ⟨Cc, hCc, min a K.a₁v, lt_min ha K.a₁v_pos, ?_⟩
  set δ := Q.δ₂
  have hδ : 0 < δ := Q.δ₂_pos
  filter_upwards [eventually_ge_atTop (K.eM₁ + K.R₂), eventually_ge_atTop m₀] with eMc he hem
  intro C H hU hM₂ n hk ℓ σ hLR heM₁ W V Vn hR50 hWΩ hV q hq hV' β β' γ hβ hβa hβ' hβ'a hγ hγa hdev
    hdevn m hmn x μ ν hx hxΩ hpU'
  have hS := hK.minimiserSetting he hU hM₂
  have hR : 20 ≤ C.R (n + 1) := by omega
  have ha' : 0 ≤ min a K.a₁v := (lt_min ha K.a₁v_pos).le
  have haT : min a K.a₁v ≤ H.cubeTest.a₁v := hU.a₁v_eq ▸ min_le_right _ _
  -- the averages of the order `n + 1` and those of `U_{n+1}` on the layer `n`
  have hY4 := cubeSupport_four_subset_unionSites_enlarge hq
  have h12 : cubeSupport C (n + 1) hk q 1 ⊆ cubeSupport C (n + 1) hk q 2 :=
    cubeSupport_mono C (n + 1) hk q (by norm_num)
  have h23 : cubeSupport C (n + 1) hk q 2 ⊆ cubeSupport C (n + 1) hk q 3 :=
    cubeSupport_mono C (n + 1) hk q (by norm_num)
  have h24 : cubeSupport C (n + 1) hk q 2 ⊆ cubeSupport C (n + 1) hk q 4 :=
    cubeSupport_mono C (n + 1) hk q (by norm_num)
  have hYΩ := h24.trans hY4
  have hYW := hYΩ.trans hWΩ
  have htop : ∀ b ∈ C.bondsWithin (n + 1) hk (cubeSupport C (n + 1) hk q 2),
      bondDeviation (fieldAverage C.toScales H.cubeTest.hr (n + 1) hk
          (H.stepMinimiser ℓ σ hLR W.sites V Vn))
        (fieldAverage C.toScales H.cubeTest.hr (n + 1) hk (H.stepCubeField n hk q Vn)) b = 0 :=
    fun b hb ↦ (bondDeviation_congr
      (hS.fieldAverage_succ_stepMinimiser_apply hWΩ haT hV (Scales.bondsWithin_mono hYΩ hb))
      (hS.fieldAverage_cubeField_eq hR ha' haT hV' (Scales.bondsWithin_mono h23 hb))).trans
        (bondDeviation_self _ _)
  have hlayer : ∀ b ∈ C.bondsWithin n hk.le (cubeSupport C (n + 1) hk q 2),
      b ∈ (ℓ.step σ hLR).toDomainSeq.layerBonds n hk.le →
      bondDeviation (fieldAverage C.toScales H.cubeTest.hr n hk.le
          (H.stepMinimiser ℓ σ hLR W.sites V Vn))
        (fieldAverage C.toScales H.cubeTest.hr n hk.le (H.stepCubeField n hk q Vn)) b ≤
          ENNReal.ofReal β := fun b hb hbD ↦ by
    refine (bondDeviation_congr ?_ rfl).trans_le (hdevn b hb)
    rw [← H.stepEvaluationField_eq]
    exact hS.stepEvaluationField_apply_of_mem_layerBonds W haT hV hbD
      (hYW (Scales.mem_bondsWithin.1 hb).1) (hYW (Scales.mem_bondsWithin.1 hb).2)
  -- the two configurations at the numbers of `K`
  have heMc := hU.eMc_le_mT
  have hVK := hV
  have hVK' := hV'
  simp only [hU.isRegularData_afterStep_iff] at hVK
  simp only [hU.stepAverage_eq] at hVK'
  simp only [HistoryTests.stepCubeField, hU.cubeField_eq, hU.stepMinimiser_eq, hU.fieldAverage_eq,
    hU.stepAverage_eq] at hdev hlayer htop hpU' ⊢
  clear hdevn hV hV' haT
  obtain rfl : C.L = L := hU.L_eq
  have hMc : K.R₂ * K.M₁ ≤ C.L ^ eMc := K.R₂_mul_M₁_le_pow he
  have hM₁ : K.M₁ ≤ C.L ^ eMc := (Nat.le_mul_of_pos_left _ K.R₂_pos).trans hMc
  have hle : eMc ≤ C.eM := by have := hS.eMc_add_two_le; omega
  -- the localised sequence, and its support
  set D' := (ℓ.step σ hLR).toDomainSeq.localisedSeq eMc K.M₁ (cubeSupport C (n + 1) hk q 2) heMc
    hle le_rfl (n + 1) hk
    with hD'
  have hfit : K.Fits (ℓ.step σ hLR).toDomainSeq := fits_of_le rfl heMc hMc (by norm_num) hle _
  have hfit' : K.Fits D' := fits_of_le rfl heMc hMc (by norm_num) le_rfl _
  let Y : D'.Support K.eM₁ heM₁ K.R₂ := (cubeSupportSeqSupport C (l := 2) (heMc := heMc) (hj := hk)
    (c := q) (heM₁ := heM₁) K.R₂_pos hMc hM₂).ofΩOneSubset
      (DomainSeq.localisedSeq_Ω_subset_minimalSeq 1)
  have hΩD : (ℓ.step σ hLR).toDomainSeq.Ω (n + 2) = ∅ := (ℓ.step σ hLR).Ω_of_lt _ (by omega)
  have hΩD' : D'.Ω (n + 2) = ∅ := DomainSeq.localisedSeq_Ω_of_lt (by omega)
  have hYn : cubeSupport C (n + 1) hk q 2 ⊆ (ℓ.step σ hLR).toDomainSeq.Ω n :=
    hYΩ.trans Label.unionSites_enlarge_region_subset_step_Ω
  -- the distance `d ≥ ½ M₂ R_{n+1}`
  obtain ⟨d, hdhalf, hdist⟩ := C.exists_distGE_cubeSupport hk q (Nat.one_le_pow _ _ C.L_pos)
    (Nat.pow_le_pow_right C.L_pos hM₂) hR50
  have hexp := OldTestsArith.rate_half hδ.le hdhalf
  -- the points of `□'^∼` in `Ω_i` lie in the domain `Ω_i` of the localised sequence
  have hmem : ∀ z ∈ cubeSupport C (n + 1) hk q 1, ∀ i ≤ n + 1,
      z ∈ (ℓ.step σ hLR).toDomainSeq.Ω i → z ∈ D'.Ω i :=
    fun z hz i hi hzi ↦ by
      rw [hD', DomainSeq.localisedSeq_Ω_of_le hi]
      refine mem_inter.2 ⟨hzi, mem_minimalDomain_of_distGE (by have := hU.eMc_le_mT; omega)
        ((hdist z hz).mono ((minimalDepth_le_twenty_mul hM₁ i).trans ?_) Subset.rfl Subset.rfl)⟩
      exact Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right C.L_pos hi)
  -- the comparison
  refine (hcomp hfit' ((hem.trans (Nat.lt_pow_self hL).le).trans
    (Nat.le_mul_of_pos_left _ (by norm_num))) Y H.𝔱 (fits_cubeSeq rfl hMc)
    (fun j ↦ (DomainSeq.localisedSeq_Ω_subset_minimalSeq j).trans
      (minimalSeq_Ω_subset_cubeSeq_Ω hM₁ hM₂ hR le_rfl h23 j)) (cubeSeqSupport C K.R₂_pos hMc hM₂)
    h24 ((hVK'.isRegularData_cubeData hr _ ha' (isUnion_cubeSupport C (n + 1) hk q 4)
      (cubeSeq_Ω_succ C _ _ _ (n + 1) hk q)).mono (min_le_left _ _)) hfit
    (fun j ↦ DomainSeq.localisedSeq_Ω_subset j) W hYW (hVK.mono (min_le_left _ _)) hγ
    (hγa.trans (min_le_left _ _)) hβ (hβa.trans (min_le_left _ _)) hβ'
    (hβ'a.trans (min_le_left _ _))
    d.cast_nonneg (n := m) (fun j hj b hb hb₁ hb₂ ↦ ?_) (hx.trans h12) (fun z hz ↦ ?_) hpU').trans
      (mul_le_mul_of_nonneg_right (by gcongr) (by positivity))
  · -- the deviation of the averages
    have hbY := Scales.mem_bondsWithin.2 ⟨hb₁, hb₂⟩
    rw [Data.averages_apply_of_le hr _ hj, Data.averages_apply_of_le hr _ hj]
    rcases Nat.lt_or_ge n j with hnj | hjn
    · obtain rfl : j = n + 1 := le_antisymm (DomainSeq.le_of_mem_layerBonds hΩD' hb) hnj
      exact (htop b hbY).trans_le zero_le
    · exact hdev j hjn b hbY
  · -- the scales, and the bonds of the layers
    have hzY := hx hz
    refine ⟨(D'.toDomSeq.mem_iff _ _).1 (hmem z hzY m hmn (hxΩ hz)), fun j hj b hb hbY ↦ ?_⟩
    by_cases hbD : b ∈ (ℓ.step σ hLR).toDomainSeq.layerBonds j hj
    · left
      rw [Data.averages_apply_of_le hr _ hj, Data.averages_apply_of_le hr _ hj]
      rcases Nat.lt_or_ge n j with hnj | hjn
      · obtain rfl : j = n + 1 := le_antisymm (DomainSeq.le_of_mem_layerBonds hΩD' hb) hnj
        exact (htop b hbY).trans_le zero_le
      · obtain rfl | hjn := hjn.eq_or_lt
        · exact hlayer b hbY hbD
        · exact absurd ((ℓ.step σ hLR).toDomainSeq.Ω_anti (by omega : j + 1 ≤ n)
            (hYn (Scales.mem_bondsWithin.1 hbY).1))
            ((DomainSeq.mem_layerBonds _).1 hbD).2.1
    · right
      have hbS := (ℓ.step σ hLR).toDomainSeq.layerBonds_localisedSeq_sdiff_subset eMc K.M₁
        (cubeSupport C (n + 1) hk q 2)
        (heMc := heMc) (heMc_le := hle) (hR := le_rfl) (hp := hk) hM₁ hΩD j hj
        (mem_sdiff.2 ⟨hb, hbD⟩)
      refine (DomainSeq.IsDeep.of_distGE (Y := cubeSupport C (n + 1) hk q 2)
        (r := 20 * C.L ^ eMc * C.L ^ (n + 1)) (d := d) hΩD' (h12 hzY)
        (hmem z hzY n (by omega) (hYn (h12 hzY))) ((hdist z hzY).mono
          (le_of_eq (by simp only [Nat.succ_eq_add_one]; ring)) Subset.rfl Subset.rfl)).collarDistGE
          j hj b
          (DomainSeq.mem_collarBonds.2 ⟨hb, hbS⟩) b.2 (Sym2.mem_mk_left _ _)

end MinimiserConstants

end WilsonLoop

end CoreLean
