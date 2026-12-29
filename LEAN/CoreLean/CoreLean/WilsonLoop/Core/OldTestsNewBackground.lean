module

public import CoreLean.WilsonLoop.Core.OldTestsNewComparison

/-!
# `lem:old-tests`(ii): the bounds of the new minimal configuration

The last two paragraphs of the proof of Core `lem:old-tests`(ii) (`Continuum Limit
Drafts/BALABAN_CORE.tex`), "The plaquettes of `U_{n+1}`" and "The field `V^{(n)}`": the second and
third assertions of (ii).

## Main statements

* `MinimiserConstants.IsMinimalOrbit.exists_eventually_plaqDev_stepMinimiser_le_add`: the plaquettes
  of `U_{n+1}` near a cube of `𝗌_{n+1}` in `Ω_{n+1}` are at most
  `((1 + κ_s) ε_{n+1} + C ϑ_n)(a₀/a_m)²` in the domain `Ω_m` of the new sequence, `m ≤ n + 1`.
* `MinimiserConstants.IsMinimalOrbit.eventually_newBackgroundHolds_of_newDataRegular`:
  **`lem:old-tests`(ii), second and third assertions**, from the first one and the bound of the
  transports of (i).

## Implementation notes

* **The field `V^{(n)}`.**  The Core compares `V^{(n)} = M^n(U_{n+1})` with
  `V^{(n)}_{□'} = M^n(U')` by the bounds of `𝓗'` and of the gauge transformation `w` of
  `prop:comparison` (`lem:gauged-bound`, `prop:relative-average-order`(vi)).  Here the two are
  compared by their plaquettes, which are `O(ε_n)` near `□'` by the comparison, their transports and
  their common average `V_{n+1}`
  (`HistoryTests.exists_bondDeviation_fieldAverage_stepMinimiser_le`), so that neither `w` nor the
  form `𝓗'` is read, and the rule of the tests may be `ax` or `m`.

## References

* Core, `lem:old-tests`(ii) and its proof.
-/

@[expose] public section

open Filter (atTop eventually_ge_atTop)

open Finset

open scoped ENNReal Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

namespace WilsonLoop

open Cubes CubeGrid

variable {N : ℕ} {G : GaugeGroup N} [CompactSpace G.carrier] [NeZero N] {r : ℝ} {L : ℕ}
  {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput}

namespace MinimiserConstants

/-- **The plaquettes of `U_{n+1}` near a cube of `Ω_{n+1}`** (Core, the proof of
`lem:old-tests`(ii), "The plaquettes of `U_{n+1}`"): for numbers `Q` at which `prop:comparison`
holds at the block size and the width of `K` (`ComparisonConstants.ComparesAt`) there is a number
`C₃ ≥ 0` such that for every large block size `M_c = L^{eMc}`, at all small numbers `O` with a rate
at most that of `Q` at which the first assertion of (ii) and the second statement of (i) hold, for
the tests of every cube system with the numbers `K` and `M_c`, at every step under the hypotheses
of (ii) where the tests of the step pass, and for a cube `□'` of `𝗌_{n+1}` in `Ω_{n+1}`, a
plaquette `p` of `T^{(0)}` in `□'^∼` and in the domain `Ω_m` of the new sequence, `m ≤ n + 1`, has
`|U_{n+1}(∂p) - 1| ≤ ((1 + κ_s) ε_{n+1} + C₃ ϑ_n)(a₀/a_m)²`.

This is `exists_eventually_plaqDev_stepMinimiser_le` with `γ = (1 + κ_s) ε_{n+1}` by the test of
`□'`, `β = K₀ ϑ_n` (`exists_eventually_bondDeviation_le`) and `β' = K₂ ε̂`
(`exists_eventually_bondDeviation_fieldAverage_stepMinimiser_le`), where
`e^{-¼ δ₂ M₂ R_{n+1}} ε̂ ≤ C₁₂⁻¹ ϑ_n ≤ ϑ_n` by the hypothesis on `ε̂`. -/
theorem IsMinimalOrbit.exists_eventually_plaqDev_stepMinimiser_le_add [ConnectedSpace G.carrier]
    (hK : K.IsMinimalOrbit hr hG) {Q : ComparisonConstants}
    (hQ : Q.ComparesAt hG hr L K.eM₁ K.R₂) :
    ∃ C₃ ≥ (0 : ℝ), ∀ᶠ eMc : ℕ in atTop, ∀ᶠ O in OldTestsConstants.atSmallLE Q.δ₂,
      ∀ (C : CubeSystem) (H : HistoryTests C G), H.UsesMinimiserConstants K hr hG eMc →
        O.NewDataRegular H K.eM₁ K.R₂ → O.TransportsHold H →
        ∀ (n : ℕ) (hk : n < C.k) (ℓ : Label C n) (σ : ℓ.StepChoice hk)
          (hLR : 27 < 8 * C.L * C.R (n + 1)) (Vn : GField G (C.cellNum n)) (V : Data G C.toScales)
          (heM₁ : K.eM₁ ≤ C.mT + C.k)
          (W : (ℓ.step σ hLR).toDomainSeq.Support K.eM₁ heM₁ K.R₂) (ε : ℝ),
          H.OldTestsNumbers O n → H.StepTestsPass ℓ σ Vn → H.OldTestsRegular O ℓ σ hLR Vn V W ε →
          ∀ q ∈ (C.s (n + 1) hk).inner ((C.r (n + 1) hk).unionSites σ.region),
          ∀ ⦃m : ℕ⦄, m ≤ n + 1 → ∀ ⦃x : Site C.size⦄ ⦃μ ν : Fin 4⦄,
            plaqCorners x μ ν ⊆ cubeSupport C (n + 1) hk q 1 →
            plaqCorners x μ ν ⊆ (ℓ.step σ hLR).toDomainSeq.Ω m →
            (plaqDev (H.stepMinimiser ℓ σ hLR W.sites V Vn) (x, μ, ν) : ℝ) ≤
              ((1 + H.κs) * (H.ε (n + 1)).toReal + C₃ * (H.ϑ n).toReal) *
                (C.spacing 0 / C.spacing m) ^ 2 := by
  obtain ⟨Cc, hCc, a, ha, hcmp⟩ := hK.exists_eventually_plaqDev_stepMinimiser_le hQ
  set δ := Q.δ₂
  have hδ : 0 < δ := Q.δ₂_pos
  obtain ⟨K₀, hK₀, htop⟩ := hK.exists_eventually_bondDeviation_le
  obtain ⟨K₂, hK₂, hlow⟩ := hK.exists_eventually_bondDeviation_fieldAverage_stepMinimiser_le
  have hK₀0 : 0 ≤ K₀ := by linarith
  refine ⟨Cc * (K₀ + K₂), by positivity, ?_⟩
  filter_upwards [hK.eventually_testedCube, hcmp, hK.eventually_plaqSmallOn_stepAverage, htop, hlow]
    with eMc htc hcmp hplaq htop hlow
  rw [OldTestsConstants.eventually_atSmallLE_iff]
  filter_upwards [htc, hplaq, htop, hlow, OldTestsConstants.eventually_plaq_bounds_le (N := N)
      le_rfl ha, OldTestsConstants.eventually_mul_c₈_le (3 * (L : ℝ) ^ 2) ha,
    OldTestsConstants.eventually_mul_c₈_le K₀ ha, OldTestsConstants.eventually_mul_c₈_le K₂ ha,
    OldTestsConstants.eventually_mul_c₈_le 1 one_pos, OldTestsConstants.eventually_le_C₁₂ 1]
    with O htc hplaq htop hlow hsmall hε'a hK₀c hK₂c hc₈ hC₁₂ hδ₂ C H hU hdata htr n hk ℓ σ hLR Vn V
      heM₁ W ε hnum hT hreg q hq m hm x μ ν hx hxΩ
  have hP := hreg.toOldTestsParams
  have hq' : q ∈ (C.s (n + 1) hk).inner ((C.r (n + 1) hk).unionSites (enlarge ↑σ.region)) :=
    mem_inner.2 ((mem_inner.1 hq).trans (unionSites_mono (subset_enlarge _)))
  have hqT := htc C H hU n hk ℓ σ Vn hnum hT q (mem_inner.2 ((mem_inner.1 hq).trans
    (unionSites_mono (subset_enlargeIter _ _))))
  have hκ := hnum.κs_pos
  have hε := hP.pos hnum
  have hε₀ := hnum.toReal_ε_pos
  have hϑ₀ := ENNReal.toReal_nonneg (a := H.ϑ n)
  have hε₀' := ENNReal.toReal_nonneg (a := H.ε (n + 1))
  have hc₈0 := O.c₈_pos
  have hϑc : (H.ϑ n).toReal ≤ O.c₈ := by
    have h₁ := hnum.toReal_ϑ_le
    have h₂ := hnum.two_mul_toReal_ε_le
    nlinarith
  have hγ₀ : 0 ≤ (1 + H.κs) * (H.ε (n + 1)).toReal := by positivity
  have h2 : cubeSupport C (n + 1) hk q 2 ⊆ cubeSupport C (n + 1) hk q 3 :=
    cubeSupport_mono C (n + 1) hk q (by norm_num)
  refine (hcmp C H hU (hU.eMc_eq ▸ hnum.eMc_le_eM₂) W hnum.fifty_le_R hP.enlarge_subset
    ((hdata.isRegularData n hk ℓ σ hLR Vn V heM₁ W ε hnum hT.1 hreg).mono
      ((hU.L_eq ▸ hP.newDataConstant_le hnum).trans hε'a)) q hq
    ((hplaq C H hU n hk ℓ σ Vn hnum hT q hq').mono (hsmall hnum).1)
    (β := K₀ * (H.ϑ n).toReal) (β' := K₂ * ε) (γ := (1 + H.κs) * (H.ε (n + 1)).toReal)
    (by positivity) ((mul_le_mul_of_nonneg_left hϑc hK₀0).trans hK₀c) (by positivity)
    ((mul_le_mul_of_nonneg_left hP.le_c₈ hK₂).trans hK₂c) hγ₀
    (by have := (hsmall hnum).1; rw [mul_assoc] at this; linarith)
    (fun l hl b hb ↦ hlow C H hU hdata htr n hk ℓ σ hLR Vn V heM₁ W ε hnum hT hreg q hq hl b
      (Scales.bondsWithin_mono h2 hb))
    (fun b hb ↦ (ENNReal.le_ofReal_iff_toReal_le ENNReal.coe_ne_top (by positivity)).2
      (htop C H hU n hk ℓ σ Vn hnum hT q hq' b hb)) hm hx hxΩ
    ((hqT.plaqDev_stepCubeField_le x μ ν hx).trans
      (mul_le_mul_of_nonneg_left (C.antitone_spacing_div_sq hm) hγ₀))).trans
    (mul_le_mul_of_nonneg_right ?_ (by positivity))
  -- the tail `e^{-¼ δ M₂ R_{n+1}} ε̂ ≤ C₁₂ e^{-¼ δ₂ M₂ R_{n+1}} ε̂ ≤ ϑ_n`
  have htail : Real.exp (-(1 / 4) * δ * (C.M₂ * C.R (n + 1))) * ε ≤ (H.ϑ n).toReal :=
    (mul_le_mul_of_nonneg_right ((le_mul_of_one_le_right (Real.exp_pos _).le hC₁₂).trans
      (O.exp_mul_C₁₂_le_tailBound C (n + 1) hδ₂ le_rfl)) hε.le).trans
      ((ENNReal.ofReal_le_iff_le_toReal hnum.ϑ_ne_top).1 hP.tailBound_mul_le)
  have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left htail hK₂) hCc
  linarith

/-- **`lem:old-tests`(ii), second and third assertions, from the first one and the bound of the
transports** (Core): for a compact connected group `G` and numbers `K` at which `thm:minimiser`
holds, and numbers `Q` at which `prop:comparison` holds at the block size and the width of `K`, for
every large block size `M_c = L^{eMc}`, at all small numbers `O` (a small `c₈`, a large `C₁₂`) with
a rate at most that of `Q`, for the tests of every cube system with the numbers `K` and `M_c`, if
the first assertion of (ii) and the second statement of (i) hold at `O`, then where the tests of the
step pass and the data of the label are regular, the minimal configuration `U_{n+1}` of the new data
has `|U_{n+1}(∂p) - 1| ≤ 2 B₃ ε_{n+1} (a₀/a_{n+1})²` on `Ω_{n+1}`, and
`‖V_n(b) V^{(n)}(b)⁻¹ - 1‖ ≤ C₁₂ ε_n` on `𝖻(Ω_{n+1})` (`OldTestsConstants.NewBackgroundHolds`).

* *The plaquettes of `U_{n+1}`.*  A plaquette in `Ω_{n+1}` lies in `□'^∼` for the cube `□'` of
  `𝗌_{n+1}` of one of its corners, and
  `(a_{n+1}/a₀)² |U_{n+1}(∂p) - 1| ≤ (1 + κ_s) ε_{n+1} + C₃ ϑ_n ≤ 2 B₃ ε_{n+1}`
  (`exists_eventually_plaqDev_stepMinimiser_le_add`), as `ϑ_n ≤ c₈ ε_n ≤ 2 c₈ ε_{n+1}`, `B₃ ≥ 1`.
* *The field `V^{(n)}`.*  A bond `b ∈ 𝖻(Ω_{n+1})` has its ends in `□'^∼` for the cube `□'` of an end
  in `Ω_{n+1}`.  On `□'^∼ ⊆ Ω_n` the plaquettes of `U_{n+1}` and of `U'` are `O(ε_n)(a₀/a_n)²` and
  `O(ε_n)(a₀/a_{n+1})²`, so that `V^{(n)}(b)` is within `O(ε_n)` of `V^{(n)}_{□'}(b)`
  (`HistoryTests.exists_bondDeviation_fieldAverage_stepMinimiser_le`), and `V_n(b)` is within
  `K₀ ϑ_n` of it (`exists_eventually_bondDeviation_le`). -/
theorem IsMinimalOrbit.eventually_newBackgroundHolds_of_newDataRegular [ConnectedSpace G.carrier]
    (hK : K.IsMinimalOrbit hr hG) {Q : ComparisonConstants}
    (hQ : Q.ComparesAt hG hr L K.eM₁ K.R₂) :
    ∀ᶠ eMc : ℕ in atTop, ∀ᶠ O in OldTestsConstants.atSmallLE Q.δ₂,
      ∀ (C : CubeSystem) (H : HistoryTests C G), H.UsesMinimiserConstants K hr hG eMc →
          O.NewDataRegular H K.eM₁ K.R₂ → O.TransportsHold H →
            O.NewBackgroundHolds H K.eM₁ K.R₂ K.B₃ := by
  obtain ⟨C₃, hC₃, hplaqU⟩ := hK.exists_eventually_plaqDev_stepMinimiser_le_add hQ
  obtain ⟨K₀, hK₀, htop⟩ := hK.exists_eventually_bondDeviation_le
  obtain ⟨K₂, hK₂, c, hc, havg⟩ :=
    HistoryTests.exists_bondDeviation_fieldAverage_stepMinimiser_le K hr hG
  have hK₀0 : 0 ≤ K₀ := by linarith
  filter_upwards [hK.eventually_testedCube, hplaqU, hK.eventually_plaqSmallOn_stepAverage, htop,
    eventually_ge_atTop (K.eM₁ + K.R₂)] with eMc htc hplaqU hplaq htop he
  rw [OldTestsConstants.eventually_atSmallLE_iff]
  filter_upwards [htc, OldTestsConstants.eventually_atSmallLE_iff.1 hplaqU, hplaq, htop,
    OldTestsConstants.eventually_plaq_bounds_le (N := N) le_rfl K.a₁v_pos,
    OldTestsConstants.eventually_mul_c₈_le (3 * (L : ℝ) ^ 2) K.a₁v_pos,
    OldTestsConstants.eventually_mul_c₈_le (4 * C₃) one_pos,
    OldTestsConstants.eventually_mul_c₈_le 1 one_pos,
    OldTestsConstants.eventually_mul_c₈_le 3 hc,
    OldTestsConstants.eventually_le_C₁₂ (K₀ + 7 * K₂)]
    with O htc hplaqU hplaq htop hsmall hε'a hC₃c hc₈ hc₈c hC₁₂ hδ C H hU hdata htr
  -- the bounds of the numbers
  have key (n : ℕ) (hnum : H.OldTestsNumbers O n) :
      C₃ * (H.ϑ n).toReal ≤ 1 / 2 * (H.ε (n + 1)).toReal ∧
        C₃ * (H.ϑ n).toReal ≤ 1 / 4 * (H.ε n).toReal ∧ (H.ϑ n).toReal ≤ (H.ε n).toReal := by
    have h₁ := hnum.toReal_ϑ_le
    have h₂ := hnum.toReal_ε_pos
    have h₃ : (H.ε n).toReal ≤ 2 * (H.ε (n + 1)).toReal := by
      have h := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofNat_ne_top hnum.ε_succ_ne_top)
        hnum.ε_le_two_mul_succ
      rwa [ENNReal.toReal_mul, ENNReal.toReal_ofNat] at h
    have h₄ : C₃ * (H.ϑ n).toReal ≤ 1 / 4 * (H.ε n).toReal := by
      have := mul_le_mul_of_nonneg_left h₁ hC₃
      have := mul_le_mul_of_nonneg_right hC₃c h₂.le
      linarith
    exact ⟨by linarith, h₄, h₁.trans (mul_le_of_le_one_left h₂.le (by linarith))⟩
  refine ⟨?_, ?_⟩
  · -- the plaquettes of `U_{n+1}`
    intro n hk ℓ σ hLR Vn V heM₁ W ε hnum hT hreg x ν ρ hx
    have hB := K.one_le_B₃
    have hκ := hnum.κs_pos
    have hκ₄ := hnum.κs_le
    have hε₀ := ENNReal.toReal_nonneg (a := H.ε (n + 1))
    refine plaqDev_le_of_forall_mem_plaquettesIn (by positivity) (fun p hp ↦ ?_) hx
    obtain ⟨y, μ, ν⟩ := p
    obtain ⟨hlt, hpΩ⟩ := mem_plaquettesIn.1 hp
    have hy : y ∈ plaqCorners y μ ν := by simp [plaqCorners]
    have hyΩ : y ∈ (C.r (n + 1) hk).unionSites σ.region :=
      Label.step_Ω_succ σ hLR ▸ hpΩ hy
    have hsub := C.plaqCornerSites_subset_cubeSupport_cubeOf_of_le (hj := hk) (Nat.zero_le _)
      (p := (y.cast C.cellNum_zero.symm, μ, ν)) hlt.ne (z := y)
      (by rwa [C.plaqCornerSites_zero_cast (Nat.zero_le _)])
    rw [C.plaqCornerSites_zero_cast (Nat.zero_le _)] at hsub
    refine (hplaqU hδ C H hU hdata htr n hk ℓ σ hLR Vn V heM₁ W ε hnum hT hreg _
      (cubeOf_mem_inner_unionSites (C.s_side_dvd_r hk) hyΩ) le_rfl hsub hpΩ).trans
      (mul_le_mul_of_nonneg_right ?_ (by positivity))
    have := (key n hnum).1
    nlinarith
  · -- the field `V^{(n)}`
    intro n hk ℓ σ hLR Vn V heM₁ W ε hnum hT hreg b hb
    have hS := hK.minimiserSetting he hU (hU.eMc_eq ▸ hnum.eMc_le_eM₂)
    have hP := hreg.toOldTestsParams
    have hκ := hnum.κs_pos
    have hκ₄ := hnum.κs_le
    have hε₀ := hnum.toReal_ε_pos
    have hε₀' := ENNReal.toReal_nonneg (a := H.ε (n + 1))
    have hϑ₀ := ENNReal.toReal_nonneg (a := H.ϑ n)
    have hR : 20 ≤ C.R (n + 1) := by have := hnum.fifty_le_R; omega
    -- the cube of an end of the bond in `Ω_{n+1}`
    obtain ⟨q, hq, hbq⟩ := C.exists_mem_inner_bondsWithin_cubeSupport hk hb
    have hq' : q ∈ (C.s (n + 1) hk).inner ((C.r (n + 1) hk).unionSites (enlarge ↑σ.region)) :=
      mem_inner.2 ((mem_inner.1 hq).trans (unionSites_mono (subset_enlarge _)))
    have hqT := htc C H hU n hk ℓ σ Vn hnum hT q (mem_inner.2 ((mem_inner.1 hq).trans
      (unionSites_mono (subset_enlargeIter _ _))))
    have hYΩ : cubeSupport C (n + 1) hk q 1 ⊆ (C.r (n + 1) hk).unionSites (enlarge ↑σ.region) :=
      (cubeSupport_mono C (n + 1) hk q (by norm_num)).trans
        (cubeSupport_four_subset_unionSites_enlarge hq)
    have hYu := isUnion_cubeSupport C (n + 1) hk q 1
    -- the constants `α = (1 + κ_s) ε_{n+1} + C₃ ϑ_n` and `α' = (1 + κ_s) ε_{n+1}`
    obtain ⟨-, hC₃ϑ, hϑε⟩ := key n hnum
    have hα' : (1 + H.κs) * (H.ε (n + 1)).toReal ≤ 5 / 2 * (H.ε n).toReal := by
      have := hnum.toReal_ε_succ_le
      nlinarith
    have hεc := hnum.two_mul_toReal_ε_le
    have hV := havg hS (.inr hP.usesMeanTransports) W hP.enlarge_subset
      (hU.a₁v_eq ▸ (hU.L_eq ▸ hP.newDataConstant_le hnum).trans hε'a)
      (hdata.isRegularData n hk ℓ σ hLR Vn V heM₁ W ε hnum hT.1 hreg) (q := q)
      (β := 2 * (1 + H.κs) * (H.ε (n + 1)).toReal) hR (by positivity)
      (hU.a₁v_eq ▸ (hsmall hnum).1) (hplaq C H hU n hk ℓ σ Vn hnum hT q hq') hYu
      (cubeSupport_mono C (n + 1) hk q (by norm_num)) hYΩ
      (α := (1 + H.κs) * (H.ε (n + 1)).toReal + C₃ * (H.ϑ n).toReal)
      (α' := (1 + H.κs) * (H.ε (n + 1)).toReal) (τ := (H.ε n).toReal) (by positivity)
      (by linarith) (by positivity) (by linarith) hε₀.le
      (fun x ν ρ hx ↦ hplaqU hδ C H hU hdata htr n hk ℓ σ hLR Vn V heM₁ W ε hnum hT hreg q hq
        n.le_succ hx (hx.trans (hYΩ.trans Label.unionSites_enlarge_region_subset_step_Ω)))
      hqT.plaqDev_stepCubeField_le (fun z hz ↦ ?_) le_rfl b hbq
    · rw [← H.stepEvaluationField_eq, ← H.stepReferenceField_eq_fieldAverage,
        bondDeviation_comm] at hV
      refine (bondDeviation_le_add _ (H.stepReferenceField n hk q Vn) _ _).trans
        ((add_le_add ((ENNReal.le_ofReal_iff_toReal_le ENNReal.coe_ne_top (by positivity)).2
          (htop C H hU n hk ℓ σ Vn hnum hT q hq' b (Scales.bondsWithin_mono
            (cubeSupport_mono C (n + 1) hk q (by norm_num)) hbq))) hV).trans ?_)
      rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_toReal
        hnum.ε_ne_top, ← ENNReal.ofReal_mul O.C₁₂_nonneg, ENNReal.toReal_ofReal hε₀.le]
      refine ENNReal.ofReal_le_ofReal (le_trans ?_ (mul_le_mul_of_nonneg_right hC₁₂ hε₀.le))
      have h₁ := mul_le_mul_of_nonneg_left hϑε hK₀0
      have h₂ : K₂ * ((H.ε n).toReal + ((1 + H.κs) * (H.ε (n + 1)).toReal +
          C₃ * (H.ϑ n).toReal) + (1 + H.κs) * (H.ε (n + 1)).toReal) ≤
          K₂ * (7 * (H.ε n).toReal) := mul_le_mul_of_nonneg_left (by linarith) hK₂
      linarith
    · have hz' : (C.cells (n + 1) hk).centre (parent (C.cells n hk.le) (C.cells (n + 1) hk) z) ∈
          cubeSupport C (n + 1) hk q 1 := hYu _ hz (mem_sites.2 ((cubeOf_centre _).trans
        (cubeOf_centre_eq_parent (C.cells_side_dvd_cells hk.le hk n.le_succ) z).symm))
      have hlt := htr.transport_lt n hk ℓ σ Vn hnum hT z (hYΩ hz')
      have := ENNReal.toReal_mono hnum.ε_ne_top hlt.le
      rwa [ENNReal.coe_toReal, coe_nnNorm] at this

end MinimiserConstants

end WilsonLoop

end CoreLean
