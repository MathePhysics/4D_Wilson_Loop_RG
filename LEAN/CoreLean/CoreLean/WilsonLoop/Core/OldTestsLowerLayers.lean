module

public import CoreLean.WilsonLoop.Core.OldTestsSmallData
public import CoreLean.WilsonLoop.Core.AxialAveragesCompare
public import CoreLean.WilsonLoop.Core.OldTestsNeighbourhood
public import CoreLean.WilsonLoop.Core.SpacingRatio

/-!
# `lem:old-tests`(i): the averages of the two configurations on the lower layers

The paragraph "The lower layers" of the proof of the first statement of Core `lem:old-tests`(i)
(`Continuum Limit Drafts/BALABAN_CORE.tex`, `eq:old-tests-boundary`). Let `□` be a cube of `𝗌_n` in
`Ω^∼_{n+1}`, `□'` the cube of `𝗌_{n+1}` which contains it, a tested cube, and `Y = □^{∼2}`. The two
configurations `U = U_{n,□}(V_n)` and `U' = U_{n+1,□'}(V_{n+1})` are in the axial gauges of their
sequences, whose top domains contain `Y`, so that the transports along the chains of the points of
`Y` are trivial below the order `n` for both. By `cor:axial-straight` the averages of an order
`l ≤ n` of the two fields at a bond in `Y` are close to those of the straight extensions of `V_n`
and `V^{(n)}_{□'}`, which deviate by at most `K₀ ϑ_n` at the bonds in `□'^{∼2} ⊇ Y`
(`Core/OldTestsNeighbourhood.lean`).

## Main statements

* `CoreLean.WilsonLoop.HistoryTests.MinimiserSetting.chainStep_cubeField_eq_one`,
  `.plaqDev_cubeField_le`, `.fieldAverage_cubeField_eq`: where the plaquettes of `V_j` in `□^{∼4}`
  are small, the transports of `U_{j,□}(V_j)` along the chains of the points of `□^{∼3}` are trivial
  below the order `j`, its plaquettes in `□^{∼3}` are at most `B₃ ε (a₀/a_j)²`, and
  `M^j(U_{j,□}(V_j)) = V_j` there.
* `MinimiserConstants.IsMinimalOrbit.exists_eventually_bondDeviation_fieldAverage_le`:
  `eq:old-tests-boundary`, `‖M^l(U)(b) M^l(U')(b)⁻¹ - 1‖ ≤ K₁ (ε_n + ϑ_n)` for `l ≤ n` and the bonds
  `b` of `T^{(l)}` in `□^{∼2}`.

## Implementation notes

* **All bonds in `Y`.** The Core states `eq:old-tests-boundary` for the bonds of the layers of the
  determining set of `Y`; here it is stated for all bonds of `T^{(l)}` in `Y`, `l ≤ n`. The Core
  bounds the central bonds `c'` near the complement of `Y` by a plaquette; here they have the bound
  of the top layer (`HistoryTests.TestedCube.exists_bondDeviation_le_of_mem`).
* **The constant.**  The Core has `K₁ B₃ (ε_n + ϑ_n)`; here `K₁` contains `B₃`, a number of `K`.
* **The transport rule** of the tests is `ax` or `m` (`HistoryTests.UsesAxialOrMeanTransports`),
  the rules of `cor:axial-straight`.

## References

* Core, `lem:old-tests` and its proof of (i); `cor:axial-straight`, `def:axial-gauge`,
  `def:cube-minimiser`(ii).
-/

@[expose] public section

open Filter (atTop eventually_ge_atTop)

open Finset

open scoped ENNReal

noncomputable section

namespace CoreLean

namespace WilsonLoop

open Blocks Cubes CubeGrid

variable {N : ℕ} {G : GaugeGroup N} [CompactSpace G.carrier]

/-! ### The minimal configuration of a cube -/

namespace HistoryTests

variable {C : CubeSystem}

namespace MinimiserSetting

variable [NeZero N] {r : ℝ} {L : ℕ} {K : MinimiserConstants G r L} {hr : G.IsLogRadius r}
  {hG : G.LieInput} {eMc : ℕ} {H : HistoryTests C G} (hS : H.MinimiserSetting K hr hG eMc)
  {j : ℕ} {hj : j ≤ C.k} {c : (C.s j hj).Idx} {V : GField G (C.cellNum j)} {ε : ℝ}

include hS

/-- **The minimal configuration of a cube is defined where the plaquettes of `V_j` are small**
(Core, the proof of `lem:old-tests`(i), "The cubes"): if the plaquettes of `V_j` in `□^{∼4}` are at
most `ε`, `0 ≤ ε ≤ a^v_1`, the data of the cube are regular, so that the minimiser in the axial
gauge is defined (`isAxialMinimiserDefined_of_isRegularData`). -/
theorem isAxialMinimiserDefined_of_plaqSmallOn (𝔱 : TransportRule G C.toScales) (hε : 0 ≤ ε)
    (hε₁ : ε ≤ H.cubeTest.a₁v) (hV : C.PlaqSmallOn j hj (cubeSupport C j hj c 4) ε V) :
    IsAxialMinimiserDefined H.cubeTest.hr
      (cubeSeq C H.cubeTest.eMc H.cubeTest.M₁ H.cubeTest.heMc j hj c) (cubeSupport C j hj c 4)
      H.cubeTest.hG 𝔱 H.cubeTest.a₀v H.cubeTest.a₁v (cubeData C H.cubeTest.hr j hj V) :=
  hS.isAxialMinimiserDefined_of_isRegularData 𝔱
    ((H.isRegularData_cubeData_of_plaqSmallOn hε hV).mono hε₁)

/-- **The transports of the minimal configuration of a cube along the chains of the points of
`□^{∼3}` are trivial below the order `j`** (Core, the proof of `lem:old-tests`(i), "The lower
layers"), where the plaquettes of `V_j` in `□^{∼4}` are at most `ε ≤ a^v_1`: the configuration is in
the axial gauge of its sequence, whose top domain contains `□^{∼3}`. -/
theorem chainStep_cubeField_eq_one (hR : 20 ≤ C.R j) (hε : 0 ≤ ε) (hε₁ : ε ≤ H.cubeTest.a₁v)
    (hV : C.PlaqSmallOn j hj (cubeSupport C j hj c 4) ε V) {x : Site C.size}
    (hx : x ∈ cubeSupport C j hj c 3) {m : ℕ} (hm : m < j) :
    H.𝔱.chainStep H.cubeTest.hr (H.cubeField j hj c V) m x = 1 := by
  set D := cubeSeq C H.cubeTest.eMc H.cubeTest.M₁ H.cubeTest.heMc j hj c
  have hdef := hS.isAxialMinimiserDefined_of_plaqSmallOn H.𝔱 hε hε₁ hV
  exact (axialMinimiser_spec hdef.1 hdef.2).2 x m (hm.trans_le ((D.toDomSeq.mem_iff x j).1
    (D.mem_toDomSeq_Ω.2
      (cubeSupport_subset_cubeSeq_Ω C hS.M₁_le (hS.eMc_eq ▸ hS.eMc_le_eM₂) (l := 3)
        (by simpa using hR) hx))))

/-- **The plaquettes of the minimal configuration of a cube in `□^{∼3}`** are at most
`B₃ ε (a₀/a_j)²`, where the plaquettes of `V_j` in `□^{∼4}` are at most `ε ≤ a^v_1`
(`eq:old-tests-regular`). -/
theorem plaqDev_cubeField_le (hR : 20 ≤ C.R j) (hε : 0 ≤ ε) (hε₁ : ε ≤ H.cubeTest.a₁v)
    (hV : C.PlaqSmallOn j hj (cubeSupport C j hj c 4) ε V) {x : Site C.size} {ν ρ : Fin 4}
    (hx : plaqCorners x ν ρ ⊆ cubeSupport C j hj c 3) :
    (plaqDev (H.cubeField j hj c V) (x, ν, ρ) : ℝ) ≤
      K.B₃ * ε * (C.spacing 0 / C.spacing j) ^ 2 :=
  plaqDev_extend_le_of_mem_regularFields _ H.cubeTest.hG (mul_nonneg K.B₃_nonneg hε)
    (hS.axialMinimiser_mem_regularFields_of_plaqSmallOn H.𝔱 hε hε₁ hV) _ hj
    (hx.trans (cubeSupport_subset_inter_cubeSeq_Ω C hS.M₁_le (hS.eMc_eq ▸ hS.eMc_le_eM₂) (l := 3)
      (by simpa using hR)))

/-- **`M^j(U_{j,□}(V_j)) = V_j` on the bonds of `T^{(j)}` in `□^{∼3}`**, where the plaquettes of
`V_j` in `□^{∼4}` are at most `ε ≤ a^v_1` (`fieldAverage_extend_eq_of_mem_cubeConstraintSet_of_le`).
-/
theorem fieldAverage_cubeField_eq (hR : 20 ≤ C.R j) (hε : 0 ≤ ε) (hε₁ : ε ≤ H.cubeTest.a₁v)
    (hV : C.PlaqSmallOn j hj (cubeSupport C j hj c 4) ε V) {b : Fin 4 × Site (C.cellNum j)}
    (hb : b ∈ C.bondsWithin j hj (cubeSupport C j hj c 3)) :
    fieldAverage C.toScales H.cubeTest.hr j hj (H.cubeField j hj c V) b.1 b.2 = V b.1 b.2 := by
  have hdef := hS.isAxialMinimiserDefined_of_plaqSmallOn H.𝔱 hε hε₁ hV
  exact fieldAverage_extend_eq_of_mem_cubeConstraintSet_of_le hS.M₁_le
    (hS.eMc_eq ▸ hS.eMc_le_eM₂) (l := 3) (by simpa using hR)
    (axialMinimiser_spec hdef.1 hdef.2).1.1 _ hb

end MinimiserSetting

end HistoryTests

/-! ### The lower layers -/

/-- **The averages of the two configurations on the lower layers** (Core, the proof of
`lem:old-tests`(i), `eq:old-tests-boundary`): there is a number `K₁ ≥ 0` such that for every large
block size `M_c = L^{eMc}`, at all small numbers `O`, for the tests of every cube system with the
numbers `K` and `M_c` and one of the Core's transport rules, where the tests of the step pass, and
for a cube `□` of `𝗌_n` in `Ω^∼_{n+1}` and the cube `□'` of `𝗌_{n+1}` which contains it,
`‖M^l(U)(b) M^l(U')(b)⁻¹ - 1‖ ≤ K₁ (ε_n + ϑ_n)` for `l ≤ n` and the bonds `b` of `T^{(l)}` with
both ends in `□^{∼2}`, with `U = U_{n,□}(V_n)` and `U' = U_{n+1,□'}(V_{n+1})`. -/
theorem MinimiserConstants.IsMinimalOrbit.exists_eventually_bondDeviation_fieldAverage_le
    [NeZero N] {r : ℝ} {L : ℕ} {K : MinimiserConstants G r L} {hr : G.IsLogRadius r}
    {hG : G.LieInput} (hK : K.IsMinimalOrbit hr hG) :
    ∃ K₁ ≥ (0 : ℝ), ∀ᶠ eMc : ℕ in atTop, ∀ᶠ O in OldTestsConstants.atSmall,
      ∀ (C : CubeSystem) (H : HistoryTests C G), H.UsesMinimiserConstants K hr hG eMc →
        H.UsesAxialOrMeanTransports →
        ∀ (n : ℕ) (hk : n < C.k) (ℓ : Label C n) (σ : ℓ.StepChoice hk)
          (Vn : GField G (C.cellNum n)), H.OldTestsNumbers O n → H.StepTestsPass ℓ σ Vn →
          ∀ c ∈ (C.s n hk.le).inner ((C.r (n + 1) hk).unionSites (enlarge ↑σ.region)),
            ∀ ⦃i : ℕ⦄ (hin : i ≤ n),
              ∀ b ∈ C.bondsWithin i (hin.trans hk.le) (cubeSupport C n hk.le c 2),
              bondDeviation
                  (fieldAverage C.toScales H.cubeTest.hr i (hin.trans hk.le)
                    (H.cubeField n hk.le c Vn))
                  (fieldAverage C.toScales H.cubeTest.hr i (hin.trans hk.le)
                    (H.stepCubeField n hk (CubeGrid.parent (C.s n hk.le) (C.s (n + 1) hk) c) Vn))
                  b ≤
                ENNReal.ofReal (K₁ * ((H.ε n).toReal + (H.ϑ n).toReal)) := by
  obtain ⟨Cs, hCs, cs, hcs, hax⟩ :=
    WilsonLoop.exists_bondDeviation_fieldAverage_le_of_chainStep_eq_one hr hG
  obtain ⟨K₀, hK₀, hplaq⟩ := hK.exists_eventually_plaqSmallOn
  obtain ⟨K₀', hK₀', htop⟩ := hK.exists_eventually_bondDeviation_le
  have hB : 0 < K.B₃ := zero_lt_one.trans_le K.one_le_B₃
  have hK₀0 : 0 ≤ K₀ := by linarith
  refine ⟨Cs * (K.B₃ * (19 + K₀)) + K₀', by positivity, ?_⟩
  filter_upwards [hplaq, htop, hK.eventually_plaqSmallOn_stepAverage,
    eventually_ge_atTop (K.eM₁ + K.R₂)] with eMc hplaq htop hplaq' he
  filter_upwards [hplaq, htop, hplaq', OldTestsConstants.eventually_plaq_bounds_le (N := N) hK₀0
    (lt_min K.a₁v_pos (div_pos hcs hB))] with O hplaq htop hplaq' hsmall C H hU h𝔱 n hk ℓ σ Vn hnum
    hT c hc i hin b hb
  have hS := hK.minimiserSetting he hU (hU.eMc_eq ▸ hnum.eMc_le_eM₂)
  have hq := parent_mem_inner_unionSites (CubeSystem.s_side_dvd_s_of_le n.le_succ hk)
    (C.s_side_dvd_r hk) hc
  -- the rule of the tests is one of the Core's, at the radius `r = r_G` of the tests
  obtain ⟨t, ht⟩ := hU.exists_ofRetained_eq h𝔱
  obtain rfl := hU.r_eq
  set q := CubeGrid.parent (C.s n hk.le) (C.s (n + 1) hk) c with hqdef
  have hκ := hnum.κs_pos
  have hκ₄ := hnum.κs_le
  have hε₀ := ENNReal.toReal_nonneg (a := H.ε n)
  have hϑ₀ := ENNReal.toReal_nonneg (a := H.ϑ n)
  have hε₀' := ENNReal.toReal_nonneg (a := H.ε (n + 1))
  have hR' : 20 ≤ C.R (n + 1) := by have := hnum.fifty_le_R; omega
  have hR : 20 ≤ C.R n := hR'.trans (Nat.pow_le_pow_right C.L_pos (C.eR_succ_le n hk))
  have hL : (1 : ℝ) ≤ (C.L : ℝ) ^ 2 := one_le_pow₀ (by exact_mod_cast C.L_pos)
  -- the constants `α_d` of `V_n` and `β = 2 (1 + κ_s) ε_{n+1}` of `V_{n+1}`
  set β := 2 * (1 + H.κs) * (H.ε (n + 1)).toReal with hβ
  set α := β / (C.L : ℝ) ^ 2 + (9 + K₀) * (H.ϑ n).toReal with hα
  have hβ₀ : 0 ≤ β := by positivity
  have hα₀ : 0 ≤ α := by positivity
  obtain ⟨hβs, hαs⟩ := hsmall hnum
  have hβa : β ≤ H.cubeTest.a₁v := hU.a₁v_eq ▸ hβs.trans (min_le_left _ _)
  have hαa : α ≤ H.cubeTest.a₁v := hU.a₁v_eq ▸ hαs.trans (min_le_left _ _)
  have hβc : K.B₃ * β ≤ cs := (le_div_iff₀' hB).1 (hβs.trans (min_le_right _ _))
  have hαc : K.B₃ * α ≤ cs := (le_div_iff₀' hB).1 (hαs.trans (min_le_right _ _))
  have hβε : β ≤ 5 * (H.ε n).toReal := by
    have h := hnum.toReal_ε_succ_le
    nlinarith
  -- the plaquettes of the two fields, and the inclusions of the sets
  have hV : C.PlaqSmallOn n hk.le (cubeSupport C n hk.le c 4) α Vn :=
    (hplaq C H hU n hk ℓ σ Vn hnum hT q hq).mono_set
      (CubeSystem.cubeSupport_subset_cubeSupport_parent n.le_succ hk c 4)
  have hV' := hplaq' C H hU n hk ℓ σ Vn hnum hT q hq
  have h23 : cubeSupport C n hk.le c 2 ⊆ cubeSupport C n hk.le c 3 :=
    cubeSupport_mono C n hk.le c (by norm_num)
  have hsub : cubeSupport C n hk.le c 2 ⊆ cubeSupport C (n + 1) hk q 2 :=
    CubeSystem.cubeSupport_subset_cubeSupport_parent n.le_succ hk c 2
  have hsub3 : cubeSupport C n hk.le c 2 ⊆ cubeSupport C (n + 1) hk q 3 :=
    hsub.trans (cubeSupport_mono C (n + 1) hk q (by norm_num))
  have key := hax t hk.le
    (isUnion_cubeSupport C n hk.le c 2) (H.cubeField n hk.le c Vn) (H.stepCubeField n hk q Vn)
    (mul_nonneg hB.le hα₀) hαc (mul_nonneg hB.le hβ₀) hβc
    (fun x ν ρ hx ↦ hS.plaqDev_cubeField_le hR hα₀ hαa hV (hx.trans h23))
    (fun x ν ρ hx ↦ (hS.plaqDev_cubeField_le hR' hβ₀ hβa hV' (hx.trans hsub3)).trans
      (mul_le_mul_of_nonneg_left (C.antitone_spacing_div_sq n.le_succ) (mul_nonneg hB.le hβ₀)))
    (fun x hx m hm ↦ ht ▸ hS.chainStep_cubeField_eq_one hR hα₀ hαa hV (h23 hx) hm)
    (fun x hx m hm ↦ ht ▸ hS.chainStep_cubeField_eq_one hR' hβ₀ hβa hV' (hsub3 hx)
      (hm.trans n.lt_succ_self))
    (d := ENNReal.ofReal (K₀' * (H.ϑ n).toReal)) (fun e he ↦ ?_) hin b
    (Scales.mem_bondsWithin.1 hb).1 (Scales.mem_bondsWithin.1 hb).2
  · refine key.trans ?_
    rw [← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hα' : α ≤ 5 * (H.ε n).toReal + (9 + K₀) * (H.ϑ n).toReal :=
      add_le_add_left ((div_le_self hβ₀ hL).trans hβε) _
    have hsum : α + β ≤ (19 + K₀) * ((H.ε n).toReal + (H.ϑ n).toReal) := by nlinarith
    have h := mul_le_mul_of_nonneg_left hsum (mul_nonneg (zero_le_one.trans hCs) hB.le)
    nlinarith [mul_nonneg (zero_le_three.trans hK₀') hε₀]
  · -- the top layer
    replace he : e ∈ C.bondsWithin n hk.le (cubeSupport C n hk.le c 2) :=
      Scales.mem_bondsWithin.2 ((mem_bondsIn.1 he).imp mem_pointsIn.1 mem_pointsIn.1)
    have h := htop C H hU n hk ℓ σ Vn hnum hT q hq e (Scales.bondsWithin_mono hsub he)
    rw [bondDeviation_congr (hS.fieldAverage_cubeField_eq hR hα₀ hαa hV
        (Scales.bondsWithin_mono h23 he)) rfl,
      ← H.stepReferenceField_eq_fieldAverage]
    exact (ENNReal.le_ofReal_iff_toReal_le ENNReal.coe_ne_top (by positivity)).2 h

end WilsonLoop

end CoreLean
