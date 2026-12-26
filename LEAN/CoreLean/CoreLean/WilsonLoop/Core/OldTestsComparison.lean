module

public import CoreLean.WilsonLoop.Core.AxialMinimiserPlaquettes
public import CoreLean.WilsonLoop.Core.CubeSystemSides
public import CoreLean.WilsonLoop.Core.MeanChainsRegular
public import CoreLean.WilsonLoop.Core.MinimalSequenceCollar
public import CoreLean.WilsonLoop.Core.OldTestsLowerLayers
public import CoreLean.WilsonLoop.Core.TestsAtMinimiserConstants

/-!
# `lem:old-tests`(i): the comparison of the two configurations, and the plaquettes

The last two paragraphs of the Core's proof (`Continuum Limit Drafts/BALABAN_CORE.tex`) of
`f_□(V_n) ≤ ε_n` for the scales `n ≥ 1` (`lem:old-tests`(i)).  Let `□` be a cube of `𝗌_n` in
`Ω^∼_{n+1}`, `□'` the cube of `𝗌_{n+1}` which contains it, `U = U_{n,□}(V_n)` and
`U' = U_{n+1,□'}(V_{n+1})` the minimal configurations of the two cubes, `Y = □^{∼2}`.  The
restrictions of `U` and `U'` to `Y` are minimal configurations of the minimal sequence of `Y` for
their averages; these averages differ by `O(ϑ_n)` on the top layer of the sequence and by
`O(ε_n + ϑ_n)` on the lower layers, whose bonds have a weighted distance `≥ ½ M₂ R_n` from `□^∼`.
So `U` is on `□^∼` a gauge transform of a small move of `U'`, whose plaquettes are at most
`(1 + κ_s) ε_{n+1} L⁻² (a₀/a_n)²` by the test of `□'`.

## Main statements

* `CoreLean.WilsonLoop.CubeSystem.exists_distGE_cubeSupport`: `□^∼` is at the distance
  `(d + 20 M_c + 2) a_n`, `d ≥ ½ M₂ R_n`, from the complement of `□^{∼2}`.
* `CoreLean.WilsonLoop.MinimiserConstants.IsMinimalOrbit.exists_eventually_plaqDev_cubeField_le`:
  the plaquettes in `□^∼` of the minimal configuration of a cube `□`, from those of the minimal
  configuration of a cube `□'` with `□^{∼2} ⊆ □'^{∼3}`, for any fields `V`, `V'` with small
  plaquettes.
* `CoreLean.WilsonLoop.MinimiserConstants.IsMinimalOrbit.eventually_plaquetteTest_le_of_ne_zero`:
  **`lem:old-tests`(i), first statement, for `n ≥ 1`.**

## References

* Core, `lem:old-tests` and its proof of (i), "The comparison" and "The plaquettes";
  `prop:comparison`, `eq:comparison`, `cor:moved-plaquette`, `def:minimal-sequence`, `def:distance`.
-/

@[expose] public section

open Filter (atTop eventually_ge_atTop)

open Finset

open scoped ENNReal Topology

noncomputable section

namespace CoreLean

namespace WilsonLoop

open Blocks Cubes CubeGrid

variable {N : ℕ}

/-! ### The distance from `□^∼` to the complement of `□^{∼2}` -/

namespace CubeSystem

/-- **The distance from `□^∼` to the complement of `□^{∼2}`** (Core, the proof of `lem:old-tests`,
"The comparison"): for a cube `□` of `𝗌_n`, `R_n ≥ 50` and `1 ≤ M_c ≤ M₂`, there is a number
`d ≥ ½ M₂ R_n` such that the points of `□^∼` are at the `ℓ^∞`-distance `(d + 20 M_c + 2) a_n` from
the complement of `□^{∼2}`: the Core's `d = M₂ R_n - 20 M_c - 2` (upstream's
`OldTestsArith.distance_half`), as the two are `M₂ R_n a_n` apart. -/
theorem exists_distGE_cubeSupport (C : CubeSystem) {n : ℕ} (hn : n ≤ C.k) (c : (C.s n hn).Idx)
    {Mc : ℕ} (hMc : 1 ≤ Mc) (hM : Mc ≤ C.M₂) (hR : 50 ≤ C.R n) :
    ∃ d : ℕ, 1 / 2 * ((C.M₂ : ℝ) * C.R n) ≤ d ∧ ∀ z ∈ cubeSupport C n hn c 1,
      DistGE ((d + 20 * Mc + 2) * C.L ^ n) (cubeSupport C n hn c 2)ᶜ {z} := by
  have hMR : 22 * Mc ≤ C.M₂ * C.R n := by nlinarith
  obtain ⟨d, hd⟩ : ∃ d, d + 20 * Mc + 2 = C.M₂ * C.R n := ⟨C.M₂ * C.R n - (20 * Mc + 2), by omega⟩
  refine ⟨d, OldTestsArith.distance_half (Mc := (Mc : ℝ)) (by exact_mod_cast hMc)
    (by exact_mod_cast hM) (by exact_mod_cast hR) ?_, fun z hz ↦ ?_⟩
  · have : (d : ℝ) + 20 * Mc + 2 = C.M₂ * C.R n := by exact_mod_cast hd
    linarith
  · have h := (C.m n hn).distGE_unionSites_enlargeIter
      (CubeGrid.refine (C.m n hn) (C.s n hn) {c}) 1 1
    rw [hd, ← C.m_side hn]
    exact h.symm.mono (one_mul _).ge Subset.rfl (singleton_subset_iff.2 hz)

end CubeSystem

/-! ### The comparison of the minimal configurations of two cubes -/

namespace MinimiserConstants

variable {G : GaugeGroup N} [CompactSpace G.carrier] [NeZero N] {r : ℝ} {L : ℕ}
  {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput}

/-- **The plaquettes of the minimal configurations of two cubes** (Core, the proof of
`lem:old-tests`(i), "The comparison" and "The plaquettes", for any two cubes and any fields): for
numbers `Q` at which `prop:comparison` holds at the block size and the width of `K`
(`ComparisonConstants.ComparesAt`) there are numbers `C_c ≥ 0` and `a > 0` such that for every
large block size `M_c = L^{eMc} ≤ M₂` the following holds for the tests of every cube system with
the numbers `K` and `M_c`.  Let `□`, `□'` be cubes of `𝗌_n`, `𝗌_i`, `n ≤ i`, with
`□^{∼2} ⊆ □'^{∼3}` and `R_n, R_i ≥ 50`; let `V`, `V'` be gauge fields of `T^{(n)}`, `T^{(i)}` whose
plaquettes in `□^{∼4}`, in `□'^{∼4}` are at most `a`, and `U`, `U'` the minimal configurations of
the cubes at `V`, `V'` in the axial gauge.  If

* `‖M^l(U)(b) M^l(U')(b)⁻¹ - 1‖ ≤ β' ≤ a` for `l ≤ n` and the bonds `b` of `T^{(l)}` in `□^{∼2}`,
* `‖M^n(U)(b) M^n(U')(b)⁻¹ - 1‖ ≤ β ≤ a` for the bonds of `T^{(n)}` in `□^{∼2}`,
* `|U'(∂p) - 1| ≤ γ (a₀/a_n)²`, `γ ≤ a`, for a plaquette `p` of `T^{(0)}` in `□^∼`,

then `|U(∂p) - 1| ≤ (γ + C_c (β + e^{-¼ δ₂ M₂ R_n} β'))(a₀/a_n)²`, with the rate `δ₂` of `Q`. -/
theorem IsMinimalOrbit.exists_eventually_plaqDev_cubeField_le (hK : K.IsMinimalOrbit hr hG)
    {Q : ComparisonConstants} (hQ : Q.ComparesAt hG hr L K.eM₁ K.R₂) :
    ∃ Cc ≥ (0 : ℝ), ∃ a > (0 : ℝ), ∀ᶠ eMc : ℕ in atTop,
      ∀ (C : CubeSystem) (H : HistoryTests C G), H.UsesMinimiserConstants K hr hG eMc →
        eMc ≤ C.eM₂ →
      ∀ ⦃n i : ℕ⦄ (hn : n ≤ C.k) (hi : i ≤ C.k), n ≤ i → 50 ≤ C.R n → 50 ≤ C.R i →
      ∀ ⦃c : (C.s n hn).Idx⦄ ⦃c' : (C.s i hi).Idx⦄,
        cubeSupport C n hn c 2 ⊆ cubeSupport C i hi c' 3 →
      ∀ ⦃V : GField G (C.cellNum n)⦄ ⦃V' : GField G (C.cellNum i)⦄,
        C.PlaqSmallOn n hn (cubeSupport C n hn c 4) a V →
        C.PlaqSmallOn i hi (cubeSupport C i hi c' 4) a V' →
      ∀ ⦃β β' γ : ℝ⦄, 0 ≤ β → β ≤ a → 0 ≤ β' → β' ≤ a → 0 ≤ γ → γ ≤ a →
        (∀ l (hl : l ≤ n), ∀ b ∈ C.bondsWithin l (hl.trans hn) (cubeSupport C n hn c 2),
          bondDeviation
              (fieldAverage C.toScales H.cubeTest.hr l (hl.trans hn) (H.cubeField n hn c V))
              (fieldAverage C.toScales H.cubeTest.hr l (hl.trans hn) (H.cubeField i hi c' V')) b ≤
            ENNReal.ofReal β') →
        (∀ b ∈ C.bondsWithin n hn (cubeSupport C n hn c 2),
          bondDeviation (fieldAverage C.toScales H.cubeTest.hr n hn (H.cubeField n hn c V))
              (fieldAverage C.toScales H.cubeTest.hr n hn (H.cubeField i hi c' V')) b ≤
            ENNReal.ofReal β) →
      ∀ ⦃x : Site C.size⦄ ⦃μ ν : Fin 4⦄, plaqCorners x μ ν ⊆ cubeSupport C n hn c 1 →
        (plaqDev (H.cubeField i hi c' V') (x, μ, ν) : ℝ) ≤
          γ * (C.spacing 0 / C.spacing n) ^ 2 →
        (plaqDev (H.cubeField n hn c V) (x, μ, ν) : ℝ) ≤
          (γ + Cc * (β + Real.exp (-(1 / 4) * Q.δ₂ * (C.M₂ * C.R n)) * β')) *
            (C.spacing 0 / C.spacing n) ^ 2 := by
  have hL := K.one_lt_L
  have hR₂ := K.twentyOne_mul_le_R₂
  obtain ⟨Cc, hCc, a, ha, m, hcomp⟩ := hK.exists_plaqDev_stepBackgroundField_le hQ
  refine ⟨Cc, hCc, a, ha, ?_⟩
  set δ := Q.δ₂
  have hδ : 0 < δ := Q.δ₂_pos
  filter_upwards [eventually_ge_atTop (K.eM₁ + K.R₂), eventually_ge_atTop m] with eMc he hem
  intro C H hU hM₂ n i hn hi hni hRn hRi c c' hsub V V' hV hV' β β' γ hβ hβa hβ' hβ'a hγ hγa hdev
    hdevn x μ ν hx hpU'
  have heMc := hU.eMc_le_mT
  -- the two configurations at the numbers of `K`
  simp only [hU.cubeField_eq, hU.fieldAverage_eq] at hdev hdevn hpU' ⊢
  obtain rfl : C.L = L := hU.L_eq
  have hMc : K.R₂ * K.M₁ ≤ C.L ^ eMc := K.R₂_mul_M₁_le_pow he
  have hM₁ : K.M₁ ≤ C.L ^ eMc := (Nat.le_mul_of_pos_left _ K.R₂_pos).trans hMc
  have hreg (j : ℕ) (hj : j ≤ C.k) (q : (C.s j hj).Idx) (W : GField G (C.cellNum j))
      (hW : C.PlaqSmallOn j hj (cubeSupport C j hj q 4) a W) :
      IsRegularData hr (cubeSeq C eMc K.M₁ heMc j hj q) (cubeSupport C j hj q 4)
        (cubeData C hr j hj W) a :=
    hW.isRegularData_cubeData hr _ ha.le (isUnion_cubeSupport C j hj q 4)
      (cubeSeq_Ω_succ C _ _ _ j hj q)
  -- the minimal sequence of `Y = □^{∼2}`
  set D' := minimalSeq C.toScales eMc K.M₁ (cubeSupport C n hn c 2) heMc n hn with hD'
  have hfit : K.Fits D' := fits_of_le rfl heMc hMc (by norm_num) le_rfl _
  -- the distance `d ≥ ½ M₂ R_n`
  obtain ⟨d, hdhalf, hdist⟩ := C.exists_distGE_cubeSupport hn c (Nat.one_le_pow _ _ C.L_pos)
    (Nat.pow_le_pow_right C.L_pos hM₂) hRn
  have hexp := OldTestsArith.rate_half hδ.le hdhalf
  -- the points of `□^∼` lie in the domain `Ω_n` of `D'`
  have hmem : ∀ z ∈ cubeSupport C n hn c 1, z ∈ D'.Ω n := fun z hz ↦
    subset_minimalSeq_Ω_of_distGE le_rfl ((hdist z hz).mono
      ((minimalDepth_le_twenty_mul hM₁ n).trans (Nat.mul_le_mul_right _ (by omega))) Subset.rfl
      Subset.rfl) (mem_singleton_self z)
  -- the comparison
  refine (hcomp hfit ((hem.trans (Nat.lt_pow_self hL).le).trans
    (Nat.le_mul_of_pos_left _ (by norm_num))) (cubeSupportSeqSupport C K.R₂_pos hMc hM₂) H.𝔱
    (heM₁ := DomainSeq.FitsBlock.eM₁_le_add hfit) (fits_cubeSeq rfl hMc)
    (minimalSeq_Ω_subset_cubeSeq_Ω hM₁ hM₂ (by omega) hni hsub) (cubeSeqSupport C K.R₂_pos hMc hM₂)
    (hsub.trans (cubeSupport_mono C i hi c' (by norm_num))) (hreg i hi c' V' hV')
    (fits_cubeSeq rfl hMc) (minimalSeq_Ω_subset_cubeSeq_Ω hM₁ hM₂ (by omega) le_rfl
      (cubeSupport_mono C n hn c (by norm_num))) (cubeSeqSupport C K.R₂_pos hMc hM₂)
    (cubeSupport_mono C n hn c (by norm_num)) (hreg n hn c V hV) hγ hγa hβ hβa hβ' hβ'a
    d.cast_nonneg (fun j hj b hb hb₁ hb₂ ↦ ?_)
    (hx.trans (cubeSupport_mono C n hn c (by norm_num))) (fun z hz ↦ ?_) hpU').trans
      (mul_le_mul_of_nonneg_right (by gcongr) (by positivity))
  · -- the deviation of the averages
    rw [Data.averages_apply_of_le hr _ hj, Data.averages_apply_of_le hr _ hj]
    exact hdev j (DomainSeq.le_of_mem_layerBonds minimalSeq_Ω_succ hb) b
      (Scales.mem_bondsWithin.2 ⟨hb₁, hb₂⟩)
  · -- the scales, and the bonds of the lower layers
    have hzY := hx hz
    refine ⟨(D'.toDomSeq.mem_iff _ _).1 (hmem z hzY), fun j hj b hb hbY ↦ ?_⟩
    rcases eq_or_ne j n with rfl | hjn
    · left
      rw [Data.averages_apply_of_le hr _ hj, Data.averages_apply_of_le hr _ hj]
      exact hdevn b hbY
    · -- a bond of a lower layer lies in the collar of `Y`, far from the points of `□^∼`
      right
      have hbS := layerBonds_minimalSeq_subset_collarBonds hM₁ hjn hj hb
      have hjn' := DomainSeq.le_of_mem_layerBonds minimalSeq_Ω_succ hb
      obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
      exact (DomainSeq.IsDeep.of_distGE (Y := cubeSupport C (n + 1) hn c 2)
        (r := 20 * C.L ^ eMc * C.L ^ (n + 1)) (d := d) minimalSeq_Ω_succ
        (cubeSupport_mono C (n + 1) hn c (by norm_num) hzY)
        (D'.Ω_anti n.le_succ (hmem z hzY)) ((hdist z hzY).mono (le_of_eq (by ring)) Subset.rfl
          Subset.rfl)).collarDistGE j hj b hbS b.2 (Sym2.mem_mk_left _ _)

end MinimiserConstants

/-! ### The plaquette tests of the scales `n ≥ 1` -/

namespace MinimiserConstants

variable {G : GaugeGroup N} [CompactSpace G.carrier] [NeZero N] {r : ℝ} {L : ℕ}
  {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput}

/-- **`lem:old-tests`(i), first statement, for `n ≥ 1`** (Core): for a compact connected group `G`
and numbers `K` at which `thm:minimiser` holds, and numbers `Q` at which `prop:comparison` holds at
the block size and the width of `K` (`ComparisonConstants.ComparesAt`), for every large block size
`M_c = L^{eMc}`, at all small numbers `O` (a small `c₈`, a large `C₁₂`) with a rate `δ₂` at most
that of `Q`, for the tests of every cube system with the numbers `K` and `M_c` and one of the Core's
transport rules, `f_□(V_n) ≤ ε_n`, `n ≥ 1`, for the cubes `□` of `𝗌_n` in `Ω^∼_{n+1}`, where the
tests of the step pass.

The Core's proof, with `□'` the cube of `𝗌_{n+1}` which contains `□`, a tested cube:
`exists_eventually_plaqDev_cubeField_le` for `U = U_{n,□}(V_n)` and `U' = U_{n+1,□'}(V_{n+1})`, with
`β = K₀ ϑ_n` on the top layer (`exists_eventually_bondDeviation_le`), `β' = K₁ (ε_n + ϑ_n)` on the
lower ones (`eq:old-tests-boundary`, `exists_eventually_bondDeviation_fieldAverage_le`) and
`γ = (1 + κ_s) ε_{n+1} L⁻²` by the test of `□'`, so that
`(a_n/a₀)² |U(∂p) - 1| ≤ ½ ε_n + C_c (K₀ ϑ_n + e^{-¼ δ₂ M₂ R_n} K₁ (ε_n + ϑ_n)) ≤ ε_n`, for
`160 C_c K₀ c₈ ≤ 1` and `C₁₂ ≥ 160 C_c K₁` (upstream's `OldTestsArith.first_term`,
`plaquette_bound`). -/
theorem IsMinimalOrbit.eventually_plaquetteTest_le_of_ne_zero [ConnectedSpace G.carrier]
    (hK : K.IsMinimalOrbit hr hG) {Q : ComparisonConstants}
    (hQ : Q.ComparesAt hG hr L K.eM₁ K.R₂) :
    ∀ᶠ eMc : ℕ in atTop, ∀ᶠ O in OldTestsConstants.atSmallLE Q.δ₂,
      ∀ (C : CubeSystem) (H : HistoryTests C G), H.UsesMinimiserConstants K hr hG eMc →
        H.UsesAxialOrMeanTransports →
        ∀ (n : ℕ), n ≠ 0 → ∀ (hk : n < C.k) (ℓ : Label C n) (σ : ℓ.StepChoice hk)
          (Vn : GField G (C.cellNum n)), H.OldTestsNumbers O n → H.StepTestsPass ℓ σ Vn →
          ∀ c ∈ (C.s n hk.le).inner ((C.r (n + 1) hk).unionSites (Cubes.enlarge ↑σ.region)),
            H.cubeTest.plaquetteTest n hk.le c Vn ≤ H.ε n := by
  obtain ⟨Cc, hCc, a, ha, hcmp⟩ := hK.exists_eventually_plaqDev_cubeField_le hQ
  set δ := Q.δ₂
  have hδ : 0 < δ := Q.δ₂_pos
  obtain ⟨K₀, hK₀, hplaq⟩ := hK.exists_eventually_plaqSmallOn
  obtain ⟨K₀', hK₀', htop⟩ := hK.exists_eventually_bondDeviation_le
  obtain ⟨K₁, hK₁, hlow⟩ := hK.exists_eventually_bondDeviation_fieldAverage_le
  have hK₀0 : 0 ≤ K₀ := by linarith
  have hK₀'0 : 0 ≤ K₀' := by linarith
  filter_upwards [hK.eventually_testedCube, hcmp, hplaq, hK.eventually_plaqSmallOn_stepAverage,
    htop, hlow, eventually_ge_atTop (K.eM₁ + K.R₂)] with eMc htc hcmp hplaq hplaq' htop hlow he
  rw [OldTestsConstants.eventually_atSmallLE_iff]
  filter_upwards [htc, hplaq, hplaq', htop, hlow,
    OldTestsConstants.eventually_plaq_bounds_le (N := N) hK₀0 (lt_min ha K.a₁v_pos),
    OldTestsConstants.eventually_mul_c₈_le K₀' ha, OldTestsConstants.eventually_mul_c₈_le K₁ ha,
    OldTestsConstants.eventually_mul_c₈_le (160 * Cc * K₀') one_pos,
    OldTestsConstants.eventually_mul_c₈_le 1 one_pos,
    OldTestsConstants.eventually_le_C₁₂ (160 * Cc * K₁ * 1)]
    with O htc hplaq hplaq' htop hlow hsmall hK₀c hK₁c h160 hc₈ hC₁₂ hδ₂ C H hU h𝔱 n hn hk ℓ σ Vn
    hnum hT c hc
  have hM₂ : eMc ≤ C.eM₂ := hU.eMc_eq ▸ hnum.eMc_le_eM₂
  have hS := hK.minimiserSetting he hU hM₂
  have hq := parent_mem_inner_unionSites (CubeSystem.s_side_dvd_s_of_le n.le_succ hk)
    (C.s_side_dvd_r hk) hc
  have hqT := htc C H hU n hk ℓ σ Vn hnum hT _ (mem_inner.2 ((mem_inner.1 hq).trans
    (unionSites_mono (enlargeIter_mono_left one_le_two _))))
  have hsub (l : ℕ) := CubeSystem.cubeSupport_subset_cubeSupport_parent n.le_succ hk c l
  set q := CubeGrid.parent (C.s n hk.le) (C.s (n + 1) hk) c
  -- the numbers
  have hκ := hnum.κs_pos
  have hκ₄ := hnum.κs_le
  have hε₀ := ENNReal.toReal_nonneg (a := H.ε n)
  have hϑ₀ := ENNReal.toReal_nonneg (a := H.ϑ n)
  have hε₀' := ENNReal.toReal_nonneg (a := H.ε (n + 1))
  have hc₈₀ := O.c₈_pos
  have hεc := hnum.two_mul_toReal_ε_le
  have hϑ := hnum.toReal_ϑ_le
  have hεs := hnum.toReal_ε_succ_le
  have hϑε : (H.ϑ n).toReal ≤ (H.ε n).toReal := by nlinarith
  have hL3 : (3 : ℝ) ≤ C.L := by exact_mod_cast C.three_le_L
  have hL1 : (1 : ℝ) ≤ (C.L : ℝ) ^ 2 := one_le_pow₀ (by linarith)
  have hR' := hnum.fifty_le_R
  have hRR : C.R (n + 1) ≤ C.R n := Nat.pow_le_pow_right C.L_pos (C.eR_succ_le n hk)
  obtain ⟨hβs, hαs⟩ := hsmall hnum
  set β₁ := 2 * (1 + H.κs) * (H.ε (n + 1)).toReal with hβ₁
  set α := β₁ / (C.L : ℝ) ^ 2 + (9 + K₀) * (H.ϑ n).toReal with hα
  have hβ₁0 : 0 ≤ β₁ := by positivity
  have hα0 : 0 ≤ α := by positivity
  set γ := (1 + H.κs) * (H.ε (n + 1)).toReal / (C.L : ℝ) ^ 2 with hγ
  have hγa : γ ≤ a := (div_le_self (by positivity) hL1).trans
    (by linarith [hβs.trans (min_le_left _ _)])
  -- the plaquettes of `V_n` and `V_{n+1}`
  have hV : C.PlaqSmallOn n hk.le (cubeSupport C n hk.le c 4) α Vn :=
    (hplaq C H hU n hk ℓ σ Vn hnum hT q hq).mono_set (hsub 4)
  have hV' := hplaq' C H hU n hk ℓ σ Vn hnum hT q hq
  have hαa : α ≤ H.cubeTest.a₁v := hU.a₁v_eq ▸ hαs.trans (min_le_right _ _)
  have hβa : β₁ ≤ H.cubeTest.a₁v := hU.a₁v_eq ▸ hβs.trans (min_le_right _ _)
  -- `e^{-¼ δ M₂ R_n} C₁₂ ≤ C₁₂ e^{-¼ δ₂ M₂ R_{n+1}} ≤ 1`
  have htail : Real.exp (-(1 / 4) * δ * (C.M₂ * C.R n)) * O.C₁₂ ≤ 1 :=
    (O.exp_mul_C₁₂_le_tailBound C (n + 1) hδ₂
      (mul_le_mul_of_nonneg_left (by exact_mod_cast hRR) (by positivity))).trans
      (hnum.tailBound_le_one (by linarith))
  -- the test is the plaquette value of `U`
  rw [CubeTestParams.plaquetteTest_of_ne_zero _ hn]
  have hne : H.cubeTest.test n hk.le c Vn ≠ ⊤ := by
    have hreg := (H.isRegularData_cubeData_of_plaqSmallOn hα0 hV).mono hαa
    revert hreg
    rw [hS.cubeTest_eq]
    intro hreg
    obtain ⟨_, _, _, _, h⟩ := hK.exists_cubeTest_eq hS.L_eq hS.R₂_mul_M₁_le hM₂ hreg
    exact h
  rw [hS.test_eq_cubeTestValue_axialMinimiser H.𝔱 hne, ← ENNReal.ofReal_toReal hnum.ε_ne_top]
  refine C.plaqTestValue_le_of_forall_plaqDev_extend_le n
    (cubeSupport_mono C n hk.le c (by norm_num)) hε₀
    (cubeData C H.cubeTest.hr n hk.le Vn).background fun x ν ρ hx ↦ ?_
  refine (hcmp C H hU hM₂ hk.le hk n.le_succ (hR'.trans hRR) hR'
    ((hsub 2).trans (cubeSupport_mono C (n + 1) hk q (by norm_num)))
    (hV.mono (hαs.trans (min_le_left _ _))) (hV'.mono (hβs.trans (min_le_left _ _)))
    (β := K₀' * (H.ϑ n).toReal) (β' := K₁ * ((H.ε n).toReal + (H.ϑ n).toReal)) (γ := γ)
    (by positivity) ?_ (by positivity) ?_ (by positivity) hγa
    (fun l hl b hb ↦ hlow C H hU h𝔱 n hk ℓ σ Vn hnum hT c hc hl b hb) (fun b hb ↦ ?_) hx ?_).trans
    (mul_le_mul_of_nonneg_right ?_ (by positivity))
  · exact (mul_le_mul_of_nonneg_left (by nlinarith) hK₀'0).trans hK₀c
  · exact (mul_le_mul_of_nonneg_left (by nlinarith) hK₁).trans hK₁c
  · -- the top layer
    have h := htop C H hU n hk ℓ σ Vn hnum hT q hq b (Scales.bondsWithin_mono (hsub 2) hb)
    rw [bondDeviation_congr (hS.fieldAverage_cubeField_eq (by omega) hα0 hαa hV
        (Scales.bondsWithin_mono (cubeSupport_mono C n hk.le c (by norm_num)) hb)) rfl,
      ← HistoryTests.stepCubeField, ← H.stepReferenceField_eq_fieldAverage]
    exact (ENNReal.le_ofReal_iff_toReal_le ENNReal.coe_ne_top (by positivity)).2 h
  · -- the plaquettes of `U'`
    exact (hqT.plaqDev_stepCubeField_le x ν ρ (hx.trans (hsub 1))).trans_eq
      (Scales.mul_spacing_zero_div_succ_sq _ n)
  · -- the arithmetic
    have h₁ : γ ≤ 1 / 2 * (H.ε n).toReal :=
      OldTestsArith.first_term hκ.le hκ₄ hL3 hε₀' hεs
    have h₂ := OldTestsArith.plaquette_bound hε₀ hϑ₀ hϑ hϑε hCc hK₀'0 hK₁ zero_le_one
      (Real.exp_pos _).le h160 hC₁₂ htail
    have h₃ : 0 ≤ Cc * K₀' * (H.ϑ n).toReal := by positivity
    have h₄ : 0 ≤ Cc * K₁ * Real.exp (-(1 / 4) * δ * (C.M₂ * C.R n)) *
      ((H.ε n).toReal + (H.ϑ n).toReal) := by positivity
    nlinarith

end MinimiserConstants

end WilsonLoop

end CoreLean
