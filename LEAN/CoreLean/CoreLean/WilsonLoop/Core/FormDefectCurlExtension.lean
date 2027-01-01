module

public import CoreLean.WilsonLoop.Core.FormDefectCurlLocality
public import CoreLean.WilsonLoop.Core.FormDefectCurlBounds
import CoreLean.WilsonLoop.Core.AverageStepCongr
import CoreLean.WilsonLoop.Core.ScalarDefectDifferences
import CoreLean.WilsonLoop.Core.StraightLiftPerturbation

/-!
# Bounds of the four curl terms for a field which is small near the cut-off domain

## Main definitions and statements

* `MultiscaleAverages.IsCollarExtension`: a gauge field on the whole torus, with small plaquettes
  in the collar of the domain `D` of the cut-off, which agrees with the given field there.
* `IsCollarExtension.exists_norm_sources_le`: the first two terms of the curl part, without decay.
* `IsCollarExtension.norm_source_le_of_holder`: the first term from the Hölder seminorm, where
  all plaquettes which read the point are interior.
* `IsCollarExtension.exists_norm_remainder_le`, `exists_norm_boundary_le`: the last two terms.
* `IsCollarExtension.exists_norm_add_mul_norm_le`: both source fields with the weight of a shell.

## Implementation notes

The bounds of `norm_curlSources_le`, `exists_norm_QstepT_Ds2_sub_Ds2_Q2stepT_le` and
`exists_norm_QstepT_curlBoundary_le` ask for smallness at all boxes which read the given bond. If
one of these belongs to `D`, all of them lie in its collar. If none does, the source vanishes.

## References

Supplement `lem:curl-average`, `prop:form-defect`, `def:two-local-sequences`(iii).
-/

public section

open scoped Matrix.Norms.L2Operator

namespace CoreLean

open ConcretePairing PairConcrete Transports WilsonLoop LatticePaths RelativeAverage RegularAverages
  BlockPaths Blocks BlockHolonomies SmallFieldBlocks

variable {N : ℕ}

namespace MultiscaleAverages

variable {h m k j : ℕ}

/-- **An extension of a field from the collar of the cut-off domain** (Supplement
`def:two-local-sequences`(iii), `prop:form-defect`): `U'` is unitary on the whole torus, agrees
with `U` on the bonds of `Y` and has plaquettes at most `ω` there. The set `Y` contains the sites
within `12L` of the centres of the blocks of `D`, where `L = 2h + 1`, and `W` is the average of `U'`
at the bonds from `y` if `Y` contains the sites within `3h + 1` of the centre of `y`. -/
structure IsCollarExtension (U U' : Config N (nn h m k j)) (W : Config N (nn h m k (j + 1)))
    (D : Set (Site (nn h m k (j + 1)))) (Y : Finset (Site (nn h m k j))) (ω : ℝ) : Prop where
  eqOn : EqOnBondsIn Y U U'
  isGaugeField : U'.IsGaugeField
  plaqBound : PlaqBoundHS U' (Y : Set (Site (nn h m k j))) ω
  collar : ∀ y ∈ D, ∀ x, dinf x (up h m k j y) ≤ 12 * (2 * h + 1) → x ∈ Y
  average : ∀ y, (∀ x, dinf x (up h m k j y) ≤ 3 * h + 1 → x ∈ Y) →
    ∀ κ, W κ y = avgM U' (up h m k j y) κ h

namespace IsCollarExtension

variable {U U' : Config N (nn h m k j)} {W : Config N (nn h m k (j + 1))}
  {D : Set (Site (nn h m k (j + 1)))} {Y : Finset (Site (nn h m k j))} {ω : ℝ}
  (H : IsCollarExtension U U' W D Y ω)
include H

/-- The boxes which meet a box of `D` lie in the collar. -/
theorem mem_of_near {y : Site (nn h m k (j + 1))} (hy : y ∈ D) {x z : Site (nn h m k j)}
    (hx : dinf x (up h m k j y) ≤ 3 * h + 1) (hz : dinf z x ≤ 10 * (2 * h + 1)) : z ∈ Y :=
  H.collar y hy z ((dinf_triangle z x _).trans (by omega))

/-- The gradient at a site near `D` is the same for both fields. -/
theorem gradU_eq {y : Site (nn h m k (j + 1))} (hy : y ∈ D) {x z : Site (nn h m k j)}
    (hx : dinf x (up h m k j y) ≤ 3 * h + 1) (hz : dinf z x ≤ 9 * (2 * h + 1)) (a : ℂ)
    (A : Form1 N (nn h m k j)) (q : Fin 4 × Fin 4) : gradU a U A q z = gradU a U' A q z := by
  refine Dfw_congr a H.eqOn q.1 (A q.2) (H.mem_of_near hy hx (by omega))
    (H.mem_of_near hy hx ?_)
  have h₁ : dinf (z + unit _ q.1) z ≤ 1 := by
    rw [dinf_comm]
    exact (dinf_le_d1 _ _).trans (WalkLocal.d1_add_unit_le z q.1)
  exact (dinf_triangle _ z x).trans (by omega)

/-- The curl at a site near `D` is the same for both fields. -/
theorem D1_eq {y : Site (nn h m k (j + 1))} (hy : y ∈ D) {x z : Site (nn h m k j)}
    (hx : dinf x (up h m k j y) ≤ 3 * h + 1) (hz : dinf z x ≤ 9 * (2 * h + 1)) (a : ℂ)
    (A : Form1 N (nn h m k j)) (μ ν : Fin 4) : D1 a U A μ ν z = D1 a U' A μ ν z := by
  rw [D1_eq_gradU_sub, D1_eq_gradU_sub, H.gradU_eq hy hx hz, H.gradU_eq hy hx hz]

/-- The plaquettes in a box which meets a box of `D` are small. -/
theorem plaqBound_box {y y' : Site (nn h m k (j + 1))} (hy : y ∈ D) {x : Site (nn h m k j)}
    (hx : dinf x (up h m k j y) ≤ 3 * h + 1) (hy' : dinf (up h m k j y') x ≤ 8 * (2 * h + 1))
    (κ ν : Fin 4) : PlaqBoundHS U' (boxR (up h m k j y') (loD h) (hiD h κ ν)) ω :=
  H.plaqBound.mono (fun z hz ↦ H.mem_of_near hy hx ((dinf_triangle z (up h m k j y') x).trans
    (by have := dinf_le_of_mem_plaqBox_up hz; omega))) le_rfl

/-- The coarse field is the average of the extension near `D`. -/
theorem average_near {y y' : Site (nn h m k (j + 1))} (hy : y ∈ D) {x : Site (nn h m k j)}
    (hx : dinf x (up h m k j y) ≤ 3 * h + 1) (hy' : dinf (up h m k j y') x ≤ 8 * (2 * h + 1))
    (κ : Fin 4) : W κ y' = avgM U' (up h m k j y') κ h :=
  H.average y' (fun z hz ↦ H.mem_of_near hy hx ((dinf_triangle z (up h m k j y') x).trans
    (by omega))) κ

/-- A transposed average vanishes at a plaquette which no interior plaquette reads. -/
theorem Q2stepT_interiorPlaq_apply_eq_zero (hj : j < k) (Z : Form2 N (nn h m k (j + 1)))
    {μ ν : Fin 4} (hμν : μ ≠ ν) {x : Site (nn h m k j)}
    (hx : ¬∃ y, PlaqIn (boxR (up h m k j y) (loD h) (hiD h μ ν)) μ ν x ∧ PlaqIn D μ ν y) :
    Q2stepT hj U' (interiorPlaq D Z) μ ν x = 0 := by
  refine norm_le_zero_iff.1 (norm_Q2stepT_apply_le hj H.isGaugeField hμν fun y hy ↦ ?_)
  rw [interiorPlaq_apply_of_not_plaqIn _ fun hD ↦ hx ⟨y, hy, hD⟩, norm_zero]

omit H in
/-- **The first two terms of the curl part** (Supplement `prop:form-defect`, the bounds on the
shells of the boundary), for a field which is small near `D` only. The form and its gradient are
read within `2L - 1` of `x`. -/
theorem exists_norm_sources_le (N h : ℕ) :
    ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧ ∀ {m k j : ℕ} (hj : j < k), 4 * h + 4 ≤ nn h m k j →
      ∀ {U U' : Config N (nn h m k j)} {W : Config N (nn h m k (j + 1))}
        {D : Set (Site (nn h m k (j + 1)))} {Y : Finset (Site (nn h m k j))} {ω : ℝ},
      IsCollarExtension U U' W D Y ω → 0 ≤ ω → ω ≤ c →
      ∀ {A : Form1 N (nn h m k j)} {μ ν : Fin 4} (x : Site (nn h m k j)) (a : ℂ) {M P : ℝ},
      μ ≠ ν → (∀ ρ z, dinf z x ≤ 4 * h + 1 → ‖A ρ z‖ ≤ M) →
      (∀ q z, dinf z x ≤ 4 * h + 1 → ‖gradU a U A q z‖ ≤ P) →
      ‖(Q2stepT hj U' (interiorPlaq D (Q2step h m k j U' (D1 a U' A))) - D1 a U A) μ ν x‖ ≤
        4 * P ∧
      ‖Q2stepT hj U' (interiorPlaq D (D1 (a * (2 * h + 1 : ℕ)) W (Qstep h m k j U' A) -
        Q2step h m k j U' (D1 a U' A))) μ ν x‖ ≤ C * ω * ‖a‖⁻¹ * M := by
  obtain ⟨c, C, hc, hC, hb⟩ := norm_curlSources_le N h
  refine ⟨c, C, hc, hC, ?_⟩
  intro m k j hj hn U U' W D Y ω H hω hωc A μ ν x a M P hμν hA hP
  have hM : 0 ≤ M := (norm_nonneg _).trans (hA μ x (by simp))
  have hP₀ : 0 ≤ P := (norm_nonneg _).trans (hP (μ, ν) x (by simp))
  by_cases hy : ∃ y, PlaqIn (boxR (up h m k j y) (loD h) (hiD h μ ν)) μ ν x ∧ PlaqIn D μ ν y
  · obtain ⟨y₀, hx, hy₀⟩ := hy
    have hx₀ := dinf_le_of_mem_plaqBox_up hx.1
    have hP' (q) (z) (hz : dinf z x ≤ 4 * h + 1) : ‖gradU a U' A q z‖ ≤ P := by
      rw [← H.gradU_eq hy₀.1 hx₀ (by omega)]
      exact hP q z hz
    rw [Pi.sub_apply, Pi.sub_apply, Pi.sub_apply, H.D1_eq hy₀.1 hx₀ (by simp)]
    refine hb hj hn H.isGaugeField D x a hμν hω hωc hM hP₀ (fun q ↦ hP' q x (by simp))
      fun y hy _ ↦ ?_
    have hyx : dinf (up h m k j y) x ≤ 8 * (2 * h + 1) := by
      rw [dinf_comm]
      exact (dinf_le_of_mem_plaqBox_up hy.1).trans (by omega)
    exact ⟨H.plaqBound_box hy₀.1 hx₀ hyx μ ν, H.average_near hy₀.1 hx₀ hyx μ,
      H.average_near hy₀.1 hx₀ hyx ν,
      fun ρ z hz _ ↦ hA ρ z (dinf_le_four_mul_add_one_of_mem_plaqBox hz hy.1),
      fun z hz q ↦ hP' q z (dinf_le_four_mul_add_one_of_mem_plaqBox hz.1 hy.1)⟩
  · have h₀ (Z) := H.Q2stepT_interiorPlaq_apply_eq_zero hj Z hμν hy
    rw [Pi.sub_apply, Pi.sub_apply, Pi.sub_apply, h₀, h₀, zero_sub, norm_neg, norm_zero,
      D1_eq_gradU_sub]
    refine ⟨(norm_sub_le _ _).trans ((add_le_add (hP _ x (by simp)) (hP _ x (by simp))).trans
      (by linarith)), by positivity⟩

/-- **The first term of the curl part away from the boundary** (Supplement `prop:form-defect`): if
the coarse sites whose centres lie within `8L` of `x` belong to `D` and the gradient of `A` varies
by at most `K` along the shortest paths from `x`, the first source is at most
`2 K + 32 L (8h + 2) √N ω P`. -/
theorem norm_source_le_of_holder [NeZero N] (hj : j < k) (hn : 16 * h + 5 ≤ nn h m k j)
    (hω : 0 ≤ ω) {A : Form1 N (nn h m k j)} {μ ν : Fin 4} (hμν : μ ≠ ν) {x : Site (nn h m k j)}
    {a : ℂ} {K P : ℝ} (hK : 0 ≤ K) (hD : ∀ y, dinf (up h m k j y) x ≤ 8 * (2 * h + 1) → y ∈ D)
    (hP : ∀ q z, dinf z x ≤ 2 * (2 * h + 1) → ‖gradU a U A q z‖ ≤ P)
    (hA : ∀ z, x ≠ z → dinf z x ≤ 2 * (2 * h + 1) → ∀ γ, IsShortest x z γ → ∀ q,
      ‖Ad (U.hol γ) (gradU a U A q z) - gradU a U A q x‖ ≤ K) :
    ‖(Q2stepT hj U' (interiorPlaq D (Q2step h m k j U' (D1 a U' A))) - D1 a U A) μ ν x‖ ≤
      2 * K + 32 * (2 * h + 1 : ℕ) * (8 * h + 2 : ℕ) * Real.sqrt N * ω * P := by
  obtain ⟨p, hp⟩ := exists_eq_ofs_blockIndex hj x
  have hx₀ : dinf x (up h m k j (blockIndex hj x)) ≤ 3 * h + 1 := by
    refine dinf_le_of_inBoxB_up (κ := 0) (.inl ?_)
    conv_rhs => rw [hp]
    exact AxialReference.bm_ofs (four_mul_add_two_le_nn h m k j hj) (offP_inM h p)
  have hy₀ : blockIndex hj x ∈ D := hD _ (by rw [dinf_comm]; omega)
  have hread {y} (hy : PlaqIn (boxR (up h m k j y) (loD h) (hiD h μ ν)) μ ν x) (z)
      (hz : RegB (up h m k j z) h ⊆ boxR (up h m k j y) (loD h) (hiD h μ ν)) : z ∈ D :=
    hD z ((dinf_le_four_mul_add_one_of_mem_plaqBox
      (hz ⟨0, AxialReference.inM_zero h, (ofs_zero _).symm⟩) hy.1).trans (by omega))
  have hD1 (z) (hz : dinf z x ≤ 2 * (2 * h + 1)) := H.D1_eq hy₀ hx₀ (hz.trans (by omega)) a A μ ν
  rw [Pi.sub_apply, Pi.sub_apply, Pi.sub_apply, hD1 x (by simp)]
  refine (norm_Q2stepT_interiorPlaq_Q2step_sub_le_of_holder (M := 2 * P) (H := 2 * K) hj hn
    H.isGaugeField hμν hω (by positivity) (fun y hy ↦ ?_) (fun y hy ↦ ?_) (fun z hz ↦ ?_)
    fun z hne hz γ hγ ↦ ?_).trans_eq (by ring)
  · obtain ⟨h₁, h₂, h₃, h₄⟩ := regB_corners_subset_boxR hj hμν y
    exact ⟨hread hy _ h₁, hread hy _ h₂, hread hy _ h₃, hread hy _ h₄⟩
  · refine H.plaqBound_box hy₀ hx₀ ?_ μ ν
    rw [dinf_comm]
    exact (dinf_le_of_mem_plaqBox_up hy.1).trans (by omega)
  · rw [← hD1 z hz, D1_eq_gradU_sub, two_mul]
    exact (norm_sub_le _ _).trans (add_le_add (hP _ z hz) (hP _ z hz))
  · have hlen : d1 x z ≤ 8 * (2 * h + 1) := by
      have := d1_le_four_dinf x z
      rw [dinf_comm] at this
      omega
    have hmem (w) (hw : d1 x w + d1 w z = d1 x z) : w ∈ Y := by
      refine H.mem_of_near hy₀ hx₀ ?_
      rw [dinf_comm]
      exact (dinf_le_d1 x w).trans (by omega)
    have hol : U'.hol γ = U.hol γ := (Config.hol_congr H.eqOn fun b hb ↦
      (between_of_shortest hγ b hb).imp (hmem _) (hmem _)).symm
    rw [← hD1 z hz, ← hD1 x (by simp), hol, D1_eq_gradU_sub, D1_eq_gradU_sub, Ad_sub,
      sub_sub_sub_comm, two_mul]
    exact (norm_sub_le _ _).trans (add_le_add (hA z hne hz γ hγ _) (hA z hne hz γ hγ _))

omit H in
/-- **The transposed remainder** (Supplement `prop:form-defect`, the third term of the curl part),
for a field which is small near `D` only. -/
theorem exists_norm_remainder_le (N h : ℕ) :
    ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧ ∀ {m k j : ℕ} (hj : j < k), 4 * h + 4 ≤ nn h m k j →
      ∀ {U U' : Config N (nn h m k j)} {W : Config N (nn h m k (j + 1))}
        {D : Set (Site (nn h m k (j + 1)))} {Y : Finset (Site (nn h m k j))} {ω : ℝ},
      IsCollarExtension U U' W D Y ω → 0 ≤ ω → ω ≤ c →
      ∀ {A : Form1 N (nn h m k j)} (μ : Fin 4) (x : Site (nn h m k j)) {a : ℂ} {M P : ℝ},
      a ≠ 0 → (∀ ρ z, dinf z x ≤ 4 * h + 1 → ‖A ρ z‖ ≤ M) →
      (∀ q z, dinf z x ≤ 4 * h + 1 → ‖gradU a U A q z‖ ≤ P) →
      ‖(QstepT h m k j U' (Ds2 (a * (2 * h + 1 : ℕ)) W
          (interiorPlaq D (D1 (a * (2 * h + 1 : ℕ)) W (Qstep h m k j U' A)))) -
        Ds2 a U' (Q2stepT hj U'
          (interiorPlaq D (D1 (a * (2 * h + 1 : ℕ)) W (Qstep h m k j U' A))))) μ x‖ ≤
        C * ω * ‖a‖⁻¹ * (C * ω * ‖a‖⁻¹ * M + 2 * P) := by
  obtain ⟨c₁, C₁, hc₁, hC₁, hR⟩ := exists_norm_D1_Qstep_sub_Q2step_le N h
  obtain ⟨c₂, C₂, hc₂, hC₂, hT⟩ := exists_norm_QstepT_Ds2_sub_Ds2_Q2stepT_le N h
  refine ⟨min c₁ c₂, C₁ + 24 * N * (2 * h + 1 : ℕ) ^ 4 * C₂, by positivity, by positivity, ?_⟩
  intro m k j hj hn U U' W D Y ω H hω hωc A μ x a M P ha hA hP
  obtain ⟨hω₁, hω₂⟩ := le_min_iff.1 hωc
  have hM : 0 ≤ M := (norm_nonneg _).trans (hA μ x (by simp))
  have hP₀ : 0 ≤ P := (norm_nonneg _).trans (hP (μ, μ) x (by simp))
  have hswap (κ ν : Fin 4) := interiorPlaq_swap D
    (D1_antisymm (a * (2 * h + 1 : ℕ)) W (Qstep h m k j U' A) κ ν)
  by_cases hy : ∃ κ ν y, x ∈ boxR (up h m k j y) (loD h) (hiD h κ ν) ∧ PlaqIn D κ ν y
  swap
  · rw [curlRemainderT_apply_eq_zero hj U' W ha hswap fun κ ν y _ hx _ ↦
      interiorPlaq_apply_of_not_plaqIn _ fun hD ↦ hy ⟨κ, ν, y, hx, hD⟩, norm_zero]
    positivity
  obtain ⟨κ₀, ν₀, y₀, hx, hy₀⟩ := hy
  have hx₀ := dinf_le_of_mem_plaqBox_up hx
  refine (hT hj hn H.isGaugeField (M := C₁ * ω * ‖a‖⁻¹ * M + 2 * P) ha hω hω₂ (by positivity)
    (fun κ ν _ ↦ hswap κ ν) fun κ ν y hκν hxy _ ↦ ?_).trans ?_
  · have hyx : dinf (up h m k j y) x ≤ 8 * (2 * h + 1) := by
      rw [dinf_comm]
      exact (dinf_le_of_mem_plaqBox_up hxy).trans (by omega)
    have hp := H.plaqBound_box hy₀.1 hx₀ hyx κ ν
    have hW := H.average_near hy₀.1 hx₀ hyx
    refine ⟨hp, hW κ, hW ν, ?_⟩
    by_cases hD : PlaqIn D κ ν y
    swap
    · rw [interiorPlaq_apply_of_not_plaqIn _ hD, norm_zero]
      positivity
    rw [interiorPlaq_apply_of_plaqIn _ hD]
    refine (norm_le_norm_sub_add _ (Q2step h m k j U' (D1 a U' A) κ ν y)).trans (add_le_add
      (hR hj hn H.isGaugeField a hκν.ne hω hω₁ hM hp (hW κ) (hW ν) fun ρ z hz _ ↦
        hA ρ z (dinf_le_four_mul_add_one_of_mem_plaqBox hz hxy)) ?_)
    refine norm_Q2step_apply_le H.isGaugeField hκν.ne (by positivity) fun z hz ↦ ?_
    have hzx := dinf_le_four_mul_add_one_of_mem_plaqBox hz.1 hxy
    rw [← H.D1_eq hy₀.1 hx₀ (by omega), D1_eq_gradU_sub, two_mul]
    exact (norm_sub_le _ _).trans (add_le_add (hP _ z hzx) (hP _ z hzx))
  · gcongr
    · exact le_add_of_nonneg_left hC₁
    · exact le_add_of_nonneg_right (by positivity)

omit H in
/-- **The boundary source** (Supplement `prop:form-defect`, the last term of the curl part), for a
field which is small near `D` only. The form is read within the `ℓ¹`-distance `8L - 4`. -/
theorem exists_norm_boundary_le (N h : ℕ) :
    ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧ ∀ {m k j : ℕ}, j < k → 4 * h + 4 ≤ nn h m k j →
      ∀ {U U' : Config N (nn h m k j)} {W : Config N (nn h m k (j + 1))}
        {D : Set (Site (nn h m k (j + 1)))} {Y : Finset (Site (nn h m k j))} {ω : ℝ},
      IsCollarExtension U U' W D Y ω → 0 ≤ ω → ω ≤ c →
      ∀ {A : Form1 N (nn h m k j)} (μ : Fin 4) (x : Site (nn h m k j)) (a : ℂ) {M : ℝ},
      (∀ ρ z, d1 z x + 4 ≤ 8 * (2 * h + 1) → ‖A ρ z‖ ≤ M) →
      ‖QstepT h m k j U' (curlBoundary a U' W D A) μ x‖ ≤ C * ‖a‖⁻¹ ^ 2 * M := by
  obtain ⟨c, C, hc, hC, hb⟩ := exists_norm_QstepT_curlBoundary_le N h
  refine ⟨c, C, hc, hC, ?_⟩
  intro m k j hj hn U U' W D Y ω H hω hωc A μ x a M hA
  have hM : 0 ≤ M := (norm_nonneg _).trans (hA μ x (by rw [d1_self]; omega))
  by_cases hy : ∃ κ y, BoxBond (up h m k j y) h κ μ x ∧ (κ, y) ∈ Form1.bondsIn (· ∈ D)
  · obtain ⟨κ₀, y₀, hx, hy₀⟩ := hy
    have hx₀ := dinf_le_of_inBoxB_up hx.1
    refine hb hj hn H.isGaugeField D μ x a hω hωc hA fun y hyx κ ↦ ?_
    have hyx' : dinf (up h m k j y) x ≤ 8 * (2 * h + 1) := (dinf_le_d1 _ _).trans (by omega)
    exact ⟨H.plaqBound_box hy₀.1 hx₀ hyx' κ κ, H.average_near hy₀.1 hx₀ hyx' κ⟩
  · have h₀ := QstepT_apply_congr hj U' (Z := curlBoundary a U' W D A) (Z' := 0) (μ := μ) (s := x)
      fun κ y hb ↦ Form1.restrictOn_apply_of_notMem _ fun hD ↦ hy ⟨κ, y, hb, hD⟩
    rw [h₀, map_zero, Pi.zero_apply, Pi.zero_apply, norm_zero]
    positivity

omit H in
/-- **The sources of the curl part at one site** (Supplement `prop:form-defect`), with a weight `w`
and the spacing `L^n |a|` of the shell of the site. On the shells of the boundary, `n ≤ 1`, the
weight is one. On the others the blocks near `x` belong to `D` and the gradient of `A` has the
Hölder bound `8 w M` along the shortest paths from `x`. The number `C` depends on `N` and `h`
only. -/
theorem exists_norm_add_mul_norm_le (N h : ℕ) [NeZero N] :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ {m k j : ℕ} (hj : j < k), 16 * h + 5 ≤ nn h m k j →
      ∀ {U U' : Config N (nn h m k j)} {W : Config N (nn h m k (j + 1))}
        {D : Set (Site (nn h m k (j + 1)))} {Y : Finset (Site (nn h m k j))} {ω : ℝ},
      IsCollarExtension U U' W D Y ω → 0 ≤ ω → ω ≤ c →
      ∀ {A : Form1 N (nn h m k j)} (x : Site (nn h m k j)) {a : ℂ} {M w : ℝ} {n : ℕ},
      a ≠ 0 → 0 ≤ w → w ≤ 1 → ω * ((2 * h + 1 : ℕ) : ℝ) ^ n ≤ 6 * (2 * h + 1 : ℕ) * w →
      (∀ ρ z, dinf z x ≤ 4 * h + 1 → ‖A ρ z‖ ≤ ((2 * h + 1 : ℕ) : ℝ) ^ n * ‖a‖ * M) →
      (∀ ρ z, d1 z x + 4 ≤ 8 * (2 * h + 1) →
        ‖A ρ z‖ ≤ ((2 * h + 1 : ℕ) : ℝ) ^ n * ‖a‖ * M) →
      (∀ q z, dinf z x ≤ 4 * h + 1 → ‖gradU a U A q z‖ ≤ M) →
      (n ≤ 1 ∧ w = 1 ∨ (∀ y, dinf (up h m k j y) x ≤ 8 * (2 * h + 1) → y ∈ D) ∧
        (∀ q z, dinf z x ≤ 2 * (2 * h + 1) → ‖gradU a U A q z‖ ≤ M) ∧
        ∀ z, x ≠ z → dinf z x ≤ 2 * (2 * h + 1) → ∀ γ, IsShortest x z γ → ∀ q,
          ‖Ad (U.hol γ) (gradU a U A q z) - gradU a U A q x‖ ≤ 8 * w * M) →
      ∀ μ ν ρ, ‖curlGradientSource hj a U U' W D A μ ν x‖ +
        ((2 * h + 1 : ℕ) : ℝ) ^ n * ‖a‖ * ‖curlValueSource hj a U' W D A ρ x‖ ≤ C * w * M := by
  obtain ⟨c₁, C₁, hc₁, hC₁, h₁⟩ := exists_norm_sources_le N h
  obtain ⟨c₂, C₂, hc₂, hC₂, h₂⟩ := exists_norm_remainder_le N h
  obtain ⟨c₃, C₃, hc₃, hC₃, h₃⟩ := exists_norm_boundary_le N h
  set L : ℝ := ((2 * h + 1 : ℕ) : ℝ) with hL
  have hL₁ : 1 ≤ L := by
    rw [hL]
    exact_mod_cast Nat.succ_pos (2 * h)
  set K : ℝ := 16 + 192 * L ^ 2 * (8 * h + 2 : ℕ) * Real.sqrt N with hK
  have hK₀ : 16 ≤ K := le_add_of_nonneg_right (by positivity)
  refine ⟨min c₁ (min c₂ c₃),
    K + C₁ * (6 * L) + C₂ * (6 * L) * (C₂ * (6 * L) + 2) + C₃ * L ^ 2, by positivity,
    by positivity, ?_⟩
  intro m k j hj hn U U' W D Y ω H hω hωc A x a M w n ha hw hw₁ hωw hA hA' hP hcase μ ν ρ
  simp only [le_min_iff] at hωc
  have hn' : 4 * h + 4 ≤ nn h m k j := by
    have : 1 ≤ h ∨ h = 0 := by omega
    omega
  have hM : 0 ≤ M := (norm_nonneg _).trans (hP (μ, ν) x (by simp))
  have ha' : 0 < ‖a‖ := norm_pos_iff.2 ha
  have hLn : 1 ≤ L ^ n := one_le_pow₀ hL₁
  have hωM : ω * ‖a‖⁻¹ * (L ^ n * ‖a‖ * M) ≤ 6 * L * w * M := by
    refine le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_right hωw hM)
    field_simp
  have hω₁ : ω ≤ 6 * L * w := (le_mul_of_one_le_right hω hLn).trans hωw
  -- the gradient source
  have ht₁ (hμν : μ ≠ ν) : ‖(Q2stepT hj U' (interiorPlaq D (Q2step h m k j U' (D1 a U' A))) -
      D1 a U A) μ ν x‖ ≤ K * w * M := by
    rcases hcase with ⟨-, rfl⟩ | ⟨hD, hP', hH⟩
    · refine (h₁ hj hn' H hω hωc.1 x a hμν hA hP).1.trans ?_
      rw [mul_one]
      gcongr
      linarith
    · refine (H.norm_source_le_of_holder hj hn hω hμν (by positivity) hD hP' hH).trans ?_
      calc 2 * (8 * w * M) + 32 * L * (8 * h + 2 : ℕ) * Real.sqrt N * ω * M
          ≤ 2 * (8 * w * M) + 32 * L * (8 * h + 2 : ℕ) * Real.sqrt N * (6 * L * w) * M := by
            gcongr
        _ = K * w * M := by rw [hK]; ring
  have ht : ‖curlGradientSource hj a U U' W D A μ ν x‖ ≤ K * w * M + C₁ * (6 * L) * w * M := by
    rcases eq_or_ne μ ν with rfl | hμν
    · have h₀ : curlGradientSource hj a U U' W D A μ μ x = 0 := by
        have h₂ : (2 : ℂ) • curlGradientSource hj a U U' W D A μ μ x = 0 := by
          rw [two_smul, add_eq_zero_iff_eq_neg]
          exact congrFun (curlGradientSource_swap hj a W A μ μ) x
        exact (smul_eq_zero.1 h₂).resolve_left two_ne_zero
      rw [h₀, norm_zero]
      positivity
    refine (norm_add_le _ _).trans (add_le_add (ht₁ hμν)
      ((h₁ hj hn' H hω hωc.1 x a hμν hA hP).2.trans ?_))
    calc C₁ * ω * ‖a‖⁻¹ * (L ^ n * ‖a‖ * M) = C₁ * (ω * ‖a‖⁻¹ * (L ^ n * ‖a‖ * M)) := by ring
      _ ≤ C₁ * (6 * L * w * M) := by gcongr
      _ = _ := by ring
  -- the value source
  have hr : L ^ n * ‖a‖ * ‖(QstepT h m k j U' (Ds2 (a * (2 * h + 1 : ℕ)) W
      (interiorPlaq D (D1 (a * (2 * h + 1 : ℕ)) W (Qstep h m k j U' A)))) -
      Ds2 a U' (Q2stepT hj U'
        (interiorPlaq D (D1 (a * (2 * h + 1 : ℕ)) W (Qstep h m k j U' A))))) ρ x‖ ≤
      C₂ * (6 * L) * (C₂ * (6 * L) + 2) * w * M := by
    have hb := h₂ hj hn' H hω hωc.2.1 ρ x ha hA hP
    calc _ ≤ L ^ n * ‖a‖ * (C₂ * ω * ‖a‖⁻¹ * (C₂ * ω * ‖a‖⁻¹ * (L ^ n * ‖a‖ * M) + 2 * M)) := by
          gcongr
      _ = C₂ * (ω * L ^ n) * (C₂ * (ω * ‖a‖⁻¹ * (L ^ n * ‖a‖ * M)) + 2 * M) := by field_simp
      _ ≤ C₂ * (6 * L * w) * (C₂ * (6 * L * 1 * M) + 2 * M) := by
          have h₁ : ω * ‖a‖⁻¹ * (L ^ n * ‖a‖ * M) ≤ 6 * L * 1 * M := hωM.trans (by gcongr)
          exact mul_le_mul (mul_le_mul_of_nonneg_left hωw hC₂)
            (add_le_add (mul_le_mul_of_nonneg_left h₁ hC₂) le_rfl) (by positivity) (by positivity)
      _ = _ := by ring
  have hs : L ^ n * ‖a‖ * ‖QstepT h m k j U' (curlBoundary a U' W D A) ρ x‖ ≤
      C₃ * L ^ 2 * w * M := by
    rcases hcase with ⟨hn₁, rfl⟩ | ⟨hD, -⟩
    · calc _ ≤ L ^ n * ‖a‖ * (C₃ * ‖a‖⁻¹ ^ 2 * (L ^ n * ‖a‖ * M)) := by
            gcongr
            exact h₃ hj hn' H hω hωc.2.2 ρ x a hA'
        _ = C₃ * (L ^ n) ^ 2 * 1 * M := by field_simp
        _ ≤ C₃ * L ^ 2 * 1 * M := by
            gcongr
            exact (pow_le_pow_right₀ hL₁ hn₁).trans_eq (pow_one L)
    · rw [QstepT_curlBoundary_eq_zero hj fun y hy ↦
        hD y ((dinf_le_d1 _ _).trans (by omega)), norm_zero, mul_zero]
      positivity
  have hv := mul_le_mul_of_nonneg_left (norm_add_le
    ((QstepT h m k j U' (Ds2 (a * (2 * h + 1 : ℕ)) W
      (interiorPlaq D (D1 (a * (2 * h + 1 : ℕ)) W (Qstep h m k j U' A)))) -
      Ds2 a U' (Q2stepT hj U'
        (interiorPlaq D (D1 (a * (2 * h + 1 : ℕ)) W (Qstep h m k j U' A))))) ρ x)
    (QstepT h m k j U' (curlBoundary a U' W D A) ρ x)) (by positivity : 0 ≤ L ^ n * ‖a‖)
  refine (add_le_add ht (hv.trans ((mul_add _ _ _).trans_le (add_le_add hr hs)))).trans_eq ?_
  ring

end IsCollarExtension

end MultiscaleAverages

end CoreLean
