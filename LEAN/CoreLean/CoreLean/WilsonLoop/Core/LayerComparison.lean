module

public import CoreLean.WilsonLoop.Core.AxialStraightData
public import CoreLean.WilsonLoop.Core.BackgroundLayers
public import CoreLean.WilsonLoop.Core.BondDeviationNorm
public import CoreLean.WilsonLoop.Core.MinimalOrbitRegular
public import CoreLean.WilsonLoop.Core.MinimalSequenceCollar
public import CoreLean.WilsonLoop.Core.StraightPlaquettes

/-!
# A minimal configuration in the interior of one layer

Let `U` be a minimal configuration in the axial gauge, and `Y` a set in the layer `n` of its
sequence.  Deep inside `Y` the plaquettes of `U` depend on the data on the bonds of `T^{(n)}` in `Y`
only, up to an error which decays exponentially with the distance from the complement of `Y` in the
unit `a_n`: they are close to those of the minimal configuration `U_Y` of the minimal sequence of
`Y` for the averages of the straight extension of these data.

The proofs of `lem:large-plaquette-data` and of `lem:component-configurations` (Core,
`Continuum Limit Drafts/BALABAN_CORE.tex`) use this comparison.

## Main definitions

* `CoreLean.WilsonLoop.MinimiserConstants.layerMinimiser`: the configuration `U_Y`.
* `CoreLean.WilsonLoop.MinimiserConstants.IsLayerComparisonConstants`: the comparison at given
  numbers.

## Main statements

* `CoreLean.WilsonLoop.MinimiserConstants.exists_isLayerComparisonConstants`: the numbers exist.
* `CoreLean.WilsonLoop.MinimiserConstants.IsLayerComparisonConstants.abs_sub_le`: two minimal
  configurations of any two sequences with the same data in a set in the layer `n` of both have
  close plaquettes deep inside the set.

## Implementation notes

* The averages of `U` on the layer `n` of the minimal sequence of `Y` are the data.  On the lower
  layers, whose bonds lie near the complement of `Y`, they are near the averages of the straight
  extension (`cor:axial-straight`).  The comparison is `lem:two-minimisers`(ii)
  (`DomainSeq.exists_comparison_plaqDev_of_dinf`).

## References

* Core, `lem:large-plaquette-data`, `lem:component-configurations`, `lem:two-minimisers`(ii),
  `cor:axial-straight`, `thm:minimiser`, `def:minimal-sequence`.
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop.MinimiserConstants

open Blocks

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ} {L : ℕ}

local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- **The minimal configuration `U_Y` of a set `Y` in the layer `n`**: the minimal configuration in
the axial gauge of the minimal sequence of `Y` of the order `n`, on the support `Y`, for the
averages of the straight extension of a field `A` of `T^{(n)}`. -/
def layerMinimiser (K : MinimiserConstants G r L) (hr : G.IsLogRadius r) (hG : G.LieInput)
    {S : Scales} {eMc : ℕ} (heMc : eMc ≤ S.mT) {n : ℕ} (hn : n ≤ S.k) (Y : Finset (Site S.size))
    (A : GField G (S.cellNum n)) : GField G S.size :=
  (axialMinimiser hr (minimalSeq S eMc 1 Y heMc n hn) Y hG (TransportRule.mean S hr hG) K.a₀v K.a₁v
    (Data.averages hr (straightExt S n hn A))).extend
      (Data.averages hr (straightExt S n hn A)).background

/-- **The comparison in the interior of one layer** at the numbers `c`, `Cα`, `δ`: let `U` be a
minimal configuration in the axial gauge, on a support `W`, for data `V` which are regular with a
constant `ε ≤ c`, `Y ⊆ W ∩ (Ω_n ∖ Ω_{n+1})` a union of cubes of the side `M_c a_n`, and `A` a field of
`T^{(n)}` which equals `V_n` on the bonds in `Y` and has plaquettes at most `ε' ≤ c` there.  At a
plaquette `p` whose corners have the distance `(d + 22 M_c) a_n` at least from the complement of
`Y`, the plaquettes of `U` and of `U_Y` differ in size by at most `Cα e^{-δd} ε (a₀/a_n)²`, and that
of `U_Y` is at most `B₃ ε' (a₀/a_n)²`. -/
def IsLayerComparisonConstants (K : MinimiserConstants G r L) (hr : G.IsLogRadius r)
    (hG : G.LieInput) (eMc : ℕ) (c Cα δ : ℝ) : Prop :=
  0 < c ∧ c ≤ K.a₁v ∧ 0 < Cα ∧ 0 < δ ∧ ∀ {S : Scales}, S.L = L → ∀ (heMc : eMc ≤ S.mT) {e : ℕ} {he : e ≤ S.mT}
    {R : ℕ} [NeZero R] (D : DomainSeq S e he R), eMc ≤ e → 27 ≤ R →
    ∀ {heM₁ : K.eM₁ ≤ S.mT + S.k} (W : D.Support K.eM₁ heM₁ K.R₂) {V : Data G S} {ε : ℝ}, 0 ≤ ε →
    ε ≤ c → IsRegularData hr D W.sites V ε → ∀ U : SupportField G W.sites,
    IsMinimal hr D W.sites hG K.a₀v V U →
    D.IsAxialGaugeOn W.sites (TransportRule.mean S hr hG) hr V U →
    ∀ {n : ℕ} (hn : n ≤ S.k) {hc : eMc + n ≤ S.mT + S.k} {Y : Finset (Site S.size)},
    (S.grid (eMc + n) hc).IsUnion Y → Y ⊆ W.sites ∩ (D.Ω n \ D.Ω (n + 1)) →
    ∀ {A : GField G (S.cellNum n)}, EqOnBondsIn ((S.cells n hn).pointsIn Y) (V n) A →
    ∀ {ε' : ℝ}, 0 ≤ ε' → ε' ≤ c → S.PlaqSmallOn n hn Y ε' A →
    ∀ (μ ν : Fin 4) (x : Site S.size) {d : ℝ}, 0 ≤ d →
    (∀ w ∈ plaqCorners x μ ν, ∀ z ∉ Y, (d + 22 * (S.L : ℝ) ^ eMc) * (S.L : ℝ) ^ n ≤ dinf w z) →
    |(plaqDev (U.extend V.background) (x, μ, ν) : ℝ) -
        plaqDev (K.layerMinimiser hr hG heMc hn Y A) (x, μ, ν)| ≤
      Cα * Real.exp (-δ * d) * ε * (S.spacing 0 / S.spacing n) ^ 2 ∧
    (plaqDev (K.layerMinimiser hr hG heMc hn Y A) (x, μ, ν) : ℝ) ≤
      K.B₃ * ε' * (S.spacing 0 / S.spacing n) ^ 2

omit [NeZero N] in
/-- The plaquettes of regular data in a set in the layer `n` are plaquettes of `V_n`. -/
theorem plaqDev_le_of_isRegularData {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ}
    {D : DomainSeq S e he R} {hr : G.IsLogRadius r} {W Y : Finset (Site S.size)} {V : Data G S}
    {ε : ℝ} (hV : IsRegularData hr D W V ε) {n : ℕ} {hn : n ≤ S.k}
    (hY : Y ⊆ W ∩ (D.Ω n \ D.Ω (n + 1))) {p : Site (S.cellNum n) × Fin 4 × Fin 4}
    (hp : p ∈ plaquettesIn ((S.cells n hn).pointsIn Y)) : (plaqDev (V n) p : ℝ) ≤ ε := by
  obtain ⟨hlt, hpY⟩ := mem_plaquettesIn.1 hp
  have hcY := Scales.plaqCorners_subset_pointsIn_iff.1 hpY
  have hΩ : ∀ z ∈ Y, z ∈ D.Ω n ∧ z ∉ D.Ω (n + 1) := fun z hz ↦
    mem_sdiff.1 (mem_inter.1 (hY hz)).2
  have h1 := hV n hn p (D.mem_layerPlaquettes.2 ⟨hlt,
    ⟨_, mem_insert_self _ _, (hΩ _ (hcY (mem_insert_self _ _))).1⟩, fun z hz ↦ (hΩ z (hcY hz)).2⟩)
    (hcY.trans (hY.trans inter_subset_left))
  refine (le_of_eq (congrArg _ (plaqDev_congr (eqOnBondsIn_toConfig_iff.2 fun b hb ↦ ?_)))).trans h1
  obtain ⟨hb1, -⟩ := mem_bondsIn.1 hb
  have hb2 := (hΩ _ (CubeGrid.mem_pointsIn.1 (hpY hb1))).1
  cases n with
  | zero => rfl
  | succ n => exact (ite_eq_left (Or.inl hb2)).symm

/-- A minimal configuration for regular data on a support is critical and regular with the constant
`B₃ε`, at the numbers `K` (Core, `thm:minimiser`(i), `thm:support`, `lem:critical`(ii)). -/
theorem IsMinimalOrbit.isCritical_and_mem_regularFields [ConnectedSpace G.carrier]
    {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput}
    (hK : K.IsMinimalOrbit hr hG) {S : Scales} (hSL : S.L = L) {e : ℕ} {he : e ≤ S.mT} {R : ℕ}
    [NeZero R] (D : DomainSeq S e he R) {heM₁ : K.eM₁ ≤ S.mT + S.k}
    (W : D.Support K.eM₁ heM₁ K.R₂) (h1 : K.eM₁ ≤ e)
    (h2 : 27 * (K.R₂ * S.L ^ K.eM₁) ≤ R * S.L ^ e) (hLe : 6 * S.L ≤ R * S.L ^ e)
    (hTen : 10 * S.L ^ K.eM₁ < S.L ^ S.mT) {V : Data G S} {ε : ℝ} (hε : 0 ≤ ε) (hε' : ε ≤ K.a₁v)
    (hV : IsRegularData hr D W.sites V ε) {U : SupportField G W.sites}
    (hU : IsMinimal hr D W.sites hG K.a₀v V U) :
    IsCritical hr D W.sites hG K.a₀v V U ∧ U ∈ regularFields D W.sites hG (K.B₃ * ε) := by
  subst hSL
  have hB0 : 0 < K.B₃ := one_pos.trans_le K.one_le_B₃
  have hBa : K.B₃ * K.a₁v < K.a₀v := by
    have h1 := K.two_mul_B₃_mul_a₁v_le
    have h2 : 0 < K.B₃ * K.a₁v := mul_pos hB0 K.a₁v_pos
    linarith only [h1, h2]
  have h3L := S.three_le_L
  have hKR := K.twentyOne_mul_le_R₂
  have hR2 : 2 ≤ K.R₂ * S.L ^ K.eM₁ :=
    (by omega : 2 ≤ K.R₂).trans (Nat.le_mul_of_pos_right _ (pow_pos S.L_pos _))
  have hO : MinimalOrbit hr D W.sites hG K.a₀v K.a₁v K.B₃ :=
    hK D ⟨rfl, h1, (Nat.le_mul_of_pos_left _ (by norm_num)).trans h2, hTen⟩ heM₁ W
  have hreg := hO.mem_regularFields_of_isMinimal hε hε' hV hU
  exact ⟨hU.isCritical (le_trans (by omega) hLe) (W.supportCollar hR2) K.a₀v_pos
    K.a₀v_le_regAvgSmallConst hBa K.B₃_mul_a₁v_le_criticalMarginConst
    (regularFields_mono (mul_le_mul_of_nonneg_left hε' hB0.le) hreg), hreg⟩

/-- **The numbers of the comparison in the interior of one layer exist** for the numbers `K` of
`thm:minimiser` with `M₁`, `R₂` large and a block size `M_c` large for `K`. -/
theorem exists_isLayerComparisonConstants [ConnectedSpace G.carrier] (hr : G.IsLogRadius r)
    (hG : G.LieInput) (L : ℕ) :
    ∃ e₀ R₀ : ℕ, ∀ K : MinimiserConstants G r L, K.IsMinimalOrbit hr hG → e₀ ≤ K.eM₁ → R₀ ≤ K.R₂ →
      ∃ eMc₀ : ℕ, ∀ eMc : ℕ, eMc₀ ≤ eMc →
        ∃ c Cα δ : ℝ, K.IsLayerComparisonConstants hr hG eMc c Cα δ := by
  obtain ⟨m₁, R₂, Q, a₀, β₀, δ, C, hm₁, -, hR₂, ha₀, hβ₀, hδ, hC, Hcmp⟩ :=
    DomainSeq.exists_comparison_plaqDev_of_dinf (N := N) hG hr L 2
  obtain ⟨Cs, hCs, cs, hcs, Hst⟩ :=
    exists_bondDeviation_fieldAverage_straightExt_le_of_mem_constraintSet_of_subset hr hG
  refine ⟨m₁, R₂ + 1, fun K hK hKe hKR' ↦ ⟨m₁ + Q + K.eM₁ + K.R₂ + 3, fun eMc heMc₀ ↦ ?_⟩⟩
  have hB0 : 0 < K.B₃ := one_pos.trans_le K.one_le_B₃
  have hCs0 : 0 < Cs := one_pos.trans_le hCs
  refine ⟨min (min K.a₁v (a₀ / K.B₃)) (min (β₀ / (Cs * K.B₃)) (cs / K.B₃)), C * (Cs * K.B₃), δ / 2,
    lt_min (lt_min K.a₁v_pos (by positivity)) (lt_min (by positivity) (by positivity)),
    (min_le_left _ _).trans (min_le_left _ _), by positivity, by positivity, ?_⟩
  intro S hSL heMc e he R _ D hle hR heM₁ W V ε hε hεc hV U hU haxU n hn hc Y hY hYW A hA ε' hε'0
    hε'c hAε μ ν x d hd hdist
  have hnum : ∀ {t : ℝ}, t ≤ min (min K.a₁v (a₀ / K.B₃)) (min (β₀ / (Cs * K.B₃)) (cs / K.B₃)) →
      t ≤ K.a₁v ∧ K.B₃ * t ≤ a₀ := fun h ↦ ⟨h.trans ((min_le_left _ _).trans (min_le_left _ _)), by
    rw [mul_comm]
    exact (le_div_iff₀ hB0).1 (h.trans ((min_le_left _ _).trans (min_le_right _ _)))⟩
  obtain ⟨hεa₁, hBε⟩ := hnum hεc
  obtain ⟨hε'a₁, hBε'⟩ := hnum hε'c
  have hβ : Cs * (K.B₃ * ε) ≤ β₀ := by
    rw [← mul_assoc, mul_comm]
    exact (le_div_iff₀ (mul_pos hCs0 hB0)).1
      (hεc.trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hαcs : K.B₃ * ε ≤ cs := by
    rw [mul_comm]
    exact (le_div_iff₀ hB0).1 (hεc.trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hBε0 : 0 ≤ K.B₃ * ε := mul_nonneg hB0.le hε
  -- the sizes
  have h3L := S.three_le_L
  have hLp : 0 < S.L := S.L_pos
  have hKR := K.twentyOne_mul_le_R₂
  have hple : ∀ {a b : ℕ}, a ≤ b → S.L ^ a ≤ S.L ^ b := fun h ↦ Nat.pow_le_pow_right hLp h
  have hMc : K.R₂ * S.L ^ K.eM₁ ≤ S.L ^ eMc := by
    calc K.R₂ * S.L ^ K.eM₁ ≤ S.L ^ K.R₂ * S.L ^ K.eM₁ :=
          Nat.mul_le_mul_right _ (Nat.lt_pow_self (by omega)).le
      _ = S.L ^ (K.R₂ + K.eM₁) := (pow_add _ _ _).symm
      _ ≤ _ := hple (by omega)
  have hTen : 10 * S.L ^ K.eM₁ < S.L ^ S.mT := by
    have h27 : 3 ^ 3 ≤ S.L ^ 3 := Nat.pow_le_pow_left h3L 3
    calc 10 * S.L ^ K.eM₁ < S.L ^ 3 * S.L ^ K.eM₁ :=
          Nat.mul_lt_mul_of_pos_right (by omega) (pow_pos hLp _)
      _ = S.L ^ (3 + K.eM₁) := (pow_add _ _ _).symm
      _ ≤ _ := hple (by omega)
  have hRe : 27 * S.L ^ eMc ≤ R * S.L ^ e := Nat.mul_le_mul hR (hple hle)
  have hLeMc : 6 * S.L ≤ 27 * S.L ^ eMc := by
    have h1 : S.L ≤ S.L ^ eMc := Nat.le_self_pow (by omega) _
    omega
  have hR2 : 2 ≤ K.R₂ * S.L ^ K.eM₁ :=
    (by omega : 2 ≤ K.R₂).trans (Nat.le_mul_of_pos_right _ (pow_pos hLp _))
  -- the set `Y`
  have hYn : (S.cells n hn).IsUnion Y := hY.of_dvd (Scales.grid_side_dvd _ _ (by omega))
  have hYΩ : ∀ z ∈ Y, z ∈ D.Ω n ∧ z ∉ D.Ω (n + 1) := fun z hz ↦
    mem_sdiff.1 (mem_inter.1 (hYW hz)).2
  have hYW' : Y ⊆ W.sites := hYW.trans inter_subset_left
  set M : ℝ := (S.L : ℝ) ^ eMc with hM
  have hM1 : 1 ≤ M := one_le_pow₀ (by exact_mod_cast hLp)
  have hLn : (1 : ℝ) ≤ (S.L : ℝ) ^ n := one_le_pow₀ (by exact_mod_cast hLp)
  -- the minimal sequence of `Y` and its data
  set D' := minimalSeq S eMc 1 Y heMc n hn with hD'
  have hJ : D'.Ω (n + 1) = ∅ := minimalSeq_Ω_succ
  have hΩ : ∀ i, D'.Ω i ⊆ D.Ω i := fun i ↦ by
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · rw [D.Ω_zero]; exact subset_univ _
    rcases Nat.lt_or_ge n i with hni | hni
    · rw [hD', minimalSeq_Ω, minimalΩ_of_lt hni]; exact empty_subset _
    · rw [hD', minimalSeq_Ω_of_le hni]
      exact (minimalDomain_subset hi).trans fun z hz ↦ D.Ω_anti hni (hYΩ z hz).1
  let W' : D'.Support K.eM₁ heM₁ K.R₂ :=
    { sites := Y
      isUnion := hY.of_dvd (Scales.grid_side_dvd _ _ (by omega))
      mem_of_dinf_le := fun z y hy h ↦ by
        rcases Nat.eq_zero_or_pos n with rfl | h1
        · rw [show D'.Ω 1 = ∅ from hJ] at hy
          exact absurd hy (notMem_empty _)
        · exact (minimalSeqSupport (heM₁ := heM₁) (R₂ := K.R₂) (M₁ := 1) (heMc := heMc) (hn := hn)
            (hY.of_dvd (Scales.grid_side_dvd _ _ (by omega))) (hg := by omega)
            (fun _ ↦ hY.of_dvd (Scales.grid_side_dvd _ _ (by omega))) one_pos
            hMc).mem_of_dinf_le z y hy h }
  set V' : Data G S := Data.averages hr (straightExt S n hn A) with hV'def
  have hV' : IsRegularData hr D' Y V' ε' :=
    Scales.PlaqSmallOn.isRegularData_averages_straightExt hr D' hAε hε'0 hYn hJ
  -- the two minimisers
  obtain ⟨hcU, hrU⟩ := hK.isCritical_and_mem_regularFields hSL D W (by omega)
    ((Nat.mul_le_mul_left _ hMc).trans hRe) (hLeMc.trans hRe) hTen hε hεa₁ hV hU
  obtain ⟨hcU', hrU', haxU'⟩ := hK.axialMinimiser_spec hSL D' W' (by omega)
    (Nat.mul_le_mul_left _ hMc) hLeMc hTen hε'0 hε'a₁ hV'
  have hm₁k : m₁ ≤ S.mT + S.k := hKe.trans heM₁
  let Wm : D'.Support m₁ hm₁k (R₂ + 1) :=
    { sites := Y
      isUnion := W'.isUnion.of_dvd (Scales.grid_side_dvd _ _ hKe)
      mem_of_dinf_le := fun x y hy h ↦ W'.mem_of_dinf_le x y hy
        (h.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul hKR' (hple hKe)))) }
  -- the averages of `U` are near the data
  have hdiff : ∀ i (hi : i ≤ S.k), ∀ b ∈ D'.layerBonds i hi, (S.cells i hi).centre b.2 ∈ Y →
      (S.cells i hi).centre (b.2 + unit _ b.1) ∈ Y →
      ‖((fieldAverage S hr i hi (U.extend V.background) b.1 b.2 : GLN) : Mat) -
        (V' i b.1 b.2 : GLN)‖ ≤ Cs * (K.B₃ * ε) := fun i hi b hb h1 h2 ↦ by
    have hin := DomainSeq.le_of_mem_layerBonds hJ hb
    rw [hV'def, Data.averages_apply_of_le hr _ hi]
    exact (bondDeviation_le_ofReal_iff_norm_sub_le (mul_nonneg hCs0.le hBε0)).1
      (Hst .mean D hBε0 hαcs _ ⟨hrU, hcU.1.2⟩ haxU hn hYn hYW hA hin b h1 h2)
  -- a point outside `Ω_n(Y)` is near the complement of `Y`
  have hdeep : ∀ z ∉ D'.Ω n, ∃ y ∉ Y, (dinf z y : ℝ) ≤ 20 * M * (S.L : ℝ) ^ n := fun z hz ↦ by
    rw [hD', minimalSeq_Ω_of_le le_rfl] at hz
    obtain ⟨y, hy, hyz⟩ := exists_dinf_le_of_notMem_minimalDomain hc hz
    refine ⟨y, mem_compl.1 hy, ?_⟩
    rw [dinf_comm, hM]
    exact_mod_cast hyz.trans (minimalDepth_le_twenty_mul (Nat.one_le_pow _ _ hLp) n)
  have hLn0 : (0 : ℝ) < (S.L : ℝ) ^ n := one_pos.trans_le hLn
  have hdL : 0 ≤ d * (S.L : ℝ) ^ n := mul_nonneg hd hLn0.le
  have hML : (S.L : ℝ) ^ n ≤ M * (S.L : ℝ) ^ n := le_mul_of_one_le_left hLn0.le hM1
  have hcor : plaqCorners x μ ν ⊆ Y ∩ D'.Ω n := fun w hw ↦ by
    refine mem_inter.2 ⟨by_contra fun h ↦ ?_, by_contra fun h ↦ ?_⟩
    · have h1 := hdist w hw w h
      rw [dinf_self, Nat.cast_zero] at h1
      linarith only [h1, hdL, hML, hLn0]
    · obtain ⟨y, hy, hwy⟩ := hdeep w h
      have h1 := hdist w hw y hy
      linarith only [h1, hwy, hdL, hML, hLn0]
  -- the comparison at `p`
  have hcmp := Hcmp hSL ((Nat.mul_le_mul_left 10 (hple hKe)).trans_lt hTen) D D' (by omega)
    (by omega) (((Nat.lt_pow_self (by omega : 1 < S.L)).le.trans
      (hple (by omega : R₂ ≤ eMc - m₁))).trans (Nat.le_mul_of_pos_left _ (by omega)))
    (le_trans (by omega) (hLeMc.trans hRe)) hΩ (W.supportCollar hR2) Wm hYW' hcU
    (regularFields_mono hBε hrU) haxU hcU'
    (regularFields_mono hBε' hrU')
    haxU' (mul_nonneg hCs0.le hBε0) hβ hdiff hJ μ ν x n hn hcor d hd
    fun _ w hw i hi b hb h1 h2 hne ↦ by
      have hin := DomainSeq.le_of_mem_layerBonds hJ hb
      rcases hin.eq_or_lt with rfl | hin
      · refine absurd ?_ hne
        rw [hV'def, Data.averages_apply_of_le hr _ hi, fieldAverage_straightExt_self]
        exact (hcU.1.2 i hi b (D.mem_layerBonds.2 ⟨Or.inl (hYΩ _ h1).1, (hYΩ _ h1).2,
          (hYΩ _ h2).2⟩) (hYW' h1) (hYW' h2)).trans
          (hA b (mem_bondsIn.2 ⟨CubeGrid.mem_pointsIn.2 h1, CubeGrid.mem_pointsIn.2 h2⟩))
      · obtain ⟨y, hy, hby⟩ := hdeep _ fun h ↦ (D'.mem_layerBonds.1 hb).2.1 (D'.Ω_anti hin h)
        have h3 := hdist w hw y hy
        have h4 : (dinf w y : ℝ) ≤ dinf w ((S.cells i hi).centre b.2) +
            dinf ((S.cells i hi).centre b.2) y := by exact_mod_cast dinf_triangle _ _ _
        linarith only [h3, h4, hby, hML]
  refine ⟨?_, plaqDev_extend_le_of_mem_regularFields D' hG (mul_nonneg hB0.le hε'0) hrU'
    V'.background hn hcor⟩
  rw [abs_sub_comm]
  exact hcmp.trans_eq (by ring)

variable {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput} {eMc : ℕ}
  {c Cα δ : ℝ}

/-- **Two minimal configurations with the same data in one layer** (Core,
`lem:component-configurations`, "The plaquettes"): let `U₁`, `U₂` be minimal configurations in the
axial gauge of two sequences on two supports, for data regular with a constant `ε ≤ c`, and `Y` a
union of cubes of the side `M_c a_n` which lies in the layer `n` of both, with the same data on the
bonds of `T^{(n)}` in `Y`.  At a plaquette whose corners have the distance `(d + 22 M_c) a_n` at least
from the complement of `Y`, their plaquettes differ in size by at most
`2 Cα e^{-δd} ε (a₀/a_n)²`. -/
theorem IsLayerComparisonConstants.abs_sub_le (H : K.IsLayerComparisonConstants hr hG eMc c Cα δ)
    {S : Scales} (hSL : S.L = L) {e₁ e₂ : ℕ} {he₁ : e₁ ≤ S.mT} {he₂ : e₂ ≤ S.mT} {R₁ R₂ : ℕ}
    [NeZero R₁] [NeZero R₂] {D₁ : DomainSeq S e₁ he₁ R₁} {D₂ : DomainSeq S e₂ he₂ R₂}
    (hle₁ : eMc ≤ e₁) (hle₂ : eMc ≤ e₂) (hR₁ : 27 ≤ R₁) (hR₂ : 27 ≤ R₂)
    {heM₁ : K.eM₁ ≤ S.mT + S.k} (W₁ : D₁.Support K.eM₁ heM₁ K.R₂)
    (W₂ : D₂.Support K.eM₁ heM₁ K.R₂) {V₁ V₂ : Data G S} {ε : ℝ} (hε : 0 ≤ ε) (hεc : ε ≤ c)
    (hV₁ : IsRegularData hr D₁ W₁.sites V₁ ε) (hV₂ : IsRegularData hr D₂ W₂.sites V₂ ε)
    {U₁ : SupportField G W₁.sites} {U₂ : SupportField G W₂.sites}
    (hU₁ : IsMinimal hr D₁ W₁.sites hG K.a₀v V₁ U₁) (hU₂ : IsMinimal hr D₂ W₂.sites hG K.a₀v V₂ U₂)
    (hax₁ : D₁.IsAxialGaugeOn W₁.sites (TransportRule.mean S hr hG) hr V₁ U₁)
    (hax₂ : D₂.IsAxialGaugeOn W₂.sites (TransportRule.mean S hr hG) hr V₂ U₂) {n : ℕ} (hn : n ≤ S.k)
    {hc : eMc + n ≤ S.mT + S.k} {Y : Finset (Site S.size)} (hY : (S.grid (eMc + n) hc).IsUnion Y)
    (hY₁ : Y ⊆ W₁.sites ∩ (D₁.Ω n \ D₁.Ω (n + 1))) (hY₂ : Y ⊆ W₂.sites ∩ (D₂.Ω n \ D₂.Ω (n + 1)))
    (hV : EqOnBondsIn ((S.cells n hn).pointsIn Y) (V₂ n) (V₁ n)) (μ ν : Fin 4) (x : Site S.size)
    {d : ℝ} (hd : 0 ≤ d) (hdist : ∀ w ∈ plaqCorners x μ ν, ∀ z ∉ Y,
      (d + 22 * (S.L : ℝ) ^ eMc) * (S.L : ℝ) ^ n ≤ dinf w z) :
    |(plaqDev (U₂.extend V₂.background) (x, μ, ν) : ℝ) -
        plaqDev (U₁.extend V₁.background) (x, μ, ν)| ≤
      2 * (Cα * Real.exp (-δ * d) * ε * (S.spacing 0 / S.spacing n) ^ 2) := by
  have hA : S.PlaqSmallOn n hn Y ε (V₁ n) := fun p hp ↦ plaqDev_le_of_isRegularData hV₁ hY₁ hp
  have h₁ := (H.2.2.2.2 hSL (hle₁.trans he₁) D₁ hle₁ hR₁ W₁ hε hεc hV₁ U₁ hU₁ hax₁ hn hY hY₁
    (fun _ _ ↦ rfl) hε hεc hA μ ν x hd hdist).1
  have h₂ := (H.2.2.2.2 hSL (hle₁.trans he₁) D₂ hle₂ hR₂ W₂ hε hεc hV₂ U₂ hU₂ hax₂ hn hY hY₂
    hV hε hεc hA μ ν x hd hdist).1
  rw [abs_sub_comm] at h₁
  exact (_root_.abs_sub_le _ _ _).trans ((add_le_add h₂ h₁).trans_eq (two_mul _).symm)

end CoreLean.WilsonLoop.MinimiserConstants

end

end
