import CoreLean.RetainedLandauGaugeGreen
import CoreLean.RetainedLandauGaugeInitialScale
import CoreLean.RetainedLandauGaugeSecondOrder

/-! The Green estimate for a form with exterior Dirichlet bonds. -/

namespace CoreLean.RetainedGauge

open Lattices SeqDom SequenceAverages SequenceOperators PairConcrete WalkLocal WalkBridge
open SFBounds BlockFormDirichlet BlockFormDirichlet.LayerBump CompressedInverse SequenceIndex
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {S : SeqDom}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Cfg" => Config N (SequenceAverages.N0 S)
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "logUnit" => (fun W : Matˣ => LogM (W : Mat))

set_option maxHeartbeats 1600000 in
-- Apply the compressed inverse only to the form it supports.
/-- Absorption for an ambient form after the exterior field and its source
have been estimated. -/
theorem gauge_ambient_field_norm_of_source {G : GaugeGroup N} (hG : G.LieInput)
    {ΩD : Set (Tor (ellT S.L S.mT))} {U : Cfg} {r B M t E F : ℝ}
    (hgreen : RetainedGlobalGreenClaims hG ΩD U r B)
    (hInv : RetainedPropagatorInvertible hG ΩD U)
    (hr : 0 ≤ r) (hB : 0 ≤ B) (hM : 0 ≤ M) (hE : 0 ≤ E) (hF : 0 ≤ F)
    (hsmall : B * t ≤ 1 / 4) (A : Forms)
    (hSource :
      landauValueNorm (fun _ => 1) (-3)
        (DeltaAD S hG (fun _ => True) logUnit U 1 (S.ef ⁻¹' ΩD) (aC_ne S) A) ≤
        M + t * landauFieldNorm U (fun _ => 1) A)
    (hExterior :
      landauFieldNorm U (fun _ => 1) (A - piF1 hG (S.ef ⁻¹' ΩD) A) ≤ F)
    (hExteriorSource :
      landauValueNorm (fun _ => 1) (-3)
        (DeltaAD S hG (fun _ => True) logUnit U 1 (S.ef ⁻¹' ΩD) (aC_ne S)
          (A - piF1 hG (S.ef ⁻¹' ΩD) A)) ≤ E) :
    landauFieldNorm U (fun _ => 1) A ≤ 2 * (B * (M + E) + F) := by
  let D := S.ef ⁻¹' ΩD
  let Δ := DeltaAD S hG (fun _ => True) logUnit U 1 D (aC_ne S)
  let P := piF1 hG D
  let w : Bp S → ℝ := fun _ => 1
  let A₀ := P A
  let A₁ := A - A₀
  let n := landauFieldNorm U w A
  have hSplit : A = A₀ + A₁ := by unfold A₁; abel
  have hSourceSplit : Δ A₀ = Δ A - Δ A₁ := by
    rw [show A₁ = A - A₀ from rfl, map_sub]
    abel
  have hPsource : landauValueNorm w (-3) (Δ A₀) ≤ M + t * n + E := by
    apply landauValueNorm_le
    intro μ x
    let k := landauSiteWeight w x * vectorBlockSpacing S x ^ (-(-3 : ℝ))
    have hk : 0 ≤ k :=
      mul_nonneg zero_le_one (Real.rpow_nonneg (vectorBlockSpacing_pos S x).le _)
    change k * ‖Δ A₀ μ x‖ ≤ _
    rw [hSourceSplit]
    change k * ‖Δ A μ x - Δ A₁ μ x‖ ≤ _
    calc
      _ ≤ k * (‖Δ A μ x‖ + ‖Δ A₁ μ x‖) := mul_le_mul_of_nonneg_left (norm_sub_le _ _) hk
      _ = k * ‖Δ A μ x‖ + k * ‖Δ A₁ μ x‖ := by rw [mul_add]
      _ ≤ _ := add_le_add ((landauValue_sample_le w (-3) (Δ A) μ x).trans hSource)
        ((landauValue_sample_le w (-3) (Δ A₁) μ x).trans hExteriorSource)
  have hLeft := cinv_T_P (T := Δ) (piF1_idem hG D) hInv.2.2 A
  change GsD S hG (fun _ => True) logUnit U 1 D (aC_ne S) (Δ A₀) = A₀ at hLeft
  have hw : landauWeightOfRate (r / 8) w := by
    refine ⟨fun _ => zero_lt_one, fun y z => ?_⟩
    simpa only [w, mul_one] using
      Real.one_le_exp_iff.2 (mul_nonneg (div_nonneg hr (by norm_num)) (dB_nonneg S y z))
  have hA₀ := retained_pair_green_field_norm hG hgreen w hw (Δ A₀)
  rw [hLeft] at hA₀
  have hNorm : n ≤ landauFieldNorm U w A₀ + landauFieldNorm U w A₁ := by
    calc
      n = landauFieldNorm U w (A₀ + A₁) := congrArg (landauFieldNorm U w) hSplit
      _ ≤ _ := landauFieldNorm_add_le U w (fun _ => zero_le_one) A₀ A₁
  have h := hNorm.trans (add_le_add (hA₀.trans (mul_le_mul_of_nonneg_left hPsource hB)) hExterior)
  have hn := landauFieldNorm_nonneg U w (fun _ => zero_le_one) A
  have hAbs := mul_le_mul_of_nonneg_right hsmall hn
  have hME := mul_nonneg hB (add_nonneg hM hE)
  change n ≤ _
  nlinarith only [h, hAbs, hME, hF, hn]

set_option maxHeartbeats 1600000 in
-- Any stencil meeting an exterior bond is at the initial scale.
/-- The relative-average values control the exterior part of the form and
its first differences in the unweighted norms. -/
theorem gauge_exterior_field_norm {G : GaugeGroup N} (hG : G.LieInput)
    {ΩD : Set (Tor (ellT S.L S.mT))} (hWide : S.IsWide ΩD)
    (U : Cfg) (hU : LatticeKappa.IsGField G U)
    (A : Forms) (hA : ∀ μ x, A μ x ∈ G.lieC)
    {M : ℝ} (hM : 0 ≤ M)
    (hAverage : ∀ c : SequenceIndex.LBond S, c.ac * ‖relativeAverage S U A c‖ ≤ M) :
    landauFieldNorm U (fun _ => 1) (A - piF1 hG (S.ef ⁻¹' ΩD) A) ≤ 2 * M := by
  let a := a0 S
  let D := S.ef ⁻¹' ΩD
  let Z := A - piF1 hG D A
  have ha : 0 < a := a0_pos S
  have hZero {μ : Fin 4} {x : Site (SequenceAverages.N0 S)} (hx : x ∈ bondsOf D μ) :
      Z μ x = 0 := by
    simp only [Z, Pi.sub_apply, piF1, LinearMap.coe_mk, AddHom.coe_mk,
      Set.indicator_of_mem hx, RelativeAverage.piProj_self hG (hA μ x), sub_self]
  have hFine (μ : Fin 4) (x : Site (SequenceAverages.N0 S)) : a * ‖Z μ x‖ ≤ M := by
    by_cases hx : x ∈ bondsOf D μ
    · rw [hZero hx, norm_zero, mul_zero]
      exact hM
    · have hOut : S.ef x ∉ ΩD ∨ S.ef (x + unit _ μ) ∉ ΩD := not_and_or.mp hx
      simp only [Z, Pi.sub_apply, piF1, LinearMap.coe_mk, AddHom.coe_mk,
        Set.indicator_of_notMem hx, sub_zero]
      exact gauge_exterior_field_bound hWide U A hAverage μ x hOut
  have hNear {x y : Site (SequenceAverages.N0 S)} (hx : S.ef x ∉ S.Γ 0)
      (hy : dist (S.ef x) (S.ef y) ≤ 2 * a) : y ∈ D := by
    by_contra h
    have hy' : dist (S.ef x) (S.ef y) ≤ 2 * sp S.L S.k 0 := by
      simpa only [sp, pow_zero, one_mul] using hy
    exact hx (S.wide_domain_i hWide (S.ef_mem_TL0 x) (Or.inr ⟨S.ef y, h, hy'⟩)).1
  have hStep (x : Site (SequenceAverages.N0 S)) (μ : Fin 4) :
      dist (S.ef x) (S.ef (x + unit _ μ)) ≤ a := by
    rw [SFBounds.ef_add_unit]
    simpa only [a, sp, pow_zero, one_mul] using S.dist_bend 0 (S.ef x) μ
  have hSelf (x : Site (SequenceAverages.N0 S)) : dist (S.ef x) (S.ef x) ≤ 2 * a := by
    rw [dist_self]
    positivity
  have hInside {x : Site (SequenceAverages.N0 S)} (hx : S.ef x ∉ S.Γ 0) (μ : Fin 4) :
      Z μ x = 0 :=
    hZero ⟨hNear hx (hSelf x), hNear hx ((hStep x μ).trans (by linarith))⟩
  have hInsideNext {x : Site (SequenceAverages.N0 S)} (hx : S.ef x ∉ S.Γ 0)
      (μ ν : Fin 4) : Z μ (x + unit _ ν) = 0 := by
    refine hZero ⟨hNear hx ((hStep x ν).trans (by linarith)), hNear hx ?_⟩
    exact (dist_triangle _ (S.ef (x + unit _ ν)) _).trans
      (by linarith [hStep x ν, hStep (x + unit _ ν) μ])
  have hVal (μ : Fin 4) (x : Site (SequenceAverages.N0 S)) :
      vectorBlockSpacing S x * ‖Z μ x‖ ≤ M := by
    by_cases hx : S.ef x ∈ S.Γ 0
    · rw [spacing_of_zero_layer hx]
      exact hFine μ x
    · rw [hInside hx, norm_zero, mul_zero]
      exact hM
  have hDiff (ν μ : Fin 4) (x : Site (SequenceAverages.N0 S)) :
      vectorBlockSpacing S x ^ 2 * ‖Dfw (aC S) U ν (Z μ) x‖ ≤ 2 * M := by
    by_cases hx : S.ef x ∈ S.Γ 0
    · rw [spacing_of_zero_layer hx]
      have hn : ‖aC S‖ = a := by change ‖(a : ℂ)‖ = a; simp [ha.le]
      rw [Dfw, norm_smul, norm_inv, hn, ← mul_assoc,
        show a ^ 2 * a⁻¹ = a by field_simp]
      have h := norm_sub_le (Ad (U ν x) (Z μ (x + unit _ ν))) (Z μ x)
      rw [GaugeGroup.opNorm_Ad (hU ν x)] at h
      refine (mul_le_mul_of_nonneg_left h ha.le).trans ?_
      rw [mul_add]
      exact (add_le_add (hFine μ _) (hFine μ _)).trans_eq (by ring)
    · rw [Dfw, hInside hx μ, hInsideNext hx μ ν]
      simp only [Ad, mul_zero, zero_mul, sub_self, smul_zero, norm_zero]
      positivity
  change landauFieldNorm U (fun _ => 1) Z ≤ _
  apply max_le
  · apply landauValueNorm_le
    intro μ x
    simp only [landauSiteWeight, one_mul, neg_neg, Real.rpow_one]
    exact (hVal μ x).trans (by linarith)
  · apply landauValueNorm_le
    intro i x
    simp only [landauSiteWeight, one_mul, neg_neg, Real.rpow_ofNat]
    exact hDiff i.1 i.2 x

/-- Higher layer rows vanish on the exterior field, so the scale-zero
rows give its constraint-source bound. -/
theorem gauge_exterior_constraint_bound {G : GaugeGroup N} (hG : G.LieInput)
    {ΩD : Set (Tor (ellT S.L S.mT))} (hWide : WideDom S (S.ef ⁻¹' ΩD))
    (hRM : 4 * S.L ≤ S.R * S.L ^ S.mM)
    (U : Cfg) (A : Forms) (hA : ∀ μ x, A μ x ∈ G.lieC) {M C_Q : ℝ} (hM : 0 ≤ M)
    (hLocal : RetainedAverageLocalBounds S U C_Q)
    (hExterior : landauFieldNorm U (fun _ => 1) (A - piF1 hG (S.ef ⁻¹' ΩD) A) ≤ M) :
    let Z := A - piF1 hG (S.ef ⁻¹' ΩD) A
    ∀ μ x, vectorBlockSpacing S x ^ 3 *
      ‖constraintOp S (fun _ => True) logUnit U 1 Z μ x‖ ≤ 16 * N * C_Q * (S.L : ℝ) ^ 3 * M := by
  intro Z
  apply constraintOp_order_three U Z hLocal (by exact_mod_cast hRM) hM
  intro c
  by_cases hc : c.scale = 0
  · have hq := Qseq_scale_zero S (fun _ => True) logUnit U Z c hc
    have ha : c.ac = a0 S := by
      simp only [LBond.ac, show c.val.1 = 0 from hc, sp, pow_zero, one_mul]
    rw [hq, ha]
    let x := crd S 0 c.val.2.1
    have hx : S.ef x ∈ S.Ω 0 := by rw [S.Ω_zero]; exact Set.mem_univ _
    have hs : a0 S ≤ vectorBlockSpacing S x := by
      have hs := regional_spacing_le (Nat.zero_le S.k) hx
      simpa only [sp, pow_zero, one_mul] using hs
    exact (mul_le_mul_of_nonneg_right hs (norm_nonneg _)).trans
      (gauge_field_norm_pointwise U Z hExterior c.val.2.2 x).1
  · have hv (b : Site (SequenceAverages.N0 S) × Fin 4) (hb : b ∈ layerAverageSupport S c) :
        ‖Z b.2 b.1‖ ≤ 0 := by
      have h := (Finset.mem_filter.1 hb).2
      have hDom : b.1 ∈ bondsOf (S.ef ⁻¹' ΩD) b.2 := by
        have hBox := rowBox_subset_wide hWide hRM c (Nat.pos_of_ne_zero hc)
        exact ⟨hBox (Xc_subset_rowBox S c h.1), hBox (Xc_subset_rowBox S c h.2)⟩
      simp only [Z, Pi.sub_apply, piF1, LinearMap.coe_mk, AddHom.coe_mk,
        Set.indicator_of_mem hDom, RelativeAverage.piProj_self hG (hA b.2 b.1), sub_self, norm_zero]
      rfl
    have hQ := hLocal.sup_bound Z c 0 le_rfl hv
    rw [mul_zero] at hQ
    exact ((mul_le_mul_of_nonneg_left hQ c.ac_pos.le).trans_eq (mul_zero _)).trans hM

set_option maxHeartbeats 1800000 in
-- The divergence of the exterior form can meet only the finest layer.
/-- The gradient of the Dirichlet truncation of the exterior divergence. -/
theorem gauge_exterior_truncated_divergence_bound {G : GaugeGroup N} (hG : G.LieInput)
    {ΩD : Set (Tor (ellT S.L S.mT))} (hWide : S.IsWide ΩD)
    {U : Cfg} (hU : LatticeKappa.IsGField G U)
    (A : Forms) (hA : ∀ μ x, A μ x ∈ G.lieC) {d : ℝ} (hd : 0 ≤ d)
    (hDiv : ∀ x, vectorBlockSpacing S x ^ 2 *
      ‖Ds1 (aC S) U (A - piF1 hG (S.ef ⁻¹' ΩD) A) x‖ ≤ d)
    (hLie : ∀ x, Ds1 (aC S) U (A - piF1 hG (S.ef ⁻¹' ΩD) A) x ∈ G.lieC)
    (μ : Fin 4) (x : Site (SequenceAverages.N0 S)) :
    vectorBlockSpacing S x ^ 3 *
      ‖Dfw (aC S) U μ (piF0 hG (S.ef ⁻¹' ΩD)
        (Ds1 (aC S) U (A - piF1 hG (S.ef ⁻¹' ΩD) A))) x‖ ≤ 2 * d := by
  let D := S.ef ⁻¹' ΩD
  let a := a0 S
  let Z := A - piF1 hG D A
  let f := Ds1 (aC S) U Z
  let g := piF0 hG D f
  let y := x + unit (SequenceAverages.N0 S) μ
  have ha : 0 < a := a0_pos S
  have hZero {ν x'} (hx' : x' ∈ bondsOf D ν) : Z ν x' = 0 := by
    simp only [Z, Pi.sub_apply, piF1, LinearMap.coe_mk, AddHom.coe_mk,
      Set.indicator_of_mem hx', RelativeAverage.piProj_self hG (hA ν x'), sub_self]
  have hNear {z w : Site (SequenceAverages.N0 S)} (hz : S.ef z ∉ S.Γ 0)
      (hw : dist (S.ef z) (S.ef w) ≤ 2 * a) : w ∈ D := by
    by_contra hw'
    exact hz (S.wide_domain_i hWide (S.ef_mem_TL0 z)
      (Or.inr ⟨S.ef w, hw', by simpa only [sp, pow_zero, one_mul] using hw⟩)).1
  have hStep (z : Site (SequenceAverages.N0 S)) (ν : Fin 4) :
      dist (S.ef z) (S.ef (z + unit _ ν)) ≤ a := by
    rw [SFBounds.ef_add_unit]
    simpa only [a, sp, pow_zero, one_mul] using S.dist_bend 0 (S.ef z) ν
  have hBack (z : Site (SequenceAverages.N0 S)) (ν : Fin 4) :
      dist (S.ef z) (S.ef (z - unit _ ν)) ≤ a := by
    have h := hStep (z - unit (SequenceAverages.N0 S) ν) ν
    rw [sub_add_cancel, dist_comm] at h
    exact h
  have hFzero {z w : Site (SequenceAverages.N0 S)} (hz : S.ef z ∉ S.Γ 0)
      (hw : dist (S.ef z) (S.ef w) ≤ a) : f w = 0 := by
    have hwD := hNear hz (hw.trans (by linarith))
    change (∑ ν, Dbw (aC S) U ν (Z ν) w) = 0
    apply Finset.sum_eq_zero
    intro ν _
    have hbwd := hNear hz ((dist_triangle _ (S.ef w) _).trans (by linarith [hBack w ν]))
    have hfwd := hNear hz ((dist_triangle _ (S.ef w) _).trans (by linarith [hStep w ν]))
    rw [Dbw, hZero ⟨hbwd, by simpa only [sub_add_cancel] using hwD⟩,
      hZero ⟨hwD, hfwd⟩]
    simp [Ad]
  have hGle (z : Site (SequenceAverages.N0 S)) : ‖g z‖ ≤ ‖f z‖ := by
    by_cases hz : z ∈ D
    · have hf : f z ∈ G.lieC := hLie z
      simp only [g, piF0, LinearMap.coe_mk, AddHom.coe_mk, Set.indicator_of_mem hz,
        RelativeAverage.piProj_self hG hf, le_refl]
    · simp only [g, piF0, LinearMap.coe_mk, AddHom.coe_mk, Set.indicator_of_notMem hz,
        norm_zero, norm_nonneg]
  change vectorBlockSpacing S x ^ 3 * ‖Dfw (aC S) U μ g x‖ ≤ _
  by_cases hx : S.ef x ∈ S.Γ 0
  · have hg (z : Site (SequenceAverages.N0 S)) : a ^ 2 * ‖g z‖ ≤ d := by
      calc
        _ ≤ vectorBlockSpacing S z ^ 2 * ‖f z‖ := mul_le_mul
          (pow_le_pow_left₀ ha.le (a0_le_correctionSpacing S z) 2) (hGle z)
          (norm_nonneg _) (sq_nonneg _)
        _ ≤ _ := hDiv z
    have hn : ‖aC S‖ = a := by change ‖(a : ℂ)‖ = a; simp [ha.le]
    rw [spacing_of_zero_layer hx, Dfw, norm_smul, norm_inv, hn, ← mul_assoc]
    change a ^ 3 * a⁻¹ * ‖Ad (U μ x) (g y) - g x‖ ≤ _
    rw [show a ^ 3 * a⁻¹ = a ^ 2 by field_simp]
    have h := norm_sub_le (Ad (U μ x) (g y)) (g x)
    rw [GaugeGroup.opNorm_Ad (hU μ x)] at h
    refine (mul_le_mul_of_nonneg_left h (sq_nonneg _)).trans ?_
    rw [mul_add]
    linarith only [hg y, hg x]
  · have hf₀ : f x = 0 := hFzero hx (by rw [dist_self]; exact ha.le)
    have hf₁ : f y = 0 := hFzero hx (hStep x μ)
    have hgZero {z} (hz : f z = 0) : g z = 0 :=
      norm_eq_zero.mp (le_antisymm ((hGle z).trans_eq (by rw [hz, norm_zero])) (norm_nonneg _))
    change _ * ‖(aC S)⁻¹ • (Ad (U μ x) (g y) - g x)‖ ≤ _
    simp only [hgZero hf₀, hgZero hf₁, Ad, mul_zero, zero_mul, sub_self, smul_zero, norm_zero]
    positivity

/-- The weighted source bound contributed by the exterior field. -/
def exteriorSourceCoefficient (L N : ℕ) (B C_Q : ℝ) : ℝ :=
  (L : ℝ) ^ 3 * (18 + 252 * ((N : ℝ) * Real.sqrt N) + 16 * N * C_Q) +
    (2 + B) * (4 * (L : ℝ) ^ 2)

set_option maxHeartbeats 2400000 in
-- Combine the local Hessian, the scalar projection, and the constraint rows.
theorem gauge_exterior_source_bound {G : GaugeGroup N} (hG : G.LieInput)
    {ΩD : Set (Tor (ellT S.L S.mT))} (hWide : S.IsWide ΩD)
    (hWideF : WideDom S (S.ef ⁻¹' ΩD))
    (hRM : 4 * S.L ≤ S.R * S.L ^ S.mM)
    (hRM' : 8 * (S.L : ℝ) ^ 2 ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (hComplex : G.carrier ≤ G.complexified)
    (U : Cfg) (A : Forms) (hA : ∀ μ x, A μ x ∈ G.lieC)
    {α₀ M C_Q r B : ℝ} (hα₀ : 0 ≤ α₀) (hα₀₁ : α₀ ≤ 1)
    (hSmall : α₀ ≤ 1 / (48 * Real.sqrt N)) (hM : 0 ≤ M) (hr : 0 ≤ r)
    (hU : RegularField S hG U α₀)
    (hLocal : RetainedAverageLocalBounds S U C_Q)
    (hGreen : RetainedGlobalGreenClaims hG ΩD U r B)
    (hExterior : landauFieldNorm U (fun _ => 1) (A - piF1 hG (S.ef ⁻¹' ΩD) A) ≤ M) :
    landauValueNorm (fun _ => 1) (-3)
      (DeltaAD S hG (fun _ => True) logUnit U 1 (S.ef ⁻¹' ΩD) (aC_ne S)
        (A - piF1 hG (S.ef ⁻¹' ΩD) A)) ≤ exteriorSourceCoefficient S.L N B C_Q * M := by
  let D := S.ef ⁻¹' ΩD
  let Z := A - piF1 hG D A
  let L := (S.L : ℝ)
  let w : Bp S → ℝ := fun _ => 1
  let f := Ds1 (aC S) U Z
  let P := PsD S hG (fun _ => True) logUnit U 1 D
  let d := 4 * L ^ 2 * M
  have hd : 0 ≤ d := by dsimp only [d]; positivity
  have hLieZ (μ : Fin 4) (x : Site (SequenceAverages.N0 S)) : Z μ x ∈ G.lieC := by
    by_cases hx : x ∈ bondsOf D μ
    · rw [show Z μ x = 0 by
        simp only [Z, Pi.sub_apply, piF1, LinearMap.coe_mk, AddHom.coe_mk,
          Set.indicator_of_mem hx, RelativeAverage.piProj_self hG (hA μ x), sub_self]]
      exact (G.lieCSubmodule hG).zero_mem
    · simpa only [Z, Pi.sub_apply, piF1, LinearMap.coe_mk, AddHom.coe_mk,
        Set.indicator_of_notMem hx, sub_zero] using hA μ x
  have hAt μ x := gauge_field_norm_pointwise U Z hExterior μ x
  obtain ⟨hLie, hDiv⟩ := gauge_divergence_weighted hG hU.1 hComplex hRM' Z hLieZ
    (fun μ ν x => (hAt μ x).2 ν)
  have hw : landauWeightOfRate (r / 8) w := by
    refine ⟨fun _ => zero_lt_one, fun y z => ?_⟩
    simpa only [w, mul_one] using
      Real.one_le_exp_iff.2 (mul_nonneg (div_nonneg hr (by norm_num)) (dB_nonneg S y z))
  have hInput : RetainedWeightedValueBound w (-2) (fun _ : Unit => f) d := by
    apply (retained_pair_disc_weighted_value_iff w (-2) _ d).2
    intro _ z
    simpa only [retainedAverageFineWeight, w, one_mul, neg_neg, Real.rpow_ofNat] using hDiv z
  have hOutput := (hGreen.scalar w hw (-2) (by norm_num) f d hd hLie hInput).2.2.2.2
  rw [show (-2 : ℝ) - 1 = -3 by norm_num] at hOutput
  apply landauValueNorm_le
  intro μ x
  let a := vectorBlockSpacing S x
  let j := S.toDomSeq.sc x
  let s := sp S.L S.k (j - 1)
  have ha := (vectorBlockSpacing_pos S x).le
  have hs : 0 < s := Lattices.sp_pos S.Lpos _
  have hj : j ≤ S.k := S.toDomSeq.sc_le x
  have hx : S.ef x ∈ S.Ω j := S.ef_mem_sc x
  have hj' : j - 1 ≤ S.k := (Nat.sub_le j 1).trans hj
  have hSize (z : Site (SequenceAverages.N0 S)) (hz : S.ef z ∈ S.Ω (j - 1)) :
      s ≤ vectorBlockSpacing S z := regional_spacing_le hj' hz
  have hVal ν z (hz : S.ef z ∈ S.Ω (j - 1)) : ‖Z ν z‖ ≤ M / s :=
    (le_div_iff₀ hs).2 (by
      rw [mul_comm]
      exact (mul_le_mul_of_nonneg_right (hSize z hz) (norm_nonneg _)).trans (hAt ν z).1)
  have hDiff ν κ z (hz : S.ef z ∈ S.Ω (j - 1)) :
      ‖Dfw (aC S) U κ (Z ν) z‖ ≤ M / s ^ 2 :=
    (le_div_iff₀ (pow_pos hs 2)).2 (by
      rw [mul_comm]
      exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hs.le (hSize z hz) 2)
        (norm_nonneg _)).trans ((hAt ν z).2 κ))
  have hScale : a ≤ L * s := by
    have h := S.sp_mono (show j ≤ j - 1 + 1 by omega)
    rw [SeqDom.sp_succ] at h
    simpa only [a, s, L, vectorBlockSpacing, j, sp, mul_comm] using h
  have hH := (gauge_curvature_terms_at hG hRM U Z hα₀ hSmall hU hj hx μ hVal).1
  have hD := norm_DsD_le (aC S) U Z μ x (m₁ := M / s ^ 2)
    (fun ν _ X => by
      rw [GaugeGroup.opNorm_Ad (LatticeKappa.IsGField.val_mem hU.1 _)]
      linarith only [norm_nonneg X])
    (fun ν _ z hz => by
      have h := current_stencil_in_previous_domain hRM hj hx μ ν hz
      exact ⟨hDiff μ ν z h.1, hDiff ν μ z h.1⟩)
  have hFine : ‖aC S‖ = a0 S := by simp [aC, (a0_pos S).le]
  -- The previous-domain bound controls first differences, but the outer
  -- derivative of the exterior form acts only at the fine scale.
  have hDweighted : a ^ 3 * ‖Ds2 (aC S) U (D1 (aC S) U Z) μ x‖ ≤ L ^ 3 * (18 * M) := by
    by_cases hx₀ : S.ef x ∈ S.Γ 0
    · have hj₀ : j = 0 := by
        by_contra! hn
        exact hx₀.2 (S.Ω_anti (show 1 ≤ j by omega) hx)
      have hs₀ : s = a0 S := by simp [s, hj₀, sp]
      rw [hFine, hs₀] at hD
      have hL : 1 ≤ L := by dsimp only [L]; exact_mod_cast S.Lpos
      calc
        _ ≤ a0 S ^ 3 * (18 * (a0 S)⁻¹ * (M / a0 S ^ 2)) := by
          rw [show a = a0 S from spacing_of_zero_layer hx₀]
          exact mul_le_mul_of_nonneg_left hD (pow_nonneg (a0_pos S).le 3)
        _ = 18 * M := by field_simp [(a0_pos S).ne']
        _ ≤ _ := le_mul_of_one_le_left (by positivity) (one_le_pow₀ hL)
    · have hNear {z : Site (SequenceAverages.N0 S)}
          (hz : dist (S.ef x) (S.ef z) ≤ 2 * a0 S) : z ∈ D := by
        by_contra hn
        exact hx₀ (S.wide_domain_i hWide (S.ef_mem_TL0 x)
          (Or.inr ⟨S.ef z, hn, by simpa only [sp, pow_zero, one_mul] using hz⟩)).1
      have hStep (z : Site (SequenceAverages.N0 S)) (ν : Fin 4) :
          dist (S.ef z) (S.ef (z + unit _ ν)) ≤ a0 S := by
        rw [SFBounds.ef_add_unit]
        simpa only [sp, pow_zero, one_mul] using S.dist_bend 0 (S.ef z) ν
      have hSupp {ν z} (hz : z ∈ bondsOf D ν) : Z ν z = 0 := by
        simp only [Z, Pi.sub_apply, piF1, LinearMap.coe_mk, AddHom.coe_mk,
          Set.indicator_of_mem hz, RelativeAverage.piProj_self hG (hA ν z), sub_self]
      have hD1 (ν : Fin 4) (z : Site (SequenceAverages.N0 S))
          (h₀ : dist (S.ef x) (S.ef z) ≤ a0 S)
          (h₁ : dist (S.ef x) (S.ef (z + unit _ ν + unit _ μ)) ≤ 2 * a0 S) :
          D1 (aC S) U Z ν μ z = 0 := by
        have hz0 := hNear (h₀.trans (by linarith [a0_pos S]))
        have hz1 := hNear ((dist_triangle _ (S.ef z) _).trans (by linarith [hStep z ν]))
        have hz2 := hNear ((dist_triangle _ (S.ef z) _).trans (by linarith [hStep z μ]))
        have hz3 := hNear h₁
        rw [D1, Dfw, Dfw, hSupp ⟨hz0, hz2⟩, hSupp ⟨hz0, hz1⟩, hSupp ⟨hz1, hz3⟩,
          hSupp ⟨hz2, by simpa only [add_right_comm z] using hz3⟩]
        simp [Ad]
      have h0 (ν : Fin 4) : D1 (aC S) U Z ν μ x = 0 :=
        hD1 ν x (by simpa using (a0_pos S).le)
          ((dist_triangle _ (S.ef (x + unit _ ν)) _).trans
            (by linarith only [hStep x ν, hStep (x + unit _ ν) μ]))
      have h1 (ν : Fin 4) : D1 (aC S) U Z ν μ (x - unit _ ν) = 0 :=
        hD1 ν _ (by
          have h := hStep (x - unit (SequenceAverages.N0 S) ν) ν
          rw [sub_add_cancel, dist_comm] at h
          exact h)
          (by rw [sub_add_cancel]; linarith [hStep x μ, a0_pos S])
      have hzero : Ds2 (aC S) U (D1 (aC S) U Z) μ x = 0 := by
        change (∑ ν, if ν ≠ μ then Dbw (aC S) U ν (D1 (aC S) U Z ν μ) x else 0) = 0
        refine Finset.sum_eq_zero fun ν _ => ?_
        simp [Dbw, h0 ν, h1 ν, Ad]
      rw [hzero, norm_zero, mul_zero]
      positivity
  have hHweighted : a ^ 3 * ‖hessOp' (aC S) hG U Z μ x‖ ≤
      L ^ 3 * (252 * ((N : ℝ) * Real.sqrt N) * M) := by
    let K := 252 * ((N : ℝ) * Real.sqrt N)
    calc
      _ ≤ (L * s) ^ 3 * (K * α₀ * M / s ^ 3) :=
        mul_le_mul (pow_le_pow_left₀ ha hScale 3) hH (norm_nonneg _) (by positivity)
      _ = L ^ 3 * (K * α₀ * M) := by field_simp
      _ ≤ _ := by
        have hK : 0 ≤ K := by dsimp only [K]; positivity
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hK hα₀₁) hM) (by positivity)
  have hQ := gauge_exterior_constraint_bound hG hWideF hRM U A hA hM hLocal hExterior μ x
  have hF := gauge_exterior_truncated_divergence_bound hG hWide hU.1 A hA hd hDiv hLie μ x
  have hP := (retained_pair_disc_weighted_value_iff w (-3) _ (B * d)).1 hOutput μ x
  rw [D0L_apply] at hP
  have hP' : a ^ 3 * ‖Dfw (aC S) U μ (P f) x‖ ≤ B * d := by
    simpa only [a, retainedAverageFineWeight, w, one_mul, neg_neg, Real.rpow_ofNat, D0] using hP
  have hProjected : a ^ 3 * ‖Dfw (aC S) U μ (RsD S hG (fun _ => True) logUnit U 1 D f) x‖ ≤
      2 * d + B * d := by
    change a ^ 3 * ‖D0L (aC S) U (RsD S hG (fun _ => True) logUnit U 1 D f) μ x‖ ≤ _
    change a ^ 3 * ‖D0L (aC S) U (piF0 hG D f - P f) μ x‖ ≤ _
    rw [map_sub]
    simp only [Pi.sub_apply, D0L_apply, D0]
    refine (mul_le_mul_of_nonneg_left (norm_sub_le _ _) (pow_nonneg ha 3)).trans ?_
    rw [mul_add]
    exact add_le_add hF hP'
  simp only [landauSiteWeight, one_mul, neg_neg, Real.rpow_ofNat]
  change a ^ 3 * ‖(Ds2 (aC S) U (D1 (aC S) U Z) μ x +
    hessOp' (aC S) hG U Z μ x + Dfw (aC S) U μ
      (RsD S hG (fun _ => True) logUnit U 1 D f) x) +
      constraintOp S (fun _ => True) logUnit U 1 Z μ x‖ ≤ _
  calc
    _ ≤ L ^ 3 * (18 * M) + L ^ 3 * (252 * ((N : ℝ) * Real.sqrt N) * M) +
        (2 * d + B * d) + 16 * N * C_Q * L ^ 3 * M := by
      refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) (pow_nonneg ha 3)).trans ?_
      rw [mul_add]
      refine add_le_add ?_ hQ
      refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) (pow_nonneg ha 3)).trans ?_
      rw [mul_add]
      refine add_le_add ?_ hProjected
      exact (mul_le_mul_of_nonneg_left (norm_add_le _ _) (pow_nonneg ha 3)).trans
        (by rw [mul_add]; exact add_le_add hDweighted hHweighted)
    _ = _ := by dsimp only [exteriorSourceCoefficient, L, d]; ring

end

end CoreLean.RetainedGauge
