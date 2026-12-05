import CoreLean.RetainedLandauGaugeFirstOrder
import CoreLean.RetainedLandauGaugeRemainder

/-! The projected divergence in the second-order Landau estimate. -/

namespace CoreLean.RetainedGauge

open Lattices SeqDom SequenceAverages SequenceOperators PairConcrete WalkLocal WalkBridge
open SFBounds CompressedInverse
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {S : SeqDom}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Cfg" => Config N (SequenceAverages.N0 S)
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "logUnit" => (fun W : Matˣ => LogM (W : Mat))

/-- The weighted divergence and its Lie-space membership for the real base. -/
theorem gauge_divergence_weighted {G : GaugeGroup N} (hG : G.LieInput)
    {U₀ : Cfg} (hU : LatticeKappa.IsGField G U₀)
    (hComplex : G.carrier ≤ G.complexified)
    (hRM : 8 * (S.L : ℝ) ^ 2 ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (A : Forms) (hA : ∀ μ x, A μ x ∈ G.lieC)
    {d : ℝ} (hGrad : ∀ μ ν x,
      vectorBlockSpacing S x ^ 2 * ‖Dfw (aC S) U₀ ν (A μ) x‖ ≤ d) :
    (∀ x, Ds1 (aC S) U₀ A x ∈ G.lieC) ∧
      ∀ x, vectorBlockSpacing S x ^ 2 * ‖Ds1 (aC S) U₀ A x‖ ≤ 4 * (S.L : ℝ) ^ 2 * d := by
  refine ⟨?_, ?_⟩
  · intro x
    let p := G.lieCSubmodule hG
    change (∑ i, Dbw (aC S) U₀ i (A i) x) ∈ p
    refine p.sum_mem fun i _ => ?_
    rw [Dbw_eq_neg_Ad_Dfw]
    refine p.neg_mem (GaugeGroup.Ad_mem_lieC hG (G.complexified.inv_mem (hComplex (hU i _))) ?_)
    exact p.smul_mem _ (p.sub_mem (GaugeGroup.Ad_mem_lieC hG (hComplex (hU i _)) (hA i _)) (hA i _))
  · intro x
    have hL : (0 : ℝ) < S.L := by exact_mod_cast S.Lpos
    let β := d / (S.L : ℝ) ^ 2
    have hScale : (S.L : ℝ) ^ 2 * β = d := by
      dsimp only [β]
      field_simp [hL.ne']
    have h := correctionInputDivergence_bound S U₀ A hRM
      (fun μ y => G.unitary _ (hU μ y)) (β := β) (by simpa only [hScale] using hGrad) x
    exact h.trans_eq (by
      calc
        4 * (S.L : ℝ) ^ 4 * β = 4 * (S.L : ℝ) ^ 2 * ((S.L : ℝ) ^ 2 * β) := by ring
        _ = _ := by rw [hScale])

set_option maxHeartbeats 1200000 in
-- Evaluate the projected divergence at the two retained endpoints.
/-- The Landau condition identifies the second difference \(DD^*A\)
on retained bonds with the gradient of the scalar projection. -/
theorem gauge_divergence_gradient_at {G : GaugeGroup N} (hG : G.LieInput)
    {ΩD : Set (Tor (ellT S.L S.mT))} {U₀ : Cfg} {r B d : ℝ}
    (hGreen : RetainedGlobalGreenClaims hG ΩD U₀ r B) (hr : 0 ≤ r) (hd : 0 ≤ d)
    (A : Forms) (hGauge : InLandauGauge S hG ΩD U₀ A)
    (hDivergence : ∀ x, Ds1 (aC S) U₀ A x ∈ G.lieC)
    (hBound : ∀ x, vectorBlockSpacing S x ^ 2 * ‖Ds1 (aC S) U₀ A x‖ ≤ d)
    (μ : Fin 4) (x : Fine) (hx : S.ef x ∈ ΩD)
    (hy : S.ef (x + unit _ μ) ∈ ΩD) :
    vectorBlockSpacing S x ^ 3 * ‖Dfw (aC S) U₀ μ (Ds1 (aC S) U₀ A) x‖ ≤ B * d := by
  let D := S.ef ⁻¹' ΩD
  let P := PsD S hG (fun _ => True) logUnit U₀ 1 D
  let f := Ds1 (aC S) U₀ A
  let w : Bp S → ℝ := fun _ => 1
  have hw : landauWeightOfRate (r / 8) w := by
    refine ⟨fun _ => zero_lt_one, fun y z => ?_⟩
    simpa only [w, mul_one] using
      Real.one_le_exp_iff.2 (mul_nonneg (div_nonneg hr (by norm_num)) (dB_nonneg S y z))
  have hP : piF0 hG D f = P f := by
    change (piF0 hG D - P) f = 0 at hGauge
    exact sub_eq_zero.mp hGauge
  have hPoint (z : Fine) (hz : S.ef z ∈ ΩD) : f z = P f z := by
    have hz' : z ∈ D := hz
    have h := congrFun hP z
    have hf : f z ∈ G.lieC := hDivergence z
    simpa only [piF0, LinearMap.coe_mk, AddHom.coe_mk, Set.indicator_of_mem hz',
      RelativeAverage.piProj_self hG hf] using h
  have hInput : RetainedWeightedValueBound w (-2) (fun _ : Unit => f) d := by
    apply (retained_pair_disc_weighted_value_iff w (-2) _ d).2
    intro _ z
    simpa only [retainedAverageFineWeight, w, one_mul, neg_neg, Real.rpow_ofNat] using hBound z
  have hOutput := (hGreen.scalar w hw (-2) (by norm_num) f d hd hDivergence hInput).2.2.2.2
  rw [show (-2 : ℝ) - 1 = -3 by norm_num] at hOutput
  have h := (retained_pair_disc_weighted_value_iff w (-3) _ (B * d)).1 hOutput μ x
  have hDiff : Dfw (aC S) U₀ μ f x = Dfw (aC S) U₀ μ (P f) x := by
    simp only [Dfw, hPoint x hx, hPoint (x + unit _ μ) hy]
  rw [D0L_apply] at h
  change vectorBlockSpacing S x ^ 3 * ‖Dfw (aC S) U₀ μ f x‖ ≤ _
  rw [hDiff]
  simpa only [retainedAverageFineWeight, w, one_mul, neg_neg, Real.rpow_ofNat, D0] using h

/-- On the initial layer the physical field weight is the fine spacing. -/
theorem spacing_of_zero_layer {x : Fine} (hx : S.ef x ∈ S.Γ 0) :
    vectorBlockSpacing S x = a0 S := by
  have hsc : S.toDomSeq.sc x = 0 := by
    by_contra! h
    exact hx.2 (S.Ω_anti (show 1 ≤ S.toDomSeq.sc x by omega) (S.ef_mem_sc x))
  simp only [vectorBlockSpacing, hsc, pow_zero, mul_one]

set_option maxHeartbeats 1200000 in
-- Outside the retained bonds the wide-domain geometry puts both sites at scale zero.
/-- The projected gradient estimate, extended to all fine bonds by the
scale-zero bound at exterior and crossing bonds. -/
theorem gauge_divergence_gradient_wide {G : GaugeGroup N} (hG : G.LieInput)
    {ΩD : Set (Tor (ellT S.L S.mT))} {U₀ : Cfg} {r B d : ℝ}
    (hWide : S.IsWide ΩD) (hU : LatticeKappa.IsGField G U₀)
    (hGreen : RetainedGlobalGreenClaims hG ΩD U₀ r B) (hr : 0 ≤ r) (hd : 0 ≤ d)
    (A : Forms) (hGauge : InLandauGauge S hG ΩD U₀ A)
    (hDivergence : ∀ x, Ds1 (aC S) U₀ A x ∈ G.lieC)
    (hBound : ∀ x, vectorBlockSpacing S x ^ 2 * ‖Ds1 (aC S) U₀ A x‖ ≤ d)
    (μ : Fin 4) (x : Fine) :
    vectorBlockSpacing S x ^ 3 * ‖Dfw (aC S) U₀ μ (Ds1 (aC S) U₀ A) x‖ ≤ max B 2 * d := by
  let y := x + unit (SequenceAverages.N0 S) μ
  by_cases hb : S.ef x ∈ ΩD ∧ S.ef y ∈ ΩD
  · exact (gauge_divergence_gradient_at hG hGreen hr hd A hGauge hDivergence hBound
      μ x hb.1 hb.2).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hd)
  have hDist : dist (S.ef x) (S.ef y) ≤ 2 * sp S.L S.k 0 := by
    dsimp only [y]
    rw [SFBounds.ef_add_unit]
    linarith only [S.dist_bend 0 (S.ef x) μ, (Lattices.sp_pos (k := S.k) S.Lpos 0).le]
  have hsc : S.ef x ∈ S.Γ 0 ∧ S.ef y ∈ S.Γ 0 := by
    rcases not_and_or.mp hb with hx | hy
    · exact ⟨(S.wide_domain_i hWide (S.ef_mem_TL0 x) (Or.inl hx)).1,
        (S.wide_domain_i hWide (S.ef_mem_TL0 y)
          (Or.inr ⟨S.ef x, hx, by simpa only [dist_comm] using hDist⟩)).1⟩
    · exact ⟨(S.wide_domain_i hWide (S.ef_mem_TL0 x) (Or.inr ⟨S.ef y, hy, hDist⟩)).1,
        (S.wide_domain_i hWide (S.ef_mem_TL0 y) (Or.inl hy)).1⟩
  have hx := spacing_of_zero_layer hsc.1
  have hy := spacing_of_zero_layer hsc.2
  let f := Ds1 (aC S) U₀ A
  have ha := a0_pos S
  have hnx : a0 S ^ 2 * ‖f x‖ ≤ d := by simpa only [hx] using hBound x
  have hny : a0 S ^ 2 * ‖f y‖ ≤ d := by simpa only [hy] using hBound y
  have hn : ‖aC S‖ = a0 S := by
    rw [aC, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha]
  rw [hx]
  change a0 S ^ 3 * ‖Dfw (aC S) U₀ μ f x‖ ≤ _
  rw [Dfw, norm_smul, norm_inv, hn, ← mul_assoc]
  change a0 S ^ 3 * (a0 S)⁻¹ * ‖Ad (U₀ μ x) (f y) - f x‖ ≤ _
  rw [show a0 S ^ 3 * (a0 S)⁻¹ = a0 S ^ 2 by field_simp]
  have ht := norm_sub_le (Ad (U₀ μ x) (f y)) (f x)
  rw [GaugeGroup.opNorm_Ad (hU μ x)] at ht
  refine (mul_le_mul_of_nonneg_left ht (sq_nonneg _)).trans ?_
  rw [mul_add]
  exact (add_le_add hny hnx).trans (by
    have h := mul_le_mul_of_nonneg_right (le_max_right B (2 : ℝ)) hd
    linarith only [h])

/-- The common coefficient for the regional bounds given the first-order coefficient. -/
def aprioriRegionalCoefficient (L N : ℕ) (B K : ℝ) : ℝ :=
  max K ((L : ℝ) ^ 3 * (3 + 3 * (512 * N) * K + 60 * Real.sqrt N) +
    max B 2 * (4 * (L : ℝ) ^ 2 * K))

/-- The four regional bounds sampled at sites of the prescribed set. -/
def RegionalGaugeBoundsOn (F : Set Fine) (U : Cfg) (A : Forms) (K : ℝ) : Prop :=
  ∀ j ≤ S.k, ∀ μ x, S.ef x ∈ S.Ω j → x ∈ F →
    let a := sp S.L S.k j
    a * ‖A μ x‖ ≤ K ∧
      (∀ ν : Fin 4, a^2 * ‖Dfw (aC S) U ν (A μ) x‖ ≤ K) ∧
      a^3 * ‖Ds2 (aC S) U (D1 (aC S) U A) μ x‖ ≤ K ∧
      a^3 * ‖Lap (aC S) U (A μ) x‖ ≤ K

/-- The first-order Landau estimate and local stencil bounds imply
the four regional estimates on the prescribed set. -/
theorem gauge_apriori_regional_from_stencil {G : GaugeGroup N} (hG : G.LieInput)
    (hGc : IsClosed G.mats) (hconn : IsConnected (G.carrier : Set Matˣ))
    (hRM' : 8 * (S.L : ℝ) ^ 2 ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    {ΩD : Set (Tor (ellT S.L S.mT))} (hWide : S.IsWide ΩD)
    (U₀ : Cfg) (A : Forms) (F : Set Fine) (hA : ∀ μ x, A μ x ∈ G.lieC)
    {α₀ α₁ α₂ r B K : ℝ} (hα₀ : 0 ≤ α₀) (hα₁ : 0 ≤ α₁) (hα₂ : 0 ≤ α₂)
    (hα₂' : α₂ ≤ 1)
    (hQuad : (4 * (512 * N : ℝ)) * (α₀ + α₂) * α₂ ≤ α₀ + α₁)
    (hr : 0 ≤ r) (hK : 0 ≤ K)
    (hU₀ : LatticeKappa.IsGField G U₀)
    (hGauge : InLandauGauge S hG ΩD U₀ A)
    (hGreen : RetainedGlobalGreenClaims hG ΩD U₀ r B)
    (hFirst : landauFieldNorm U₀ (fun _ => 1) A ≤ K * (α₀ + α₁))
    (hStencil : ∀ μ x, x ∈ F →
      let s := sp S.L S.k (S.toDomSeq.sc x - 1)
      ‖Ds2 (aC S) U₀ (D1 (aC S) U₀ A) μ x‖ ≤
        (2 * α₀ + 512 * N * (3 * α₂ * (K * (α₀ + α₁)) + 3 * α₂ * α₀ + α₂^3)) / s^3 ∧
      ‖Kop (aC S) U₀ A μ x‖ ≤ 60 * Real.sqrt N * α₀ * α₂ / s^3) :
    RegionalGaugeBoundsOn F U₀ A (aprioriRegionalCoefficient S.L N B K * (α₀ + α₁)) := by
  let ε := α₀ + α₁
  let L := (S.L : ℝ)
  let C₈ := (512 : ℝ) * N
  let d := K * ε
  let C_D := L ^ 3 * (3 + 3 * C₈ * K)
  let C_K := L ^ 3 * (60 * Real.sqrt N)
  let C_P := max B 2 * (4 * L ^ 2 * K)
  let C_L := C_D + C_K + C_P
  have hε : 0 ≤ ε := add_nonneg hα₀ hα₁
  have hd : 0 ≤ d := mul_nonneg hK hε
  have hL : 0 ≤ L := Nat.cast_nonneg _
  have h₈ : 0 ≤ C₈ := by dsimp only [C₈]; positivity
  have hFirstAt (μ : Fin 4) (x : Fine) := gauge_field_norm_pointwise U₀ A hFirst μ x
  have hGrad : ∀ μ ν x, vectorBlockSpacing S x ^ 2 * ‖Dfw (aC S) U₀ ν (A μ) x‖ ≤ d :=
    fun μ ν x => (hFirstAt μ x).2 ν
  have hComplex := AverageHolo.carrier_le_complexified G hGc hconn
  obtain ⟨hDiv, hDivBound⟩ := gauge_divergence_weighted hG hU₀ hComplex hRM' A hA hGrad
  have hRemainder : C₈ * (3 * α₀ * α₂ + α₂ ^ 3) ≤ ε := by
    have hCube : α₂ ^ 3 ≤ α₂ ^ 2 := by
      simpa only [← pow_succ, mul_one] using mul_le_mul_of_nonneg_left hα₂' (sq_nonneg α₂)
    have h₁ := mul_le_mul_of_nonneg_left hCube h₈
    have h₂ := mul_nonneg h₈ (mul_nonneg hα₀ hα₂)
    have h₃ := mul_nonneg h₈ (sq_nonneg α₂)
    have hq : 4 * C₈ * (α₀ + α₂) * α₂ ≤ ε := hQuad
    nlinarith only [h₁, h₂, h₃, hq]
  have hTerms (μ : Fin 4) (x : Fine) (hx : x ∈ F) :
      vectorBlockSpacing S x ^ 3 * ‖Ds2 (aC S) U₀ (D1 (aC S) U₀ A) μ x‖ ≤ C_D * ε ∧
      vectorBlockSpacing S x ^ 3 * ‖Kop (aC S) U₀ A μ x‖ ≤ C_K * ε := by
    let j := S.toDomSeq.sc x
    let s := sp S.L S.k (j - 1)
    let a := vectorBlockSpacing S x
    have hs : 0 < s := Lattices.sp_pos S.Lpos _
    have ha : a ≤ L * s := by
      have h := S.sp_mono (show j ≤ (j - 1) + 1 by omega)
      rw [SeqDom.sp_succ] at h
      simpa only [vectorBlockSpacing, a, j, s, sp, mul_comm] using h
    have liftBound (M : ℝ) (hM : 0 ≤ M) {Y : Mat} (hY : ‖Y‖ ≤ M / s ^ 3) :
        a ^ 3 * ‖Y‖ ≤ L ^ 3 * M := by
      calc
        _ ≤ (L * s) ^ 3 * (M / s ^ 3) := mul_le_mul
          (pow_le_pow_left₀ (vectorBlockSpacing_pos S x).le ha 3) hY
          (norm_nonneg _) (by positivity)
        _ = _ := by field_simp
    obtain ⟨hCur,hKop⟩ := hStencil μ x hx
    change ‖Ds2 (aC S) U₀ (D1 (aC S) U₀ A) μ x‖ ≤
      (2 * α₀ + C₈ * (3 * α₂ * d + 3 * α₂ * α₀ + α₂^3)) / s^3 at hCur
    have hCurBound : 2 * α₀ + C₈ * (3 * α₂ * d + 3 * α₀ * α₂ + α₂ ^ 3) ≤
        (3 + 3 * C₈ * K) * ε := by
      have h := mul_le_mul_of_nonneg_left (mul_le_of_le_one_left hd hα₂')
        (mul_nonneg (show (0 : ℝ) ≤ 3 by norm_num) h₈)
      dsimp only [d] at h
      dsimp only [ε] at h hRemainder ⊢
      nlinarith only [h, hRemainder, hα₁]
    have hCur' := liftBound _ (by positivity) hCur
    have hKop' := liftBound _ (by positivity) hKop
    have hCold := mul_le_mul_of_nonneg_left hCurBound (pow_nonneg hL 3)
    have hKold : α₀ * α₂ ≤ ε :=
      (mul_le_of_le_one_right hα₀ hα₂').trans (le_add_of_nonneg_right hα₁)
    refine ⟨hCur'.trans (by simpa only [C_D, C₈, mul_assoc, mul_left_comm, mul_comm] using hCold), ?_⟩
    have h := mul_le_mul_of_nonneg_left hKold (show 0 ≤ C_K by dsimp only [C_K]; positivity)
    refine hKop'.trans ?_
    dsimp only [C_K] at h ⊢
    convert h using 1
    ring
  have hLap (μ : Fin 4) (x : Fine) (hx : x ∈ F) :
      vectorBlockSpacing S x ^ 3 * ‖Lap (aC S) U₀ (A μ) x‖ ≤ C_L * ε := by
    let a := vectorBlockSpacing S x
    let X := Ds2 (aC S) U₀ (D1 (aC S) U₀ A) μ x
    let Y := Dfw (aC S) U₀ μ (Ds1 (aC S) U₀ A) x
    let Z := Kop (aC S) U₀ A μ x
    have he : Lap (aC S) U₀ (A μ) x = X + Y - Z := by
      change _ = X + Y - (X + Y - _)
      abel
    obtain ⟨hX, hZ⟩ := hTerms μ x hx
    have hY := gauge_divergence_gradient_wide hG hWide hU₀ hGreen hr
      (show 0 ≤ 4 * L ^ 2 * d by positivity) A hGauge hDiv hDivBound μ x
    have hY' : a ^ 3 * ‖Y‖ ≤ C_P * ε := hY.trans_eq (by dsimp only [d, C_P]; ring)
    have hAdd : ‖X + Y‖ ≤ ‖X‖ + ‖Y‖ := norm_add_le _ _
    have hSub : ‖X + Y - Z‖ ≤ ‖X + Y‖ + ‖Z‖ := norm_sub_le _ _
    rw [he]
    calc
      _ ≤ a ^ 3 * (‖X‖ + ‖Y‖ + ‖Z‖) := mul_le_mul_of_nonneg_left
        (hSub.trans (add_le_add hAdd le_rfl)) (pow_nonneg (vectorBlockSpacing_pos S x).le 3)
      _ = a ^ 3 * ‖X‖ + a ^ 3 * ‖Y‖ + a ^ 3 * ‖Z‖ := by simp only [mul_add]
      _ ≤ C_D * ε + C_P * ε + C_K * ε := add_le_add (add_le_add hX hY') hZ
      _ = _ := by dsimp only [C_L]; ring
  let B₂ := aprioriRegionalCoefficient S.L N B K
  have hK2 : K ≤ B₂ := le_max_left _ _
  have hL2 : C_L ≤ B₂ := by
    have he : C_L = L ^ 3 * (3 + 3 * C₈ * K + 60 * Real.sqrt N) + C_P := by
      dsimp only [C_L, C_D, C_K]
      ring
    rw [he]
    exact le_max_right _ _
  have hD2 : C_D ≤ B₂ := by
    refine le_trans ?_ hL2
    have h₁ : 0 ≤ C_K := by dsimp only [C_K]; positivity
    have h₂ : 0 ≤ C_P := by dsimp only [C_P]; positivity
    dsimp only [C_L]
    linarith only [h₁, h₂]
  intro j hj μ x hx hxF
  have hs := regional_spacing_le hj hx
  have ha := (Lattices.sp_pos (k := S.k) S.Lpos j).le
  dsimp only
  refine ⟨?_, fun ν => ?_, ?_, ?_⟩
  · exact (mul_le_mul_of_nonneg_right hs (norm_nonneg _)).trans
      ((hFirstAt μ x).1.trans (mul_le_mul_of_nonneg_right hK2 hε))
  · exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ha hs 2) (norm_nonneg _)).trans
      (((hFirstAt μ x).2 ν).trans (mul_le_mul_of_nonneg_right hK2 hε))
  · exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ha hs 3) (norm_nonneg _)).trans
      ((hTerms μ x hxF).1.trans (mul_le_mul_of_nonneg_right hD2 hε))
  · exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ha hs 3) (norm_nonneg _)).trans
      ((hLap μ x hxF).trans (mul_le_mul_of_nonneg_right hL2 hε))

/-- The first-order bound implies all four regional estimates in the Landau gauge. -/
theorem gauge_apriori_regional_of_first_order {G : GaugeGroup N} (hG : G.LieInput)
    (hGc : IsClosed G.mats) (hconn : IsConnected (G.carrier : Set Matˣ))
    (hRM : 4 * S.L ≤ S.R * S.L ^ S.mM)
    (hRM' : 8 * (S.L : ℝ) ^ 2 ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    {ΩD : Set (Tor (ellT S.L S.mT))} (hWide : S.IsWide ΩD)
    (U₀ : Cfg) (A : Forms) (hA : ∀ μ x, A μ x ∈ G.lieC)
    {α₀ α₁ α₂ r B K : ℝ} (hα₀ : 0 ≤ α₀) (hα₁ : 0 ≤ α₁) (hα₂ : 0 ≤ α₂)
    (hSmall₀ : α₀ ≤ 1 / (48 * Real.sqrt N))
    (hSmall₂ : α₂ ≤ min 1 (1 / (48 * Real.sqrt N)))
    (hQuad : (4 * (512 * N : ℝ)) * (α₀ + α₂) * α₂ ≤ α₀ + α₁)
    (hr : 0 ≤ r) (hK : 0 ≤ K)
    (hU₀ : RegularField S hG U₀ α₀)
    (hMoved : RegularField S hG (AverageHolo.moveC U₀ (aC S • A)) α₀)
    (hGauge : InLandauGauge S hG ΩD U₀ A)
    (hVal : ∀ j ≤ S.k, ∀ μ x, S.ef x ∈ S.Ω j → sp S.L S.k j * ‖A μ x‖ ≤ α₂)
    (hGreen : RetainedGlobalGreenClaims hG ΩD U₀ r B)
    (hFirst : landauFieldNorm U₀ (fun _ => 1) A ≤ K * (α₀ + α₁)) :
    RegionalGaugeBounds S U₀ A (aprioriRegionalCoefficient S.L N B K * (α₀ + α₁)) := by
  have hd : 0 ≤ K * (α₀ + α₁) := mul_nonneg hK (add_nonneg hα₀ hα₁)
  have hReg := gauge_apriori_regional_from_stencil hG hGc hconn hRM' hWide U₀ A Set.univ hA
    hα₀ hα₁ hα₂ (hSmall₂.trans (min_le_left _ _)) hQuad hr hK hU₀.1 hGauge hGreen hFirst
    (by
      intro μ x _
      let j := S.toDomSeq.sc x
      let s := sp S.L S.k (j - 1)
      have hj : j ≤ S.k := S.toDomSeq.sc_le x
      have hPrev : j - 1 ≤ S.k := (Nat.sub_le j 1).trans hj
      have hx : S.ef x ∈ S.Ω j := S.ef_mem_sc x
      have hs : 0 < s := Lattices.sp_pos S.Lpos _
      have hVal' (κ : Fin 4) (y : Fine) (hy : S.ef y ∈ S.Ω (j - 1)) : ‖A κ y‖ ≤ α₂ / s :=
        (le_div_iff₀ hs).2 (by rw [mul_comm]; exact hVal _ hPrev κ y hy)
      have hDiff (κ ρ : Fin 4) (y : Fine) (hy : S.ef y ∈ S.Ω (j - 1)) :
          ‖Dfw (aC S) U₀ κ (A ρ) y‖ ≤ (K * (α₀ + α₁)) / s^2 := by
        apply (le_div_iff₀ (pow_pos hs 2)).2
        rw [mul_comm]
        exact (mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ hs.le (regional_spacing_le hPrev hy) 2) (norm_nonneg _)).trans
          ((gauge_field_norm_pointwise U₀ A hFirst ρ y).2 κ)
      exact ⟨current_second_difference_at hG hGc hconn hRM U₀ A hA
          hα₀ hα₂ hd hSmall₀ (hSmall₂.trans (min_le_right _ _)) hU₀ hMoved hj hx μ hVal' hDiff,
        (gauge_curvature_terms_at hG hRM U₀ A hα₀ hSmall₀ hU₀ hj hx μ hVal').2⟩)
  exact fun j hj μ x hx => hReg j hj μ x hx (Set.mem_univ _)

end

end CoreLean.RetainedGauge
