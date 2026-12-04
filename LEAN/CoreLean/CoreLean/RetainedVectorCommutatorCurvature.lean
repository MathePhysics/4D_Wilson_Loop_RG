import CoreLean.RetainedVectorCommutatorGeometry
import CoreLean.WalkVecCurv

/-! The scaled plaquette bound and the curvature row of the vector commutator. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom SequenceAverages PairConcrete SFBounds SFBox WalkCommutators
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {S : SeqDom} {N : ℕ} [NeZero N]
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Forms" => Form1 N (SequenceAverages.N0 S)

set_option maxHeartbeats 900000 in
-- Relate the chart product to its plaquette at the original configuration.
/-- Smallness on the four plaquette bonds gives the scaled curvature
estimate used in the vector commutator. -/
theorem retained_vector_commutator_plaquette {G : GaugeGroup N} (hG : G.LieInput)
    (U : Config N (SequenceAverages.N0 S)) {j : ℕ} {Q : Set Fine} {α α' c : ℝ}
    (hα : 0 ≤ α) (hα' : 0 ≤ α') (hSmall : SmallOn G S j Q U α α')
    (hSum : α + α' ≤ c) (hc : 640 * c ≤ 1)
    (i k : Fin 4) (x : Fine) (hx : x ∈ Q) (hi : x + unit _ i ∈ Q)
    (hk : x + unit _ k ∈ Q) (hik : x + unit _ i + unit _ k ∈ Q) :
    ‖((plaq U i k x : Matˣ) : Mat) - 1‖ ≤
      1 / 16 * (a0 S / sp S.L S.k j)^2 := by
  have hc0 : 0 ≤ c := (add_nonneg hα hα').trans hSum
  obtain ⟨B, u, hu, _, hChart, hVal, hDiff⟩ :=
    small_field_B G hG hα hα' (hSum.trans (by linarith only [hc])) hSmall
  let K : ℝ := (S.L : ℝ)^j
  let r := K⁻¹
  have hL : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have hK : 1 ≤ K := one_le_pow₀ hL
  have hK0 : 0 < K := zero_lt_one.trans_le hK
  have hr : 0 ≤ r := inv_nonneg.mpr hK0.le
  have hr1 : r ≤ 1 := inv_le_one_of_one_le₀ hK
  have hki : x + unit _ k + unit _ i ∈ Q := by
    rwa [add_right_comm]
  have hB (μ : Fin 4) (z : Fine) (hz : z ∈ Q) (hz' : z + unit _ μ ∈ Q) :
      ‖B μ z‖ ≤ 9 * c * r := by
    change ‖B μ z‖ ≤ 9 * c / K
    apply (le_div_iff₀ hK0).mpr
    rw [mul_comm]
    exact (hVal μ z hz hz').trans (mul_le_mul_of_nonneg_left hSum (by norm_num))
  have hS (μ ν : Fin 4) (z : Fine) (hz : z ∈ Q) (hzμ : z + unit _ μ ∈ Q)
      (hzν : z + unit _ ν ∈ Q) (hz' : z + unit _ μ + unit _ ν ∈ Q) :
      ‖B ν (z + unit _ μ) - B ν z‖ ≤ 18 * c * r^2 := by
    rw [show r^2 = (K^2)⁻¹ by rw [inv_pow], ← div_eq_mul_inv]
    apply (le_div_iff₀ (pow_pos hK0 2)).mpr
    rw [mul_comm]
    exact (hDiff μ ν z hz hzν hzμ hz').trans (mul_le_mul_of_nonneg_left hSum (by norm_num))
  let Y₁ := B i x
  let Y₂ := B k (x + unit _ i)
  let Y₃ := -B i (x + unit _ k)
  let Y₄ := -B k x
  have hSumDiff : ‖Y₁ + Y₂ + Y₃ + Y₄‖ ≤ 36 * c * r^2 := by
    have he : Y₁ + Y₂ + Y₃ + Y₄ =
        (B k (x + unit _ i) - B k x) - (B i (x + unit _ k) - B i x) := by
      dsimp only [Y₁, Y₂, Y₃, Y₄]
      abel
    rw [he]
    exact (norm_sub_le _ _).trans
      ((add_le_add (hS i k x hx hi hk hik) (hS k i x hx hk hi hki)).trans_eq (by ring))
  have hSumVal : ‖Y₁‖ + ‖Y₂‖ + ‖Y₃‖ + ‖Y₄‖ ≤ 36 * c * r := by
    dsimp only [Y₁, Y₂, Y₃, Y₄]
    rw [norm_neg, norm_neg]
    linarith only [hB i x hx hi, hB k _ hi hik, hB i _ hk hki, hB k x hx hk]
  have hP := VecCommutatorIII.cube_plaquettes Y₁ Y₂ Y₃ Y₄ hc0 (by linarith only [hc, hc0])
    hr hr1 hSumDiff hSumVal
  have hProd : plaq (cfgX B) i k x =
      expU (Complex.I • Y₁) * expU (Complex.I • Y₂) * expU (Complex.I • Y₃) *
        expU (Complex.I • Y₄) := by
    rw [plaq_eq]
    simp only [cfgX, expU_inv, Y₁, Y₂, Y₃, Y₄, smul_neg]
  have hFrame : plaq U i k x = u x * plaq (cfgX B) i k x * (u x)⁻¹ := by
    rw [← plaq_gauge]
    exact SmallPlaquettes.plaq_congr U ((cfgX B).gauge u) i k x
      (hChart i x hx hi) (hChart k _ hi hik) (hChart i _ hk hki) (hChart k x hx hk)
  have hAd : ((plaq U i k x : Matˣ) : Mat) - 1 =
      Ad (u x) (((plaq (cfgX B) i k x : Matˣ) : Mat) - 1) := by
    rw [hFrame, Units.val_mul, Units.val_mul, ← Ad_sub_one]
    rfl
  rw [hAd, SmallPlaquettes.norm_Ad_unitary G (hu x), hProd]
  simp only [Units.val_mul, expU_val]
  have hrPhys : r = a0 S / sp S.L S.k j := by
    change K⁻¹ = a0 S / (K * a0 S)
    field_simp [(a0_pos S).ne']
  have hC : 40 * c ≤ 1 / 16 := by linarith only [hc]
  rw [← hrPhys]
  exact hP.trans (mul_le_mul_of_nonneg_right hC (sq_nonneg _))

omit [NeZero N] in
/-- Positive starts of the plaquette through a bond lie within two fine spacings. -/
theorem retained_vector_plaquette_starts_near {i k μ : Fin 4} {x y : Fine}
    (h : Contains i k y μ x) :
    Blocks.dinf y x ≤ 1 ∧ Blocks.dinf (y + unit _ i) x ≤ 2 ∧
      Blocks.dinf (y + unit _ k) x ≤ 2 := by
  have hy : Blocks.dinf y x ≤ 1 := by
    rcases h with ⟨_, rfl | hs⟩ | ⟨_, hs | rfl⟩
    · rw [dinf_self'']; omega
    · rw [← hs, Blocks.dinf_comm]; exact dinf_add_unit _ _
    · rw [← hs, Blocks.dinf_comm]; exact dinf_add_unit _ _
    · rw [dinf_self'']; omega
  have hNear (ν : Fin 4) : Blocks.dinf (y + unit _ ν) x ≤ 2 := by
    have h₁ := Blocks.dinf_triangle (y + unit _ ν) y x
    have h₂ := dinf_add_unit y ν
    omega
  exact ⟨hy, hNear i, hNear k⟩

set_option maxHeartbeats 1300000 in
-- The Hessian input uses the normalized Hilbert–Schmidt plaquette norm.
/-- The curvature row with the physical inverse cube spacing and the
Hessian constant of the manuscript. -/
theorem retained_vector_curvature_commutator_bound {G : GaugeGroup N} (hG : G.LieInput)
    (hn : 1 < SequenceAverages.N0 S) (U : Config N (SequenceAverages.N0 S))
    (h : Fine → ℝ) (A : Forms) (μ : Fin 4) (x : Fine) {aj m M CΔ : ℝ}
    (haj : a0 S ≤ aj) (hm : 0 ≤ m) (hM : 0 ≤ M) (hCΔ : 252 * (N * Real.sqrt N) ≤ CΔ)
    (hVal : ∀ ν z, ‖A ν z‖ ≤ M)
    (hLip : ∀ x z, |h x - h z| ≤ a0 S * m * (Blocks.dinf x z : ℝ))
    (hLink : ∀ ν z (Z : Mat), ‖Ad (U ν z) Z‖ ≤ 2 * ‖Z‖)
    (hP : ∀ i k y, i < k → Contains i k y μ x →
      ‖((plaq U i k y : Matˣ) : Mat) - 1‖ ≤ 1 / 16 * (a0 S / aj)^2) :
    ‖(h x : ℂ) • hessOp' (aC S) hG U A μ x - hessOp' (aC S) hG U (HL h A) μ x‖ ≤
      CΔ * m * aj⁻¹ * M := by
  let ω := 1 / 16 * (a0 S / aj)^2
  have ha := a0_pos S
  have hp := ha.trans_le haj
  have hC : 0 ≤ 252 * (N * Real.sqrt N) := by positivity
  have hω : ω ≤ 1 / 2 := by
    have h := (div_le_one hp).2 haj
    have h0 := div_nonneg ha.le hp.le
    dsimp only [ω]
    nlinarith only [h, h0, mul_nonneg h0 (show 0 ≤ 1 - a0 S / aj by linarith)]
  have hNorm : ‖aC S‖ = a0 S := by
    rw [aC, Complex.norm_real, Real.norm_of_nonneg ha.le]
  have hnear (z : Fine) (hz : Blocks.dinf z x ≤ 2) :
      ‖(h x : ℂ) - (h z : ℂ)‖ ≤ 2 * ‖aC S‖ * m := by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, hNorm]
    have hz' : (Blocks.dinf x z : ℝ) ≤ 2 := by
      rw [Blocks.dinf_comm]
      exact_mod_cast hz
    exact (hLip x z).trans ((mul_le_mul_of_nonneg_left hz' (mul_nonneg ha.le hm)).trans_eq (by ring))
  have hCurv := comm_curv_bound (aC S) hG (aC_ne S) hn U (fun z => (h z : ℂ)) A μ x hm
    (fun i k y hi hxy => ⟨(hP i k y hi hxy).trans hω,
      (hs_le_opNorm (NeZero.pos N) _).trans (hP i k y hi hxy)⟩)
    (fun i k y _ _ Z => ⟨hLink i y Z, hLink k y Z⟩)
    (fun i k y _ hxy => by
      obtain ⟨hy, hi, hk⟩ := retained_vector_plaquette_starts_near hxy
      exact ⟨hnear y (hy.trans (by decide)), hnear _ hi, hnear _ hk⟩)
    (fun i k y _ _ => ⟨hVal i y, hVal k _, hVal i _, hVal k y⟩)
  change ‖(h x : ℂ) • hessOp' (aC S) hG U A μ x - hessOp' (aC S) hG U (HL h A) μ x‖ ≤ _ at hCurv
  rw [hNorm] at hCurv
  have hFactor : ((a0 S)^2)⁻¹ * ω * (2 * a0 S * m * M) ≤ m * aj⁻¹ * M := by
    have hEq : ((a0 S)^2)⁻¹ * ω * (2 * a0 S * m * M) =
        (a0 S / aj) / 8 * (m * aj⁻¹ * M) := by
      dsimp only [ω]
      field_simp [ha.ne', hp.ne']; ring
    rw [hEq]
    apply mul_le_of_le_one_left (by positivity)
    have h := (div_le_one hp).2 haj
    linarith only [h]
  exact hCurv.trans (by
    calc
      _ = (252 * (N * Real.sqrt N)) * (((a0 S)^2)⁻¹ * ω * (2 * a0 S * m * M)) := by ring
      _ ≤ (252 * (N * Real.sqrt N)) * (m * aj⁻¹ * M) := mul_le_mul_of_nonneg_left hFactor hC
      _ ≤ CΔ * (m * aj⁻¹ * M) := mul_le_mul_of_nonneg_right hCΔ (by positivity)
      _ = _ := by ring)

end

end CoreLean.WalkLocal
