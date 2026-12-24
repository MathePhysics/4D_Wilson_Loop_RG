module

public import CoreLean.RetainedComplexCurrentLocalGeometry

@[expose] public section

/-! The two local estimates supplying the transported curvature pairing. -/

namespace CoreLean.RetainedVariational

open Lattices SeqDom SequenceAverages SequenceIndex LatticePaths BlockHolonomies
  BlockFormDirichlet LayerBump PairConcrete WalkLocal SmallFieldBlocks
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} (S : SeqDom)
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Cfg" => Config N (SequenceAverages.N0 S)
local notation "Form" => Form1 N (SequenceAverages.N0 S)
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

theorem complexCurrent_bump_base_plaquette_of_bound (U : Cfg) {ε : ℝ} (hε : 0 ≤ ε)
    (c : LBond S) (κ i : Fin 4) (x : Fine)
    (hPq : hs ((plaq U κ i x : Mat)-1) ≤ ε*(a0 S/sp S.L S.k (c.scale-1))^2) :
    hs ((plaq U κ i x : Mat)-1) ≤ ((S.L : ℝ)^2*ε)*(a0 S/c.ac)^2 := by
  let a := sp S.L S.k (c.scale - 1)
  have ha : 0 < a := Lattices.sp_pos S.Lpos _
  have hac : c.ac ≤ (S.L : ℝ) * a := by
    by_cases hc : c.scale = 0
    · have hL : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
      change sp S.L S.k c.scale ≤ (S.L : ℝ) * sp S.L S.k (c.scale - 1)
      rw [hc, Nat.zero_sub]
      exact le_mul_of_one_le_left (Lattices.sp_pos S.Lpos _).le hL
    · change sp S.L S.k c.scale ≤ (S.L : ℝ) * sp S.L S.k (c.scale - 1)
      rw [← SeqDom.sp_succ, Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hc)]
  have hRatio : a0 S / a ≤ (S.L : ℝ) * (a0 S / c.ac) := by
    rw [← mul_div_assoc]
    apply (le_div_iff₀ c.ac_pos).mpr
    calc
      _ ≤ (a0 S / a) * ((S.L : ℝ) * a) := mul_le_mul_of_nonneg_left hac (div_nonneg (a0_pos S).le ha.le)
      _ = (S.L : ℝ) * a0 S := by field_simp
  exact hPq.trans ((mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (div_nonneg (a0_pos S).le ha.le) hRatio 2) hε).trans_eq (by ring))

theorem complexCurrent_bump_base_plaquette
    (hRM : 4 * S.L ≤ S.R * S.L ^ S.mM) (U : Cfg) {ε : ℝ} (hε : 0 ≤ ε)
    (hP : ∀ j ≤ S.k, PlaqBoundHS U (S.toDomSeq.Ω j) (ε * (a0 S / sp S.L S.k j)^2))
    (c : LBond S) (κ i : Fin 4) (x : Fine) (hx : (i, x) ∈ bumpTests S c κ) :
    hs ((plaq U κ i x : Mat) - 1) ≤ ((S.L : ℝ)^2 * ε) * (a0 S / c.ac)^2 :=
  complexCurrent_bump_base_plaquette_of_bound S U hε c κ i x
    (hP _ ((Nat.sub_le _ _).trans c.property.1) κ i x
      (bump_plaquette_in_previous hRM c κ i x ((mem_bumpTests c κ i x).mp hx)))
/-- Curvatures of the moved fields, at the scale used in the bump
pairing, and their difference measured by the local variation. -/
theorem complexCurrent_bump_curvature_bounds_of_base
    (hG : G.LieInput)
    (U : Cfg) (hU : LatticeKappa.IsGField G U) {ε : ℝ} (hε : 0 ≤ ε)
    (hεs : Real.sqrt N * ((S.L : ℝ)^2 * ε) ≤ 1 / 512)
    (A A' : Form) (c : LBond S) (κ i : Fin 4) (x : Fine)
    (hBase : hs ((plaq U κ i x : Mat)-1) ≤ ((S.L : ℝ)^2*ε)*(a0 S/c.ac)^2)
    (hA : ComplexPlaquetteInputBound U (a0 S) c.ac κ i x A (1 / 4096))
    (hA' : ComplexPlaquetteInputBound U (a0 S) c.ac κ i x A' (1 / 4096))
    {d : ℝ} (hd : 0 ≤ d) (hds : d ≤ 1 / 2048)
    (hD : ComplexPlaquetteInputBound U (a0 S) c.ac κ i x (A' - A) d) :
    let V := AverageHolo.moveC U (aC S • A)
    let V' := AverageHolo.moveC U (aC S • A')
    hs (curv (aC S) hG V κ i x) ≤ (c.ac⁻¹)^2 ∧
      hs (curv (aC S) hG V' κ i x) ≤ (c.ac⁻¹)^2 ∧
      hs (curv (aC S) hG V' κ i x - curv (aC S) hG V κ i x) ≤ 100 * d * (c.ac⁻¹)^2 := by
  intro V V'
  have hScale : a0 S ≤ c.ac := by
    have hL : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
    change a0 S ≤ (S.L : ℝ)^c.scale * a0 S
    exact le_mul_of_one_le_left (a0_pos S).le (one_le_pow₀ hL)
  have hRatio : (a0 S / c.ac)^2 ≤ 1 := by
    exact (pow_le_pow_left₀ (div_nonneg (a0_pos S).le c.ac_pos.le)
      ((div_le_one c.ac_pos).mpr hScale) _).trans (by norm_num)
  have hUop : ‖(plaq U κ i x : Mat) - 1‖ ≤ (1 / 512) * (a0 S / c.ac)^2 := by
    refine (opNorm_le_sqrt_mul_hs _).trans ((mul_le_mul_of_nonneg_left hBase (Real.sqrt_nonneg _)).trans ?_)
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hεs (by positivity)
  have hNear (F : Form) (hF : ComplexPlaquetteInputBound U (a0 S) c.ac κ i x F (1 / 4096)) :
      ‖(plaq (AverageHolo.moveC U (aC S • F)) κ i x : Mat) - 1‖ ≤
        (1 / 512 + 10 * (1 / 4096)) * (a0 S / c.ac)^2 := by
    obtain ⟨h₀, h₁, h₂, h₃, h₄, h₅⟩ := hF
    have hMoved := (MovedPlaquette.moved_plaquette G (NeZero.pos N) U hU F κ i x
      (ρ := 1 / 4096) (a0_pos S) hScale (by positivity : 0 ≤ (S.L : ℝ)^2 * ε)
      (by norm_num) hBase h₀ h₁ h₂ h₃ h₄ h₅ hεs (by norm_num)).2
    let X : Mat := plaq (AverageHolo.moveC U (aC S • F)) κ i x
    let Y : Mat := plaq U κ i x
    change ‖X - 1‖ ≤ _
    rw [show X - 1 = (X - Y) + (Y - 1) by abel]
    exact (norm_add_le _ _).trans ((add_le_add hMoved hUop).trans_eq (by ring))
  have hNear_half (F : Form) (hF : ComplexPlaquetteInputBound U (a0 S) c.ac κ i x F (1 / 4096)) :
      ‖(plaq (AverageHolo.moveC U (aC S • F)) κ i x : Mat) - 1‖ ≤ 1 / 2 :=
    (hNear F hF).trans ((mul_le_of_le_one_right (by norm_num) hRatio).trans (by norm_num))
  have hCurv (F : Form) (hF : ComplexPlaquetteInputBound U (a0 S) c.ac κ i x F (1 / 4096)) :
      hs (curv (aC S) hG (AverageHolo.moveC U (aC S • F)) κ i x) ≤ (c.ac⁻¹)^2 := by
    let P := plaq (AverageHolo.moveC U (aC S • F)) κ i x
    have hIm : ‖imW P‖ ≤ (3 / 2) * ((1 / 512 + 10 * (1 / 4096)) * (a0 S / c.ac)^2) :=
      (norm_reW_imW_le P (hNear F hF)
        ((mul_le_of_le_one_right (by norm_num) hRatio).trans (by norm_num))).2
    change hs (((aC S)^2)⁻¹ • piProj hG (imW P)) ≤ _
    rw [RegularAverages.hs_smul, norm_inv, norm_pow, aC, Complex.norm_real,
      Real.norm_of_nonneg (a0_pos S).le, ← inv_pow]
    refine (mul_le_mul_of_nonneg_left ((hs_proj_le hG _).trans
      ((hs_le_opNorm (NeZero.pos N) _).trans hIm)) (by positivity)).trans ?_
    have hA : a0 S ≠ 0 := (a0_pos S).ne'
    have hEq : ((a0 S)⁻¹)^2 * ((3 / 2) * ((1 / 512 + 10 * (1 / 4096)) * (a0 S / c.ac)^2)) =
        ((3 / 2) * (1 / 512 + 10 * (1 / 4096))) * (c.ac⁻¹)^2 := by
      field_simp [hA]
      <;> ring
    rw [hEq]
    exact mul_le_of_le_one_left (sq_nonneg _) (by norm_num)
  refine ⟨hCurv A hA, hCurv A' hA', ?_⟩
  have hDiff := complexCurrent_local_plaquette_difference U hU κ i x (a0_pos S) hScale
    (by positivity : 0 ≤ (S.L : ℝ)^2 * ε) hεs hBase A A' hA hd hds hD
  refine (complexCurrent_curv_sub_le S hG V' V κ i x (hNear_half A' hA') (hNear_half A hA)).trans ?_
  refine (mul_le_mul_of_nonneg_left hDiff (by positivity)).trans_eq ?_
  field_simp [(a0_pos S).ne']
  <;> ring

theorem complexCurrent_bump_curvature_bounds
    (hG : G.LieInput) (hRM : 4 * S.L ≤ S.R * S.L ^ S.mM)
    (U : Cfg) (hU : LatticeKappa.IsGField G U) {ε : ℝ} (hε : 0 ≤ ε)
    (hεs : Real.sqrt N * ((S.L : ℝ)^2 * ε) ≤ 1 / 512)
    (hP : ∀ j ≤ S.k, PlaqBoundHS U (S.toDomSeq.Ω j) (ε * (a0 S / sp S.L S.k j)^2))
    (A A' : Form) (c : LBond S) (κ i : Fin 4) (x : Fine) (hx : (i, x) ∈ bumpTests S c κ)
    (hA : ComplexPlaquetteInputBound U (a0 S) c.ac κ i x A (1 / 4096))
    (hA' : ComplexPlaquetteInputBound U (a0 S) c.ac κ i x A' (1 / 4096))
    {d : ℝ} (hd : 0 ≤ d) (hds : d ≤ 1 / 2048)
    (hD : ComplexPlaquetteInputBound U (a0 S) c.ac κ i x (A' - A) d) :
    let V := AverageHolo.moveC U (aC S • A)
    let V' := AverageHolo.moveC U (aC S • A')
    hs (curv (aC S) hG V κ i x) ≤ (c.ac⁻¹)^2 ∧
      hs (curv (aC S) hG V' κ i x) ≤ (c.ac⁻¹)^2 ∧
      hs (curv (aC S) hG V' κ i x - curv (aC S) hG V κ i x) ≤ 100 * d * (c.ac⁻¹)^2 :=
  complexCurrent_bump_curvature_bounds_of_base S hG U hU hε hεs A A' c κ i x
    (complexCurrent_bump_base_plaquette S hRM U hε hP c κ i x hx) hA hA' hd hds hD
private theorem complexCurrent_bump_fine_le (c : LBond S) : a0 S ≤ c.ac := by
  have hL : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  change a0 S ≤ (S.L : ℝ)^c.scale * a0 S
  exact le_mul_of_one_le_left (a0_pos S).le (one_le_pow₀ hL)

private theorem complexCurrent_moved_gradient_bound_of_base
    (U : Cfg) (hU : LatticeKappa.IsGField G U)
    (A : Form) (c : LBond S) (κ i : Fin 4) (x : Fine) (Z : Mat)
    (hbase : hs (complexCurrent_test_gradient S U U c i κ x Z) ≤ 2*1280*c.ac⁻¹*‖Z‖)
    (hA : c.ac * ‖A κ x‖ ≤ 1 / 4096) :
    hs (complexCurrent_test_gradient S U (AverageHolo.moveC U (aC S • A)) c i κ x Z) ≤
      3 * 1280 * c.ac⁻¹ * ‖Z‖ := by
  have hA₀ : a0 S * ‖A κ x‖ ≤ 1 / 32 :=
    (mul_le_mul_of_nonneg_right (complexCurrent_bump_fine_le S c) (norm_nonneg _)).trans
      (hA.trans (by norm_num))
  have hU₀ : AverageHolo.moveC U (aC S • (0 : Form)) = U := by
    funext j z
    simp [AverageHolo.moveC, expU_zero]
  have h := complexCurrent_test_gradient_sub_le S U hU 0 A c i κ x Z (by simp) hA₀
  rw [hU₀, sub_zero] at h
  have hd : ‖A κ x‖ ≤ 1 / 4096 * c.ac⁻¹ := by
    rw [← div_eq_mul_inv]
    exact (le_div_iff₀ c.ac_pos).mpr (by rwa [mul_comm])
  let X := complexCurrent_test_gradient S U (AverageHolo.moveC U (aC S • A)) c i κ x Z
  let Y := complexCurrent_test_gradient S U U c i κ x Z
  have htri : hs X ≤ hs (X - Y) + hs Y := by
    simpa only [sub_add_cancel] using hs_add_le (X - Y) Y
  refine htri.trans ((add_le_add (h.trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hd (by norm_num)) (norm_nonneg Z)))
    hbase).trans ?_)
  have hp : 0 ≤ c.ac⁻¹ * ‖Z‖ := by positivity [c.ac_pos]
  nlinarith only [hp]

/-- Bounds on the local integrands of the actual complex-current pairing.
The difference carries the inverse weight of the contributing layer bond. -/
theorem complexCurrent_bump_integrands_of_base
    (hG : G.LieInput) (hRM : 4 * S.L ≤ S.R * S.L ^ S.mM)
    (U : Cfg) (hU : LatticeKappa.IsGField G U) {ε δ : ℝ}
    (hε : 0 ≤ ε) (hεs : Real.sqrt N * ((S.L : ℝ)^2 * ε) ≤ 1 / 512) (hδ : 0 ≤ δ)
    {w : Bp S → ℝ} (hw : RetainedAverageWeight S δ w)
    (A A' : Form) (c : LBond S) (κ i : Fin 4) (x : Fine) (Z : Mat)
    (hx : (i, x) ∈ bumpTests S c κ)
    (hBase : hs ((plaq U κ i x : Mat)-1) ≤ ((S.L : ℝ)^2*ε)*(a0 S/c.ac)^2)
    (hGrad : hs (gradientTerm S U c i κ x Z) ≤ 2*1280*c.ac⁻¹*hs Z) :
    let B := (S.L : ℝ)^2 * Real.exp ((δ / 8) * (8 * S.L + 7))
    B * landauFieldNorm U (fun _ => 1) A ≤ 1 / 4096 →
    B * landauFieldNorm U (fun _ => 1) A' ≤ 1 / 4096 →
    let V := AverageHolo.moveC U (aC S • A)
    let V' := AverageHolo.moveC U (aC S • A')
    let D := complexCurrent_test_gradient S U V c i κ x Z
    let D' := complexCurrent_test_gradient S U V' c i κ x Z
    let F := curv (aC S) hG V κ i x
    let F' := curv (aC S) hG V' κ i x
    ‖ntr (D' * F')‖ ≤ 4000 * (c.ac⁻¹)^3 * ‖Z‖ ∧
    ‖ntr (D' * F' - D * F)‖ ≤ 400000 * B * landauFieldNorm U w (A' - A) /
      w (layerInitialCenter c) * (c.ac⁻¹)^3 * ‖Z‖ := by
  intro B hSmall hSmall' V V' D D' F F'
  let w₁ : Bp S → ℝ := fun _ => 1
  have hw₁ := complexCurrent_constant_weight S hδ
  have hA := complexCurrent_bump_plaquette_input S hRM hδ hw₁ U A c κ i x hx
  have hA' := complexCurrent_bump_plaquette_input S hRM hδ hw₁ U A' c κ i x hx
  have hAl : ComplexPlaquetteInputBound U (a0 S) c.ac κ i x A (1 / 4096) :=
    hA.mono (by simpa [w₁, B] using hSmall)
  have hAl' : ComplexPlaquetteInputBound U (a0 S) c.ac κ i x A' (1 / 4096) :=
    hA'.mono (by simpa [w₁, B] using hSmall')
  let b := B * landauFieldNorm U w (A' - A) / w (layerInitialCenter c)
  let d := min (1 / 2048) b
  have hb : 0 ≤ b := by
    have hM := landauFieldNorm_nonneg U w (fun z => (hw.1 z).le) (A' - A)
    have hwc := hw.1 (layerInitialCenter c)
    dsimp [b, B]
    positivity
  have hd : 0 ≤ d := le_min (by norm_num) hb
  have hB := complexCurrent_bump_plaquette_input S hRM hδ hw U (A' - A) c κ i x hx
  have hD₀ : ComplexPlaquetteInputBound U (a0 S) c.ac κ i x (A' - A) (1 / 2048) := by
    simpa only [norm_neg, norm_one, one_mul, neg_one_smul, ← sub_eq_add_neg,
      show (1 / 4096 : ℝ) + 1 / 4096 = 1 / 2048 by norm_num] using
      complexPlaquetteInputBound_add_smul U c.ac_pos.le κ i x A' A hAl' hAl (-1)
  have hD₁ : ComplexPlaquetteInputBound U (a0 S) c.ac κ i x (A' - A) d := by
    obtain ⟨a, b, c, d, e, f⟩ := hD₀
    obtain ⟨a', b', c', d', e', f'⟩ := hB
    exact ⟨le_min a a', le_min b b', le_min c c', le_min d d', le_min e e', le_min f f'⟩
  obtain ⟨hF, hF', hFdiff⟩ :=
    complexCurrent_bump_curvature_bounds_of_base S hG U hU hε hεs A A' c κ i x hBase hAl hAl'
      hd (min_le_left _ _) hD₁
  have hGbase : hs (complexCurrent_test_gradient S U U c i κ x Z) ≤ 2*1280*c.ac⁻¹*‖Z‖ :=
    hGrad.trans (mul_le_mul_of_nonneg_left (hs_le_opNorm (NeZero.pos N) Z) (by positivity [c.ac_pos]))
  have hD : hs D ≤ 3 * 1280 * c.ac⁻¹ * ‖Z‖ :=
    complexCurrent_moved_gradient_bound_of_base S U hU A c κ i x Z hGbase hAl.1
  have hD' : hs D' ≤ 3 * 1280 * c.ac⁻¹ * ‖Z‖ :=
    complexCurrent_moved_gradient_bound_of_base S U hU A' c κ i x Z hGbase hAl'.1
  have hDdiff : hs (D' - D) ≤ 8 * 1280 * d * c.ac⁻¹ * ‖Z‖ := by
    have hScale := complexCurrent_bump_fine_le S c
    have hA₀ := (mul_le_mul_of_nonneg_right hScale (norm_nonneg (A κ x))).trans (hAl.1.trans (by norm_num : (1 / 4096 : ℝ) ≤ 1 / 32))
    have hA₀' := (mul_le_mul_of_nonneg_right hScale (norm_nonneg (A' κ x))).trans (hAl'.1.trans (by norm_num : (1 / 4096 : ℝ) ≤ 1 / 32))
    have h := complexCurrent_test_gradient_sub_le S U hU A A' c i κ x Z hA₀ hA₀'
    have he : ‖(A' - A) κ x‖ ≤ d * c.ac⁻¹ := by
      rw [← div_eq_mul_inv]
      exact (le_div_iff₀ c.ac_pos).mpr (by simpa only [mul_comm] using hD₁.1)
    exact h.trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he (by norm_num))
      (norm_nonneg _)).trans_eq (by ring))
  have hPos : 0 ≤ (c.ac⁻¹)^3 * ‖Z‖ := by positivity [c.ac_pos]
  constructor
  · refine (norm_ntr_mul_le _ _).trans ((mul_le_mul hD' hF' (hs_nonneg _) (by positivity [c.ac_pos])).trans ?_)
    nlinarith only [hPos]
  have he : D' * F' - D * F = (D' - D) * F' + D * (F' - F) := by noncomm_ring
  have ha : ntr ((D' - D) * F' + D * (F' - F)) =
      ntr ((D' - D) * F') + ntr (D * (F' - F)) := by simp [ntr, Matrix.trace_add, mul_add]
  rw [he, ha]
  have h₁ := (norm_ntr_mul_le (D' - D) F').trans
    (mul_le_mul hDdiff hF' (hs_nonneg _) (by positivity [c.ac_pos]))
  have h₂ := (norm_ntr_mul_le D (F' - F)).trans
    (mul_le_mul hD hFdiff (hs_nonneg _) (by positivity [c.ac_pos]))
  refine (norm_add_le _ _).trans ((add_le_add h₁ h₂).trans ?_)
  change 8 * 1280 * d * c.ac⁻¹ * ‖Z‖ * (c.ac⁻¹)^2 +
    3 * 1280 * c.ac⁻¹ * ‖Z‖ * (100 * d * (c.ac⁻¹)^2) ≤ _
  calc
    _ = 394240 * (d * ((c.ac⁻¹)^3 * ‖Z‖)) := by ring
    _ ≤ 394240 * (b * ((c.ac⁻¹)^3 * ‖Z‖)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (min_le_right _ _) hPos) (by norm_num)
    _ ≤ 400000 * (b * ((c.ac⁻¹)^3 * ‖Z‖)) := by nlinarith only [mul_nonneg hb hPos]
    _ = _ := by dsimp [b]; ring

theorem complexCurrent_bump_integrands
    (hG : G.LieInput) (hRM : 4 * S.L ≤ S.R * S.L ^ S.mM)
    (U : Cfg) (hU : LatticeKappa.IsGField G U) {ε δ : ℝ}
    (hε : 0 ≤ ε) (hεs : Real.sqrt N * ((S.L : ℝ)^2 * ε) ≤ 1 / 512) (hδ : 0 ≤ δ)
    (hP : ∀ j ≤ S.k, PlaqBoundHS U (S.toDomSeq.Ω j) (ε * (a0 S / sp S.L S.k j)^2))
    {w : Bp S → ℝ} (hw : RetainedAverageWeight S δ w)
    (A A' : Form) (c : LBond S) (κ i : Fin 4) (x : Fine) (Z : Mat)
    (hx : (i, x) ∈ bumpTests S c κ) :
    let B := (S.L : ℝ)^2 * Real.exp ((δ / 8) * (8 * S.L + 7))
    B * landauFieldNorm U (fun _ => 1) A ≤ 1 / 4096 →
    B * landauFieldNorm U (fun _ => 1) A' ≤ 1 / 4096 →
    let V := AverageHolo.moveC U (aC S • A)
    let V' := AverageHolo.moveC U (aC S • A')
    let D := complexCurrent_test_gradient S U V c i κ x Z
    let D' := complexCurrent_test_gradient S U V' c i κ x Z
    let F := curv (aC S) hG V κ i x
    let F' := curv (aC S) hG V' κ i x
    ‖ntr (D' * F')‖ ≤ 4000 * (c.ac⁻¹)^3 * ‖Z‖ ∧
    ‖ntr (D' * F' - D * F)‖ ≤ 400000 * B * landauFieldNorm U w (A' - A) /
      w (layerInitialCenter c) * (c.ac⁻¹)^3 * ‖Z‖ := by
  have hsmall : 18*Real.sqrt N*(S.L : ℝ)^2*ε ≤ 1 := by
    calc
      _ = 18*(Real.sqrt N*((S.L : ℝ)^2*ε)) := by ring
      _ ≤ 18*(1/512) := mul_le_mul_of_nonneg_left hεs (by norm_num)
      _ ≤ _ := by norm_num
  exact complexCurrent_bump_integrands_of_base S hG hRM U hU hε hεs hδ hw A A' c κ i x Z hx
    (complexCurrent_bump_base_plaquette S hRM U hε hP c κ i x hx)
    (gradientTerm_bound S hRM U hU hε hsmall hP c i κ x Z)
end

end CoreLean.RetainedVariational
