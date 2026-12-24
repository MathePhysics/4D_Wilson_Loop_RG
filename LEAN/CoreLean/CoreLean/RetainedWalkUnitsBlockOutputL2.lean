module

public import CoreLean.RetainedWalkUnitsBlockL2
public import CoreLean.RetainedWalkUnitsCutoff

@[expose] public section

/-! Physical block estimates for signed differences of the scalar cutoff factor. -/
namespace CoreLean.WalkLocal

open Lattices WalkBridge SmallFieldBlocks SequenceAverages SFBounds SequenceOperators PairConcrete
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {S : SeqDom} {N : ℕ}
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "J" => Form0 N (SequenceAverages.N0 S)
local notation "Cfg" => Config N (SequenceAverages.N0 S)
local notation "logM" => fun W : Matˣ => LogM (W : Mat)
set_option quotPrecheck false in
local notation "block[" p "]" => Blk S.toDomSeq (S.toDomSeq.sc (p : Bp S).1) p.1

/-- The two product terms with the outer weight absorbed into the cutoffs. -/
theorem retained_walk_unit_signed_output_product {U : Cfg} {j : ℕ} {c : Tor (ellT S.L S.mT)}
    (hLeib : RetainedWalkCubeLeibniz U j c) (g h : Fine → ℝ) (v : J) (b : Bool) (κ : Fin 4) :
    let Δ := signedDiff (T := S) b (aC S) U κ
    hmulL g (Δ (hmulL h v)) =
      hmulL (fun z => g z * h (walkCubeShift b κ z)) (Δ v) +
        hmulL (fun z => g z * walkUnitRealCutoffDifference b κ h z) v := by
  intro Δ
  funext z
  change (g z : ℂ) • Δ (hmulL h v) z =
    ((g z * h (walkCubeShift b κ z) : ℝ) : ℂ) • Δ v z +
      ((g z * walkUnitRealCutoffDifference b κ h z : ℝ) : ℂ) • v z
  have H : Δ (hmulL h v) z = (h (walkCubeShift b κ z) : ℂ) • Δ v z +
      walkCubeCutoffDifference b κ h z • v z := (hLeib b κ z h v).1
  rw [H, ← walkUnitRealCutoffDifference_cast, smul_add, smul_smul, smul_smul]
  simp only [Complex.ofReal_mul]

/-- Applying the signed product rule twice uses one second cutoff difference. -/
theorem retained_walk_unit_signed_second_output_product {U : Cfg} {j : ℕ} {c : Tor (ellT S.L S.mT)}
    (hLeib : RetainedWalkCubeLeibniz U j c) (g h : Fine → ℝ) (v : J) (b d : Bool) (κ ν : Fin 4) :
    let h' (z : Fine) := h (walkCubeShift d ν z)
    let φ := walkUnitRealCutoffDifference d ν h
    let Δ := signedDiff (T := S) b (aC S) U κ
    let Δ' := signedDiff (T := S) d (aC S) U ν
    hmulL g (Δ (Δ' (hmulL h v))) =
      (hmulL (fun z => g z * h' (walkCubeShift b κ z)) (Δ (Δ' v)) +
        hmulL (fun z => g z * walkUnitRealCutoffDifference b κ h' z) (Δ' v)) +
      (hmulL (fun z => g z * φ (walkCubeShift b κ z)) (Δ v) +
        hmulL (fun z => g z * walkUnitRealCutoffDifference b κ φ z) v) := by
  intro h' φ Δ Δ'
  have hOne (f : J) : hmulL (fun _ : Fine => 1) f = f := by
    funext z
    change ((1 : ℝ) : ℂ) • f z = f z
    simp
  have hInner := retained_walk_unit_signed_output_product hLeib (fun _ => 1) h v d ν
  simp only [hOne, one_mul] at hInner
  change Δ' (hmulL h v) = hmulL h' (Δ' v) + hmulL φ v at hInner
  have hPhys (w : J) : physicalScalarDifference S U b κ w = Δ w := physicalScalarDifference_apply U b κ w
  rw [hInner, ← hPhys, map_add, map_add, hPhys, hPhys]
  rw [retained_walk_unit_signed_output_product hLeib g h' (Δ' v) b κ,
    retained_walk_unit_signed_output_product hLeib g φ v b κ]

theorem retained_walk_unit_weight_norm (g h : Fine → ℝ) {m : ℝ} (hm : 0 ≤ m)
    (hh : ∀ z, |h z| ≤ m) : ‖fun z => g z * h z‖ ≤ ‖g‖ * m := by
  apply (pi_norm_le_iff_of_nonneg (mul_nonneg (norm_nonneg g) hm)).2
  intro z
  rw [norm_mul, Real.norm_eq_abs (h z)]
  exact mul_le_mul (norm_le_pi_norm g z) (hh z) (abs_nonneg _) (norm_nonneg g)

set_option maxHeartbeats 3100000 in
/-- The first and second output derivatives of the scalar walk factor. -/
theorem retained_walk_unit_DF_DDF_blockL2 [NeZero N] {G : GaugeGroup N} (hG : G.LieInput)
    (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R)
    {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)
    {q : (toScales S hM hR).Idx} {hq : (toDomains S hM hR).InD q}
    {ΩD : Set (Tor (ellT S.L S.mT))}
    (hGeo : RetainedWalkCubeLocalGeometry hM hR hme heM hq ΩD)
    {U V W : Cfg} {δ β ε Ch B₀ Bβ Bε₀ Bεβ : ℝ} (hδ : 0 ≤ δ) (hB₀ : 0 ≤ B₀) (hCh : 1 ≤ Ch)
    (y p : Bp S) (hy : y.1 ∈ tcube S q.1 (cubeC hM hR (q := q)) 0)
    (hp : p.1 ∈ tcube S q.1 (cubeC hM hR (q := q)) 0)
    (hNear : RetainedWalkCubeNeighbourhood q.1 (cubeC hM hR (q := q)) δ Ch y p)
    (hLeib : RetainedWalkCubeLeibniz U q.1 (cubeC hM hR (q := q)))
    (h : Fine → ℝ) (hh : ∀ z, |h z| ≤ 1)
    (hFirst : ∀ b κ z, ‖walkCubeCutoffDifference b κ h z‖ ≤ Ch / sM S q.1)
    (hSecond : ∀ b d κ ν z, S.ef z ∈ ΩD →
      ‖walkCubeCutoffDifference b κ (walkUnitRealCutoffDifference d ν h) z‖ ≤ Ch / (sM S q.1)^2)
    (g : Fine → ℝ) (f : J) (hfLie : ∀ z, f z ∈ G.lieC) (hf : ∀ z, z ∉ block[p] → f z = 0)
    (b d : Bool) (κ ν : Fin 4) :
    let T := cubeT hM hR hq hme heM
    let Ω := cubeSmallFieldDomain hM hR hme heM (r := 0) hq ΩD
    let D := T.ef ⁻¹' Ω
    (∀ i z, z ∈ nearD T D → U i z = W i z) →
    (∀ z ∈ block[y], ∀ Z, hs (Ad (U κ z) Z) ≤ 2 * hs Z) →
    (∀ z ∈ block[y], z ∉ nearD T D → (W κ z : Mat) ∈ Matrix.unitaryGroup (Fin N) ℂ) →
    CubeSmallFieldOperatorAgreement (S := T) hG D U W →
    ScalarPhysicalPropagatorClaims (S := T) hG Ω V W δ β ε B₀ Bβ Bε₀ Bεβ →
    let v : J := Gp T hG (fun _ => True) logM U 1 D (hmulL h f)
    let a := a0 S * aB S y
    let C := B₀ * Real.exp (-(δ * dB S y p)) * (‖g‖ * physicalScalarBlockL2 p f)
    let Δ := signedDiff (T := S) b (aC S) U κ
    let Δ' := signedDiff (T := S) d (aC S) U ν
    physicalScalarBlockL2 y (hmulL g (Δ (hmulL h v))) ≤ (2 * Ch) * (C * a) ∧
    physicalScalarBlockL2 y (hmulL g (Δ (Δ' (hmulL h v)))) ≤ (5 * Ch) * C := by
  intro T Ω D hUW hU hW hOps hBounds v a C Δ Δ'
  classical
  let M := sM S q.1
  let m := Ch / M
  let m₂ := Ch / M^2
  let φ := walkUnitRealCutoffDifference d ν h
  let h' : Fine → ℝ := fun z => h (walkCubeShift d ν z)
  let ψ : Fine → ℝ := fun z => if S.ef z ∈ ΩD then walkUnitRealCutoffDifference b κ φ z else 0
  let A := B₀ * Real.exp (-(δ * dB S y p))
  let B := physicalScalarBlockL2 p f
  have ha : 0 ≤ a := mul_nonneg (a0_pos S).le (aB_pos S y).le
  have hMpos : 0 < M := sM_pos (S := S) q.1
  have hCh₀ := zero_le_one.trans hCh
  have hm : 0 ≤ m := div_nonneg hCh₀ hMpos.le
  have hm₂ : 0 ≤ m₂ := div_nonneg hCh₀ (sq_nonneg _)
  have hRoom : m * a ≤ Ch := hNear.2.2.2.2.2
  have haM : a ≤ M := by
    have hr : Ch / M * a ≤ Ch := hRoom
    rw [div_mul_eq_mul_div, div_le_iff₀ hMpos] at hr
    exact le_of_mul_le_mul_left hr (zero_lt_one.trans_le hCh)
  have hRoom₂ : m₂ * a^2 ≤ Ch := by
    dsimp only [m₂]
    rw [div_mul_eq_mul_div, div_le_iff₀ (pow_pos hMpos 2)]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha haM 2) hCh₀
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  have hB : 0 ≤ B := retained_walk_unit_blockL2_nonneg p f
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have hSource := (retained_walk_unit_blockL2_mul p h f zero_le_one (fun z _ => hh z)).trans_eq (one_mul _)
  have hf' (z : Fine) (hz : z ∉ block[p]) : hmulL h f z = 0 := by
    change (h z : ℂ) • f z = 0
    rw [hf z hz, smul_zero]
  have hy₃ := tcube_mono S q.1 (cubeC hM hR (q := q)) (by decide : 0 ≤ 3) hy
  have hp₃ := tcube_mono S q.1 (cubeC hM hR (q := q)) (by decide : 0 ≤ 3) hp
  have hLocal (ζ : Fine → ℝ) (s t : Bool) (i j : Fin 4) :=
    retained_walk_unit_local_block_output_l2 hG hM hR hme heM hGeo hδ hB₀ y p hy₃ hp₃ ζ (hmulL h f)
      (fun z => (G.lieCSubmodule hG).smul_mem _ (hfLie z)) hf' s t i j hUW hOps hBounds
  have hφ (s : Bool) (i : Fin 4) (z : Fine) : |walkUnitRealCutoffDifference s i h z| ≤ m := by
    have H := hFirst s i z
    rwa [← walkUnitRealCutoffDifference_cast, Complex.norm_real, Real.norm_eq_abs] at H
  have hφ' (z : Fine) : |walkUnitRealCutoffDifference b κ h' z| ≤ m := by
    have H := hFirst b κ (walkCubeShift d ν z)
    have he : walkCubeCutoffDifference b κ h' z = walkCubeCutoffDifference b κ h (walkCubeShift d ν z) := by
      cases b <;> cases d <;> simp [walkCubeCutoffDifference, walkCubeShift, h', sub_eq_add_neg, add_right_comm]
    rwa [← he, ← walkUnitRealCutoffDifference_cast, Complex.norm_real, Real.norm_eq_abs] at H
  have hψ (z : Fine) : |ψ z| ≤ m₂ := by
    by_cases hz : S.ef z ∈ ΩD
    · simp only [ψ, ite_eq_left hz]
      have H := hSecond b d κ ν z hz
      rwa [← walkUnitRealCutoffDifference_cast, Complex.norm_real, Real.norm_eq_abs] at H
    · simp only [ψ, ite_eq_right hz, abs_zero]
      exact hm₂
  have hProd (ζ : Fine → ℝ) {R : ℝ} (hR : 0 ≤ R) (hζ : ‖ζ‖ ≤ ‖g‖ * R) :
      A * (‖ζ‖ * physicalScalarBlockL2 p (hmulL h f)) ≤ R * C := by
    exact (mul_le_mul_of_nonneg_left (mul_le_mul hζ hSource
      (retained_walk_unit_blockL2_nonneg p (hmulL h f)) (mul_nonneg (norm_nonneg _) hR)) hA).trans_eq (by
        dsimp only [A, C, B]; ring)
  have hDom (z : Fine) (hz : S.ef z ∉ ΩD) : v z = 0 := by
    let zT : Site (SequenceAverages.N0 T) := z
    let P : Site (SequenceAverages.N0 T) → Mat := fun t => piProj hG (v t)
    have he : D.indicator P zT = v z := congrFun
      (Gp_supp T hG U 1 D (fun _ => True) logM (hmulL h f)).1 zT
    have hzD : zT ∉ D := fun hd => hz hd.1
    exact he.symm.trans (Set.indicator_of_notMem hzD P)
  constructor
  · rw [retained_walk_unit_signed_output_product hLeib g h v b κ]
    let ζ₁ : Fine → ℝ := fun z => g z * h (walkCubeShift b κ z)
    let ζ₂ : Fine → ℝ := fun z => g z * walkUnitRealCutoffDifference b κ h z
    have h₁ := (hLocal ζ₁ b d κ ν).2.1
    have h₂ := (hLocal ζ₂ b d κ ν).1
    exact (retained_walk_unit_blockL2_add y _ _).trans ((add_le_add
      (h₁.trans (mul_le_mul_of_nonneg_right (hProd ζ₁ zero_le_one
        (retained_walk_unit_weight_norm g _ zero_le_one (fun z => hh _))) ha))
      (h₂.trans (mul_le_mul_of_nonneg_right (hProd ζ₂ hm
        (retained_walk_unit_weight_norm g _ hm (hφ b κ))) (sq_nonneg a)))).trans (by
          have hCoef : 1 + m * a ≤ 2 * Ch := by linarith only [hRoom, hCh]
          exact (show 1 * C * a + m * C * a^2 = (1 + m * a) * (C * a) by ring).trans_le
            (mul_le_mul_of_nonneg_right hCoef (mul_nonneg hC ha))))
  · rw [retained_walk_unit_signed_second_output_product hLeib g h v b d κ ν]
    let ζ₁ : Fine → ℝ := fun z => g z * h' (walkCubeShift b κ z)
    let ζ₂ : Fine → ℝ := fun z => g z * walkUnitRealCutoffDifference b κ h' z
    let ζ₃ : Fine → ℝ := fun z => g z * φ (walkCubeShift b κ z)
    let ζ₄ : Fine → ℝ := fun z => g z * ψ z
    have he : hmulL (fun z => g z * walkUnitRealCutoffDifference b κ φ z) v = hmulL ζ₄ v := by
      funext z
      by_cases hz : S.ef z ∈ ΩD
      · change ((g z * walkUnitRealCutoffDifference b κ φ z : ℝ) : ℂ) • v z = (ζ₄ z : ℂ) • v z
        simp only [ζ₄, ψ, ite_eq_left hz]
      · change ((g z * walkUnitRealCutoffDifference b κ φ z : ℝ) : ℂ) • v z = (ζ₄ z : ℂ) • v z
        rw [hDom z hz, smul_zero, smul_zero]
    rw [he]
    have h₁ := (hLocal ζ₁ b d κ ν).2.2 hU hW
    have h₂ := (hLocal ζ₂ d b ν κ).2.1
    have h₃ := (hLocal ζ₃ b d κ ν).2.1
    have h₄ := (hLocal ζ₄ b d κ ν).1
    have hOne := hProd ζ₁ zero_le_one (retained_walk_unit_weight_norm g _ zero_le_one (fun z => hh _))
    have hTwo := hProd ζ₂ hm (retained_walk_unit_weight_norm g _ hm hφ')
    have hThree := hProd ζ₃ hm (retained_walk_unit_weight_norm g _ hm (fun z => hφ d ν _))
    have hFour := hProd ζ₄ hm₂ (retained_walk_unit_weight_norm g _ hm₂ hψ)
    refine (retained_walk_unit_blockL2_add y _ _).trans (add_le_add
      ((retained_walk_unit_blockL2_add y _ _).trans (add_le_add h₁ h₂))
      ((retained_walk_unit_blockL2_add y _ _).trans (add_le_add h₃ h₄))) |>.trans ?_
    refine (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hOne (by norm_num))
      (mul_le_mul_of_nonneg_right hTwo ha)) (add_le_add (mul_le_mul_of_nonneg_right hThree ha)
      (mul_le_mul_of_nonneg_right hFour (sq_nonneg a)))).trans ?_
    have hCoef : 2 + 2 * (m * a) + m₂ * a^2 ≤ 5 * Ch := by linarith only [hRoom, hRoom₂, hCh]
    exact (show (2 * (1 * C) + m * C * a) + (m * C * a + m₂ * C * a^2) =
        (2 + 2 * (m * a) + m₂ * a^2) * C by ring).trans_le (mul_le_mul_of_nonneg_right hCoef hC)

end

end CoreLean.WalkLocal
