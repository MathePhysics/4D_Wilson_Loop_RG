module

public import CoreLean.RetainedProjectionDifference

@[expose] public section

/-! Exact-rate block composition for the four projection variants. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom SmallFieldBlocks SFBounds SequenceOperators BlockCalc RelativeAverage
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {S : SeqDom} {G : GaugeGroup N} (hG : G.LieInput)
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Form" => Fine → Mat
local notation "Op" => Module.End ℂ Form
local notation "logM" => fun W : Matˣ => LogM (W : Mat)
local notation "spacing[" y "]" => (SequenceAverages.a0 S * aB S y)
local notation "eps" => (Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ))

/-- Summation rates in the manuscript range all use the same (c_Sigma). -/
theorem retained_projection_summation
    {δ β ρ r : ℝ} (hδ : 0 < δ) (hβ : 0 < β) (hρ : 0 < ρ)
    (hSep : S.toContSeq.r1 β ρ ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (h₀ : δ / 2 ^ (16 : ℕ) ≤ β * ρ) (h₁ : β * ρ ≤ δ) (hr : β * ρ ≤ r)
    (y : Bp S) :
    (∑ z : Bp S, Real.exp (-(r * dB S y z))) ≤ projectionSummationConstant S δ := by
  have hSum := S.summation_fine hβ hρ hSep y.2
  have hLe : (∑ z : Bp S, Real.exp (-(r * dB S y z))) ≤
      ∑ z : Bp S, Real.exp (-((β * ρ) * dB S y z)) :=
    Finset.sum_le_sum fun z _ => Real.exp_le_exp.mpr
      (neg_le_neg (mul_le_mul_of_nonneg_right hr (S.dF_nonneg _ _)))
  refine hLe.trans ?_
  change (∑ z : Bp S, Real.exp (-((β * ρ) * S.dF y.1 z.1))) ≤ _
  rw [Finset.sum_coe_sort (detB S.toDomSeq) (fun z => Real.exp (-((β * ρ) * S.dF y.1 z)))]
  refine hSum.trans ?_
  have hδp : 0 < δ / 2 ^ (16 : ℕ) := by positivity
  have hi := (inv_le_inv₀ (mul_pos hβ hρ) hδp).mpr h₀
  have hE : Real.exp (2 * (β * ρ)) ≤ Real.exp (2 * δ) :=
    Real.exp_le_exp.mpr (by linarith only [h₁])
  change (2 : ℝ)^21 * (S.L : ℝ)^8 * Real.exp (2 * (β * ρ)) * (β * ρ)⁻¹^4 ≤ _
  calc
    _ ≤ (2 : ℝ)^21 * (S.L : ℝ)^8 * Real.exp (2 * δ) * (δ / 2^(16 : ℕ))⁻¹^4 := by
      gcongr
    _ = _ := by
      unfold projectionSummationConstant
      rw [inv_div, div_eq_mul_inv, mul_pow]
      ring

private theorem retained_projection_middle_value_lie
    (U : Config N (SequenceAverages.N0 S)) (D : Set Fine)
    (hW : ∀ y ∈ detB S.toDomSeq, ∀ x ∈ Blk S.toDomSeq (S.toDomSeq.sc y) y,
      Wf S U y x ∈ G.complexified)
    (f : Form) (x : Fine) : Qsd S U (blockSiteInverse hG S D U f) x ∈ G.lieC := by
  classical
  let v := blockSiteInverse hG S D U f
  let y := bc S.toDomSeq x
  have hy := bc_mem_detB S x
  have hv := congrFun (LinearMap.congr_fun (blockSiteCorner_inverse hG S D U) f) y
  change blockSiteCorner hG S D v y = v y at hv
  rw [blockSiteCorner_apply] at hv
  have hLie : v y ∈ G.lieC := by
    split_ifs at hv
    · exact hv ▸ proj_mem hG _
    · exact hv ▸ (G.lieCSubmodule hG).zero_mem
  have hq : Qsd S U v = QpStar S (Wf S U) (extB S (RpL S v)) :=
    QpseqStar_eq S U (RpL S v)
  change Qsd S U v x ∈ G.lieC
  rw [hq]
  change Ad (Wf S U y x)⁻¹ (extB S (RpL S v) y) ∈ G.lieC
  rw [extB_RpL, ite_eq_left hy]
  exact GaugeGroup.Ad_mem_lieC hG (G.complexified.inv_mem (hW y hy x (mem_blk_bc S x))) hLie

/-- The scalar factors carry the physical spacing to order two without
a difference and to order one with either signed difference. -/
def RetainedProjectionScalarFactors (G : GaugeGroup N)
    (U : Config N (SequenceAverages.N0 S)) (F : Op) (B ρ : ℝ) : Prop :=
  ∀ l, RetainedProjectionSourceBound G (projectionDifference S U l * F)
    B ρ (projectionSpacingPower l) ∧
  RetainedProjectionSourceBound G (F * projectionDifference S U l)
    B ρ (projectionSpacingPower l)

omit [NeZero N] in
/-- Clause (i) of the domain-difference lemma gives both ambient scalar
factors with (B'_{G'}). -/
theorem retained_projection_scalar_factors_of_walk
    (U : Config N (SequenceAverages.N0 S)) (F : Op) {δ Bsf Cn : ℝ}
    (hB : 0 ≤ Bsf) (hCn : 1 ≤ Cn)
    (h : RetainedDomainDifferenceGlobalBounds G U F δ Bsf Cn) :
    RetainedProjectionScalarFactors G U F (2304 * Cn * Bsf) (δ / 2) := by
  intro l
  have hScale : 96 * Bsf ≤ 2304 * Cn * Bsf := by
    nlinarith only [hB, mul_nonneg (show 0 ≤ Cn - 1 by linarith) hB]
  rcases l with _ | ⟨b, μ⟩
  · have hnone : RetainedProjectionSourceBound G F (2304 * Cn * Bsf) (δ / 2) (2 : ℤ) := by
      intro f hf y
      refine (h f hf y).1.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hScale (sq_nonneg _)) ?_)
      exact Finset.sum_nonneg fun z _ => mul_nonneg (Real.exp_pos _).le (nrmB_nonneg f z)
    simpa only [projectionDifference, projectionSpacingPower, Nat.cast_ofNat, one_mul, mul_one]
      using And.intro hnone hnone
  · constructor
    · intro f hf y
      simpa only [projectionDifference, projectionSpacingPower, Nat.cast_one, zpow_one, mul_apply_eq_comp]
        using ((h f hf y).2 b μ).1
    · intro f hf y
      simpa only [projectionDifference, projectionSpacingPower, Nat.cast_one, zpow_one, mul_apply_eq_comp]
        using ((h f hf y).2 b μ).2

set_option maxHeartbeats 2800000 in
set_option maxRecDepth 5000 in
/-- The three non-pointwise factors use quarter fractions of the decay
in the two compositions. This retains at least one half of their
common rate. -/
theorem retained_projection_blocks
    (U : Config N (SequenceAverages.N0 S)) (D : Set Fine) {B Bc cSum ρ : ℝ}
    (hB : 0 ≤ B) (hBc : 0 ≤ Bc) (hρ : 0 ≤ ρ)
    (hε : eps ≤ ρ / 64)
    (hSum : ∀ y : Bp S, (∑ z : Bp S, Real.exp (-(3 * ρ / 32 * dB S y z))) ≤ cSum)
    (hW : ∀ y ∈ detB S.toDomSeq, ∀ x ∈ Blk S.toDomSeq (S.toDomSeq.sc y) y,
      Wf S U y x ∈ G.complexified ∧
      ∀ Z : Mat, ‖Ad (Wf S U y x) Z‖ ≤ 2 * ‖Z‖ ∧ ‖Ad (Wf S U y x)⁻¹ Z‖ ≤ 2 * ‖Z‖)
    (hF : RetainedProjectionScalarFactors G U
      (Gp S hG (fun _ => True) logM U 1 D) B ρ)
    (hC : BB (fun y => spacing[y]) (dB S) (blockSiteInverse hG S D U)
      (nrmD S) (nrmD S) Finset.univ Finset.univ Bc (-4) ρ)
    (l r : Option (Bool × Fin 4)) :
    RetainedProjectionSourceBound G
      (retainedProjectionVariant U (PsD S hG (fun _ => True) logM U 1 D) l r)
      (2^8 * cSum^2 * (S.L : ℝ)^6 * B^2 * Bc) (ρ / 2) (retainedProjectionOrder l r) := by
  classical
  let F := Gp S hG (fun _ => True) logM U 1 D
  let P := PsD S hG (fun _ => True) logM U 1 D
  let C := blockSiteInverse hG S D U
  let A (y : Bp S) := spacing[y]
  let L : Op := projectionDifference S U l * F
  let R : Op := F * projectionDifference S U r
  let pL : ℤ := projectionSpacingPower l
  let pR : ℤ := projectionSpacingPower r
  let LieForm := { f : Form // ∀ z, f z ∈ G.lieC }
  let L' (f : LieForm) := L f.1
  let R' (f : LieForm) := R f.1
  let M (f : Form) : LieForm :=
    ⟨Qsd S U (C (Qd S U f)), retained_projection_middle_value_lie hG U D
      (fun y hy x hx => (hW y hy x hx).1) (Qd S U f)⟩
  let nrmLie (f : LieForm) := nrmB S f.1
  have hnL (f : LieForm) (y : Bp S) : 0 ≤ nrmLie f y := nrmB_nonneg f.1 y
  have hnB (f : Form) (y : Bp S) : 0 ≤ nrmB S f y := nrmB_nonneg f y
  have hA (y : Bp S) : 0 < A y := mul_pos (SequenceAverages.a0_pos S) (aB_pos S y)
  have hL₁ : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have hε₀ : 0 ≤ eps := div_nonneg (Real.log_nonneg hL₁) S.RMS_pos.le
  have hUp (y z : Bp S) : A z ≤ S.L * A y * Real.exp (eps * dB S y z) := by
    calc
      _ ≤ SequenceAverages.a0 S * (S.L * aB S y * Real.exp (eps * dB S y z)) :=
        mul_le_mul_of_nonneg_left (aB_up S y z) (SequenceAverages.a0_pos S).le
      _ = _ := by dsimp only [A]; ring
  have hDown (y z : Bp S) : (A z)⁻¹ ≤ S.L * (A y)⁻¹ * Real.exp (eps * dB S y z) := by
    dsimp only [A]
    rw [mul_inv, mul_inv]
    exact (mul_le_mul_of_nonneg_left (aB_dn S y z) (inv_nonneg.mpr (SequenceAverages.a0_pos S).le)).trans_eq
      (by ring)
  have hL : BB A (dB S) L' nrmLie (nrmB S) Finset.univ Finset.univ B pL ρ :=
    fun v y => ⟨fun hy => (hy (Finset.mem_univ _)).elim, fun _ => (hF l).1 v.1 v.2 y⟩
  have hR : BB A (dB S) R' nrmLie (nrmB S) Finset.univ Finset.univ B pR ρ :=
    fun v y => ⟨fun hy => (hy (Finset.mem_univ _)).elim, fun _ => (hF r).2 v.1 v.2 y⟩
  have hWS := fun y hy x hx => (hW y hy x hx).2
  have hCQ := BB_diag_right (fun y => S.dF_self y.1) hnB (nrmD_nonneg S)
    (by norm_num : (0 : ℝ) ≤ 2) hC (Qd_le S U hWS)
    (fun y _ => mul_nonneg hBc (zpow_pos (hA y) _).le)
  have hQ := BB_diag_left (by norm_num : (0 : ℝ) ≤ 2) (Qsd_le S U hWS) hCQ hnB
  have hM : BB A (dB S) M (nrmB S) nrmLie Finset.univ Finset.univ (2 * (Bc * 2)) (-4) ρ :=
    fun f y => hQ f y
  have hM₀ : 0 ≤ 2 * (Bc * 2) := by positivity
  have hpR : pR.natAbs ≤ 2 := by cases r <;> simp [pR, projectionSpacingPower]
  have hpCR : (-4 + pR).natAbs ≤ 3 := by cases r <;> simp [pR, projectionSpacingPower]
  have hRrate : (pR.natAbs : ℝ) * eps ≤ (1 / 4 : ℝ) * ρ / 2 := by
    have h : (pR.natAbs : ℝ) ≤ 2 := by exact_mod_cast hpR
    have hr := mul_le_mul_of_nonneg_right h hε₀
    linarith only [hr, hε, hρ]
  let ρ₁ := (1 - 1 / 4 : ℝ) * ρ
  have hρ₁ : 0 ≤ ρ₁ := by dsimp only [ρ₁]; linarith only [hρ]
  have hLrate : ((-4 + pR).natAbs : ℝ) * eps ≤ (1 / 4 : ℝ) * ρ₁ / 2 := by
    have h : ((-4 + pR).natAbs : ℝ) ≤ 3 := by exact_mod_cast hpCR
    have hr := mul_le_mul_of_nonneg_right h hε₀
    dsimp only [ρ₁]
    linarith only [hr, hε, hρ]
  have hSum₁ (y : Bp S) : (∑ z : Bp S, Real.exp (-((1 / 4 : ℝ) * ρ / 2 * dB S y z))) ≤ cSum := by
    refine (Finset.sum_le_sum fun z _ => Real.exp_le_exp.mpr (neg_le_neg
      (mul_le_mul_of_nonneg_right (by linarith only [hρ]) (S.dF_nonneg _ _)))).trans (hSum y)
  have hSum₂ (y : Bp S) : (∑ z : Bp S, Real.exp (-((1 / 4 : ℝ) * ρ₁ / 2 * dB S y z))) ≤ cSum := by
    simpa only [show (1 / 4 : ℝ) * ρ₁ / 2 = 3 * ρ / 32 by dsimp only [ρ₁]; ring] using hSum y
  have hCsum : 0 ≤ cSum := (Finset.sum_nonneg fun z _ => (Real.exp_pos _).le).trans
    (hSum ⟨bc S.toDomSeq 0, bc_mem_detB S 0⟩)
  have hTri (x y z : Bp S) := S.dF_triangle x.1 y.1 z.1
  have hMR := BB_comp hA (dB_nonneg S) hTri hL₁ hε₀ hUp hDown hnL hnB
    hM₀ hB hρ (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num : (1 / 4 : ℝ) ≤ 1) hRrate hSum₁ hM hR
  have hL' := BB_rate_mono (dB_nonneg S) hnL (fun y _ => mul_nonneg hB (zpow_pos (hA y) _).le)
    (show ρ₁ ≤ ρ by dsimp only [ρ₁]; linarith only [hρ]) hL
  have hProd := BB_comp hA (dB_nonneg S) hTri hL₁ hε₀ hUp hDown hnL hnL
    hB (by positivity) hρ₁ (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num : (1 / 4 : ℝ) ≤ 1)
    hLrate hSum₂ hL' hMR
  have hProd' := BB_rate_mono (dB_nonneg S) hnL
    (fun y _ => mul_nonneg (by positivity) (zpow_pos (hA y) _).le)
    (show ρ / 2 ≤ (1 - 1 / 4 : ℝ) * ρ₁ by dsimp only [ρ₁]; linarith only [hρ]) hProd
  have hCoeff : cSum * (S.L : ℝ)^(-4 + pR).natAbs *
      (B * (cSum * (S.L : ℝ)^pR.natAbs * (2 * (Bc * 2) * B))) ≤
      2^8 * cSum^2 * (S.L : ℝ)^6 * B^2 * Bc := by
    have hPow : ((S.L : ℝ)^(-4 + pR).natAbs) * (S.L : ℝ)^pR.natAbs ≤ (S.L : ℝ)^6 := by
      rw [← pow_add]
      exact pow_le_pow_right₀ hL₁ (by omega)
    calc
      _ = 4 * cSum^2 * B^2 * Bc * ((S.L : ℝ)^(-4 + pR).natAbs * (S.L : ℝ)^pR.natAbs) := by ring
      _ ≤ 4 * cSum^2 * B^2 * Bc * (S.L : ℝ)^6 :=
        mul_le_mul_of_nonneg_left hPow (by positivity)
      _ ≤ _ := by
        have h := mul_le_mul_of_nonneg_right (by norm_num : (4 : ℝ) ≤ 2^8)
          (show 0 ≤ cSum^2 * B^2 * Bc * (S.L : ℝ)^6 by positivity)
        linarith only [h]
  have hBB := BB_mono hnL hA hCoeff hProd'
  have hP : P = F * Qsd S U * C * Qd S U * F := block_site_projection_formula hG S D U
  have hLR : retainedProjectionVariant U P l r = L * Qsd S U * C * Qd S U * R := by
    unfold retainedProjectionVariant
    rw [hP]
    dsimp only [L, R, C]
    noncomm_ring
  intro f hf y
  have hfBB := (hBB ⟨f, hf⟩ y).2 (Finset.mem_univ y)
  have he : pL + (-4 + pR) = retainedProjectionOrder l r := by
    unfold retainedProjectionOrder
    dsimp only [pL, pR]
    ring
  change nrmB S (retainedProjectionVariant U P l r f) y ≤ _
  rw [hLR]
  simpa only [L', R', M, nrmLie, Function.comp_apply, mul_apply_eq_comp, he, A] using hfBB

omit [NeZero N] in
/-- The block bound can be used at any smaller nonnegative rate. -/
theorem RetainedProjectionSourceBound.rate_mono
    {P : Op} {B r r' : ℝ} {p : ℤ} (hB : 0 ≤ B)
    (hr : r' ≤ r) (h : RetainedProjectionSourceBound G P B r p) :
    RetainedProjectionSourceBound G P B r' p := by
  intro f hf y
  have hy : 0 < spacing[y] := mul_pos (SequenceAverages.a0_pos S) (aB_pos S y)
  refine (h f hf y).trans (mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun z _ => ?_) (mul_nonneg hB (zpow_pos hy _).le))
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
    (neg_le_neg (mul_le_mul_of_nonneg_right hr (S.dF_nonneg _ _)))) (nrmB_nonneg f z)

/-- The original projection has the required coefficient and decay. -/
theorem retained_projection_global_blocks
    (U : Config N (SequenceAverages.N0 S)) (D : Set Fine) {δ Bsf Cn : ℝ}
    (hB : 0 ≤ Bsf) (hCn : 1 ≤ Cn) (hδ : 0 < δ)
    (hSep : S.toContSeq.r1 (1 / 4) (δ / 2 ^ (14 : ℕ)) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (hW : ∀ y ∈ detB S.toDomSeq, ∀ x ∈ Blk S.toDomSeq (S.toDomSeq.sc y) y,
      Wf S U y x ∈ G.complexified ∧
      ∀ Z : Mat, ‖Ad (Wf S U y x) Z‖ ≤ 2 * ‖Z‖ ∧ ‖Ad (Wf S U y x)⁻¹ Z‖ ≤ 2 * ‖Z‖)
    (hF : RetainedDomainDifferenceGlobalBounds G U
      (Gp S hG (fun _ => True) logM U 1 D) δ Bsf Cn)
    (hC : BB (fun y => spacing[y]) (dB S) (blockSiteInverse hG S D U)
      (nrmD S) (nrmD S) Finset.univ Finset.univ (96 * Bsf) (-4) (δ / 32))
    (l r : Option (Bool × Fin 4)) :
    RetainedProjectionSourceBound G
      (retainedProjectionVariant U (PsD S hG (fun _ => True) logM U 1 D) l r)
      (retainedProjectionCoefficient S.L (projectionSummationConstant S δ) Bsf Cn)
      (δ / 2^6) (retainedProjectionOrder l r) := by
  let B := 2304 * Cn * Bsf
  let ρ := δ / 32
  have hCn₀ := zero_le_one.trans hCn
  have hB₀ : 0 ≤ B := by dsimp only [B]; positivity
  have hε : eps ≤ ρ / 64 := by
    have hh := hSep
    change max 1 ((16 * Real.log S.L + 4) / ((1 / 4) * (δ / 2 ^ (14 : ℕ)))) ≤ _ at hh
    have h := (div_le_iff₀ (by positivity : (0 : ℝ) < 1 / 4 * (δ / 2 ^ (14 : ℕ)))).mp
      ((le_max_right _ _).trans hh)
    apply (div_le_iff₀ S.RMS_pos).mpr
    have hpos := mul_nonneg hδ.le S.RMS_pos.le
    dsimp only [ρ]
    nlinarith only [h, hpos]
  have hSum (y : Bp S) := retained_projection_summation hδ (by norm_num : (0 : ℝ) < 1 / 4)
    (by positivity : 0 < δ / 2 ^ (14 : ℕ)) hSep
    (by norm_num; linarith only [hδ]) (by norm_num; linarith only [hδ])
    (r := 3 * ρ / 32) (by dsimp only [ρ]; norm_num; linarith only [hδ]) y
  have hF' (a : Option (Bool × Fin 4)) := retained_projection_scalar_factors_of_walk U
    (Gp S hG (fun _ => True) logM U 1 D) hB hCn hF a
  have hFs : RetainedProjectionScalarFactors G U (Gp S hG (fun _ => True) logM U 1 D) B ρ :=
    fun a => ⟨(hF' a).1.rate_mono hB₀ (by dsimp only [ρ]; linarith only [hδ]),
      (hF' a).2.rate_mono hB₀ (by dsimp only [ρ]; linarith only [hδ])⟩
  have hOut := retained_projection_blocks hG U D hB₀ (by positivity : 0 ≤ 96 * Bsf)
    (by positivity : 0 ≤ ρ) hε hSum hW hFs hC l r
  have hr : ρ / 2 = δ / 2 ^ (6 : ℕ) := by dsimp only [ρ]; norm_num; ring
  simpa only [retainedProjectionCoefficient, B, hr] using hOut

/-- The local projection has the corresponding coefficient with
the original small-field rate halved. -/
theorem retained_projection_local_blocks
    (U : Config N (SequenceAverages.N0 S)) (D : Set Fine) {δ Bsf : ℝ}
    (hB : 0 ≤ Bsf) (hδ : 0 < δ)
    (hSep : S.toContSeq.r1 (1 / 4) (δ / 4) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (hW : ∀ y ∈ detB S.toDomSeq, ∀ x ∈ Blk S.toDomSeq (S.toDomSeq.sc y) y,
      Wf S U y x ∈ G.complexified ∧
      ∀ Z : Mat, ‖Ad (Wf S U y x) Z‖ ≤ 2 * ‖Z‖ ∧ ‖Ad (Wf S U y x)⁻¹ Z‖ ≤ 2 * ‖Z‖)
    (hF : RetainedProjectionScalarFactors G U
      (Gp S hG (fun _ => True) logM U 1 D) Bsf δ)
    (hC : BB (fun y => spacing[y]) (dB S) (blockSiteInverse hG S D U)
      (nrmD S) (nrmD S) Finset.univ Finset.univ Bsf (-4) δ)
    (l r : Option (Bool × Fin 4)) :
    RetainedProjectionSourceBound G
      (retainedProjectionVariant U (PsD S hG (fun _ => True) logM U 1 D) l r)
      (retainedProjectionLocalCoefficient S.L (projectionSummationConstant S δ) Bsf)
      (δ / 2) (retainedProjectionOrder l r) := by
  have hε : eps ≤ δ / 64 := by
    have hh := hSep
    change max 1 ((16 * Real.log S.L + 4) / ((1 / 4) * (δ / 4))) ≤ _ at hh
    have h := (div_le_iff₀ (by positivity : (0 : ℝ) < 1 / 4 * (δ / 4))).mp
      ((le_max_right _ _).trans hh)
    apply (div_le_iff₀ S.RMS_pos).mpr
    have hpos := mul_nonneg hδ.le S.RMS_pos.le
    nlinarith only [h, hpos]
  have hSum (y : Bp S) := retained_projection_summation hδ
    (by norm_num : (0 : ℝ) < 1 / 4) (by positivity : 0 < δ / 4) hSep
    (by norm_num; linarith only [hδ]) (by linarith only [hδ])
    (r := 3 * δ / 32) (by linarith only [hδ]) y
  have hOut := retained_projection_blocks hG U D hB hB hδ.le hε hSum hW hF hC l r
  simpa only [retainedProjectionLocalCoefficient,
    show 2^8 * projectionSummationConstant S δ ^ 2 * (S.L : ℝ)^6 * Bsf^2 * Bsf =
      2^8 * projectionSummationConstant S δ ^ 2 * (S.L : ℝ)^6 * Bsf^3 by ring] using hOut

end

end CoreLean.WalkLocal
