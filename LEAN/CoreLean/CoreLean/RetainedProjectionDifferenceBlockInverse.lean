module

public import CoreLean.RetainedProjectionDifferenceMiddle
public import CoreLean.WalkDirichletBlockDifferenceBounds

@[expose] public section

/-! The sharp-rate block inverse comparison on the retained data. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom WalkBridge SmallFieldBlocks SFBounds SequenceOperators
  CompressedInverse BlockCalc
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {S : SeqDom} {G : GaugeGroup N} (hG : G.LieInput)
local notation "Fine[" T "]" => Site (SequenceAverages.N0 T)
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Form" => Fine[S] → Mat
local notation "Op" => Module.End ℂ Form
local notation "logM" => fun W : Matˣ => LogM (W : Mat)
local notation "a" => SequenceAverages.a0 S
local notation "spacing[" y "]" => (a * aB S y)
local notation "eps" => (Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ))
local notation "gap" => ((S.L : ℝ)^S.mM / (S.L : ℝ)^3)

omit [NeZero N] in
/-- The order-zero right factor leaves a quarter of the common rate
for each of the gap and the final distance. -/
theorem retained_projection_data_far_comp
    {L R : Form → Form} {Y O X : Finset (Bp S)} {B₁ B₂ r cSum D : ℝ}
    (hB₁ : 0 ≤ B₁) (hB₂ : 0 ≤ B₂) (hr : 0 ≤ r)
    (hSum : ∀ y : Bp S, (∑ z : Bp S, Real.exp (-(r / 2 * dB S y z))) ≤ cSum)
    (hFar : ∀ y ∈ Y, ∀ z ∈ O, D ≤ dB S y z)
    (hL : BB (aB S) (dB S) L (nrmD S) (nrmD S) Y Finset.univ B₁ (-4) r)
    (hR : BB (aB S) (dB S) R (nrmD S) (nrmD S) O X B₂ 0 r) :
    BB (aB S) (dB S) (L ∘ R) (nrmD S) (nrmD S) Y X
      (cSum * (B₁ * B₂) * Real.exp (-(r / 4 * D))) (-4) (r / 4) := by
  classical
  intro f y
  refine ⟨(hL (R f) y).1, fun hy => ((hL (R f) y).2 hy).trans ?_⟩
  let W := ∑ p ∈ X, Real.exp (-(r / 4 * dB S y p)) * nrmD S f p
  let A := B₂ * Real.exp (-(r / 4 * D)) * W
  have hW : 0 ≤ W := Finset.sum_nonneg fun p _ => mul_nonneg (Real.exp_pos _).le (nrmD_nonneg S f p)
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  have hPoint (z : Bp S) : Real.exp (-(r * dB S y z)) * nrmD S (R f) z ≤
      A * Real.exp (-(r / 2 * dB S y z)) := by
    by_cases hz : z ∈ O
    · have h := (hR f z).2 hz
      rw [zpow_zero, mul_one] at h
      calc
        _ ≤ Real.exp (-(r * dB S y z)) * (B₂ * ∑ p ∈ X, Real.exp (-(r * dB S z p)) * nrmD S f p) :=
          mul_le_mul_of_nonneg_left h (Real.exp_pos _).le
        _ = ∑ p ∈ X, (B₂ * nrmD S f p) *
            (Real.exp (-(r * dB S y z)) * Real.exp (-(r * dB S z p))) := by
          simp only [Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ => by ring
        _ ≤ ∑ p ∈ X, (B₂ * nrmD S f p) *
            (Real.exp (-(r / 4 * D)) * Real.exp (-(r / 2 * dB S y z)) *
              Real.exp (-(r / 4 * dB S y p))) := by
          refine Finset.sum_le_sum fun p _ => mul_le_mul_of_nonneg_left ?_
            (mul_nonneg hB₂ (nrmD_nonneg S f p))
          rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
          apply Real.exp_le_exp.mpr
          have hg := mul_le_mul_of_nonneg_left (hFar y hy z hz) (by positivity : 0 ≤ r / 4)
          have ht := mul_le_mul_of_nonneg_left (S.dF_triangle y.1 z.1 p.1)
            (by positivity : 0 ≤ r / 4)
          have hpos := mul_nonneg hr (S.dF_nonneg z.1 p.1)
          simp only [dB]
          dsimp only [dB] at hg
          linarith only [hg, ht, hpos]
        _ = _ := by
          dsimp only [A, W]
          rw [mul_assoc, mul_comm (∑ p ∈ X, Real.exp (-(r / 4 * dB S y p)) * nrmD S f p),
            ← mul_assoc, Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ => by ring
    · rw [(hR f z).1 hz, mul_zero]
      positivity
  have hOuter : 0 ≤ B₁ * aB S y ^ (-4 : ℤ) := mul_nonneg hB₁ (zpow_pos (aB_pos S y) _).le
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun z _ => hPoint z) hOuter).trans ?_
  rw [← Finset.mul_sum]
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hSum y) hA) hOuter).trans_eq
    (by dsimp only [A, W]; ring)

omit [NeZero N] in
private theorem retained_projection_data_half_comp (T : SeqDom)
    {V : Type*} {nrm : V → Bp T → ℝ} (hn : ∀ v y, 0 ≤ nrm v y)
    {L : V → Fine[T] → Mat} {R : (Fine[T] → Mat) → V}
    {O J I K : Finset (Bp T)} {b₁ b₂ r cSum : ℝ} {p₁ p₂ : ℤ}
    (hb₁ : 0 ≤ b₁) (hb₂ : 0 ≤ b₂) (hr : 0 ≤ r)
    (hε : (p₂.natAbs : ℝ) * (Real.log T.L / ((T.R * T.L ^ T.mM : ℕ) : ℝ)) ≤ r / 4)
    (hSum : ∀ y : Bp T, ∑ z : Bp T, Real.exp (-(r / 4 * dB T y z)) ≤ cSum)
    (hL : BBon (aB T) (dB T) L nrm (nrmD T) O J I b₁ p₁ r)
    (hR : BB (aB T) (dB T) R (nrmD T) nrm I K b₂ p₂ r) :
    BB (aB T) (dB T) (L ∘ R) (nrmD T) (nrmD T) O K
      (cSum * (T.L : ℝ)^p₂.natAbs * (b₁ * b₂)) (p₁ + p₂) (r / 2) := by
  have hL₀ : (1 : ℝ) ≤ T.L := by exact_mod_cast T.Lpos
  have hε₀ := div_nonneg (Real.log_nonneg hL₀) T.RMS_pos.le
  have hrate : (1 / 2 : ℝ) * r / 2 = r / 4 := by ring
  have h := BB_comp_on (aB_pos T) (dB_nonneg T)
    (fun x y z => T.dF_triangle x.1 y.1 z.1) hL₀ hε₀ (aB_up T) (aB_dn T)
    (nrmD_nonneg T) hn hb₁ hb₂ hr
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1)
    (by rwa [hrate]) (by rwa [hrate]) hL hR
  rwa [show (1 - 1 / 2 : ℝ) * r = r / 2 by ring] at h

omit [NeZero N] in
private theorem retained_projection_data_neg
    {L : Form → Form} {O I : Finset (Bp S)} {b r : ℝ} {p : ℤ}
    (h : BB (aB S) (dB S) L (nrmD S) (nrmD S) O I b p r) :
    BB (aB S) (dB S) (fun f => -L f) (nrmD S) (nrmD S) O I b p r := by
  intro f y
  simpa only [nrmD, Pi.neg_apply, norm_neg] using h f y

omit [NeZero N] in
private theorem retained_projection_one_sub_chiq
    (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R)
    (q : (toScales S hM hR).Idx) :
    1 - (chiq hM hR q : Op) = hmulL (fun z => 1 - chiC hM hR (q := q) z) := by
  refine LinearMap.ext fun f => funext fun x => ?_
  change f x - ((chiC hM hR (q := q) x : ℝ) : ℂ) • f x =
    (((1 - chiC hM hR (q := q) x : ℝ) : ℂ) • f x)
  rw [Complex.ofReal_sub, Complex.ofReal_one, sub_smul, one_smul]

private theorem retained_projection_window_identity {R : Type*} [Ring R]
    (J C χ X Xq Y Cq : R) :
    -(J * C * (-(χ * Xq * (1 - χ)) + χ * (X - Y) * χ + (1 - χ) * X * χ) * Cq * J) =
      -(-(J * C * (χ * Xq * (1 - χ) * Cq * J)) +
        J * C * (χ * (X - Y) * (χ * Cq * J)) + J * C * ((1 - χ) * X * (χ * Cq * J))) := by
  noncomm_ring

/-- The retained inverse sends all matrix-valued data into the Lie algebra. -/
theorem retained_projection_inverse_lie (T : SeqDom)
    (D : Set (Fine[T])) (U : Config N (SequenceAverages.N0 T))
    (f : Fine[T] → Mat) (x : Fine[T]) :
    blockSiteInverse hG T D U f x ∈ G.lieC := by
  let C := blockSiteInverse hG T D U
  have he := congrFun (LinearMap.congr_fun (blockSiteCorner_inverse hG T D U) f) x
  change blockSiteCorner hG T D (C f) x = C f x at he
  change C f x ∈ G.lieC
  rw [← he, blockSiteCorner_apply]
  split_ifs
  · exact proj_mem hG _
  · exact (G.lieCSubmodule hG).zero_mem

private theorem retained_projection_local_far
    (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R)
    {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)
    {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD)
    (U : Config N (SequenceAverages.N0 S))
    (q : (toScales S hM hR).Idx) (hq : (toDomainsDirichlet S hM hR hD).InD q)
    {k b δ c : ℝ} (hk : 0 ≤ k) (hb : 0 ≤ b) (hδ : 0 ≤ δ) :
    let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
    let Dl := scalarCubeDir (S := S) hM hR hme heM hD q
    let X := blockSiteOp hG T Dl U
    let C := blockSiteInverse hG T Dl U
    let χ : Op := chiq hM hR q
    let J : Op := hmulL (inC hM hR (q := q))
    BB (aB T) (dB T) (fun f : RetainedProjectionLieData T G => X f.1)
      (retainedProjectionLieDataNorm T G) (nrmD T) Finset.univ Finset.univ b 4 (δ / 2) →
    BB (aB T) (dB T) C (nrmD T) (nrmD T) Finset.univ Finset.univ k (-4) δ →
    4 * (Real.log T.L / ((T.R * T.L ^ T.mM : ℕ) : ℝ)) ≤ δ / 8 →
    (∀ y : Bp T, ∑ z : Bp T, Real.exp (-(δ / 8 * dB T y z)) ≤ c) →
    BB (aB S) (dB S) (χ * blockDirichletLocalOp hM hR hme heM hD hG U q *
        (1 - χ) * blockDirichletLocalInv hM hR hme heM hD hG U q * J : Op)
      (nrmD S) (nrmD S) (chF hM hR (q := q)) (inF hM hR (q := q))
      (c * (S.L : ℝ)^4 * (b * (k * Real.exp (-(δ / 2 * gap))))) 0 (δ / 4) := by
  classical
  intro T Dl X C χ J hX hC hε hSum
  let φ (z : Fine[S]) := 1 - chiC hM hR (q := q) z
  let ψ := inC hM hR (q := q)
  let O := Finset.univ.filter (fun y : Bp T => φ y.1 ≠ 0)
  let I := Finset.univ.filter (fun y : Bp T => ψ y.1 ≠ 0)
  have hFar : ∀ y ∈ O, ∀ z ∈ I, gap ≤ dB T y z := by
    intro y hy z hz
    have hd := dF_far_in hM hR (inD_of_inDdir S hM hR hD hq)
      (one_sub_chiC_ne hM hR (Finset.mem_filter.mp hy).2) (inC_ne hM hR (Finset.mem_filter.mp hz).2)
    exact hd.trans (dF_cube_ge hM hR hme heM (inD_of_inDdir S hM hR hD hq)
      (r := 0) (by norm_num) _ _)
  have hCut := BB_hmul_out T (φ := φ) (one_sub_chiC_abs (S := S) hM hR)
    (BB_pre_hmul T (ψ := ψ) (inC_abs (S := S) hM hR) hk hC)
  have hGain := BB_gain (nrmD_nonneg T) hδ
    (fun y _ => mul_nonneg hk (zpow_pos (aB_pos T y) _).le) hFar hCut
  let R (f : Fine[T] → Mat) : RetainedProjectionLieData T G :=
    ⟨hmul φ (C (hmul ψ f)), fun z => (G.lieCSubmodule hG).smul_mem ((φ z : ℝ) : ℂ)
      (retained_projection_inverse_lie hG T Dl U (hmul ψ f) z)⟩
  have hR' : BB (aB T) (dB T) R (nrmD T) (retainedProjectionLieDataNorm T G) O I
      (k * Real.exp (-(δ / 2 * gap))) (-4) (δ / 2) := hGain
  have hc : 0 ≤ c := (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le).trans
    (hSum ⟨bc T.toDomSeq 0, bc_mem_detB T 0⟩)
  have hn (f : RetainedProjectionLieData T G) (y : Bp T) : 0 ≤ retainedProjectionLieDataNorm T G f y :=
    nrmD_nonneg T f.1 y
  have hComp := retained_projection_data_half_comp T hn hb (mul_nonneg hk (Real.exp_pos _).le)
    (show 0 ≤ δ / 2 by positivity)
    (by rw [show (-4 : ℤ).natAbs = 4 by norm_num, Nat.cast_ofNat, show δ / 2 / 4 = δ / 8 by ring]; exact hε)
    (by rw [show δ / 2 / 4 = δ / 8 by ring]; exact hSum)
    (BBon_of_BB hX O) hR'
  rw [show (-4 : ℤ).natAbs = 4 by norm_num, show (4 : ℤ) + -4 = 0 by norm_num,
    show T.L = S.L from rfl, show δ / 2 / 2 = δ / 4 by ring] at hComp
  have ht := BB_given_of_local hM hR (inD_of_inDdir S hM hR hD hq) hme heM
    (Top := fun v => X (hmul φ (C v))) (φ := chiC hM hR (q := q)) (ψ := ψ)
    (chiC_near hM hR) (inC_near hM hR) (chiC_abs hM hR) (by positivity) (by positivity)
    (fun f y => hComp f y)
  have hXt : blockDirichletLocalOp hM hR hme heM hD hG U q = (show Op from X) := dite_eq_left hq
  have hCt : blockDirichletLocalInv hM hR hme heM hD hG U q = (show Op from C) := dite_eq_left hq
  rw [hXt, hCt, retained_projection_one_sub_chiq hM hR q]
  intro f y
  exact ht f y

set_option maxHeartbeats 5200000 in
set_option maxRecDepth 6000 in
/-- Compose the three window defects at their individual rates before
combining their bounds on the retained data. -/
theorem retained_projection_block_inverse_from_window_bounds
    (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R)
    {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)
    {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD)
    (U : Config N (SequenceAverages.N0 S))
    (q : (toScales S hM hR).Idx) (hq : (toDomainsDirichlet S hM hR hD).InD q)
    {bX bXl bC k bM δ cSum : ℝ}
    (hbX : 0 ≤ bX) (hbXl : 0 ≤ bXl) (hbC : 0 ≤ bC) (hk : 0 ≤ k)
    (hbM : 0 ≤ bM) (hδ : 0 ≤ δ) :
    let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
    let D := S.ef ⁻¹' ΩD
    let Dl := scalarCubeDir (S := S) hM hR hme heM hD q
    let X := blockSiteOp hG S D U
    let Xl := blockSiteOp hG T Dl U
    let Y := blockDirichletMixed hM hR hme heM hD hG U q
    let C := blockSiteInverse hG S D U
    let Cl : Op := blockSiteInverse hG T Dl U
    let χ : Op := chiq hM hR q
    let J : Op := hmulL (inC hM hR (q := q))
    let I := Finset.univ.filter fun y : Bp S => chiC hM hR (q := q) y.1 ≠ 0 ∧ y.1 ∈ BD S D
    IsUnit (ckern (piB S hG D)
      (Mop (Gp S hG (fun _ => True) logM U 1 D)
        (Qpseq S (fun _ => True) logM U) (QpseqStar S (fun _ => True) logM U))) →
    IsUnit (ckern (piB T hG Dl)
      (Mop (Gp T hG (fun _ => True) logM U 1 Dl)
        (Qpseq T (fun _ => True) logM U) (QpseqStar T (fun _ => True) logM U))) →
    BB (aB S) (dB S) (fun f : RetainedProjectionLieData S G => X f.1)
      (retainedProjectionLieDataNorm S G) (nrmD S) Finset.univ Finset.univ bX 4 (δ / 4) →
    BB (aB T) (dB T) (fun f : RetainedProjectionLieData T G => Xl f.1)
      (retainedProjectionLieDataNorm T G) (nrmD T) Finset.univ Finset.univ bXl 4 (δ / 2) →
    BB (aB S) (dB S) C (nrmD S) (nrmD S) Finset.univ Finset.univ bC (-4) (δ / 32) →
    BB (aB T) (dB T) (blockSiteInverse hG T Dl U) (nrmD T) (nrmD T)
      Finset.univ Finset.univ k (-4) δ →
    BBon (aB S) (dB S) (fun f : RetainedProjectionLieData S G => (χ * (X - Y)) f.1)
      (retainedProjectionLieDataNorm S G) (nrmD S)
      Finset.univ I I bM 4 (δ / 8) →
    4 * eps ≤ δ / 32 →
    4 * (Real.log T.L / ((T.R * T.L ^ T.mM : ℕ) : ℝ)) ≤ δ / 8 →
    (∀ y : Bp S, ∑ z : Bp S, Real.exp (-(δ / 128 * dB S y z)) ≤ cSum) →
    (∀ y : Bp T, ∑ z : Bp T, Real.exp (-(δ / 8 * dB T y z)) ≤ cSum) →
    let r₁ := cSum * (S.L : ℝ)^4 * (bXl * (k * Real.exp (-(δ / 2 * gap))))
    let r₂ := cSum * (S.L : ℝ)^4 * (bM * k)
    let r₃ := cSum * (S.L : ℝ)^4 * (bX * k)
    BB (aB S) (dB S) (J * (C - Cl) * J : Op) (nrmD S) (nrmD S)
      (inF hM hR (q := q)) (inF hM hR (q := q))
      (cSum * (bC * r₁) + cSum * (bC * r₂) + cSum * (bC * r₃) * Real.exp (-(δ / 128 * gap)))
      (-4) (δ / 128) := by
  classical
  intro T D Dl X Xl Y C Cl χ J I hK hKl hX hXl hC hCl hMiddle hεS hεT hSumS hSumT r₁ r₂ r₃
  let Xq : Op := blockDirichletLocalOp hM hR hme heM hD hG U q
  let Cq : Op := blockDirichletLocalInv hM hR hme heM hD hG U q
  let R₁ : Op := χ * Xq * (1 - χ) * Cq * J
  let R₂ : Op := χ * (X - Y) * (χ * Cq * J)
  let R₃ : Op := (1 - χ) * X * (χ * Cq * J)
  let O := Finset.univ.filter fun y : Bp S => 1 - chiC hM hR (q := q) y.1 ≠ 0
  let inner := inF hM hR (q := q)
  have hCq : Cq = Cl := dite_eq_left hq
  have hn := nrmD_nonneg (N := N) S
  have hnLie (f : RetainedProjectionLieData S G) (y : Bp S) : 0 ≤ retainedProjectionLieDataNorm S G f y :=
    hn f.1 y
  have hd := dB_nonneg S
  have hcSum : 0 ≤ cSum := (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le).trans
    (hSumS ⟨bc S.toDomSeq 0, bc_mem_detB S 0⟩)
  have hSum (ρ : ℝ) (hρ : δ / 128 ≤ ρ) (y : Bp S) :
      ∑ z : Bp S, Real.exp (-(ρ * dB S y z)) ≤ cSum :=
    (Finset.sum_le_sum fun z _ => Real.exp_le_exp.mpr
      (neg_le_neg (mul_le_mul_of_nonneg_right hρ (hd y z)))).trans (hSumS y)
  have hr₁ : 0 ≤ r₁ := by dsimp only [r₁]; positivity
  have hr₂ : 0 ≤ r₂ := by dsimp only [r₂]; positivity
  have hr₃ : 0 ≤ r₃ := by dsimp only [r₃]; positivity
  have hPow : (-4 : ℤ).natAbs = 4 := by norm_num
  have h1 : BB (aB S) (dB S) R₁ (nrmD S) (nrmD S) (chF hM hR (q := q)) inner r₁ 0 (δ / 4) :=
    retained_projection_local_far hG hM hR hme heM hD U q hq hk hbXl hδ hXl hCl hεT hSumT
  have hN := block_inverse_clip_near_bound_from_kernel hM hR hme heM hD hG U q hq hk hδ hCl
  have hLie (f : Form) (x : Fine[S]) : (χ * Cq * J) f x ∈ G.lieC := by
    change ((chiC hM hR (q := q) x : ℝ) : ℂ) • Cq (J f) x ∈ G.lieC
    rw [hCq]
    exact (G.lieCSubmodule hG).smul_mem _ (retained_projection_inverse_lie hG T Dl U (J f) x)
  let R : Form → RetainedProjectionLieData S G := fun f => ⟨(χ * Cq * J) f, hLie f⟩
  have hN' (ρ : ℝ) (hρ : ρ ≤ δ) :
      BB (aB S) (dB S) R (nrmD S) (retainedProjectionLieDataNorm S G) I inner k (-4) ρ :=
    fun f y => BB_rate_mono hd hn (fun y _ => mul_nonneg hk (zpow_pos (aB_pos S y) _).le) hρ hN f y
  have hR₂ : BB (aB S) (dB S) R₂ (nrmD S) (nrmD S) Finset.univ inner r₂ 0 (δ / 16) := by
    have h := retained_projection_data_half_comp S hnLie hbM hk (show 0 ≤ δ / 8 by positivity)
      (by rw [hPow, Nat.cast_ofNat]; linarith only [hεS])
      (by intro y; exact hSum _ (by linarith only [hδ]) y)
      hMiddle (hN' _ (by linarith only [hδ]))
    rw [hPow, show (4 : ℤ) + -4 = 0 by norm_num, show δ / 8 / 2 = δ / 16 by ring] at h
    intro f y
    exact h f y
  have hR₃ : BB (aB S) (dB S) R₃ (nrmD S) (nrmD S) O inner r₃ 0 (δ / 8) := by
    have h := retained_projection_data_half_comp S hnLie hbX hk (show 0 ≤ δ / 4 by positivity)
      (by rw [hPow, Nat.cast_ofNat]; linarith only [hεS, hδ])
      (by intro y; exact hSum _ (by linarith only [hδ]) y)
      (BBon_of_BB hX I) (hN' _ (by linarith only [hδ]))
    rw [hPow, show (4 : ℤ) + -4 = 0 by norm_num, show δ / 4 / 2 = δ / 8 by ring] at h
    dsimp only [R₃]
    rw [retained_projection_one_sub_chiq hM hR q]
    have hCut := BB_hmul_out S (φ := fun z => 1 - chiC hM hR (q := q) z) (one_sub_chiC_abs hM hR) h
    intro f y
    exact hCut f y
  have hJ : BB (aB S) (dB S) (J * C : Op) (nrmD S) (nrmD S) inner Finset.univ bC (-4) (δ / 32) :=
    BB_hmul_out S (inC_abs hM hR) hC
  have hAtCommon {A : Form → Form} {Y : Finset (Bp S)} {b ρ : ℝ} (hb : 0 ≤ b)
      (hρ : δ / 32 ≤ ρ) (h : BB (aB S) (dB S) A (nrmD S) (nrmD S) Y inner b 0 ρ) :=
    BB_rate_mono hd hn (fun y _ => mul_nonneg hb (zpow_pos (aB_pos S y) _).le) hρ h
  have hε0 : ((0 : ℤ).natAbs : ℝ) * eps ≤ (δ / 32) / 4 := by
    simp only [Int.natAbs_zero, Nat.cast_zero, zero_mul]
    positivity
  have hB1 := retained_projection_data_half_comp S hn hbC hr₁ (show 0 ≤ δ / 32 by positivity)
    hε0 (hSum _ (by linarith only [hδ])) (BBon_of_BB hJ _)
    (hAtCommon hr₁ (by linarith only [hδ]) h1)
  have hB2 := retained_projection_data_half_comp S hn hbC hr₂ (show 0 ≤ δ / 32 by positivity)
    hε0 (hSum _ (by linarith only [hδ])) (BBon_of_BB hJ _)
    (hAtCommon hr₂ (by linarith only [hδ]) hR₂)
  have hFar : ∀ y ∈ inner, ∀ z ∈ O, gap ≤ dB S y z := by
    intro y hy z hz
    unfold dB
    rw [S.dF_comm]
    exact dF_far_in hM hR (inD_of_inDdir S hM hR hD hq)
      (one_sub_chiC_ne hM hR (Finset.mem_filter.mp hz).2)
      (inC_ne hM hR (Finset.mem_filter.mp hy).2)
  have hB3 := retained_projection_data_far_comp hbC hr₃ (show 0 ≤ δ / 32 by positivity)
    (hSum _ (by linarith only [hδ])) hFar hJ
    (hAtCommon hr₃ (by linarith only [hδ]) hR₃)
  simp only [Int.natAbs_zero, pow_zero, mul_one, add_zero] at hB1 hB2
  have hRate : δ / 32 / 4 = δ / 128 := by ring
  rw [hRate] at hB3
  have hSmallRate {A : Form → Form} {b : ℝ} (hb : 0 ≤ b)
      (h : BB (aB S) (dB S) A (nrmD S) (nrmD S) inner inner b (-4) (δ / 32 / 2)) :=
    BB_rate_mono hd hn (fun y _ => mul_nonneg hb (zpow_pos (aB_pos S y) _).le)
      (show δ / 128 ≤ δ / 32 / 2 by linarith only [hδ]) h
  have hP1 := hSmallRate (by positivity) hB1
  have hP2 := hSmallRate (by positivity) hB2
  have hInv := block_inverse_clip_difference_inner hM hR hme heM hD hG U q hq hK hKl
  have hEq : J * (C - Cq) * J = -( -(J * C * R₁) + J * C * R₂ + J * C * R₃) := by
    change J * (C - Cq) * J = -(J * C * (-(χ * Xq * (1 - χ)) + χ * (X - Y) * χ +
      (1 - χ) * X * χ) * Cq * J) at hInv
    exact hInv.trans (retained_projection_window_identity J C χ X Xq Y Cq)
  have htri (u v : Form) (y : Bp S) : nrmD S (u + v) y ≤ nrmD S u y + nrmD S v y :=
    norm_add_le _ _
  have h := retained_projection_data_neg (BB_add htri hn
    (BB_add htri hn (retained_projection_data_neg hP1) hP2) hB3)
  refine BB_congr (fun f => ?_) h
  have he : J * (C - Cl) * J = -( -(J * C * R₁) + J * C * R₂ + J * C * R₃) :=
    (congrArg (fun K : Op => J * (C - K) * J) hCq).symm.trans hEq
  exact (LinearMap.congr_fun he f).symm

end

end CoreLean.WalkLocal
