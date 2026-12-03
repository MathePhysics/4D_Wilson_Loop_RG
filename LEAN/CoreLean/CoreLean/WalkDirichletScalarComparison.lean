import CoreLean.WalkScalarDirichletGradient
import CoreLean.WalkDirichletGreenDifference
import CoreLean.WalkZBound
import CoreLean.WalkCubeDistF
import CoreLean.WalkDomDiffInst

/-! Quantitative comparison of the scalar Green operators of the given
and clipped sequences. -/

namespace CoreLean
namespace WalkLocal

open Lattices WalkBridge PartitionUnity SmallFieldDecay SmallFieldBlocks SFBounds SFBox
  CompressedInverse SequenceOperators
open scoped Matrix.Norms.L2Operator

variable {S : SeqDom} (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R)
variable {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)
variable {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD)
variable {N : ℕ} [NeZero N] {G : GaugeGroup N} (hG : G.LieInput)
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Form" => Fine → Mat
local notation "Op" => Module.End ℂ Form

/-- Scalar operator defect in the physical units used for block kernels. -/
noncomputable def blockScalarDefect (U : Config N (SequenceAverages.N0 S))
    (q : (WalkBridge.toScales S hM hR).Idx) (hq : (toDomainsDirichlet S hM hR hD).InD q) : Op :=
  let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
  let D := S.ef ⁻¹' ΩD
  let C := scalarCubeDir (S := S) hM hR hme heM hD q
  let Al : Op := DeltaP T (fun _ => True) (fun W => LogM (W : Mat)) U 1
  piF0 hG D * DeltaP S (fun _ => True) (fun W => LogM (W : Mat)) U 1 - piF0 hG C * Al

open scoped Classical in
set_option maxHeartbeats 1800000 in
-- Both compressions are indicators times the same Lie-algebra projection.
/-- At a retained site, the clipped defect is the projection of the
unclipped defect. Outside the retained domain it is zero. -/
theorem block_scalar_defect_apply (U : Config N (SequenceAverages.N0 S))
    (q : (WalkBridge.toScales S hM hR).Idx) (hq : (toDomainsDirichlet S hM hR hD).InD q)
    (w : Form) (x : Fine) :
    blockScalarDefect hM hR hme heM hD hG U q hq w x =
      if S.ef x ∈ ΩD then
        ((((SequenceAverages.a0 S : ℝ) : ℂ) ^ 2)⁻¹) •
          piProj hG (Zq hM hR (inD_of_inDdir S hM hR hD hq) hme heM U w x)
      else 0 := by
  classical
  let hqt := inD_of_inDdir S hM hR hD hq
  let T := cubeT hM hR hqt hme heM
  let D := S.ef ⁻¹' ΩD
  let C : Set Fine := scalarCubeDir (S := S) hM hR hme heM hD q
  let B := cubeD (S := S) hM hR hqt hme heM
  let a : ℂ := (((SequenceAverages.a0 S : ℝ) : ℂ) ^ 2)⁻¹
  let AS : Op := DeltaS S.toDomSeq U (Wf S U)
  let AT : Op := DeltaS T.toDomSeq U (Wf T U)
  let FS : Op := DeltaP S (fun _ => True) (fun W => LogM (W : Mat)) U 1
  let FT : Op := DeltaP T (fun _ => True) (fun W => LogM (W : Mat)) U 1
  have hC : C = D ∩ B := by
    simp only [C, scalarCubeDir, dite_eq_left hq, D, B, cubeD] <;> rfl
  have hAS : FS w x = a • AS w x := congrFun (LinearMap.congr_fun (DeltaP_eq S U) w) x
  have hAT : FT w x = a • AT w x := congrFun (LinearMap.congr_fun (DeltaP_eq T U) w) x
  change D.indicator (fun z => piProj hG (FS w z)) x -
    C.indicator (fun z => piProj hG (FT w z)) x =
    if x ∈ D then a • piProj hG (Zq hM hR hqt hme heM U w x) else 0
  by_cases hx : x ∈ D
  · rw [ite_eq_left hx, Set.indicator_of_mem hx]
    have hZ : Zq hM hR hqt hme heM U w x = AS w x - piD B (AT w) x := rfl
    rw [hZ, piD_apply, hAS]
    by_cases hB : x ∈ B
    · have hlocal : x ∈ C := hC.symm ▸ (show x ∈ D ∩ B from ⟨hx, hB⟩)
      rw [Set.indicator_of_mem hlocal, ite_eq_left hB, hAT, proj_smul, proj_smul, ← smul_sub]
      congr 1
      rw [sub_eq_add_neg (AS w x), proj_add, ← neg_one_smul ℂ (AT w x), proj_smul,
        neg_one_smul, ← sub_eq_add_neg]
    · have hlocal : x ∉ C := fun hc => hB (hC ▸ hc).2
      rw [Set.indicator_of_notMem hlocal, ite_eq_right hB, sub_zero, sub_zero, proj_smul]
  · have hlocal : x ∉ C := fun hc => hx (hC ▸ hc).1
    rw [ite_eq_right hx, Set.indicator_of_notMem hx, Set.indicator_of_notMem hlocal, sub_self]

set_option maxHeartbeats 3300000 in
-- The three stencil estimates use the blocks of the given and local sequences.
/-- The defect removes the square of the local spacing from the value
bound. Its rate is unchanged apart from the bounded displacement of
the stencil. -/
theorem block_scalar_defect_profile (U : Config N (SequenceAverages.N0 S))
    (q : (WalkBridge.toScales S hM hR).Idx) (hq : (toDomainsDirichlet S hM hR hD).InD q)
    (hU : ∀ μ x (Z : Mat), ‖Ad (U μ x) Z‖ ≤ 2 * ‖Z‖ ∧ ‖Ad (U μ x)⁻¹ Z‖ ≤ 2 * ‖Z‖)
    (hWS : ∀ y ∈ detB S.toDomSeq, ∀ x ∈ Blk S.toDomSeq (S.toDomSeq.sc y) y, ∀ Z : Mat,
      ‖Ad (Wf S U y x) Z‖ ≤ 2 * ‖Z‖ ∧ ‖Ad (Wf S U y x)⁻¹ Z‖ ≤ 2 * ‖Z‖)
    (hWT : let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
      ∀ y ∈ detB T.toDomSeq, ∀ x ∈ Blk T.toDomSeq (T.toDomSeq.sc y) y, ∀ Z : Mat,
        ‖Ad (Wf T U y x) Z‖ ≤ 2 * ‖Z‖ ∧ ‖Ad (Wf T U y x)⁻¹ Z‖ ≤ 2 * ‖Z‖)
    (y₀ : Fine) {ρ m : ℝ} (hρ : 0 ≤ ρ) (hm : 0 ≤ m) (w : Form)
    (hsupp : ∀ z, z ∉ scalarCubeDir (S := S) hM hR hme heM hD q → w z = 0)
    (hw : let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
      ∀ z : Fine, ‖w z‖ ≤ (S.L : ℝ) ^ (2 * T.toDomSeq.sc z) *
        (m * Real.exp (-(ρ * S.dF (bc T.toDomSeq z) y₀)))) (x : Fine) :
    ‖blockScalarDefect hM hR hme heM hD hG U q hq w x‖ ≤
      ((SequenceAverages.a0 S ^ 2)⁻¹ * Real.sqrt N * 32 * (m * Real.exp (6 * ρ))) *
        Real.exp (-(ρ * S.dF (bc S.toDomSeq x) y₀)) := by
  classical
  let hqt := inD_of_inDdir S hM hR hD hq
  let T := cubeT hM hR hqt hme heM
  let B := cubeD (S := S) hM hR hqt hme heM
  let C : Set Fine := scalarCubeDir (S := S) hM hR hme heM hD q
  let y := bc S.toDomSeq x
  let a := SequenceAverages.a0 S
  let p := m * Real.exp (6 * ρ) * Real.exp (-(ρ * S.dF y y₀))
  have hp : 0 ≤ p := by dsimp only [p]; positivity
  have hC : C = (S.ef ⁻¹' ΩD) ∩ B := by
    simp only [C, scalarCubeDir, dite_eq_left hq, B, cubeD]
  have hsuppB (z : Fine) (hz : z ∉ B) : w z = 0 := by
    apply hsupp z
    change z ∉ C
    exact fun h => hz (hC ▸ h).2
  have hRM2 : 2 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) := by
    have hR2 : 2 * S.L ≤ S.R := by omega
    exact_mod_cast hR2.trans (Nat.le_mul_of_pos_right _ (pow_pos S.Lpos _))
  have hkey (z : Fine) (hz : S.dF y (bc T.toDomSeq z) ≤ 6) :
      ‖w z‖ ≤ (S.L : ℝ) ^ (2 * T.toDomSeq.sc z) * p := by
    have hd : S.dF y y₀ ≤ 6 + S.dF (bc T.toDomSeq z) y₀ := by
      have := S.dF_triangle y (bc T.toDomSeq z) y₀
      linarith
    have hexp : Real.exp (-(ρ * S.dF (bc T.toDomSeq z) y₀)) ≤
        Real.exp (6 * ρ) * Real.exp (-(ρ * S.dF y y₀)) := by
      rw [← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have := mul_le_mul_of_nonneg_left hd hρ
      linarith
    refine (hw z).trans ?_
    dsimp only [p]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact (mul_le_mul_of_nonneg_left hexp hm).trans (le_of_eq (by ring))
  have hbcT (z : Fine) : S.dF z (bc T.toDomSeq z) ≤ 2 :=
    dF_bcT_le hM hR hqt hme heM z
  have hxy : S.dF y x ≤ 2 := by rw [S.dF_comm]; exact dF_bc_le S x
  have hZ := Zq_bound hM hR hqt hme heM U hU hWS hWT w hsuppB x hp
    (fun z hz => hkey z (by
      have hc : bc S.toDomSeq z = y := bc_of_mem_blk S.toDomSeq (bc_mem_detB S x) hz
      have h1 := dF_bc_le S z
      rw [hc, S.dF_comm] at h1
      have h2 := hbcT z
      linarith [S.dF_triangle y z (bc T.toDomSeq z)]))
    (fun z hz => hkey z (by
      have hc : bc T.toDomSeq z = bc T.toDomSeq x :=
        bc_of_mem_blk T.toDomSeq (bc_mem_detB T x) hz
      have he := congrArg (fun t : Site (SequenceAverages.N0 T) => S.dF y t) hc
      exact (le_of_eq he).trans ((S.dF_triangle y x (bc T.toDomSeq x)).trans
        (by linarith only [hxy, hbcT x]))))
    (fun μ => ⟨hkey _ (by
      have hk := (dF_nbr_le hRM2 x μ).1
      linarith [hbcT (x + unit _ μ), S.dF_triangle y x (x + unit _ μ),
        S.dF_triangle y (x + unit _ μ) (bc T.toDomSeq (x + unit _ μ))]), hkey _ (by
      have hk := (dF_nbr_le hRM2 x μ).2
      linarith [hbcT (x - unit _ μ), S.dF_triangle y x (x - unit _ μ),
        S.dF_triangle y (x - unit _ μ) (bc T.toDomSeq (x - unit _ μ))])⟩)
  rw [block_scalar_defect_apply hM hR hme heM hD hG U q hq w x]
  split_ifs
  · rw [norm_smul, norm_inv, norm_pow, Complex.norm_real, Real.norm_of_nonneg (SequenceAverages.a0_pos S).le]
    calc
      _ ≤ (a ^ 2)⁻¹ * (Real.sqrt N * ‖Zq hM hR hqt hme heM U w x‖) :=
        mul_le_mul_of_nonneg_left (WalkGSeries.norm_piProj_le hG _) (by positivity)
      _ ≤ (a ^ 2)⁻¹ * (Real.sqrt N * (32 * p)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hZ (Real.sqrt_nonneg _)) (by positivity)
      _ = _ := by dsimp only [a, p, y]; ring
  · rw [norm_zero]
    positivity

set_option maxHeartbeats 3500000 in
-- The local and global sequences share the fine sites of the defect source.
/-- The localized scalar resolvent defect has half the original decay rate
and an exponential gain in the large-block size. -/
theorem block_scalar_clip_defect_profile (U : Config N (SequenceAverages.N0 S))
    (q : (WalkBridge.toScales S hM hR).Idx) (hq : (toDomainsDirichlet S hM hR hD).InD q)
    (hU : ∀ μ x (Z : Mat), ‖Ad (U μ x) Z‖ ≤ 2 * ‖Z‖ ∧ ‖Ad (U μ x)⁻¹ Z‖ ≤ 2 * ‖Z‖)
    (hWS : ∀ y ∈ detB S.toDomSeq, ∀ x ∈ Blk S.toDomSeq (S.toDomSeq.sc y) y, ∀ Z : Mat,
      ‖Ad (Wf S U y x) Z‖ ≤ 2 * ‖Z‖ ∧ ‖Ad (Wf S U y x)⁻¹ Z‖ ≤ 2 * ‖Z‖)
    (hWT : let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
      ∀ y ∈ detB T.toDomSeq, ∀ x ∈ Blk T.toDomSeq (T.toDomSeq.sc y) y, ∀ Z : Mat,
        ‖Ad (Wf T U y x) Z‖ ≤ 2 * ‖Z‖ ∧ ‖Ad (Wf T U y x)⁻¹ Z‖ ≤ 2 * ‖Z‖)
    (y₀ : Fine) (hy : dist (S.ef y₀) (cubeC (S := S) hM hR (q := q)) ≤ 2 * sM S q.1)
    (f : Form)
    {m : ℝ} (hm : 0 ≤ m)
    (hw : let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
      let C := scalarCubeDir (S := S) hM hR hme heM hD q
      ∀ z : Fine,
        ‖Gp T hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 C f z‖ ≤
          (S.L : ℝ) ^ (2 * T.toDomSeq.sc z) *
            (m * Real.exp (-(7 / 16 * dsf0 S * S.dF (bc T.toDomSeq z) y₀)))) :
    let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
    let C := scalarCubeDir (S := S) hM hR hme heM hD q
    let Fl : Op := Gp T hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 C
    let ρ := 7 / 16 * dsf0 S
    let σ := 7 / 32 * dsf0 S
    let ℓ := (S.L : ℝ) ^ S.mM / (S.L : ℝ) ^ 3 - 2
    let d := (SequenceAverages.a0 S ^ 2)⁻¹ * Real.sqrt N * 32 * (m * Real.exp (6 * ρ))
    ∀ z : Fine, ‖blockScalarDefect hM hR hme heM hD hG U q hq (Fl f) z‖ ≤
      (d * Real.exp (-(σ * ℓ))) * Real.exp (-(σ * S.dF (bc S.toDomSeq z) y₀)) := by
  classical
  dsimp only
  let hqt := inD_of_inDdir S hM hR hD hq
  let T := cubeT hM hR hqt hme heM
  let C : Set Fine := scalarCubeDir (S := S) hM hR hme heM hD q
  let Q : Op := piF0 hG C
  let Fl : Op := Gp T hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 C
  let δ := dsf0 S
  let ρ := 7 / 16 * δ
  let σ := 7 / 32 * δ
  let ℓ := (S.L : ℝ) ^ S.mM / (S.L : ℝ) ^ 3 - 2
  let d := (SequenceAverages.a0 S ^ 2)⁻¹ * Real.sqrt N * 32 * (m * Real.exp (6 * ρ))
  let w := Fl f
  let res := blockScalarDefect hM hR hme heM hD hG U q hq w
  have hρ : 0 ≤ ρ := by dsimp only [ρ, δ]; linarith [dsf0_pos S]
  have hσ : 0 ≤ σ := by dsimp only [σ, δ]; linarith [dsf0_pos S]
  have hd : 0 ≤ d := by dsimp only [d]; positivity
  have hsupp (z : Fine) (hz : z ∉ C) : w z = 0 := by
    let Al : Op := DeltaP T (fun _ => True) (fun W => LogM (W : Mat)) U 1
    change cinv Q Al f z = 0
    rw [cinv_apply]
    change C.indicator (fun x => piProj hG ((Ring.inverse (ckern Q Al) f) x)) z = (0 : Mat)
    exact Set.indicator_of_notMem hz _
  have hample (z : Fine) : ‖res z‖ ≤ d * Real.exp (-(ρ * S.dF (bc S.toDomSeq z) y₀)) :=
    block_scalar_defect_profile hM hR hme heM hD hG U q hq hU hWS hWT y₀ hρ hm w hsupp hw z
  have hnear : S.toDomSeq.sc y₀ ≤ (q.1 : ℕ) + 1 := by
    have hs := sM_pos (S := S) q.1
    exact sc_le_of_near hM hR hqt (by linarith)
  intro z
  change ‖res z‖ ≤ _
  by_cases hz : dist (S.ef z) (cubeC (S := S) hM hR (q := q)) ≤ 3 * sM S q.1
  · have hzero : res z = 0 :=
      block_scalar_defect_vanish_near hM hR hme heM hD hG U q hq w z hz
    rw [hzero, norm_zero]
    positivity
  · have hfar : ℓ ≤ S.dF (bc S.toDomSeq z) y₀ :=
      dF_far_cube S.one_le_R hnear hy (bc_mem_detB S z) (mem_blk_bc S z) (lt_of_not_ge hz)
    let t := S.dF (bc S.toDomSeq z) y₀
    have hrate : Real.exp (-(ρ * t)) =
        Real.exp (-(σ * t)) * Real.exp (-(σ * t)) := by
      rw [← Real.exp_add]
      congr 1
      dsimp only [ρ, σ]
      ring
    have hsmallD : Real.exp (-(σ * t)) ≤ Real.exp (-(σ * ℓ)) :=
      Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left hfar hσ))
    calc
      _ ≤ d * Real.exp (-(ρ * t)) := hample z
      _ = (d * Real.exp (-(σ * t))) * Real.exp (-(σ * t)) := by rw [hrate]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsmallD hd) (Real.exp_pos _).le

set_option maxHeartbeats 4200000 in
-- The far-defect estimate is inserted into the weighted global Green bound.
/-- Quantitative comparison on a clipped source near the cube. The local
Green value bound, with the local square of the spacing, gives a
comparison smaller by an exponential of the large-block size. -/
theorem block_green_clip_quantitative (U : Config N (SequenceAverages.N0 S))
    (hM3 : 3 ≤ S.mM) {α C1 C2 : ℝ} (hC10 : 0 ≤ C1)
    (hC1 : ∀ x y, |prof x - prof y| ≤ C1 * |x - y|) (hC20 : 0 ≤ C2)
    (hC2 : ∀ x a b, |prof (x + a + b) - prof (x + a) - prof (x + b) + prof x| ≤
      C2 * (|a| * |b|))
    (hsum : (S.toContSeq).r1 (7 / 16) (dsf0 S) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (hframe : ∀ q (hq : (toDomainsDirichlet S hM hR hD).InD q),
      Nonempty (ClippedScalarFrame (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM)
        (scalarCubeDir (S := S) hM hR hme heM hD q) U α (dsf0 S)))
    (hK : ∀ q, (toDomainsDirichlet S hM hR hD).InD q →
      IsUnit (ckern (piD (scalarCubeDir hM hR hme heM hD q))
        (scalarCubeOp hM hR hme heM hD U q)))
    (hsmall : 48 * (Cw S N (dsf0 S) α C1 C2 / (S.L : ℝ) ^ S.mM) *
      (S.toContSeq).c1 (7 / 16) (dsf0 S) < 1)
    (hcomm : ∀ f, SequenceOperators.piF0 hG Set.univ (DeltaS S.toDomSeq U (Wf S U) f) =
      DeltaS S.toDomSeq U (Wf S U) (SequenceOperators.piF0 hG Set.univ f))
    (q : (WalkBridge.toScales S hM hR).Idx) (hq : (toDomainsDirichlet S hM hR hD).InD q)
    (hU : ∀ μ x (Z : Mat), ‖Ad (U μ x) Z‖ ≤ 2 * ‖Z‖ ∧ ‖Ad (U μ x)⁻¹ Z‖ ≤ 2 * ‖Z‖)
    (hWS : ∀ y ∈ detB S.toDomSeq, ∀ x ∈ Blk S.toDomSeq (S.toDomSeq.sc y) y, ∀ Z : Mat,
      ‖Ad (Wf S U y x) Z‖ ≤ 2 * ‖Z‖ ∧ ‖Ad (Wf S U y x)⁻¹ Z‖ ≤ 2 * ‖Z‖)
    (hWT : let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
      ∀ y ∈ detB T.toDomSeq, ∀ x ∈ Blk T.toDomSeq (T.toDomSeq.sc y) y, ∀ Z : Mat,
        ‖Ad (Wf T U y x) Z‖ ≤ 2 * ‖Z‖ ∧ ‖Ad (Wf T U y x)⁻¹ Z‖ ≤ 2 * ‖Z‖)
    (hKl : let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
      let C := scalarCubeDir (S := S) hM hR hme heM hD q
      IsUnit (ckern (piF0 hG C) (DeltaP T (fun _ => True) (fun W => LogM (W : Mat)) U 1)))
    (y₀ : Fine) (hy : dist (S.ef y₀) (cubeC (S := S) hM hR (q := q)) ≤ 2 * sM S q.1)
    (f : Form) (hsrc : piF0 hG (scalarCubeDir (S := S) hM hR hme heM hD q) f = f)
    {m : ℝ} (hm : 0 ≤ m)
    (hw : let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
      let C := scalarCubeDir (S := S) hM hR hme heM hD q
      ∀ z : Fine,
        ‖Gp T hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 C f z‖ ≤
          (S.L : ℝ) ^ (2 * T.toDomSeq.sc z) *
            (m * Real.exp (-(7 / 16 * dsf0 S * S.dF (bc T.toDomSeq z) y₀)))) (x : Fine) :
    let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
    let C := scalarCubeDir (S := S) hM hR hme heM hD q
    let F := Gp S hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 (S.ef ⁻¹' ΩD)
    let Fl : Op := Gp T hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 C
    let c := (S.toContSeq).c1 (7 / 16) (dsf0 S)
    let r := 48 * max 0 (Cw S N (dsf0 S) α C1 C2 / (S.L : ℝ) ^ S.mM) * c
    let ρ := 7 / 16 * dsf0 S
    let σ := 7 / 32 * dsf0 S
    let ℓ := (S.L : ℝ) ^ S.mM / (S.L : ℝ) ^ 3 - 2
    let d := (SequenceAverages.a0 S ^ 2)⁻¹ * Real.sqrt N * 32 * (m * Real.exp (6 * ρ))
    ‖F f x - Fl f x‖ ≤ SequenceAverages.a0 S ^ 2 * Real.sqrt N *
      ((48 * (max 0 (scalarValueCoeff S N (dsf0 S)) * (S.L : ℝ) ^ (2 * S.toDomSeq.sc x)) *
        c * ((d * Real.exp (-(σ * ℓ))) * Real.exp (-(σ * S.dF (bc S.toDomSeq x) y₀)))) / (1 - r)) := by
  classical
  dsimp only
  let hqt := inD_of_inDdir S hM hR hD hq
  let T := cubeT hM hR hqt hme heM
  let C : Set Fine := scalarCubeDir (S := S) hM hR hme heM hD q
  let D := S.ef ⁻¹' ΩD
  let Q : Op := piF0 hG C
  let F : Op := Gp S hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 D
  let Fl : Op := Gp T hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 C
  let δ := dsf0 S
  let ρ := 7 / 16 * δ
  let σ := 7 / 32 * δ
  let ℓ := (S.L : ℝ) ^ S.mM / (S.L : ℝ) ^ 3 - 2
  let d := (SequenceAverages.a0 S ^ 2)⁻¹ * Real.sqrt N * 32 * (m * Real.exp (6 * ρ))
  let res := blockScalarDefect hM hR hme heM hD hG U q hq (Fl f)
  have hσ : 0 ≤ σ := by dsimp only [σ, δ]; linarith [dsf0_pos S]
  have hσρ : σ ≤ ρ := by dsimp only [σ, ρ, δ]; linarith [dsf0_pos S]
  have hd : 0 ≤ d := by dsimp only [d]; positivity
  have hres := block_scalar_clip_defect_profile hM hR hme heM hD hG U q hq hU hWS hWT
    y₀ hy f hm hw
  obtain ⟨hKglobal, hbound⟩ := block_scalar_green_profile hM hR hme heM hD hG U hM3 hC10 hC1
    hC20 hC2 hsum hframe hK hsmall hcomm hσ hσρ y₀ res (mul_nonneg hd (Real.exp_pos _).le) hres x
  have hcomp := block_green_clip_difference hM hR hme heM hD hG U q hq hKglobal hKl
  have he := congrFun (LinearMap.congr_fun hcomp f) x
  change F (Q f) x - Fl f x = -(F res x) at he
  rw [hsrc] at he
  change ‖F f x - Fl f x‖ ≤ _
  rw [he, norm_neg]
  exact hbound

set_option maxHeartbeats 3700000 in
-- The resolvent identity is applied before differentiating the fine output.
/-- Forward differentiation preserves the large-block gain of the
comparison between the global and clipped scalar Green operators. -/
theorem block_green_clip_gradient_quantitative (U : Config N (SequenceAverages.N0 S))
    (hM3 : 3 ≤ S.mM) {α C1 C2 : ℝ} (hC10 : 0 ≤ C1)
    (hC1 : ∀ x y, |prof x - prof y| ≤ C1 * |x - y|) (hC20 : 0 ≤ C2)
    (hC2 : ∀ x a b, |prof (x + a + b) - prof (x + a) - prof (x + b) + prof x| ≤
      C2 * (|a| * |b|))
    (hsum : (S.toContSeq).r1 (7 / 16) (dsf0 S) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (hframe : ∀ q (hq : (toDomainsDirichlet S hM hR hD).InD q),
      let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
      let D := scalarCubeDir (S := S) hM hR hme heM hD q
      ∃ F : ClippedScalarFrame T D U α (dsf0 S), ∀ μ z, z ∈ nearD T D →
        U μ z = (cfgX (truncD T D F.field)).gauge F.gauge μ z)
    (hK : ∀ q, (toDomainsDirichlet S hM hR hD).InD q →
      IsUnit (ckern (piD (scalarCubeDir hM hR hme heM hD q))
        (scalarCubeOp hM hR hme heM hD U q)))
    (hsmall : 48 * (Cw S N (dsf0 S) α C1 C2 / (S.L : ℝ) ^ S.mM) *
      (S.toContSeq).c1 (7 / 16) (dsf0 S) < 1)
    (hgroup : ∀ μ x, U μ x ∈ G.complexified)
    (hcomm : ∀ f, SequenceOperators.piF0 hG Set.univ (DeltaS S.toDomSeq U (Wf S U) f) =
      DeltaS S.toDomSeq U (Wf S U) (SequenceOperators.piF0 hG Set.univ f))
    (q : (WalkBridge.toScales S hM hR).Idx) (hq : (toDomainsDirichlet S hM hR hD).InD q)
    (hU : ∀ μ x (Z : Mat), ‖Ad (U μ x) Z‖ ≤ 2 * ‖Z‖ ∧ ‖Ad (U μ x)⁻¹ Z‖ ≤ 2 * ‖Z‖)
    (hWS : ∀ y ∈ detB S.toDomSeq, ∀ x ∈ Blk S.toDomSeq (S.toDomSeq.sc y) y, ∀ Z : Mat,
      ‖Ad (Wf S U y x) Z‖ ≤ 2 * ‖Z‖ ∧ ‖Ad (Wf S U y x)⁻¹ Z‖ ≤ 2 * ‖Z‖)
    (hWT : let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
      ∀ y ∈ detB T.toDomSeq, ∀ x ∈ Blk T.toDomSeq (T.toDomSeq.sc y) y, ∀ Z : Mat,
        ‖Ad (Wf T U y x) Z‖ ≤ 2 * ‖Z‖ ∧ ‖Ad (Wf T U y x)⁻¹ Z‖ ≤ 2 * ‖Z‖)
    (hKl : let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
      let C := scalarCubeDir (S := S) hM hR hme heM hD q
      IsUnit (ckern (piF0 hG C) (DeltaP T (fun _ => True) (fun W => LogM (W : Mat)) U 1)))
    (y₀ : Fine) (hy : dist (S.ef y₀) (cubeC (S := S) hM hR (q := q)) ≤ 2 * sM S q.1)
    (f : Form) (hsrc : piF0 hG (scalarCubeDir (S := S) hM hR hme heM hD q) f = f)
    {m : ℝ} (hm : 0 ≤ m)
    (hw : let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
      let C := scalarCubeDir (S := S) hM hR hme heM hD q
      ∀ z : Fine,
        ‖Gp T hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 C f z‖ ≤
          (S.L : ℝ) ^ (2 * T.toDomSeq.sc z) *
            (m * Real.exp (-(7 / 16 * dsf0 S * S.dF (bc T.toDomSeq z) y₀)))) (κ : Fin 4) (x : Fine) :
    let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
    let C := scalarCubeDir (S := S) hM hR hme heM hD q
    let F := Gp S hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 (S.ef ⁻¹' ΩD)
    let Fl : Op := Gp T hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 C
    let c := (S.toContSeq).c1 (7 / 16) (dsf0 S)
    let r := 48 * max 0 (Cw S N (dsf0 S) α C1 C2 / (S.L : ℝ) ^ S.mM) * c
    let ρ := 7 / 16 * dsf0 S
    let σ := 7 / 32 * dsf0 S
    let ℓ := (S.L : ℝ) ^ S.mM / (S.L : ℝ) ^ 3 - 2
    let d := (SequenceAverages.a0 S ^ 2)⁻¹ * Real.sqrt N * 32 * (m * Real.exp (6 * ρ))
    ‖Dfw 1 U κ (F f) x - Dfw 1 U κ (Fl f) x‖ ≤ SequenceAverages.a0 S ^ 2 * Real.sqrt N *
      ((48 * (scalarFirstGradientCoeff S N α (dsf0 S) C1 * (S.L : ℝ) ^ S.toDomSeq.sc x) *
        c * ((d * Real.exp (-(σ * ℓ))) * Real.exp (-(σ * S.dF (bc S.toDomSeq x) y₀)))) / (1 - r)) := by
  classical
  dsimp only
  let hqt := inD_of_inDdir S hM hR hD hq
  let T := cubeT hM hR hqt hme heM
  let C : Set Fine := scalarCubeDir (S := S) hM hR hme heM hD q
  let D := S.ef ⁻¹' ΩD
  let Q : Op := piF0 hG C
  let F : Op := Gp S hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 D
  let Fl : Op := Gp T hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 C
  let δ := dsf0 S
  let ρ := 7 / 16 * δ
  let σ := 7 / 32 * δ
  let ℓ := (S.L : ℝ) ^ S.mM / (S.L : ℝ) ^ 3 - 2
  let d := (SequenceAverages.a0 S ^ 2)⁻¹ * Real.sqrt N * 32 * (m * Real.exp (6 * ρ))
  let res := blockScalarDefect hM hR hme heM hD hG U q hq (Fl f)
  have hσ : 0 ≤ σ := by dsimp only [σ, δ]; linarith [dsf0_pos S]
  have hσρ : σ ≤ ρ := by dsimp only [σ, ρ, δ]; linarith [dsf0_pos S]
  have hd : 0 ≤ d := by dsimp only [d]; positivity
  have hres := block_scalar_clip_defect_profile hM hR hme heM hD hG U q hq hU hWS hWT
    y₀ hy f hm hw
  obtain ⟨hKglobal, hbound⟩ := block_scalar_green_gradient_profile hM hR hme heM hD hG U hM3
    hC10 hC1 hC20 hC2 hsum hframe hK hsmall hgroup hcomm hσ hσρ y₀ res
    (mul_nonneg hd (Real.exp_pos _).le) hres κ x
  have hcomp := block_green_clip_difference hM hR hme heM hD hG U q hq hKglobal hKl
  have he := LinearMap.congr_fun hcomp f
  change F (Q f) - Fl f = -(F res) at he
  rw [hsrc] at he
  have heD := congrArg (fun w : Form => DfwL S U κ w x) he
  change DfwL S U κ (F f - Fl f) x = DfwL S U κ (-F res) x at heD
  rw [map_sub, map_neg, Pi.sub_apply, Pi.neg_apply] at heD
  simp only [DfwL_apply] at heD
  change ‖Dfw 1 U κ (F f) x - Dfw 1 U κ (Fl f) x‖ ≤ _
  rw [heD, norm_neg]
  exact hbound

set_option maxHeartbeats 2600000 in
-- The local Green value bound is expressed in the given sequence's distance.
/-- The local value profile used by the comparison follows from the
clipped small-field frame for a source on one local block. -/
theorem clipped_green_values_at_given_distance (U : Config N (SequenceAverages.N0 S))
    (q : (WalkBridge.toScales S hM hR).Idx) (hq : (toDomainsDirichlet S hM hR hD).InD q)
    {α : ℝ}
    (F : ClippedScalarFrame (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM)
      (scalarCubeDir (S := S) hM hR hme heM hD q) U α (dsf0 S))
    (hcomm : let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
      let Δ : Op := DeltaS T.toDomSeq U (Wf T U)
      ∀ f : Form, piF0 hG Set.univ (Δ f) = Δ (piF0 hG Set.univ f))
    (hK : let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
      let Δ : Op := DeltaS T.toDomSeq U (Wf T U)
      IsUnit (ckern (piD (scalarCubeDir (S := S) hM hR hme heM hD q)) Δ))
    (y₀ : Fine) (hy₀ : y₀ ∈ detB (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).toDomSeq)
    (f : Form) {m : ℝ} (hm : 0 ≤ m) (hf : ∀ z, ‖f z‖ ≤ m)
    (hsupp : let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
      ∀ z : Fine, bc T.toDomSeq z ≠ y₀ → f z = 0) :
    let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
    let C := scalarCubeDir (S := S) hM hR hme heM hD q
    let A : Op := DeltaP T (fun _ => True) (fun W => LogM (W : Mat)) U 1
    let Fl : Op := Gp T hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 C
    let K := SequenceAverages.a0 T ^ 2 * Real.sqrt N *
      max 0 (scalarValueCoeff T N (dsf0 S)) * m
    IsUnit (ckern (piF0 hG C) A) ∧
      ∀ z : Fine, ‖Fl f z‖ ≤ (S.L : ℝ) ^ (2 * T.toDomSeq.sc z) *
        (K * Real.exp (-(7 / 16 * dsf0 S * S.dF (bc T.toDomSeq z) y₀))) := by
  dsimp only
  let hqt := inD_of_inDdir S hM hR hD hq
  let T := cubeT hM hR hqt hme heM
  let C : Set (Site (SequenceAverages.N0 T)) := scalarCubeDir (S := S) hM hR hme heM hD q
  refine ⟨Gp_exists_dir T hG U C hcomm hK, ?_⟩
  intro z
  have hval := clipped_block_green_values T C hG U F hcomm hK y₀ hy₀ f hm hf hsupp z
  have hdist := dF_cube_ge hM hR hme heM hqt (r := 0) (by norm_num) (bc T.toDomSeq z) y₀
  change S.dF (bc T.toDomSeq z) y₀ ≤ T.dF (bc T.toDomSeq z) y₀ at hdist
  have hδ := (dsf0_pos S).le
  have hexp : Real.exp (-(7 / 8 * dsf0 S * T.dF (bc T.toDomSeq z) y₀)) ≤
      Real.exp (-(7 / 16 * dsf0 S * S.dF (bc T.toDomSeq z) y₀)) := by
    refine Real.exp_le_exp.mpr ?_
    nlinarith only [mul_le_mul_of_nonneg_left hdist hδ, mul_nonneg hδ
      (S.dF_nonneg (bc T.toDomSeq z) y₀)]
  have hL : T.L = S.L := rfl
  refine hval.trans ?_
  change (SequenceAverages.a0 T ^ 2 * Real.sqrt N) *
      ((scalarValueCoeff T N (dsf0 S) * (T.L : ℝ) ^ (2 * T.toDomSeq.sc z)) *
        (m * Real.exp (-(7 / 8 * dsf0 S * T.dF (bc T.toDomSeq z) y₀)))) ≤ _
  rw [hL]
  calc
    _ ≤ (SequenceAverages.a0 T ^ 2 * Real.sqrt N) *
        ((max 0 (scalarValueCoeff T N (dsf0 S)) * (S.L : ℝ) ^ (2 * T.toDomSeq.sc z)) *
          (m * Real.exp (-(7 / 16 * dsf0 S * S.dF (bc T.toDomSeq z) y₀)))) := by
      gcongr
      exact le_max_right _ _
    _ = _ := by ring

end WalkLocal
end CoreLean
