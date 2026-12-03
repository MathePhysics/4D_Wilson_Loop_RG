import CoreLean.WalkDirichletScalarSquare
import CoreLean.WalkUnitsL2WDD

/-! The scalar resolvent comparison for a derivative on the source. -/

namespace CoreLean
namespace WalkLocal

open Lattices WalkBridge PartitionUnity SmallFieldBlocks SmallFieldDecay SFBounds SFBox
  CompressedInverse SequenceOperators BlockCalc
open scoped Matrix.Norms.L2Operator

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} (hG : G.LieInput)
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

private theorem inv_spacing_decay_le (T : SeqDom) {ρ σ : ℝ}
    (hε : Real.log T.L / ((T.R * T.L ^ T.mM : ℕ) : ℝ) ≤ ρ - σ)
    (x y : Site (SequenceAverages.N0 T)) :
    ((T.L : ℝ) ^ T.toDomSeq.sc y)⁻¹ * Real.exp (-(ρ * T.dF x y)) ≤
      (T.L : ℝ) * ((T.L : ℝ) ^ T.toDomSeq.sc x)⁻¹ * Real.exp (-(σ * T.dF x y)) := by
  refine (mul_le_mul_of_nonneg_right (pow_sc_le_dF T x y).2 (Real.exp_pos _).le).trans ?_
  rw [mul_assoc (_ * _), ← Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
  have h := mul_le_mul_of_nonneg_right hε (T.dF_nonneg x y)
  linarith only [h, show (ρ - σ) * T.dF x y = ρ * T.dF x y - σ * T.dF x y by ring]

set_option maxHeartbeats 1800000 in
-- Decomposition on a single source block leaves only its term in the kernel bound.
/-- A backward derivative of a source on one determining block has
the order-one clipped scalar Green estimate from that block. -/
theorem clipped_block_green_Dbw_values (T : SeqDom)
    (D : Set (Site (SequenceAverages.N0 T))) (U : Config N (SequenceAverages.N0 T))
    {α δ : ℝ} (F : ClippedScalarFrame T D U α δ)
    (hbond : ∀ μ z, z ∈ nearD T D →
      U μ z = (cfgX (truncD T D F.field)).gauge F.gauge μ z)
    (hU : ∀ μ x, U μ x ∈ G.complexified)
    (hcomm : ∀ f, piF0 hG Set.univ (DeltaS T.toDomSeq U (Wf T U) f) =
      DeltaS T.toDomSeq U (Wf T U) (piF0 hG Set.univ f))
    (hK : IsUnit (ckern (piD D) (DeltaS T.toDomSeq U (Wf T U))))
    (y₀ : Bp T) (f : Site (SequenceAverages.N0 T) → Mat) {m : ℝ} (hm : 0 ≤ m)
    (hf : ∀ x, ‖f x‖ ≤ m) (hsupp : ∀ x, bc T.toDomSeq x ≠ y₀.1 → f x = 0)
    (κ : Fin 4) (x : Site (SequenceAverages.N0 T)) :
    let K := SequenceAverages.a0 T ^ 2 * Real.sqrt N * scalarValueCoeff T N δ
    ‖Gp T hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 D (Dbw 1 U κ f) x‖ ≤
      K * (T.L : ℝ) ^ T.toDomSeq.sc x *
        (m * Real.exp (-(7 / 8 * δ * T.dF (bc T.toDomSeq x) y₀.1))) := by
  classical
  dsimp only
  let y : Bp T := ⟨bc T.toDomSeq x, bc_mem_detB T x⟩
  let K := SequenceAverages.a0 T ^ 2 * Real.sqrt N * scalarValueCoeff T N δ
  have hK₀ : 0 ≤ K := by
    have := F.estimate.Cv_nonneg
    dsimp only [K, scalarValueCoeff]
    positivity
  have hzero (z : Bp T) (hz : z ≠ y₀) : nrmB T f z = 0 := by
    refine le_antisymm (nrmB_le_of le_rfl fun t ht => ?_) (nrmB_nonneg f z)
    rw [hsupp t (fun he => hz (Subtype.ext ((bc_of_mem_blk T.toDomSeq z.2 ht).symm.trans he))), norm_zero]
  have hv := ((clipped_scalar_green_derivative_bounds hG T D U F hbond hU hcomm hK κ).2
    f y).2 (Finset.mem_univ y)
  refine (norm_le_nrmB _ y (mem_blk_bc T x)).trans (hv.trans ?_)
  change K * (aB T y ^ (1 : ℤ)) *
    (∑ z : Bp T, Real.exp (-(7 / 8 * δ * dB T y z)) * nrmB T f z) ≤ _
  rw [Finset.sum_eq_single_of_mem y₀ (Finset.mem_univ _) (fun z _ hz => by rw [hzero z hz, mul_zero])]
  simp only [aB, dB, zpow_one, y, sc_bc]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (nrmB_le_of hm (fun t _ => hf t)) (Real.exp_pos _).le) (by positivity : 0 ≤ K * _)).trans_eq ?_
  dsimp only [K]
  ring

variable {S : SeqDom} (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R)
variable {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)
variable {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD)
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Form" => Fine → Mat
local notation "Op" => Module.End ℂ Form

set_option maxHeartbeats 2700000 in
-- The source spacing is extracted before passing from the local distance to the given one.
/-- The clipped Green source derivative fits the value hypothesis of
the resolvent comparison with one inverse source spacing in the coefficient. -/
theorem clipped_green_Dbw_profile_at_given_distance
    (U : Config N (SequenceAverages.N0 S))
    (q : (WalkBridge.toScales S hM hR).Idx) (hq : (toDomainsDirichlet S hM hR hD).InD q)
    {α : ℝ}
    (F : ClippedScalarFrame (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM)
      (scalarCubeDir (S := S) hM hR hme heM hD q) U α (dsf0 S))
    (hbond : let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
      let D := scalarCubeDir (S := S) hM hR hme heM hD q
      ∀ μ z, z ∈ nearD T D → U μ z = (cfgX (truncD T D F.field)).gauge F.gauge μ z)
    (hU : ∀ μ x, U μ x ∈ G.complexified)
    (hcomm : let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
      ∀ f, piF0 hG Set.univ (DeltaS T.toDomSeq U (Wf T U) f) =
        DeltaS T.toDomSeq U (Wf T U) (piF0 hG Set.univ f))
    (hK : IsUnit (ckern (piD (scalarCubeDir hM hR hme heM hD q))
      (scalarCubeOp hM hR hme heM hD U q)))
    (hε : let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
      Real.log T.L / ((T.R * T.L ^ T.mM : ℕ) : ℝ) ≤ 7 / 16 * dsf0 S)
    (y₀ : Fine) (hy₀ : y₀ ∈ detB (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).toDomSeq)
    (hy : dist (S.ef y₀) (cubeC (S := S) hM hR (q := q)) ≤ 2 * sM S q.1)
    (f : Form) {m : ℝ} (hm : 0 ≤ m) (hf : ∀ z, ‖f z‖ ≤ m)
    (hsupp : let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
      ∀ z : Fine, bc T.toDomSeq z ≠ y₀ → f z = 0)
    (κ : Fin 4) :
    let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
    let C := scalarCubeDir (S := S) hM hR hme heM hD q
    let Fl : Op := Gp T hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 C
    let B := SequenceAverages.a0 T ^ 2 * Real.sqrt N * max 0 (scalarValueCoeff T N (dsf0 S))
    IsUnit (ckern (piF0 hG C) (DeltaP T (fun _ => True) (fun W => LogM (W : Mat)) U 1)) ∧
      ∀ z : Fine,
        ‖Fl (Dbw 1 U κ f) z‖ ≤ (S.L : ℝ) ^ (2 * T.toDomSeq.sc z) *
          (B * S.L * m * ((S.L : ℝ) ^ S.toDomSeq.sc y₀)⁻¹ *
            Real.exp (-(7 / 16 * dsf0 S * S.dF (bc T.toDomSeq z) y₀))) ∧
        ‖Fl (Dbw 1 U κ f) z‖ ≤
          (B * Real.exp (4 * (7 / 8 * dsf0 S))) * (S.L : ℝ) ^ S.toDomSeq.sc z *
            (m * Real.exp (-(7 / 64 * dsf0 S * S.dF (bc S.toDomSeq z) y₀))) := by
  dsimp only
  let hqt := inD_of_inDdir S hM hR hD hq
  let T := cubeT hM hR hqt hme heM
  let C : Set Fine := scalarCubeDir (S := S) hM hR hme heM hD q
  have hL : T.L = S.L := rfl
  have hKT : IsUnit (ckern (piD C) (DeltaS T.toDomSeq U (Wf T U))) := by
    have hop : scalarCubeOp hM hR hme heM hD U q =
        (show Op from DeltaS T.toDomSeq U (Wf T U)) := by
      simp only [scalarCubeOp, dite_eq_left hq]
      rfl
    rwa [hop] at hK
  refine ⟨Gp_exists_dir T hG U C hcomm hKT, ?_⟩
  intro z
  let B := SequenceAverages.a0 T ^ 2 * Real.sqrt N * max 0 (scalarValueCoeff T N (dsf0 S))
  let t (v : Fine) := (T.L : ℝ) ^ T.toDomSeq.sc v
  let y : Fine := bc T.toDomSeq z
  let ρ := 7 / 16 * dsf0 S
  have hρ : 0 ≤ ρ := by dsimp only [ρ]; linarith [dsf0_pos S]
  have hsc : T.toDomSeq.sc y₀ = S.toDomSeq.sc y₀ := by
    apply sc_near_eq hM hR hqt hme heM
    linarith [sM_pos (S := S) q.1]
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  have hL₀ : 0 < (T.L : ℝ) := by exact_mod_cast T.Lpos
  have hz : 0 < t z := by dsimp only [t]; positivity
  have hy₁ : 0 < t y₀ := by dsimp only [t]; positivity
  have hty : t y = t z := congrArg (fun n : ℕ => (T.L : ℝ) ^ n)
    (sc_bc T.toDomSeq (show Site (SequenceAverages.N0 T) from z))
  have hε' : Real.log T.L / ((T.R * T.L ^ T.mM : ℕ) : ℝ) ≤ (7 / 8 * dsf0 S) - ρ := by
    dsimp only [ρ]
    exact hε.trans_eq (by ring)
  have hv := clipped_block_green_Dbw_values hG T C U F hbond hU hcomm hKT
    ⟨y₀, hy₀⟩ f hm hf hsupp κ z
  have hcoef : SequenceAverages.a0 T ^ 2 * Real.sqrt N * scalarValueCoeff T N (dsf0 S) ≤ B :=
    mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity)
  have hvB : ‖Gp T hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 C (Dbw 1 U κ f) z‖ ≤
      B * t z * (m * Real.exp (-(7 / 8 * dsf0 S * T.dF y y₀))) :=
    hv.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcoef hz.le)
      (mul_nonneg hm (Real.exp_pos _).le))
  have hd := dF_cube_ge hM hR hme heM hqt (r := 0) (by norm_num) y y₀
  change S.dF y y₀ ≤ T.dF y y₀ at hd
  constructor
  · refine hvB.trans ?_
    have hdec := inv_spacing_decay_le T hε' y₀ y
    rw [T.dF_comm y₀ y] at hdec
    change (t y)⁻¹ * Real.exp (-(7 / 8 * dsf0 S * T.dF y y₀)) ≤
      (T.L : ℝ) * (t y₀)⁻¹ * Real.exp (-(ρ * T.dF y y₀)) at hdec
    rw [hty] at hdec
    have hdist := Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left hd hρ))
    calc
      _ = (t z ^ 2 * (B * m)) *
          ((t z)⁻¹ * Real.exp (-(7 / 8 * dsf0 S * T.dF y y₀))) := by
            field_simp [hz.ne'] <;> ring
      _ ≤ (t z ^ 2 * (B * m)) * ((T.L : ℝ) * (t y₀)⁻¹ * Real.exp (-(ρ * T.dF y y₀))) :=
        mul_le_mul_of_nonneg_left hdec (by positivity)
      _ ≤ (t z ^ 2 * (B * m)) * ((T.L : ℝ) * (t y₀)⁻¹ * Real.exp (-(ρ * S.dF y y₀))) := by
        gcongr
      _ = _ := by
        dsimp only [t, ρ, y]
        rw [hL, hsc, pow_mul']
        ring
  · refine hvB.trans ?_
    let b := 7 / 8 * dsf0 S
    let τ := 7 / 64 * dsf0 S
    let u := bc S.toDomSeq z
    have hb : 0 ≤ b := by dsimp only [b]; linarith [dsf0_pos S]
    have hτb : τ ≤ b := by dsimp only [τ, b]; linarith [dsf0_pos S]
    have hu : S.dF u z ≤ 2 := by rw [S.dF_comm]; exact dF_bc_le S z
    have hyz : S.dF z y ≤ 2 := dF_bcT_le hM hR hqt hme heM z
    have hdist : S.dF u y₀ ≤ 4 + T.dF y y₀ := by
      linarith only [S.dF_triangle u z y, S.dF_triangle u y y₀, hu, hyz, hd]
    have he : Real.exp (-(b * T.dF y y₀)) ≤ Real.exp (4 * b) * Real.exp (-(τ * S.dF u y₀)) := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      linarith only [mul_le_mul_of_nonneg_left hdist hb,
        mul_le_mul_of_nonneg_right hτb (S.dF_nonneg u y₀), mul_add b 4 (T.dF y y₀)]
    have ha : t z ≤ (S.L : ℝ) ^ S.toDomSeq.sc z := by
      dsimp only [t]
      rw [hL]
      exact pow_le_pow_right₀ (by exact_mod_cast S.Lpos) (sc_cube_le hM hR hqt hme heM z)
    refine (mul_le_mul (mul_le_mul_of_nonneg_left ha hB)
      (mul_le_mul_of_nonneg_left he hm) (by positivity) (by positivity)).trans_eq ?_
    dsimp only [b, τ, u]
    ring

set_option maxHeartbeats 4400000 in
-- The clipped source derivative controls the resolvent defect before either output estimate is applied.
/-- The clipped scalar comparison retains its exponential gain for a
backward source derivative, with or without a forward output derivative. -/
theorem block_green_clip_Dbw_quantitative (U : Config N (SequenceAverages.N0 S))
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
    (hcomm : ∀ f, piF0 hG Set.univ (DeltaS S.toDomSeq U (Wf S U) f) =
      DeltaS S.toDomSeq U (Wf S U) (piF0 hG Set.univ f))
    (q : (WalkBridge.toScales S hM hR).Idx) (hq : (toDomainsDirichlet S hM hR hD).InD q)
    (hU : ∀ μ x (Z : Mat), ‖Ad (U μ x) Z‖ ≤ 2 * ‖Z‖ ∧ ‖Ad (U μ x)⁻¹ Z‖ ≤ 2 * ‖Z‖)
    (hWS : ∀ y ∈ detB S.toDomSeq, ∀ x ∈ Blk S.toDomSeq (S.toDomSeq.sc y) y, ∀ Z : Mat,
      ‖Ad (Wf S U y x) Z‖ ≤ 2 * ‖Z‖ ∧ ‖Ad (Wf S U y x)⁻¹ Z‖ ≤ 2 * ‖Z‖)
    (hWT : let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
      ∀ y ∈ detB T.toDomSeq, ∀ x ∈ Blk T.toDomSeq (T.toDomSeq.sc y) y, ∀ Z : Mat,
        ‖Ad (Wf T U y x) Z‖ ≤ 2 * ‖Z‖ ∧ ‖Ad (Wf T U y x)⁻¹ Z‖ ≤ 2 * ‖Z‖)
    (hcommT : let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
      ∀ f, piF0 hG Set.univ (DeltaS T.toDomSeq U (Wf T U) f) =
        DeltaS T.toDomSeq U (Wf T U) (piF0 hG Set.univ f))
    (hεS : Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ) ≤ 7 / 64 * dsf0 S)
    (hεT : let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
      Real.log T.L / ((T.R * T.L ^ T.mM : ℕ) : ℝ) ≤ 7 / 16 * dsf0 S)
    (y₀ : Fine) (hy₀ : y₀ ∈ detB (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).toDomSeq)
    (hy : dist (S.ef y₀) (cubeC (S := S) hM hR (q := q)) ≤ 2 * sM S q.1)
    (f : Form) {m : ℝ} (hm : 0 ≤ m) (hf : ∀ z, ‖f z‖ ≤ m)
    (hsupp : let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
      ∀ z : Fine, bc T.toDomSeq z ≠ y₀ → f z = 0)
    (κ ν : Fin 4) (x : Fine) :
    let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
    let C := scalarCubeDir (S := S) hM hR hme heM hD q
    let F := Gp S hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 (S.ef ⁻¹' ΩD)
    let Fl : Op := Gp T hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 C
    let c := (S.toContSeq).c1 (7 / 16) (dsf0 S)
    let r := 48 * max 0 (Cw S N (dsf0 S) α C1 C2 / (S.L : ℝ) ^ S.mM) * c
    let Bl := SequenceAverages.a0 T ^ 2 * Real.sqrt N * max 0 (scalarValueCoeff T N (dsf0 S))
    let B (b : ℝ) := SequenceAverages.a0 S ^ 2 * Real.sqrt N * (48 * b * c / (1 - r))
    let K (b : ℝ) := B b * ((SequenceAverages.a0 S ^ 2)⁻¹ * Real.sqrt N * 32 *
      Real.exp (6 * (7 / 16 * dsf0 S))) * Bl * (S.L : ℝ) ^ 2
    let E := Real.exp (-(7 / 32 * dsf0 S * ((S.L : ℝ) ^ S.mM / (S.L : ℝ) ^ 3 - 2)))
    let w := (F * piF0 hG C - Fl) (Dbw 1 U ν f)
    let P := m * E * Real.exp (-(7 / 64 * dsf0 S * S.dF (bc S.toDomSeq x) y₀))
    ‖w x‖ ≤ K (max 0 (scalarValueCoeff S N (dsf0 S))) * (S.L : ℝ) ^ S.toDomSeq.sc x * P ∧
      ‖Dfw 1 U κ w x‖ ≤ K (scalarFirstGradientCoeff S N α (dsf0 S) C1) * P ∧
      ‖Fl (Dbw 1 U ν f) x‖ ≤
        (Bl * Real.exp (4 * (7 / 8 * dsf0 S))) * (S.L : ℝ) ^ S.toDomSeq.sc x *
          (m * Real.exp (-(7 / 64 * dsf0 S * S.dF (bc S.toDomSeq x) y₀))) := by
  dsimp only
  let hqt := inD_of_inDdir S hM hR hD hq
  let T := cubeT hM hR hqt hme heM
  let C := scalarCubeDir (S := S) hM hR hme heM hD q
  let F := Gp S hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 (S.ef ⁻¹' ΩD)
  let Fl : Op := Gp T hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 C
  let Q : Op := piF0 hG C
  let a (z : Fine) := (S.L : ℝ) ^ S.toDomSeq.sc z
  let c := (S.toContSeq).c1 (7 / 16) (dsf0 S)
  let k := Cw S N (dsf0 S) α C1 C2 / (S.L : ℝ) ^ S.mM
  let r := 48 * max 0 k * c
  let Bl := SequenceAverages.a0 T ^ 2 * Real.sqrt N * max 0 (scalarValueCoeff T N (dsf0 S))
  let B (b : ℝ) := SequenceAverages.a0 S ^ 2 * Real.sqrt N * (48 * b * c / (1 - r))
  let d := (SequenceAverages.a0 S ^ 2)⁻¹ * Real.sqrt N * 32 * Real.exp (6 * (7 / 16 * dsf0 S))
  let K (b : ℝ) := B b * d * Bl * (S.L : ℝ) ^ 2
  let σ := 7 / 32 * dsf0 S
  let τ := 7 / 64 * dsf0 S
  let E := Real.exp (-(σ * ((S.L : ℝ) ^ S.mM / (S.L : ℝ) ^ 3 - 2)))
  let g := Dbw 1 U ν f
  let w := (F * Q - Fl) g
  let P := m * E * Real.exp (-(τ * S.dF (bc S.toDomSeq x) y₀))
  let m' := Bl * S.L * m * (a y₀)⁻¹
  have hBl : 0 ≤ Bl := by dsimp only [Bl]; positivity
  have hm' : 0 ≤ m' := by dsimp only [m', a]; positivity
  have hc : 0 ≤ c := (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le).trans
    (hsum_inst S hsum ⟨bc S.toDomSeq x, bc_mem_detB S x⟩)
  have hr : r < 1 := by
    by_cases hk : 0 ≤ k
    · simpa only [r, max_eq_right hk] using hsmall
    · simp [r, max_eq_left (le_of_not_ge hk)]
  obtain ⟨frame, hbond⟩ := hframe q hq
  obtain ⟨hKl, hlocal⟩ := clipped_green_Dbw_profile_at_given_distance hG hM hR hme heM hD
    U q hq frame hbond hgroup hcommT (hK q hq) hεT y₀ hy₀ hy f hm hf hsupp ν
  have hQ : Q (Q g) = Q g := piF0_idem hG C g
  have hFl : Fl (Q g) = Fl g := (Gp_supp T hG U 1 C _ _ g).2
  have hw (z : Fine) : ‖Fl (Q g) z‖ ≤ (S.L : ℝ) ^ (2 * T.toDomSeq.sc z) *
      (m' * Real.exp (-(7 / 16 * dsf0 S * S.dF (bc T.toDomSeq z) y₀))) := by
    rw [hFl]
    exact (hlocal z).1
  have hdec := inv_spacing_decay_le S (ρ := σ) (σ := τ)
    (hεS.trans_eq (by dsimp only [σ, τ]; ring)) (bc S.toDomSeq x) y₀
  rw [sc_bc] at hdec
  have htransfer (b : ℝ) (hb : 0 ≤ b) (p : ℕ) :
      B b * a x ^ p * (d * m' * E * Real.exp (-(σ * S.dF (bc S.toDomSeq x) y₀))) ≤
        K b * (a x ^ p * (a x)⁻¹) * P := by
    have hs : 0 ≤ B b * a x ^ p * (d * Bl * S.L * m * E) := by
      dsimp only [B, a, d, E]
      positivity
    calc
      _ = (B b * a x ^ p * (d * Bl * S.L * m * E)) *
          ((a y₀)⁻¹ * Real.exp (-(σ * S.dF (bc S.toDomSeq x) y₀))) := by
        dsimp only [m']
        ring
      _ ≤ (B b * a x ^ p * (d * Bl * S.L * m * E)) *
          ((S.L : ℝ) * (a x)⁻¹ * Real.exp (-(τ * S.dF (bc S.toDomSeq x) y₀))) :=
        mul_le_mul_of_nonneg_left hdec hs
      _ = _ := by dsimp only [K, P]; ring
  have hL : 0 < (S.L : ℝ) := by exact_mod_cast S.Lpos
  have hax : 0 < a x := by dsimp only [a]; positivity
  have hval := block_green_clip_quantitative hM hR hme heM hD hG U hM3 hC10 hC1 hC20 hC2
    hsum (fun i hi => ⟨(hframe i hi).choose⟩) hK hsmall hcomm q hq hU hWS hWT hKl
    y₀ hy (Q g) hQ hm' hw x
  have hgrad := block_green_clip_gradient_quantitative hM hR hme heM hD hG U hM3 hC10 hC1 hC20
    hC2 hsum hframe hK hsmall hgroup hcomm q hq hU hWS hWT hKl y₀ hy (Q g) hQ hm' hw κ x
  change ‖F (Q g) x - Fl (Q g) x‖ ≤ _ at hval
  change ‖Dfw 1 U κ (F (Q g)) x - Dfw 1 U κ (Fl (Q g)) x‖ ≤ _ at hgrad
  rw [hFl] at hval hgrad
  have hwd : Dfw 1 U κ w x = Dfw 1 U κ (F (Q g)) x - Dfw 1 U κ (Fl g) x := by
    rw [← DfwL_apply S U κ]
    change (DfwL S U κ (F (Q g) - Fl g)) x = _
    rw [map_sub, Pi.sub_apply, DfwL_apply, DfwL_apply]
  change ‖w x‖ ≤ K (max 0 (scalarValueCoeff S N (dsf0 S))) * a x * P ∧
    ‖Dfw 1 U κ w x‖ ≤ K (scalarFirstGradientCoeff S N α (dsf0 S) C1) * P ∧ _
  constructor
  · refine hval.trans ((le_of_eq ?_).trans
      ((htransfer (max 0 (scalarValueCoeff S N (dsf0 S))) (le_max_left _ _) 2).trans_eq ?_))
    · dsimp only [B, a, d, E, σ, c, r, k]
      rw [pow_mul']
      ring
    · rw [pow_two, mul_assoc (a x), mul_inv_cancel₀ hax.ne', mul_one]
  · refine ⟨?_, (hlocal x).2⟩
    rw [hwd]
    refine hgrad.trans ((le_of_eq ?_).trans
      ((htransfer (scalarFirstGradientCoeff S N α (dsf0 S) C1)
        (scalarFirstGradientCoeff_nonneg S N α (dsf0 S) C1) 1).trans_eq ?_))
    · dsimp only [B, a, d, E, σ, c, r, k]
      rw [pow_one]
      ring
    · rw [pow_one, mul_inv_cancel₀ hax.ne', mul_one]

set_option maxHeartbeats 2600000 in
-- The partition is evaluated at a retained site of the source stencil.
/-- A one-step stencil about a determining block that reaches the
retained domain fits in a retained walk cube. The block also agrees
with the block of the clipped sequence at every original source site. -/
theorem dirichlet_cube_of_source_stencil (hM3 : 3 ≤ S.mM) (y : Bp S)
    (hx : ∃ x : Fine, S.ef x ∈ ΩD ∧
      ∃ z : Fine, bc S.toDomSeq z = y.1 ∧ Blocks.dinf x z ≤ 1) :
    ∃ (q : (WalkBridge.toScales S hM hR).Idx) (hq : (toDomainsDirichlet S hM hR hD).InD q),
      let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
      let C := scalarCubeDir (S := S) hM hR hme heM hD q
      dist (S.ef y.1) (cubeC (S := S) hM hR (q := q)) ≤ 2 * sM S q.1 ∧
        y.1 ∈ detB T.toDomSeq ∧
        (∀ z : Fine, bc S.toDomSeq z = y.1 → bc T.toDomSeq z = y.1) ∧
        ∀ x : Fine, S.ef x ∈ ΩD →
          (∃ z : Fine, bc S.toDomSeq z = y.1 ∧ Blocks.dinf x z ≤ 1) → x ∈ C := by
  classical
  obtain ⟨x, hx, z, hz, hdist⟩ := hx
  obtain ⟨q, hq₀⟩ : ∃ q, hWDir S hM hR hD q x ≠ 0 := by
    by_contra hh
    have hzero (q : (WalkBridge.toScales S hM hR).Idx) : hWDir S hM hR hD q x = 0 :=
      not_not.mp fun h => hh ⟨q, h⟩
    have he := hWDir_sum S hM hR hD hx
    simp only [hzero, zero_pow (by norm_num : (2 : ℕ) ≠ 0), Finset.sum_const_zero, zero_ne_one] at he
  have hq : (toDomainsDirichlet S hM hR hD).InD q := by
    by_contra hh
    exact hq₀ (by simp [hWDir, Domains.hpu, hh])
  let hqt := inD_of_inDdir S hM hR hD hq
  let T := cubeT hM hR hqt hme heM
  let C := scalarCubeDir (S := S) hM hR hme heM hD q
  have hyQ : y.1 ∈ ptsQ hM hR (q := q) := Finset.mem_filter.mpr
    ⟨y.2, z, hz, x, hdist, dir_cutoff_ne_zero hM hR hD hq₀⟩
  have hnear {w : Fine} (hw : bc S.toDomSeq w = y.1) :
      dist (S.ef w) (cubeC (S := S) hM hR (q := q)) ≤ sM S q.1 :=
    near_of_ptsQ hM hR hqt hM3 hyQ hw
  have hs := sM_pos (S := S) q.1
  have hcenter {w : Fine} (hw : bc S.toDomSeq w = y.1) : bc T.toDomSeq w = y.1 := by
    have hsc : T.toDomSeq.sc w = S.toDomSeq.sc w :=
      sc_near_eq hM hR hqt hme heM ((hnear hw).trans (by linarith))
    rw [← hw]
    unfold bc
    rw [hsc]
    rfl
  have hη := eta_pos (k := S.k) S.Lpos
  have hηs : eta S.L S.k ≤ sM S q.1 := by
    have hL₁ : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
    have hM₁ : (1 : ℝ) ≤ (S.L : ℝ) ^ S.mM := one_le_pow₀ hL₁
    have hq₁ : (1 : ℝ) ≤ (S.L : ℝ) ^ (q.1 : ℕ) := one_le_pow₀ hL₁
    unfold sM sp
    push_cast
    exact (le_mul_of_one_le_left hη.le hq₁).trans
      (le_mul_of_one_le_left (by positivity) hM₁)
  refine ⟨q, hq, (hnear (bc_of_detB S y.2)).trans (by linarith), ?_, @hcenter, ?_⟩
  · rw [← hcenter hz]
    exact bc_mem_detB T z
  · intro w hwD hw
    obtain ⟨v, hv, hd⟩ := hw
    have hdistwv : ‖S.ef w - S.ef v‖ ≤ eta S.L S.k := by
      rw [norm_emb_sub S.Lpos (SequenceAverages.N0_eq S)]
      exact mul_le_of_le_one_left hη.le (by exact_mod_cast hd)
    have hn := LocalSpec.dist_le_of_close hdistwv (hnear hv)
    change w ∈ C
    simp only [C, scalarCubeDir, dite_eq_left hq, Set.mem_inter_iff]
    refine ⟨hwD, ?_⟩
    show dist (S.ef w) (cubeC (S := S) hM hR (q := q)) ≤
      (5 + 0 : ℝ) * sM S q.1 + 2 * ((S.L ^ e : ℕ) : ℝ) * ∑ i ∈ Finset.Ico 0 (q.1 : ℕ), sp S.L S.k i
    have hsum₀ : 0 ≤ 2 * ((S.L ^ e : ℕ) : ℝ) * ∑ i ∈ Finset.Ico 0 (q.1 : ℕ), sp S.L S.k i :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => (sp_pos (k := S.k) S.Lpos i).le)
    linarith

noncomputable def scalarSourceGradientCoeff (S : SeqDom) (N : ℕ) (α C1 C2 : ℝ) : ℝ :=
  let δ := dsf0 S
  let c := (S.toContSeq).c1 (7 / 16) δ
  let r := 48 * max 0 (Cw S N δ α C1 C2 / (S.L : ℝ) ^ S.mM) * c
  let Bl := SequenceAverages.a0 S ^ 2 * Real.sqrt N * max 0 (scalarValueCoeff S N δ)
  let B := SequenceAverages.a0 S ^ 2 * Real.sqrt N *
    (48 * max 0 (scalarValueCoeff S N δ) * c / (1 - r))
  let d := (SequenceAverages.a0 S ^ 2)⁻¹ * Real.sqrt N * 32 * Real.exp (6 * (7 / 16 * δ))
  let E := Real.exp (-(7 / 32 * δ * ((S.L : ℝ) ^ S.mM / (S.L : ℝ) ^ 3 - 2)))
  Bl * Real.exp (4 * (7 / 8 * δ)) + B * d * Bl * (S.L : ℝ) ^ 2 * E

set_option maxHeartbeats 5600000 in
-- Each input block is treated in a retained cube selected by its derivative stencil.
/-- The global scalar Dirichlet Green operator with a backward source
derivative has an order-one kernel. -/
theorem block_scalar_green_Dbw_kernel (U : Config N (SequenceAverages.N0 S))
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
    (hcomm : ∀ f, piF0 hG Set.univ (DeltaS S.toDomSeq U (Wf S U) f) =
      DeltaS S.toDomSeq U (Wf S U) (piF0 hG Set.univ f))
    (hU : ∀ μ x (Z : Mat), ‖Ad (U μ x) Z‖ ≤ 2 * ‖Z‖ ∧ ‖Ad (U μ x)⁻¹ Z‖ ≤ 2 * ‖Z‖)
    (hWS : ∀ y ∈ detB S.toDomSeq, ∀ x ∈ Blk S.toDomSeq (S.toDomSeq.sc y) y, ∀ Z : Mat,
      ‖Ad (Wf S U y x) Z‖ ≤ 2 * ‖Z‖ ∧ ‖Ad (Wf S U y x)⁻¹ Z‖ ≤ 2 * ‖Z‖)
    (hWT : ∀ q (hq : (toDomainsDirichlet S hM hR hD).InD q),
      let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
      ∀ y ∈ detB T.toDomSeq, ∀ x ∈ Blk T.toDomSeq (T.toDomSeq.sc y) y, ∀ Z : Mat,
        ‖Ad (Wf T U y x) Z‖ ≤ 2 * ‖Z‖ ∧ ‖Ad (Wf T U y x)⁻¹ Z‖ ≤ 2 * ‖Z‖)
    (hcommT : ∀ q (hq : (toDomainsDirichlet S hM hR hD).InD q),
      let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
      ∀ f, piF0 hG Set.univ (DeltaS T.toDomSeq U (Wf T U) f) =
        DeltaS T.toDomSeq U (Wf T U) (piF0 hG Set.univ f))
    (hεS : Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ) ≤ 7 / 64 * dsf0 S)
    (hεT : ∀ q (hq : (toDomainsDirichlet S hM hR hD).InD q),
      let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
      Real.log T.L / ((T.R * T.L ^ T.mM : ℕ) : ℝ) ≤ 7 / 16 * dsf0 S)
    (ν : Fin 4) :
    let F := Gp S hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 (S.ef ⁻¹' ΩD)
    BB (aB S) (dB S) (fun f => F (Dbw 1 U ν f)) (nrmB S) (nrmB S) Finset.univ Finset.univ
      (scalarSourceGradientCoeff S N α C1 C2) 1 (7 / 64 * dsf0 S) := by
  classical
  dsimp only
  let D := S.ef ⁻¹' ΩD
  let F : Op := Gp S hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 D
  let A : Op := F * DbwL S U ν
  let B := scalarSourceGradientCoeff S N α C1 C2
  let τ := 7 / 64 * dsf0 S
  have hA (f : Form) : A f = F (Dbw 1 U ν f) :=
    congrArg F (funext (DbwL_apply S U ν f))
  intro f y
  refine ⟨fun hy => (hy (Finset.mem_univ y)).elim, fun _ => ?_⟩
  have hc : 0 ≤ (S.toContSeq).c1 (7 / 16) (dsf0 S) :=
    (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le).trans (hsum_inst S hsum y)
  have hr : 48 * max 0 (Cw S N (dsf0 S) α C1 C2 / (S.L : ℝ) ^ S.mM) *
      (S.toContSeq).c1 (7 / 16) (dsf0 S) < 1 := by
    by_cases hk : 0 ≤ Cw S N (dsf0 S) α C1 C2 / (S.L : ℝ) ^ S.mM
    · simpa only [max_eq_right hk] using hsmall
    · simp [max_eq_left (le_of_not_ge hk)]
  have hB : 0 ≤ B := by dsimp only [B, scalarSourceGradientCoeff]; positivity
  change nrmB S (F (Dbw 1 U ν f)) y ≤ B * aB S y ^ (1 : ℤ) *
    ∑ z : Bp S, Real.exp (-(τ * dB S y z)) * nrmB S f z
  rw [← hA, zpow_one]
  refine (scalar_kernel_of_block_values_order S 1 A hB ?_ f y).trans_eq (by rw [one_mul] <;> rfl)
  intro y₀ μ m hm hμ hsupp x
  let g := Dbw 1 U ν μ
  rw [hA, one_mul]
  change ‖F g x‖ ≤ _
  have hst (z : Fine) (hz : g z ≠ 0) :
      ∃ t : Fine, bc S.toDomSeq t = y₀.1 ∧ Blocks.dinf z t ≤ 1 := by
    by_cases h0 : bc S.toDomSeq z = y₀.1
    · exact ⟨z, h0, by rw [dinf_self'' S]; omega⟩
    by_cases h1 : bc S.toDomSeq (z - unit _ ν) = y₀.1
    · refine ⟨z - unit _ ν, h1, ?_⟩
      rw [Blocks.dinf_comm]
      exact dinf_sub_unit z ν
    exact (hz (by simp [g, Dbw, hsupp z h0, hsupp _ h1, Ad])).elim
  by_cases hact : ∃ z : Fine, S.ef z ∈ ΩD ∧ g z ≠ 0
  · obtain ⟨z, hz, hgz⟩ := hact
    obtain ⟨q, hq, hy, hyT, hb, hcover⟩ :=
      dirichlet_cube_of_source_stencil hM hR hme heM hD hM3 y₀ ⟨z, hz, hst z hgz⟩
    let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
    let C := scalarCubeDir (S := S) hM hR hme heM hD q
    let Fl : Op := Gp T hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 C
    let Q : Op := piF0 hG C
    have hCD : C ⊆ D := by
      simp only [C, scalarCubeDir, dite_eq_left hq]
      exact Set.inter_subset_left
    have hproj : piF0 hG D g = Q g := by
      funext t
      change D.indicator (fun v => piProj hG (g v)) t = C.indicator (fun v => piProj hG (g v)) t
      by_cases ht : t ∈ C
      · rw [Set.indicator_of_mem (hCD ht), Set.indicator_of_mem ht]
      · rw [Set.indicator_of_notMem ht]
        by_cases htD : t ∈ D
        · have hz' : g t = 0 := not_not.mp fun h => ht (hcover t htD (hst t h))
          rw [Set.indicator_of_mem htD, hz']
          simpa using proj_smul hG (0 : ℂ) (0 : Mat)
        · exact Set.indicator_of_notMem htD _
    have hF : F (Q g) = F g := hproj ▸ (Gp_supp S hG U 1 D _ _ g).2
    obtain ⟨hv, _, hl⟩ := block_green_clip_Dbw_quantitative hG hM hR hme heM hD U hM3
      hC10 hC1 hC20 hC2 hsum hframe hK hsmall hgroup hcomm q hq hU hWS (hWT q hq)
      (hcommT q hq) hεS (hεT q hq) y₀.1 hyT hy μ hm hμ
      (fun t ht => hsupp t (fun ht' => ht (hb t ht'))) ν ν x
    change ‖F (Q g) x - Fl g x‖ ≤ _ at hv
    change ‖Fl g x‖ ≤ _ at hl
    rw [hF] at hv
    have hL : T.L = S.L := rfl
    have ha₀ : SequenceAverages.a0 T = SequenceAverages.a0 S := rfl
    have hc₀ (T₀ : SeqDom) : T₀.toContSeq.L = T₀.L := rfl
    have hval : scalarValueCoeff T N (dsf0 S) = scalarValueCoeff S N (dsf0 S) := by
      simp only [scalarValueCoeff, Cv, SFBounds.C2, CTh, CF, Csc, Summation.ContSeq.c1, hc₀, hL]
    have he : F g x = (F g x - Fl g x) + Fl g x := (sub_add_cancel _ _).symm
    refine (Eq.trans_le (congrArg norm he) (norm_add_le _ _)).trans
      ((add_le_add hv hl).trans_eq ?_)
    dsimp only [B, scalarSourceGradientCoeff, τ]
    rw [ha₀, hval]
    ring
  · have hz (z : Fine) (hzD : z ∈ D) : g z = 0 := not_not.mp fun h => hact ⟨z, hzD, h⟩
    have hproj : piF0 hG D g = 0 := by
      funext z
      change D.indicator (fun v => piProj hG (g v)) z = 0
      by_cases hzD : z ∈ D
      · rw [Set.indicator_of_mem hzD, hz z hzD]
        simpa using proj_smul hG (0 : ℂ) (0 : Mat)
      · exact Set.indicator_of_notMem hzD _
    have hF : F g = 0 := by
      have h : F (piF0 hG D g) = F g := (Gp_supp S hG U 1 D _ _ g).2
      rw [hproj, map_zero] at h
      exact h.symm
    rw [hF, Pi.zero_apply, norm_zero]
    positivity

end WalkLocal
end CoreLean
