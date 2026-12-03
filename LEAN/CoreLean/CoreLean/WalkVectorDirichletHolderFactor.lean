import CoreLean.WalkVectorDirichletHolderCutoffTests
import CoreLean.WalkClippedVectorGradientHolder

/-! Local value and gradient Hölder estimates for retained vector factors. -/

namespace CoreLean
namespace WalkLocal

open Lattices SeqDom SFBounds SmallFieldBlocks SmallFieldDecay VecUnits Transports
open scoped Matrix.Norms.L2Operator

variable {N : ℕ} [NeZero N] {S : SeqDom}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Bnd" => Bond (SequenceAverages.N0 S)
local notation "Op" => Module.End ℂ Forms
local notation "block(" y ")" => Blk S.toDomSeq (S.toDomSeq.sc y) y

/-- Moving a backward difference to the preceding site costs a link
transport, one scale ratio and one step of the exponential weight. -/
noncomputable def signedHolderGradientShift (L : ℕ) (ρ : ℝ) (d : Bool) : ℝ :=
  if d then 1 else 2 * (L : ℝ) * Real.exp (ρ * L)

theorem signedHolderGradientShift_nonneg (L : ℕ) (ρ : ℝ) (d : Bool) :
    0 ≤ signedHolderGradientShift L ρ d := by
  unfold signedHolderGradientShift
  split_ifs <;> positivity

private theorem signed_holder_site_gradient (U : Config N (SequenceAverages.N0 S))
    (v : Forms) (p : Bp S) {ρ G : ℝ} (hρ : 0 ≤ ρ) (hG : 0 ≤ G)
    (hLink : ∀ ν x Z, ‖Ad (U ν x)⁻¹ Z‖ ≤ 2 * ‖Z‖)
    (hF : ∀ i ν z, ‖Dfw (SequenceAverages.a0 S : ℂ) U ν (v i) z‖ ≤
      SequenceAverages.a0 S * (S.L : ℝ) ^ S.toDomSeq.sc z * G * Real.exp (-(ρ * S.dF z p.1)))
    (d : Bool) (i ν : Fin 4) (z : Fine) :
    ‖vectorSignedDiff d (SequenceAverages.a0 S : ℂ) U ν v i z‖ ≤
      SequenceAverages.a0 S * (S.L : ℝ) ^ S.toDomSeq.sc z *
        (G * signedHolderGradientShift S.L ρ d) * Real.exp (-(ρ * S.dF z p.1)) := by
  let a := SequenceAverages.a0 S
  have ha := SequenceAverages.a0_pos S
  have hL : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  cases d
  · let z₀ := z - unit _ ν
    have hRMS : 1 ≤ S.R * S.L ^ S.mM := Nat.one_le_iff_ne_zero.mpr
      (mul_ne_zero (by have := S.one_le_R; omega) (pow_ne_zero _ S.Lpos.ne'))
    have hShift : ‖vectorDbw (a : ℂ) U ν v i z‖ ≤ 2 * ‖Dfw (a : ℂ) U ν (v i) z₀‖ := by
      rw [vectorDbw_apply, Dbw_eq_Dfw_a S, norm_neg]
      exact hLink ν z₀ _
    have hScale := (S.sc_sub_le hRMS z₀ ν).1
    rw [show z₀ + unit _ ν = z from sub_add_cancel _ _] at hScale
    have hPow : (S.L : ℝ) ^ S.toDomSeq.sc z₀ ≤ S.L * (S.L : ℝ) ^ S.toDomSeq.sc z := by
      rw [← pow_succ']
      exact pow_le_pow_right₀ hL hScale
    have hdist : S.dF z p.1 ≤ (S.L : ℝ) + S.dF z₀ p.1 := by
      have hh := (dF_unit_le S hRMS z ν).2
      linarith only [hh, S.dF_triangle z z₀ p.1]
    have hE : Real.exp (-(ρ * S.dF z₀ p.1)) ≤ Real.exp (ρ * S.L) * Real.exp (-(ρ * S.dF z p.1)) := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith only [mul_le_mul_of_nonneg_left hdist hρ])
    calc
      _ ≤ 2 * ‖Dfw (a : ℂ) U ν (v i) z₀‖ := hShift
      _ ≤ 2 * (a * (S.L : ℝ) ^ S.toDomSeq.sc z₀ * G * Real.exp (-(ρ * S.dF z₀ p.1))) :=
        mul_le_mul_of_nonneg_left (hF i ν z₀) (by norm_num)
      _ ≤ 2 * (a * (S.L * (S.L : ℝ) ^ S.toDomSeq.sc z) * G *
          (Real.exp (ρ * S.L) * Real.exp (-(ρ * S.dF z p.1)))) := by gcongr
      _ = _ := by simp only [signedHolderGradientShift, Bool.false_eq_true, ite_false]; ring
  · simpa only [vectorSignedDiff, ite_true, vectorDfw_apply, signedHolderGradientShift, mul_one]
      using hF i ν z

set_option maxHeartbeats 3600000 in
-- Put the site and block-centre decay estimates into the same normalization.
/-- The pointwise cube kernels give value and signed-gradient suprema on an
enlarged block, and a local Hölder modulus for the undifferentiated field. -/
theorem clipped_vector_signed_holder_value_profile
    (U : Config N (SequenceAverages.N0 S)) (P : Op)
    (hRM : 2 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    {β ρ Bv Bg A : ℝ} (hβ₀ : 0 < β) (hβ₁ : β ≤ 1)
    (hρ : 0 ≤ ρ) (hρ' : ρ ≤ 7 / 8 * dsf1 S N) (hBv : 0 ≤ Bv) (hBg : 0 ≤ Bg) (hA : 0 ≤ A)
    (hK : ClippedVectorKernel S U P Bv Bg)
    (hLink : ∀ ν x Z, ‖Ad (U ν x)⁻¹ Z‖ ≤ 2 * ‖Z‖)
    (y p : Bp S) (d : Bool) (hTrans : VectorBlockTransports S U y A)
    (J : Forms) {m : ℝ} (hm : 0 ≤ m) (hJ : ∀ i x, ‖J i x‖ ≤ m)
    (hSupp : SuppIn (↑(block(p.1)) : Set Fine) J) :
    let a := SequenceAverages.a0 S
    let s := a * aB S y
    let ε := Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ)
    let E := Real.exp (-(ρ * S.dF y.1 p.1))
    let V := 2 * Real.sqrt N * Bv * Real.exp (2 * ρ)
    let G := 2 * Real.sqrt N * Bg * Real.exp (2 * ρ)
    let M := V * (S.L : ℝ) ^ 2 * Real.exp (2 * (ε * (8 * S.L)) + ρ * (8 * S.L))
    let H := (G * signedHolderGradientShift S.L ρ d) * S.L * Real.exp (ε * (8 * S.L) + ρ * (8 * S.L))
    let C := A * (G * (2 * S.L) * Real.exp (ρ * (S.L + 2))) *
      S.L * Real.exp (ε * (8 * S.L) + ρ * (8 * S.L + 2))
    (∀ i x, Blocks.dinf x y.1 < S.L ^ S.toDomSeq.sc y.1 → ‖P J i x‖ ≤ M * s ^ 2 * E * m) ∧
    (∀ i ν x, Blocks.dinf x y.1 < S.L ^ S.toDomSeq.sc y.1 →
      ‖vectorSignedDiff d (a : ℂ) U ν (P J) i x‖ ≤ H * s * E * m) ∧
    ∀ i x x' (γ : List Bnd), Blocks.dinf x y.1 < S.L ^ S.toDomSeq.sc y.1 →
      x ≠ x' → Blocks.d1 x x' ≤ S.L ^ S.toDomSeq.sc y.1 → IsShortest x x' γ →
      ‖Ad (U.hol γ) (P J i x') - P J i x‖ ≤
        ((Blocks.d1 x x' : ℝ) / aB S y) ^ β * (C * s ^ 2 * E * m) := by
  let a := SequenceAverages.a0 S
  let s := a * aB S y
  let ε := Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ)
  let E := Real.exp (-(ρ * S.dF y.1 p.1))
  let V := 2 * Real.sqrt N * Bv * Real.exp (2 * ρ)
  let G := 2 * Real.sqrt N * Bg * Real.exp (2 * ρ)
  have ha := SequenceAverages.a0_pos S
  have hL : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have hε : 0 ≤ ε := div_nonneg (Real.log_nonneg hL) (by positivity)
  have hG : 0 ≤ G := by dsimp only [G]; positivity
  have hV : 0 ≤ V := by dsimp only [V]; positivity
  have hSrc (i : Fin 4) (x : Fine) (hx : bc S.toDomSeq x ≠ p.1) : J i x = 0 :=
    hSupp i x (fun h => hx (bc_of_mem_blk S.toDomSeq p.2 h))
  obtain ⟨hPV, hPG⟩ := clipped_vector_site_profiles S U P hBv hBg hρ hρ' hK p J hm hJ hSrc
  have hPGs := signed_holder_site_gradient U (P J) p hρ (mul_nonneg hG hm) hLink
    (fun i ν z => (hPG i ν z).trans_eq (by dsimp only [G]; ring))
  have hΓ := signedHolderGradientShift_nonneg S.L ρ d
  have hExp (x : Fine) (hx : Blocks.dinf x y.1 < S.L ^ S.toDomSeq.sc y.1) :
      Real.exp (-(ρ * S.dF x p.1)) ≤ Real.exp (ρ * (8 * S.L)) * E := by
    have hx' : (Blocks.dinf x y.1 : ℝ) < aB S y := by dsimp only [aB]; exact_mod_cast hx
    have hd := dF_cube_le S hRM (show (Blocks.dinf x y.1 : ℝ) < 2 * aB S y by
      linarith only [hx', aB_pos S y])
    dsimp only [E]
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    linarith only [mul_le_mul_of_nonneg_left hd hρ,
      mul_le_mul_of_nonneg_left (S.dF_triangle y.1 x p.1) hρ]
  have hSc (x : Fine) (hx : Blocks.dinf x y.1 < S.L ^ S.toDomSeq.sc y.1) :
      (S.L : ℝ) ^ S.toDomSeq.sc x ≤ S.L * aB S y * Real.exp (ε * (8 * S.L)) := by
    have hx' : (Blocks.dinf x y.1 : ℝ) < aB S y := by dsimp only [aB]; exact_mod_cast hx
    have hd := dF_cube_le S hRM (show (Blocks.dinf x y.1 : ℝ) < 2 * aB S y by
      linarith only [hx', aB_pos S y])
    exact (pow_sc_le_dF S y.1 x).1.trans
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hd hε)) (by
        have := aB_pos S y; positivity))
  refine ⟨?_, ?_, ?_⟩
  · intro i x hx
    have hV₀ : 0 ≤ (S.L : ℝ) ^ S.toDomSeq.sc x := by positivity
    calc
      _ ≤ a ^ 2 * ((S.L : ℝ) ^ S.toDomSeq.sc x) ^ 2 * (V * m) * Real.exp (-(ρ * S.dF x p.1)) :=
        (hPV i x).trans_eq (by dsimp only [V]; ring)
      _ ≤ a ^ 2 * ((S.L : ℝ) * aB S y * Real.exp (ε * (8 * S.L))) ^ 2 * (V * m) *
          (Real.exp (ρ * (8 * S.L)) * E) := by
        gcongr
        · exact hSc x hx
        · exact hExp x hx
      _ = _ := by
        rw [show Real.exp (2 * (ε * (8 * S.L)) + ρ * (8 * S.L)) =
          Real.exp (ε * (8 * S.L)) * Real.exp (ε * (8 * S.L)) * Real.exp (ρ * (8 * S.L)) by
            rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring]
        ring
  · intro i ν x hx
    calc
      _ ≤ a * (S.L : ℝ) ^ S.toDomSeq.sc x * ((G * m) * signedHolderGradientShift S.L ρ d) *
          Real.exp (-(ρ * S.dF x p.1)) := hPGs d i ν x
      _ ≤ a * ((S.L : ℝ) * aB S y * Real.exp (ε * (8 * S.L))) *
          ((G * m) * signedHolderGradientShift S.L ρ d) * (Real.exp (ρ * (8 * S.L)) * E) := by
        have := aB_pos S y
        gcongr <;> first | exact hSc x hx | exact hExp x hx | positivity
      _ = _ := by rw [Real.exp_add]; ring
  · intro i x x' γ hx hne hd hγ
    let B := G * (2 * S.L) * Real.exp (ρ * (S.L + 2)) * m
    have hB : 0 ≤ B := by dsimp only [B]; positivity
    have hGₐ (e : Bool) (i ν : Fin 4) (z : Fine) :
        ‖vectorSignedDiff e (a : ℂ) U ν (P J) i z‖ ≤ B * a *
          (S.L : ℝ) ^ S.toDomSeq.sc z * Real.exp (-(ρ * S.dF (bc S.toDomSeq z) p.1)) := by
      have hE : Real.exp (-(ρ * S.dF z p.1)) ≤ Real.exp (2 * ρ) *
          Real.exp (-(ρ * S.dF (bc S.toDomSeq z) p.1)) := by
        have hd := dF_bc_le (S := S) z
        rw [S.dF_comm] at hd
        rw [← Real.exp_add]
        apply Real.exp_le_exp.mpr
        linarith only [mul_le_mul_of_nonneg_left hd hρ,
          mul_le_mul_of_nonneg_left (S.dF_triangle (bc S.toDomSeq z) z p.1) hρ]
      have hΓe : signedHolderGradientShift S.L ρ e * Real.exp (2 * ρ) ≤
          (2 * S.L) * Real.exp (ρ * (S.L + 2)) := by
        cases e
        · simp only [signedHolderGradientShift, Bool.false_eq_true, ite_false]
          rw [mul_assoc, ← Real.exp_add, show ρ * S.L + 2 * ρ = ρ * (S.L + 2) by ring]
        · simp only [signedHolderGradientShift, ite_true, one_mul]
          have hEx : Real.exp (2 * ρ) ≤ Real.exp (ρ * (S.L + 2)) :=
            Real.exp_le_exp.mpr (by nlinarith [mul_nonneg hρ (show (0 : ℝ) ≤ S.L by positivity)])
          exact hEx.trans (le_mul_of_one_le_left (Real.exp_nonneg _) (by linarith))
      have hΓ₀ := signedHolderGradientShift_nonneg S.L ρ e
      calc
        _ ≤ a * (S.L : ℝ) ^ S.toDomSeq.sc z * ((G * m) * signedHolderGradientShift S.L ρ e) *
            Real.exp (-(ρ * S.dF z p.1)) := hPGs e i ν z
        _ ≤ a * (S.L : ℝ) ^ S.toDomSeq.sc z * ((G * m) * signedHolderGradientShift S.L ρ e) *
            (Real.exp (2 * ρ) * Real.exp (-(ρ * S.dF (bc S.toDomSeq z) p.1))) := by
          exact mul_le_mul_of_nonneg_left hE (by positivity)
        _ = (a * (S.L : ℝ) ^ S.toDomSeq.sc z * (G * m) *
            Real.exp (-(ρ * S.dF (bc S.toDomSeq z) p.1))) *
            (signedHolderGradientShift S.L ρ e * Real.exp (2 * ρ)) := by ring
        _ ≤ _ := (mul_le_mul_of_nonneg_left hΓe (by positivity)).trans_eq (by dsimp only [B]; ring)
    refine (vector_block_holder_of_weighted_gradient hRM U y p hβ₀ hβ₁ hρ hA hB hTrans
      (P J) hGₐ i x x' γ hx hne hd hγ).trans_eq ?_
    dsimp only [s, B]
    unfold aB
    ring



set_option maxHeartbeats 3600000 in
-- Put the site and block-centre decay estimates into the same normalization.
/-- The pointwise cube kernels give value and forward-gradient suprema on an
enlarged block, and a local Hölder modulus for the undifferentiated field. -/
theorem clipped_vector_holder_value_profile
    (U : Config N (SequenceAverages.N0 S)) (P : Op)
    (hRM : 2 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    {β ρ Bv Bg A : ℝ} (hβ₀ : 0 < β) (hβ₁ : β ≤ 1)
    (hρ : 0 ≤ ρ) (hρ' : ρ ≤ 7 / 8 * dsf1 S N) (hBv : 0 ≤ Bv) (hBg : 0 ≤ Bg) (hA : 0 ≤ A)
    (hK : ClippedVectorKernel S U P Bv Bg)
    (hLink : ∀ ν x Z, ‖Ad (U ν x)⁻¹ Z‖ ≤ 2 * ‖Z‖)
    (y p : Bp S) (hTrans : VectorBlockTransports S U y A)
    (J : Forms) {m : ℝ} (hm : 0 ≤ m) (hJ : ∀ i x, ‖J i x‖ ≤ m)
    (hSupp : SuppIn (↑(block(p.1)) : Set Fine) J) :
    let a := SequenceAverages.a0 S
    let s := a * aB S y
    let ε := Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ)
    let E := Real.exp (-(ρ * S.dF y.1 p.1))
    let V := 2 * Real.sqrt N * Bv * Real.exp (2 * ρ)
    let G := 2 * Real.sqrt N * Bg * Real.exp (2 * ρ)
    let M := V * (S.L : ℝ) ^ 2 * Real.exp (2 * (ε * (8 * S.L)) + ρ * (8 * S.L))
    let H := G * S.L * Real.exp (ε * (8 * S.L) + ρ * (8 * S.L))
    let C := A * (G * (2 * S.L) * Real.exp (ρ * (S.L + 2))) *
      S.L * Real.exp (ε * (8 * S.L) + ρ * (8 * S.L + 2))
    (∀ i x, Blocks.dinf x y.1 < S.L ^ S.toDomSeq.sc y.1 → ‖P J i x‖ ≤ M * s ^ 2 * E * m) ∧
    (∀ i ν x, Blocks.dinf x y.1 < S.L ^ S.toDomSeq.sc y.1 →
      ‖vectorDfw (a : ℂ) U ν (P J) i x‖ ≤ H * s * E * m) ∧
    ∀ i x x' (γ : List Bnd), Blocks.dinf x y.1 < S.L ^ S.toDomSeq.sc y.1 →
      x ≠ x' → Blocks.d1 x x' ≤ S.L ^ S.toDomSeq.sc y.1 → IsShortest x x' γ →
      ‖Ad (U.hol γ) (P J i x') - P J i x‖ ≤
        ((Blocks.d1 x x' : ℝ) / aB S y) ^ β * (C * s ^ 2 * E * m) := by
  simpa only [vectorSignedDiff, ite_true, signedHolderGradientShift, mul_one] using
    (clipped_vector_signed_holder_value_profile U P hRM hβ₀ hβ₁ hρ hρ' hBv hBg hA hK hLink
      y p true hTrans J hm hJ hSupp)

/-- The positive-scale local Hölder row for a forward gradient. The last
term bounds the change from the unitary gauge transports. -/
def ClippedVectorSignedGradientHolderKernel (T : SeqDom) (U : Config N (SequenceAverages.N0 T))
    (P : Module.End ℂ (Form1 N (SequenceAverages.N0 T))) (d : Bool) (β ρ B : ℝ) : Prop :=
  ∀ (y p : Bp T), 1 ≤ T.toDomSeq.sc y.1 →
    ∀ (i ν : Fin 4) (J : Form1 N (SequenceAverages.N0 T)) (m : ℝ), 0 ≤ m →
      SuppIn (↑(Blk T.toDomSeq (T.toDomSeq.sc p.1) p.1) : Set (Site (SequenceAverages.N0 T))) J →
      (∀ i x, ‖J i x‖ ≤ m) →
      ∀ (ζ : Site (SequenceAverages.N0 T) → ℝ) (Z₀ Zβ F : ℝ), 0 ≤ Z₀ → 0 ≤ Zβ →
        BlockHolderCutoff T y β ζ Z₀ Zβ →
        (∀ x, ‖(ζ x : ℂ) • vectorSignedDiff d (SequenceAverages.a0 T : ℂ) U ν (P J) i x‖ ≤ F) →
        holderNorm T.L (T.toDomSeq.sc y.1) U β
          (fun (_ : Unit) x => (ζ x : ℂ) • vectorSignedDiff d (SequenceAverages.a0 T : ℂ) U ν (P J) i x) ≤
          B * (Z₀ + Zβ) * (SequenceAverages.a0 T * aB T y) * Real.exp (-(ρ * T.dF y.1 p.1)) * m + F

/-- The forward specialization of the local signed Hölder kernel. -/
abbrev ClippedVectorGradientHolderKernel (T : SeqDom) (U : Config N (SequenceAverages.N0 T))
    (P : Module.End ℂ (Form1 N (SequenceAverages.N0 T))) (β ρ B : ℝ) : Prop :=
  ClippedVectorSignedGradientHolderKernel T U P true β ρ B

set_option maxHeartbeats 3500000 in
-- Apply the separately normalized value and derivative estimates after the cutoff split.
/-- A local signed gradient with both cutoff terms included. The source may
already have been multiplied by the input cutoff. -/
theorem clipped_vector_signed_cutoff_holder
    (U : Config N (SequenceAverages.N0 S)) (P : Op) (d : Bool)
    (hRM : 2 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    {β ρ Bv Bg A B : ℝ} (hβ₀ : 0 < β) (hβ₁ : β ≤ 1)
    (hρ : 0 ≤ ρ) (hρ' : ρ ≤ 7 / 8 * dsf1 S N) (hBv : 0 ≤ Bv) (hBg : 0 ≤ Bg) (hA : 1 ≤ A)
    (hK : ClippedVectorKernel S U P Bv Bg) (hKH : ClippedVectorSignedGradientHolderKernel S U P d β ρ B)
    (hLink : ∀ ν x Z, ‖Ad (U ν x)⁻¹ Z‖ ≤ 2 * ‖Z‖)
    (y p : Bp S) (hy : 1 ≤ S.toDomSeq.sc y.1) (hTrans : VectorBlockTransports S U y A)
    (i ν : Fin 4) (J : Forms) {m : ℝ} (hm : 0 ≤ m) (hJ : ∀ i x, ‖J i x‖ ≤ m)
    (hSupp : SuppIn (↑(block(p.1)) : Set Fine) J)
    (h ζ : Fine → ℝ) {Z₁ Zβ₁ Z₂ Zβ₂ : ℝ}
    (hZ₁ : 0 ≤ Z₁) (hZβ₁ : 0 ≤ Zβ₁) (hZ₂ : 0 ≤ Z₂) (hZβ₂ : 0 ≤ Zβ₂)
    (h₁ : BlockHolderCutoff S y β (fun x => ζ x * h (x + sh d ν)) Z₁ Zβ₁)
    (h₂ : BlockHolderCutoff S y β
      (fun x => ζ x * (h (x + sh d ν) - h x) / SequenceAverages.a0 S) Z₂ Zβ₂) :
    let a := SequenceAverages.a0 S
    let s := a * aB S y
    let ε := Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ)
    let E := Real.exp (-(ρ * S.dF y.1 p.1))
    let V := 2 * Real.sqrt N * Bv * Real.exp (2 * ρ)
    let G := 2 * Real.sqrt N * Bg * Real.exp (2 * ρ)
    let M := V * (S.L : ℝ) ^ 2 * Real.exp (2 * (ε * (8 * S.L)) + ρ * (8 * S.L))
    let H := (G * signedHolderGradientShift S.L ρ d) * S.L * Real.exp (ε * (8 * S.L) + ρ * (8 * S.L))
    let C := A * (G * (2 * S.L) * Real.exp (ρ * (S.L + 2))) *
      S.L * Real.exp (ε * (8 * S.L) + ρ * (8 * S.L + 2))
    holderNorm S.L (S.toDomSeq.sc y.1) U β
      (fun (_ : Unit) x => (ζ x : ℂ) • vectorSignedDiff d (a : ℂ) U ν (HL h (P J)) i x) ≤
        ((B * (Z₁ + Zβ₁) + Z₁ * H) * s + (Z₂ * C + A * Zβ₂ * M) * s ^ 2) * E * m := by
  let a := SequenceAverages.a0 S
  let s := a * aB S y
  let ε := Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ)
  let E := Real.exp (-(ρ * S.dF y.1 p.1))
  let V := 2 * Real.sqrt N * Bv * Real.exp (2 * ρ)
  let G := 2 * Real.sqrt N * Bg * Real.exp (2 * ρ)
  let M := V * (S.L : ℝ) ^ 2 * Real.exp (2 * (ε * (8 * S.L)) + ρ * (8 * S.L))
  let H := (G * signedHolderGradientShift S.L ρ d) * S.L * Real.exp (ε * (8 * S.L) + ρ * (8 * S.L))
  let C := A * (G * (2 * S.L) * Real.exp (ρ * (S.L + 2))) *
    S.L * Real.exp (ε * (8 * S.L) + ρ * (8 * S.L + 2))
  let w₁ (x : Fine) := ζ x * h (x + sh d ν)
  let w₂ (x : Fine) := ζ x * (h (x + sh d ν) - h x) / a
  let v := P J
  have hs : 0 ≤ s := mul_nonneg (SequenceAverages.a0_pos S).le (aB_pos S y).le
  have hA₀ : 0 ≤ A := zero_le_one.trans hA
  have hM : 0 ≤ M * s ^ 2 * E * m := by dsimp only [M, V, E]; positivity
  have hC : 0 ≤ C * s ^ 2 * E * m := by dsimp only [C, G, E]; positivity
  have hΓ := signedHolderGradientShift_nonneg S.L ρ d
  have hPos₁ : 0 ≤ Z₁ * (H * s * E * m) := by dsimp only [H, G, E]; positivity
  obtain ⟨hValue, hGrad, hMod⟩ := clipped_vector_signed_holder_value_profile U P hRM hβ₀ hβ₁ hρ hρ'
    hBv hBg hA₀ hK hLink y p d hTrans J hm hJ hSupp
  have hSup₁ (x : Fine) : ‖(w₁ x : ℂ) • vectorSignedDiff d (a : ℂ) U ν v i x‖ ≤ Z₁ * (H * s * E * m) := by
    by_cases hx : Blocks.dinf x y.1 < S.L ^ S.toDomSeq.sc y.1
    · rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul (h₁.norm_le x) (hGrad i ν x hx) (norm_nonneg _) hZ₁
    · rw [show w₁ x = 0 from h₁.supported x (le_of_not_gt hx), Complex.ofReal_zero, zero_smul, norm_zero]
      exact hPos₁
  have hHolder₁ := hKH y p hy i ν J m hm hSupp hJ w₁ Z₁ Zβ₁ _ hZ₁ hZβ₁ h₁ hSup₁
  have hHolder₂ := vector_cutoff_holder_le_of_local U y v w₂ hA hM hC hZ₂ hZβ₂ hTrans
    h₂.supported h₂.norm_le h₂.modulus hValue hMod
  have hComponent : holderNorm S.L (S.toDomSeq.sc y.1) U β (fun (_ : Unit) x => (w₂ x : ℂ) • v i x) ≤
      holderNorm S.L (S.toDomSeq.sc y.1) U β (fun j x => (w₂ x : ℂ) • v j x) := by
    refine (holderNorm_le_iff holderNorm_nonneg).2 ?_
    intro _ x x' γ hne hd hγ
    exact le_holderNorm (L := S.L) (j := S.toDomSeq.sc y.1) (U := U) (β := β)
      (f := fun j x => (w₂ x : ℂ) • v j x) i hne hd hγ
  have hSplit := vector_cutoff_signed_gradient_holder_leibniz U d ν i v h ζ (S.toDomSeq.sc y.1) β
  refine (hSplit.trans (add_le_add hHolder₁ (hComponent.trans hHolder₂))).trans_eq ?_
  change B * (Z₁ + Zβ₁) * s * E * m + Z₁ * (H * s * E * m) +
    (Z₂ * (C * s ^ 2 * E * m) + A * Zβ₂ * (M * s ^ 2 * E * m)) = _
  ring

set_option maxHeartbeats 3500000 in
-- Apply the separately normalized value and derivative estimates after the cutoff split.
/-- A local forward gradient with both cutoff terms included. The source may
already have been multiplied by the input cutoff. -/
theorem clipped_vector_forward_cutoff_holder
    (U : Config N (SequenceAverages.N0 S)) (P : Op)
    (hRM : 2 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    {β ρ Bv Bg A B : ℝ} (hβ₀ : 0 < β) (hβ₁ : β ≤ 1)
    (hρ : 0 ≤ ρ) (hρ' : ρ ≤ 7 / 8 * dsf1 S N) (hBv : 0 ≤ Bv) (hBg : 0 ≤ Bg) (hA : 1 ≤ A)
    (hK : ClippedVectorKernel S U P Bv Bg) (hKH : ClippedVectorGradientHolderKernel S U P β ρ B)
    (hLink : ∀ ν x Z, ‖Ad (U ν x)⁻¹ Z‖ ≤ 2 * ‖Z‖)
    (y p : Bp S) (hy : 1 ≤ S.toDomSeq.sc y.1) (hTrans : VectorBlockTransports S U y A)
    (i ν : Fin 4) (J : Forms) {m : ℝ} (hm : 0 ≤ m) (hJ : ∀ i x, ‖J i x‖ ≤ m)
    (hSupp : SuppIn (↑(block(p.1)) : Set Fine) J)
    (h ζ : Fine → ℝ) {Z₁ Zβ₁ Z₂ Zβ₂ : ℝ}
    (hZ₁ : 0 ≤ Z₁) (hZβ₁ : 0 ≤ Zβ₁) (hZ₂ : 0 ≤ Z₂) (hZβ₂ : 0 ≤ Zβ₂)
    (h₁ : BlockHolderCutoff S y β (fun x => ζ x * h (x + sh true ν)) Z₁ Zβ₁)
    (h₂ : BlockHolderCutoff S y β
      (fun x => ζ x * (h (x + sh true ν) - h x) / SequenceAverages.a0 S) Z₂ Zβ₂) :
    let a := SequenceAverages.a0 S
    let s := a * aB S y
    let ε := Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ)
    let E := Real.exp (-(ρ * S.dF y.1 p.1))
    let V := 2 * Real.sqrt N * Bv * Real.exp (2 * ρ)
    let G := 2 * Real.sqrt N * Bg * Real.exp (2 * ρ)
    let M := V * (S.L : ℝ) ^ 2 * Real.exp (2 * (ε * (8 * S.L)) + ρ * (8 * S.L))
    let H := G * S.L * Real.exp (ε * (8 * S.L) + ρ * (8 * S.L))
    let C := A * (G * (2 * S.L) * Real.exp (ρ * (S.L + 2))) *
      S.L * Real.exp (ε * (8 * S.L) + ρ * (8 * S.L + 2))
    holderNorm S.L (S.toDomSeq.sc y.1) U β
      (fun (_ : Unit) x => (ζ x : ℂ) • vectorDfw (a : ℂ) U ν (HL h (P J)) i x) ≤
        ((B * (Z₁ + Zβ₁) + Z₁ * H) * s + (Z₂ * C + A * Zβ₂ * M) * s ^ 2) * E * m := by
  simpa only [signedHolderGradientShift, ite_true, mul_one, vectorSignedDiff] using
    (clipped_vector_signed_cutoff_holder U P true hRM hβ₀ hβ₁ hρ hρ' hBv hBg hA hK hKH
      hLink y p hy hTrans i ν J hm hJ hSupp h ζ hZ₁ hZβ₁ hZ₂ hZβ₂ h₁ h₂)


open WalkBridge PartitionUnity SFBox SFBox.SeqDomBox CompressedInverse SequenceOperators

set_option maxHeartbeats 3200000 in
-- Normalize the small-field coefficient to the signed block row.
/-- Instantiate the signed Hölder kernel on an actual retained cube. The
smallness threshold absorbs the transport comparison into the last term. -/
theorem clipped_cube_vector_signed_holder_kernel_all_exponents (d : Bool) (G : GaugeGroup N) (hGc : IsClosed G.mats)
    (hG : G.LieInput) (hconn : IsConnected (G.carrier : Set Matˣ)) (L : ℕ) (hL : 3 ≤ L)
    :
    ∃ m₀ : ℕ, 2 ≤ m₀ ∧ ∃ a KoW CW' Koₜ Cₜ : ℝ, 0 < a ∧
      ∀ S : SeqDom, S.L = L → ∀ (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R)
        {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM), 2 ≤ e → m₀ ≤ m' →
        21 * L ≤ S.L ^ (e - m') →
        ∀ {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD),
          WideDom S (S.ef ⁻¹' ΩD) →
          ∀ (U V : Config N (SequenceAverages.N0 S)),
            (∀ μ x, x ∈ nearD S (S.ef ⁻¹' ΩD) → U μ x = V μ x) →
          ∀ (α₀ α₁ : ℝ), 0 ≤ α₀ → 0 ≤ α₁ →
            α₀ + α₁ ≤ 1 / 32 → 18 * (S.L : ℝ) ^ 2 * (α₀ + α₁) ≤ a →
            ∀ (q : (WalkBridge.toScales S hM hR).Idx) (hq : (toDomainsDirichlet S hM hR hD).InD q),
              SmallOn G S q.1 (tcube S q.1 (cubeC (S := S) hM hR (q := q)) 5) V α₀ α₁ →
              let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
              let D := scalarCubeDir (S := S) hM hR hme heM hD q
              let α := 18 * (S.L : ℝ) ^ 2 * (α₀ + α₁)
              let ρ := dsf1 T N
              let Cs := CsV T N (dsf0 T) α
                (cDec T N (dsf0 T) α (etaW T N KoW CW' α) Cₜ Koₜ ρ)
              let P := GsD T hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 D
                (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos T).ne')
              ∀ β : ℝ, 0 < β → β < 1 →
                ClippedVectorSignedGradientHolderKernel T U P d β (7 / 8 * ρ)
                (2 * signedSmallFieldHolderCoeff d T N ρ Cs (864 * Real.sqrt 8 * N * (T.L : ℝ) ^ 8) α β *
                  (16 * (T.L : ℝ) ^ 4 * Cs)) := by
  obtain ⟨m₀, hm₀, a, KoW, CW', Koₜ, Cₜ, ha, hGs⟩ :=
    clipped_cube_vector_signed_holder_of_agree d G hGc hG hconn L hL
  have hL₀ : (0 : ℝ) < L := by exact_mod_cast (show 0 < L by omega)
  refine ⟨m₀, hm₀, min a (1 / (32 * (L : ℝ))), KoW, CW', Koₜ, Cₜ,
    lt_min ha (by positivity), ?_⟩
  intro S hSL hM hR e m' hme heM he hm hRe ΩD hD hwide U V hUV α₀ α₁ hα₀ hα₁ hα ha' q hq hsmall
  dsimp only
  intro β hβ₀ hβ₁
  let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
  let α := 18 * (S.L : ℝ) ^ 2 * (α₀ + α₁)
  have hTL : T.L = L := hSL
  have hαa : α ≤ a := ha'.trans (min_le_left _ _)
  have hαL : 32 * (T.L : ℝ) * α ≤ 1 := by
    rw [hTL, mul_comm]
    exact (le_div_iff₀ (by positivity : 0 < 32 * (L : ℝ))).mp (ha'.trans (min_le_right _ _))
  have hα₀' : 0 ≤ α := by dsimp only [α]; positivity
  have hLimit : 12 * (T.L : ℝ) * α ≤ 1 := by
    have h := mul_nonneg (show 0 ≤ (T.L : ℝ) by positivity) hα₀'
    linarith only [hαL, h]
  intro y p hy i ν J m hmJ hJ hJn ζ Z₀ Zβ F hZ₀ hZβ hζ hF
  have hMod (x x' : Site (SequenceAverages.N0 T)) (hd : Blocks.d1 x x' ≤ T.L ^ T.toDomSeq.sc y.1) :
      |ζ x - ζ x'| ≤ Zβ * ((Blocks.d1 x x' : ℝ) / (T.L : ℝ) ^ T.toDomSeq.sc y.1) ^ β := by
    rw [abs_sub_comm]
    exact hζ.modulus x x' hd
  have he := hGs S hSL hM hR hme heM he hm hRe hD hwide U V hUV α₀ α₁ hα₀ hα₁ hα hαa q hq hsmall
    y p hy i ν J m hmJ hJ hJn ζ β Zβ Z₀ F hβ₀ hβ₁ hZβ hZ₀ hζ.supported hζ.norm_le hMod hF
  have hF₀ : 0 ≤ F := (norm_nonneg _).trans (hF 0)
  refine he.trans ?_
  have h := mul_le_mul_of_nonneg_right hLimit hF₀
  linarith only [h]

/-- The signed clipped-cube kernel specialized to one exponent. -/
theorem clipped_cube_vector_signed_holder_kernel_of_agree (d : Bool) (G : GaugeGroup N) (hGc : IsClosed G.mats)
    (hG : G.LieInput) (hconn : IsConnected (G.carrier : Set Matˣ)) (L : ℕ) (hL : 3 ≤ L)
    (β : ℝ) (hβ₀ : 0 < β) (hβ₁ : β < 1) :
    ∃ m₀ : ℕ, 2 ≤ m₀ ∧ ∃ a KoW CW' Koₜ Cₜ : ℝ, 0 < a ∧
      ∀ S : SeqDom, S.L = L → ∀ (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R)
        {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM), 2 ≤ e → m₀ ≤ m' →
        21 * L ≤ S.L ^ (e - m') →
        ∀ {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD),
          WideDom S (S.ef ⁻¹' ΩD) →
          ∀ (U V : Config N (SequenceAverages.N0 S)),
            (∀ μ x, x ∈ nearD S (S.ef ⁻¹' ΩD) → U μ x = V μ x) →
          ∀ (α₀ α₁ : ℝ), 0 ≤ α₀ → 0 ≤ α₁ →
            α₀ + α₁ ≤ 1 / 32 → 18 * (S.L : ℝ) ^ 2 * (α₀ + α₁) ≤ a →
            ∀ (q : (WalkBridge.toScales S hM hR).Idx) (hq : (toDomainsDirichlet S hM hR hD).InD q),
              SmallOn G S q.1 (tcube S q.1 (cubeC (S := S) hM hR (q := q)) 5) V α₀ α₁ →
              let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
              let D := scalarCubeDir (S := S) hM hR hme heM hD q
              let α := 18 * (S.L : ℝ) ^ 2 * (α₀ + α₁)
              let ρ := dsf1 T N
              let Cs := CsV T N (dsf0 T) α
                (cDec T N (dsf0 T) α (etaW T N KoW CW' α) Cₜ Koₜ ρ)
              let P := GsD T hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 D
                (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos T).ne')
              ClippedVectorSignedGradientHolderKernel T U P d β (7 / 8 * ρ)
                (2 * signedSmallFieldHolderCoeff d T N ρ Cs (864 * Real.sqrt 8 * N * (T.L : ℝ) ^ 8) α β *
                  (16 * (T.L : ℝ) ^ 4 * Cs)) := by
  obtain ⟨m₀, hm₀, a, KoW, CW', Koₜ, Cₜ, ha, hK⟩ :=
    clipped_cube_vector_signed_holder_kernel_all_exponents d G hGc hG hconn L hL
  refine ⟨m₀, hm₀, a, KoW, CW', Koₜ, Cₜ, ha, ?_⟩
  intro S hSL hM hR e m' hme heM he hm hRe ΩD hD hwide U V hUV α₀ α₁ hα₀ hα₁ hα ha' q hq hsmall
  exact hK S hSL hM hR hme heM he hm hRe hD hwide U V hUV α₀ α₁ hα₀ hα₁ hα ha' q hq hsmall
    β hβ₀ hβ₁


end WalkLocal
end CoreLean

