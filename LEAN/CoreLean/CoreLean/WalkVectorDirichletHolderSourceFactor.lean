import CoreLean.WalkVectorDirichletHolderSourceCutoff
import CoreLean.WalkVectorDirichletSourceProfile

/-! The local Hölder row of a retained factor with a differentiated source. -/

namespace CoreLean
namespace WalkLocal

open Lattices SeqDom SFBounds SmallFieldBlocks SmallFieldDecay VecUnits Transports
open scoped Matrix.Norms.L2Operator

variable {N : ℕ} [NeZero N] {S : SeqDom}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Op" => Module.End ℂ Forms
local notation "block(" y ")" => Blk S.toDomSeq (S.toDomSeq.sc y) y

/-- Put a bounded source in an enlarged block into an exponential block
profile. The support may include the translated input of a cutoff slope. -/
theorem vector_enlarged_source_weight (p : Bp S) (J : Forms) {σ m : ℝ}
    (hRM : 2 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (hσ : 0 ≤ σ) (hm : 0 ≤ m) (hJ : ∀ i x, ‖J i x‖ ≤ m)
    (hSupp : ∀ i x, 2 * S.L ^ S.toDomSeq.sc p.1 ≤ Blocks.dinf x p.1 → J i x = 0)
    (i : Fin 4) (x : Fine) :
    ‖J i x‖ ≤ (m * Real.exp (σ * (8 * S.L + 2))) *
      Real.exp (-(σ * S.dF (bc S.toDomSeq x) p.1)) := by
  by_cases hx : Blocks.dinf x p.1 < 2 * S.L ^ S.toDomSeq.sc p.1
  · have hx' : (Blocks.dinf x p.1 : ℝ) < 2 * (S.L : ℝ) ^ S.toDomSeq.sc p.1 := by exact_mod_cast hx
    have hd := dF_cube_le S hRM hx'
    have hb := dF_bc_le (S := S) x
    have he : S.dF (bc S.toDomSeq x) p.1 ≤ 8 * S.L + 2 := by
      rw [S.dF_comm]
      linarith only [S.dF_triangle p.1 x (bc S.toDomSeq x), hd, hb]
    have hprod := mul_le_mul_of_nonneg_left he hσ
    refine (hJ i x).trans ?_
    calc
      _ = m * Real.exp 0 := by rw [Real.exp_zero, mul_one]
      _ ≤ m * Real.exp (σ * (8 * S.L + 2) + -(σ * S.dF (bc S.toDomSeq x) p.1)) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith only [hprod])) hm
      _ = _ := by rw [Real.exp_add, mul_assoc]
  · rw [hSupp i x (le_of_not_gt hx), norm_zero]
    positivity

/-- The clipped Hölder row for a signed source difference supported on an
enlarged block. The final argument bounds the frame comparison term. -/
def ClippedVectorSignedSourceHolderKernel (T : SeqDom) (U : Config N (SequenceAverages.N0 T))
    (P : Module.End ℂ (Form1 N (SequenceAverages.N0 T))) (d : Bool) (β ρ B : ℝ) : Prop :=
  ∀ (y p : Bp T), 1 ≤ T.toDomSeq.sc y.1 →
    ∀ (i ν : Fin 4) (J : Form1 N (SequenceAverages.N0 T)) (m : ℝ), 0 ≤ m →
      (∀ i x, aB T p ≤ (Blocks.dinf x p.1 : ℝ) → J i x = 0) →
      (∀ i x, ‖J i x‖ ≤ m) →
      ∀ (ζ : Site (SequenceAverages.N0 T) → ℝ) (Z₀ Zβ F : ℝ), 0 ≤ Z₀ → 0 ≤ Zβ →
        BlockHolderCutoff T y β ζ Z₀ Zβ →
        (∀ x, ‖(ζ x : ℂ) • P (vectorSignedDiff d (SequenceAverages.a0 T : ℂ) U ν J) i x‖ ≤ F) →
        holderNorm T.L (T.toDomSeq.sc y.1) U β
          (fun (_ : Unit) x => (ζ x : ℂ) • P (vectorSignedDiff d (SequenceAverages.a0 T : ℂ) U ν J) i x) ≤
          B * (Z₀ + Zβ) * (SequenceAverages.a0 T * aB T y) * Real.exp (-(ρ * T.dF y.1 p.1)) * m + F

set_option maxHeartbeats 2600000 in
-- Spend half the local decay in summing the original determining blocks.
/-- On the enlarged output block the pointwise source-gradient estimate
has one physical spacing. The shifted input of a forward stencil uses
the same estimate with its link factor included. -/
theorem clipped_vector_signed_source_enlarged_profile (U : Config N (SequenceAverages.N0 S)) (P : Op)
    (d : Bool) (hRM : 2 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    {ρ σ Bv Bg c : ℝ} (hρ : 0 ≤ ρ) (hσ : 0 ≤ σ) (hσρ : σ ≤ ρ / 2)
    (hρ' : ρ ≤ 7 / 8 * dsf1 S N) (hBv : 0 ≤ Bv) (hc : 0 ≤ c)
    (hK : ClippedVectorKernel S U P Bv Bg)
    (hsum : ∀ y : Bp S, ∑ z : Bp S, Real.exp (-(ρ / 2 * dB S y z)) ≤ c)
    (hAd : ∀ ν x Z, ‖Ad (U ν x) Z‖ ≤ 2 * ‖Z‖)
    (y p : Bp S) (i ν : Fin 4) (J : Forms) {m : ℝ} (hm : 0 ≤ m) (hJ : ∀ i x, ‖J i x‖ ≤ m)
    (hSupp : ∀ i x, aB S p ≤ (Blocks.dinf x p.1 : ℝ) → J i x = 0)
    (x : Fine) (hx : Blocks.dinf x y.1 < S.L ^ S.toDomSeq.sc y.1) :
    let a := SequenceAverages.a0 S
    let H := (4 * Real.sqrt N * Bv * c * S.L) *
      Real.exp (3 * ρ + σ * (16 * S.L + 2) + Real.log S.L * (8 * S.L))
    ‖P (vectorSignedDiff d (a : ℂ) U ν J) i x‖ ≤ H * (a * aB S y) *
      Real.exp (-(σ * S.dF y.1 p.1)) * m := by
  classical
  let a := SequenceAverages.a0 S
  let ε := Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ)
  let W := (2 * m) * Real.exp (σ * (8 * S.L + 2))
  let c₀ (z : Bp S) := W * Real.exp (-(σ * dB S z p))
  have ha := SequenceAverages.a0_pos S
  have hL : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have hA₀ : 0 < aB S p := aB_pos _ _
  have hA₁ : 0 < aB S y := aB_pos _ _
  have hε₀ : 0 ≤ ε := div_nonneg (Real.log_nonneg hL) (by positivity)
  have hε : ε ≤ Real.log S.L :=
    div_le_self (Real.log_nonneg hL) (by linarith only [hRM, hL])
  have hC₀ (z : Bp S) : 0 ≤ c₀ z := by dsimp only [c₀, W]; positivity
  have hJd (k : Fin 4) (z : Fine) : ‖J k z‖ ≤ c₀ ⟨bc S.toDomSeq z, bc_mem_detB S z⟩ := by
    apply vector_enlarged_source_weight p J hRM hσ (by positivity)
    · intro i x; exact (hJ i x).trans (by linarith only [hm])
    · intro i t ht
      have hh : 2 * aB S p ≤ (Blocks.dinf t p.1 : ℝ) := by dsimp only [aB]; exact_mod_cast ht
      exact hSupp i t (by linarith only [hh, hA₀])
  have hShift (k : Fin 4) (z : Fine) :
      ‖Ad (U ν z) (J k (z + unit _ ν))‖ ≤ c₀ ⟨bc S.toDomSeq z, bc_mem_detB S z⟩ := by
    let J' : Forms := fun i x => Ad (U ν x) (J i (x + unit _ ν))
    change ‖J' k z‖ ≤ _
    apply vector_enlarged_source_weight p J' hRM hσ (by positivity)
    · intro i x
      exact (hAd ν x _).trans (mul_le_mul_of_nonneg_left (hJ i _) (by norm_num))
    · intro i t ht
      have hd₁ := SFBounds.dinf_add_unit' S t ν
      have hd₂ := Blocks.dinf_triangle t (t + unit _ ν) p.1
      rw [Blocks.dinf_comm t (t + unit _ ν)] at hd₂
      have hl : 1 ≤ S.L ^ S.toDomSeq.sc p.1 := one_le_pow₀ (by have := S.Lpos; omega)
      have hw : S.L ^ S.toDomSeq.sc p.1 ≤ Blocks.dinf (t + unit _ ν) p.1 := by omega
      have h := hSupp i (t + unit _ ν) (by dsimp only [aB]; exact_mod_cast hw)
      simp [J', h, Ad]
  have hProfile : ‖P (vectorSignedDiff d (a : ℂ) U ν J) i x‖ ≤
      (a * (S.L : ℝ) ^ S.toDomSeq.sc x * (2 * Real.sqrt N * Bv * Real.exp (2 * ρ))) *
        ∑ z : Bp S, Real.exp (-(ρ * S.dF x z.1)) * c₀ z := by
    cases d
    · simp only [vectorSignedDiff, Bool.false_eq_true, ite_false, show vectorDbw (a : ℂ) U ν J =
        (fun i => Dbw (a : ℂ) U ν (J i)) from funext fun i => funext fun x => vectorDbw_apply _ _ _ _ _ _]
      exact clipped_vector_backward_source_blocks S U P hBv hρ hρ' hK Finset.univ ν J c₀
        (fun z _ => hC₀ z) hJd (fun _ _ ht => (ht (Finset.mem_univ _)).elim) i x
    · simp only [vectorSignedDiff, ite_true, show vectorDfw (a : ℂ) U ν J =
        (fun i => Dfw (a : ℂ) U ν (J i)) from funext fun i => funext fun x => vectorDfw_apply _ _ _ _ _ _]
      exact clipped_vector_forward_source_blocks S U P hBv hρ hρ' hK Finset.univ ν J c₀
        (fun z _ => hC₀ z) hShift (fun _ _ ht => (ht (Finset.mem_univ _)).elim) i x
  let b : Bp S := ⟨bc S.toDomSeq x, bc_mem_detB S x⟩
  have hE (z : Bp S) : Real.exp (-(ρ * S.dF x z.1)) * c₀ z ≤
      (Real.exp ρ * W * Real.exp (-(σ * S.dF x p.1))) *
        Real.exp (-(ρ / 2 * dB S b z)) := by
    have h₁ := S.dF_triangle x z.1 p.1
    have h₂ := S.dF_triangle b.1 x z.1
    have hb : S.dF b.1 x ≤ 2 := by rw [S.dF_comm]; exact dF_bc_le (S := S) x
    have h₃ : 0 ≤ (ρ / 2 - σ) * S.dF x z.1 :=
      mul_nonneg (sub_nonneg.mpr hσρ) (S.dF_nonneg _ _)
    have h₄ := mul_le_mul_of_nonneg_left h₁ hσ
    have h₅ := mul_le_mul_of_nonneg_left h₂ (show 0 ≤ ρ / 2 by positivity)
    have h₆ := mul_le_mul_of_nonneg_left hb (show 0 ≤ ρ / 2 by positivity)
    have he : Real.exp (-(ρ * S.dF x z.1)) * Real.exp (-(σ * S.dF z.1 p.1)) ≤
        Real.exp ρ * Real.exp (-(σ * S.dF x p.1)) * Real.exp (-(ρ / 2 * dB S b z)) := by
      rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
      exact Real.exp_le_exp.mpr (by dsimp only [dB]; linarith only [h₃, h₄, h₅, h₆])
    dsimp only [c₀, dB]
    have h := mul_le_mul_of_nonneg_right he (show 0 ≤ W from by dsimp only [W]; positivity)
    convert h using 1 <;> (try dsimp only [dB]) <;> ring
  have hSum : (∑ z : Bp S, Real.exp (-(ρ * S.dF x z.1)) * c₀ z) ≤
      (Real.exp ρ * W * Real.exp (-(σ * S.dF x p.1))) * c := by
    refine (Finset.sum_le_sum fun z _ => hE z).trans ?_
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (hsum b) (by dsimp only [W]; positivity)
  have hx' : (Blocks.dinf x y.1 : ℝ) < 2 * aB S y := by
    have h : (Blocks.dinf x y.1 : ℝ) < aB S y := by dsimp only [aB]; exact_mod_cast hx
    linarith only [h, hA₁]
  have hd := dF_cube_le S hRM hx'
  have hSc : (S.L : ℝ) ^ S.toDomSeq.sc x ≤ S.L * aB S y * Real.exp (Real.log S.L * (8 * S.L)) := by
    refine ((pow_sc_le_dF S y.1 x).1).trans ?_
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply Real.exp_le_exp.mpr
    exact (mul_le_mul_of_nonneg_left hd hε₀).trans
      (mul_le_mul_of_nonneg_right hε (by positivity))
  have hExp : Real.exp (-(σ * S.dF x p.1)) ≤
      Real.exp (σ * (8 * S.L)) * Real.exp (-(σ * S.dF y.1 p.1)) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    linarith only [mul_le_mul_of_nonneg_left hd hσ,
      mul_le_mul_of_nonneg_left (S.dF_triangle y.1 x p.1) hσ]
  refine (hProfile.trans (mul_le_mul_of_nonneg_left hSum (by positivity))).trans ?_
  calc
    _ ≤ (a * (S.L * aB S y * Real.exp (Real.log S.L * (8 * S.L))) *
          (2 * Real.sqrt N * Bv * Real.exp (2 * ρ))) *
        ((Real.exp ρ * W * (Real.exp (σ * (8 * S.L)) * Real.exp (-(σ * S.dF y.1 p.1)))) * c) := by
      dsimp only [W]
      gcongr
    _ = _ := by
      dsimp only [W]
      rw [show Real.exp (3 * ρ + σ * (16 * S.L + 2) + Real.log S.L * (8 * S.L)) =
          Real.exp (2 * ρ) * Real.exp ρ * Real.exp (σ * (8 * S.L + 2)) *
            Real.exp (σ * (8 * S.L)) * Real.exp (Real.log S.L * (8 * S.L)) by
        rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
        congr 1
        ring]
      ring


set_option maxHeartbeats 3700000 in
-- Bound the differentiated source and the cutoff-slope source separately.
/-- Both cutoff terms of the clipped signed-source Hölder row. The factor
`t * s` in the second term is the cutoff slope times the output spacing. -/
theorem clipped_vector_signed_source_cutoff_holder
    (U : Config N (SequenceAverages.N0 S)) (P : Op) (d : Bool)
    (hRM : 2 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    {β ρ σ Bv Bg A B c Z₀ Zβ t : ℝ}
    (hβ₀ : 0 < β) (hβ₁ : β ≤ 1) (hρ : 0 ≤ ρ) (hσ : 0 ≤ σ) (hσρ : σ ≤ ρ / 2)
    (hρ' : ρ ≤ 7 / 8 * dsf1 S N) (hBv : 0 ≤ Bv) (hBg : 0 ≤ Bg) (hc : 0 ≤ c)
    (hA : 1 ≤ A) (hZ₀ : 0 ≤ Z₀) (hZβ : 0 ≤ Zβ) (ht : 0 ≤ t)
    (hK : ClippedVectorKernel S U P Bv Bg) (hKH : ClippedVectorSignedSourceHolderKernel S U P d β σ B)
    (hsum : ∀ y : Bp S, ∑ z : Bp S, Real.exp (-(ρ / 2 * dB S y z)) ≤ c)
    (hAd : ∀ ν x Z, ‖Ad (U ν x) Z‖ ≤ 2 * ‖Z‖ ∧ ‖Ad (U ν x)⁻¹ Z‖ ≤ 2 * ‖Z‖)
    (y p : Bp S) (hy : 1 ≤ S.toDomSeq.sc y.1) (hTrans : VectorBlockTransports S U y A)
    (ζ h : Fine → ℝ) (hζ : BlockHolderCutoff S y β (fun x => ζ x * h x) Z₀ Zβ)
    (hh : ∀ x, |h x| ≤ 1) (hSlope : ∀ x ν, |h (x + sh d ν) - h x| ≤ t * SequenceAverages.a0 S)
    (i ν : Fin 4) (J : Forms) {m : ℝ} (hm : 0 ≤ m) (hJ : ∀ i x, ‖J i x‖ ≤ m)
    (hSupp : ∀ i x, aB S p ≤ (Blocks.dinf x p.1 : ℝ) → J i x = 0) :
    let a := SequenceAverages.a0 S
    let s := a * aB S y
    let ε := Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ)
    let E := Real.exp (-(σ * S.dF y.1 p.1))
    let V := 2 * Real.sqrt N * Bv * Real.exp (2 * ρ)
    let G := 2 * Real.sqrt N * Bg * Real.exp (2 * ρ)
    let M := V * (S.L : ℝ) ^ 2 * Real.exp (2 * (ε * (8 * S.L)) + ρ * (8 * S.L))
    let C := A * (G * (2 * S.L) * Real.exp (ρ * (S.L + 2))) *
      S.L * Real.exp (ε * (8 * S.L) + ρ * (8 * S.L + 2))
    let H := (4 * Real.sqrt N * Bv * c * S.L) *
      Real.exp (3 * ρ + σ * (16 * S.L + 2) + Real.log S.L * (8 * S.L))
    holderNorm S.L (S.toDomSeq.sc y.1) U β
      (fun (_ : Unit) x => (ζ x : ℂ) • HL h (P (HL h (vectorSignedDiff d (a : ℂ) U ν J))) i x) ≤
      (B * (Z₀ + Zβ) + Z₀ * H + (Z₀ * C + A * Zβ * M) *
        (2 * t * s * c * Real.exp (σ * (8 * S.L + 2)))) * s * E * m := by
  let a := SequenceAverages.a0 S
  let s := a * aB S y
  let ε := Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ)
  let E := Real.exp (-(σ * S.dF y.1 p.1))
  let V := 2 * Real.sqrt N * Bv * Real.exp (2 * ρ)
  let G := 2 * Real.sqrt N * Bg * Real.exp (2 * ρ)
  let M := V * (S.L : ℝ) ^ 2 * Real.exp (2 * (ε * (8 * S.L)) + ρ * (8 * S.L))
  let C := A * (G * (2 * S.L) * Real.exp (ρ * (S.L + 2))) *
    S.L * Real.exp (ε * (8 * S.L) + ρ * (8 * S.L + 2))
  let H := (4 * Real.sqrt N * Bv * c * S.L) *
    Real.exp (3 * ρ + σ * (16 * S.L + 2) + Real.log S.L * (8 * S.L))
  let w (x : Fine) := ζ x * h x
  let v := HL h J
  let f := (a : ℂ)⁻¹ • muSrc d U ν h J
  have ha := SequenceAverages.a0_pos S
  have haY := aB_pos S y
  have hA₀ := zero_le_one.trans hA
  have hVNorm (i : Fin 4) (x : Fine) : ‖v i x‖ ≤ m := by
    change ‖(h x : ℂ) • J i x‖ ≤ _
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hh x)).trans (hJ i x)
  have hVSupp (i : Fin 4) (x : Fine) (hx : aB S p ≤ (Blocks.dinf x p.1 : ℝ)) : v i x = 0 := by
    simp [v, HL_apply, hmul, hSupp i x hx]
  have hSup (x : Fine) : ‖(w x : ℂ) • P (vectorSignedDiff d (a : ℂ) U ν v) i x‖ ≤ Z₀ * (H * s * E * m) := by
    by_cases hx : Blocks.dinf x y.1 < S.L ^ S.toDomSeq.sc y.1
    · rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul (hζ.norm_le x)
        (clipped_vector_signed_source_enlarged_profile U P d hRM hρ hσ hσρ hρ' hBv hc hK hsum
          (fun ν x Z => (hAd ν x Z).1) y p i ν v hm hVNorm hVSupp x hx) (norm_nonneg _) hZ₀
    · rw [show w x = 0 from hζ.supported x (le_of_not_gt hx), Complex.ofReal_zero, zero_smul, norm_zero]
      dsimp only [H, s, E]
      positivity
  have hLead := hKH y p hy i ν v m hm hVSupp hVNorm w Z₀ Zβ _ hZ₀ hZβ hζ hSup
  let P₀ : Set Fine := {x | Blocks.dinf x p.1 < S.L ^ S.toDomSeq.sc p.1}
  have hB₀ : SuppIn P₀ J := by
    intro i x hx
    have hx' : S.L ^ S.toDomSeq.sc p.1 ≤ Blocks.dinf x p.1 := le_of_not_gt hx
    exact hSupp i x (by dsimp only [aB]; exact_mod_cast hx')
  obtain ⟨hFnorm, hFsupp⟩ := vector_signed_source_slope_bound U d ν h J P₀ hm ht hJ hB₀
    (fun x => hSlope x ν) hAd
  have hFsup (i : Fin 4) (x : Fine) (hx : 2 * S.L ^ S.toDomSeq.sc p.1 ≤ Blocks.dinf x p.1) :
      f i x = 0 := by
    apply hFsupp
    intro hn
    have hn' : Blocks.dinf (x + sh d ν) p.1 < S.L ^ S.toDomSeq.sc p.1 := hn
    have hd := dinf_sh_le d ν x
    have ht := Blocks.dinf_triangle x (x + sh d ν) p.1
    rw [Blocks.dinf_comm x (x + sh d ν)] at ht
    omega
  let W := (2 * t * m) * Real.exp (σ * (8 * S.L + 2))
  have hProfile := vector_enlarged_source_weight p f hRM hσ (by positivity) hFnorm hFsup
  let K := (Z₀ * C + A * Zβ * M) * s ^ 2
  have hK₀ : 0 ≤ K := by dsimp only [K, C, M, V, G]; positivity
  have hRows (z : Bp S) (l : Forms) (n : ℝ) (hn : 0 ≤ n) (hN : ∀ i x, ‖l i x‖ ≤ n)
      (hSrc : ∀ i x, bc S.toDomSeq x ≠ z.1 → l i x = 0) :
      holderNorm S.L (S.toDomSeq.sc y.1) U β (fun (_ : Unit) x => (w x : ℂ) • P l i x) ≤
        K * Real.exp (-(ρ * dB S y z)) * n :=
    clipped_vector_value_cutoff_holder_row U P hRM hβ₀ hβ₁ hρ hρ' hBv hBg hA hZ₀ hZβ hK
      (fun ν x Z => (hAd ν x Z).2) y z hTrans w hζ i l hn hN
      (fun i x hx => hSrc i x (fun he => hx (by have hMem := mem_blk_bc S x; rwa [he] at hMem)))
  have hErr := vector_weighted_holder_of_block_rows U P y p i w hσ hσρ hK₀ (hsum y)
    hRows f (show 0 ≤ W by dsimp only [W]; positivity) hProfile
  have hSplit := vector_signed_source_cutoff_holder_split U P d (a : ℂ) ν i (S.toDomSeq.sc y.1) β ζ h J
  refine (hSplit.trans (add_le_add hLead hErr)).trans_eq ?_
  change B * (Z₀ + Zβ) * s * E * m + Z₀ * (H * s * E * m) + K * c * E * W = _
  dsimp only [K, W]
  ring


open WalkBridge PartitionUnity SFBox SFBox.SeqDomBox CompressedInverse SequenceOperators

set_option maxHeartbeats 3300000 in
-- Put the transport correction of the small-field estimate into the input bound.
/-- The clipped source Hölder kernel follows from either signed
small-field estimate and the smallness of the frame correction. -/
theorem clipped_cube_vector_signed_source_holder_kernel_all_exponents (d : Bool) (G : GaugeGroup N) (hGc : IsClosed G.mats)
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
                ClippedVectorSignedSourceHolderKernel T U P d β (7 / 8 * ρ)
                (2 * Kv T N ρ Cs (864 * Real.sqrt 8 * N * (T.L : ℝ) ^ 8) β *
                  (16 * (T.L : ℝ) ^ 3 * Cs) * signedSourceHolderCoefficient d T ρ) := by
  obtain ⟨m₀, hm₀, a, KoW, CW', Koₜ, Cₜ, ha, hGs⟩ :=
    clipped_cube_vector_signed_source_holder_of_agree d G hGc hG hconn L hL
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
theorem clipped_cube_vector_signed_source_holder_kernel_of_agree (d : Bool) (G : GaugeGroup N) (hGc : IsClosed G.mats)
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
              ClippedVectorSignedSourceHolderKernel T U P d β (7 / 8 * ρ)
                (2 * Kv T N ρ Cs (864 * Real.sqrt 8 * N * (T.L : ℝ) ^ 8) β *
                  (16 * (T.L : ℝ) ^ 3 * Cs) * signedSourceHolderCoefficient d T ρ) := by
  obtain ⟨m₀, hm₀, a, KoW, CW', Koₜ, Cₜ, ha, hK⟩ :=
    clipped_cube_vector_signed_source_holder_kernel_all_exponents d G hGc hG hconn L hL
  refine ⟨m₀, hm₀, a, KoW, CW', Koₜ, Cₜ, ha, ?_⟩
  intro S hSL hM hR e m' hme heM he hm hRe ΩD hD hwide U V hUV α₀ α₁ hα₀ hα₁ hα ha' q hq hsmall
  exact hK S hSL hM hR hme heM he hm hRe hD hwide U V hUV α₀ α₁ hα₀ hα₁ hα ha' q hq hsmall
    β hβ₀ hβ₁


end WalkLocal
end CoreLean

