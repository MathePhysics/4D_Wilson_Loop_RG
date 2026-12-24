module

public import CoreLean.WalkVectorDirichletHolderTransposeProjection
public import CoreLean.WalkVectorDirichletHolderSourceOriginal

@[expose] public section

/-! Original-block value Hölder rows for transposed projection inputs. -/

namespace CoreLean
namespace WalkLocal

open Lattices SeqDom SFBounds SmallFieldBlocks SmallFieldDecay VecUnits Transports WalkBridge PartitionUnity
  SequenceOperators BlockCalc
open scoped Matrix.Norms.L2Operator

variable {N : ℕ} [NeZero N] {S : SeqDom} {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Op" => Module.End ℂ Forms
local notation "block(" y ")" => Blk S.toDomSeq (S.toDomSeq.sc y) y

/-- The value Hölder coefficient of a retained cube on original blocks. -/
noncomputable def vectorValueHolderFactorConstant (L N : ℕ) (C₁ ρ Bv Bg A Z₀ Zβ : ℝ) : ℝ :=
  let l : ℝ := L
  let e := Real.log L
  let k := 776 * max C₁ 3 * l + 3
  let V := 2 * Real.sqrt N * Bv * Real.exp (2 * ρ)
  let G := 2 * Real.sqrt N * Bg * Real.exp (2 * ρ)
  let M := V * l ^ 2 * Real.exp (2 * (e * (8 * l)) + ρ * (8 * l))
  let C := A * (G * (2 * l) * Real.exp (ρ * (l + 2))) * l * Real.exp (e * (8 * l) + ρ * (8 * l + 2))
  Z₀ * C + A * (Zβ + Z₀ * (k * l)) * M

variable (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R)
variable {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)
variable {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD)
variable (hG : G.LieInput)
-- Use the local value row with the product of the test function and the outer cutoff.
/-- The value Hölder row on the original block lattice for one retained
cube. This is the Green row used by the transposed projection terms. -/
theorem vector_dirichlet_factor_value_holder_row
    (U : Config N (SequenceAverages.N0 S)) (hM3 : 3 ≤ S.mM)
    {β ρ C₁ Bv Bg A Z₀ Zβ : ℝ}
    (hβ₀ : 0 < β) (hβ₁ : β ≤ 1) (hρ : 0 ≤ ρ)
    (hC₁ : 0 ≤ C₁) (hBv : 0 ≤ Bv) (hBg : 0 ≤ Bg)
    (hA : 1 ≤ A) (hZ₀ : 0 ≤ Z₀) (hZβ : 0 ≤ Zβ)
    (hLip : ∀ x z, |prof x - prof z| ≤ C₁ * |x - z|)
    (hLink : ∀ ν x Z, ‖Ad (U ν x)⁻¹ Z‖ ≤ 2 * ‖Z‖)
    (y p : Bp S) (hTrans : VectorBlockTransports S U y A)
    (ζ : Fine → ℝ) (hζ : BlockHolderCutoff S y β ζ Z₀ Zβ)
    (q : (WalkBridge.toScales S hM hR).Idx) (hq : q ∈ holderCutoffCubes hM hR y)
    (hq' : (toDomainsDirichlet S hM hR hD).InD q)
    (hLocal :
      let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq') hme heM
      let P := vectorCubeGreen hM hR hme heM hD hG U q
      2 * (T.L : ℝ) ≤ ((T.R * T.L ^ T.mM : ℕ) : ℝ) ∧
      ρ ≤ 7 / 8 * dsf1 T N ∧ ClippedVectorKernel T U P Bv Bg)
    (i : Fin 4) (J : Forms) (m : ℝ) (hm : 0 ≤ m) (hJ : ∀ i x, ‖J i x‖ ≤ m)
    (hSrc : ∀ i x, bc S.toDomSeq x ≠ p.1 → J i x = 0) :
    let a := SequenceAverages.a0 S
    let P := vectorCubeGreen hM hR hme heM hD hG U q
    let H : Op := HL (hWDir S hM hR hD q)
    holderNorm S.L (S.toDomSeq.sc y.1) U β (fun (_ : Unit) x => (ζ x : ℂ) • H (P (H J)) i x) ≤
      vectorValueHolderFactorConstant S.L N C₁ ρ Bv Bg A Z₀ Zβ *
        (a * aB S y) ^ 2 * Real.exp (-(ρ * dB S y p)) * m := by
  classical
  let a := SequenceAverages.a0 S
  let P := vectorCubeGreen hM hR hme heM hD hG U q
  let h := hWDir S hM hR hD q
  let s := a * aB S y
  let E := Real.exp (-(ρ * dB S y p))
  let L := (S.L : ℝ)
  let B₀ := vectorValueHolderFactorConstant S.L N C₁ ρ Bv Bg A Z₀ Zβ
  have ha := SequenceAverages.a0_pos S
  have hL : 1 ≤ L := by dsimp only [L]; exact_mod_cast S.Lpos
  have hL₀ : 0 ≤ L := zero_le_one.trans hL
  have hs : 0 ≤ s := mul_nonneg ha.le (aB_pos S y).le
  have hA₀ := zero_le_one.trans hA
  have hB₀ : 0 ≤ B₀ := by dsimp only [B₀, vectorValueHolderFactorConstant]; positivity
  by_cases hp : p ∈ ptsB hM hR q
  swap
  · have hZero : HL h J = 0 := by
      funext i x
      by_cases hx : h x = 0
      · simp [HL_apply, hmul, hx]
      · have he : bc S.toDomSeq x ≠ p.1 := by
          intro he
          exact hp ((Subtype.ext he : (⟨bc S.toDomSeq x, bc_mem_detB S x⟩ : Bp S) = p) ▸
            dir_cutoff_block_mem hM hR hD hx)
        simp [HL_apply, hmul, hSrc i x he]
    change holderNorm S.L (S.toDomSeq.sc y.1) U β
      (fun (_ : Unit) x => (ζ x : ℂ) • HL h (P (HL h J)) i x) ≤ B₀ * s ^ 2 * E * m
    rw [hZero, map_zero, map_zero]
    refine (holderNorm_le_iff (by dsimp only [E]; positivity)).2 ?_
    intro _ x x' γ hne hd hγ
    simp [Ad]
    dsimp only [E]
    positivity
  let hqt := inD_of_inDdir S hM hR hD hq'
  let T := cubeT hM hR hqt hme heM
  have hTL : T.L = S.L := rfl
  have hyQ : y.1 ∈ ptsQt hM hR (q := q) := (Finset.mem_filter.mp hq).2
  obtain ⟨hyDet, hySc⟩ := ptsQt_T hM hR hqt hme heM hM3 hyQ
  let yT : Bp T := ⟨y.1, hyDet⟩
  obtain ⟨pT, hpT, -, hPT⟩ := stencil_block_copy hM hR hme heM hD hM3 q hq' p ((mem_ptsB hM hR).mp hp)
  have hay : aB T yT = aB S y := by
    change (S.L : ℝ) ^ T.toDomSeq.sc y.1 = (S.L : ℝ) ^ S.toDomSeq.sc y.1
    rw [hySc]
  let r := sM S q.1
  let k := 776 * max C₁ 3 * L + 3
  let t := k / r
  let w (x : Fine) := ζ x * h x
  let zβ := Zβ + Z₀ * (t * a) * aB S y
  have hr : 0 < r := sM_pos (S := S) q.1
  have hk : 0 ≤ k := by dsimp only [k]; positivity
  have ht : 0 ≤ t := div_nonneg hk hr.le
  have hzβ : 0 ≤ zβ := by dsimp only [zβ]; have := aB_pos S y; positivity
  have hh (x : Fine) : |h x| ≤ 1 := by
    have hh := (toDomainsDirichlet S hM hR hD).pu_mem q (WalkBridge.lift S x)
    exact (abs_of_nonneg hh.1).trans_le hh.2
  have hLipH (x x' : Fine) (_ : Blocks.d1 x x' ≤ S.L ^ S.toDomSeq.sc y.1) :
      |h x' - h x| ≤ (t * a) * (Blocks.d1 x x' : ℝ) := by
    have he := hWDir_lip S hM hR hD hC₁ hLip q x' x
    have hd : (Blocks.dinf x' x : ℝ) ≤ Blocks.d1 x x' := by
      rw [Blocks.dinf_comm]
      exact_mod_cast Blocks.dinf_le_d1 x x'
    exact he.trans ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hd ha.le) ht).trans_eq (by ring))
  have hCut : BlockHolderCutoff T yT β w Z₀ zβ := by
    refine ⟨?_, ?_, ?_⟩
    · intro x hx
      change S.L ^ T.toDomSeq.sc y.1 ≤ Blocks.dinf x y.1 at hx
      rw [hySc] at hx
      simp [w, hζ.supported x hx]
    · intro x
      change |ζ x * h x| ≤ Z₀
      rw [abs_mul]
      exact (mul_le_mul (hζ.norm_le x) (hh x) (abs_nonneg _) hZ₀).trans_eq (mul_one _)
    · intro x x' hd
      let x₀ : Fine := x
      let x₁ : Fine := x'
      have hdS : Blocks.d1 x₀ x₁ ≤ S.L ^ S.toDomSeq.sc y.1 := by
        change Blocks.d1 x₀ x₁ ≤ S.L ^ T.toDomSeq.sc y.1 at hd
        rwa [hySc] at hd
      rw [hay]
      let R := ((Blocks.d1 x₀ x₁ : ℝ) / aB S y) ^ β
      have haY₀ := aB_pos S y
      have hR : 0 ≤ R := by dsimp only [R]; positivity
      have hDist : (Blocks.d1 x₀ x₁ : ℝ) ≤ aB S y := by dsimp only [aB]; exact_mod_cast hdS
      have hPow : (Blocks.d1 x₀ x₁ : ℝ) ≤ aB S y * R :=
        le_mul_rpow_div (by positivity) (aB_pos S y) hDist hβ₀ hβ₁
      change |ζ x₁ * h x₁ - ζ x₀ * h x₀| ≤ zβ * R
      rw [show ζ x₁ * h x₁ - ζ x₀ * h x₀ =
        (ζ x₁ - ζ x₀) * h x₁ + ζ x₀ * (h x₁ - h x₀) by ring]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul]
      have h₁ := mul_le_mul (hζ.modulus x₀ x₁ hdS) (hh x₁) (abs_nonneg _) (mul_nonneg hZβ hR)
      have h₂ := mul_le_mul (hζ.norm_le x₀)
        ((hLipH x₀ x₁ hdS).trans (mul_le_mul_of_nonneg_left hPow (mul_nonneg ht ha.le)))
        (abs_nonneg _) hZ₀
      refine (add_le_add h₁ h₂).trans_eq ?_
      change Zβ * R * 1 + Z₀ * ((t * a) * (aB S y * R)) = zβ * R
      dsimp only [zβ]
      ring
  have hTT : VectorBlockTransports T U yT A := by
    intro x γ hx hh hn Z
    change (Blocks.dinf x y.1 < S.L ^ T.toDomSeq.sc y.1 ∨
      Blocks.dinf (pend x γ) y.1 < S.L ^ T.toDomSeq.sc y.1) at hx
    change γ.length ≤ S.L ^ T.toDomSeq.sc y.1 at hn
    rw [hySc] at hx hn
    exact hTrans x γ hx hh hn Z
  have hTS (i : Fin 4) (x : Fine) (hx : x ∉ Blk T.toDomSeq (T.toDomSeq.sc pT.1) pT.1) :
      (HL h J) i x = 0 := by
    have he : x ∉ Blk S.toDomSeq (S.toDomSeq.sc p.1) p.1 := fun he => hx (hPT x he)
    have hJ₀ := hSrc i x (fun hh => he (by have hMem := mem_blk_bc S x; rwa [hh] at hMem))
    simp [HL_apply, hmul, hJ₀]
  have hNorm (i : Fin 4) (x : Fine) : ‖(HL h J) i x‖ ≤ m := by
    change ‖(h x : ℂ) • J i x‖ ≤ _
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hh x)).trans (hJ i x)
  obtain ⟨hRMT, hρT, hKT⟩ := hLocal
  have hLocalBound := clipped_vector_value_cutoff_holder_row (S := T) U P hRMT hβ₀ hβ₁
    hρ hρT hBv hBg hA hZ₀ hzβ hKT hLink yT pT hTT w hCut i (HL h J) hm hNorm hTS
  let ε := Real.log S.L / ((T.R * T.L ^ T.mM : ℕ) : ℝ)
  let V := 2 * Real.sqrt N * Bv * Real.exp (2 * ρ)
  let G := 2 * Real.sqrt N * Bg * Real.exp (2 * ρ)
  let Mil := fun ε : ℝ => V * L ^ 2 * Real.exp (2 * (ε * (8 * L)) + ρ * (8 * L))
  let Cil := fun ε : ℝ => A * (G * (2 * L) * Real.exp (ρ * (L + 2))) * L *
    Real.exp (ε * (8 * L) + ρ * (8 * L + 2))
  let Eₜ := Real.exp (-(ρ * T.dF yT.1 pT.1))
  rw [show T.toDomSeq.sc yT.1 = S.toDomSeq.sc y.1 from hySc, hay, hTL] at hLocalBound
  have he : (fun (_ : Unit) x => (ζ x : ℂ) • HL h (P (HL h J)) i x) =
      (fun (_ : Unit) x => (w x : ℂ) • P (HL h J) i x) := by
    funext _ x
    simp only [w, HL_apply, hmul, Complex.ofReal_mul, smul_smul]
  change holderNorm S.L (S.toDomSeq.sc y.1) U β
    (fun (_ : Unit) x => (ζ x : ℂ) • HL h (P (HL h J)) i x) ≤ _
  rw [he]
  change holderNorm S.L (S.toDomSeq.sc y.1) U β
      (fun (_ : Unit) x => (w x : ℂ) • P (HL h J) i x) ≤
    (Z₀ * Cil ε + A * zβ * Mil ε) * s ^ 2 * Eₜ * m at hLocalBound
  refine hLocalBound.trans ?_
  have hRatio : s / r ≤ L := by
    have he : r = L ^ S.mM * L ^ (q.1 : ℕ) * a := by
      change sM S q.1 = _
      dsimp only [sM, sp, L, a]
      change _ = _ * _ * eta S.L S.k
      push_cast
      ring
    refine (div_le_iff₀ hr).2 ?_
    rw [he]
    have hsc := (holderCutoffCube_scales hM hR hM3 y hq).2
    have hpow : aB S y ≤ L ^ ((q.1 : ℕ) + 1) := pow_le_pow_right₀ hL hsc
    have hu := mul_le_mul_of_nonneg_left hpow ha.le
    rw [pow_succ] at hu
    have hM₁ : 1 ≤ L ^ S.mM := one_le_pow₀ hL
    have hv := mul_le_mul_of_nonneg_right hM₁ (by positivity : 0 ≤ L * L ^ (q.1 : ℕ) * a)
    dsimp only [s]
    nlinarith only [hu, hv]

  have hSize : t * s ≤ k * L := by
    calc t * s = k * (s / r) := by dsimp only [t]; ring
         _ ≤ _ := mul_le_mul_of_nonneg_left hRatio hk
  have hZ : zβ ≤ Zβ + Z₀ * (k * L) := by
    dsimp only [zβ]
    have h := mul_le_mul_of_nonneg_left hSize hZ₀
    dsimp only [s] at h
    linarith only [h]
  have hε : ε ≤ Real.log S.L := by
    have hRM₁ : 1 ≤ ((T.R * T.L ^ T.mM : ℕ) : ℝ) := by
      rw [hTL] at hRMT
      linarith only [hRMT, hL]
    exact div_le_self (Real.log_nonneg hL) hRM₁
  have hE : Eₜ ≤ E := by
    apply Real.exp_le_exp.mpr
    apply neg_le_neg
    apply mul_le_mul_of_nonneg_left _ hρ
    change S.dF y.1 p.1 ≤ T.dF y.1 pT.1
    rw [hpT]
    exact dF_cube_ge hM hR hme heM hqt (r := 0) (by norm_num) y.1 p.1
  have hM : Mil ε ≤ Mil (Real.log S.L) := by dsimp only [Mil]; gcongr
  have hC : Cil ε ≤ Cil (Real.log S.L) := by dsimp only [Cil]; gcongr
  have hEn : 0 ≤ E := Real.exp_nonneg _
  have hEt : 0 ≤ Eₜ := Real.exp_nonneg _
  have hMl (e : ℝ) : 0 ≤ Mil e := by dsimp only [Mil, V]; positivity
  have hCl (e : ℝ) : 0 ≤ Cil e := by dsimp only [Cil, G]; positivity
  calc
    _ ≤ (Z₀ * Cil (Real.log S.L) + A * (Zβ + Z₀ * (k * L)) * Mil (Real.log S.L)) *
        s ^ 2 * E * m := by gcongr
    _ = _ := rfl


open scoped Classical
-- Insert the output mask of the projection before the retained Green row.
/-- The transposed projection term in the original-block Hölder norm.
The block bound may be either the inner projection difference or the
outer global projection with its separation gain already included. -/
theorem vector_dirichlet_transposed_projection_holder_of_BB
    (U : Config N (SequenceAverages.N0 S)) (Aop : Op) (hM3 : 3 ≤ S.mM)
    {β ρ σ C₁ Bv Bg A Z₀ Zβ b c : ℝ}
    (hβ₀ : 0 < β) (hβ₁ : β ≤ 1) (hρ : 0 ≤ ρ) (hσ : 0 ≤ σ) (hσρ : σ ≤ ρ)
    (hC₁ : 0 ≤ C₁) (hBv : 0 ≤ Bv) (hBg : 0 ≤ Bg)
    (hA : 1 ≤ A) (hZ₀ : 0 ≤ Z₀) (hZβ : 0 ≤ Zβ) (hb : 0 ≤ b)
    (hLip : ∀ x z, |prof x - prof z| ≤ C₁ * |x - z|)
    (hLink : ∀ ν x Z, ‖Ad (U ν x)⁻¹ Z‖ ≤ 2 * ‖Z‖)
    (y p : Bp S) (hTrans : VectorBlockTransports S U y A)
    (hRate : σ ≤ (ρ - 2 * (Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ))) / 2)
    (hsum : ∑ z : Bp S, Real.exp (-((ρ - 2 * (Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ))) /
      2 * dB S y z)) ≤ c)
    (ζ : Fine → ℝ) (hζ : BlockHolderCutoff S y β ζ Z₀ Zβ)
    (q : (WalkBridge.toScales S hM hR).Idx) (hq : q ∈ holderCutoffCubes hM hR y)
    (hq' : (toDomainsDirichlet S hM hR hD).InD q)
    (hLocal :
      let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq') hme heM
      let P := vectorCubeGreen hM hR hme heM hD hG U q
      2 * (T.L : ℝ) ≤ ((T.R * T.L ^ T.mM : ℕ) : ℝ) ∧
      ρ ≤ 7 / 8 * dsf1 T N ∧ ClippedVectorKernel T U P Bv Bg)
    (Yi : Finset (Bp S)) (hp : p ∈ Yi)
    (hBB : BB (aB S) (dB S) (HL (blkI S (ptsB hM hR q)) * Aop * HL (blkI S Yi) : Op)
      (nrmB1 S) (nrmB1 S) (ptsB hM hR q) Yi b (-2) ρ)
    (i : Fin 4) (J : Forms) (m : ℝ) (hm : 0 ≤ m) (hJ : ∀ i x, ‖J i x‖ ≤ m)
    (hSrc : ∀ i x, bc S.toDomSeq x ≠ p.1 → J i x = 0) :
    let a := SequenceAverages.a0 S
    let P := vectorCubeGreen hM hR hme heM hD hG U q
    let H : Op := HL (hWDir S hM hR hD q)
    holderNorm S.L (S.toDomSeq.sc y.1) U β
      (fun (_ : Unit) x => (ζ x : ℂ) • H (P (H (Aop (HL (blkI S Yi) J)))) i x) ≤
      vectorValueHolderFactorConstant S.L N C₁ ρ Bv Bg A Z₀ Zβ *
        (S.L : ℝ) ^ 2 * c * Real.exp (-(σ * dB S y p)) * (4 * a ^ 2 * b * m) := by
  classical
  let a := SequenceAverages.a0 S
  let P := vectorCubeGreen hM hR hme heM hD hG U q
  let h := hWDir S hM hR hD q
  let H : Op := HL h
  let I := ptsB hM hR q
  let Q : Op := H * P * H
  let W := (HL (blkI S I) * Aop * HL (blkI S Yi) : Op) J
  let s := a * aB S y
  let K := vectorValueHolderFactorConstant S.L N C₁ ρ Bv Bg A Z₀ Zβ
  let M := 4 * a ^ 2 * b * m
  have ha := SequenceAverages.a0_pos S
  have hs : 0 < s := mul_pos ha (aB_pos S y)
  have hA₀ := zero_le_one.trans hA
  have hM₀ : 0 ≤ M := by dsimp only [M]; positivity
  have hK : 0 ≤ K := by dsimp only [K, vectorValueHolderFactorConstant]; positivity
  have hJp : nrmB1 S J p ≤ 4 * m := by
    unfold nrmB1
    calc
      _ ≤ ∑ _ν : Fin 4, m := Finset.sum_le_sum fun ν _ => nrmB_le_of hm fun x _ => hJ ν x
      _ = _ := by simp [Finset.sum_const, nsmul_eq_mul]
  have hJz (z : Bp S) (hz : z ≠ p) : nrmB1 S J z = 0 := by
    unfold nrmB1
    refine Finset.sum_eq_zero fun ν _ => ?_
    apply le_antisymm _ (nrmB_nonneg _ _)
    refine nrmB_le_of le_rfl fun x hx => ?_
    rw [hSrc ν x (fun he => hz (Subtype.ext ((bc_of_mem_blk S.toDomSeq z.2 hx).symm.trans he))), norm_zero]
  have hW (i : Fin 4) (x : Fine) : ‖W i x‖ ≤
      (vectorBlockSpacing S x) ^ (-2 : ℤ) * (M * Real.exp (-(σ * S.dF (bc S.toDomSeq x) p.1))) := by
    let z : Bp S := ⟨bc S.toDomSeq x, bc_mem_detB S x⟩
    have hN : ‖W i x‖ ≤ nrmB1 S W z :=
      (norm_le_nrmB (W i) z (mem_blk_bc S x)).trans
        (Finset.single_le_sum (f := fun j => nrmB S (W j) z) (fun _ _ => nrmB_nonneg _ _) (Finset.mem_univ i))
    refine hN.trans ?_
    have hsx : vectorBlockSpacing S x = a * aB S z := by
      unfold vectorBlockSpacing aB
      change a * (S.L : ℝ) ^ S.toDomSeq.sc x = a * (S.L : ℝ) ^ S.toDomSeq.sc (bc S.toDomSeq x)
      rw [sc_bc]
    by_cases hz : z ∈ I
    · have h := (hBB J z).2 hz
      rw [Finset.sum_eq_single_of_mem p hp (fun z _ hz => by rw [hJz z hz, mul_zero])] at h
      have hExp : Real.exp (-(ρ * dB S z p)) ≤ Real.exp (-(σ * dB S z p)) :=
        Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right hσρ (dB_nonneg S z p)))
      calc
        _ ≤ b * aB S z ^ (-2 : ℤ) * (Real.exp (-(ρ * dB S z p)) * nrmB1 S J p) := h
        _ ≤ b * aB S z ^ (-2 : ℤ) * (Real.exp (-(σ * dB S z p)) * (4 * m)) := by
          have haZ := aB_pos S z
          have hn : 0 ≤ nrmB1 S J p := Finset.sum_nonneg fun _ _ => nrmB_nonneg _ _
          gcongr
        _ = _ := by
          rw [hsx, mul_zpow, zpow_neg a, zpow_ofNat]
          dsimp only [M, dB, z]
          have hCancel : (a ^ 2)⁻¹ * a ^ 2 = 1 := inv_mul_cancel₀ (pow_ne_zero _ ha.ne')
          calc
            _ = ((a ^ 2)⁻¹ * a ^ 2) * (b * aB S ⟨bc S.toDomSeq x, bc_mem_detB S x⟩ ^ (-2 : ℤ) *
                (Real.exp (-(σ * S.dF (bc S.toDomSeq x) p.1)) * (4 * m))) := by rw [hCancel, one_mul]
            _ = _ := by ring
    · rw [(hBB J z).1 hz]
      have := vectorBlockSpacing_pos S x
      positivity
  have hCut : Q W = H (P (H (Aop (HL (blkI S Yi) J)))) := by
    have he (f : Forms) : H (HL (blkI S I) f) = H f := by
      funext i x
      by_cases hx : h x = 0
      · change (h x : ℂ) • ((blkI S I x : ℂ) • f i x) = (h x : ℂ) • f i x
        simp only [hx, Complex.ofReal_zero, zero_smul]
      · have hm := dir_cutoff_block_mem hM hR hD hx
        have hh : blkI S I x = 1 := by unfold blkI; exact ite_eq_left hm
        change (h x : ℂ) • ((blkI S I x : ℂ) • f i x) = (h x : ℂ) • f i x
        rw [hh, Complex.ofReal_one, one_smul]
    change H (P (H (HL (blkI S I) (Aop (HL (blkI S Yi) J))))) =
      H (P (H (Aop (HL (blkI S Yi) J))))
    rw [he]
  let K₀ := K * s ^ 2
  have hK₀ : 0 ≤ K₀ := mul_nonneg hK (sq_nonneg _)
  have hRow (z : Bp S) (J : Forms) (m : ℝ) (hm : 0 ≤ m) (hJ : ∀ i x, ‖J i x‖ ≤ m)
      (hSrc : ∀ i x, bc S.toDomSeq x ≠ z.1 → J i x = 0) :
      holderNorm S.L (S.toDomSeq.sc y.1) U β (fun (_ : Unit) x => (ζ x : ℂ) • Q J i x) ≤
        K₀ * Real.exp (-(ρ * dB S y z)) * m :=
    vector_dirichlet_factor_value_holder_row hM hR hme heM hD hG U hM3
      hβ₀ hβ₁ hρ hC₁ hBv hBg hA hZ₀ hZβ hLip hLink y z hTrans ζ hζ q hq hq'
      hLocal i J m hm hJ hSrc
  have he := vector_weighted_holder_of_scaled_input U Q y p i ζ (-2) hσ hK₀
    (by simpa only [show (-2 : ℤ).natAbs = 2 by norm_num, Nat.cast_ofNat] using hRate)
    (by simpa only [show (-2 : ℤ).natAbs = 2 by norm_num, Nat.cast_ofNat] using hsum)
    hRow W hM₀ hW
  rw [hCut] at he
  refine he.trans_eq ?_
  change K₀ * (S.L : ℝ) ^ 2 * s ^ (-2 : ℤ) * c * Real.exp (-(σ * dB S y p)) * M = _
  have hCancel : s ^ 2 * s ^ (-2 : ℤ) = 1 := by
    rw [zpow_neg, zpow_ofNat, mul_inv_cancel₀ (pow_ne_zero 2 hs.ne')]
  calc
    _ = K * (S.L : ℝ) ^ 2 * (s ^ 2 * s ^ (-2 : ℤ)) * c *
        Real.exp (-(σ * dB S y p)) * M := by dsimp only [K₀]; ring
    _ = _ := by rw [hCancel, mul_one]

open SFBox SFBox.SeqDomBox CompressedInverse in
/-- The retained Lie projection is bounded in the cutoff Hölder norm
at positive block scales. -/
theorem vector_dirichlet_piF1_holder_positive (D : Set Fine) (hWide : WideDom S D)
    (hRM : 2 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (U : Config N (SequenceAverages.N0 S)) (hU : ∀ ν x, U ν x ∈ G.complexified)
    (y : Bp S) (hy : 1 ≤ S.toDomSeq.sc y.1) (i : Fin 4) (J : Forms) (ζ : Fine → ℝ)
    {β Z₀ Zβ : ℝ} (hζ : BlockHolderCutoff S y β ζ Z₀ Zβ) :
    holderNorm S.L (S.toDomSeq.sc y.1) U β
      (fun (_ : Unit) x => (ζ x : ℂ) • piF1 hG D J i x) ≤
      Real.sqrt N * holderNorm S.L (S.toDomSeq.sc y.1) U β
      (fun (_ : Unit) x => (ζ x : ℂ) • J i x) := by
  let f (x : Fine) := (ζ x : ℂ) • J i x
  have hf : (fun (_ : Unit) x => (ζ x : ℂ) • piF1 hG D J i x) =
      fun (_ : Unit) x => piProj hG (f x) := by
    funext _ x
    by_cases hx : ζ x = 0
    · rw [show f x = 0 by simp [f, hx], hx, Complex.ofReal_zero, zero_smul]
      simpa only [zero_smul] using (proj_smul hG (0 : ℂ) (J i x)).symm
    have hNear : Blocks.dinf x y.1 < S.L ^ S.toDomSeq.sc y.1 :=
      lt_of_not_ge fun he => hx (hζ.supported x he)
    have hNext := Blocks.dinf_triangle (x + unit _ i) x y.1
    have hd := SFBounds.dinf_add_unit' S x i
    have hxD := positive_scale_holder_sites_retained hWide hRM y hy (z := x) (by omega)
    have hNextD := positive_scale_holder_sites_retained hWide hRM y hy
      (z := x + unit _ i) (by omega)
    change (ζ x : ℂ) • (bondsOf D i).indicator (fun z => piProj hG (J i z)) x =
      piProj hG ((ζ x : ℂ) • J i x)
    rw [Set.indicator_of_mem (show x ∈ bondsOf D i from ⟨hxD, hNextD⟩), proj_smul]
  have hHol (γ : List (Bond (SequenceAverages.N0 S))) : U.hol γ ∈ G.complexified := by
    unfold Config.hol
    refine G.complexified.list_prod_mem fun g hg => ?_
    obtain ⟨⟨x, ν, d⟩, _, rfl⟩ := List.mem_map.mp hg
    cases d
    · exact G.complexified.inv_mem (hU ν (x - unit _ ν))
    · exact hU ν x
  have hf₀ := holderNorm_nonneg (L := S.L) (j := S.toDomSeq.sc y.1) (U := U) (β := β)
    (f := fun (_ : Unit) x => f x)
  rw [hf]
  refine (holderNorm_le_iff (mul_nonneg (Real.sqrt_nonneg _) hf₀)).2 ?_
  intro u x x' γ hne hd hγ
  have hTest := le_holderNorm (L := S.L) (j := S.toDomSeq.sc y.1) (U := U) (β := β)
    (f := fun (_ : Unit) x => f x) u hne hd hγ
  rw [← proj_Ad hG (hHol γ)]
  have hSub : piProj hG (Ad (U.hol γ) (f x') - f x) =
      piProj hG (Ad (U.hol γ) (f x')) - piProj hG (f x) := by
    have hNeg : piProj hG (-f x) = -piProj hG (f x) := by
      simpa only [neg_one_smul] using proj_smul hG (-1 : ℂ) (f x)
    simp only [sub_eq_add_neg, proj_add, hNeg]
  rw [← hSub]
  let w := ((Blocks.d1 x x' : ℝ) / (S.L : ℝ) ^ S.toDomSeq.sc y.1) ^ (-β)
  have hw : 0 ≤ w := by dsimp only [w]; positivity
  calc
    _ ≤ w * (Real.sqrt N * ‖Ad (U.hol γ) (f x') - f x‖) :=
      mul_le_mul_of_nonneg_left (WalkGSeries.norm_piProj_le hG _) hw
    _ = Real.sqrt N * (w * ‖Ad (U.hol γ) (f x') - f x‖) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hTest (Real.sqrt_nonneg _)

end WalkLocal
end CoreLean

