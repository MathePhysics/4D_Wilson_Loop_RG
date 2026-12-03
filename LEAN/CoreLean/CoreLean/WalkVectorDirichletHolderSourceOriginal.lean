import CoreLean.WalkVectorDirichletHolderSourceFactor

/-! Source Hölder rows on the original determining blocks. -/

namespace CoreLean
namespace WalkLocal

open Lattices SeqDom SFBounds SmallFieldBlocks SmallFieldDecay VecUnits Transports WalkBridge PartitionUnity
open scoped Matrix.Norms.L2Operator

variable {N : ℕ} [NeZero N] {S : SeqDom} {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Op" => Module.End ℂ Forms

/-- A uniform source Hölder row coefficient before the physical block
spacing, decay and source norm are inserted. -/
noncomputable def vectorSourceHolderFactorConstant (L N : ℕ)
    (C₁ ρ σ Bv Bg B A c Z₀ Zβ : ℝ) : ℝ :=
  let l : ℝ := L
  let e := Real.log L
  let k := 776 * max C₁ 3 * l + 3
  let V := 2 * Real.sqrt N * Bv * Real.exp (2 * ρ)
  let G := 2 * Real.sqrt N * Bg * Real.exp (2 * ρ)
  let M := V * l ^ 2 * Real.exp (2 * (e * (8 * l)) + ρ * (8 * l))
  let C := A * (G * (2 * l) * Real.exp (ρ * (l + 2))) * l * Real.exp (e * (8 * l) + ρ * (8 * l + 2))
  let H := (4 * Real.sqrt N * Bv * c * l) * Real.exp (3 * ρ + σ * (16 * l + 2) + Real.log L * (8 * l))
  let Z := Zβ + Z₀ * (k * l)
  B * (Z₀ + Z) + Z₀ * H + (Z₀ * C + A * Z * M) * (2 * (k * l) * c * Real.exp (σ * (8 * l + 2)))

variable (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R)
variable {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)
variable {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD)
variable (hG : G.LieInput)

set_option maxHeartbeats 6500000 in
-- The enlarged source and output blocks have the same scales in the local sequence.
/-- The source Hölder row of one actual retained cube, on the original
lattice. The source cutoff slope absorbs one power of the local output
spacing from the value estimate. -/
theorem vector_dirichlet_factor_signed_source_holder
    (U : Config N (SequenceAverages.N0 S)) (d : Bool) (hM3 : 3 ≤ S.mM)
    {β ρ σ C₁ Bv Bg B A c Z₀ Zβ : ℝ}
    (hβ₀ : 0 < β) (hβ₁ : β ≤ 1) (hρ : 0 ≤ ρ) (hσ : 0 ≤ σ) (hσρ : σ ≤ ρ / 2)
    (hC₁ : 0 ≤ C₁) (hBv : 0 ≤ Bv) (hBg : 0 ≤ Bg) (hB : 0 ≤ B) (hc : 0 ≤ c)
    (hA : 1 ≤ A) (hZ₀ : 0 ≤ Z₀) (hZβ : 0 ≤ Zβ)
    (hLip : ∀ x z, |prof x - prof z| ≤ C₁ * |x - z|)
    (hAd : ∀ ν x Z, ‖Ad (U ν x) Z‖ ≤ 2 * ‖Z‖ ∧ ‖Ad (U ν x)⁻¹ Z‖ ≤ 2 * ‖Z‖)
    (y p : Bp S) (hy : 1 ≤ S.toDomSeq.sc y.1) (hTrans : VectorBlockTransports S U y A)
    (ζ : Fine → ℝ) (hζ : BlockHolderCutoff S y β ζ Z₀ Zβ)
    (q : (WalkBridge.toScales S hM hR).Idx) (hq : q ∈ holderCutoffCubes hM hR y)
    (hLocal : ∀ hq' : (toDomainsDirichlet S hM hR hD).InD q,
      let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq') hme heM
      let P := vectorCubeGreen hM hR hme heM hD hG U q
      2 * (T.L : ℝ) ≤ ((T.R * T.L ^ T.mM : ℕ) : ℝ) ∧
      ρ ≤ 7 / 8 * dsf1 T N ∧ ClippedVectorKernel T U P Bv Bg ∧ ClippedVectorSignedSourceHolderKernel T U P d β σ B ∧
      (∀ y : Bp T, ∑ z : Bp T, Real.exp (-(ρ / 2 * dB T y z)) ≤ c))
    (i ν : Fin 4) (J : Forms) (m : ℝ) (hm : 0 ≤ m) (hJ : ∀ i x, ‖J i x‖ ≤ m)
    (hSrc : ∀ i x, aB S p ≤ (Blocks.dinf x p.1 : ℝ) → J i x = 0) :
    let a := SequenceAverages.a0 S
    let P := vectorCubeGreen hM hR hme heM hD hG U q
    let H : Op := HL (hWDir S hM hR hD q)
    holderNorm S.L (S.toDomSeq.sc y.1) U β
      (fun (_ : Unit) x => (ζ x : ℂ) • H (P (H (vectorSignedDiff d (a : ℂ) U ν J))) i x) ≤
        vectorSourceHolderFactorConstant S.L N C₁ ρ σ Bv Bg B A c Z₀ Zβ *
          (a * aB S y) * Real.exp (-(σ * dB S y p)) * m := by
  classical
  let a := SequenceAverages.a0 S
  let P := vectorCubeGreen hM hR hme heM hD hG U q
  let h := hWDir S hM hR hD q
  let s := a * aB S y
  let E := Real.exp (-(σ * dB S y p))
  let L := (S.L : ℝ)
  let B₀ := vectorSourceHolderFactorConstant S.L N C₁ ρ σ Bv Bg B A c Z₀ Zβ
  have ha := SequenceAverages.a0_pos S
  have hL : 1 ≤ L := by dsimp only [L]; exact_mod_cast S.Lpos
  have hL₀ : 0 ≤ L := zero_le_one.trans hL
  have hs : 0 ≤ s := mul_nonneg ha.le (aB_pos S y).le
  have hA₀ := zero_le_one.trans hA
  have hB₀ : 0 ≤ B₀ := by dsimp only [B₀, vectorSourceHolderFactorConstant]; positivity
  have hz (h0 : HL h (vectorSignedDiff d (a : ℂ) U ν J) = 0) :
      holderNorm S.L (S.toDomSeq.sc y.1) U β
        (fun (_ : Unit) x => (ζ x : ℂ) • HL h (P (HL h (vectorSignedDiff d (a : ℂ) U ν J))) i x) ≤
        B₀ * s * E * m := by
    rw [h0, map_zero, map_zero]
    refine (holderNorm_le_iff (by dsimp only [E]; positivity)).2 ?_
    intro _ x x' γ hne hd hγ
    simp [Ad]
    dsimp only [E]
    positivity
  by_cases hq' : (toDomainsDirichlet S hM hR hD).InD q
  swap
  · apply hz
    funext i x
    simp [h, hWDir, Domains.hpu, hq', HL_apply, hmul]
  by_cases hp : p.1 ∈ ptsQt hM hR (q := q)
  swap
  · apply hz
    funext i x
    by_cases hx : h x = 0
    · simp [HL_apply, hmul, hx]
    · have he (z : Fine) (hd : Blocks.dinf x z ≤ 1) : aB S p ≤ (Blocks.dinf z p.1 : ℝ) := by
        by_contra hn
        exact hp (Finset.mem_filter.mpr ⟨p.2, z, lt_of_not_ge hn, x, hd, dir_cutoff_ne_zero hM hR hD hx⟩)
      have hSelf : Blocks.dinf x x ≤ 1 := by rw [dinf_self'' S]; omega
      have hJ₀ := hSrc i x (he x hSelf)
      have hd := dinf_sh_le d ν x
      rw [Blocks.dinf_comm] at hd
      have hJ₁ := hSrc i (x + sh d ν) (he _ hd)
      change (h x : ℂ) • vectorSignedDiff d (a : ℂ) U ν J i x = 0
      rw [vectorSignedDiff_apply]
      cases d
      · simp only [sh, Bool.false_eq_true, ite_false, ← sub_eq_add_neg] at hJ₁
        simp [signedDiff, Dbw, hJ₀, hJ₁, Ad]
      · simp only [sh, ite_true] at hJ₁
        simp [signedDiff, Dfw, hJ₀, hJ₁, Ad]
  let hqt := inD_of_inDdir S hM hR hD hq'
  let T := cubeT hM hR hqt hme heM
  have hTL : T.L = S.L := rfl
  have hyQ : y.1 ∈ ptsQt hM hR (q := q) := (Finset.mem_filter.mp hq).2
  obtain ⟨hyDet, hySc⟩ := ptsQt_T hM hR hqt hme heM hM3 hyQ
  obtain ⟨hpDet, hpSc⟩ := ptsQt_T hM hR hqt hme heM hM3 hp
  let yT : Bp T := ⟨y.1, hyDet⟩
  let pT : Bp T := ⟨p.1, hpDet⟩
  have hay : aB T yT = aB S y := by
    change (S.L : ℝ) ^ T.toDomSeq.sc y.1 = (S.L : ℝ) ^ S.toDomSeq.sc y.1
    rw [hySc]
  have hap : aB T pT = aB S p := by
    change (S.L : ℝ) ^ T.toDomSeq.sc p.1 = (S.L : ℝ) ^ S.toDomSeq.sc p.1
    rw [hpSc]
  have hyPos : 1 ≤ T.toDomSeq.sc yT.1 := by change 1 ≤ T.toDomSeq.sc y.1; rwa [hySc]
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
  have hTS (i : Fin 4) (x : Fine) (hx : aB T pT ≤ (Blocks.dinf x pT.1 : ℝ)) : J i x = 0 := by
    apply hSrc
    rwa [← hap]
  obtain ⟨hRMT, hρT, hKT, hKHT, hSum⟩ := hLocal hq'
  have hSlope (x : Fine) (ν : Fin 4) : |h (x + sh d ν) - h x| ≤ t * a :=
    dir_cutoff_signed_first hM hR hD hC₁ hLip q x d ν
  have hLocalBound := clipped_vector_signed_source_cutoff_holder (S := T) U P d hRMT
    hβ₀ hβ₁ hρ hσ hσρ hρT hBv hBg hc hA hZ₀ hzβ ht hKT hKHT hSum hAd
    yT pT hyPos hTT ζ h hCut hh hSlope i ν J hm hJ hTS
  let ε := Real.log S.L / ((T.R * T.L ^ T.mM : ℕ) : ℝ)
  let V := 2 * Real.sqrt N * Bv * Real.exp (2 * ρ)
  let G := 2 * Real.sqrt N * Bg * Real.exp (2 * ρ)
  let Mil := fun ε : ℝ => V * L ^ 2 * Real.exp (2 * (ε * (8 * L)) + ρ * (8 * L))
  let Cil := fun ε : ℝ => A * (G * (2 * L) * Real.exp (ρ * (L + 2))) * L *
    Real.exp (ε * (8 * L) + ρ * (8 * L + 2))
  let H := (4 * Real.sqrt N * Bv * c * L) * Real.exp (3 * ρ + σ * (16 * L + 2) + Real.log S.L * (8 * L))
  let Eₜ := Real.exp (-(σ * T.dF yT.1 pT.1))
  rw [show T.toDomSeq.sc yT.1 = S.toDomSeq.sc y.1 from hySc, hay, hTL] at hLocalBound
  change holderNorm S.L (S.toDomSeq.sc y.1) U β
      (fun (_ : Unit) x => (ζ x : ℂ) • HL h (P (HL h (vectorSignedDiff d (a : ℂ) U ν J))) i x) ≤
      (B * (Z₀ + zβ) + Z₀ * H + (Z₀ * Cil ε + A * zβ * Mil ε) *
        (2 * t * s * c * Real.exp (σ * (8 * L + 2)))) * s * Eₜ * m at hLocalBound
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
    apply mul_le_mul_of_nonneg_left _ hσ
    exact dF_cube_ge hM hR hme heM hqt (r := 0) (by norm_num) y.1 p.1
  have hM : Mil ε ≤ Mil (Real.log S.L) := by dsimp only [Mil]; gcongr
  have hC : Cil ε ≤ Cil (Real.log S.L) := by dsimp only [Cil]; gcongr
  have hEn : 0 ≤ E := Real.exp_nonneg _
  have hEt : 0 ≤ Eₜ := Real.exp_nonneg _
  have hMl (e : ℝ) : 0 ≤ Mil e := by dsimp only [Mil, V]; positivity
  have hCl (e : ℝ) : 0 ≤ Cil e := by dsimp only [Cil, G]; positivity
  have hH : 0 ≤ H := by dsimp only [H]; positivity
  calc
    _ ≤ (B * (Z₀ + (Zβ + Z₀ * (k * L))) + Z₀ * H +
        (Z₀ * Cil (Real.log S.L) + A * (Zβ + Z₀ * (k * L)) * Mil (Real.log S.L)) *
          (2 * (k * L) * c * Real.exp (σ * (8 * L + 2)))) * s * E * m := by
      have hh : 2 * t * s ≤ 2 * (k * L) := by linarith only [hSize]
      gcongr
    _ = _ := rfl


set_option maxHeartbeats 4200000 in
-- The outer cutoff restricts the sum to the cubes meeting the enlarged output block.
/-- The first retained vector Green approximation with a signed source
difference in the cutoff Hölder norm. -/
theorem vector_dirichlet_first_approx_signed_source_holder
    (U : Config N (SequenceAverages.N0 S)) (d : Bool) (hM3 : 3 ≤ S.mM)
    {β ρ σ C₁ Bv Bg B A c Z₀ Zβ : ℝ}
    (hβ₀ : 0 < β) (hβ₁ : β ≤ 1) (hρ : 0 ≤ ρ) (hσ : 0 ≤ σ) (hσρ : σ ≤ ρ / 2)
    (hC₁ : 0 ≤ C₁) (hBv : 0 ≤ Bv) (hBg : 0 ≤ Bg) (hB : 0 ≤ B) (hc : 0 ≤ c)
    (hA : 1 ≤ A) (hZ₀ : 0 ≤ Z₀) (hZβ : 0 ≤ Zβ)
    (hLip : ∀ x z, |prof x - prof z| ≤ C₁ * |x - z|)
    (hAd : ∀ ν x Z, ‖Ad (U ν x) Z‖ ≤ 2 * ‖Z‖ ∧ ‖Ad (U ν x)⁻¹ Z‖ ≤ 2 * ‖Z‖)
    (y p : Bp S) (hy : 1 ≤ S.toDomSeq.sc y.1) (hTrans : VectorBlockTransports S U y A)
    (ζ : Fine → ℝ) (hζ : BlockHolderCutoff S y β ζ Z₀ Zβ)
    (hLocal : ∀ q (hq' : (toDomainsDirichlet S hM hR hD).InD q),
      let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq') hme heM
      let P := vectorCubeGreen hM hR hme heM hD hG U q
      2 * (T.L : ℝ) ≤ ((T.R * T.L ^ T.mM : ℕ) : ℝ) ∧
      ρ ≤ 7 / 8 * dsf1 T N ∧ ClippedVectorKernel T U P Bv Bg ∧ ClippedVectorSignedSourceHolderKernel T U P d β σ B ∧
      (∀ y : Bp T, ∑ z : Bp T, Real.exp (-(ρ / 2 * dB T y z)) ≤ c))
    (i ν : Fin 4) (J : Forms) (m : ℝ) (hm : 0 ≤ m) (hJ : ∀ i x, ‖J i x‖ ≤ m)
    (hSrc : ∀ i x, aB S p ≤ (Blocks.dinf x p.1 : ℝ) → J i x = 0) :
    let a := SequenceAverages.a0 S
    let F := vectorCubeGreen hM hR hme heM hD hG U
    let H : (WalkBridge.toScales S hM hR).Idx → Op := fun q => HL (hWDir S hM hR hD q)
    holderNorm S.L (S.toDomSeq.sc y.1) U β
      (fun (_ : Unit) x => (ζ x : ℂ) • WalkIdentities.G0 H F (vectorSignedDiff d (a : ℂ) U ν J) i x) ≤
        48 * vectorSourceHolderFactorConstant S.L N C₁ ρ σ Bv Bg B A c Z₀ Zβ *
          (a * aB S y) * Real.exp (-(σ * dB S y p)) * m := by
  classical
  let a := SequenceAverages.a0 S
  let F := vectorCubeGreen hM hR hme heM hD hG U
  let H : (WalkBridge.toScales S hM hR).Idx → Op := fun q => HL (hWDir S hM hR hD q)
  let B₀ := vectorSourceHolderFactorConstant S.L N C₁ ρ σ Bv Bg B A c Z₀ Zβ
  let D := vectorSignedDiff d (a : ℂ) U ν
  let I := holderCutoffCubes hM hR y
  let E (q : (WalkBridge.toScales S hM hR).Idx) (x : Fine) :=
    (ζ x : ℂ) • (H q * F q * H q) (D J) i x
  have ha := SequenceAverages.a0_pos S
  have haY := aB_pos S y
  have hA₀ := zero_le_one.trans hA
  have hB₀ : 0 ≤ B₀ := by dsimp only [B₀, vectorSourceHolderFactorConstant]; positivity
  have hZero (q : (WalkBridge.toScales S hM hR).Idx) (hq : q ∉ I) (x : Fine) : E q x = 0 := by
    by_cases hx : ζ x = 0
    · simp [E, hx]
    have hNear : (Blocks.dinf x y.1 : ℝ) < (S.L : ℝ) ^ S.toDomSeq.sc y.1 := by
      have hh : Blocks.dinf x y.1 < S.L ^ S.toDomSeq.sc y.1 :=
        lt_of_not_ge (fun h => hx (hζ.supported x h))
      exact_mod_cast hh
    let h := hWDir S hM hR hD q
    have hz : h x = 0 := by
      by_contra hn
      apply hq
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_filter.mpr
        ⟨y.2, x, hNear, x, by rw [dinf_self'' S]; omega, dir_cutoff_ne_zero hM hR hD hn⟩⟩
    change (ζ x : ℂ) • HL h (F q (HL h (D J))) i x = 0
    simp [HL_apply, hmul, hz]
  have hSum : (fun (_ : Unit) x => (ζ x : ℂ) • WalkIdentities.G0 H F (D J) i x) =
      fun (_ : Unit) x => ∑ q ∈ I, E q x := by
    funext _ x
    rw [WalkIdentities.G0, LinearMap.sum_apply, Finset.sum_apply, Finset.sum_apply, Finset.smul_sum]
    exact (Finset.sum_subset (Finset.subset_univ I) (fun q _ hq => hZero q hq x)).symm
  change holderNorm S.L (S.toDomSeq.sc y.1) U β
    (fun (_ : Unit) x => (ζ x : ℂ) • WalkIdentities.G0 H F (D J) i x) ≤ _
  rw [hSum]
  refine (holderNorm_sum_le S I E).trans ?_
  have hTerm : ∀ q ∈ I,
      holderNorm S.L (S.toDomSeq.sc y.1) U β (fun (_ : Unit) x => E q x) ≤
        B₀ * (a * aB S y) * Real.exp (-(σ * dB S y p)) * m := by
    intro q hq
    exact vector_dirichlet_factor_signed_source_holder hM hR hme heM hD hG U d hM3
      hβ₀ hβ₁ hρ hσ hσρ hC₁ hBv hBg hB hc hA hZ₀ hZβ hLip hAd
      y p hy hTrans ζ hζ q hq (hLocal q) i ν J m hm hJ hSrc
  refine (Finset.sum_le_sum hTerm).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  have hc₀ : (I.card : ℝ) ≤ 48 := by exact_mod_cast card_holderCutoffCubes_le hM hR hM3 y
  exact (mul_le_mul_of_nonneg_right hc₀ (by positivity)).trans_eq (by ring)

end WalkLocal
end CoreLean

