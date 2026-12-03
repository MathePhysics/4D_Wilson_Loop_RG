import CoreLean.WalkVectorDirichletHolderSum

/-! Uniform forward-gradient Hölder rows on original determining blocks. -/

namespace CoreLean
namespace WalkLocal

open Lattices SeqDom SFBounds SmallFieldBlocks SmallFieldDecay VecUnits Transports WalkBridge PartitionUnity
open scoped Matrix.Norms.L2Operator

variable {N : ℕ} [NeZero N] {S : SeqDom} {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Op" => Module.End ℂ Forms
local notation "block(" y ")" => Blk S.toDomSeq (S.toDomSeq.sc y) y

/-- A bound for the signed-gradient cutoff factor, with the physical
output spacing, exponential decay and source norm omitted. -/
noncomputable def vectorSignedGradientHolderFactorConstant (d : Bool) (L N : ℕ)
    (C₁ C₂ ρ Bv Bg B A Z₀ Zβ : ℝ) : ℝ :=
  let l : ℝ := L
  let e := Real.log L
  let k := 776 * max C₁ 3 * l + 3
  let j := (1000 * C₂ + 6000000 * max C₁ 3 ^ 2) * l ^ 2
  let V := 2 * Real.sqrt N * Bv * Real.exp (2 * ρ)
  let G := 2 * Real.sqrt N * Bg * Real.exp (2 * ρ)
  let M := V * l ^ 2 * Real.exp (2 * (e * (8 * l)) + ρ * (8 * l))
  let H := (G * signedHolderGradientShift L ρ d) * l * Real.exp (e * (8 * l) + ρ * (8 * l))
  let C := A * (G * (2 * l) * Real.exp (ρ * (l + 2))) * l * Real.exp (e * (8 * l) + ρ * (8 * l + 2))
  B * (Z₀ + (Zβ + Z₀ * (k * l))) + Z₀ * H + (Z₀ * (k * l)) * C +
    A * (Zβ * (k * l) + Z₀ * (j * l ^ 2)) * M

/-- The coefficient for a forward output gradient. -/
noncomputable abbrev vectorGradientHolderFactorConstant (L N : ℕ)
    (C₁ C₂ ρ Bv Bg B A Z₀ Zβ : ℝ) : ℝ :=
  vectorSignedGradientHolderFactorConstant true L N C₁ C₂ ρ Bv Bg B A Z₀ Zβ

variable (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R)
variable {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)
variable {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD)
variable (hG : G.LieInput)

set_option maxHeartbeats 5600000 in
-- Transfer both cutoff tests to the local sequence of the active cube.
/-- A local signed-gradient Hölder row for the actual cutoff factor, with
a coefficient independent of the cube and the block scales. -/
theorem vector_dirichlet_factor_signed_holder
    (U : Config N (SequenceAverages.N0 S)) (d : Bool)
    (hM3 : 3 ≤ S.mM) (hW : WideDom S (S.ef ⁻¹' ΩD))
    (hRM : 2 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    {β ρ C₁ C₂ Bv Bg B A Z₀ Zβ : ℝ}
    (hβ₀ : 0 < β) (hβ₁ : β ≤ 1) (hρ : 0 ≤ ρ)
    (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hBv : 0 ≤ Bv) (hBg : 0 ≤ Bg) (hB : 0 ≤ B)
    (hA : 1 ≤ A) (hZ₀ : 0 ≤ Z₀) (hZβ : 0 ≤ Zβ)
    (hLip : ∀ x z, |prof x - prof z| ≤ C₁ * |x - z|)
    (hDiff : ∀ x a b, |prof (x + a + b) - prof (x + a) - prof (x + b) + prof x| ≤ C₂ * (|a| * |b|))
    (hLink : ∀ ν x Z, ‖Ad (U ν x)⁻¹ Z‖ ≤ 2 * ‖Z‖)
    (y p : Bp S) (hy : 1 ≤ S.toDomSeq.sc y.1) (hTrans : VectorBlockTransports S U y A)
    (ζ : Fine → ℝ) (hζ : BlockHolderCutoff S y β ζ Z₀ Zβ)
    (q : (WalkBridge.toScales S hM hR).Idx) (hq : q ∈ holderCutoffCubes hM hR y)
    (hLocal : ∀ hq' : (toDomainsDirichlet S hM hR hD).InD q,
      let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq') hme heM
      let P := vectorCubeGreen hM hR hme heM hD hG U q
      2 * (T.L : ℝ) ≤ ((T.R * T.L ^ T.mM : ℕ) : ℝ) ∧
      ρ ≤ 7 / 8 * dsf1 T N ∧ ClippedVectorKernel T U P Bv Bg ∧ ClippedVectorSignedGradientHolderKernel T U P d β ρ B)
    (i ν : Fin 4) (J : Forms) (m : ℝ) (hm : 0 ≤ m) (hJ : ∀ i x, ‖J i x‖ ≤ m)
    (hSrc : ∀ i x, bc S.toDomSeq x ≠ p.1 → J i x = 0) :
    let a := SequenceAverages.a0 S
    let P := vectorCubeGreen hM hR hme heM hD hG U q
    let H : Op := HL (hWDir S hM hR hD q)
    holderNorm S.L (S.toDomSeq.sc y.1) U β
      (fun (_ : Unit) x => (ζ x : ℂ) • vectorSignedDiff d (a : ℂ) U ν (H (P (H J))) i x) ≤
      vectorSignedGradientHolderFactorConstant d S.L N C₁ C₂ ρ Bv Bg B A Z₀ Zβ *
        (a * aB S y) * Real.exp (-(ρ * dB S y p)) * m := by
  classical
  let a := SequenceAverages.a0 S
  let P := vectorCubeGreen hM hR hme heM hD hG U q
  let h := hWDir S hM hR hD q
  let s := a * aB S y
  let E := Real.exp (-(ρ * dB S y p))
  let L := (S.L : ℝ)
  let B₀ := vectorSignedGradientHolderFactorConstant d S.L N C₁ C₂ ρ Bv Bg B A Z₀ Zβ
  have ha := SequenceAverages.a0_pos S
  have hL : 1 ≤ L := by dsimp only [L]; exact_mod_cast S.Lpos
  have hL₀ : 0 ≤ L := zero_le_one.trans hL
  have hs : 0 ≤ s := mul_nonneg ha.le (aB_pos S y).le
  have hA₀ := zero_le_one.trans hA
  have hΓ := signedHolderGradientShift_nonneg S.L ρ d
  have hB₀ : 0 ≤ B₀ := by dsimp only [B₀, vectorSignedGradientHolderFactorConstant]; positivity
  have hz (h0 : HL h J = 0) :
      holderNorm S.L (S.toDomSeq.sc y.1) U β
        (fun (_ : Unit) x => (ζ x : ℂ) • vectorSignedDiff d (a : ℂ) U ν (HL h (P (HL h J))) i x) ≤ B₀ * s * E * m := by
    rw [h0, map_zero, map_zero, map_zero]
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
  by_cases hp : p ∈ ptsB hM hR q
  swap
  · apply hz
    funext i x
    by_cases hx : h x = 0
    · simp [HL_apply, hmul, hx]
    · have he : bc S.toDomSeq x ≠ p.1 := by
        intro he
        exact hp ((Subtype.ext he : (⟨bc S.toDomSeq x, bc_mem_detB S x⟩ : Bp S) = p) ▸
          dir_cutoff_block_mem hM hR hD hx)
      simp [HL_apply, hmul, hSrc i x he]
  let hqt := inD_of_inDdir S hM hR hD hq'
  let T := cubeT hM hR hqt hme heM
  have hTL : T.L = S.L := rfl
  have hyQ : y.1 ∈ ptsQt hM hR (q := q) := (Finset.mem_filter.mp hq).2
  obtain ⟨hyDet, hySc⟩ := ptsQt_T hM hR hqt hme heM hM3 hyQ
  let yT : Bp T := ⟨y.1, hyDet⟩
  obtain ⟨pT, hpT, _, hPT⟩ := stencil_block_copy hM hR hme heM hD hM3 q hq' p ((mem_ptsB hM hR).mp hp)
  have hay : aB T yT = aB S y := by
    change (S.L : ℝ) ^ T.toDomSeq.sc y.1 = (S.L : ℝ) ^ S.toDomSeq.sc y.1
    rw [hySc]
  have hyPos : 1 ≤ T.toDomSeq.sc yT.1 := by change 1 ≤ T.toDomSeq.sc y.1; rwa [hySc]
  let r := sM S q.1
  let k := 776 * max C₁ 3 * L + 3
  let j := (1000 * C₂ + 6000000 * max C₁ 3 ^ 2) * L ^ 2
  let m₁ := k / r
  let m₂ := (j * a ^ 2 / r ^ 2) / a
  have hr : 0 < r := sM_pos (S := S) q.1
  have hk : 0 ≤ k := by dsimp only [k]; positivity
  have hj : 0 ≤ j := by dsimp only [j]; positivity
  have hm₁ : 0 ≤ m₁ := div_nonneg hk hr.le
  have hm₂ : 0 ≤ m₂ := by dsimp only [m₂]; positivity
  let w₁ (x : Fine) := ζ x * h (x + sh d ν)
  let w₂ (x : Fine) := ζ x * (h (x + sh d ν) - h x) / a
  let Zβ₁ := Zβ + Z₀ * (m₁ * a) * aB S y
  let Z₂ := Z₀ * m₁
  let Zβ₂ := Zβ * m₁ + Z₀ * m₂ * aB S y
  obtain ⟨h₁, h₂⟩ := dirichlet_gradient_holder_cutoffs hM hR hD hW hRM q y hy d ν
    hC₁ hC₂ hLip hDiff hβ₀ hβ₁ hZ₀ hZβ ζ hζ
  have hCut (w : Fine → ℝ) (X Y : ℝ) (hw : BlockHolderCutoff S y β w X Y) :
      BlockHolderCutoff T yT β w X Y := by
    refine ⟨?_, hw.norm_le, ?_⟩
    · intro x hx
      apply hw.supported
      change S.L ^ T.toDomSeq.sc y.1 ≤ Blocks.dinf x y.1 at hx
      rwa [hySc] at hx
    · intro x x' hd
      rw [hay]
      apply hw.modulus
      change Blocks.d1 x x' ≤ S.L ^ T.toDomSeq.sc y.1 at hd
      rwa [hySc] at hd
  have hTT : VectorBlockTransports T U yT A := by
    intro x γ hx hh hn Z
    change (Blocks.dinf x y.1 < S.L ^ T.toDomSeq.sc y.1 ∨
      Blocks.dinf (pend x γ) y.1 < S.L ^ T.toDomSeq.sc y.1) at hx
    change γ.length ≤ S.L ^ T.toDomSeq.sc y.1 at hn
    rw [hySc] at hx hn
    exact hTrans x γ hx hh hn Z
  have hSupp (i : Fin 4) (x : Fine)
      (hx : x ∉ Blk T.toDomSeq (T.toDomSeq.sc pT.1) pT.1) : (HL h J) i x = 0 := by
    have he : x ∉ block(p.1) := fun he => hx (hPT x he)
    have hJ₀ := hSrc i x (fun hh => he (by have hMem := mem_blk_bc S x; rwa [hh] at hMem))
    simp [HL_apply, hmul, hJ₀]
  have hNorm (i : Fin 4) (x : Fine) : ‖(HL h J) i x‖ ≤ m := by
    have hh := (toDomainsDirichlet S hM hR hD).pu_mem q (WalkBridge.lift S x)
    change 0 ≤ h x ∧ h x ≤ 1 at hh
    change ‖(h x : ℂ) • J i x‖ ≤ _
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hh.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) hh.2).trans (hJ i x)
  obtain ⟨hRMT, hρT, hKT, hKHT⟩ := hLocal hq'
  have hZβ₁ : 0 ≤ Zβ₁ := by dsimp only [Zβ₁]; have := aB_pos S y; positivity
  have hZ₂ : 0 ≤ Z₂ := mul_nonneg hZ₀ hm₁
  have hZβ₂ : 0 ≤ Zβ₂ := by dsimp only [Zβ₂]; have := aB_pos S y; positivity
  have hLocalBound := clipped_vector_signed_cutoff_holder (S := T) U P d hRMT hβ₀ hβ₁ hρ hρT
    hBv hBg hA hKT hKHT hLink yT pT hyPos hTT i ν (HL h J) hm hNorm hSupp
    h ζ hZ₀ hZβ₁ hZ₂ hZβ₂ (hCut w₁ _ _ h₁) (hCut w₂ _ _ h₂)
  let ε := Real.log S.L / ((T.R * T.L ^ T.mM : ℕ) : ℝ)
  let V := 2 * Real.sqrt N * Bv * Real.exp (2 * ρ)
  let G := 2 * Real.sqrt N * Bg * Real.exp (2 * ρ)
  let Mil := fun ε : ℝ => V * L ^ 2 * Real.exp (2 * (ε * (8 * L)) + ρ * (8 * L))
  let Hil := fun ε : ℝ => (G * signedHolderGradientShift S.L ρ d) * L * Real.exp (ε * (8 * L) + ρ * (8 * L))
  let Cil := fun ε : ℝ => A * (G * (2 * L) * Real.exp (ρ * (L + 2))) * L *
    Real.exp (ε * (8 * L) + ρ * (8 * L + 2))
  let Eₜ := Real.exp (-(ρ * T.dF yT.1 pT.1))
  rw [show T.toDomSeq.sc yT.1 = S.toDomSeq.sc y.1 from hySc, hay, hTL] at hLocalBound
  change holderNorm S.L (S.toDomSeq.sc y.1) U β
      (fun (_ : Unit) x => (ζ x : ℂ) • vectorSignedDiff d (a : ℂ) U ν (HL h (P (HL h J))) i x) ≤
    ((B * (Z₀ + Zβ₁) + Z₀ * Hil ε) * s + (Z₂ * Cil ε + A * Zβ₂ * Mil ε) * s ^ 2) *
      Eₜ * m at hLocalBound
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
  have hR₀ : 0 ≤ s / r := div_nonneg hs hr.le
  have hSize₁ : m₁ * s ≤ k * L := by
    calc m₁ * s = k * (s / r) := by dsimp only [m₁]; ring
         _ ≤ _ := mul_le_mul_of_nonneg_left hRatio hk
  have hSize₂ : m₂ * aB S y * s ≤ j * L ^ 2 := by
    calc
      _ = j * (s / r) ^ 2 := by
        dsimp only [m₂, s]
        rw [div_pow]
        field_simp [ha.ne', hr.ne'] <;> ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hR₀ hRatio 2) hj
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
  have hHolderSlope : Zβ₁ ≤ Zβ + Z₀ * (k * L) := by
    dsimp only [Zβ₁]
    linarith only [mul_le_mul_of_nonneg_left hSize₁ hZ₀]
  have hHolderValue₀ : Z₂ * s ≤ Z₀ * (k * L) := by
    dsimp only [Z₂]
    linarith only [mul_le_mul_of_nonneg_left hSize₁ hZ₀]
  have hHolderValueβ : Zβ₂ * s ≤ Zβ * (k * L) + Z₀ * (j * L ^ 2) := by
    dsimp only [Zβ₂]
    linarith only [mul_le_mul_of_nonneg_left hSize₁ hZβ, mul_le_mul_of_nonneg_left hSize₂ hZ₀]
  have hH : Hil ε ≤ Hil (Real.log S.L) := by dsimp only [Hil]; gcongr
  have hM : Mil ε ≤ Mil (Real.log S.L) := by dsimp only [Mil]; gcongr
  have hC : Cil ε ≤ Cil (Real.log S.L) := by dsimp only [Cil]; gcongr
  have hEn : 0 ≤ E := Real.exp_nonneg _
  have hEt : 0 ≤ Eₜ := Real.exp_nonneg _
  have hMl (e : ℝ) : 0 ≤ Mil e := by dsimp only [Mil, V]; positivity
  have hHl (e : ℝ) : 0 ≤ Hil e := by dsimp only [Hil, G]; positivity
  have hCl (e : ℝ) : 0 ≤ Cil e := by dsimp only [Cil, G]; positivity
  calc
    _ = ((B * (Z₀ + Zβ₁) + Z₀ * Hil ε) + (Z₂ * s) * Cil ε +
        A * (Zβ₂ * s) * Mil ε) * s * Eₜ * m := by ring
    _ ≤ ((B * (Z₀ + (Zβ + Z₀ * (k * L))) + Z₀ * Hil (Real.log S.L)) +
        (Z₀ * (k * L)) * Cil (Real.log S.L) +
        A * (Zβ * (k * L) + Z₀ * (j * L ^ 2)) * Mil (Real.log S.L)) * s * E * m := by
      gcongr
    _ = _ := rfl


set_option maxHeartbeats 5600000 in
-- Transfer both cutoff tests to the local sequence of the active cube.
/-- A local forward-gradient Hölder row for the actual cutoff factor, with
a coefficient independent of the cube and the block scales. -/
theorem vector_dirichlet_factor_forward_holder
    (U : Config N (SequenceAverages.N0 S))
    (hM3 : 3 ≤ S.mM) (hW : WideDom S (S.ef ⁻¹' ΩD))
    (hRM : 2 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    {β ρ C₁ C₂ Bv Bg B A Z₀ Zβ : ℝ}
    (hβ₀ : 0 < β) (hβ₁ : β ≤ 1) (hρ : 0 ≤ ρ)
    (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hBv : 0 ≤ Bv) (hBg : 0 ≤ Bg) (hB : 0 ≤ B)
    (hA : 1 ≤ A) (hZ₀ : 0 ≤ Z₀) (hZβ : 0 ≤ Zβ)
    (hLip : ∀ x z, |prof x - prof z| ≤ C₁ * |x - z|)
    (hDiff : ∀ x a b, |prof (x + a + b) - prof (x + a) - prof (x + b) + prof x| ≤ C₂ * (|a| * |b|))
    (hLink : ∀ ν x Z, ‖Ad (U ν x)⁻¹ Z‖ ≤ 2 * ‖Z‖)
    (y p : Bp S) (hy : 1 ≤ S.toDomSeq.sc y.1) (hTrans : VectorBlockTransports S U y A)
    (ζ : Fine → ℝ) (hζ : BlockHolderCutoff S y β ζ Z₀ Zβ)
    (q : (WalkBridge.toScales S hM hR).Idx) (hq : q ∈ holderCutoffCubes hM hR y)
    (hLocal : ∀ hq' : (toDomainsDirichlet S hM hR hD).InD q,
      let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq') hme heM
      let P := vectorCubeGreen hM hR hme heM hD hG U q
      2 * (T.L : ℝ) ≤ ((T.R * T.L ^ T.mM : ℕ) : ℝ) ∧
      ρ ≤ 7 / 8 * dsf1 T N ∧ ClippedVectorKernel T U P Bv Bg ∧ ClippedVectorGradientHolderKernel T U P β ρ B)
    (i ν : Fin 4) (J : Forms) (m : ℝ) (hm : 0 ≤ m) (hJ : ∀ i x, ‖J i x‖ ≤ m)
    (hSrc : ∀ i x, bc S.toDomSeq x ≠ p.1 → J i x = 0) :
    let a := SequenceAverages.a0 S
    let P := vectorCubeGreen hM hR hme heM hD hG U q
    let H : Op := HL (hWDir S hM hR hD q)
    holderNorm S.L (S.toDomSeq.sc y.1) U β
      (fun (_ : Unit) x => (ζ x : ℂ) • vectorDfw (a : ℂ) U ν (H (P (H J))) i x) ≤
      vectorGradientHolderFactorConstant S.L N C₁ C₂ ρ Bv Bg B A Z₀ Zβ *
        (a * aB S y) * Real.exp (-(ρ * dB S y p)) * m := by
  simpa only [vectorSignedDiff, ite_true, vectorGradientHolderFactorConstant] using
    (vector_dirichlet_factor_signed_holder hM hR hme heM hD hG U true hM3 hW hRM hβ₀ hβ₁ hρ
      hC₁ hC₂ hBv hBg hB hA hZ₀ hZβ hLip hDiff hLink y p hy hTrans ζ hζ q hq hLocal i ν J m hm hJ hSrc)

open SequenceOperators CompressedInverse

set_option maxHeartbeats 4300000 in
-- Use the actual cutoff row on each contributing cube in the Neumann estimate.
/-- The positive-scale cutoff Hölder estimate of the full signed vector
gradient from the local Green kernels. The local rows are instantiated
with the two Dirichlet cutoff tests. -/
theorem vector_dirichlet_green_signed_holder_of_kernels
    (U : Config N (SequenceAverages.N0 S)) (d : Bool) (hM3 : 3 ≤ S.mM) (hW : WideDom S (S.ef ⁻¹' ΩD))
    (hRM : 2 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (y p : Bp S) (ν i : Fin 4) {β ρ τ σ C₁ C₂ Bv Bg B A c cR b Z₀ Zβ : ℝ}
    (hβ₀ : 0 < β) (hβ₁ : β ≤ 1) (hρ : 0 ≤ ρ)
    (hσ : 0 ≤ σ) (hσρ : σ ≤ ρ / 2)
    (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hBv : 0 ≤ Bv) (hBg : 0 ≤ Bg) (hB : 0 ≤ B)
    (hA : 1 ≤ A) (hZ₀ : 0 ≤ Z₀) (hZβ : 0 ≤ Zβ)
    (hLip : ∀ x z, |prof x - prof z| ≤ C₁ * |x - z|)
    (hDiff : ∀ x a b, |prof (x + a + b) - prof (x + a) - prof (x + b) + prof x| ≤ C₂ * (|a| * |b|))
    (hLink : ∀ ν x Z, ‖Ad (U ν x)⁻¹ Z‖ ≤ 2 * ‖Z‖)
    (hy : 1 ≤ S.toDomSeq.sc y.1) (hTrans : VectorBlockTransports S U y A)
    (hLocal : ∀ q (hq' : (toDomainsDirichlet S hM hR hD).InD q),
      let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq') hme heM
      let P := vectorCubeGreen hM hR hme heM hD hG U q
      2 * (T.L : ℝ) ≤ ((T.R * T.L ^ T.mM : ℕ) : ℝ) ∧
      ρ ≤ 7 / 8 * dsf1 T N ∧ ClippedVectorKernel T U P Bv Bg ∧ ClippedVectorSignedGradientHolderKernel T U P d β ρ B)
    (hτ : 0 ≤ τ) (hστ : σ ≤ τ / 2) (hb : 0 ≤ b) (hcR : 0 ≤ cR)
    (hsmall : b * cR ≤ 1 / 2)
    (hsumR : ∀ y : Bp S, ∑ z : Bp S, Real.exp (-(τ / 2 * dB S y z)) ≤ cR)
    (hsum : ∑ z : Bp S, Real.exp (-(ρ / 2 * dB S y z)) ≤ c)
    (ζ : Fine → ℝ) (hζ : BlockHolderCutoff S y β ζ Z₀ Zβ)
    (J : Forms) {m : ℝ} (hm : 0 ≤ m)
    (hJ : ∀ i x, ‖J i x‖ ≤ m * Real.exp (-(σ * S.dF (bc S.toDomSeq x) p.1))) :
    let a := SequenceAverages.a0 S
    let H : (WalkBridge.toScales S hM hR).Idx → Op := fun q => HL (hWDir S hM hR hD q)
    let F := vectorCubeGreen hM hR hme heM hD hG U
    let D := S.ef ⁻¹' ΩD
    let P : Op := piF1 hG D
    let Δ := DeltaAD S hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 D
      (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne')
    let Aop := Asop S hG U
    let R := (P * WalkIdentities.RG Aop (Aop - Δ) (vectorCubeProjectionPart hM hR hme heM hD hG U) H F) * P
    let Rc := LinearMap.toContinuousLinearMap R
    let G₀ := WalkIdentities.G0 H F
    let B₀ := vectorSignedGradientHolderFactorConstant d S.L N C₁ C₂ ρ Bv Bg B A Z₀ Zβ
    let K := 48 * B₀ * (a * aB S y) * c * Real.exp (-(σ * dB S y p)) * m
    ‖Rc‖ < 1 →
    cinv P Δ = G₀ * ((∑' n : ℕ, Rc ^ n : Forms →L[ℂ] Forms) : Op) →
    (∀ (p : Bp S) (J : Forms) (m : ℝ), (∀ i x, ‖J i x‖ ≤ m) →
      (∀ i x, bc S.toDomSeq x ≠ p.1 → J i x = 0) →
      ∀ i x, ‖R J i x‖ ≤ b * Real.exp (-(τ * S.dF (bc S.toDomSeq x) p.1)) * m) →
    Summable (fun n : ℕ => holderNorm S.L (S.toDomSeq.sc y.1) U β
        (fun (_ : Unit) x => (ζ x : ℂ) • vectorSignedDiff d (a : ℂ) U ν (G₀ ((Rc ^ n) J)) i x)) ∧
      holderNorm S.L (S.toDomSeq.sc y.1) U β
        (fun (_ : Unit) x => (ζ x : ℂ) • vectorSignedDiff d (a : ℂ) U ν (cinv P Δ J) i x) ≤ 2 * K := by
  dsimp only
  intro hNorm hInv hRemainder
  let B₀ := vectorSignedGradientHolderFactorConstant d S.L N C₁ C₂ ρ Bv Bg B A Z₀ Zβ
  have hA₀ : 0 ≤ A := zero_le_one.trans hA
  have hΓ := signedHolderGradientShift_nonneg S.L ρ d
  have hB₀ : 0 ≤ B₀ := by dsimp only [B₀, vectorSignedGradientHolderFactorConstant]; positivity
  refine vector_dirichlet_green_signed_gradient_holder_of_remainder hG hM hR hme heM hD U hM3 d y p ν i
    hσ hσρ hB₀ hτ hστ hb hcR hsmall hsumR hsum ζ hζ J hm hJ hNorm hInv hRemainder ?_
  intro q hq z f n hn hN hSrc
  exact vector_dirichlet_factor_signed_holder hM hR hme heM hD hG U d hM3 hW hRM
    hβ₀ hβ₁ hρ hC₁ hC₂ hBv hBg hB hA hZ₀ hZβ hLip hDiff hLink y z hy hTrans
    ζ hζ q hq (hLocal q) i ν f n hn hN hSrc


set_option maxHeartbeats 4300000 in
-- Use the actual cutoff row on each contributing cube in the Neumann estimate.
/-- The positive-scale cutoff Hölder estimate of the full forward vector
gradient from the local Green kernels. The local rows are instantiated
with the two Dirichlet cutoff tests. -/
theorem vector_dirichlet_green_forward_holder_of_kernels
    (U : Config N (SequenceAverages.N0 S)) (hM3 : 3 ≤ S.mM) (hW : WideDom S (S.ef ⁻¹' ΩD))
    (hRM : 2 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (y p : Bp S) (ν i : Fin 4) {β ρ τ σ C₁ C₂ Bv Bg B A c cR b Z₀ Zβ : ℝ}
    (hβ₀ : 0 < β) (hβ₁ : β ≤ 1) (hρ : 0 ≤ ρ)
    (hσ : 0 ≤ σ) (hσρ : σ ≤ ρ / 2)
    (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hBv : 0 ≤ Bv) (hBg : 0 ≤ Bg) (hB : 0 ≤ B)
    (hA : 1 ≤ A) (hZ₀ : 0 ≤ Z₀) (hZβ : 0 ≤ Zβ)
    (hLip : ∀ x z, |prof x - prof z| ≤ C₁ * |x - z|)
    (hDiff : ∀ x a b, |prof (x + a + b) - prof (x + a) - prof (x + b) + prof x| ≤ C₂ * (|a| * |b|))
    (hLink : ∀ ν x Z, ‖Ad (U ν x)⁻¹ Z‖ ≤ 2 * ‖Z‖)
    (hy : 1 ≤ S.toDomSeq.sc y.1) (hTrans : VectorBlockTransports S U y A)
    (hLocal : ∀ q (hq' : (toDomainsDirichlet S hM hR hD).InD q),
      let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq') hme heM
      let P := vectorCubeGreen hM hR hme heM hD hG U q
      2 * (T.L : ℝ) ≤ ((T.R * T.L ^ T.mM : ℕ) : ℝ) ∧
      ρ ≤ 7 / 8 * dsf1 T N ∧ ClippedVectorKernel T U P Bv Bg ∧ ClippedVectorGradientHolderKernel T U P β ρ B)
    (hτ : 0 ≤ τ) (hστ : σ ≤ τ / 2) (hb : 0 ≤ b) (hcR : 0 ≤ cR)
    (hsmall : b * cR ≤ 1 / 2)
    (hsumR : ∀ y : Bp S, ∑ z : Bp S, Real.exp (-(τ / 2 * dB S y z)) ≤ cR)
    (hsum : ∑ z : Bp S, Real.exp (-(ρ / 2 * dB S y z)) ≤ c)
    (ζ : Fine → ℝ) (hζ : BlockHolderCutoff S y β ζ Z₀ Zβ)
    (J : Forms) {m : ℝ} (hm : 0 ≤ m)
    (hJ : ∀ i x, ‖J i x‖ ≤ m * Real.exp (-(σ * S.dF (bc S.toDomSeq x) p.1))) :
    let a := SequenceAverages.a0 S
    let H : (WalkBridge.toScales S hM hR).Idx → Op := fun q => HL (hWDir S hM hR hD q)
    let F := vectorCubeGreen hM hR hme heM hD hG U
    let D := S.ef ⁻¹' ΩD
    let P : Op := piF1 hG D
    let Δ := DeltaAD S hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 D
      (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne')
    let Aop := Asop S hG U
    let R := (P * WalkIdentities.RG Aop (Aop - Δ) (vectorCubeProjectionPart hM hR hme heM hD hG U) H F) * P
    let Rc := LinearMap.toContinuousLinearMap R
    let G₀ := WalkIdentities.G0 H F
    let B₀ := vectorGradientHolderFactorConstant S.L N C₁ C₂ ρ Bv Bg B A Z₀ Zβ
    let K := 48 * B₀ * (a * aB S y) * c * Real.exp (-(σ * dB S y p)) * m
    ‖Rc‖ < 1 →
    cinv P Δ = G₀ * ((∑' n : ℕ, Rc ^ n : Forms →L[ℂ] Forms) : Op) →
    (∀ (p : Bp S) (J : Forms) (m : ℝ), (∀ i x, ‖J i x‖ ≤ m) →
      (∀ i x, bc S.toDomSeq x ≠ p.1 → J i x = 0) →
      ∀ i x, ‖R J i x‖ ≤ b * Real.exp (-(τ * S.dF (bc S.toDomSeq x) p.1)) * m) →
    Summable (fun n : ℕ => holderNorm S.L (S.toDomSeq.sc y.1) U β
        (fun (_ : Unit) x => (ζ x : ℂ) • vectorDfw (a : ℂ) U ν (G₀ ((Rc ^ n) J)) i x)) ∧
      holderNorm S.L (S.toDomSeq.sc y.1) U β
        (fun (_ : Unit) x => (ζ x : ℂ) • vectorDfw (a : ℂ) U ν (cinv P Δ J) i x) ≤ 2 * K := by
  dsimp only
  intro hNorm hInv hRemainder
  simpa only [vectorSignedDiff, ite_true, vectorGradientHolderFactorConstant] using
    (vector_dirichlet_green_signed_holder_of_kernels hM hR hme heM hD hG U true hM3 hW hRM y p ν i
      hβ₀ hβ₁ hρ hσ hσρ hC₁ hC₂ hBv hBg hB hA hZ₀ hZβ hLip hDiff hLink hy hTrans hLocal
      hτ hστ hb hcR hsmall hsumR hsum ζ hζ J hm hJ hNorm hInv hRemainder)

/-- At scale zero the cutoff is supported at the block centre. Only
one-bond pairs enter the Hölder seminorm. -/
theorem cutoff_holder_scale_zero_le
    (U : Config N (SequenceAverages.N0 S)) (v : Fine → Mat) (y : Bp S)
    (hy : S.toDomSeq.sc y.1 = 0) (ζ : Fine → ℝ) {β A₀ Z₀ Zβ M : ℝ}
    (hA : 0 ≤ A₀) (hZ₀ : 0 ≤ Z₀) (hM : 0 ≤ M)
    (hζ : BlockHolderCutoff S y β ζ Z₀ Zβ) (hTrans : VectorBlockTransports S U y A₀)
    (hv : ‖v y.1‖ ≤ M) :
    holderNorm S.L (S.toDomSeq.sc y.1) U β (fun (_ : Unit) x => (ζ x : ℂ) • v x) ≤
      (A₀ + 1) * Z₀ * M := by
  let w (z : Fine) := (ζ z : ℂ) • v z
  have hNear (z : Fine) (hz : ζ z ≠ 0) : Blocks.dinf z y.1 < S.L ^ S.toDomSeq.sc y.1 :=
    lt_of_not_ge (fun h => hz (hζ.supported z h))
  have hSup (z : Fine) : ‖w z‖ ≤ Z₀ * M := by
    by_cases hz : ζ z = 0
    · simp only [w, hz, Complex.ofReal_zero, zero_smul, norm_zero]
      exact mul_nonneg hZ₀ hM
    · have hd : Blocks.dinf z y.1 < 1 := by simpa only [hy, pow_zero] using hNear z hz
      have he : z = y.1 := eq_of_dinf_zero S (by omega)
      subst z
      dsimp only [w]
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul (hζ.norm_le _) hv (norm_nonneg _) hZ₀
  refine (holderNorm_le_iff (by positivity)).2 fun _ x x' γ hne hd hγ => ?_
  rw [term_le_iff hne S.Lpos]
  have hOne : Blocks.d1 x x' = 1 := by
    have h₁ : Blocks.d1 x x' ≤ 1 := by simpa only [hy, pow_zero] using hd
    have hp := d1_pos hne
    omega
  change ‖Ad (U.hol γ) (w x') - w x‖ ≤ _
  rw [hy, hOne, Nat.cast_one, pow_zero, div_one, Real.one_rpow, one_mul]
  by_cases hNZ : ζ x ≠ 0 ∨ ζ x' ≠ 0
  · have hStart : Blocks.dinf x y.1 < S.L ^ S.toDomSeq.sc y.1 ∨
        Blocks.dinf (pend x γ) y.1 < S.L ^ S.toDomSeq.sc y.1 := by
      rw [hγ.2.1]
      exact hNZ.elim (fun h => Or.inl (hNear x h)) (fun h => Or.inr (hNear x' h))
    have he := hTrans x γ hStart hγ.1 (hγ.2.2.trans_le hd) (w x')
    refine (norm_sub_le _ _).trans ((add_le_add (he.trans
      (mul_le_mul_of_nonneg_left (hSup x') hA)) (hSup x)).trans_eq ?_)
    ring
  · have hx : ζ x = 0 := by by_contra hn; exact hNZ (Or.inl hn)
    have hx' : ζ x' = 0 := by by_contra hn; exact hNZ (Or.inr hn)
    simp [w, hx, hx', Ad] <;> positivity

set_option maxHeartbeats 2500000 in
-- Use the pointwise differentiated series at the supported centre.
/-- The full forward-gradient Hölder bound and summability at scale zero. -/
theorem vector_dirichlet_green_forward_holder_scale_zero (U : Config N (SequenceAverages.N0 S))
    (hM3 : 3 ≤ S.mM) {Bv Bg ρ C τ σ c cR b : ℝ}
    (hBv : 0 ≤ Bv) (hBg : 0 ≤ Bg) (hρ : 0 ≤ ρ) (hC : 0 ≤ C)
    (hLip : ∀ x y, |prof x - prof y| ≤ C * |x - y|)
    (hKernel : ∀ q (hq : (toDomainsDirichlet S hM hR hD).InD q),
      let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
      ρ ≤ 7 / 8 * dsf1 T N ∧
        ClippedVectorKernel T U (vectorCubeGreen hM hR hme heM hD hG U q) Bv Bg)
    (hτ : 0 ≤ τ) (hσ : 0 ≤ σ) (hσρ : σ ≤ ρ / 2) (hστ : σ ≤ τ / 2)
    (hb : 0 ≤ b) (hcR : 0 ≤ cR) (hsmall : b * cR ≤ 1 / 2)
    (hsum : ∀ y : Bp S, ∑ z : Bp S, Real.exp (-(ρ / 2 * dB S y z)) ≤ c)
    (hsumR : ∀ y : Bp S, ∑ z : Bp S, Real.exp (-(τ / 2 * dB S y z)) ≤ cR)
    (p : Bp S) (J : Forms) {m : ℝ} (hm : 0 ≤ m)
    (hJ : ∀ j z, ‖J j z‖ ≤ m * Real.exp (-(σ * S.dF (bc S.toDomSeq z) p.1)))
    (y : Bp S) (hy : S.toDomSeq.sc y.1 = 0) (i κ : Fin 4)
    {β A₀ Z₀ Zβ : ℝ} (hA : 0 ≤ A₀) (hZ₀ : 0 ≤ Z₀)
    (ζ : Fine → ℝ) (hζ : BlockHolderCutoff S y β ζ Z₀ Zβ)
    (hTrans : VectorBlockTransports S U y A₀) :
    let a := SequenceAverages.a0 S
    let H : (WalkBridge.toScales S hM hR).Idx → Op := fun q => HL (hWDir S hM hR hD q)
    let F := vectorCubeGreen hM hR hme heM hD hG U
    let D := S.ef ⁻¹' ΩD
    let P : Op := piF1 hG D
    let Δ := DeltaAD S hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 D (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne')
    let A := Asop S hG U
    let R := (P * WalkIdentities.RG A (A - Δ) (vectorCubeProjectionPart hM hR hme heM hD hG U) H F) * P
    let Rc : Forms →L[ℂ] Forms := LinearMap.toContinuousLinearMap R
    let G₀ := WalkIdentities.G0 H F
    let Dκ := vectorDfw (a : ℂ) U κ
    ‖Rc‖ < 1 →
    cinv P Δ = G₀ * ((∑' n : ℕ, Rc ^ n : Forms →L[ℂ] Forms) : Op) →
    (∀ (p : Bp S) (J : Forms) (m : ℝ), (∀ i x, ‖J i x‖ ≤ m) →
      (∀ i x, bc S.toDomSeq x ≠ p.1 → J i x = 0) →
      ∀ i x, ‖R J i x‖ ≤ b * Real.exp (-(τ * S.dF (bc S.toDomSeq x) p.1)) * m) →
    let K := (A₀ + 1) * Z₀ * (96 * vectorCutoffGradientConstant S N Bv Bg ρ C *
      a * c * Real.exp (-(σ * S.dF y.1 p.1)) * m)
    Summable (fun n : ℕ => holderNorm S.L (S.toDomSeq.sc y.1) U β
        (fun (_ : Unit) x => (ζ x : ℂ) • Dκ (G₀ ((Rc ^ n) J)) i x)) ∧
      holderNorm S.L (S.toDomSeq.sc y.1) U β
        (fun (_ : Unit) x => (ζ x : ℂ) • Dκ (cinv P Δ J) i x) ≤ K := by
  dsimp only
  intro hNorm hInv hRemainder
  have h := vector_dirichlet_green_Dfw_weighted hG hM hR hme heM hD U hM3
    hBv hBg hρ hC hLip hKernel hτ hσ hσρ hστ hb hcR hsmall hsum hsumR p J hm hJ
    i κ y.1 hNorm hInv hRemainder
  rcases h with ⟨hSum, hBound⟩
  constructor
  · refine Summable.of_nonneg_of_le (fun _ => holderNorm_nonneg) ?_
      (hSum.mul_left ((A₀ + 1) * Z₀))
    intro n
    exact cutoff_holder_scale_zero_le U _ y hy ζ hA hZ₀ (norm_nonneg _) hζ hTrans le_rfl
  · refine (cutoff_holder_scale_zero_le U _ y hy ζ hA hZ₀ (norm_nonneg _) hζ hTrans le_rfl).trans ?_
    rw [hy, pow_zero, mul_one, bc_of_detB S y.2] at hBound
    exact mul_le_mul_of_nonneg_left hBound (by positivity)

set_option maxHeartbeats 2500000 in
-- Use the pointwise differentiated series at the supported centre.
/-- The full backward-gradient Hölder bound and summability at scale zero. -/
theorem vector_dirichlet_green_backward_holder_scale_zero (U : Config N (SequenceAverages.N0 S))
    (hM3 : 3 ≤ S.mM)
    (hRM : 2 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (hLink : ∀ ν z Z, ‖Ad (U ν z)⁻¹ Z‖ ≤ 2 * ‖Z‖) {Bv Bg ρ C τ σ c cR b : ℝ}
    (hBv : 0 ≤ Bv) (hBg : 0 ≤ Bg) (hρ : 0 ≤ ρ) (hC : 0 ≤ C)
    (hLip : ∀ x y, |prof x - prof y| ≤ C * |x - y|)
    (hKernel : ∀ q (hq : (toDomainsDirichlet S hM hR hD).InD q),
      let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
      ρ ≤ 7 / 8 * dsf1 T N ∧
        ClippedVectorKernel T U (vectorCubeGreen hM hR hme heM hD hG U q) Bv Bg)
    (hτ : 0 ≤ τ) (hσ : 0 ≤ σ) (hσρ : σ ≤ ρ / 2) (hστ : σ ≤ τ / 2)
    (hb : 0 ≤ b) (hcR : 0 ≤ cR) (hsmall : b * cR ≤ 1 / 2)
    (hsum : ∀ y : Bp S, ∑ z : Bp S, Real.exp (-(ρ / 2 * dB S y z)) ≤ c)
    (hsumR : ∀ y : Bp S, ∑ z : Bp S, Real.exp (-(τ / 2 * dB S y z)) ≤ cR)
    (p : Bp S) (J : Forms) {m : ℝ} (hm : 0 ≤ m)
    (hJ : ∀ j z, ‖J j z‖ ≤ m * Real.exp (-(σ * S.dF (bc S.toDomSeq z) p.1)))
    (y : Bp S) (hy : S.toDomSeq.sc y.1 = 0) (i κ : Fin 4)
    {β A₀ Z₀ Zβ : ℝ} (hA : 0 ≤ A₀) (hZ₀ : 0 ≤ Z₀)
    (ζ : Fine → ℝ) (hζ : BlockHolderCutoff S y β ζ Z₀ Zβ)
    (hTrans : VectorBlockTransports S U y A₀) :
    let a := SequenceAverages.a0 S
    let H : (WalkBridge.toScales S hM hR).Idx → Op := fun q => HL (hWDir S hM hR hD q)
    let F := vectorCubeGreen hM hR hme heM hD hG U
    let D := S.ef ⁻¹' ΩD
    let P : Op := piF1 hG D
    let Δ := DeltaAD S hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 D (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne')
    let A := Asop S hG U
    let R := (P * WalkIdentities.RG A (A - Δ) (vectorCubeProjectionPart hM hR hme heM hD hG U) H F) * P
    let Rc : Forms →L[ℂ] Forms := LinearMap.toContinuousLinearMap R
    let G₀ := WalkIdentities.G0 H F
    let Dκ := vectorDbw (a : ℂ) U κ
    ‖Rc‖ < 1 →
    cinv P Δ = G₀ * ((∑' n : ℕ, Rc ^ n : Forms →L[ℂ] Forms) : Op) →
    (∀ (p : Bp S) (J : Forms) (m : ℝ), (∀ i x, ‖J i x‖ ≤ m) →
      (∀ i x, bc S.toDomSeq x ≠ p.1 → J i x = 0) →
      ∀ i x, ‖R J i x‖ ≤ b * Real.exp (-(τ * S.dF (bc S.toDomSeq x) p.1)) * m) →
    let K := (A₀ + 1) * Z₀ * (192 * (S.L : ℝ) * Real.exp (5 * σ) * vectorCutoffGradientConstant S N Bv Bg ρ C *
      a * c * Real.exp (-(σ * S.dF y.1 p.1)) * m)
    Summable (fun n : ℕ => holderNorm S.L (S.toDomSeq.sc y.1) U β
        (fun (_ : Unit) x => (ζ x : ℂ) • Dκ (G₀ ((Rc ^ n) J)) i x)) ∧
      holderNorm S.L (S.toDomSeq.sc y.1) U β
        (fun (_ : Unit) x => (ζ x : ℂ) • Dκ (cinv P Δ J) i x) ≤ K := by
  dsimp only
  intro hNorm hInv hRemainder
  have h := vector_dirichlet_green_Dbw_weighted hG hM hR hme heM hD U hM3 hRM hLink
    hBv hBg hρ hC hLip hKernel hτ hσ hσρ hστ hb hcR hsmall hsum hsumR p J hm hJ
    i κ y.1 hNorm hInv hRemainder
  rcases h with ⟨hSum, hBound⟩
  constructor
  · refine Summable.of_nonneg_of_le (fun _ => holderNorm_nonneg) ?_
      (hSum.mul_left ((A₀ + 1) * Z₀))
    intro n
    exact cutoff_holder_scale_zero_le U _ y hy ζ hA hZ₀ (norm_nonneg _) hζ hTrans le_rfl
  · refine (cutoff_holder_scale_zero_le U _ y hy ζ hA hZ₀ (norm_nonneg _) hζ hTrans le_rfl).trans ?_
    rw [hy, pow_zero, mul_one, bc_of_detB S y.2] at hBound
    exact mul_le_mul_of_nonneg_left hBound (by positivity)

end WalkLocal
end CoreLean

