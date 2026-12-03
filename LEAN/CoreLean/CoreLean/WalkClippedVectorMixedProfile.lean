import CoreLean.WalkVectorDirichletHolderMixedCutoff
import CoreLean.WalkVectorDirichletScaledWeight

/-! Pointwise mixed profiles for the first differentiated remainder. -/

namespace CoreLean
namespace WalkLocal

open Lattices SeqDom SmallFieldBlocks SmallFieldDecay SFBounds SequenceOperators VecUnits Transports
open scoped Matrix.Norms.L2Operator

variable {N : ℕ} [NeZero N] {S : SeqDom}
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Op" => Module.End ℂ Forms

set_option maxHeartbeats 2500000 in
/-- The mixed Hölder kernel controls uncut site values on every
determining block. -/
theorem clipped_vector_mixed_site_profile
    (U : Config N (SequenceAverages.N0 S)) (P : Op) (b d : Bool)
    {β σ C : ℝ} (hβ₀ : 0 < β) (hβ₁ : β ≤ 1) (hσ : 0 ≤ σ) (hC : 0 ≤ C)
    (hK : ClippedVectorMixedHolderKernel S U P b d β σ C)
    (p : Bp S) (i κ ν : Fin 4)
    (J : Forms) (m B : ℝ) (hm : 0 ≤ m) (hB : 0 ≤ B) (hJ : ∀ i x, ‖J i x‖ ≤ m)
    (hJH : ∀ i, holderNorm S.L (S.toDomSeq.sc p.1) U β (fun (_ : Unit) x => J i x) ≤ B)
    (hSrc : ∀ i x, aB S p ≤ (Blocks.dinf x p.1 : ℝ) → J i x = 0)
    (x : Fine) :
    let a := SequenceAverages.a0 S
    ‖vectorSignedDiff b (a : ℂ) U κ (P (vectorSignedDiff d (a : ℂ) U ν J)) i x‖ ≤
      4 * C * Real.exp (2 * σ) * Real.exp (-(σ * S.dF x p.1)) * (B + m) := by
  dsimp only
  let y : Bp S := ⟨bc S.toDomSeq x, bc_mem_detB S x⟩
  obtain ⟨ζ, hζ, hPeak⟩ := block_holder_cutoff_peak y hβ₀ hβ₁
  have hZ : 1 ≤ ζ x := hPeak x (mem_blk_bc S x)
  have he := (hK y p i κ ν J m B hm hB hSrc hJ hJH ζ 2 2 (by norm_num) (by norm_num) hζ).2 x
  let w := vectorSignedDiff b (SequenceAverages.a0 S : ℂ) U κ
    (P (vectorSignedDiff d (SequenceAverages.a0 S : ℂ) U ν J)) i x
  have hAbs : 1 ≤ ‖(ζ x : ℂ)‖ := by
    rw [Complex.norm_real, Real.norm_of_nonneg (zero_le_one.trans hZ)]
    exact hZ
  have hNorm : ‖w‖ ≤ ‖(ζ x : ℂ) • w‖ := by
    rw [norm_smul]
    exact le_mul_of_one_le_left (norm_nonneg _) hAbs
  have hD : S.dF x p.1 ≤ dB S y p + 2 := (S.dF_triangle x y.1 p.1).trans
    ((add_le_add (dF_bc_le S x) (le_refl _)).trans_eq (add_comm _ _))
  have hE : Real.exp (-(σ * dB S y p)) ≤ Real.exp (2 * σ) * Real.exp (-(σ * S.dF x p.1)) := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith only [mul_le_mul_of_nonneg_left hD hσ])
  refine (hNorm.trans he).trans ?_
  change C * (2 + 2) * Real.exp (-(σ * dB S y p)) * (B + m) ≤ _
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hE (by positivity)) (by positivity)).trans_eq ?_
  ring

set_option maxHeartbeats 4500000 in
/-- The clipped value and gradient rows act on an exponentially
weighted source with their physical spacing powers. -/
theorem clipped_vector_weighted_site_profiles
    (U : Config N (SequenceAverages.N0 S)) (P : Op)
    {ρ σ Bv Bg c m : ℝ} (hρ : 0 ≤ ρ) (hσ : 0 ≤ σ) (hσρ : σ ≤ ρ / 2)
    (hρ' : ρ ≤ 7 / 8 * dsf1 S N) (hBv : 0 ≤ Bv) (hBg : 0 ≤ Bg) (hm : 0 ≤ m)
    (hK : ClippedVectorKernel S U P Bv Bg)
    (hsum : ∀ y : Bp S, ∑ z : Bp S, Real.exp (-(ρ / 2 * dB S y z)) ≤ c)
    (p : Bp S) (J : Forms)
    (hJ : ∀ i x, ‖J i x‖ ≤ m * Real.exp (-(σ * dB S ⟨bc S.toDomSeq x, bc_mem_detB S x⟩ p))) :
    let a := SequenceAverages.a0 S
    let V := 2 * Real.sqrt N * Bv * Real.exp (4 * ρ + 2 * σ)
    let G := 2 * Real.sqrt N * Bg * Real.exp (4 * ρ + 2 * σ)
    (∀ i x, ‖P J i x‖ ≤ vectorBlockSpacing S x ^ 2 * V * c * m * Real.exp (-(σ * S.dF x p.1))) ∧
    (∀ i κ x, ‖Dfw (a : ℂ) U κ (P J i) x‖ ≤ vectorBlockSpacing S x * G * c * m *
      Real.exp (-(σ * S.dF x p.1))) := by
  let a := SequenceAverages.a0 S
  let s := vectorBlockSpacing S
  have hs (x : Fine) : 0 < s x := vectorBlockSpacing_pos S x
  have hE (r : ℝ) (hr : 0 ≤ r) (x : Fine) (z : Bp S) :
      Real.exp (-(r * S.dF x z.1)) ≤ Real.exp (2 * r) *
        Real.exp (-(r * dB S ⟨bc S.toDomSeq x, bc_mem_detB S x⟩ z)) := by
    have hb := dF_bc_le S x
    rw [S.dF_comm x (bc S.toDomSeq x)] at hb
    have htri := S.dF_triangle (bc S.toDomSeq x) x z.1
    have h : dB S ⟨bc S.toDomSeq x, bc_mem_detB S x⟩ z ≤ 2 + S.dF x z.1 := by
      change S.dF (bc S.toDomSeq x) z.1 ≤ _
      linarith only [hb, htri]
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith only [mul_le_mul_of_nonneg_left h hr])
  have hBack (x : Fine) :
      Real.exp (-(σ * dB S ⟨bc S.toDomSeq x, bc_mem_detB S x⟩ p)) ≤
        Real.exp (2 * σ) * Real.exp (-(σ * S.dF x p.1)) := by
    have htri := S.dF_triangle x (bc S.toDomSeq x) p.1
    have hb := dF_bc_le S x
    have h : S.dF x p.1 ≤ 2 + dB S ⟨bc S.toDomSeq x, bc_mem_detB S x⟩ p := by
      change S.dF x p.1 ≤ 2 + S.dF (bc S.toDomSeq x) p.1
      linarith only [htri, hb]
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith only [mul_le_mul_of_nonneg_left h hσ])
  have hLift (Q : Op) (j : ℕ) (b : ℝ) (hb : 0 ≤ b)
      (hQ : ∀ (z : Bp S) (f : Forms) (n : ℝ), 0 ≤ n → (∀ i x, ‖f i x‖ ≤ n) →
        (∀ i x, bc S.toDomSeq x ≠ z.1 → f i x = 0) → ∀ i x,
          ‖Q f i x‖ ≤ s x ^ j * (b * n * Real.exp (-(ρ * S.dF x z.1)))) (i : Fin 4) (x : Fine) :
      ‖Q J i x‖ ≤ s x ^ j * (b * Real.exp (2 * ρ + 2 * σ)) * c * m *
        Real.exp (-(σ * S.dF x p.1)) := by
    let W : Op := HL (fun x => (s x ^ j)⁻¹) * Q
    have hRow (z : Bp S) (f : Forms) (n : ℝ) (hf : ∀ i x, ‖f i x‖ ≤ n)
        (hSrc : ∀ i x, bc S.toDomSeq x ≠ z.1 → f i x = 0) (k : Fin 4) (t : Fine) :
        ‖W f k t‖ ≤ (b * Real.exp (2 * ρ)) * Real.exp (-(ρ * S.dF (bc S.toDomSeq t) z.1)) * n := by
      have hn := (norm_nonneg _).trans (hf k t)
      have ht := pow_pos (hs t) j
      change ‖(((s t ^ j)⁻¹ : ℝ) : ℂ) • Q f k t‖ ≤ _
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr ht.le)]
      refine (mul_le_mul_of_nonneg_left (hQ z f n hn hf hSrc k t) (inv_nonneg.mpr ht.le)).trans ?_
      rw [← mul_assoc, inv_mul_cancel₀ ht.ne', one_mul]
      have he := mul_le_mul_of_nonneg_left (hE ρ hρ t z) (mul_nonneg hb hn)
      exact he.trans_eq (by dsimp only [dB]; ring)
    have hWt := vector_operator_weighted_profile S W (mul_nonneg hb (Real.exp_pos _).le) hρ hσ hσρ
      hsum hRow p J hm hJ i x
    have hx := pow_pos (hs x) j
    change ‖(((s x ^ j)⁻¹ : ℝ) : ℂ) • Q J i x‖ ≤ _ at hWt
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hx.le)] at hWt
    have he := mul_le_mul_of_nonneg_left hWt hx.le
    rw [← mul_assoc, mul_inv_cancel₀ hx.ne', one_mul] at he
    refine he.trans ?_
    have hLeft : 0 ≤ s x ^ j * (b * Real.exp (2 * ρ) * c * m) := by
      have hc : 0 ≤ c := (Finset.sum_nonneg (fun _ _ => (Real.exp_pos _).le)).trans
        (hsum ⟨bc S.toDomSeq x, bc_mem_detB S x⟩)
      exact mul_nonneg hx.le (by positivity)
    calc
      _ = (s x ^ j * (b * Real.exp (2 * ρ) * c * m)) *
          Real.exp (-(σ * dB S ⟨bc S.toDomSeq x, bc_mem_detB S x⟩ p)) := by dsimp only [dB]; ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left (hBack x) hLeft).trans_eq (by
        rw [Real.exp_add (2 * ρ) (2 * σ)]
        ring)
  have hExp : Real.exp (4 * ρ + 2 * σ) = Real.exp (2 * ρ) * Real.exp (2 * ρ + 2 * σ) := by
    rw [← Real.exp_add]
    congr 1
    ring
  dsimp only
  refine ⟨?_, ?_⟩
  · intro i x
    refine (hLift P 2 (2 * Real.sqrt N * Bv * Real.exp (2 * ρ)) (by positivity) ?_ i x).trans_eq ?_
    · intro z f n hn hf hSrc k t
      refine ((clipped_vector_site_profiles S U P hBv hBg hρ hρ' hK z f hn hf hSrc).1 k t).trans_eq ?_
      dsimp only [s, vectorBlockSpacing, a]
      ring
    · rw [hExp]
      dsimp only [s]
      ring
  · intro i κ x
    let Q : Op := vectorDfw (a : ℂ) U κ * P
    have hRows (z : Bp S) (f : Forms) (n : ℝ) (hn : 0 ≤ n) (hf : ∀ i x, ‖f i x‖ ≤ n)
        (hSrc : ∀ i x, bc S.toDomSeq x ≠ z.1 → f i x = 0) (k : Fin 4) (t : Fine) :
        ‖Q f k t‖ ≤ s t ^ 1 * (2 * Real.sqrt N * Bg * Real.exp (2 * ρ) * n *
          Real.exp (-(ρ * S.dF t z.1))) := by
      dsimp only [Q]
      rw [mul_apply_eq_comp, vectorDfw_apply]
      refine ((clipped_vector_site_profiles S U P hBv hBg hρ hρ' hK z f hn hf hSrc).2 k κ t).trans_eq ?_
      dsimp only [s, vectorBlockSpacing, a]
      ring
    have he := hLift Q 1 (2 * Real.sqrt N * Bg * Real.exp (2 * ρ)) (by positivity) hRows i x
    change ‖vectorDfw (a : ℂ) U κ (P J) i x‖ ≤ _ at he
    rw [vectorDfw_apply] at he
    refine he.trans_eq ?_
    rw [hExp, pow_one]
    dsimp only [s]
    ring


set_option maxHeartbeats 6500000 in
/-- The clipped Green operator applied to a cutoff signed source has a
one-spacing value profile and an order-zero gradient profile. These
are the inputs for the first differentiated remainder. -/
theorem clipped_vector_signed_source_site_profiles
    (U : Config N (SequenceAverages.N0 S)) (P : Op) (d : Bool)
    (hRM : 2 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    {β ρ σ Bv Bg C c t t₀ : ℝ}
    (hβ₀ : 0 < β) (hβ₁ : β ≤ 1) (hρ : 0 ≤ ρ) (hσ : 0 ≤ σ) (hσρ : σ ≤ ρ / 2)
    (hρ' : ρ ≤ 7 / 8 * dsf1 S N) (hBv : 0 ≤ Bv) (hBg : 0 ≤ Bg) (hC : 0 ≤ C) (hc : 0 ≤ c)
    (ht : 0 ≤ t) (ht₀ : 0 ≤ t₀) (hK : ClippedVectorKernel S U P Bv Bg)
    (hMix : ClippedVectorMixedHolderKernel S U P true d β σ C)
    (hsum : ∀ y : Bp S, ∑ z : Bp S, Real.exp (-(ρ / 2 * dB S y z)) ≤ c)
    (hAd : ∀ ν x Z, ‖Ad (U ν x) Z‖ ≤ 2 * ‖Z‖ ∧ ‖Ad (U ν x)⁻¹ Z‖ ≤ 2 * ‖Z‖)
    (p : Bp S) (h : Fine → ℝ) (ν : Fin 4)
    (hScale : t * (SequenceAverages.a0 S * aB S p) ≤ t₀)
    (hh : ∀ x, |h x| ≤ 1)
    (hLip : ∀ x x', |h x' - h x| ≤ t * SequenceAverages.a0 S * (Blocks.d1 x x' : ℝ))
    (hSlope : ∀ x, |h (x + sh d ν) - h x| ≤ t * SequenceAverages.a0 S)
    (J : Forms) (m B : ℝ) (hm : 0 ≤ m) (hB : 0 ≤ B) (hJ : ∀ i x, ‖J i x‖ ≤ m)
    (hJH : ∀ i, holderNorm S.L (S.toDomSeq.sc p.1) U β (fun (_ : Unit) x => J i x) ≤ B)
    (hSupp : ∀ i x, aB S p ≤ (Blocks.dinf x p.1 : ℝ) → J i x = 0) :
    let a := SequenceAverages.a0 S
    let ℓ := (S.L : ℝ)
    let ε := Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ)
    let H := (4 * Real.sqrt N * Bv * c * ℓ) *
      Real.exp (3 * ρ + σ * (16 * ℓ + 2) + Real.log S.L * (8 * ℓ)) * Real.exp (2 * σ)
    let W := c * (2 * t₀ * ℓ) * Real.exp (σ * (8 * ℓ + 2))
    let V := H + (2 * Real.sqrt N * Bv * Real.exp (4 * ρ + 2 * σ)) * W
    let G := 4 * C * Real.exp (2 * σ) * (1 + t₀) + (2 * Real.sqrt N * Bg * Real.exp (4 * ρ + 2 * σ)) * W
    let v := P (HL h (vectorSignedDiff d (a : ℂ) U ν J))
    (∀ i x, ‖v i x‖ ≤ vectorBlockSpacing S x * V * Real.exp (-((σ - ε) * S.dF x p.1)) * m) ∧
    (∀ i κ x, ‖Dfw (a : ℂ) U κ (v i) x‖ ≤ G * Real.exp (-((σ - ε) * S.dF x p.1)) * (B + m)) := by
  dsimp only
  let a := SequenceAverages.a0 S
  let L := (S.L : ℝ)
  let ε := Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ)
  let H₀ := (4 * Real.sqrt N * Bv * c * L) *
    Real.exp (3 * ρ + σ * (16 * L + 2) + Real.log S.L * (8 * L))
  let V₀ := 2 * Real.sqrt N * Bv * Real.exp (4 * ρ + 2 * σ)
  let G₀ := 2 * Real.sqrt N * Bg * Real.exp (4 * ρ + 2 * σ)
  let W := c * (2 * t₀ * L) * Real.exp (σ * (8 * L + 2))
  let J₀ := HL h J
  let Jd := vectorSignedDiff d (a : ℂ) U ν J₀
  let F := (a : ℂ)⁻¹ • muSrc d U ν h J
  have ha : 0 < a := SequenceAverages.a0_pos S
  have hL : 1 ≤ L := by dsimp only [L]; exact_mod_cast S.Lpos
  have hε : 0 ≤ ε := div_nonneg (Real.log_nonneg hL) (by positivity)
  have hH₀ : 0 ≤ H₀ := by dsimp only [H₀]; positivity
  have hV₀ : 0 ≤ V₀ := by dsimp only [V₀]; positivity
  have hG₀ : 0 ≤ G₀ := by dsimp only [G₀]; positivity
  have hJ₀ (k : Fin 4) (x : Fine) : ‖J₀ k x‖ ≤ m := by
    change ‖(h x : ℂ) • J k x‖ ≤ _
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hh x)).trans (hJ k x)
  have hSupp₀ (k : Fin 4) (x : Fine) (hx : aB S p ≤ (Blocks.dinf x p.1 : ℝ)) : J₀ k x = 0 := by
    simp [J₀, HL_apply, hmul, hSupp k x hx]
  have hH₀' := vector_mixed_source_holder_cutoff U p h J hβ₀ hβ₁ ht hm hh hLip hJ hJH
  let P₀ : Set Fine := {x | Blocks.dinf x p.1 < S.L ^ S.toDomSeq.sc p.1}
  have hPre : SuppIn P₀ J := by
    intro k x hx
    have he : S.L ^ S.toDomSeq.sc p.1 ≤ Blocks.dinf x p.1 := le_of_not_gt hx
    exact hSupp k x (by dsimp only [aB]; exact_mod_cast he)
  obtain ⟨hFn, hFs⟩ := vector_signed_source_slope_bound U d ν h J P₀ hm ht hJ hPre hSlope hAd
  have hFs' (k : Fin 4) (x : Fine) (hx : 2 * S.L ^ S.toDomSeq.sc p.1 ≤ Blocks.dinf x p.1) : F k x = 0 := by
    apply hFs
    intro hn
    have hn' : Blocks.dinf (x + sh d ν) p.1 < S.L ^ S.toDomSeq.sc p.1 := hn
    have hd := dinf_sh_le d ν x
    have he := Blocks.dinf_triangle x (x + sh d ν) p.1
    rw [Blocks.dinf_comm x (x + sh d ν)] at he
    omega
  let W₀ := 2 * t * m * Real.exp (σ * (8 * L + 2))
  have hW₀ : 0 ≤ W₀ := by dsimp only [W₀]; positivity
  have hProf := vector_enlarged_source_weight p F hRM hσ (show 0 ≤ 2 * t * m by positivity) hFn hFs'
  obtain ⟨hVal, hGrad⟩ := clipped_vector_weighted_site_profiles U P hρ hσ hσρ hρ' hBv hBg hW₀ hK hsum p F hProf
  have hEx (x : Fine) : Real.exp (-(σ * S.dF x p.1)) ≤ Real.exp (-((σ - ε) * S.dF x p.1)) := by
    refine Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right ?_ (S.dF_nonneg _ _)))
    linarith only [hε]
  have hScaleX (x : Fine) :
      t * vectorBlockSpacing S x ≤ t₀ * L * Real.exp (ε * S.dF x p.1) := by
    have hg := (pow_sc_le_dF S p.1 x).1
    rw [S.dF_comm p.1 x] at hg
    have ha' := mul_le_mul_of_nonneg_left hg (mul_nonneg ht ha.le)
    change (t * a) * (S.L : ℝ) ^ S.toDomSeq.sc x ≤
      (t * a) * ((S.L : ℝ) * (S.L : ℝ) ^ S.toDomSeq.sc p.1 * Real.exp (ε * S.dF x p.1)) at ha'
    calc
      _ ≤ t * (a * aB S p) * L * Real.exp (ε * S.dF x p.1) := by
        convert ha' using 1 <;> dsimp only [vectorBlockSpacing, aB, L, a] <;> ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hScale (by positivity)) (Real.exp_pos _).le
  have hWeighted (x : Fine) :
      vectorBlockSpacing S x * c * W₀ * Real.exp (-(σ * S.dF x p.1)) ≤
        W * m * Real.exp (-((σ - ε) * S.dF x p.1)) := by
    let E := Real.exp (σ * (8 * L + 2))
    calc
      _ = (2 * c * m * E * Real.exp (-(σ * S.dF x p.1))) * (t * vectorBlockSpacing S x) := by
        dsimp only [W₀, E]
        ring
      _ ≤ (2 * c * m * E * Real.exp (-(σ * S.dF x p.1))) * (t₀ * L * Real.exp (ε * S.dF x p.1)) :=
        mul_le_mul_of_nonneg_left (hScaleX x) (by positivity)
      _ = _ := by
        calc
          _ = W * m * (Real.exp (ε * S.dF x p.1) * Real.exp (-(σ * S.dF x p.1))) := by dsimp only [W, E]; ring
          _ = _ := by rw [← Real.exp_add]; congr 2; ring
  have hSplit : P (HL h (vectorSignedDiff d (a : ℂ) U ν J)) = P Jd - P F := by
    rw [vector_signed_source_cutoff_leibniz, map_sub]
  refine ⟨?_, ?_⟩
  · intro i x
    let y : Bp S := ⟨bc S.toDomSeq x, bc_mem_detB S x⟩
    have hNear : Blocks.dinf x y.1 < S.L ^ S.toDomSeq.sc y.1 := by
      have h := dinf_lt_of_blk S (mem_blk_bc S x)
      exact_mod_cast h
    have hSite := clipped_vector_signed_source_enlarged_profile U P d hRM hρ hσ hσρ hρ' hBv hc hK hsum
      (fun k z Z => (hAd k z Z).1) y p i ν J₀ hm hJ₀ hSupp₀ x hNear
    have hSp : a * aB S y = vectorBlockSpacing S x := by dsimp only [y, aB, vectorBlockSpacing, a]; rw [sc_bc]
    have hD : S.dF x p.1 ≤ S.dF y.1 p.1 + 2 := by
      have htri := S.dF_triangle x y.1 p.1
      have hbc := dF_bc_le S x
      change S.dF x y.1 ≤ 2 at hbc
      linarith only [htri, hbc]
    have hE : Real.exp (-(σ * S.dF y.1 p.1)) ≤ Real.exp (2 * σ) *
        Real.exp (-((σ - ε) * S.dF x p.1)) := by
      rw [← Real.exp_add]
      have h := mul_le_mul_of_nonneg_left hD hσ
      have hn := mul_nonneg hε (S.dF_nonneg x p.1)
      exact Real.exp_le_exp.mpr (by linarith only [h, hn])
    have h₁ : ‖P Jd i x‖ ≤ vectorBlockSpacing S x * (H₀ * Real.exp (2 * σ)) *
        Real.exp (-((σ - ε) * S.dF x p.1)) * m := by
      refine hSite.trans ?_
      change H₀ * (a * aB S y) * Real.exp (-(σ * S.dF y.1 p.1)) * m ≤ _
      rw [hSp]
      exact (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hE (mul_nonneg hH₀ (vectorBlockSpacing_pos S x).le)) hm).trans_eq (by ring)
    have h₂ : ‖P F i x‖ ≤ vectorBlockSpacing S x * (V₀ * W) * Real.exp (-((σ - ε) * S.dF x p.1)) * m := by
      refine (hVal i x).trans ?_
      change vectorBlockSpacing S x ^ 2 * V₀ * c * W₀ * Real.exp (-(σ * S.dF x p.1)) ≤ _
      calc
        _ = (vectorBlockSpacing S x * V₀) *
            (vectorBlockSpacing S x * c * W₀ * Real.exp (-(σ * S.dF x p.1))) := by ring
        _ ≤ (vectorBlockSpacing S x * V₀) * (W * m * Real.exp (-((σ - ε) * S.dF x p.1))) :=
          mul_le_mul_of_nonneg_left (hWeighted x) (mul_nonneg (vectorBlockSpacing_pos S x).le hV₀)
        _ = _ := by ring
    rw [hSplit, Pi.sub_apply, Pi.sub_apply]
    refine ((norm_sub_le _ _).trans (add_le_add h₁ h₂)).trans_eq ?_
    dsimp only [H₀, L]
    ring
  · intro i κ x
    have hSite := clipped_vector_mixed_site_profile U P true d hβ₀ hβ₁ hσ hC hMix p i κ ν J₀ m
      (B + t * (a * aB S p) * m) hm (by have := aB_pos S p; positivity) hJ₀ hH₀' hSupp₀ x
    have hmB : m ≤ B + m := by linarith only [hB]
    have hIn : B + t * (a * aB S p) * m + m ≤ (1 + t₀) * (B + m) := by
      have hf := mul_le_mul_of_nonneg_right hScale hm
      have hg := mul_nonneg ht₀ hB
      nlinarith only [hf, hg]
    have h₁ : ‖Dfw (a : ℂ) U κ (P Jd i) x‖ ≤ 4 * C * Real.exp (2 * σ) * (1 + t₀) *
        Real.exp (-((σ - ε) * S.dF x p.1)) * (B + m) := by
      simp only [vectorSignedDiff, ite_true, vectorDfw_apply] at hSite
      refine hSite.trans ?_
      calc
        _ ≤ 4 * C * Real.exp (2 * σ) * Real.exp (-((σ - ε) * S.dF x p.1)) * ((1 + t₀) * (B + m)) := by
          exact mul_le_mul (mul_le_mul_of_nonneg_left (hEx x) (by positivity)) hIn
            (by have := aB_pos S p; positivity) (by positivity)
        _ = _ := by ring
    have h₂ : ‖Dfw (a : ℂ) U κ (P F i) x‖ ≤ G₀ * W * Real.exp (-((σ - ε) * S.dF x p.1)) * (B + m) := by
      refine (hGrad i κ x).trans ?_
      change vectorBlockSpacing S x * G₀ * c * W₀ * Real.exp (-(σ * S.dF x p.1)) ≤ _
      calc
        _ = G₀ * (vectorBlockSpacing S x * c * W₀ * Real.exp (-(σ * S.dF x p.1))) := by ring
        _ ≤ G₀ * (W * m * Real.exp (-((σ - ε) * S.dF x p.1))) :=
          mul_le_mul_of_nonneg_left (hWeighted x) hG₀
        _ = (G₀ * W * Real.exp (-((σ - ε) * S.dF x p.1))) * m := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hmB (by dsimp only [W]; positivity)
    rw [hSplit, ← vectorDfw_apply, map_sub, Pi.sub_apply, Pi.sub_apply, vectorDfw_apply, vectorDfw_apply]
    refine ((norm_sub_le _ _).trans (add_le_add h₁ h₂)).trans_eq ?_
    dsimp only [G₀, L]
    ring

end WalkLocal
end CoreLean
