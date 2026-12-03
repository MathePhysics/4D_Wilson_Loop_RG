import CoreLean.WalkClippedVectorMixedHolder
import CoreLean.HolderProduct
import CoreLean.WalkVectorDirichletHolderSourceFactor

/-! Cutoff product rules for the mixed vector estimate. -/

namespace CoreLean
namespace WalkLocal

open Lattices SeqDom SmallFieldBlocks SmallFieldDecay SFBounds SequenceOperators VecUnits Transports
  CompressedInverse WalkBridge PartitionUnity SFBox SFBox.SeqDomBox
open scoped Matrix.Norms.L2Operator

variable {N : ℕ} [NeZero N] {S : SeqDom}
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Op" => Module.End ℂ Forms

/-- Expand the two cutoff product rules for all signed source and
output differences. -/
theorem vector_signed_mixed_cutoff_split
    (U : Config N (SequenceAverages.N0 S)) (a : ℝ) (b d : Bool) (κ ν : Fin 4)
    (h : Fine → ℝ) (P : Op) (J : Forms) :
    let h₁ (x : Fine) := h (x + sh b κ)
    let h₂ (x : Fine) := (h₁ x - h x) / a
    let v := P (vectorSignedDiff d (a : ℂ) U ν (HL h J))
    let w := P ((a : ℂ)⁻¹ • muSrc d U ν h J)
    vectorSignedDiff b (a : ℂ) U κ (HL h (P (HL h (vectorSignedDiff d (a : ℂ) U ν J)))) =
      HL h₁ (vectorSignedDiff b (a : ℂ) U κ v) - HL h₁ (vectorSignedDiff b (a : ℂ) U κ w) +
        HL h₂ v - HL h₂ w := by
  dsimp only
  let h₁ (x : Fine) := h (x + sh b κ)
  let h₂ (x : Fine) := (h₁ x - h x) / a
  let v := P (vectorSignedDiff d (a : ℂ) U ν (HL h J))
  let w := P ((a : ℂ)⁻¹ • muSrc d U ν h J)
  have hOut (f : Forms) : vectorSignedDiff b (a : ℂ) U κ (HL h f) =
      HL h₁ (vectorSignedDiff b (a : ℂ) U κ f) + HL h₂ f := by
    funext i x
    simp only [vectorSignedDiff_scale, D1L_apply, HL_apply, Pi.smul_apply, Pi.add_apply]
    change (a : ℂ)⁻¹ • Dd b U κ (hmul h (f i)) x =
      (h₁ x : ℂ) • ((a : ℂ)⁻¹ • Dd b U κ (f i) x) + (h₂ x : ℂ) • f i x
    rw [Dd_hmul]
    dsimp only [h₂, h₁]
    push_cast
    rw [div_eq_mul_inv]
    module
  rw [vector_signed_source_cutoff_leibniz, map_sub]
  change vectorSignedDiff b (a : ℂ) U κ (HL h (v - w)) =
    HL h₁ (vectorSignedDiff b (a : ℂ) U κ v) - HL h₁ (vectorSignedDiff b (a : ℂ) U κ w) + HL h₂ v - HL h₂ w
  rw [hOut]
  simp only [map_sub]
  abel

/-- Multiplication by a cutoff of size one preserves the source
Hölder modulus up to the physical block spacing times its slope. -/
theorem vector_mixed_source_holder_cutoff
    (U : Config N (SequenceAverages.N0 S)) (p : Bp S) (h : Fine → ℝ) (J : Forms)
    {β t m B : ℝ} (hβ₀ : 0 < β) (hβ₁ : β ≤ 1) (ht : 0 ≤ t) (hm : 0 ≤ m)
    (hh : ∀ x, |h x| ≤ 1)
    (hLip : ∀ x x', |h x' - h x| ≤ t * SequenceAverages.a0 S * (Blocks.d1 x x' : ℝ))
    (hJ : ∀ i x, ‖J i x‖ ≤ m)
    (hJH : ∀ i, holderNorm S.L (S.toDomSeq.sc p.1) U β (fun (_ : Unit) x => J i x) ≤ B) :
    ∀ i, holderNorm S.L (S.toDomSeq.sc p.1) U β (fun (_ : Unit) x => HL h J i x) ≤
      B + t * (SequenceAverages.a0 S * aB S p) * m := by
  intro i
  let s := SequenceAverages.a0 S
  have hs : 0 ≤ s := (SequenceAverages.a0_pos S).le
  have hAp := aB_pos S p
  have hScalar (x x' : Fine) (hx : Blocks.d1 x x' ≤ S.L ^ S.toDomSeq.sc p.1) :
      |h x' - h x| ≤ (t * s * aB S p) *
        ((Blocks.d1 x x' : ℝ) / (S.L : ℝ) ^ S.toDomSeq.sc p.1) ^ β := by
    let D := (Blocks.d1 x x' : ℝ)
    have hD : D ≤ aB S p := by dsimp only [aB, D]; exact_mod_cast hx
    have h := le_mul_rpow_div (by dsimp only [D]; positivity) hAp hD hβ₀ hβ₁
    refine (hLip x x').trans ((mul_le_mul_of_nonneg_left h (mul_nonneg ht hs)).trans_eq ?_)
    change t * s * (aB S p * (D / aB S p) ^ β) = t * s * aB S p * (D / aB S p) ^ β
    ring
  have he := holderNorm_smul_le S.Lpos U hβ₀.le h (J i)
    (by norm_num : 0 ≤ (1 : ℝ)) (show 0 ≤ t * s * aB S p by positivity) hm hh hScalar (hJ i)
  refine he.trans ?_
  rw [one_mul]
  exact (add_le_add (hJH i) (le_refl _)).trans_eq (by ring)

/-- The local mixed kernel has order zero and measures both the source
amplitude and its transported Hölder modulus. -/
def ClippedVectorMixedHolderKernel (T : SeqDom) (U : Config N (SequenceAverages.N0 T))
    (P : Module.End ℂ (Form1 N (SequenceAverages.N0 T))) (b d : Bool) (β σ C : ℝ) : Prop :=
  ∀ (y p : Bp T),
    ∀ (i κ ν : Fin 4) (J : Form1 N (SequenceAverages.N0 T)) (m B : ℝ), 0 ≤ m → 0 ≤ B →
      (∀ i x, aB T p ≤ (Blocks.dinf x p.1 : ℝ) → J i x = 0) →
      (∀ i x, ‖J i x‖ ≤ m) →
      (∀ i, holderNorm T.L (T.toDomSeq.sc p.1) U β (fun (_ : Unit) x => J i x) ≤ B) →
      ∀ (ζ : Site (SequenceAverages.N0 T) → ℝ) (Z₀ Zβ : ℝ), 0 ≤ Z₀ → 0 ≤ Zβ →
        BlockHolderCutoff T y β ζ Z₀ Zβ →
        let a := SequenceAverages.a0 T
        let f (x : Site (SequenceAverages.N0 T)) := (ζ x : ℂ) •
          vectorSignedDiff b (a : ℂ) U κ (P (vectorSignedDiff d (a : ℂ) U ν J)) i x
        let K := C * (Z₀ + Zβ) * Real.exp (-(σ * dB T y p)) * (B + m)
        (1 ≤ T.toDomSeq.sc y.1 →
          holderNorm T.L (T.toDomSeq.sc y.1) U β (fun (_ : Unit) x => f x) ≤ K) ∧
          ∀ x, ‖f x‖ ≤ K

private theorem holderNorm_sub_le_mixed (U : Config N (SequenceAverages.N0 S))
    (j : ℕ) (β : ℝ) (f g : Fine → Mat) :
    holderNorm S.L j U β (fun (_ : Unit) x => f x - g x) ≤
      holderNorm S.L j U β (fun (_ : Unit) x => f x) +
        holderNorm S.L j U β (fun (_ : Unit) x => g x) := by
  refine (holderNorm_le_iff (add_nonneg holderNorm_nonneg holderNorm_nonneg)).2 ?_
  intro _ x x' γ hne hd hγ
  let w := ((Blocks.d1 x x' : ℝ) / (S.L : ℝ) ^ j) ^ (-β)
  have hw : 0 ≤ w := by dsimp only [w]; positivity
  have h₁ := le_holderNorm (L := S.L) (j := j) (U := U) (β := β)
    (f := fun (_ : Unit) x => f x) () hne hd hγ
  have h₂ := le_holderNorm (L := S.L) (j := j) (U := U) (β := β)
    (f := fun (_ : Unit) x => g x) () hne hd hγ
  have he : Ad (U.hol γ) (f x' - g x') - (f x - g x) =
      (Ad (U.hol γ) (f x') - f x) - (Ad (U.hol γ) (g x') - g x) := by
    rw [Ad_sub]
    abel
  rw [he]
  exact (mul_le_mul_of_nonneg_left (norm_sub_le _ _) hw).trans
    (by rw [mul_add]; exact add_le_add h₁ h₂)

set_option maxHeartbeats 6200000 in
/-- The leading mixed term and the two cutoff errors in the local
Hölder estimate. The source-cutoff error uses the full existing
output-gradient row. -/
theorem clipped_vector_mixed_cutoff_holder
    (U : Config N (SequenceAverages.N0 S)) (P : Op) (b d : Bool)
    (hRM : 2 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    {β ρ σ Bv Bg Cg Cs Cm c Z₁ Zβ₁ Z₂ Zβ₂ t : ℝ}
    (hβ₀ : 0 < β) (hβ₁ : β ≤ 1) (hρ : 0 ≤ ρ) (hσ : 0 ≤ σ) (hσρ : σ ≤ ρ / 2)
    (hρ' : ρ ≤ 7 / 8 * dsf1 S N) (hBv : 0 ≤ Bv) (hc : 0 ≤ c)
    (hCg : 0 ≤ Cg) (hZ₁ : 0 ≤ Z₁) (hZβ₁ : 0 ≤ Zβ₁) (hZ₂ : 0 ≤ Z₂) (hZβ₂ : 0 ≤ Zβ₂)
    (ht : 0 ≤ t) (hK : ClippedVectorKernel S U P Bv Bg)
    (hMix : ClippedVectorMixedHolderKernel S U P b d β σ Cm)
    (hSrc : ClippedVectorSignedSourceHolderKernel S U P d β σ Cs)
    (hsum : ∀ y : Bp S, ∑ z : Bp S, Real.exp (-(ρ / 2 * dB S y z)) ≤ c)
    (hAd : ∀ ν x Z, ‖Ad (U ν x) Z‖ ≤ 2 * ‖Z‖ ∧ ‖Ad (U ν x)⁻¹ Z‖ ≤ 2 * ‖Z‖)
    (y p : Bp S) (hy : 1 ≤ S.toDomSeq.sc y.1)
    (ζ h : Fine → ℝ) (i κ ν : Fin 4)
    (h₁ : BlockHolderCutoff S y β (fun x => ζ x * h (x + sh b κ)) Z₁ Zβ₁)
    (h₂ : BlockHolderCutoff S y β
      (fun x => ζ x * (h (x + sh b κ) - h x) / SequenceAverages.a0 S) Z₂ Zβ₂)
    (hh : ∀ x, |h x| ≤ 1)
    (hLip : ∀ x x', |h x' - h x| ≤ t * SequenceAverages.a0 S * (Blocks.d1 x x' : ℝ))
    (hSlope : ∀ x, |h (x + sh d ν) - h x| ≤ t * SequenceAverages.a0 S)
    (J : Forms) {m B : ℝ} (hm : 0 ≤ m) (hB : 0 ≤ B) (hJ : ∀ i x, ‖J i x‖ ≤ m)
    (hJH : ∀ i, holderNorm S.L (S.toDomSeq.sc p.1) U β (fun (_ : Unit) x => J i x) ≤ B)
    (hSupp : ∀ i x, aB S p ≤ (Blocks.dinf x p.1 : ℝ) → J i x = 0) :
    let a := SequenceAverages.a0 S
    let s := a * aB S y
    let E := Real.exp (-(σ * dB S y p))
    let Q : Op := vectorSignedDiff b (a : ℂ) U κ * HL h * P
    let H := (4 * Real.sqrt N * Bv * c * S.L) *
      Real.exp (3 * ρ + σ * (16 * S.L + 2) + Real.log S.L * (8 * S.L))
    (∀ (z : Bp S) (f : Forms) (n : ℝ), 0 ≤ n → (∀ i x, ‖f i x‖ ≤ n) →
      (∀ i x, bc S.toDomSeq x ≠ z.1 → f i x = 0) →
      holderNorm S.L (S.toDomSeq.sc y.1) U β (fun (_ : Unit) x => (ζ x : ℂ) • Q f i x) ≤
        (Cg * s) * Real.exp (-(ρ * dB S y z)) * n) →
    holderNorm S.L (S.toDomSeq.sc y.1) U β (fun (_ : Unit) x => (ζ x : ℂ) •
      Q (HL h (vectorSignedDiff d (a : ℂ) U ν J)) i x) ≤
      (Cm * (Z₁ + Zβ₁) * (B + t * (a * aB S p) * m + m) +
        (Cs * (Z₂ + Zβ₂) + Z₂ * H) * s * m +
        Cg * s * c * (2 * t * m * Real.exp (σ * (8 * S.L + 2)))) * E := by
  dsimp only
  intro hRows
  let a := SequenceAverages.a0 S
  let s := a * aB S y
  let E := Real.exp (-(σ * dB S y p))
  let Q : Op := vectorSignedDiff b (a : ℂ) U κ * HL h * P
  let H := (4 * Real.sqrt N * Bv * c * S.L) *
    Real.exp (3 * ρ + σ * (16 * S.L + 2) + Real.log S.L * (8 * S.L))
  let w₁ (x : Fine) := ζ x * h (x + sh b κ)
  let w₂ (x : Fine) := ζ x * (h (x + sh b κ) - h x) / a
  let J₀ := HL h J
  let F := (a : ℂ)⁻¹ • muSrc d U ν h J
  let Jd := vectorSignedDiff d (a : ℂ) U ν J₀
  have ha := SequenceAverages.a0_pos S
  have hs := mul_pos ha (aB_pos S y)
  have hJ₀ (k : Fin 4) (x : Fine) : ‖J₀ k x‖ ≤ m := by
    change ‖(h x : ℂ) • J k x‖ ≤ _
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hh x)).trans (hJ k x)
  have hSupp₀ (k : Fin 4) (x : Fine) (hx : aB S p ≤ (Blocks.dinf x p.1 : ℝ)) : J₀ k x = 0 := by
    simp [J₀, HL_apply, hmul, hSupp k x hx]
  have hH₀ := vector_mixed_source_holder_cutoff U p h J hβ₀ hβ₁ ht hm hh hLip hJ hJH
  have hMain := (hMix y p i κ ν J₀ m _ hm
    (by have := aB_pos S p; positivity) hSupp₀ hJ₀ hH₀ w₁ Z₁ Zβ₁ hZ₁ hZβ₁ h₁).1 hy
  have hSup₂ (x : Fine) : ‖(w₂ x : ℂ) • P Jd i x‖ ≤ Z₂ * (H * s * E * m) := by
    by_cases hx : Blocks.dinf x y.1 < S.L ^ S.toDomSeq.sc y.1
    · rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul (h₂.norm_le x) (clipped_vector_signed_source_enlarged_profile U P d hRM
        hρ hσ hσρ hρ' hBv hc hK hsum (fun k x Z => (hAd k x Z).1)
        y p i ν J₀ hm hJ₀ hSupp₀ x hx) (norm_nonneg _) hZ₂
    · rw [show w₂ x = 0 from h₂.supported x (le_of_not_gt hx), Complex.ofReal_zero, zero_smul, norm_zero]
      dsimp only [H, E]
      positivity
  have hOut := hSrc y p hy i ν J₀ m hm hSupp₀ hJ₀ w₂ Z₂ Zβ₂ _ hZ₂ hZβ₂ h₂ hSup₂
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
  let W := 2 * t * m * Real.exp (σ * (8 * S.L + 2))
  have hProf := vector_enlarged_source_weight p F hRM hσ (by positivity) hFn hFs'
  have hErr := vector_weighted_holder_of_block_rows U Q y p i ζ hσ hσρ
    (show 0 ≤ Cg * s by positivity) (hsum y) hRows F (show 0 ≤ W by dsimp only [W]; positivity) hProf
  have hLead := vector_cutoff_signed_gradient_holder_leibniz U b κ i (P Jd) h ζ (S.toDomSeq.sc y.1) β
  let f (x : Fine) := (ζ x : ℂ) • Q Jd i x
  let g (x : Fine) := (ζ x : ℂ) • Q F i x
  have he : (fun (_ : Unit) x => (ζ x : ℂ) • Q (HL h (vectorSignedDiff d (a : ℂ) U ν J)) i x) =
      fun (_ : Unit) x => f x - g x := by
    funext _ x
    rw [vector_signed_source_cutoff_leibniz]
    simp only [map_sub, Pi.sub_apply, smul_sub, f, g, Jd, J₀, F]
  change holderNorm S.L (S.toDomSeq.sc y.1) U β
    (fun (_ : Unit) x => (ζ x : ℂ) • Q (HL h (vectorSignedDiff d (a : ℂ) U ν J)) i x) ≤ _
  rw [he]
  refine (holderNorm_sub_le_mixed U _ β f g).trans ((add_le_add
    (hLead.trans (add_le_add hMain hOut)) hErr).trans_eq ?_)
  dsimp only [s, W, E, dB]
  ring

set_option maxRecDepth 4200 in
set_option maxHeartbeats 8000000 in
/-- Instantiate the mixed Hölder and pointwise kernel on a retained
cube with a regular gauge agreeing on the retained links. The smallness
threshold works for every interior exponent. -/
theorem clipped_cube_vector_mixed_holder_kernel_all_exponents (b d : Bool) (G : GaugeGroup N) (hGc : IsClosed G.mats)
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
              (2 * T.L ^ T.k < SequenceAverages.N0 T) →
              ∀ β : ℝ, 0 < β → β < 1 →
              let K := mixedOutputHolderCoefficient b T α *
                (Real.sqrt N * K2g T ρ Cs (864 * Real.sqrt 8 * N * (T.L : ℝ) ^ 8) α β)
              let C := 2 * |K| * mixedSourceHolderCoefficient d T ρ α 2 (1 + 12 * T.L * α + 2)
              0 ≤ C ∧ ClippedVectorMixedHolderKernel T U P b d β (7 / 8 * ρ) C := by
  obtain ⟨m₀, hm₀, a, KoW, CW', Koₜ, Cₜ, ha, hGs⟩ :=
    clipped_cube_vector_mixed_holder_of_agree b d G hGc hG hconn L hL
  refine ⟨m₀, hm₀, a, KoW, CW', Koₜ, Cₜ, ha, ?_⟩
  intro S hSL hM hR e m' hme heM he hm hRe ΩD hD hwide U V hUV α₀ α₁ hα₀ hα₁ hα ha' q hq hsmall
  dsimp only
  intro hSize β hβ₀ hβ₁
  let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
  let α := 18 * (S.L : ℝ) ^ 2 * (α₀ + α₁)
  let ρ := dsf1 T N
  let Cs := CsV T N (dsf0 T) α (cDec T N (dsf0 T) α (etaW T N KoW CW' α) Cₜ Koₜ ρ)
  let K := mixedOutputHolderCoefficient b T α *
    (Real.sqrt N * K2g T ρ Cs (864 * Real.sqrt 8 * N * (T.L : ℝ) ^ 8) α β)
  let C := 2 * |K| * mixedSourceHolderCoefficient d T ρ α 2 (1 + 12 * T.L * α + 2)
  have hα' : 0 ≤ α := by dsimp only [α]; positivity
  have hNonneg (m B : ℝ) (hm : 0 ≤ m) (hB : 0 ≤ B) : 0 ≤ mixedSourceHolderCoefficient d T ρ α m B := by
    cases d <;> simp only [mixedSourceHolderCoefficient, Bool.false_eq_true, ite_false, ite_true, NW, Lw] <;> positivity
  refine ⟨show 0 ≤ C from mul_nonneg (by positivity) (hNonneg _ _ (by norm_num) (by positivity)), ?_⟩
  intro y p i κ ν J m B hmJ hB hJ hJn hJH ζ Z₀ Zβ hZ₀ hZβ hζ
  have hSizeY : 2 * T.L ^ T.toDomSeq.sc y.1 < SequenceAverages.N0 T := by
    exact lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right T.Lpos (T.toDomSeq.sc_le _))) hSize
  have hMod (x x' : Site (SequenceAverages.N0 T)) (hd : Blocks.d1 x x' ≤ T.L ^ T.toDomSeq.sc y.1) :
      |ζ x - ζ x'| ≤ Zβ * ((Blocks.d1 x x' : ℝ) / (T.L : ℝ) ^ T.toDomSeq.sc y.1) ^ β := by
    rw [abs_sub_comm]
    exact hζ.modulus x x' hd
  obtain ⟨hHolder, hSup⟩ := hGs S hSL hM hR hme heM he hm hRe hD hwide U V hUV α₀ α₁ hα₀ hα₁ hα ha'
    q hq hsmall y p hSizeY i κ ν J m B hmJ hB hJ hJn ζ β Zβ Z₀ hβ₀ hβ₁ hZβ hZ₀ hJH
    hζ.supported hζ.norm_le hMod
  let M := mixedSourceHolderCoefficient d T ρ α (2 * m) (B + 12 * T.L * α * m + 2 * m)
  let M₁ := mixedSourceHolderCoefficient d T ρ α 2 (1 + 12 * T.L * α + 2)
  let E := Real.exp (-(7 / 8 * ρ * dB T y p))
  have hM : 0 ≤ M := hNonneg _ _ (by positivity) (by positivity)
  have hM₁ : M ≤ M₁ * (B + m) := by
    have hF : m ≤ B + m := by linarith only [hB]
    have hH : B ≤ B + m := by linarith only [hmJ]
    have hMul : B + 12 * (T.L : ℝ) * α * m + 2 * m ≤ (1 + 12 * T.L * α + 2) * (B + m) := by
      have hh := mul_le_mul_of_nonneg_left hF (by positivity : 0 ≤ 12 * (T.L : ℝ) * α)
      nlinarith only [hh, hH, hF]
    calc
      _ ≤ mixedSourceHolderCoefficient d T ρ α (2 * (B + m)) ((1 + 12 * T.L * α + 2) * (B + m)) := by
        cases d <;> simp only [M, mixedSourceHolderCoefficient, Bool.false_eq_true, ite_false, ite_true, NW, Lw] <;> gcongr
      _ = _ := by cases d <;> simp only [M₁, mixedSourceHolderCoefficient, Bool.false_eq_true, ite_false, ite_true, NW, Lw] <;> ring
  have hBound : 2 * (K * (Zβ + Z₀) * E * M) ≤ C * (Z₀ + Zβ) * E * (B + m) := by
    calc
      _ ≤ 2 * (|K| * (Zβ + Z₀) * E * M) := by gcongr <;> exact le_abs_self K
      _ ≤ 2 * (|K| * (Zβ + Z₀) * E * (M₁ * (B + m))) := by gcongr
      _ = _ := by dsimp only [C, M₁]; ring
  have hEq : 2 * (mixedOutputHolderCoefficient b T α * (Zβ + Z₀) *
      (Real.sqrt N * K2g T ρ Cs (864 * Real.sqrt 8 * N * (T.L : ℝ) ^ 8) α β) *
      Real.exp (-(7 / 8 * ρ * T.dF y.1 p.1)) * M) =
      2 * (K * (Zβ + Z₀) * E * M) := by
    dsimp only [K, E, dB]
    ring
  refine ⟨fun hy => (hHolder hy).trans ?_, fun x => (hSup x).trans ?_⟩
  all_goals exact hEq.le.trans hBound

/-- Instantiate the mixed Hölder and pointwise kernel on a retained
cube with a regular gauge agreeing on the retained links. -/
theorem clipped_cube_vector_mixed_holder_kernel_of_agree (b d : Bool) (G : GaugeGroup N) (hGc : IsClosed G.mats)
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
              (2 * T.L ^ T.k < SequenceAverages.N0 T) →
              let K := mixedOutputHolderCoefficient b T α *
                (Real.sqrt N * K2g T ρ Cs (864 * Real.sqrt 8 * N * (T.L : ℝ) ^ 8) α β)
              let C := 2 * |K| * mixedSourceHolderCoefficient d T ρ α 2 (1 + 12 * T.L * α + 2)
              0 ≤ C ∧ ClippedVectorMixedHolderKernel T U P b d β (7 / 8 * ρ) C := by
  obtain ⟨m₀, hm₀, a, KoW, CW', Koₜ, Cₜ, ha, hKernel⟩ :=
    clipped_cube_vector_mixed_holder_kernel_all_exponents b d G hGc hG hconn L hL
  refine ⟨m₀, hm₀, a, KoW, CW', Koₜ, Cₜ, ha, ?_⟩
  intro S hSL hM hR e m' hme heM he hm hRe ΩD hD hwide U V hUV α₀ α₁ hα₀ hα₁ hα ha' q hq hsmall
  dsimp only
  intro hSize
  exact hKernel S hSL hM hR hme heM he hm hRe hD hwide U V hUV α₀ α₁ hα₀ hα₁ hα ha'
    q hq hsmall hSize β hβ₀ hβ₁

/-- A bounded Hölder test on the enlarged block is at least one on
the determining block. It lets the mixed cutoff kernel control
ordinary site values, including on a one-site block. -/
theorem block_holder_cutoff_peak (y : Bp S) {β : ℝ} (hβ₀ : 0 < β) (hβ₁ : β ≤ 1) :
    ∃ ζ : Fine → ℝ, BlockHolderCutoff S y β ζ 2 2 ∧
      ∀ x ∈ Blk S.toDomSeq (S.toDomSeq.sc y.1) y.1, 1 ≤ ζ x := by
  let s := aB S y
  let d (x : Fine) := (Blocks.dinf x y.1 : ℝ)
  let ζ (x : Fine) := 2 * max (1 - d x / s) 0
  have hs : 0 < s := aB_pos S y
  have hd (x : Fine) : 0 ≤ d x := by dsimp only [d]; positivity
  have hsupp (x : Fine) (hx : S.L ^ S.toDomSeq.sc y.1 ≤ Blocks.dinf x y.1) : ζ x = 0 := by
    have h : s ≤ d x := by dsimp only [s, d, aB]; exact_mod_cast hx
    have h' : 1 ≤ d x / s := (le_div_iff₀ hs).2 (by simpa only [one_mul] using h)
    dsimp only [ζ]
    rw [max_eq_right (sub_nonpos.mpr h'), mul_zero]
  have hsup (x : Fine) : |ζ x| ≤ 2 := by
    have h0 : 0 ≤ ζ x := by dsimp only [ζ]; exact mul_nonneg (by norm_num) (le_max_right _ _)
    rw [abs_of_nonneg h0]
    exact mul_le_of_le_one_right (by norm_num) (max_le (sub_le_self _ (div_nonneg (hd x) hs.le)) (by norm_num))
  have hMod (x x' : Fine) (hxx : Blocks.d1 x x' ≤ S.L ^ S.toDomSeq.sc y.1) :
      |ζ x' - ζ x| ≤ 2 * ((Blocks.d1 x x' : ℝ) / aB S y) ^ β := by
    have hTri₁ : d x' ≤ d x + (Blocks.d1 x x' : ℝ) := by
      have hT := Blocks.dinf_triangle x' x y.1
      rw [Blocks.dinf_comm x' x] at hT
      dsimp only [d]
      exact_mod_cast (hT.trans (by have := Blocks.dinf_le_d1 x x'; omega))
    have hTri₂ : d x ≤ d x' + (Blocks.d1 x x' : ℝ) := by
      have hT := Blocks.dinf_triangle x x' y.1
      dsimp only [d]
      exact_mod_cast (hT.trans (by have := Blocks.dinf_le_d1 x x'; omega))
    have hAbs : |d x' - d x| ≤ (Blocks.d1 x x' : ℝ) :=
      abs_le.mpr ⟨by linarith only [hTri₂], by linarith only [hTri₁]⟩
    have hR : (Blocks.d1 x x' : ℝ) ≤ s := by dsimp only [s, aB]; exact_mod_cast hxx
    have hPow := le_mul_rpow_div (d := (Blocks.d1 x x' : ℝ)) (by positivity) hs hR hβ₀ hβ₁
    have hPow' : (Blocks.d1 x x' : ℝ) / s ≤ ((Blocks.d1 x x' : ℝ) / s) ^ β := by
      refine (div_le_iff₀ hs).2 ?_
      rwa [mul_comm]
    dsimp only [ζ]
    rw [← mul_sub, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    refine (abs_max_sub_max_le_abs (1 - d x' / s) (1 - d x / s) 0).trans ?_
    have hEq : (1 - d x' / s) - (1 - d x / s) = -(d x' - d x) / s := by ring
    rw [hEq, abs_div, abs_neg, abs_of_pos hs]
    exact (div_le_div_of_nonneg_right hAbs hs.le).trans hPow'
  refine ⟨ζ, ⟨hsupp, hsup, hMod⟩, ?_⟩
  intro x hx
  have hHalf : Blocks.dinf x y.1 ≤ Blocks.half S.L (S.toDomSeq.sc y.1) := by
    exact Finset.sup_le fun k _ => by
      have h := SmallFieldBlocks.cd_le_of_mem (S := S.toDomSeq) hx k
      exact h
  have hId : (2 * (Blocks.half S.L (S.toDomSeq.sc y.1) : ℝ) + 1) = s := by
    dsimp only [s, aB]
    exact_mod_cast Blocks.two_half_add_one S.L_odd (S.toDomSeq.sc y.1)
  have hHalf' : 2 * d x ≤ s := by
    have h := (show (Blocks.dinf x y.1 : ℝ) ≤ Blocks.half S.L (S.toDomSeq.sc y.1) by exact_mod_cast hHalf)
    dsimp only [d]
    linarith only [h, hId]
  have hDiv : d x / s ≤ 1 / 2 := (div_le_iff₀ hs).2 (by linarith only [hHalf'])
  exact (by linarith only [hDiv] : 1 ≤ 2 * (1 - d x / s)).trans
    (mul_le_mul_of_nonneg_left (le_max_left _ _) (by norm_num))

end WalkLocal
end CoreLean
