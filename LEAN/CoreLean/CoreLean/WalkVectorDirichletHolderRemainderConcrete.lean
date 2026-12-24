module

public import CoreLean.WalkVectorDirichletHolderRemainder

@[expose] public section

/-! The component estimates for the transposed remainder Hölder row. -/

namespace CoreLean
namespace WalkLocal

open Lattices SeqDom WalkBridge PartitionUnity SmallFieldBlocks SmallFieldDecay SFBounds
  SequenceOperators CompressedInverse BlockCalc Transports SFBox SFBox.SeqDomBox
open scoped Matrix.Norms.L2Operator

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} (hG : G.LieInput)
variable {S : SeqDom} (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R)
variable {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)
variable {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD)

local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => Matˣ
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Op" => Module.End ℂ Forms
local notation "Scalar" => Module.End ℂ (Fine → Mat)

/-- The uniform transposed remainder cutoff coefficient. The projection
coefficients have the physical fine-spacing factor removed. -/
noncomputable def vectorTransposedRemainderHolderCoefficient (L N : ℕ)
    (ρ σ γ C₁ C₂ Bv Bg Bₛ A Z₀ Zβ c cₛ K bI bO bQ : ℝ) : ℝ :=
  let l := (L : ℝ)
  let k₁ := 776 * max C₁ 3 * l + 3
  let k₂ := (1000 * C₂ + 6000000 * max C₁ 3 ^ 2) * l ^ 2
  let B₀ := 4 * k₂ * l ^ 2 +
    ((120 + 504 * ((N : ℝ) * Real.sqrt N)) * (1 / 48) + 768 * N * K ^ 2 * l) * k₁ * l
  let cV := vectorValueHolderFactorConstant L N C₁ ρ Bv Bg A Z₀ Zβ
  let zβ := Zβ + Z₀ * (k₁ * l)
  let cD := (4 * Real.sqrt N * Bv * c * l) *
    Real.exp (3 * ρ + (2 * σ) * (16 * l + 2) + Real.log l * (8 * l))
  let e₀ := 12 * (Bₛ * (Z₀ + zβ) + Z₀ * cD) * (k₁ * l) * cₛ * Real.exp (2 * σ * (8 * l + 2)) +
    cV * l ^ 2 * c * B₀ * Real.exp (σ * (16 * l + 4))
  let K₁ := k₁ * l ^ 2 * (Real.exp γ / (γ / 2))
  let c₁ := cV * l ^ 2 * c * (c * l ^ 4 * (bQ * K₁ * Real.exp (4 * γ) * 4))
  let p₁ := 16 * cV * l ^ 2 * c * (bI + bO * (8 * l ^ 3 / (2 * ρ)))
  48 * (N : ℝ) * (e₀ + p₁ + c₁)
/-- The transposed remainder Hölder row follows from the local
regular gauges, Green kernels and order-minus-two projection bounds.
Its coefficient is uniform in the source block and has the
inverse-large-block factor. -/
theorem vector_dirichlet_transposed_remainder_holder
    (U : Config N (SequenceAverages.N0 S)) (hU : ∀ i x, U i x ∈ G.complexified)
    (hAd : ∀ j x Z, ‖Ad (U j x) Z‖ ≤ 2 * ‖Z‖ ∧ ‖Ad (U j x)⁻¹ Z‖ ≤ 2 * ‖Z‖)
    (hM3 : 3 ≤ S.mM) (hML : 12 * S.L ^ 2 ≤ S.L ^ S.mM)
    (hMout : 6 * S.L + 12 ≤ S.L ^ S.mM)
    (hRM : 2 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (hn : ∀ l, 4 * SequenceAverages.hS S + 4 ≤ MultiscaleAverages.nn (SequenceAverages.hS S) S.mT S.k l)
    (hFine : 1 < SequenceAverages.N0 S) (hW : WideDom S (S.ef ⁻¹' ΩD))
    {β ρ σ γ α C₁ C₂ Bv Bg Bₛ A Z₀ Zβ c cₛ K bI bO bQ : ℝ}
    (hβ₀ : 0 < β) (hβ₁ : β ≤ 1) (hρ : 0 < ρ) (hσ : 0 ≤ σ) (hσρ : σ ≤ ρ / 8)
    (hγ : 0 < γ) (hγρ : γ ≤ ρ / 2)
    (hγε : Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ) ≤ γ / 2)
    (hα : 0 ≤ α) (hα' : α ≤ 1 / 512) (hω : 10 * α * (S.L : ℝ) ≤ 1 / 48)
    (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hBv : 0 ≤ Bv) (hBg : 0 ≤ Bg) (hBₛ : 0 ≤ Bₛ)
    (hA : 1 ≤ A) (hZ₀ : 0 ≤ Z₀) (hZβ : 0 ≤ Zβ) (hc : 0 ≤ c) (hcₛ : 0 ≤ cₛ)
    (hK : 0 ≤ K) (hbI : 0 ≤ bI) (hbO : 0 ≤ bO) (hbQ : 0 ≤ bQ)
    (hLip : ∀ x z, |prof x - prof z| ≤ C₁ * |x - z|)
    (hSecond : ∀ x a b, |prof (x + a + b) - prof (x + a) - prof (x + b) + prof x| ≤ C₂ * (|a| * |b|))
    (y : Bp S) (hy : 1 ≤ S.toDomSeq.sc y.1) (hTrans : VectorBlockTransports S U y A)
    (hRate : σ ≤ (ρ - 2 * (Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ))) / 2)
    (hsum : ∑ z : Bp S, Real.exp (-((ρ - 2 * (Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ))) /
      2 * dB S y z)) ≤ c)
    (ζ : Fine → ℝ) (hζ : BlockHolderCutoff S y β ζ Z₀ Zβ) :
    let D := S.ef ⁻¹' ΩD
    let P : Op := piF1 hG D
    let V := vectorDirichletFactorT hG hM hR hme heM hD U
    let M := (S.L : ℝ) ^ S.mM
    let Ps := PsD S hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 D
    (∀ κ ν : Fin 4, BB (aB S) (dB S) (DfwL S U κ * Ps * DbwL S U ν : Scalar)
      (nrmB S) (nrmB S) Finset.univ Finset.univ bO (-2) (2 * ρ)) →
    (∀ q ∈ holderCutoffCubes hM hR y, ∀ hq : (toDomainsDirichlet S hM hR hD).InD q,
      let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
      let Dq := scalarCubeDir (S := S) hM hR hme heM hD q
      let F := vectorCubeGreen hM hR hme heM hD hG U q
      let Psl : Scalar := PsD T hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 Dq
      let Q : Op := vectorDirichletDP hG T U Dq
      let I := inF hM hR (q := q)
      let O := ptsB hM hR q
      let ε := Real.log T.L / ((T.R * T.L ^ T.mM : ℕ) : ℝ)
      18 * (T.L : ℝ) ≤ ((T.R * T.L ^ T.mM : ℕ) : ℝ) ∧
      ρ ≤ 7 / 8 * dsf1 T N ∧ ClippedVectorKernel T U F Bv Bg ∧
      ClippedVectorSignedSourceHolderKernel T U F false β (2 * σ) Bₛ ∧
      2 * ε ≤ ρ / 8 ∧ σ ≤ (ρ - 2 * ε) / 2 ∧
      (∀ y : Bp T, ∑ z : Bp T, Real.exp (-(ρ / 16 * dB T y z)) ≤ c) ∧
      (∀ p : Bp T, ∑ z : Bp T, Real.exp (-(σ * dB T p z)) ≤ cₛ) ∧
      BB (aB T) (dB T) Q (nrmB1 T) (nrmB1 T) Finset.univ Finset.univ
        ((SequenceAverages.a0 T ^ 2)⁻¹ * bQ) (-2) ρ ∧
      (∀ κ ν : Fin 4, BB (aB S) (dB S)
        (fun f => hmul (blkI S O) ((DfwL S U κ * (Ps - Psl) * DbwL S U ν : Scalar)
          (hmul (blkI S I) f))) (nrmB S) (nrmB S) O I (bI / M) (-2) ρ) ∧
      WideDom T Dq ∧
      (∀ (f : Form1 N (SequenceAverages.N0 T)) (w : ℕ × Site (SequenceAverages.N0 T) × Fin 4),
        w ∈ QB T → ‖Qat T U f w‖ ≤ K * (((T.L : ℝ) ^ w.1) ^ 4)⁻¹ *
          ∑ b ∈ Bq T w.1 w.2.1 w.2.2, ‖f b.2 b.1‖) ∧
      (∃ X : Forms, ∃ g : Fine → GLN, RegFieldOn T Dq X α ∧
        (∀ z, (g z : Mat) ∈ Matrix.unitaryGroup (Fin N) ℂ) ∧
        ∀ μ z, z ∈ nearD T Dq → U μ z = (cfgX X).gauge g μ z)) →
    let b := vectorTransposedRemainderHolderCoefficient S.L N ρ σ γ C₁ C₂ Bv Bg Bₛ A Z₀ Zβ c cₛ K bI bO bQ
    ∀ (p : Bp S) (J : Forms) (m : ℝ), 0 ≤ m →
      (∀ i x, ‖J i x‖ ≤ m) → (∀ i x, bc S.toDomSeq x ≠ p.1 → J i x = 0) →
      ∀ i : Fin 4,
      holderNorm S.L (S.toDomSeq.sc y.1) U β
        (fun (_ : Unit) x => (ζ x : ℂ) • ((∑ q, P * V q * P : Op) J) i x) ≤
        (b / M) * Real.exp (-(σ * dB S y p)) * m := by
  classical
  dsimp only
  intro hP hData
  let D := S.ef ⁻¹' ΩD
  let P : Op := piF1 hG D
  let V := vectorDirichletFactorT hG hM hR hme heM hD U
  let a := SequenceAverages.a0 S
  let l : ℝ := S.L
  let M := l ^ S.mM
  let k₁ := 776 * max C₁ 3 * l + 3
  let k₂ := (1000 * C₂ + 6000000 * max C₁ 3 ^ 2) * l ^ 2
  let B₀ := 4 * k₂ * l ^ 2 +
    ((120 + 504 * ((N : ℝ) * Real.sqrt N)) * (10 * α * l) + 768 * N * K ^ 2 * l) * k₁ * l
  let cV := vectorValueHolderFactorConstant S.L N C₁ ρ Bv Bg A Z₀ Zβ
  let zβ := Zβ + Z₀ * (k₁ * l)
  let cD := (4 * Real.sqrt N * Bv * c * l) *
    Real.exp (3 * ρ + (2 * σ) * (16 * l + 2) + Real.log l * (8 * l))
  let B := cV * l ^ 2 * c * (4 * a ^ 2)
  let e₀ := 12 * (Bₛ * (Z₀ + zβ) + Z₀ * cD) * (k₁ * l) * cₛ * Real.exp (2 * σ * (8 * l + 2)) +
    cV * l ^ 2 * c * B₀ * Real.exp (σ * (16 * l + 4))
  let i₀ := 4 * ‖(a : ℂ)⁻¹‖ ^ 2 * bI
  let o₀ := 4 * ‖(a : ℂ)⁻¹‖ ^ 2 * (bO * (8 * l ^ 3 / (2 * ρ)))
  let K₀ := k₁ * l ^ 2 * (Real.exp γ / (γ - Real.log l / ((S.R * S.L ^ S.mM : ℕ) : ℝ)))
  let c₀ := cV * l ^ 2 * c * (c * l ^ 4 * (bQ * K₀ * Real.exp (4 * γ) * 4))
  let K₁ := k₁ * l ^ 2 * (Real.exp γ / (γ / 2))
  let c₁ := cV * l ^ 2 * c * (c * l ^ 4 * (bQ * K₁ * Real.exp (4 * γ) * 4))
  let p₁ := 16 * cV * l ^ 2 * c * (bI + bO * (8 * l ^ 3 / (2 * ρ)))
  let Bmax := 4 * k₂ * l ^ 2 +
    ((120 + 504 * ((N : ℝ) * Real.sqrt N)) * (1 / 48) + 768 * N * K ^ 2 * l) * k₁ * l
  let e₁ := 12 * (Bₛ * (Z₀ + zβ) + Z₀ * cD) * (k₁ * l) * cₛ * Real.exp (2 * σ * (8 * l + 2)) +
    cV * l ^ 2 * c * Bmax * Real.exp (σ * (16 * l + 4))
  have hBmax : B₀ ≤ Bmax := by
    dsimp only [B₀, Bmax]
    have hh : 10 * α * l ≤ 1 / 48 := hω
    gcongr
  have hA₀ := zero_le_one.trans hA
  have hγS : Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ) < γ := by
    linarith only [hγε, hγ]
  have hgap := sub_pos.mpr hγS
  have ha : 0 < a := SequenceAverages.a0_pos S
  have hl : 0 < l := by dsimp only [l]; exact_mod_cast S.Lpos
  have hM₀ : 0 < M := pow_pos hl _
  have hV₀ : 0 ≤ cV := by dsimp only [cV, vectorValueHolderFactorConstant]; positivity
  have hE : e₀ ≤ e₁ := by dsimp only [e₀, e₁]; gcongr
  have he₀ : 0 ≤ e₀ := by dsimp only [e₀, B₀, k₁, k₂, zβ, cD]; positivity
  have hi₀ : 0 ≤ i₀ := by dsimp only [i₀]; positivity
  have ho₀ : 0 ≤ o₀ := by dsimp only [o₀]; positivity
  have hK₀ : 0 ≤ K₀ := by dsimp only [K₀, k₁]; positivity
  have hc₀ : 0 ≤ c₀ := by dsimp only [c₀]; positivity
  have hKcmp : K₀ ≤ K₁ := by
    dsimp only [K₀, K₁]
    have hDenom : γ / 2 ≤ γ - Real.log l / ((S.R * S.L ^ S.mM : ℕ) : ℝ) := by
      dsimp only [l]
      linarith only [hγε]
    exact mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_left (Real.exp_pos γ).le (by linarith only [hγ]) hDenom)
      (by dsimp only [k₁]; positivity)
  have hcCmp : c₀ ≤ c₁ := by
    dsimp only [c₀, c₁]
    gcongr
  have hPCancel : B * (i₀ + o₀) = p₁ := by
    have hCancel : a ^ 2 * ‖(a : ℂ)⁻¹‖ ^ 2 = 1 := by
      rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha,
        ← mul_pow, mul_inv_cancel₀ ha.ne', one_pow]
    calc
      _ = (a ^ 2 * ‖(a : ℂ)⁻¹‖ ^ 2) * p₁ := by dsimp only [B, i₀, o₀, p₁]; ring
      _ = _ := by rw [hCancel, one_mul]
  intro p J m hm hJ hSrc i
  have hLink (ν x Z) := (hAd ν x Z).2
  have hMain := vector_dirichlet_transposed_remainder_holder_of_kernels hG hM hR hme heM hD
    U hU hM3 hMout hRM hW hβ₀ hβ₁ hρ.le hσ (by linarith) hC₁ hBv hBg hA hZ₀ hZβ hc
    he₀ hi₀ ho₀ hc₀ hLip hLink y p hy hTrans hRate hsum ζ hζ i J m hm hJ hSrc
  dsimp only at hMain
  refine (hMain ?_).trans ?_
  · intro q hqY hq
    obtain ⟨hRMT, hρT, hFT, hKH, hε₂, hRateT, hsumT, hsumP, hQ, hI, hWT, hQat, X, g, hX, hg, hAgree⟩ :=
      hData q hqY hq
    let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
    have hRMt : 2 * (T.L : ℝ) ≤ ((T.R * T.L ^ T.mM : ℕ) : ℝ) := by linarith
    refine ⟨hRMt, hρT, hFT, ?_, ?_, ?_, ?_⟩
    · have he := vector_dirichlet_projection_difference_BB hM hR hme heM hD hG U q hq
        (ptsB hM hR q) (inF hM hR (q := q)) (div_nonneg hbI hM₀.le) hI
      change BB (aB S) (dB S) _ (nrmB1 S) (nrmB1 S) (ptsB hM hR q)
        (inF hM hR (q := q)) (i₀ / M) (-2) ρ
      rw [show i₀ / M = 4 * ‖(a : ℂ)⁻¹‖ ^ 2 * (bI / M) by dsimp only [i₀]; ring]
      exact BB_congr (fun f => by
        funext i x
        rfl) he
    · have he := vector_dirichlet_exterior_projection_BB hG hM hR hD q hq hMout U hbO
        (show 0 < 2 * ρ by positivity) hP
      simpa only [o₀, mul_div_assoc, show 2 * ρ / 2 = ρ by ring] using he
    · intro f n hn₀ hf hSrc₀
      have hsum₂ (z : Bp T) : ∑ w : Bp T, Real.exp (-(ρ / 2 * dB T z w)) ≤ c := by
        refine (Finset.sum_le_sum fun w _ => Real.exp_le_exp.mpr ?_).trans (hsumT z)
        exact neg_le_neg (mul_le_mul_of_nonneg_right (by linarith) (dB_nonneg T z w))
      have hsumₑ (z : Bp T) : ∑ w : Bp T, Real.exp (-((ρ -
          2 * (Real.log T.L / ((T.R * T.L ^ T.mM : ℕ) : ℝ))) / 2 * dB T z w)) ≤ c := by
        refine (Finset.sum_le_sum fun w _ => Real.exp_le_exp.mpr ?_).trans (hsumT z)
        exact neg_le_neg (mul_le_mul_of_nonneg_right (by linarith only [hε₂, hρ.le]) (dB_nonneg T z w))
      have he := vector_dirichlet_transposed_elliptic_holder_original hM hR hme heM hD q hG hq
        hM3 hML hRM hn hFine U f hn₀ hK hf hAd hC₁ hLip hC₂ hSecond hα hα' hω
        hβ₀ hβ₁ hρ.le hσ hBv hBg hA hZ₀ hZβ (by linarith only [hσρ, hρ.le]) hBₛ hc
        y p hy hqY ζ hζ i hTrans hSrc₀ X g hg hRMT hWT hX hAgree hQat hKH hsum₂ hsumP
        hρT hFT hRateT hsumₑ
      refine he.trans_eq ?_
      dsimp only [e₀, M, l, cV, zβ, k₁, k₂, B₀, cD]
      ring
    · intro hp f n hn₀ hf hSrc₀
      have hbQ₀ : 0 ≤ (a ^ 2)⁻¹ * bQ := by positivity
      have he := vector_dirichlet_transposed_projection_commutator_holder_original hG hM hR hme heM hD
        q hq U f hBv hBg hbQ₀ hn₀ hf hρ.le hγ.le hγρ hc hC₁ hLip hγS hM3
        hβ₀ hβ₁ hA hZ₀ hZβ hLink y p hqY hp ζ i hζ hTrans hSrc₀ hρT hFT hε₂ hsumT hQ hRMt
      refine he.trans ?_
      have hDcmp : Real.exp (-(ρ / 8 * dB S y p)) ≤ Real.exp (-(σ * dB S y p)) :=
        Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right hσρ (dB_nonneg S y p)))
      let B' := cV * l ^ 2 * c * (c * l ^ 4 * (bQ * (K₀ / M) * Real.exp (4 * γ) * (4 * n)))
      have hCancel : a ^ 2 * (a ^ 2)⁻¹ = 1 := mul_inv_cancel₀ (pow_ne_zero _ ha.ne')
      calc
        _ = (a ^ 2 * (a ^ 2)⁻¹) * (B' * Real.exp (-(ρ / 8 * dB S y p))) := by
          dsimp only [B', K₀, M, l, k₁, cV, a]
          ring
        _ = B' * Real.exp (-(ρ / 8 * dB S y p)) := by rw [hCancel, one_mul]
        _ ≤ B' * Real.exp (-(σ * dB S y p)) := mul_le_mul_of_nonneg_left hDcmp (by dsimp only [B']; positivity)
        _ = _ := by dsimp only [B', c₀]; ring
  · change 48 * (N : ℝ) * ((e₀ + B * (i₀ + o₀) + c₀) / M) *
        Real.exp (-(σ * dB S y p)) * m ≤ _
    rw [hPCancel]
    calc
      _ ≤ 48 * (N : ℝ) * ((e₁ + p₁ + c₁) / M) *
          Real.exp (-(σ * dB S y p)) * m := by gcongr
      _ = _ := by
        dsimp only [vectorTransposedRemainderHolderCoefficient, e₁, p₁, c₁, cV, zβ, cD,
          Bmax, K₁, k₁, k₂, M, l]
        ring

end WalkLocal
end CoreLean
