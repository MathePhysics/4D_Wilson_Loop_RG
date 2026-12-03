import CoreLean.WalkClippedVectorSourceHolder

/-! The two cutoff terms for a signed source difference in the Hölder norm. -/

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

/-- The physical cutoff commutator on the source is bounded by the
cutoff slope and is supported on the translated input sites. -/
theorem vector_signed_source_slope_bound (U : Config N (SequenceAverages.N0 S))
    (d : Bool) (ν : Fin 4) (h : Fine → ℝ) (J : Forms) (P₀ : Set Fine)
    {m t : ℝ} (hm : 0 ≤ m) (ht : 0 ≤ t)
    (hJ : ∀ i x, ‖J i x‖ ≤ m) (hSrc : SuppIn P₀ J)
    (hSlope : ∀ x, |h (x + sh d ν) - h x| ≤ t * SequenceAverages.a0 S)
    (hAd : ∀ i x Z, ‖Ad (U i x) Z‖ ≤ 2 * ‖Z‖ ∧ ‖Ad (U i x)⁻¹ Z‖ ≤ 2 * ‖Z‖) :
    let a := SequenceAverages.a0 S
    let f := (a : ℂ)⁻¹ • muSrc d U ν h J
    (∀ i x, ‖f i x‖ ≤ 2 * t * m) ∧ SuppIn {x | x + sh d ν ∈ P₀} f := by
  let a := SequenceAverages.a0 S
  have ha := SequenceAverages.a0_pos S
  have hT (i : Fin 4) (x : Fine) : ‖Tsh d U ν (J i) x‖ ≤ 2 * m := by
    cases d
    · change ‖Ad (U ν (x - unit _ ν))⁻¹ (J i (x - unit _ ν))‖ ≤ _
      exact ((hAd ν _ _).2).trans (mul_le_mul_of_nonneg_left (hJ i _) (by norm_num))
    · change ‖Ad (U ν x) (J i (x + unit _ ν))‖ ≤ _
      exact ((hAd ν _ _).1).trans (mul_le_mul_of_nonneg_left (hJ i _) (by norm_num))
  constructor
  · intro i x
    simp only [Pi.smul_apply, muSrc, hmul, norm_smul, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg ha.le, Real.norm_eq_abs]
    refine (mul_le_mul_of_nonneg_left (mul_le_mul (hSlope x) (hT i x) (norm_nonneg _)
      (mul_nonneg ht ha.le)) (inv_nonneg.mpr ha.le)).trans_eq ?_
    change a⁻¹ * (t * a * (2 * m)) = 2 * t * m
    calc
      _ = (a⁻¹ * a) * (2 * t * m) := by ring
      _ = _ := by rw [inv_mul_cancel₀ ha.ne', one_mul]
  · intro i x hx
    have hw := Tsh_eq_zero d U ν (J i) x (hSrc i _ hx)
    simp [Pi.smul_apply, muSrc, hmul, hw]

set_option maxHeartbeats 2400000 in
-- Apply the value and modulus rows at the same physical block scale.
/-- The value contribution after a source cutoff commutator. -/
theorem clipped_vector_value_cutoff_holder_row (U : Config N (SequenceAverages.N0 S)) (P : Op)
    (hRM : 2 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    {β ρ Bv Bg A Z₀ Zβ : ℝ} (hβ₀ : 0 < β) (hβ₁ : β ≤ 1)
    (hρ : 0 ≤ ρ) (hρ' : ρ ≤ 7 / 8 * dsf1 S N) (hBv : 0 ≤ Bv) (hBg : 0 ≤ Bg)
    (hA : 1 ≤ A) (hZ₀ : 0 ≤ Z₀) (hZβ : 0 ≤ Zβ)
    (hK : ClippedVectorKernel S U P Bv Bg)
    (hLink : ∀ ν x Z, ‖Ad (U ν x)⁻¹ Z‖ ≤ 2 * ‖Z‖)
    (y p : Bp S) (hTrans : VectorBlockTransports S U y A)
    (ζ : Fine → ℝ) (hζ : BlockHolderCutoff S y β ζ Z₀ Zβ)
    (i : Fin 4) (J : Forms) {m : ℝ} (hm : 0 ≤ m) (hJ : ∀ i x, ‖J i x‖ ≤ m)
    (hSupp : SuppIn (↑(block(p.1)) : Set Fine) J) :
    let a := SequenceAverages.a0 S
    let s := a * aB S y
    let ε := Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ)
    let E := Real.exp (-(ρ * S.dF y.1 p.1))
    let V := 2 * Real.sqrt N * Bv * Real.exp (2 * ρ)
    let G := 2 * Real.sqrt N * Bg * Real.exp (2 * ρ)
    let M := V * (S.L : ℝ) ^ 2 * Real.exp (2 * (ε * (8 * S.L)) + ρ * (8 * S.L))
    let C := A * (G * (2 * S.L) * Real.exp (ρ * (S.L + 2))) *
      S.L * Real.exp (ε * (8 * S.L) + ρ * (8 * S.L + 2))
    holderNorm S.L (S.toDomSeq.sc y.1) U β (fun (_ : Unit) x => (ζ x : ℂ) • P J i x) ≤
      (Z₀ * C + A * Zβ * M) * s ^ 2 * E * m := by
  let a := SequenceAverages.a0 S
  let s := a * aB S y
  let ε := Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ)
  let E := Real.exp (-(ρ * S.dF y.1 p.1))
  let V := 2 * Real.sqrt N * Bv * Real.exp (2 * ρ)
  let G := 2 * Real.sqrt N * Bg * Real.exp (2 * ρ)
  let M := V * (S.L : ℝ) ^ 2 * Real.exp (2 * (ε * (8 * S.L)) + ρ * (8 * S.L))
  let C := A * (G * (2 * S.L) * Real.exp (ρ * (S.L + 2))) *
    S.L * Real.exp (ε * (8 * S.L) + ρ * (8 * S.L + 2))
  have hA₀ := zero_le_one.trans hA
  have hM : 0 ≤ M * s ^ 2 * E * m := by dsimp only [M, V, E]; positivity
  have hC : 0 ≤ C * s ^ 2 * E * m := by dsimp only [C, G, E]; positivity
  obtain ⟨hValue, -, hMod⟩ := clipped_vector_holder_value_profile U P hRM hβ₀ hβ₁ hρ hρ'
    hBv hBg hA₀ hK hLink y p hTrans J hm hJ hSupp
  have hHolder := vector_cutoff_holder_le_of_local U y (P J) ζ hA hM hC hZ₀ hZβ hTrans
    hζ.supported hζ.norm_le hζ.modulus hValue hMod
  have hComponent : holderNorm S.L (S.toDomSeq.sc y.1) U β (fun (_ : Unit) x => (ζ x : ℂ) • P J i x) ≤
      holderNorm S.L (S.toDomSeq.sc y.1) U β (fun j x => (ζ x : ℂ) • P J j x) := by
    refine (holderNorm_le_iff holderNorm_nonneg).2 ?_
    intro _ x x' γ hne hd hγ
    exact le_holderNorm (L := S.L) (j := S.toDomSeq.sc y.1) (U := U) (β := β)
      (f := fun j x => (ζ x : ℂ) • P J j x) i hne hd hγ
  refine (hComponent.trans hHolder).trans_eq ?_
  change Z₀ * (C * s ^ 2 * E * m) + A * Zβ * (M * s ^ 2 * E * m) = _
  ring

/-- The source derivative of a two-sided cutoff Green factor is bounded
by the source-gradient row and the value row at the cutoff slope. -/
theorem vector_signed_source_cutoff_holder_split (U : Config N (SequenceAverages.N0 S)) (P : Op)
    (d : Bool) (a : ℂ) (ν i : Fin 4) (j : ℕ) (β : ℝ) (ζ h : Fine → ℝ) (J : Forms) :
    let z (x : Fine) := ζ x * h x
    let v := P (vectorSignedDiff d a U ν (HL h J))
    let w := P (a⁻¹ • muSrc d U ν h J)
    holderNorm S.L j U β
      (fun (_ : Unit) x => (ζ x : ℂ) • HL h (P (HL h (vectorSignedDiff d a U ν J))) i x) ≤
      holderNorm S.L j U β (fun (_ : Unit) x => (z x : ℂ) • v i x) +
        holderNorm S.L j U β (fun (_ : Unit) x => (z x : ℂ) • w i x) := by
  dsimp only
  let v := P (vectorSignedDiff d a U ν (HL h J))
  let w := P (a⁻¹ • muSrc d U ν h J)
  let f (x : Fine) := ((ζ x * h x : ℝ) : ℂ) • v i x
  let g (x : Fine) := ((ζ x * h x : ℝ) : ℂ) • w i x
  have he : (fun (_ : Unit) x => (ζ x : ℂ) • HL h (P (HL h (vectorSignedDiff d a U ν J))) i x) =
      fun (_ : Unit) x => f x + -g x := by
    funext _ x
    rw [vector_signed_source_cutoff_leibniz, map_sub]
    simp only [f, g, v, w, HL_apply, hmul, Pi.sub_apply]
    push_cast
    module
  rw [he]
  have hNeg : holderNorm S.L j U β (fun (_ : Unit) x => -g x) ≤
      holderNorm S.L j U β (fun (_ : Unit) x => g x) := by
    have h := holderNorm_const_smul_le U j β (-1 : ℂ) g
    simpa only [neg_one_smul, norm_neg, norm_one, one_mul] using h
  exact (holderNorm_add_le' f (fun x => -g x)).trans
    (add_le_add (le_refl _) hNeg)


set_option maxHeartbeats 2800000 in
-- Move the physical input spacing into a diagonal multiplier.
/-- A Hölder block row acting on an order-one weighted input profile, as
in the transposed remainder correction for a differentiated source. -/
theorem vector_weighted_holder_of_order_one_input
    (U : Config N (SequenceAverages.N0 S)) (Q : Op) (y p : Bp S) (i : Fin 4)
    (ζ : Fine → ℝ) {β ρ σ B c : ℝ} (hσ : 0 ≤ σ) (hB : 0 ≤ B)
    (hRate : σ ≤ (ρ - Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ)) / 2)
    (hsum : ∑ z : Bp S,
      Real.exp (-((ρ - Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ)) / 2 * dB S y z)) ≤ c)
    (hQ : ∀ (z : Bp S) (f : Forms) (m : ℝ), 0 ≤ m → (∀ i x, ‖f i x‖ ≤ m) →
      (∀ i x, bc S.toDomSeq x ≠ z.1 → f i x = 0) →
      holderNorm S.L (S.toDomSeq.sc y.1) U β (fun (_ : Unit) x => (ζ x : ℂ) • Q f i x) ≤
        B * Real.exp (-(ρ * dB S y z)) * m)
    (J : Forms) {m : ℝ} (hm : 0 ≤ m)
    (hJ : ∀ i x, ‖J i x‖ ≤
      (SequenceAverages.a0 S * (S.L : ℝ) ^ S.toDomSeq.sc x) *
        (m * Real.exp (-(σ * S.dF (bc S.toDomSeq x) p.1)))) :
    holderNorm S.L (S.toDomSeq.sc y.1) U β (fun (_ : Unit) x => (ζ x : ℂ) • Q J i x) ≤
      (B * S.L * (SequenceAverages.a0 S * aB S y)) * c * Real.exp (-(σ * dB S y p)) * m := by
  let a := SequenceAverages.a0 S
  let ε := Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ)
  let r := ρ - ε
  let L := (S.L : ℝ)
  let s (z : Bp S) := a * aB S z
  let bl (x : Fine) : Bp S := ⟨bc S.toDomSeq x, bc_mem_detB S x⟩
  let w (x : Fine) := s (bl x)
  let f := HL (fun x => (w x)⁻¹) J
  let R := Q * HL w
  have hL : 0 ≤ L := by dsimp only [L]; positivity
  have ha := SequenceAverages.a0_pos S
  have hs (z : Bp S) : 0 < s z := mul_pos ha (aB_pos S z)
  have hw (x : Fine) : 0 < w x := hs (bl x)
  have hc (x : Fine) : w x = a * L ^ S.toDomSeq.sc x := by
    dsimp only [w, s, bl, aB, L]
    rw [sc_bc]
  have hF (i : Fin 4) (x : Fine) : ‖f i x‖ ≤ m * Real.exp (-(σ * S.dF (bc S.toDomSeq x) p.1)) := by
    change ‖(((w x)⁻¹ : ℝ) : ℂ) • J i x‖ ≤ _
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (hw x).le)]
    have h := hJ i x
    change ‖J i x‖ ≤ (a * L ^ S.toDomSeq.sc x) * _ at h
    rw [← hc x] at h
    exact (mul_le_mul_of_nonneg_left h (inv_nonneg.mpr (hw x).le)).trans_eq
      (by rw [← mul_assoc, inv_mul_cancel₀ (hw x).ne', one_mul])
  have hInv : HL w f = J := by
    funext i x
    change (w x : ℂ) • (((w x)⁻¹ : ℝ) : ℂ) • J i x = J i x
    rw [Complex.ofReal_inv, smul_smul, mul_inv_cancel₀ (Complex.ofReal_ne_zero.2 (hw x).ne'), one_smul]
  have hR (z : Bp S) (u : Forms) (n : ℝ) (hn : 0 ≤ n) (hN : ∀ i x, ‖u i x‖ ≤ n)
      (hSup : ∀ i x, bc S.toDomSeq x ≠ z.1 → u i x = 0) :
      holderNorm S.L (S.toDomSeq.sc y.1) U β (fun (_ : Unit) x => (ζ x : ℂ) • R u i x) ≤
        (B * L * s y) * Real.exp (-(r * dB S y z)) * n := by
    have hNu (i : Fin 4) (x : Fine) : ‖HL w u i x‖ ≤ s z * n := by
      by_cases hx : bc S.toDomSeq x = z.1
      · have he : bl x = z := Subtype.ext hx
        change ‖(w x : ℂ) • u i x‖ ≤ _
        rw [show w x = s z from congrArg s he, norm_smul, Complex.norm_real, Real.norm_of_nonneg (hs z).le]
        exact mul_le_mul_of_nonneg_left (hN i x) (hs z).le
      · simp [HL_apply, hmul, hSup i x hx]
        exact mul_nonneg (hs z).le hn
    have hSu (i : Fin 4) (x : Fine) (hx : bc S.toDomSeq x ≠ z.1) : (HL w u) i x = 0 := by
      simp [HL_apply, hmul, hSup i x hx]
    have he := hQ z (HL w u) (s z * n) (mul_nonneg (hs z).le hn) hNu hSu
    have hSpacing : s z ≤ L * s y * Real.exp (ε * dB S y z) := by
      exact (mul_le_mul_of_nonneg_left (aB_up S y z) ha.le).trans_eq (by dsimp only [s, L]; ring)
    refine he.trans ?_
    calc
      _ ≤ B * Real.exp (-(ρ * dB S y z)) * ((L * s y * Real.exp (ε * dB S y z)) * n) := by
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hSpacing hn) (by positivity)
      _ = B * L * s y * (Real.exp (ε * dB S y z) * Real.exp (-(ρ * dB S y z))) * n := by ring
      _ = _ := by
        rw [← Real.exp_add, show ε * dB S y z + -(ρ * dB S y z) = -(r * dB S y z) by dsimp only [r]; ring]
  have hB' : 0 ≤ B * L * s y := mul_nonneg (mul_nonneg hB hL) (hs y).le
  have hv := vector_weighted_holder_of_block_rows U R y p i ζ hσ hRate hB' hsum hR f hm hF
  change holderNorm S.L (S.toDomSeq.sc y.1) U β (fun (_ : Unit) x => (ζ x : ℂ) • Q (HL w f) i x) ≤ _ at hv
  rwa [hInv] at hv

end WalkLocal
end CoreLean

