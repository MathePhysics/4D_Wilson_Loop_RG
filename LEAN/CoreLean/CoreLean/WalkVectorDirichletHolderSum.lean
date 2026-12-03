import CoreLean.WalkVectorDirichletHolderSeries
import CoreLean.WalkVectorDirichletHolderFactor

/-! Block summation for the first approximation in the transported Hölder norm. -/

namespace CoreLean
namespace WalkLocal

open Lattices SeqDom SFBounds SmallFieldBlocks VecUnits Transports WalkBridge PartitionUnity
open scoped Matrix.Norms.L2Operator

variable {N : ℕ} [NeZero N] {S : SeqDom}
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Op" => Module.End ℂ Forms

set_option maxHeartbeats 2500000 in
-- Insert the ordinary block partition into the argument of the linear map.
/-- An exponential Hölder block row extends to sources with a weighted
supremum profile at half the row decay rate. -/
theorem vector_weighted_holder_of_block_rows
    (U : Config N (SequenceAverages.N0 S)) (Q : Op) (y p : Bp S) (i : Fin 4)
    (ζ : Fine → ℝ) {β ρ σ B c : ℝ} (hσ : 0 ≤ σ) (hσρ : σ ≤ ρ / 2) (hB : 0 ≤ B)
    (hsum : ∑ z : Bp S, Real.exp (-(ρ / 2 * dB S y z)) ≤ c)
    (hQ : ∀ (z : Bp S) (f : Forms) (m : ℝ), 0 ≤ m → (∀ i x, ‖f i x‖ ≤ m) →
      (∀ i x, bc S.toDomSeq x ≠ z.1 → f i x = 0) →
      holderNorm S.L (S.toDomSeq.sc y.1) U β (fun (_ : Unit) x => (ζ x : ℂ) • Q f i x) ≤
        B * Real.exp (-(ρ * dB S y z)) * m)
    (J : Forms) {m : ℝ} (hm : 0 ≤ m)
    (hJ : ∀ i x, ‖J i x‖ ≤ m * Real.exp (-(σ * S.dF (bc S.toDomSeq x) p.1))) :
    holderNorm S.L (S.toDomSeq.sc y.1) U β (fun (_ : Unit) x => (ζ x : ℂ) • Q J i x) ≤
      B * c * Real.exp (-(σ * dB S y p)) * m := by
  classical
  let bl (x : Fine) : Bp S := ⟨bc S.toDomSeq x, bc_mem_detB S x⟩
  let Jb (z : Bp S) := WalkGSeries.rst bl z J
  let f (z : Bp S) (x : Fine) := (ζ x : ℂ) • Q (Jb z) i x
  have hJb (z : Bp S) (j : Fin 4) (t : Fine) : ‖Jb z j t‖ ≤ m * Real.exp (-(σ * dB S z p)) := by
    dsimp only [Jb, WalkGSeries.rst]
    split_ifs with h
    · have ht : bc S.toDomSeq t = z.1 := congrArg Subtype.val h
      have hh := hJ j t
      rwa [ht] at hh
    · rw [norm_zero]
      exact mul_nonneg hm (Real.exp_nonneg _)
  have hs (z : Bp S) (j : Fin 4) (t : Fine) (ht : bc S.toDomSeq t ≠ z.1) : Jb z j t = 0 :=
    ite_eq_right fun h => ht (congrArg Subtype.val h)
  have he : (fun (_ : Unit) x => (ζ x : ℂ) • Q J i x) =
      fun (_ : Unit) x => ∑ z : Bp S, f z x := by
    funext _ x
    rw [← WalkGSeries.sum_rst bl J, map_sum, Finset.sum_apply, Finset.sum_apply, Finset.smul_sum] <;> rfl
  rw [he]
  refine (holderNorm_sum_le S Finset.univ f).trans ?_
  refine (Finset.sum_le_sum (fun z _ => hQ z (Jb z) _ (by positivity) (hJb z) (hs z))).trans ?_
  have hexp (z : Bp S) : Real.exp (-(ρ * dB S y z)) * Real.exp (-(σ * dB S z p)) ≤
      Real.exp (-(ρ / 2 * dB S y z)) * Real.exp (-(σ * dB S y p)) := by
    rw [← Real.exp_add, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have h₁ := mul_le_mul_of_nonneg_left (S.dF_triangle y.1 z.1 p.1) hσ
    have h₂ := mul_le_mul_of_nonneg_right hσρ (dB_nonneg S y z)
    dsimp only [dB] at h₂ ⊢
    linarith only [h₁, h₂]
  calc
    _ ≤ ∑ z : Bp S, (B * m * Real.exp (-(σ * dB S y p))) * Real.exp (-(ρ / 2 * dB S y z)) := by
      refine Finset.sum_le_sum fun z _ => ?_
      have h := mul_le_mul_of_nonneg_left (hexp z) (mul_nonneg hB hm)
      convert h using 1 <;> ring
    _ ≤ (B * m * Real.exp (-(σ * dB S y p))) * c := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = _ := by ring

variable {G : GaugeGroup N} (hG : G.LieInput)
variable (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R)
variable {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)
variable {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD)

set_option maxHeartbeats 3800000 in
-- Restrict the cube sum to the enlarged output block and its signed stencil.
/-- The gradient Hölder estimate of the first approximation from its
individual retained cube estimates. -/
theorem vector_dirichlet_first_approx_signed_gradient_holder
    (U : Config N (SequenceAverages.N0 S)) (hM3 : 3 ≤ S.mM) (d : Bool)
    (y p : Bp S) (ν i : Fin 4) {β ρ σ B c Z₀ Zβ : ℝ}
    (hσ : 0 ≤ σ) (hσρ : σ ≤ ρ / 2) (hB : 0 ≤ B)
    (hsum : ∑ z : Bp S, Real.exp (-(ρ / 2 * dB S y z)) ≤ c)
    (ζ : Fine → ℝ) (hζ : BlockHolderCutoff S y β ζ Z₀ Zβ)
    (J : Forms) {m : ℝ} (hm : 0 ≤ m)
    (hJ : ∀ i x, ‖J i x‖ ≤ m * Real.exp (-(σ * S.dF (bc S.toDomSeq x) p.1))) :
    let a := SequenceAverages.a0 S
    let H : (WalkBridge.toScales S hM hR).Idx → Op := fun q => HL (hWDir S hM hR hD q)
    let F := vectorCubeGreen hM hR hme heM hD hG U
    (∀ q ∈ holderCutoffCubes hM hR y, ∀ (z : Bp S) (f : Forms) (m : ℝ),
      0 ≤ m → (∀ i x, ‖f i x‖ ≤ m) → (∀ i x, bc S.toDomSeq x ≠ z.1 → f i x = 0) →
      holderNorm S.L (S.toDomSeq.sc y.1) U β
        (fun (_ : Unit) x => (ζ x : ℂ) • vectorSignedDiff d (a : ℂ) U ν ((H q * F q * H q) f) i x) ≤
        B * (a * aB S y) * Real.exp (-(ρ * dB S y z)) * m) →
    holderNorm S.L (S.toDomSeq.sc y.1) U β
        (fun (_ : Unit) x => (ζ x : ℂ) • vectorSignedDiff d (a : ℂ) U ν (WalkIdentities.G0 H F J) i x) ≤
      (48 * B * (a * aB S y)) * c * Real.exp (-(σ * dB S y p)) * m := by
  classical
  dsimp only
  intro hRows
  let a := SequenceAverages.a0 S
  let H : (WalkBridge.toScales S hM hR).Idx → Op := fun q => HL (hWDir S hM hR hD q)
  let F := vectorCubeGreen hM hR hme heM hD hG U
  let Q := vectorSignedDiff d (a : ℂ) U ν * WalkIdentities.G0 H F
  have ha := SequenceAverages.a0_pos S
  have haY := aB_pos S y
  refine vector_weighted_holder_of_block_rows U Q y p i ζ hσ hσρ (by positivity) hsum ?_ J hm hJ
  intro z f n hn hN hSupp
  let I := holderCutoffCubes hM hR y
  let A := (WalkBridge.toScales S hM hR).Idx
  let E (q : A) (x : Fine) := (ζ x : ℂ) • vectorSignedDiff d (a : ℂ) U ν ((H q * F q * H q) f) i x
  have hZero (q : A) (hq : q ∉ I) (x : Fine) : E q x = 0 := by
    by_cases hx : ζ x = 0
    · simp [E, hx]
    have hNear : (Blocks.dinf x y.1 : ℝ) < (S.L : ℝ) ^ S.toDomSeq.sc y.1 := by
      have hh : Blocks.dinf x y.1 < S.L ^ S.toDomSeq.sc y.1 :=
        lt_of_not_ge (fun h => hx (hζ.supported x h))
      exact_mod_cast hh
    let h := hWDir S hM hR hD q
    have hz (t : Fine) (ht : Blocks.dinf t x ≤ 1) : h t = 0 := by
      by_contra hn
      apply hq
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_filter.mpr
        ⟨y.2, x, hNear, t, ht, dir_cutoff_ne_zero hM hR hD hn⟩⟩
    have hz₀ : h x = 0 := hz x (by rw [dinf_self'' S]; omega)
    have hz₁ : h (x + sh d ν) = 0 := hz _ (dinf_sh_le d ν x)
    change (ζ x : ℂ) • vectorSignedDiff d (a : ℂ) U ν (HL h (F q (HL h f))) i x = 0
    rw [vectorSignedDiff_apply]
    cases d
    · have h₁ : h (x - unit (SequenceAverages.N0 S) ν) = 0 := by
        simpa only [sh, Bool.false_eq_true, ite_false, ← sub_eq_add_neg] using hz₁
      simp [signedDiff, HL_apply, Dbw, hmul, hz₀, h₁, Ad]
    · have h₁ : h (x + unit (SequenceAverages.N0 S) ν) = 0 := by
        simpa only [sh, ite_true] using hz₁
      simp [signedDiff, HL_apply, Dfw, hmul, hz₀, h₁, Ad]
  have hSplit : (fun (_ : Unit) x => (ζ x : ℂ) • Q f i x) =
      fun (_ : Unit) x => ∑ q ∈ I, E q x := by
    funext _ x
    change (ζ x : ℂ) • vectorSignedDiff d (a : ℂ) U ν (WalkIdentities.G0 H F f) i x = _
    rw [WalkIdentities.G0, LinearMap.sum_apply, map_sum, Finset.sum_apply, Finset.sum_apply, Finset.smul_sum]
    change (∑ q : A, E q x) = ∑ q ∈ I, E q x
    exact (Finset.sum_subset (Finset.subset_univ I) (fun q _ hq => hZero q hq x)).symm
  rw [hSplit]
  refine (holderNorm_sum_le S I E).trans ((Finset.sum_le_sum fun q hq => hRows q hq z f n hn hN hSupp).trans ?_)
  rw [Finset.sum_const, nsmul_eq_mul]
  have hc : (I.card : ℝ) ≤ 48 := by exact_mod_cast card_holderCutoffCubes_le hM hR hM3 y
  exact (mul_le_mul_of_nonneg_right hc (by positivity)).trans_eq (by ring)


set_option maxHeartbeats 3800000 in
-- Restrict the cube sum to the enlarged output block and its forward stencil.
/-- The gradient Hölder estimate of the first approximation from its
individual retained cube estimates. -/
theorem vector_dirichlet_first_approx_gradient_holder
    (U : Config N (SequenceAverages.N0 S)) (hM3 : 3 ≤ S.mM)
    (y p : Bp S) (ν i : Fin 4) {β ρ σ B c Z₀ Zβ : ℝ}
    (hσ : 0 ≤ σ) (hσρ : σ ≤ ρ / 2) (hB : 0 ≤ B)
    (hsum : ∑ z : Bp S, Real.exp (-(ρ / 2 * dB S y z)) ≤ c)
    (ζ : Fine → ℝ) (hζ : BlockHolderCutoff S y β ζ Z₀ Zβ)
    (J : Forms) {m : ℝ} (hm : 0 ≤ m)
    (hJ : ∀ i x, ‖J i x‖ ≤ m * Real.exp (-(σ * S.dF (bc S.toDomSeq x) p.1))) :
    let a := SequenceAverages.a0 S
    let H : (WalkBridge.toScales S hM hR).Idx → Op := fun q => HL (hWDir S hM hR hD q)
    let F := vectorCubeGreen hM hR hme heM hD hG U
    (∀ q ∈ holderCutoffCubes hM hR y, ∀ (z : Bp S) (f : Forms) (m : ℝ),
      0 ≤ m → (∀ i x, ‖f i x‖ ≤ m) → (∀ i x, bc S.toDomSeq x ≠ z.1 → f i x = 0) →
      holderNorm S.L (S.toDomSeq.sc y.1) U β
        (fun (_ : Unit) x => (ζ x : ℂ) • vectorDfw (a : ℂ) U ν ((H q * F q * H q) f) i x) ≤
        B * (a * aB S y) * Real.exp (-(ρ * dB S y z)) * m) →
    holderNorm S.L (S.toDomSeq.sc y.1) U β
        (fun (_ : Unit) x => (ζ x : ℂ) • vectorDfw (a : ℂ) U ν (WalkIdentities.G0 H F J) i x) ≤
      (48 * B * (a * aB S y)) * c * Real.exp (-(σ * dB S y p)) * m := by
  dsimp only
  intro hRows
  simpa only [vectorSignedDiff, ite_true] using
    (vector_dirichlet_first_approx_signed_gradient_holder hG hM hR hme heM hD U hM3 true y p ν i
      hσ hσρ hB hsum ζ hζ J hm hJ hRows)

open SequenceOperators CompressedInverse

set_option maxHeartbeats 4700000 in
-- Evaluate the inverse series on each transported pair of the Hölder norm.
/-- The gradient of the full compressed inverse inherits the Hölder
bound from its individual clipped cube estimates. The seminorms of
the differentiated Neumann terms are absolutely summable. -/
theorem vector_dirichlet_green_signed_gradient_holder_of_remainder
    (U : Config N (SequenceAverages.N0 S)) (hM3 : 3 ≤ S.mM) (d : Bool)
    (y p : Bp S) (ν i : Fin 4) {β ρ τ σ B c cR b Z₀ Zβ : ℝ}
    (hσ : 0 ≤ σ) (hσρ : σ ≤ ρ / 2) (hB : 0 ≤ B)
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
    let A := Asop S hG U
    let R := (P * WalkIdentities.RG A (A - Δ) (vectorCubeProjectionPart hM hR hme heM hD hG U) H F) * P
    let Rc := LinearMap.toContinuousLinearMap R
    let G₀ := WalkIdentities.G0 H F
    let K := 48 * B * (a * aB S y) * c * Real.exp (-(σ * dB S y p)) * m
    ‖Rc‖ < 1 →
    cinv P Δ = G₀ * ((∑' n : ℕ, Rc ^ n : Forms →L[ℂ] Forms) : Op) →
    (∀ (p : Bp S) (J : Forms) (m : ℝ), (∀ i x, ‖J i x‖ ≤ m) →
      (∀ i x, bc S.toDomSeq x ≠ p.1 → J i x = 0) →
      ∀ i x, ‖R J i x‖ ≤ b * Real.exp (-(τ * S.dF (bc S.toDomSeq x) p.1)) * m) →
    (∀ q ∈ holderCutoffCubes hM hR y, ∀ (z : Bp S) (f : Forms) (m : ℝ),
      0 ≤ m → (∀ i x, ‖f i x‖ ≤ m) → (∀ i x, bc S.toDomSeq x ≠ z.1 → f i x = 0) →
      holderNorm S.L (S.toDomSeq.sc y.1) U β
        (fun (_ : Unit) x => (ζ x : ℂ) • vectorSignedDiff d (a : ℂ) U ν ((H q * F q * H q) f) i x) ≤
        B * (a * aB S y) * Real.exp (-(ρ * dB S y z)) * m) →
    Summable (fun n : ℕ => holderNorm S.L (S.toDomSeq.sc y.1) U β
        (fun (_ : Unit) x => (ζ x : ℂ) • vectorSignedDiff d (a : ℂ) U ν (G₀ ((Rc ^ n) J)) i x)) ∧
      holderNorm S.L (S.toDomSeq.sc y.1) U β
        (fun (_ : Unit) x => (ζ x : ℂ) • vectorSignedDiff d (a : ℂ) U ν (cinv P Δ J) i x) ≤ 2 * K := by
  classical
  dsimp only
  intro hRn hInv hRemainder hRows
  let a := SequenceAverages.a0 S
  let H : (WalkBridge.toScales S hM hR).Idx → Op := fun q => HL (hWDir S hM hR hD q)
  let F := vectorCubeGreen hM hR hme heM hD hG U
  let D := S.ef ⁻¹' ΩD
  let P : Op := piF1 hG D
  let Δ := DeltaAD S hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 D
      (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne')
  let A := Asop S hG U
  let R := (P * WalkIdentities.RG A (A - Δ) (vectorCubeProjectionPart hM hR hme heM hD hG U) H F) * P
  let Rc := LinearMap.toContinuousLinearMap R
  let G₀ := WalkIdentities.G0 H F
  let θ := b * cR
  let K := 48 * B * (a * aB S y) * c * Real.exp (-(σ * dB S y p)) * m
  let v (n : ℕ) (x : Fine) := (ζ x : ℂ) • vectorSignedDiff d (a : ℂ) U ν (G₀ ((Rc ^ n) J)) i x
  have ha := SequenceAverages.a0_pos S
  have hAy := aB_pos S y
  have hc : 0 ≤ c := (Finset.sum_nonneg fun _ _ => Real.exp_nonneg _).trans hsum
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  have hθ₀ : 0 ≤ θ := mul_nonneg hb hcR
  have hPow (n : ℕ) (j : Fin 4) (z : Fine) :
      ‖(Rc ^ n) J j z‖ ≤ (θ ^ n * m) * Real.exp (-(σ * S.dF (bc S.toDomSeq z) p.1)) := by
    induction n generalizing j z with
    | zero => simpa only [pow_zero, ContinuousLinearMap.one_apply, one_mul] using hJ j z
    | succ n ih =>
      have he := vector_operator_weighted_profile S R hb hτ hσ hστ hsumR hRemainder p
        ((Rc ^ n) J) (mul_nonneg (pow_nonneg hθ₀ _) hm) ih j z
      rw [pow_succ', ContinuousLinearMap.mul_apply]
      exact he.trans_eq (by dsimp only [θ]; ring)
  have hTerm (n : ℕ) : holderNorm S.L (S.toDomSeq.sc y.1) U β (fun (_ : Unit) x => v n x) ≤
      K * θ ^ n := by
    have h := vector_dirichlet_first_approx_signed_gradient_holder hG hM hR hme heM hD U hM3 d y p ν i
      hσ hσρ hB hsum ζ hζ ((Rc ^ n) J) (mul_nonneg (pow_nonneg hθ₀ _) hm) (hPow n) hRows
    exact h.trans_eq (by dsimp only [K]; ring)
  let Q : Forms →ₗ[ℂ] (Fine → Mat) :=
    (LinearMap.proj i).comp (vectorSignedDiff d (a : ℂ) U ν * G₀)
  have h := vector_cutoff_holder_of_geometric_series U (S.toDomSeq.sc y.1) β ζ Q Rc J
    hRn hK hθ₀ hsmall hTerm
  refine ⟨h.1, ?_⟩
  rw [hInv]
  exact h.2

set_option maxHeartbeats 4700000 in
-- Evaluate the inverse series on each transported pair of the Hölder norm.
/-- The gradient of the full compressed inverse inherits the Hölder
bound from its individual clipped cube estimates. The seminorms of
the differentiated Neumann terms are absolutely summable. -/
theorem vector_dirichlet_green_gradient_holder_of_remainder
    (U : Config N (SequenceAverages.N0 S)) (hM3 : 3 ≤ S.mM)
    (y p : Bp S) (ν i : Fin 4) {β ρ τ σ B c cR b Z₀ Zβ : ℝ}
    (hσ : 0 ≤ σ) (hσρ : σ ≤ ρ / 2) (hB : 0 ≤ B)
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
    let A := Asop S hG U
    let R := (P * WalkIdentities.RG A (A - Δ) (vectorCubeProjectionPart hM hR hme heM hD hG U) H F) * P
    let Rc := LinearMap.toContinuousLinearMap R
    let G₀ := WalkIdentities.G0 H F
    let K := 48 * B * (a * aB S y) * c * Real.exp (-(σ * dB S y p)) * m
    ‖Rc‖ < 1 →
    cinv P Δ = G₀ * ((∑' n : ℕ, Rc ^ n : Forms →L[ℂ] Forms) : Op) →
    (∀ (p : Bp S) (J : Forms) (m : ℝ), (∀ i x, ‖J i x‖ ≤ m) →
      (∀ i x, bc S.toDomSeq x ≠ p.1 → J i x = 0) →
      ∀ i x, ‖R J i x‖ ≤ b * Real.exp (-(τ * S.dF (bc S.toDomSeq x) p.1)) * m) →
    (∀ q ∈ holderCutoffCubes hM hR y, ∀ (z : Bp S) (f : Forms) (m : ℝ),
      0 ≤ m → (∀ i x, ‖f i x‖ ≤ m) → (∀ i x, bc S.toDomSeq x ≠ z.1 → f i x = 0) →
      holderNorm S.L (S.toDomSeq.sc y.1) U β
        (fun (_ : Unit) x => (ζ x : ℂ) • vectorDfw (a : ℂ) U ν ((H q * F q * H q) f) i x) ≤
        B * (a * aB S y) * Real.exp (-(ρ * dB S y z)) * m) →
    Summable (fun n : ℕ => holderNorm S.L (S.toDomSeq.sc y.1) U β
        (fun (_ : Unit) x => (ζ x : ℂ) • vectorDfw (a : ℂ) U ν (G₀ ((Rc ^ n) J)) i x)) ∧
      holderNorm S.L (S.toDomSeq.sc y.1) U β
        (fun (_ : Unit) x => (ζ x : ℂ) • vectorDfw (a : ℂ) U ν (cinv P Δ J) i x) ≤ 2 * K := by
  dsimp only
  intro hRn hInv hRemainder hRows
  simpa only [vectorSignedDiff, ite_true] using
    (vector_dirichlet_green_signed_gradient_holder_of_remainder hG hM hR hme heM hD U hM3 true y p ν i
      hσ hσρ hB hτ hστ hb hcR hsmall hsumR hsum ζ hζ J hm hJ hRn hInv hRemainder hRows)

end WalkLocal
end CoreLean

