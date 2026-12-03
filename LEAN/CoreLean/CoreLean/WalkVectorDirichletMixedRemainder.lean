import CoreLean.WalkVectorDirichletHolderMixedOriginal
import CoreLean.WalkVectorDirichletDifferentiatedRemainderL2
import CoreLean.WalkVectorDirichletMixedElliptic
import CoreLean.WalkVectorDirichletMixedProjection
import CoreLean.WalkClippedVectorMixedProfile
import CoreLean.WalkVectorDirichletProjectionCommutatorL2

/-! The source-block sum for the first differentiated remainder. -/

namespace CoreLean
namespace WalkLocal

open Lattices SeqDom WalkBridge PartitionUnity SmallFieldBlocks SFBounds SequenceOperators VecUnits
  CompressedInverse BlockCalc WalkCommutators SmallPlaquettes SFBox Transports SmallFieldDecay
open scoped Matrix.Norms.L2Operator

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} (hG : G.LieInput)
variable {S : SeqDom} (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R)
variable {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)
variable {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD)

local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Op" => Module.End ℂ Forms

set_option maxHeartbeats 4500000 in
/-- The actual first differentiated remainder sums at most 48
retained factors meeting the enlarged source block. The compressed
factor reads only the local source projection. -/
theorem vector_dirichlet_remainder_signed_source_of_factors
    (U : Config N (SequenceAverages.N0 S)) (d : Bool) (hM3 : 3 ≤ S.mM)
    (p : Bp S) (ν : Fin 4) (J : Forms)
    (hSrc : ∀ i x, aB S p ≤ (Blocks.dinf x p.1 : ℝ) → J i x = 0)
    {b σ : ℝ} (hb : 0 ≤ b) :
    let a := SequenceAverages.a0 S
    let D := S.ef ⁻¹' ΩD
    let P : Op := piF1 hG D
    let Δ := DeltaAD S hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 D
      (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne')
    let A := Asop S hG U
    let H : (WalkBridge.toScales S hM hR).Idx → Op := fun q => HL (hWDir S hM hR hD q)
    let F := vectorCubeGreen hM hR hme heM hD hG U
    let V := vectorDirichletFactor hM hR hme heM hD hG U
    let R : Op := P * WalkIdentities.RG A (A - Δ) (vectorCubeProjectionPart hM hR hme heM hD hG U) H F * P
    let Jd := vectorSignedDiff d (a : ℂ) U ν J
    (∀ q ∈ holderCutoffCubes hM hR p, (toDomainsDirichlet S hM hR hD).InD q →
      ∀ i x, ‖P (V q Jd) i x‖ ≤ b * (vectorBlockSpacing S x)⁻¹ *
        Real.exp (-(σ * S.dF (bc S.toDomSeq x) p.1))) →
    ∀ i x, ‖R Jd i x‖ ≤ 48 * b * (vectorBlockSpacing S x)⁻¹ *
      Real.exp (-(σ * S.dF (bc S.toDomSeq x) p.1)) := by
  classical
  dsimp only
  intro hRows i x
  let a := SequenceAverages.a0 S
  let D := S.ef ⁻¹' ΩD
  let P : Op := piF1 hG D
  let Δ := DeltaAD S hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 D
    (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne')
  let A := Asop S hG U
  let H : (WalkBridge.toScales S hM hR).Idx → Op := fun q => HL (hWDir S hM hR hD q)
  let F := vectorCubeGreen hM hR hme heM hD hG U
  let V := vectorDirichletFactor hM hR hme heM hD hG U
  let R : Op := P * WalkIdentities.RG A (A - Δ) (vectorCubeProjectionPart hM hR hme heM hD hG U) H F * P
  let Jd := vectorSignedDiff d (a : ℂ) U ν J
  let I := (holderCutoffCubes hM hR p).filter (toDomainsDirichlet S hM hR hD).InD
  let K := b * (vectorBlockSpacing S x)⁻¹ * Real.exp (-(σ * S.dF (bc S.toDomSeq x) p.1))
  have hK : 0 ≤ K := by
    have hs := vectorBlockSpacing_pos S x
    dsimp only [K]
    positivity
  have hSum : R = ∑ q, P * V q * P := by
    dsimp only [R, WalkIdentities.RG]
    rw [Finset.mul_sum, Finset.sum_mul]
    rfl
  have hOff (q : (WalkBridge.toScales S hM hR).Idx) (hq : q ∉ I) : (H q) Jd = 0 := by
    let h := hWDir S hM hR hD q
    funext k t
    change (h t : ℂ) • Jd k t = 0
    by_cases ht : h t = 0
    · rw [ht, Complex.ofReal_zero, zero_smul]
    have hRet : (toDomainsDirichlet S hM hR hD).InD q := by
      by_contra he
      exact ht (by simp [h, hWDir, Domains.hpu, he])
    have hz (z : Fine) (hzt : Blocks.dinf t z ≤ 1) : J k z = 0 := by
      apply hSrc
      by_contra hn
      apply hq
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hRet⟩
      exact Finset.mem_filter.mpr ⟨p.2, z, lt_of_not_ge hn, t, hzt, dir_cutoff_ne_zero hM hR hD ht⟩
    have h₀ := hz t (by rw [dinf_self'' S]; omega)
    have h₁ := hz (t + sh d ν) (by rw [Blocks.dinf_comm]; exact dinf_sh_le d ν t)
    dsimp only [Jd]
    rw [vectorSignedDiff_apply]
    cases d
    · simp only [sh, Bool.false_eq_true, ite_false, ← sub_eq_add_neg] at h₁
      simp [signedDiff, Dbw, h₀, h₁, Ad]
    · simp only [sh, ite_true] at h₁
      simp [signedDiff, Dfw, h₀, h₁, Ad]
  have he : R Jd i x = ∑ q ∈ I, P (V q Jd) i x := by
    rw [hSum, LinearMap.sum_apply, Finset.sum_apply, Finset.sum_apply]
    simp only [mul_apply_eq_comp, V, P, D, vector_dirichlet_factor_input_pi]
    refine (Finset.sum_subset (Finset.subset_univ I) fun q _ hq => ?_).symm
    have hz : V q Jd = 0 := by
      have hOff' : HL (hWDir S hM hR hD q) Jd = 0 := hOff q hq
      dsimp only [V, vectorDirichletFactor]
      simp only [mul_apply_eq_comp, hOff', map_zero]
    change P (V q Jd) i x = 0
    rw [hz, map_zero]
    rfl
  change ‖R Jd i x‖ ≤ _
  rw [he]
  calc
    ‖∑ q ∈ I, P (V q Jd) i x‖ ≤ ∑ q ∈ I, ‖P (V q Jd) i x‖ := norm_sum_le _ _
    _ ≤ ∑ _q ∈ I, K := Finset.sum_le_sum fun q hq =>
      hRows q (Finset.mem_filter.mp hq).1 (Finset.mem_filter.mp hq).2 i x
    _ ≤ _ := by
      rw [Finset.sum_const, nsmul_eq_mul]
      have hcard : (I.card : ℝ) ≤ 48 := by
        exact_mod_cast (Finset.card_filter_le _ _).trans (card_holderCutoffCubes_le hM hR hM3 p)
      exact (mul_le_mul_of_nonneg_right hcard hK).trans_eq (by dsimp only [K]; ring)


set_option maxHeartbeats 5200000 in
/-- Transfer inverse spacing from a retained cube by comparing both
spacings to the same source block. This also handles output blocks
outside the part on which the two sequences agree. -/
theorem vector_inverse_spacing_decay_cube_transfer
    (q : (WalkBridge.toScales S hM hR).Idx) (hq : (toDomainsDirichlet S hM hR hD).InD q)
    (p : Bp S) (x : Fine) {σ δ : ℝ} (hδ : 0 ≤ δ) :
    let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
    let εS := Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ)
    let εT := Real.log T.L / ((T.R * T.L ^ T.mM : ℕ) : ℝ)
    T.toDomSeq.sc p.1 = S.toDomSeq.sc p.1 →
    δ + εS + εT ≤ σ →
    (vectorBlockSpacing T x)⁻¹ * Real.exp (-(σ * T.dF x p.1)) ≤
      (S.L : ℝ) ^ 2 * Real.exp (2 * δ) * (vectorBlockSpacing S x)⁻¹ *
        Real.exp (-(δ * S.dF (bc S.toDomSeq x) p.1)) := by
  dsimp only
  intro hSc hRate
  let hqt := inD_of_inDdir S hM hR hD hq
  let T := cubeT hM hR hqt hme heM
  let u := vectorBlockSpacing S
  let v := vectorBlockSpacing T
  let L := (S.L : ℝ)
  let a := SequenceAverages.a0 S
  let εS := Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ)
  let εT := Real.log T.L / ((T.R * T.L ^ T.mM : ℕ) : ℝ)
  have hTL : T.L = S.L := rfl
  have ha : 0 < a := SequenceAverages.a0_pos S
  have hu (x : Fine) : 0 < u x := vectorBlockSpacing_pos S x
  have hv (x : Fine) : 0 < v x := vectorBlockSpacing_pos T x
  have hL₁ : 1 ≤ L := by dsimp only [L]; exact_mod_cast S.Lpos
  have hL := zero_le_one.trans hL₁
  have hεS : 0 ≤ εS := div_nonneg (Real.log_nonneg hL₁) (by positivity)
  have hSame : u p.1 = v p.1 := by
    change a * L ^ S.toDomSeq.sc p.1 = a * L ^ T.toDomSeq.sc p.1
    rw [show T.toDomSeq.sc p.1 = S.toDomSeq.sc p.1 from hSc]
  have hDist : S.dF x p.1 ≤ T.dF x p.1 :=
    dF_cube_ge hM hR hme heM hqt (r := 0) (by norm_num) x p.1
  have hS : u x ≤ L * u p.1 * Real.exp (εS * T.dF x p.1) := by
    have h := (pow_sc_le_dF S p.1 x).1
    rw [S.dF_comm p.1 x] at h
    have hh := mul_le_mul_of_nonneg_left h ha.le
    change u x ≤ a * (L * L ^ S.toDomSeq.sc p.1 * Real.exp (εS * S.dF x p.1)) at hh
    refine hh.trans ?_
    have he := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hDist hεS)
    calc
      _ = (L * u p.1) * Real.exp (εS * S.dF x p.1) := by dsimp only [u, vectorBlockSpacing, a, L]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left he (mul_nonneg hL (hu p.1).le)
  have hT : v p.1 ≤ L * v x * Real.exp (εT * T.dF x p.1) := by
    have h := mul_le_mul_of_nonneg_left (pow_sc_le_dF T x p.1).1 ha.le
    change v p.1 ≤ a * (L * L ^ T.toDomSeq.sc x * Real.exp (εT * T.dF x p.1)) at h
    exact h.trans_eq (by dsimp only [v, vectorBlockSpacing]; change _ = L * (a * L ^ T.toDomSeq.sc x) * _; ring)
  have hR : u x ≤ L ^ 2 * v x * Real.exp ((εS + εT) * T.dF x p.1) := by
    rw [hSame] at hS
    refine hS.trans ?_
    calc
      _ ≤ L * (L * v x * Real.exp (εT * T.dF x p.1)) * Real.exp (εS * T.dF x p.1) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hT hL) (Real.exp_pos _).le
      _ = _ := by rw [add_mul, Real.exp_add (εS * T.dF x p.1) (εT * T.dF x p.1)]; ring
  have hI : (v x)⁻¹ ≤ (L ^ 2 * (u x)⁻¹) * Real.exp ((εS + εT) * T.dF x p.1) := by
    have h : u x * (v x)⁻¹ ≤ L ^ 2 * Real.exp ((εS + εT) * T.dF x p.1) := by
      rw [← div_eq_mul_inv, div_le_iff₀ (hv x)]
      exact hR.trans_eq (by ring)
    calc
      _ = (u x * (v x)⁻¹) * (u x)⁻¹ := by
        calc _ = (u x * (u x)⁻¹) * (v x)⁻¹ := by rw [mul_inv_cancel₀ (hu x).ne', one_mul]
             _ = _ := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_right h (inv_nonneg.mpr (hu x).le)).trans_eq (by ring)
  have hDist' : S.dF (bc S.toDomSeq x) p.1 ≤ 2 + T.dF x p.1 := by
    have h := S.dF_triangle (bc S.toDomSeq x) x p.1
    have hbc := dF_bc_le S x
    rw [S.dF_comm x (bc S.toDomSeq x)] at hbc
    linarith only [h, hbc, hDist]
  have hExp : Real.exp ((εS + εT) * T.dF x p.1) * Real.exp (-(σ * T.dF x p.1)) ≤
      Real.exp (2 * δ) * Real.exp (-(δ * S.dF (bc S.toDomSeq x) p.1)) := by
    rw [← Real.exp_add, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have h₁ := mul_le_mul_of_nonneg_left hDist' hδ
    have h₂ := mul_le_mul_of_nonneg_right hRate (T.dF_nonneg x p.1)
    change δ + εS + εT ≤ σ at hRate
    linarith only [h₁, h₂]
  change (v x)⁻¹ * Real.exp (-(σ * T.dF x p.1)) ≤ _
  refine (mul_le_mul_of_nonneg_right hI (Real.exp_pos _).le).trans ?_
  rw [mul_assoc (L ^ 2 * (u x)⁻¹)]
  exact (mul_le_mul_of_nonneg_left hExp (mul_nonneg (sq_nonneg L) (inv_nonneg.mpr (hu x).le))).trans_eq (by
    dsimp only [L, u]
    ring)

set_option maxRecDepth 4200 in
set_option maxHeartbeats 12000000 in
/-- The forward vector factor has inverse-spacing profile when its
Green output has one spacing in the value and zero in the gradient.
The elliptic term and both projection contributions are included. -/
theorem vector_dirichlet_source_factor_of_site_profiles
    (U : Config N (SequenceAverages.N0 S)) (hGroup : ∀ i x, U i x ∈ G.complexified)
    (hM2 : 2 ≤ S.mM) (hML : 12 * S.L ^ 2 ≤ S.L ^ S.mM)
    (hRMS : 2 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (hn : ∀ l, 4 * SequenceAverages.hS S + 4 ≤ MultiscaleAverages.nn (SequenceAverages.hS S) S.mT S.k l)
    (hFine : 1 < SequenceAverages.N0 S)
    (q : (WalkBridge.toScales S hM hR).Idx) (hq : (toDomainsDirichlet S hM hR hD).InD q)
    (p : Bp S) (hpq : p.1 ∈ ptsQt hM hR (q := q)) (hM3 : 3 ≤ S.mM) (J : Forms)
    {V₀ G₀ bP bQ ω K ρ σ δ γ c C₁ C₂ : ℝ}
    (hV₀ : 0 ≤ V₀) (hG₀ : 0 ≤ G₀) (hbP : 0 ≤ bP) (hbQ : 0 ≤ bQ)
    (hω₀ : 0 ≤ ω) (hω : ω ≤ 1 / 2) (hK : 0 ≤ K)
    (hρ : 0 ≤ ρ) (hσ : 0 ≤ σ) (hδ : 0 ≤ δ) (hγ : 0 < γ) (hc : 0 ≤ c)
    (hγS : Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ) ≤ γ / 2)
    (hRateP : σ + Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ) ≤ ρ / 2)
    (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (hLip : ∀ x z, |prof x - prof z| ≤ C₁ * |x - z|)
    (hDiff : ∀ x a b, |prof (x + a + b) - prof (x + a) - prof (x + b) + prof x| ≤ C₂ * (|a| * |b|))
    (hAd : ∀ ν x Z, ‖Ad (U ν x) Z‖ ≤ 2 * ‖Z‖ ∧ ‖Ad (U ν x)⁻¹ Z‖ ≤ 2 * ‖Z‖)
    (hsumS : ∀ y : Bp S, ∑ z : Bp S, Real.exp (-(ρ / 2 * dB S y z)) ≤ c) :
    let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
    let D := S.ef ⁻¹' ΩD
    let Dq := scalarCubeDir (S := S) hM hR hme heM hD q
    let H : Op := HL (hWDir S hM hR hD q)
    let F := vectorCubeGreen hM hR hme heM hD hG U q
    let v := F (H J)
    let P := vectorDirichletDP hG S U D
    let Q : Op := vectorDirichletDP hG T U Dq
    let I := ptsB hM hR q
    let a := SequenceAverages.a0 S
    let L := (S.L : ℝ)
    let M := L ^ S.mM
    let εS := Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ)
    let εT := Real.log T.L / ((T.R * T.L ^ T.mM : ℕ) : ℝ)
    let k₁ := 776 * max C₁ 3 * L + 3
    let k₂ := (1000 * C₂ + 6000000 * max C₁ 3 ^ 2) * L ^ 2
    let K₀ := k₁ * L ^ 2 * (Real.exp γ * (2 / γ))
    let e₀ := (160 * k₁ * L ^ 2 * G₀ + (10 * k₂ * L ^ 4 +
      504 * ((N : ℝ) * Real.sqrt N) * ω * k₁ * L ^ 3 + 768 * N * K ^ 2 * k₁ * L ^ 4) * V₀) *
      Real.exp (16 * L * σ) * L ^ 3 * Real.exp (2 * δ)
    let p₀ := 4 * bP * L * c * V₀ * Real.exp (2 * σ)
    let c₀ := 16 * bQ * K₀ * Real.exp (4 * γ) * L ^ 3 * c * V₀ *
      Real.exp (4 * σ) * Real.exp (2 * δ)
    18 * (T.L : ℝ) ≤ ((T.R * T.L ^ T.mM : ℕ) : ℝ) →
    T.toDomSeq.sc p.1 = S.toDomSeq.sc p.1 →
    εT ≤ σ / 4 → δ + εS + εT ≤ σ / 2 → σ + εT ≤ (ρ - γ) / 2 →
    (∀ y : Bp T, ∑ z : Bp T, Real.exp (-((ρ - γ) / 2 * dB T y z)) ≤ c) →
    BB (aB S) (dB S) ((P - Q) * HL (blkI S I) : Op) (nrmB1 S) (nrmB1 S)
      Finset.univ I (((a ^ 2)⁻¹ * bP) / M) (-2) ρ →
    BB (aB T) (dB T) Q (nrmB1 T) (nrmB1 T) Finset.univ Finset.univ ((a ^ 2)⁻¹ * bQ) (-2) ρ →
    (∀ k x, ‖v k x‖ ≤ vectorBlockSpacing T x * V₀ * Real.exp (-(σ * T.dF x p.1))) →
    (∀ k ν x, ‖Dfw (a : ℂ) U ν (v k) x‖ ≤ G₀ * Real.exp (-(σ * T.dF x p.1))) →
    (∀ μ x, S.ef x ∈ ΩD → S.ef (x + unit _ μ) ∈ ΩD → ∀ μ' ν' y,
      μ' < ν' → Contains μ' ν' y μ x →
      ‖((plaq U μ' ν' y : Matˣ) : Mat) - 1‖ ≤ ω * ((T.L : ℝ) ^ T.toDomSeq.sc x)⁻¹) →
    (∀ (f : Form1 N (SequenceAverages.N0 T)) (w : ℕ × Site (SequenceAverages.N0 T) × Fin 4),
      w ∈ QB T → ‖Qat T U f w‖ ≤ K * (((T.L : ℝ) ^ w.1) ^ 4)⁻¹ *
        ∑ b ∈ Bq T w.1 w.2.1 w.2.2, ‖f b.2 b.1‖) →
    ∀ i x, ‖piF1 hG D (vectorDirichletFactor hM hR hme heM hD hG U q J) i x‖ ≤
      Real.sqrt N * ((e₀ + p₀ + c₀) / M) * (vectorBlockSpacing S x)⁻¹ *
        Real.exp (-(δ * S.dF (bc S.toDomSeq x) p.1)) := by
  classical
  dsimp only
  intro hRMT hpSc hε₄ hRate hRateC hsumT hPB hQB hV hGrad hCurv hQat i x
  let hqt := inD_of_inDdir S hM hR hD hq
  let T := cubeT hM hR hqt hme heM
  let D := S.ef ⁻¹' ΩD
  let Dq := scalarCubeDir (S := S) hM hR hme heM hD q
  let h := hWDir S hM hR hD q
  let H : Op := HL h
  let F := vectorCubeGreen hM hR hme heM hD hG U q
  let v := F (H J)
  let P := vectorDirichletDP hG S U D
  let Q : Op := vectorDirichletDP hG T U Dq
  let I := ptsB hM hR q
  let a := SequenceAverages.a0 S
  let L := (S.L : ℝ)
  let M := L ^ S.mM
  let εS := Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ)
  let εT := Real.log T.L / ((T.R * T.L ^ T.mM : ℕ) : ℝ)
  let k₁ := 776 * max C₁ 3 * L + 3
  let k₂ := (1000 * C₂ + 6000000 * max C₁ 3 ^ 2) * L ^ 2
  let K₀ := k₁ * L ^ 2 * (Real.exp γ * (2 / γ))
  let B := 160 * k₁ * L ^ 2 * G₀ + (10 * k₂ * L ^ 4 +
      504 * ((N : ℝ) * Real.sqrt N) * ω * k₁ * L ^ 3 + 768 * N * K ^ 2 * k₁ * L ^ 4) * V₀
  let e₀ := B * Real.exp (16 * L * σ) * L ^ 3 * Real.exp (2 * δ)
  let p₀ := 4 * bP * L * c * V₀ * Real.exp (2 * σ)
  let c₀ := 16 * bQ * K₀ * Real.exp (4 * γ) * L ^ 3 * c * V₀ * Real.exp (4 * σ) * Real.exp (2 * δ)
  let X := (H (Asop S hG U v) - Asop S hG U (H v))
  let Y := (P - Q) (H v)
  let Z := Q (H v) - H (Q v)
  let E := (vectorBlockSpacing S x)⁻¹ * Real.exp (-(δ * S.dF (bc S.toDomSeq x) p.1))
  have ha : 0 < a := SequenceAverages.a0_pos S
  have hL₁ : 1 ≤ L := by dsimp only [L]; exact_mod_cast S.Lpos
  have hL := zero_lt_one.trans_le hL₁
  have hML₀ : 0 < M := pow_pos hL _
  have hεS : 0 ≤ εS := div_nonneg (Real.log_nonneg hL₁) (by positivity)
  have hεT : 0 ≤ εT := div_nonneg (Real.log_nonneg hL₁) (by positivity)
  have hδσ : δ ≤ σ := by linarith only [hRate, hσ, hεS, hεT]
  have hγS' : εS < γ := by linarith only [hγ, hγS]
  have hk₁ : 0 ≤ k₁ := by dsimp only [k₁]; positivity
  have hB : 0 ≤ B := by dsimp only [B, k₂]; positivity
  have hK₀ : 0 ≤ K₀ := by dsimp only [K₀]; positivity
  have hE : 0 ≤ E := by dsimp only [E]; have := vectorBlockSpacing_pos S x; positivity
  have he₀ : 0 ≤ e₀ := by dsimp only [e₀]; positivity
  have hp₀ : 0 ≤ p₀ := by dsimp only [p₀]; positivity
  have hc₀ : 0 ≤ c₀ := by dsimp only [c₀]; positivity
  change ‖(bondsOf D i).indicator
    (fun z => piProj hG (vectorDirichletFactor hM hR hme heM hD hG U q J i z)) x‖ ≤ _
  by_cases hx : x ∈ bondsOf D i
  swap
  · rw [Set.indicator_of_notMem hx, norm_zero]
    change 0 ≤ Real.sqrt N * ((e₀ + p₀ + c₀) / M) * (vectorBlockSpacing S x)⁻¹ *
      Real.exp (-(δ * S.dF (bc S.toDomSeq x) p.1))
    have := vectorBlockSpacing_pos S x
    positivity
  rw [Set.indicator_of_mem hx]
  have he : ‖X i x‖ ≤ e₀ / M * E := by
    have hf := vector_dirichlet_source_elliptic_bound_of_site_profiles hG hM hR hme heM hD U
      hM2 hML hRMS hn q hq hRMT hFine J i x p.1 hx.1 hV₀ hG₀ hω₀ hω hK hσ hC₁ hLip hC₂ hDiff
      hAd hε₄ hGrad hV (hCurv i x hx.1 hx.2) hQat
    have ht := vector_inverse_spacing_decay_cube_transfer hM hR hme heM hD q hq p x hδ hpSc hRate
    refine hf.trans ?_
    change B / M * Real.exp (16 * L * σ) * (L * (vectorBlockSpacing T x)⁻¹) *
        Real.exp (-(σ / 2 * T.dF x p.1)) ≤ e₀ / M * E
    calc
      _ = (B / M * Real.exp (16 * L * σ) * L) *
          ((vectorBlockSpacing T x)⁻¹ * Real.exp (-(σ / 2 * T.dF x p.1))) := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left ht (by positivity)).trans_eq (by dsimp only [L, e₀, E]; ring)
  have hp' : ‖Y i x‖ ≤ p₀ / M * E := by
    have hMask : HL (blkI S I) (H v) = H v := by
      funext k z
      change (blkI S I z : ℂ) • ((h z : ℂ) • v k z) = _
      by_cases hz : h z = 0
      · simp [hz, H, HL_apply, hmul]
      · have hm := dir_cutoff_block_mem hM hR hD hz
        simp only [blkI, I, hm, ite_eq_left, Complex.ofReal_one, one_smul, H, HL_apply, hmul]
    have hV' (k : Fin 4) (z : Fine) :
        ‖H v k z‖ ≤ vectorBlockSpacing S z * Real.exp (-(σ * S.dF (bc S.toDomSeq z) p.1)) *
          (V₀ * Real.exp (2 * σ)) := by
      by_cases hz : h z = 0
      · simp only [H, HL_apply, hmul, hz, Complex.ofReal_zero, zero_smul, norm_zero]
        have := vectorBlockSpacing_pos S z
        positivity
      have hNear := dist_lt_of_hW_ne hM hR (dir_cutoff_ne_zero hM hR hD hz)
      have hSc := sc_near_eq hM hR hqt hme heM (show dist (S.ef z) (cubeC hM hR (q := q)) ≤
          3 * sM S q.1 by linarith [sM_pos (S := S) q.1])
      have hSp : vectorBlockSpacing T z = vectorBlockSpacing S z := by dsimp only [vectorBlockSpacing]; rw [hSc]
      have hmem : h z ∈ Set.Icc (0 : ℝ) 1 :=
        (toDomainsDirichlet S hM hR hD).pu_mem q (WalkBridge.lift S z)
      have hf := dF_cube_ge hM hR hme heM hqt (r := 0) (by norm_num) z p.1
      have hbc := dF_bc_le S z
      rw [S.dF_comm z (bc S.toDomSeq z)] at hbc
      have htri := S.dF_triangle (bc S.toDomSeq z) z p.1
      have hd : S.dF (bc S.toDomSeq z) p.1 ≤ 2 + T.dF z p.1 := by linarith
      have hE' : Real.exp (-(σ * T.dF z p.1)) ≤ Real.exp (2 * σ) *
          Real.exp (-(σ * S.dF (bc S.toDomSeq z) p.1)) := by
        rw [← Real.exp_add]
        exact Real.exp_le_exp.mpr (by linarith only [mul_le_mul_of_nonneg_left hd hσ])
      change ‖(h z : ℂ) • v k z‖ ≤ _
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hmem.1]
      refine ((mul_le_of_le_one_left (norm_nonneg _) hmem.2).trans (hV k z)).trans ?_
      rw [hSp]
      exact (mul_le_mul_of_nonneg_left hE' (by have := vectorBlockSpacing_pos S z; positivity)).trans_eq (by ring)
    have hv := vector_BB_order_minus_two_of_spacing_one S ((P - Q) * HL (blkI S I))
      Finset.univ I (by positivity : 0 ≤ (a ^ 2)⁻¹ * bP / M) hσ hc (by positivity : 0 ≤ V₀ * Real.exp (2 * σ))
      hRateP hsumS hPB p (H v) hV' i x
    rw [mul_apply_eq_comp, hMask] at hv
    refine hv.trans ?_
    have hCancel : (a ^ 2)⁻¹ * a ^ 2 = 1 := inv_mul_cancel₀ (pow_ne_zero _ ha.ne')
    have hCoeff : (4 * ((a ^ 2)⁻¹ * bP / M) * a ^ 2 * L * c) * (V₀ * Real.exp (2 * σ)) =
        p₀ / M := by
      change _ = _
      calc
        _ = ((a ^ 2)⁻¹ * a ^ 2) * (p₀ / M) := by dsimp only [p₀]; ring
        _ = _ := by rw [hCancel, one_mul]
    have hExp := Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right hδσ
      (S.dF_nonneg (bc S.toDomSeq x) p.1)))
    calc
      _ = (p₀ / M) * (vectorBlockSpacing S x)⁻¹ *
          Real.exp (-(σ * S.dF (bc S.toDomSeq x) p.1)) := by
        change (4 * ((a ^ 2)⁻¹ * bP / M) * a ^ 2 * L * c) * (vectorBlockSpacing S x)⁻¹ *
          Real.exp (-(σ * S.dF (bc S.toDomSeq x) p.1)) * (V₀ * Real.exp (2 * σ)) = _
        rw [← hCoeff]
        ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left hExp (by
        have := vectorBlockSpacing_pos S x
        positivity)).trans_eq (by dsimp only [E]; ring)
  have hc' : ‖Z i x‖ ≤ c₀ / M * E := by
    have hVarNear (z w : Fine) (hz : h z ≠ 0) :
        |h w - h z| ≤ (K₀ / M) * Real.exp (γ * T.dF z w) := by
      have hNear := dist_lt_of_hW_ne hM hR (dir_cutoff_ne_zero hM hR hD hz)
      have hNear' : dist (S.ef z) (cubeC hM hR (q := q)) ≤ 10 * sM S q.1 :=
        by linarith [sM_pos (S := S) q.1]
      have hf := dir_cutoff_weighted_variation hM hR hD hme heM hq S.one_le_R hC₁ hLip hNear' hγS' w
      refine hf.trans ?_
      have hd : γ / 2 ≤ γ - εS := by dsimp only [εS]; linarith only [hγS]
      have hDiv := div_le_div_of_nonneg_left (Real.exp_pos γ).le (by positivity : 0 < γ / 2) hd
      change k₁ * L ^ 2 / M * (Real.exp γ / (γ - εS)) * Real.exp (γ * T.dF z w) ≤ _
      calc
        _ ≤ k₁ * L ^ 2 / M * (Real.exp γ / (γ / 2)) * Real.exp (γ * T.dF z w) := by gcongr
        _ = _ := by dsimp only [K₀]; ring
    have hVar (z w : Fine) : |h w - h z| ≤ (K₀ / M) * Real.exp (γ * T.dF z w) := by
      by_cases hz : h z = 0
      · by_cases hw : h w = 0
        · rw [hz, hw, sub_zero, abs_zero]
          positivity
        · rw [T.dF_comm z w, abs_sub_comm]
          exact hVarNear w z hw
      · exact hVarNear z w hz
    have hQ := projection_cutoff_comm_BB (S := T) Q h (by positivity : 0 ≤ (a ^ 2)⁻¹ * bQ)
      (by positivity : 0 ≤ K₀ / M) hγ.le hQB hVar
    let pT : Bp T := ⟨p.1, (ptsQt_T hM hR hqt hme heM hM3 hpq).1⟩
    have hV' (k : Fin 4) (z : Fine) :
        ‖v k z‖ ≤ vectorBlockSpacing T z * Real.exp (-(σ * T.dF (bc T.toDomSeq z) pT.1)) *
          (V₀ * Real.exp (2 * σ)) := by
      have hbc := dF_bc_le T z
      rw [T.dF_comm z (bc T.toDomSeq z)] at hbc
      have htri := T.dF_triangle (bc T.toDomSeq z) z p.1
      have hd : T.dF (bc T.toDomSeq z) p.1 ≤ 2 + T.dF z p.1 := by linarith
      have hE' : Real.exp (-(σ * T.dF z p.1)) ≤ Real.exp (2 * σ) *
          Real.exp (-(σ * T.dF (bc T.toDomSeq z) pT.1)) := by
        rw [← Real.exp_add]
        exact Real.exp_le_exp.mpr (by
          change -(σ * T.dF z p.1) ≤ 2 * σ + -(σ * T.dF (bc T.toDomSeq z) p.1)
          linarith only [mul_le_mul_of_nonneg_left hd hσ])
      exact (hV k z).trans ((mul_le_mul_of_nonneg_left hE'
        (by have := vectorBlockSpacing_pos T z; positivity)).trans_eq (by ring))
    have he := vector_BB_order_minus_two_of_spacing_one T (projectionCutoffComm Q h) Finset.univ Finset.univ
      (by positivity : 0 ≤ 4 * ((a ^ 2)⁻¹ * bQ) * (K₀ / M) * Real.exp (4 * γ))
      hσ hc (by positivity : 0 ≤ V₀ * Real.exp (2 * σ)) hRateC hsumT hQ pT v hV' i x
    refine he.trans ?_
    have hCancel : (a ^ 2)⁻¹ * a ^ 2 = 1 := inv_mul_cancel₀ (pow_ne_zero _ ha.ne')
    let b := 16 * bQ * K₀ * Real.exp (4 * γ) * L * c * V₀ * Real.exp (2 * σ) / M
    have hCoeff : (4 * (4 * ((a ^ 2)⁻¹ * bQ) * (K₀ / M) * Real.exp (4 * γ)) * a ^ 2 * L * c) *
        (V₀ * Real.exp (2 * σ)) = b := by
      calc
        _ = ((a ^ 2)⁻¹ * a ^ 2) * b := by dsimp only [b]; ring
        _ = _ := by rw [hCancel, one_mul]
    have hbc := dF_bc_le T x
    have htri := T.dF_triangle x (bc T.toDomSeq x) p.1
    have hDistT : T.dF x p.1 ≤ 2 + T.dF (bc T.toDomSeq x) p.1 := by linarith
    have hET : Real.exp (-(σ * T.dF (bc T.toDomSeq x) p.1)) ≤ Real.exp (2 * σ) *
        Real.exp (-(σ * T.dF x p.1)) := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith only [mul_le_mul_of_nonneg_left hDistT hσ])
    have ht := vector_inverse_spacing_decay_cube_transfer hM hR hme heM hD q hq p x hδ hpSc
      (show δ + εS + εT ≤ σ by linarith only [hRate, hσ])
    have hi := mul_le_mul_of_nonneg_left hET (inv_nonneg.mpr (vectorBlockSpacing_pos T x).le)
    have hTrans : (vectorBlockSpacing T x)⁻¹ * Real.exp (-(σ * T.dF (bc T.toDomSeq x) p.1)) ≤
        Real.exp (2 * σ) * (L ^ 2 * Real.exp (2 * δ) * E) := by
      refine hi.trans ?_
      calc
        _ = Real.exp (2 * σ) * ((vectorBlockSpacing T x)⁻¹ * Real.exp (-(σ * T.dF x p.1))) := by ring
        _ ≤ _ := (mul_le_mul_of_nonneg_left ht (Real.exp_pos _).le).trans_eq (by dsimp only [L, E]; ring)
    have hb : 0 ≤ b := by dsimp only [b]; positivity
    calc
      _ = b * ((vectorBlockSpacing T x)⁻¹ * Real.exp (-(σ * T.dF (bc T.toDomSeq x) p.1))) := by
        change (4 * (4 * ((a ^ 2)⁻¹ * bQ) * (K₀ / M) * Real.exp (4 * γ)) * a ^ 2 * L * c) *
          (vectorBlockSpacing T x)⁻¹ * Real.exp (-(σ * T.dF (bc T.toDomSeq x) p.1)) *
          (V₀ * Real.exp (2 * σ)) = _
        rw [← hCoeff]
        ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left hTrans hb).trans_eq (by
        dsimp only [c₀, b]
        rw [show Real.exp (4 * σ) = Real.exp (2 * σ) * Real.exp (2 * σ) by
          rw [← Real.exp_add]
          congr 1
          ring]
        ring)
  have hFactor : vectorDirichletFactor hM hR hme heM hD hG U q J = X + Y + Z :=
    vector_factor_dirichlet hG hM hR hme heM hD U hGroup q hq J
  refine (WalkGSeries.norm_piProj_le hG _).trans ?_
  rw [hFactor, Pi.add_apply, Pi.add_apply, Pi.add_apply, Pi.add_apply]
  have h := (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add he hp')) hc')
  exact (mul_le_mul_of_nonneg_left h (Real.sqrt_nonneg _)).trans_eq (by dsimp only [E]; ring)

/-- The first differentiated remainder coefficient. Its geometric data
are limited to the lattice ratio; the block size and fine spacing are
outside this coefficient. -/
noncomputable def signedSourceRemainderConstant (l N : ℕ)
    (ρ τ σ δ γ Bv Bg Hm bP bQ ω K c C₁ C₂ : ℝ) : ℝ :=
  let L := (l : ℝ)
  let k₁ := 776 * max C₁ 3 * L + 3
  let k₂ := (1000 * C₂ + 6000000 * max C₁ 3 ^ 2) * L ^ 2
  let K₀ := k₁ * L ^ 2 * (Real.exp γ * (2 / γ))
  let t₀ := k₁ * L
  let Hsrc := (4 * Real.sqrt N * Bv * c * L) *
      Real.exp (3 * ρ + τ * (16 * L + 2) + Real.log L * (8 * L)) * Real.exp (2 * τ)
  let W := c * (2 * t₀ * L) * Real.exp (τ * (8 * L + 2))
  let V := Hsrc + (2 * Real.sqrt N * Bv * Real.exp (4 * ρ + 2 * τ)) * W
  let G₁ := 4 * Hm * Real.exp (2 * τ) * (1 + t₀) + (2 * Real.sqrt N * Bg * Real.exp (4 * ρ + 2 * τ)) * W
  let E₀ := (160 * k₁ * L ^ 2 * G₁ + (10 * k₂ * L ^ 4 +
      504 * ((N : ℝ) * Real.sqrt N) * ω * k₁ * L ^ 3 + 768 * N * K ^ 2 * k₁ * L ^ 4) * V) *
      Real.exp (16 * L * σ) * L ^ 3 * Real.exp (2 * δ)
  let P₀ := 4 * bP * L * c * V * Real.exp (2 * σ)
  let C₀ := 16 * bQ * K₀ * Real.exp (4 * γ) * L ^ 3 * c * V * Real.exp (4 * σ) * Real.exp (2 * δ)
  let C := Real.sqrt N * (E₀ + P₀ + C₀)
  48 * C

set_option maxRecDepth 4500 in
set_option maxHeartbeats 12000000 in
/-- The first forward remainder on a signed Hölder source has the
inverse-spacing profile required by the mixed right series. The
coefficient is independent of both the source block and the walk cube. -/
theorem vector_dirichlet_remainder_signed_source_profile_uniform
    (U : Config N (SequenceAverages.N0 S)) (hGroup : ∀ i x, U i x ∈ G.complexified)
    (d : Bool) (hM3 : 3 ≤ S.mM) (hML : 12 * S.L ^ 2 ≤ S.L ^ S.mM)
    (hRMS : 2 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (hn : ∀ l, 4 * SequenceAverages.hS S + 4 ≤ MultiscaleAverages.nn (SequenceAverages.hS S) S.mT S.k l)
    (hFine : 1 < SequenceAverages.N0 S)
    {β ρ τ σ δ γ Bv Bg Hm bP bQ ω K c C₁ C₂ : ℝ}
    (hβ₀ : 0 < β) (hβ₁ : β ≤ 1) (hρ : 0 ≤ ρ) (hτ : 0 ≤ τ) (hτρ : τ ≤ ρ / 2)
    (hσ : 0 ≤ σ) (hδ : 0 ≤ δ) (hγ : 0 < γ)
    (hBv : 0 ≤ Bv) (hBg : 0 ≤ Bg) (hHm : 0 ≤ Hm) (hbP : 0 ≤ bP) (hbQ : 0 ≤ bQ)
    (hω₀ : 0 ≤ ω) (hω : ω ≤ 1 / 2) (hK : 0 ≤ K) (hc : 0 ≤ c) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (hγS : Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ) ≤ γ / 2)
    (hRateP : σ + Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ) ≤ ρ / 2)
    (hLip : ∀ x z, |prof x - prof z| ≤ C₁ * |x - z|)
    (hDiff : ∀ x a b, |prof (x + a + b) - prof (x + a) - prof (x + b) + prof x| ≤ C₂ * (|a| * |b|))
    (hAd : ∀ ν x Z, ‖Ad (U ν x) Z‖ ≤ 2 * ‖Z‖ ∧ ‖Ad (U ν x)⁻¹ Z‖ ≤ 2 * ‖Z‖)
    (hsumS : ∀ y : Bp S, ∑ z : Bp S, Real.exp (-(ρ / 2 * dB S y z)) ≤ c) :
    let a := SequenceAverages.a0 S
    let D := S.ef ⁻¹' ΩD
    let P : Op := piF1 hG D
    let Δ := DeltaAD S hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 D
      (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne')
    let A := Asop S hG U
    let H : (WalkBridge.toScales S hM hR).Idx → Op := fun q => HL (hWDir S hM hR hD q)
    let F := vectorCubeGreen hM hR hme heM hD hG U
    let R : Op := P * WalkIdentities.RG A (A - Δ) (vectorCubeProjectionPart hM hR hme heM hD hG U) H F * P
    let M := (S.L : ℝ) ^ S.mM
    let εS := Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ)
    (∀ q, ∀ hq : (toDomainsDirichlet S hM hR hD).InD q,
      let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
      let Dq := scalarCubeDir (S := S) hM hR hme heM hD q
      let P₁ := vectorDirichletDP hG S U D
      let Q : Op := vectorDirichletDP hG T U Dq
      let I := ptsB hM hR q
      let εT := Real.log T.L / ((T.R * T.L ^ T.mM : ℕ) : ℝ)
      18 * (T.L : ℝ) ≤ ((T.R * T.L ^ T.mM : ℕ) : ℝ) ∧
      ρ ≤ 7 / 8 * dsf1 T N ∧ ClippedVectorKernel T U (F q) Bv Bg ∧
      ClippedVectorMixedHolderKernel T U (F q) true d β τ Hm ∧
      σ + εT ≤ τ ∧ εT ≤ σ / 4 ∧ δ + εS + εT ≤ σ / 2 ∧ σ + εT ≤ (ρ - γ) / 2 ∧
      (∀ y : Bp T, ∑ z : Bp T, Real.exp (-(ρ / 2 * dB T y z)) ≤ c) ∧
      (∀ y : Bp T, ∑ z : Bp T, Real.exp (-((ρ - γ) / 2 * dB T y z)) ≤ c) ∧
      BB (aB S) (dB S) ((P₁ - Q) * HL (blkI S I) : Op) (nrmB1 S) (nrmB1 S)
        Finset.univ I (((a ^ 2)⁻¹ * bP) / M) (-2) ρ ∧
      BB (aB T) (dB T) Q (nrmB1 T) (nrmB1 T) Finset.univ Finset.univ ((a ^ 2)⁻¹ * bQ) (-2) ρ ∧
      (∀ μ x, S.ef x ∈ ΩD → S.ef (x + unit _ μ) ∈ ΩD → ∀ μ' ν' y,
        μ' < ν' → Contains μ' ν' y μ x →
        ‖((plaq U μ' ν' y : Matˣ) : Mat) - 1‖ ≤ ω * ((T.L : ℝ) ^ T.toDomSeq.sc x)⁻¹) ∧
      (∀ (f : Form1 N (SequenceAverages.N0 T)) (w : ℕ × Site (SequenceAverages.N0 T) × Fin 4),
        w ∈ QB T → ‖Qat T U f w‖ ≤ K * (((T.L : ℝ) ^ w.1) ^ 4)⁻¹ *
          ∑ b ∈ Bq T w.1 w.2.1 w.2.2, ‖f b.2 b.1‖)) →
    let C := signedSourceRemainderConstant S.L N ρ τ σ δ γ Bv Bg Hm bP bQ ω K c C₁ C₂
    0 ≤ C ∧ ∀ (p : Bp S),
      ∀ (ν : Fin 4) (J : Forms) (m B : ℝ), 0 ≤ m → 0 ≤ B →
      (∀ i x, ‖J i x‖ ≤ m) →
      (∀ i, holderNorm S.L (S.toDomSeq.sc p.1) U β (fun (_ : Unit) x => J i x) ≤ B) →
      (∀ i x, aB S p ≤ (Blocks.dinf x p.1 : ℝ) → J i x = 0) →
      ∀ i x, ‖R (vectorSignedDiff d (a : ℂ) U ν J) i x‖ ≤
        (C / M) * (B + m) * (vectorBlockSpacing S x)⁻¹ * Real.exp (-(δ * S.dF (bc S.toDomSeq x) p.1)) := by
  classical
  dsimp only
  intro hData
  let a := SequenceAverages.a0 S
  let L := (S.L : ℝ)
  let M := L ^ S.mM
  let k₁ := 776 * max C₁ 3 * L + 3
  let k₂ := (1000 * C₂ + 6000000 * max C₁ 3 ^ 2) * L ^ 2
  let K₀ := k₁ * L ^ 2 * (Real.exp γ * (2 / γ))
  let t₀ := k₁ * L
  let Hsrc := (4 * Real.sqrt N * Bv * c * L) *
      Real.exp (3 * ρ + τ * (16 * L + 2) + Real.log S.L * (8 * L)) * Real.exp (2 * τ)
  let W := c * (2 * t₀ * L) * Real.exp (τ * (8 * L + 2))
  let V := Hsrc + (2 * Real.sqrt N * Bv * Real.exp (4 * ρ + 2 * τ)) * W
  let G₁ := 4 * Hm * Real.exp (2 * τ) * (1 + t₀) + (2 * Real.sqrt N * Bg * Real.exp (4 * ρ + 2 * τ)) * W
  let E₀ := (160 * k₁ * L ^ 2 * G₁ + (10 * k₂ * L ^ 4 +
      504 * ((N : ℝ) * Real.sqrt N) * ω * k₁ * L ^ 3 + 768 * N * K ^ 2 * k₁ * L ^ 4) * V) *
      Real.exp (16 * L * σ) * L ^ 3 * Real.exp (2 * δ)
  let P₀ := 4 * bP * L * c * V * Real.exp (2 * σ)
  let C₀ := 16 * bQ * K₀ * Real.exp (4 * γ) * L ^ 3 * c * V * Real.exp (4 * σ) * Real.exp (2 * δ)
  let C := Real.sqrt N * (E₀ + P₀ + C₀)
  have ha : 0 < a := SequenceAverages.a0_pos S
  have hL : 1 ≤ L := by dsimp only [L]; exact_mod_cast S.Lpos
  have hV : 0 ≤ V := by dsimp only [V, Hsrc, W, t₀, k₁]; positivity
  have hG₁ : 0 ≤ G₁ := by dsimp only [G₁, W, t₀, k₁]; positivity
  have hC : 0 ≤ C := by dsimp only [C, E₀, P₀, C₀, K₀, k₁, k₂]; positivity
  refine ⟨show 0 ≤ 48 * C by positivity, ?_⟩
  intro p ν J m B hm hB hJ hJH hSrc i x
  have hb : 0 ≤ C * (B + m) / M := by dsimp only [M]; positivity
  refine (vector_dirichlet_remainder_signed_source_of_factors hG hM hR hme heM hD U d hM3
    p ν J hSrc (σ := δ) hb ?_ i x).trans_eq ?_
  · intro q hqP hq
    obtain ⟨hRMT, hρT, hKT, hMixed, hτT, hε₄, hRate, hRateC, hsumT, hsumC, hPB, hQB, hCurv, hQat⟩ :=
      hData q hq
    let hqt := inD_of_inDdir S hM hR hD hq
    let T := cubeT hM hR hqt hme heM
    let F := vectorCubeGreen hM hR hme heM hD hG U q
    let h := hWDir S hM hR hD q
    let r := sM S q.1
    let t := k₁ / r
    let εT := Real.log T.L / ((T.R * T.L ^ T.mM : ℕ) : ℝ)
    have ht₀ : 0 ≤ t₀ := by dsimp only [t₀, k₁]; positivity
    have hr : 0 < r := sM_pos (S := S) q.1
    have hk₁ : 0 ≤ k₁ := by dsimp only [k₁]; positivity
    have ht : 0 ≤ t := div_nonneg hk₁ hr.le
    have hTL : T.L = S.L := rfl
    have hpQt : p.1 ∈ ptsQt hM hR (q := q) := (Finset.mem_filter.mp hqP).2
    obtain ⟨hpDet, hpSc⟩ := ptsQt_T hM hR hqt hme heM hM3 hpQt
    let pT : Bp T := ⟨p.1, hpDet⟩
    have hpSc' : T.toDomSeq.sc pT.1 = S.toDomSeq.sc p.1 := hpSc
    have haB : aB T pT = aB S p := by change L ^ T.toDomSeq.sc pT.1 = L ^ S.toDomSeq.sc p.1; rw [hpSc']
    have hRatio : (a * aB S p) / r ≤ L := by
      have hsc := (holderCutoffCube_scales hM hR hM3 p hqP).2
      have hpow : aB S p ≤ L ^ ((q.1 : ℕ) + 1) := pow_le_pow_right₀ hL hsc
      have h₁ := mul_le_mul_of_nonneg_left hpow ha.le
      rw [pow_succ] at h₁
      have he : r = L ^ S.mM * L ^ (q.1 : ℕ) * a := by
        change sM S q.1 = (S.L : ℝ) ^ S.mM * (S.L : ℝ) ^ (q.1 : ℕ) * eta S.L S.k
        simp only [sM, sp, Nat.cast_pow]
        ring
      have h₂ := mul_le_mul_of_nonneg_right (one_le_pow₀ hL (n := S.mM))
        (by positivity : 0 ≤ L * L ^ (q.1 : ℕ) * a)
      apply (div_le_iff₀ hr).2
      rw [he]
      nlinarith only [h₁, h₂]
    have hScale : t * (a * aB T pT) ≤ t₀ := by
      rw [haB]
      calc
        _ = k₁ * ((a * aB S p) / r) := by dsimp only [t]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hRatio hk₁
    have hh (z : Fine) : |h z| ≤ 1 := by
      have hMem := (toDomainsDirichlet S hM hR hD).pu_mem q (WalkBridge.lift S z)
      exact (abs_of_nonneg hMem.1).trans_le hMem.2
    have hLipH (z z' : Fine) : |h z' - h z| ≤ t * a * (Blocks.d1 z z' : ℝ) := by
      have he := hWDir_lip S hM hR hD hC₁ hLip q z' z
      have hd : (Blocks.dinf z' z : ℝ) ≤ Blocks.d1 z z' := by
        rw [Blocks.dinf_comm]
        exact_mod_cast Blocks.dinf_le_d1 z z'
      exact he.trans ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hd ha.le) ht).trans_eq (by ring))
    have hSrcT (i : Fin 4) (z : Fine) (hz : aB T pT ≤ (Blocks.dinf z pT.1 : ℝ)) : J i z = 0 := by
      apply hSrc
      simpa only [haB] using hz
    have hJHT (i : Fin 4) : holderNorm T.L (T.toDomSeq.sc pT.1) U β (fun (_ : Unit) z => J i z) ≤ B := by
      rw [hTL, hpSc']
      exact hJH i
    have hRMT₂ : 2 * (T.L : ℝ) ≤ ((T.R * T.L ^ T.mM : ℕ) : ℝ)  := by
      have hL : 0 ≤ (T.L : ℝ) := by positivity
      linarith only [hRMT, hL]
    obtain ⟨hVal, hGrad⟩ := clipped_vector_signed_source_site_profiles (S := T) U F d hRMT₂ hβ₀ hβ₁
      hρ hτ hτρ hρT hBv hBg hHm hc ht ht₀ hKT hMixed hsumT hAd pT h ν hScale hh
      hLipH (fun z => dir_cutoff_signed_first hM hR hD hC₁ hLip q z d ν) J m B hm hB hJ hJHT hSrcT
    let Jd := vectorSignedDiff d (a : ℂ) U ν J
    let v := F (HL h Jd)
    have hE (z : Fine) : Real.exp (-((τ - εT) * T.dF z pT.1)) ≤ Real.exp (-(σ * T.dF z p.1)) := by
      apply Real.exp_le_exp.mpr
      apply neg_le_neg
      have h := mul_le_mul_of_nonneg_right (show σ ≤ τ - εT by linarith only [hτT]) (T.dF_nonneg z p.1)
      exact h
    have hV' (i : Fin 4) (z : Fine) : ‖v i z‖ ≤ vectorBlockSpacing T z * (V * (B + m)) *
        Real.exp (-(σ * T.dF z p.1)) := by
      refine (hVal i z).trans ?_
      change vectorBlockSpacing T z * V * Real.exp (-((τ - εT) * T.dF z pT.1)) * m ≤ _
      have hb : m ≤ B + m := by linarith only [hB]
      have hz := (vectorBlockSpacing_pos T z).le
      calc
        _ ≤ vectorBlockSpacing T z * V * Real.exp (-(σ * T.dF z p.1)) * (B + m) :=
          mul_le_mul (mul_le_mul_of_nonneg_left (hE z) (mul_nonneg hz hV)) hb hm (by positivity)
        _ = _ := by ring
    have hG' (i ν : Fin 4) (z : Fine) : ‖Dfw (a : ℂ) U ν (v i) z‖ ≤
        (G₁ * (B + m)) * Real.exp (-(σ * T.dF z p.1)) := by
      refine (hGrad i ν z).trans ?_
      change G₁ * Real.exp (-((τ - εT) * T.dF z pT.1)) * (B + m) ≤ _
      exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hE z) hG₁) (add_nonneg hB hm)).trans_eq (by ring)
    have hg := vector_dirichlet_source_factor_of_site_profiles hG hM hR hme heM hD U hGroup
      (show 2 ≤ S.mM by omega) hML hRMS hn hFine q hq p hpQt hM3 Jd
      (mul_nonneg hV (add_nonneg hB hm)) (mul_nonneg hG₁ (add_nonneg hB hm))
      hbP hbQ hω₀ hω hK hρ hσ hδ hγ hc hγS hRateP hC₁ hC₂ hLip hDiff hAd hsumS
      hRMT hpSc hε₄ hRate hRateC hsumC hPB hQB hV' hG' hCurv hQat
    intro i x
    refine (hg i x).trans_eq ?_
    dsimp only [C, E₀, P₀, C₀, L, M, k₁, k₂, K₀]
    ring
  · change 48 * (C * (B + m) / M) * (vectorBlockSpacing S x)⁻¹ *
        Real.exp (-(δ * S.dF (bc S.toDomSeq x) p.1)) =
      (48 * C / M) * (B + m) * (vectorBlockSpacing S x)⁻¹ *
        Real.exp (-(δ * S.dF (bc S.toDomSeq x) p.1))
    ring

set_option maxRecDepth 4500 in
set_option maxHeartbeats 2300000 in
-- The existential statement follows by supplying the explicit coefficient.
/-- The signed source estimate with the coefficient left existential. -/
theorem vector_dirichlet_remainder_signed_source_profile
    (U : Config N (SequenceAverages.N0 S)) (hGroup : ∀ i x, U i x ∈ G.complexified)
    (d : Bool) (hM3 : 3 ≤ S.mM) (hML : 12 * S.L ^ 2 ≤ S.L ^ S.mM)
    (hRMS : 2 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (hn : ∀ l, 4 * SequenceAverages.hS S + 4 ≤ MultiscaleAverages.nn (SequenceAverages.hS S) S.mT S.k l)
    (hFine : 1 < SequenceAverages.N0 S)
    {β ρ τ σ δ γ Bv Bg Hm bP bQ ω K c C₁ C₂ : ℝ}
    (hβ₀ : 0 < β) (hβ₁ : β ≤ 1) (hρ : 0 ≤ ρ) (hτ : 0 ≤ τ) (hτρ : τ ≤ ρ / 2)
    (hσ : 0 ≤ σ) (hδ : 0 ≤ δ) (hγ : 0 < γ)
    (hBv : 0 ≤ Bv) (hBg : 0 ≤ Bg) (hHm : 0 ≤ Hm) (hbP : 0 ≤ bP) (hbQ : 0 ≤ bQ)
    (hω₀ : 0 ≤ ω) (hω : ω ≤ 1 / 2) (hK : 0 ≤ K) (hc : 0 ≤ c) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (hγS : Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ) ≤ γ / 2)
    (hRateP : σ + Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ) ≤ ρ / 2)
    (hLip : ∀ x z, |prof x - prof z| ≤ C₁ * |x - z|)
    (hDiff : ∀ x a b, |prof (x + a + b) - prof (x + a) - prof (x + b) + prof x| ≤ C₂ * (|a| * |b|))
    (hAd : ∀ ν x Z, ‖Ad (U ν x) Z‖ ≤ 2 * ‖Z‖ ∧ ‖Ad (U ν x)⁻¹ Z‖ ≤ 2 * ‖Z‖)
    (hsumS : ∀ y : Bp S, ∑ z : Bp S, Real.exp (-(ρ / 2 * dB S y z)) ≤ c) :
    let a := SequenceAverages.a0 S
    let D := S.ef ⁻¹' ΩD
    let P : Op := piF1 hG D
    let Δ := DeltaAD S hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 D
      (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne')
    let A := Asop S hG U
    let H : (WalkBridge.toScales S hM hR).Idx → Op := fun q => HL (hWDir S hM hR hD q)
    let F := vectorCubeGreen hM hR hme heM hD hG U
    let R : Op := P * WalkIdentities.RG A (A - Δ) (vectorCubeProjectionPart hM hR hme heM hD hG U) H F * P
    let M := (S.L : ℝ) ^ S.mM
    let εS := Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ)
    (∀ q, ∀ hq : (toDomainsDirichlet S hM hR hD).InD q,
      let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
      let Dq := scalarCubeDir (S := S) hM hR hme heM hD q
      let P₁ := vectorDirichletDP hG S U D
      let Q : Op := vectorDirichletDP hG T U Dq
      let I := ptsB hM hR q
      let εT := Real.log T.L / ((T.R * T.L ^ T.mM : ℕ) : ℝ)
      18 * (T.L : ℝ) ≤ ((T.R * T.L ^ T.mM : ℕ) : ℝ) ∧
      ρ ≤ 7 / 8 * dsf1 T N ∧ ClippedVectorKernel T U (F q) Bv Bg ∧
      ClippedVectorMixedHolderKernel T U (F q) true d β τ Hm ∧
      σ + εT ≤ τ ∧ εT ≤ σ / 4 ∧ δ + εS + εT ≤ σ / 2 ∧ σ + εT ≤ (ρ - γ) / 2 ∧
      (∀ y : Bp T, ∑ z : Bp T, Real.exp (-(ρ / 2 * dB T y z)) ≤ c) ∧
      (∀ y : Bp T, ∑ z : Bp T, Real.exp (-((ρ - γ) / 2 * dB T y z)) ≤ c) ∧
      BB (aB S) (dB S) ((P₁ - Q) * HL (blkI S I) : Op) (nrmB1 S) (nrmB1 S)
        Finset.univ I (((a ^ 2)⁻¹ * bP) / M) (-2) ρ ∧
      BB (aB T) (dB T) Q (nrmB1 T) (nrmB1 T) Finset.univ Finset.univ ((a ^ 2)⁻¹ * bQ) (-2) ρ ∧
      (∀ μ x, S.ef x ∈ ΩD → S.ef (x + unit _ μ) ∈ ΩD → ∀ μ' ν' y,
        μ' < ν' → Contains μ' ν' y μ x →
        ‖((plaq U μ' ν' y : Matˣ) : Mat) - 1‖ ≤ ω * ((T.L : ℝ) ^ T.toDomSeq.sc x)⁻¹) ∧
      (∀ (f : Form1 N (SequenceAverages.N0 T)) (w : ℕ × Site (SequenceAverages.N0 T) × Fin 4),
        w ∈ QB T → ‖Qat T U f w‖ ≤ K * (((T.L : ℝ) ^ w.1) ^ 4)⁻¹ *
          ∑ b ∈ Bq T w.1 w.2.1 w.2.2, ‖f b.2 b.1‖)) →
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (p : Bp S),
      ∀ (ν : Fin 4) (J : Forms) (m B : ℝ), 0 ≤ m → 0 ≤ B →
      (∀ i x, ‖J i x‖ ≤ m) →
      (∀ i, holderNorm S.L (S.toDomSeq.sc p.1) U β (fun (_ : Unit) x => J i x) ≤ B) →
      (∀ i x, aB S p ≤ (Blocks.dinf x p.1 : ℝ) → J i x = 0) →
      ∀ i x, ‖R (vectorSignedDiff d (a : ℂ) U ν J) i x‖ ≤
        (C / M) * (B + m) * (vectorBlockSpacing S x)⁻¹ * Real.exp (-(δ * S.dF (bc S.toDomSeq x) p.1)) := by
  dsimp only
  intro hData
  have h := vector_dirichlet_remainder_signed_source_profile_uniform hG hM hR hme heM hD
    U hGroup d hM3 hML hRMS hn hFine hβ₀ hβ₁ hρ hτ hτρ hσ hδ hγ hBv hBg hHm
    hbP hbQ hω₀ hω hK hc hC₁ hC₂ hγS hRateP hLip hDiff hAd hsumS hData
  exact ⟨signedSourceRemainderConstant S.L N ρ τ σ δ γ Bv Bg Hm bP bQ ω K c C₁ C₂,
    h.1, h.2⟩


end WalkLocal
end CoreLean
