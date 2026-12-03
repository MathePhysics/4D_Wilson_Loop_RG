import CoreLean.WalkVectorDirichletLaplacianL2
import CoreLean.WalkDirichletProjectionFar

/-! Block Hilbert–Schmidt estimates and support for the divergence of
the cutoff field entering the vector remainder's projection terms. -/

namespace CoreLean
namespace WalkLocal

open Lattices SeqDom SFBounds PartitionUnity SmallFieldBlocks
  WalkBridge VecUnits SequenceOperators
open scoped Matrix.Norms.L2Operator

variable {N : ℕ} [NeZero N] {S : SeqDom}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Scalar" => Form0 N (SequenceAverages.N0 S)
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "block(" y ")" => Blk S.toDomSeq (S.toDomSeq.sc y) y

private theorem n2_scalar_single (p : Bp S) (f : Scalar) :
    n2 (restr (↑(block(p.1)) : Set Fine) (Pi.single (0 : Fin 4) f)) = nrm2 S f p := by
  classical
  rw [n2_restr_finset]
  unfold nrm2
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_eq_single (0 : Fin 4)]
  · simp
  · intro i _ hi
    simp [Pi.single_eq_of_ne hi, hs2, ntr]
  · simp

private theorem nrm2_component_le (p : Bp S) (v : Forms) (i : Fin 4) :
    nrm2 S (v i) p ≤ n2 (restr (↑(block(p.1)) : Set Fine) v) := by
  rw [n2_restr_finset]
  unfold nrm2
  exact Real.sqrt_le_sqrt (Finset.sum_le_sum fun _ _ =>
    Finset.single_le_sum (fun _ _ => hs2_nonneg _) (Finset.mem_univ i))

set_option maxHeartbeats 1600000 in
-- The shifted multiplier puts the unshifted field in the lower-order term.
private theorem vectorDbw_HL (U : Config N (SequenceAverages.N0 S)) (a : ℂ)
    (ν : Fin 4) (h : Fine → ℝ) (v : Forms) :
    let hp (x : Fine) := h (x - unit _ ν)
    vectorDbw a U ν (HL h v) =
      HL hp (vectorDbw a U ν v) +
        fun i x => (a⁻¹ * ((hp x - h x : ℝ) : ℂ)) • v i x := by
  dsimp only
  funext i x
  simp only [vectorDbw_apply, HL_apply, Pi.add_apply, Dbw, hmul, Ad_smul]
  push_cast
  module

set_option maxHeartbeats 2600000 in
-- Use the same translated-block estimate as in the Laplacian term.
/-- The physical divergence of the cutoff field has an order-zero
Hilbert–Schmidt block profile, from the values and forward gradients
of the field. This is the scalar source for the projection difference. -/
theorem cutoff_divergence_profile_l2 (U : Config N (SequenceAverages.N0 S))
    (hRM : 1 ≤ S.R * S.L ^ S.mM) (h : Fine → ℝ) (hh : ∀ x, |h x| ≤ 1)
    (y p₀ : Bp S) (v : Forms) {m σ A B c : ℝ} (hm : 0 ≤ m) (hσ : 0 ≤ σ) (hB : 0 ≤ B)
    (hsum : ∑ p : Bp S, Real.exp (-(σ * S.dF y.1 p.1)) ≤ c)
    (hSlope : ∀ ν x, |h (x - unit _ ν) - h x| ≤ SequenceAverages.a0 S * m)
    (hAd : ∀ ν x Z, hs (Ad (U ν x)⁻¹ Z) ≤ 2 * hs Z)
    (hv : n2 (restr (↑(block(y.1)) : Set Fine) v) ≤
      (SequenceAverages.a0 S * (S.L : ℝ) ^ S.toDomSeq.sc y.1) * A * Real.exp (-(σ * S.dF y.1 p₀.1)))
    (hgrad : ∀ (ν : Fin 4) (p : Bp S), n2 (restr (↑(block(p.1)) : Set Fine)
        (vectorDfw (SequenceAverages.a0 S : ℂ) U ν v)) ≤ B * Real.exp (-(σ * S.dF p.1 p₀.1))) :
    let a := SequenceAverages.a0 S * (S.L : ℝ) ^ S.toDomSeq.sc y.1
    nrm2 S (Ds1 (SequenceAverages.a0 S : ℂ) U (HL h v)) y ≤
      4 * (2 * Real.exp (2 * σ * (S.L + 4)) * c * B + m * a * A) *
        Real.exp (-(σ * S.dF y.1 p₀.1)) := by
  classical
  let s := SequenceAverages.a0 S
  let a : ℂ := s
  let a₁ := s * (S.L : ℝ) ^ S.toDomSeq.sc y.1
  let Y := block(y.1)
  let E := Real.exp (2 * σ * (S.L + 4))
  let Q := Real.exp (-(σ * S.dF y.1 p₀.1))
  let j (ν : Fin 4) : Scalar := Dbw a U ν (HL h v ν)
  let b := 2 * (E * c * B * Q) + m * (a₁ * A * Q)
  have hs : 0 < s := SequenceAverages.a0_pos S
  have hpiece (ν : Fin 4) : nrm2 S (j ν) y ≤ b := by
    have hj : j ν = vectorDbw a U ν (HL h v) ν :=
      funext fun x => (vectorDbw_apply a U ν (HL h v) ν x).symm
    rw [hj]
    refine (nrm2_component_le y (vectorDbw a U ν (HL h v)) ν).trans ?_
    rw [vectorDbw_HL]
    dsimp only
    let f (x : Fine) : ℂ := a⁻¹ * ((h (x - unit _ ν) - h x : ℝ) : ℂ)
    let d := vectorDbw a U ν v
    let hd : Forms := HL (fun x => h (x - unit _ ν)) d
    let fv : Forms := fun i x => f x • v i x
    have hadd : restr (↑Y : Set Fine) (hd + fv) =
        restr (↑Y : Set Fine) hd + restr (↑Y : Set Fine) fv := by
      funext i x
      simp only [restr, Pi.add_apply]
      split_ifs <;> simp
    change n2 (restr (↑Y : Set Fine) (hd + fv)) ≤ b
    rw [hadd]
    refine (n2_add _ _).trans (add_le_add ?_ ?_)
    · change n2 (restr (↑Y : Set Fine) (fun i x => (h (x - unit _ ν) : ℂ) • d i x)) ≤ _
      refine ((n2_restr_site_smul Y _ d zero_le_one ?_).trans_eq (one_mul _)).trans ?_
      · intro x _
        rw [Complex.norm_real, Real.norm_eq_abs]
        exact hh _
      refine (n2_restr_bwd U a ν Y v (hAd ν)).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
      have hk := n2_translated_block_profile_le y p₀ Y (by exact Finset.Subset.refl _) (-unit _ ν)
        (vectorDfw a U ν v)
        (fun x _ => by simpa only [← sub_eq_add_neg] using (dF_unit_le S hRM x ν).2)
        hσ hB hsum (fun p _ => hgrad ν p)
      simpa only [← sub_eq_add_neg] using hk
    · have hf (x : Fine) : ‖f x‖ ≤ m := by
        dsimp only [f]
        rw [norm_mul, norm_inv, show ‖a‖ = s by simp [a, Real.norm_of_nonneg hs.le],
          Complex.norm_real, Real.norm_eq_abs]
        exact (mul_le_mul_of_nonneg_left (hSlope ν x) (inv_nonneg.mpr hs.le)).trans_eq
          (by field_simp <;> rfl)
      exact (n2_restr_site_smul Y f v hm (fun x _ => hf x)).trans (mul_le_mul_of_nonneg_left hv hm)
  let D := Ds1 a U (HL h v)
  have heq : restr (↑Y : Set Fine) (Pi.single (0 : Fin 4) D) =
      ∑ ν : Fin 4, restr (↑Y : Set Fine) (Pi.single (0 : Fin 4) (j ν)) := by
    funext i x
    by_cases hi : i = 0 <;> by_cases hx : x ∈ (↑Y : Set Fine) <;>
      simp [restr, hi, hx, Pi.single_apply, Finset.sum_apply, D, Ds1, j]
  change nrm2 S D y ≤ _
  rw [← n2_scalar_single y D, heq]
  refine (Finset.le_sum_of_subadditive (fun f : Forms => n2 f) n2_zero.le n2_add _ _).trans ?_
  have hterm (ν : Fin 4) : n2 (restr (↑Y : Set Fine) (Pi.single (0 : Fin 4) (j ν))) ≤ b :=
    (n2_scalar_single y _).trans_le (hpiece ν)
  refine (Finset.sum_le_sum fun ν _ => hterm ν).trans_eq ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
  change 4 * b = 4 * (2 * E * c * B + m * a₁ * A) * Q
  dsimp only [b]
  ring

private theorem cutoff_divergence_zero_at (U : Config N (SequenceAverages.N0 S))
    (h : Fine → ℝ) (v : Forms) (x : Fine) (h₀ : h x = 0)
    (hp : ∀ ν, h (x - unit _ ν) = 0) :
    Ds1 (SequenceAverages.a0 S : ℂ) U (HL h v) x = 0 := by
  unfold Ds1
  refine Finset.sum_eq_zero fun ν _ => ?_
  simp [Dbw, HL_apply, hmul, h₀, hp ν, Ad]

variable (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R)
variable {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD)

/-- Every nonzero site of the divergence of the retained cutoff field
belongs to a block in the inner stencil of the projection comparison. -/
theorem vector_dirichlet_cutoff_divergence_support (U : Config N (SequenceAverages.N0 S))
    (q : (WalkBridge.toScales S hM hR).Idx) (v : Forms) (x : Fine)
    (hx : Ds1 (SequenceAverages.a0 S : ℂ) U (HL (hWDir S hM hR hD q) v) x ≠ 0) :
    (⟨bc S.toDomSeq x, bc_mem_detB S x⟩ : Bp S) ∈ projectionNearF hM hR q := by
  classical
  let h := hWDir S hM hR hD q
  let s := sM S q.1
  let a := eta S.L S.k
  have hz : ∃ z : Fine, Blocks.dinf x z ≤ 1 ∧ h z ≠ 0 := by
    by_contra hn
    apply hx
    refine cutoff_divergence_zero_at U h v x ?_ ?_
    · exact Classical.not_not.mp fun hx => hn ⟨x, by rw [dinf_self'' S]; omega, hx⟩
    · intro ν
      have ht := SFBounds.dinf_add_unit' S (x - unit _ ν) ν
      rw [sub_add_cancel] at ht
      exact Classical.not_not.mp fun hx => hn ⟨_, ht, hx⟩
  obtain ⟨z, hzx, hzn⟩ := hz
  have hz' := dist_lt_of_hW_ne hM hR (dir_cutoff_ne_zero hM hR hD hzn)
  change dist (S.ef z) (cubeC hM hR (q := q)) < 2 / 3 * s at hz'
  have hdist : dist (S.ef x) (S.ef z) ≤ a := by
    rw [dist_eq_norm, norm_emb_sub S.Lpos (SequenceAverages.N0_eq S)]
    exact (mul_le_mul_of_nonneg_right (by exact_mod_cast hzx) (eta_pos (k := S.k) S.Lpos).le).trans_eq
      (one_mul _)
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, x, mem_blk_bc S x, ?_⟩
  have htri := dist_triangle (S.ef x) (S.ef z) (cubeC hM hR (q := q))
  change _ ≤ 2 / 3 * s + a
  linarith only [htri, hdist, hz']

set_option maxHeartbeats 2500000 in
-- The slope only needs a scale estimate when a stencil meets the cutoff.
/-- The divergence of the retained cutoff field has the block profile
needed for the projection difference, in physical lattice units. The
value part gains an inverse power of the walk size. -/
theorem vector_dirichlet_cutoff_divergence_l2 (U : Config N (SequenceAverages.N0 S))
    (hM3 : 3 ≤ S.mM) (q : (WalkBridge.toScales S hM hR).Idx)
    {C : ℝ} (hC : 0 ≤ C) (hLip : ∀ x z, |prof x - prof z| ≤ C * |x - z|)
    (y p₀ : Bp S) (v : Forms) {σ A B c : ℝ}
    (hσ : 0 ≤ σ) (hA : 0 ≤ A) (hB : 0 ≤ B) (hc : 0 ≤ c)
    (hsum : ∑ p : Bp S, Real.exp (-(σ * S.dF y.1 p.1)) ≤ c)
    (hAd : ∀ ν x Z, hs (Ad (U ν x)⁻¹ Z) ≤ 2 * hs Z)
    (hv : n2 (restr (↑(block(y.1)) : Set Fine) v) ≤
      (SequenceAverages.a0 S * (S.L : ℝ) ^ S.toDomSeq.sc y.1) * A * Real.exp (-(σ * S.dF y.1 p₀.1)))
    (hgrad : ∀ (ν : Fin 4) (p : Bp S), n2 (restr (↑(block(p.1)) : Set Fine)
        (vectorDfw (SequenceAverages.a0 S : ℂ) U ν v)) ≤ B * Real.exp (-(σ * S.dF p.1 p₀.1))) :
    let k := 776 * max C 3 * (S.L : ℝ) + 3
    nrm2 S (Ds1 (SequenceAverages.a0 S : ℂ) U (HL (hWDir S hM hR hD q) v)) y ≤
      4 * (2 * Real.exp (2 * σ * (S.L + 4)) * c * B + k * S.L / (S.L : ℝ) ^ S.mM * A) *
        Real.exp (-(σ * S.dF y.1 p₀.1)) := by
  classical
  dsimp only
  let h := hWDir S hM hR hD q
  let s := sM S q.1
  let a₀ := SequenceAverages.a0 S
  let a := a₀ * (S.L : ℝ) ^ S.toDomSeq.sc y.1
  let k := 776 * max C 3 * (S.L : ℝ) + 3
  let M := (S.L : ℝ) ^ S.mM
  let E := Real.exp (2 * σ * (S.L + 4))
  let Q := Real.exp (-(σ * S.dF y.1 p₀.1))
  have hs : 0 < s := sM_pos (S := S) q.1
  have hL₀ : (0 : ℝ) < S.L := by exact_mod_cast S.Lpos
  have hL : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have ha₀ : 0 < a₀ := SequenceAverages.a0_pos S
  have hM₀ : 0 < M := pow_pos hL₀ _
  have hk : 0 ≤ k := by dsimp only [k]; positivity
  change nrm2 S (Ds1 (a₀ : ℂ) U (HL h v)) y ≤ 4 * (2 * E * c * B + k * S.L / M * A) * Q
  by_cases htouch : ∃ x ∈ block(y.1), ∃ z : Fine, Blocks.dinf z x ≤ 1 ∧ h z ≠ 0
  · obtain ⟨x, hx, z, hzx, hz⟩ := htouch
    have hq : (toDomainsDirichlet S hM hR hD).InD q := by
      by_contra he
      exact hz (by simp [h, hWDir, Domains.hpu, he])
    let hqt := inD_of_inDdir S hM hR hD hq
    have hyQ : y.1 ∈ ptsQ hM hR (q := q) := Finset.mem_filter.mpr
      ⟨y.2, x, bc_of_mem_blk S.toDomSeq y.2 hx, z, hzx, dir_cutoff_ne_zero hM hR hD hz⟩
    have hsc : S.toDomSeq.sc y.1 ≤ (q.1 : ℕ) + 1 := by
      rw [← sc_of_mem_blk S y.2 hx]
      have hnear := near_of_ptsQ hM hR hqt hM3 hyQ (bc_of_mem_blk S.toDomSeq y.2 hx)
      exact sc_le_of_near hM hR hqt (x := x) (by linarith only [hnear, hs])
    have hse : s = M * (S.L : ℝ) ^ (q.1 : ℕ) * a₀ := by
      dsimp only [s, M, sM, sp, a₀]
      change _ = _ * _ * eta S.L S.k
      push_cast
      ring
    have hRatio : a / s ≤ (S.L : ℝ) / M := by
      refine (div_le_div_iff₀ hs hM₀).2 ?_
      rw [hse]
      calc
        _ = (M * a₀) * (S.L : ℝ) ^ S.toDomSeq.sc y.1 := by dsimp only [a]; ring
        _ ≤ (M * a₀) * (S.L : ℝ) ^ ((q.1 : ℕ) + 1) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL hsc) (by positivity)
        _ = _ := by rw [pow_succ]; ring
    have hm : 0 ≤ k / s := div_nonneg hk hs.le
    have hSlope (ν : Fin 4) (x : Fine) : |h (x - unit _ ν) - h x| ≤ a₀ * (k / s) := by
      have h := dir_cutoff_signed_first hM hR hD hC hLip q x false ν
      simp only [sh, Bool.false_eq_true, ite_false, ← sub_eq_add_neg] at h
      refine h.trans_eq ?_
      change k / s * a₀ = _
      ring
    have hh (x : Fine) : |h x| ≤ 1 := by
      have hx := (toDomainsDirichlet S hM hR hD).pu_mem q (WalkBridge.lift S x)
      exact (abs_of_nonneg hx.1).trans_le hx.2
    have hRM : 1 ≤ S.R * S.L ^ S.mM :=
      Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (Nat.ne_of_gt (zero_lt_one.trans_le S.one_le_R))
        (pow_ne_zero _ S.Lpos.ne'))
    refine (cutoff_divergence_profile_l2 U hRM h hh y p₀ v hm hσ hB hsum hSlope hAd hv hgrad).trans ?_
    change 4 * (2 * E * c * B + (k / s) * a * A) * Q ≤ _
    have haGain : (k / s) * a ≤ k * S.L / M := by
      calc
        _ = k * (a / s) := by ring
        _ ≤ k * ((S.L : ℝ) / M) := mul_le_mul_of_nonneg_left hRatio hk
        _ = _ := by ring
    gcongr
  · have hz : nrm2 S (Ds1 (a₀ : ℂ) U (HL h v)) y = 0 := by
      refine nrm2_eq_zero S _ y fun x hx => cutoff_divergence_zero_at U h v x ?_ ?_
      · exact Classical.not_not.mp fun h => htouch ⟨x, hx, x, by rw [dinf_self'' S]; omega, h⟩
      · intro ν
        have he := SFBounds.dinf_add_unit' S (x - unit _ ν) ν
        rw [sub_add_cancel, Blocks.dinf_comm] at he
        exact Classical.not_not.mp fun h => htouch ⟨x, hx, _, he, h⟩
    rw [hz]
    dsimp only [Q, E]
    positivity

end WalkLocal
end CoreLean
