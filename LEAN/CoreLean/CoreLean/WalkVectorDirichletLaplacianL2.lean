import CoreLean.WalkVectorDirichletConstraintL2
import CoreLean.WalkVectorDirichletBackwardSeries

/-! Block Hilbert–Schmidt estimates for the componentwise Laplacian
part of the elliptic cutoff commutator. -/

namespace CoreLean
namespace WalkLocal

open Lattices SeqDom PartitionUnity SFBounds VecUnits SmallFieldBlocks
  WalkBridge WalkCommutators
open scoped Matrix.Norms.L2Operator

variable {N : ℕ} [NeZero N] {S : SeqDom}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "block(" y ")" => Blk S.toDomSeq (S.toDomSeq.sc y) y

/-- The componentwise physical Laplacian commutator with the cutoff. -/
noncomputable def laplacianCutoffComm (U : Config N (SequenceAverages.N0 S))
    (h : Fine → ℝ) (v : Forms) : Forms := fun i x =>
  let a : ℂ := SequenceAverages.a0 S
  (h x : ℂ) • Lap a U (v i) x - Lap a U (hmul h (v i)) x

omit [NeZero N] in
/-- A scalar site multiplier on a restricted block costs its supremum over that block. -/
theorem n2_restr_site_smul (Y : Finset Fine) (f : Fine → ℂ) (v : Forms)
    {A : ℝ} (hA : 0 ≤ A) (hf : ∀ x ∈ Y, ‖f x‖ ≤ A) :
    n2 (restr (↑Y : Set Fine) (fun i x => f x • v i x)) ≤
      A * n2 (restr (↑Y : Set Fine) v) := by
  rw [n2_restr_finset, n2_restr_finset, ← Real.sqrt_sq hA, ← Real.sqrt_mul (sq_nonneg A)]
  apply Real.sqrt_le_sqrt
  simp only [Finset.mul_sum]
  refine Finset.sum_le_sum fun x hx => Finset.sum_le_sum fun i _ => ?_
  rw [RegularAverages.hs2_smul]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hf x hx) 2) (hs2_nonneg _)

omit [NeZero N] in
/-- Restricting a form to fewer sites can only decrease its block norm. -/
theorem n2_restr_mono {Y Z : Finset Fine} (hYZ : Y ⊆ Z) (v : Forms) :
    n2 (restr (↑Y : Set Fine) v) ≤ n2 (restr (↑Z : Set Fine) v) := by
  rw [n2_restr_finset, n2_restr_finset]
  exact Real.sqrt_le_sqrt (Finset.sum_le_sum_of_subset_of_nonneg hYZ
    (fun _ _ _ => Finset.sum_nonneg fun _ _ => hs2_nonneg _))

/-- A backward difference is controlled by the forward difference on the translated sites. -/
theorem n2_restr_bwd (U : Config N (SequenceAverages.N0 S)) (a : ℂ)
    (ν : Fin 4) (Y : Finset Fine) (v : Forms)
    (hAd : ∀ x Z, hs (Ad (U ν x)⁻¹ Z) ≤ 2 * hs Z) :
    n2 (restr (↑Y : Set Fine) (vectorDbw a U ν v)) ≤
      2 * n2 (restr (↑(Y.image fun x => x - unit _ ν) : Set Fine) (vectorDfw a U ν v)) := by
  classical
  rw [n2_restr_finset, n2_restr_finset]
  have hsq : (∑ x ∈ Y, ∑ i, hs2 (vectorDbw a U ν v i x)) ≤
      (2 : ℝ) ^ 2 * ∑ x ∈ Y.image (fun x => x - unit _ ν), ∑ i, hs2 (vectorDfw a U ν v i x) := by
    have hinj : Function.Injective (fun x : Fine => x - unit _ ν) :=
      (Equiv.subRight (unit (SequenceAverages.N0 S) ν)).injective
    rw [Finset.sum_image (fun _ _ _ _ h => hinj h)]
    simp only [Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun i _ => ?_
    rw [vectorDbw_apply, vectorDfw_apply, Dbw_eq_Dfw_a S, ← hs_sq, ← hs_sq, ← mul_pow]
    rw [SupportCont.hs_neg]
    exact pow_le_pow_left₀ (hs_nonneg _) (hAd _ _) 2
  exact (Real.sqrt_le_sqrt hsq).trans_eq
    (by rw [Real.sqrt_mul (sq_nonneg (2 : ℝ)), Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)])

omit [NeZero N] in
private theorem restr_sum {ι : Type*} (Y : Set Fine) (I : Finset ι) (v : ι → Forms) :
    restr Y (∑ i ∈ I, v i) = ∑ i ∈ I, restr Y (v i) := by
  classical
  funext i x
  simp only [restr, Finset.sum_apply]
  split_ifs <;> simp

set_option maxHeartbeats 2000000 in
-- The covariant backward difference is a transported forward difference at the translated sites.
/-- The localized Laplacian commutator is controlled by the localized
forward gradients and by the values on the output set. A translation of
the output set has the same Hilbert–Schmidt measure. -/
theorem laplacian_cutoff_comm_l2 (U : Config N (SequenceAverages.N0 S))
    (h : Fine → ℝ) (Y : Finset Fine) (v : Forms)
    {m m₂ : ℝ} (hm : 0 ≤ m) (hm₂ : 0 ≤ m₂)
    (hforward : ∀ ν x, |h (x + unit _ ν) - h x| ≤ SequenceAverages.a0 S * m)
    (hsecond : ∀ (ν : Fin 4) (x : Fine), x ∈ Y →
      |h x - h (x - unit _ ν) - h (x + unit _ ν) + h x| ≤ SequenceAverages.a0 S ^ 2 * m₂)
    (hAd : ∀ ν x Z, hs (Ad (U ν x)⁻¹ Z) ≤ 2 * hs Z) :
    let a : ℂ := SequenceAverages.a0 S
    n2 (restr (↑Y : Set Fine) (laplacianCutoffComm U h v)) ≤
      ∑ ν : Fin 4, (m * n2 (restr (↑Y : Set Fine) (vectorDfw a U ν v)) +
        2 * m * n2 (restr (↑(Y.image fun x => x - unit _ ν) : Set Fine) (vectorDfw a U ν v))) +
      4 * m₂ * n2 (restr (↑Y : Set Fine) v) := by
  classical
  dsimp only
  let s := SequenceAverages.a0 S
  let a : ℂ := s
  let f (x : Fine) : ℂ := h x
  let d₁ (ν : Fin 4) (w : Fine → ℂ) := WalkCommutators.dfw a ν w
  let d₂ (ν : Fin 4) (w : Fine → ℂ) := WalkCommutators.dbw a ν w
  let u (ν : Fin 4) : Forms := fun i x => d₁ ν f x • vectorDfw a U ν v i x
  let w (ν : Fin 4) : Forms := fun i x => d₂ ν f x • vectorDbw a U ν v i x
  have hs : 0 < s := SequenceAverages.a0_pos S
  have hf (ν : Fin 4) (x : Fine) : ‖d₁ ν f x‖ ≤ m := by
    change ‖a⁻¹ * ((h (x + unit _ ν) : ℂ) - (h x : ℂ))‖ ≤ m
    rw [norm_mul, norm_inv, show ‖a‖ = s from by simp [a, Real.norm_of_nonneg hs.le],
      ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_left (hforward ν x) (inv_nonneg.mpr hs.le)).trans_eq (by field_simp <;> rfl)
  have hb (ν : Fin 4) (x : Fine) : ‖d₂ ν f x‖ ≤ m := by
    change ‖a⁻¹ * ((h (x - unit _ ν) : ℂ) - (h x : ℂ))‖ ≤ m
    rw [← neg_sub, norm_mul, norm_neg, norm_inv, show ‖a‖ = s from by simp [a, Real.norm_of_nonneg hs.le],
      ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    have hh := hforward ν (x - unit _ ν)
    rw [sub_add_cancel] at hh
    exact (mul_le_mul_of_nonneg_left hh (inv_nonneg.mpr hs.le)).trans_eq (by field_simp <;> rfl)
  have h₂ (ν : Fin 4) (x : Fine) (hx : x ∈ Y) : ‖d₂ ν (d₁ ν f) x‖ ≤ m₂ := by
    have he : d₂ ν (d₁ ν f) x =
        a⁻¹ ^ 2 * ((h x - h (x - unit _ ν) - h (x + unit _ ν) + h x : ℝ) : ℂ) := by
      change a⁻¹ * (a⁻¹ * ((h (x - unit _ ν + unit _ ν) : ℂ) - (h (x - unit _ ν) : ℂ)) -
        a⁻¹ * ((h (x + unit _ ν) : ℂ) - (h x : ℂ))) = _
      rw [sub_add_cancel]
      push_cast
      ring
    rw [he, norm_mul, norm_pow, norm_inv, show ‖a‖ = s from by simp [a, Real.norm_of_nonneg hs.le],
      Complex.norm_real, Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_left (hsecond ν x hx) (sq_nonneg _)).trans_eq (by field_simp <;> rfl)
  have hLap (x : Fine) (hx : x ∈ Y) : ‖lapF a f x‖ ≤ 4 * m₂ := by
    exact (norm_sum_le _ _).trans ((Finset.sum_le_sum fun ν _ => h₂ ν x hx).trans_eq (by simp))
  have heq : laplacianCutoffComm U h v =
      (∑ ν : Fin 4, (u ν + w ν)) - fun i x => lapF a f x • v i x := by
    funext i x
    simp only [laplacianCutoffComm, Pi.sub_apply, Finset.sum_apply, Pi.add_apply, u, w,
      vectorDfw_apply, vectorDbw_apply]
    exact comm_lap_scalar a U f (v i) x
  rw [heq]
  have hsub (v w : Forms) :
      restr (↑Y : Set Fine) (v - w) = restr (↑Y : Set Fine) v - restr (↑Y : Set Fine) w := by
    funext i x
    simp only [restr, Pi.sub_apply]
    split_ifs <;> simp
  have hadd (v w : Forms) :
      restr (↑Y : Set Fine) (v + w) = restr (↑Y : Set Fine) v + restr (↑Y : Set Fine) w := by
    funext i x
    simp only [restr, Pi.add_apply]
    split_ifs <;> simp
  rw [hsub, restr_sum]
  refine (n2_sub _ _).trans (add_le_add ?_ (n2_restr_site_smul Y _ v (by positivity) hLap))
  refine (Finset.le_sum_of_subadditive (fun v : Forms => n2 v) n2_zero.le n2_add _ _).trans ?_
  refine Finset.sum_le_sum fun ν _ => ?_
  rw [hadd]
  refine (n2_add _ _).trans (add_le_add (n2_restr_site_smul Y _ _ hm (fun x _ => hf ν x)) ?_)
  exact ((n2_restr_site_smul Y _ _ hm (fun x _ => hb ν x)).trans
    (mul_le_mul_of_nonneg_left (n2_restr_bwd U a ν Y v (hAd ν)) hm)).trans_eq (by ring)

set_option maxHeartbeats 2100000 in
-- Partition the translated sites by their original determining blocks.
/-- Translate an output set and bound the resulting norm by the
profiles of the blocks it can meet. The translation distance enters
the constant through the size of the ball of determining blocks. -/
theorem n2_translated_block_profile_le
    (y p₀ : Bp S) (Y : Finset Fine) (hY : Y ⊆ block(y.1))
    (t : Fine) (v : Forms) {D σ A c : ℝ} (hReach : ∀ x ∈ Y, S.dF x (x + t) ≤ D)
    (hσ : 0 ≤ σ) (hA : 0 ≤ A)
    (hsum : ∑ p : Bp S, Real.exp (-(σ * S.dF y.1 p.1)) ≤ c)
    (hv : ∀ p : Bp S, S.dF y.1 p.1 ≤ D + 4 →
      n2 (restr (↑(block(p.1)) : Set Fine) v) ≤ A * Real.exp (-(σ * S.dF p.1 p₀.1))) :
    n2 (restr (↑(Y.image fun x => x + t) : Set Fine) v) ≤
      Real.exp (2 * σ * (D + 4)) * c * A * Real.exp (-(σ * S.dF y.1 p₀.1)) := by
  classical
  let R := D + 4
  let E := Real.exp (σ * R)
  let Q := Real.exp (-(σ * S.dF y.1 p₀.1))
  let Z := Y.image fun x => x + t
  let I := Finset.univ.filter fun p : Bp S => S.dF y.1 p.1 ≤ R
  let Bk (p : Bp S) : Set Fine := ↑(block(p.1))
  let W := restr (↑Z : Set Fine) v
  have hDisj (p : Bp S) (_ : p ∈ I) (r : Bp S) (_ : r ∈ I) (hpr : p ≠ r) :
      Disjoint (Bk p) (Bk r) := by
    refine Set.disjoint_left.mpr fun x hp hr => hpr (Subtype.ext ?_)
    exact (bc_of_mem_blk S.toDomSeq p.2 hp).symm.trans (bc_of_mem_blk S.toDomSeq r.2 hr)
  have hCover (x : Fine) (hx : x ∈ Z) : ∃ p ∈ I, x ∈ Bk p := by
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hx
    let w := z + t
    refine ⟨⟨bc S.toDomSeq w, bc_mem_detB S w⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
      mem_blk_bc S w⟩
    have hb := dF_bc_le (S := S) z
    rw [bc_of_mem_blk S.toDomSeq y.2 (hY hz), S.dF_comm] at hb
    have ht : S.dF z w ≤ D := hReach z hz
    have hp := dF_bc_le (S := S) w
    have h₁ := S.dF_triangle y.1 z (bc S.toDomSeq w)
    have h₂ := S.dF_triangle z w (bc S.toDomSeq w)
    dsimp only [R]
    linarith only [hb, ht, hp, h₁, h₂]
  have hSupp (i : Fin 4) (x : Fine) (hx : ∀ p ∈ I, x ∉ Bk p) : W i x = 0 := by
    have hx' : x ∉ Z := by
      intro ht
      obtain ⟨p, hp, hb⟩ := hCover x ht
      exact hx p hp hb
    simp [W, restr, hx']
  have hBlock (p : Bp S) (hp : p ∈ I) : n2 (restr (Bk p) W) ≤ A * E * Q := by
    have he : restr (Bk p) W = restr (↑(block(p.1) ∩ Z) : Set Fine) v := by
      funext i x
      by_cases h₁ : x ∈ block(p.1) <;> by_cases h₂ : x ∈ Z <;> simp [restr, W, Bk, h₁, h₂]
    rw [he]
    have hp' := (Finset.mem_filter.mp hp).2
    refine ((n2_restr_mono (Finset.inter_subset_left) v).trans (hv p hp')).trans ?_
    rw [mul_assoc, show E * Q = Real.exp (σ * R - σ * S.dF y.1 p₀.1) by
      dsimp only [E, Q]; rw [← Real.exp_add, sub_eq_add_neg]]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hA
    linarith only [mul_le_mul_of_nonneg_left hp' hσ,
      mul_le_mul_of_nonneg_left (S.dF_triangle y.1 p.1 p₀.1) hσ]
  have hW : n2 W ≤ (I.card : ℝ) * (A * E * Q) := by
    simpa only [Module.End.one_apply] using
      (split_bound I Bk hDisj n2 n2_zero n2_add (1 : Module.End ℂ Forms) W hSupp
        (fun p hp => by simpa only [Module.End.one_apply] using hBlock p hp))
  have hcard : (I.card : ℝ) ≤ E * c := by
    calc
      _ = ∑ _p ∈ I, (1 : ℝ) := by simp
      _ ≤ ∑ p ∈ I, E * Real.exp (-(σ * S.dF y.1 p.1)) := by
        refine Finset.sum_le_sum fun p hp => ?_
        have hp' := (Finset.mem_filter.mp hp).2
        dsimp only [E]
        rw [← Real.exp_add]
        exact Real.one_le_exp (by linarith only [mul_le_mul_of_nonneg_left hp' hσ])
      _ = E * ∑ p ∈ I, Real.exp (-(σ * S.dF y.1 p.1)) := by rw [Finset.mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left
        ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ I)
          (fun _ _ _ => Real.exp_nonneg _)).trans hsum) (Real.exp_nonneg _)
  refine (hW.trans (mul_le_mul_of_nonneg_right hcard (by dsimp only [E, Q]; positivity))).trans_eq ?_
  change E * c * (A * E * Q) = Real.exp (2 * σ * R) * c * A * Q
  rw [show Real.exp (2 * σ * R) = E ^ 2 by dsimp only [E]; rw [pow_two, ← Real.exp_add]; congr 1; ring]
  ring

set_option maxHeartbeats 2300000 in
-- The forward and backward terms use the same derivative profile on determining blocks.
/-- A Laplacian cutoff commutator applied to a field with block value
and gradient estimates. The backward term is summed over the blocks of
a one-bond translate, with the same exponential output decay. -/
theorem laplacian_cutoff_comm_profile_l2 (U : Config N (SequenceAverages.N0 S))
    (hRM : 1 ≤ S.R * S.L ^ S.mM) (h : Fine → ℝ) (y p₀ : Bp S) (Y : Finset Fine) (hY : Y ⊆ block(y.1))
    (v : Forms) {m m₂ σ A B c : ℝ} (hm : 0 ≤ m) (hm₂ : 0 ≤ m₂)
    (hσ : 0 ≤ σ) (hB : 0 ≤ B)
    (hsum : ∑ p : Bp S, Real.exp (-(σ * S.dF y.1 p.1)) ≤ c)
    (hforward : ∀ ν x, |h (x + unit _ ν) - h x| ≤ SequenceAverages.a0 S * m)
    (hsecond : ∀ (ν : Fin 4) (x : Fine), x ∈ Y →
      |h x - h (x - unit _ ν) - h (x + unit _ ν) + h x| ≤ SequenceAverages.a0 S ^ 2 * m₂)
    (hAd : ∀ ν x Z, hs (Ad (U ν x)⁻¹ Z) ≤ 2 * hs Z)
    (hv : n2 (restr (↑(block(y.1)) : Set Fine) v) ≤
      (SequenceAverages.a0 S * (S.L : ℝ) ^ S.toDomSeq.sc y.1) * A * Real.exp (-(σ * S.dF y.1 p₀.1)))
    (hgrad : ∀ (ν : Fin 4) (p : Bp S), n2 (restr (↑(block(p.1)) : Set Fine)
        (vectorDfw (SequenceAverages.a0 S : ℂ) U ν v)) ≤ B * Real.exp (-(σ * S.dF p.1 p₀.1))) :
    let a := SequenceAverages.a0 S * (S.L : ℝ) ^ S.toDomSeq.sc y.1
    n2 (restr (↑Y : Set Fine) (laplacianCutoffComm U h v)) ≤
      (4 * m * (1 + 2 * Real.exp (2 * σ * (S.L + 4)) * c) * B + 4 * m₂ * a * A) *
        Real.exp (-(σ * S.dF y.1 p₀.1)) := by
  classical
  let E := Real.exp (2 * σ * (S.L + 4))
  let Q := Real.exp (-(σ * S.dF y.1 p₀.1))
  let a := SequenceAverages.a0 S * (S.L : ℝ) ^ S.toDomSeq.sc y.1
  have hV := (n2_restr_mono hY v).trans hv
  have hterm (ν : Fin 4) :
      m * n2 (restr (↑Y : Set Fine) (vectorDfw (SequenceAverages.a0 S : ℂ) U ν v)) +
      2 * m * n2 (restr (↑(Y.image fun x => x - unit _ ν) : Set Fine)
        (vectorDfw (SequenceAverages.a0 S : ℂ) U ν v)) ≤ m * (B * Q) + 2 * m * (E * c * B * Q) := by
    have hh := n2_translated_block_profile_le y p₀ Y hY (-unit _ ν)
      (vectorDfw (SequenceAverages.a0 S : ℂ) U ν v)
      (fun x _ => by simpa only [← sub_eq_add_neg] using (dF_unit_le S hRM x ν).2)
      hσ hB hsum (fun p _ => hgrad ν p)
    exact add_le_add
      (mul_le_mul_of_nonneg_left ((n2_restr_mono hY _).trans (hgrad ν y)) hm)
      (mul_le_mul_of_nonneg_left (by simpa only [← sub_eq_add_neg] using hh) (by positivity))
  refine (laplacian_cutoff_comm_l2 U h Y v hm hm₂ hforward hsecond hAd).trans ?_
  refine (add_le_add (Finset.sum_le_sum fun ν _ => hterm ν)
    (mul_le_mul_of_nonneg_left hV (by positivity : 0 ≤ 4 * m₂))).trans_eq ?_
  change (∑ _ν : Fin 4, (m * (B * Q) + 2 * m * (E * c * B * Q))) + 4 * m₂ * (a * A * Q) =
    (4 * m * (1 + 2 * E * c) * B + 4 * m₂ * a * A) * Q
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
  ring

variable (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R)
variable {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD)

set_option maxHeartbeats 2500000 in
-- Use the cutoff scale only on output blocks where the nearest-neighbour stencil meets the cutoff.
/-- The Laplacian contribution of the actual Dirichlet walk cutoff.
It has an inverse output spacing and a full inverse power of the
walk parameter (M). The second difference of the cutoff is used at
retained output sites. -/
theorem vector_dirichlet_laplacian_comm_l2
    (U : Config N (SequenceAverages.N0 S)) (hM3 : 3 ≤ S.mM)
    (q : (WalkBridge.toScales S hM hR).Idx)
    {C₁ C₂ : ℝ} (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (hLip : ∀ x y, |prof x - prof y| ≤ C₁ * |x - y|)
    (hDiff : ∀ x a b, |prof (x + a + b) - prof (x + a) - prof (x + b) + prof x| ≤ C₂ * (|a| * |b|))
    (y p₀ : Bp S) (Y : Finset Fine) (hY : Y ⊆ block(y.1)) (hYD : ∀ x ∈ Y, S.ef x ∈ ΩD)
    (v : Forms) {σ A B c : ℝ} (hσ : 0 ≤ σ) (hA : 0 ≤ A) (hB : 0 ≤ B) (hc : 0 ≤ c)
    (hsum : ∑ p : Bp S, Real.exp (-(σ * S.dF y.1 p.1)) ≤ c)
    (hAd : ∀ ν x Z, hs (Ad (U ν x)⁻¹ Z) ≤ 2 * hs Z)
    (hv : n2 (restr (↑(block(y.1)) : Set Fine) v) ≤
      (SequenceAverages.a0 S * (S.L : ℝ) ^ S.toDomSeq.sc y.1) * A * Real.exp (-(σ * S.dF y.1 p₀.1)))
    (hgrad : ∀ (ν : Fin 4) (p : Bp S), n2 (restr (↑(block(p.1)) : Set Fine)
        (vectorDfw (SequenceAverages.a0 S : ℂ) U ν v)) ≤ B * Real.exp (-(σ * S.dF p.1 p₀.1))) :
    let a := SequenceAverages.a0 S * (S.L : ℝ) ^ S.toDomSeq.sc y.1
    let k₁ := 776 * max C₁ 3 * S.L + 3
    let k₂ := (1000 * C₂ + 6000000 * max C₁ 3 ^ 2) * (S.L : ℝ) ^ 2
    n2 (restr (↑Y : Set Fine) (laplacianCutoffComm U (hWDir S hM hR hD q) v)) ≤
      ((4 * k₁ * S.L * (1 + 2 * Real.exp (2 * σ * (S.L + 4)) * c) * B +
        4 * k₂ * (S.L : ℝ) ^ 2 * A) / ((S.L : ℝ) ^ S.mM * a)) *
        Real.exp (-(σ * S.dF y.1 p₀.1)) := by
  classical
  dsimp only
  let h := hWDir S hM hR hD q
  let a₀ := SequenceAverages.a0 S
  let a := a₀ * (S.L : ℝ) ^ S.toDomSeq.sc y.1
  let s := sM S q.1
  let M := (S.L : ℝ) ^ S.mM
  let k₁ := 776 * max C₁ 3 * (S.L : ℝ) + 3
  let k₂ := (1000 * C₂ + 6000000 * max C₁ 3 ^ 2) * (S.L : ℝ) ^ 2
  let E := Real.exp (2 * σ * (S.L + 4))
  let Q := Real.exp (-(σ * S.dF y.1 p₀.1))
  have hs : 0 < s := sM_pos (S := S) q.1
  have hL₀ : (0 : ℝ) < S.L := by exact_mod_cast S.Lpos
  have hL : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have ha₀ : 0 < a₀ := SequenceAverages.a0_pos S
  have ha : 0 < a := mul_pos ha₀ (pow_pos hL₀ _)
  have hM₀ : 0 < M := pow_pos hL₀ _
  have hM₁ : 1 ≤ M := one_le_pow₀ hL
  have hk₁ : 0 ≤ k₁ := by dsimp only [k₁]; positivity
  have hk₂ : 0 ≤ k₂ := by dsimp only [k₂]; positivity
  change n2 (restr (↑Y : Set Fine) (laplacianCutoffComm U h v)) ≤
    ((4 * k₁ * S.L * (1 + 2 * E * c) * B + 4 * k₂ * (S.L : ℝ) ^ 2 * A) / (M * a)) * Q
  by_cases htouch : ∃ x ∈ Y, ∃ z : Fine, Blocks.dinf z x ≤ 1 ∧ h z ≠ 0
  · obtain ⟨x, hx, z, hzx, hz⟩ := htouch
    have hq : (toDomainsDirichlet S hM hR hD).InD q := by
      by_contra he
      exact hz (by simp [h, hWDir, Domains.hpu, he])
    let hqt := inD_of_inDdir S hM hR hD hq
    have hyQ : y.1 ∈ ptsQ hM hR (q := q) := Finset.mem_filter.mpr
      ⟨y.2, x, bc_of_mem_blk S.toDomSeq y.2 (hY hx), z, hzx, dir_cutoff_ne_zero hM hR hD hz⟩
    have hsc : S.toDomSeq.sc y.1 ≤ (q.1 : ℕ) + 1 := by
      rw [← sc_of_mem_blk S y.2 (hY hx)]
      have hnear := near_of_ptsQ hM hR hqt hM3 hyQ (bc_of_mem_blk S.toDomSeq y.2 (hY hx))
      exact sc_le_of_near hM hR hqt (x := x) (by linarith only [hnear, hs])
    have hse : s = M * (S.L : ℝ) ^ (q.1 : ℕ) * a₀ := by
      dsimp only [s, M, sM, sp, a₀]
      change _ = _ * _ * eta S.L S.k
      push_cast
      ring
    have haRatio : a / s ≤ (S.L : ℝ) / M := by
      refine (div_le_div_iff₀ hs hM₀).2 ?_
      rw [hse]
      calc
        _ = (M * a₀) * (S.L : ℝ) ^ S.toDomSeq.sc y.1 := by dsimp only [a]; ring
        _ ≤ (M * a₀) * (S.L : ℝ) ^ ((q.1 : ℕ) + 1) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL hsc) (by positivity)
        _ = _ := by rw [pow_succ]; ring
    have hm₁ : 0 ≤ k₁ / s := div_nonneg hk₁ hs.le
    have hm₂ : 0 ≤ k₂ / s ^ 2 := div_nonneg hk₂ (sq_nonneg _)
    have h₁ (ν : Fin 4) (x : Fine) : |h (x + unit _ ν) - h x| ≤ a₀ * (k₁ / s) := by
      have ht := dir_cutoff_signed_first hM hR hD hC₁ hLip q x true ν
      simp only [sh, ite_true] at ht
      refine ht.trans_eq ?_
      change k₁ / s * a₀ = _
      ring
    have h₂ (ν : Fin 4) (x : Fine) (hx : x ∈ Y) :
        |h x - h (x - unit _ ν) - h (x + unit _ ν) + h x| ≤ a₀ ^ 2 * (k₂ / s ^ 2) := by
      have ht := dir_cutoff_signed_second hM hR hD hC₁ hLip hC₂ hDiff q x (hYD x hx) false ν true ν
      simp only [sh, Bool.false_eq_true, ite_false, ite_true, ← sub_eq_add_neg, sub_add_cancel] at ht
      refine ht.trans_eq ?_
      change k₂ * a₀ ^ 2 / s ^ 2 = _
      ring
    have hg₁ : k₁ / s ≤ k₁ * S.L / (M * a) := by
      calc
        _ = k₁ * (a / s) / a := by field_simp
        _ ≤ k₁ * ((S.L : ℝ) / M) / a :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left haRatio hk₁) ha.le
        _ = _ := by field_simp
    have hg₂ : k₂ / s ^ 2 * a ≤ k₂ * (S.L : ℝ) ^ 2 / (M * a) := by
      calc
        _ = k₂ * (a / s) ^ 2 / a := by field_simp
        _ ≤ k₂ * ((S.L : ℝ) / M) ^ 2 / a :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (div_nonneg ha.le hs.le) haRatio 2) hk₂) ha.le
        _ = (k₂ * (S.L : ℝ) ^ 2 / (M * a)) / M := by field_simp
        _ ≤ _ := div_le_self (by positivity) hM₁
    have hRM : 1 ≤ S.R * S.L ^ S.mM :=
      Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (Nat.ne_of_gt (zero_lt_one.trans_le S.one_le_R))
        (pow_ne_zero _ S.Lpos.ne'))
    refine (laplacian_cutoff_comm_profile_l2 U hRM h y p₀ Y hY v hm₁ hm₂ hσ hB hsum h₁ h₂ hAd hv hgrad).trans ?_
    change (4 * (k₁ / s) * (1 + 2 * E * c) * B + 4 * (k₂ / s ^ 2) * a * A) * Q ≤ _
    have he : 0 ≤ 1 + 2 * E * c := by dsimp only [E]; positivity
    apply mul_le_mul_of_nonneg_right _ (Real.exp_nonneg _)
    calc
      _ = (4 * (1 + 2 * E * c) * B) * (k₁ / s) + (4 * A) * (k₂ / s ^ 2 * a) := by ring
      _ ≤ (4 * (1 + 2 * E * c) * B) * (k₁ * S.L / (M * a)) +
          (4 * A) * (k₂ * (S.L : ℝ) ^ 2 / (M * a)) :=
        add_le_add (mul_le_mul_of_nonneg_left hg₁ (by positivity)) (mul_le_mul_of_nonneg_left hg₂ (by positivity))
      _ = _ := by ring
  · have hz : restr (↑Y : Set Fine) (laplacianCutoffComm U h v) = 0 := by
      funext i x
      by_cases hx : x ∈ Y
      · have h₀ : h x = 0 :=
          Classical.not_not.mp fun hh => htouch ⟨x, hx, x, by rw [dinf_self'' S]; omega, hh⟩
        have h₁ (ν : Fin 4) : h (x + unit _ ν) = 0 :=
          Classical.not_not.mp fun hh => htouch ⟨x, hx, _, SFBounds.dinf_add_unit' S x ν, hh⟩
        have h₂ (ν : Fin 4) : h (x - unit _ ν) = 0 := Classical.not_not.mp fun hh => by
          have he := SFBounds.dinf_add_unit' S (x - unit _ ν) ν
          rw [sub_add_cancel, Blocks.dinf_comm] at he
          exact htouch ⟨x, hx, _, he, hh⟩
        have hLz : Lap (a₀ : ℂ) U (hmul h (v i)) x = 0 := by
          unfold Lap
          exact Finset.sum_eq_zero fun ν _ => by simp [Dbw, Dfw, hmul, h₀, h₁ ν, h₂ ν, Ad, Config.val]
        have hx' : x ∈ (↑Y : Set Fine) := hx
        simp [restr, hx', laplacianCutoffComm, h₀, hLz, a₀]
      · have hx' : x ∉ (↑Y : Set Fine) := hx
        simp [restr, hx']
    rw [hz, n2_zero]
    dsimp only [E, Q]
    positivity

end WalkLocal
end CoreLean
