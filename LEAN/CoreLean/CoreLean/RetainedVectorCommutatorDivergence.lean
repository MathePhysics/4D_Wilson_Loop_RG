import CoreLean.RetainedVectorCommutator
import CoreLean.RetainedVectorCommutatorBoundary

/-! The twenty linear divergence sources of the retained vector commutator. -/

namespace CoreLean.WalkLocal

open Lattices SequenceAverages SFBounds SmallFieldDecay PairConcrete WalkCommutators
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {S : SeqDom} {N : ℕ}
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Scalars" => Form0 N (SequenceAverages.N0 S)
local notation "Op" => Module.End ℂ Forms

private abbrev VectorDivergenceIndex (μ : Fin 4) :=
  (({ν : Fin 4 // ν ≠ μ} × Bool) ⊕ Fin 4) × Bool

private theorem vectorDivergenceIndex_card (μ : Fin 4) :
    Fintype.card (VectorDivergenceIndex μ) = 20 := by
  classical
  have h := Fintype.card_subtype_compl (fun ν : Fin 4 => ν = μ)
  simp only [Fintype.card_fin, Fintype.card_subtype_eq] at h
  simp [VectorDivergenceIndex, h]

private structure VectorDivergenceTerm where
  source : Bool × Fin 4
  output : Bool × Fin 4
  component : Fin 4
  sign : ℂ

private def vectorDivergenceTerm (μ : Fin 4) (k : Fin 20) : VectorDivergenceTerm :=
  let t := (Fintype.equivFinOfCardEq (vectorDivergenceIndex_card μ)).symm k
  let spec : VectorDivergenceTerm :=
    match t.1 with
    | .inl (ν, false) => ⟨(false, ν), (true, ν), μ, -1⟩
    | .inl (ν, true) => ⟨(false, ν), (true, μ), ν, 1⟩
    | .inr ν => ⟨(true, μ), (false, ν), ν, -1⟩
  if t.2 then { spec with source := spec.output, output := spec.source } else spec

private theorem vectorDivergenceTerm_sign (μ : Fin 4) (i : Fin 20) :
    ‖(vectorDivergenceTerm μ i).sign‖ = 1 := by
  unfold vectorDivergenceTerm
  generalize (Fintype.equivFinOfCardEq (vectorDivergenceIndex_card μ)).symm i = t
  rcases t with ⟨⟨ν, b⟩ | ν, k⟩
  · cases b <;> cases k <;> simp
  · cases k <;> simp

/-- The value supremum controls each component on the selected sites. -/
theorem retained_vector_region_value (A : Forms) (X : Set Fine) (ν : Fin 4)
    {z : Fine} (hz : z ∈ X) : ‖A ν z‖ ≤ retainedVectorRegionNorm A X := by
  apply le_csSup
  · apply (Set.finite_range (fun t : Fin 4 × Fine => ‖A t.1 t.2‖)).bddAbove.mono
    rintro _ ⟨i, x, _, rfl⟩
    exact ⟨(i, x), rfl⟩
  · exact ⟨ν, z, hz, rfl⟩

theorem retained_vector_region_norm_nonneg (A : Forms) (X : Set Fine) :
    0 ≤ retainedVectorRegionNorm A X := by
  apply Real.sSup_nonneg
  rintro _ ⟨_, _, _, rfl⟩
  exact norm_nonneg _

/-- The two divergence directions of each of the ten products, for each
output component. The Boolean selects the orientation. -/
def retainedVectorDivergenceDirection (μ : Fin 4) (i : Fin 20) : Bool × Fin 4 :=
  (vectorDivergenceTerm μ i).output

/-- The transported cutoff source before restriction to Dirichlet sites. -/
def retainedVectorDivergenceRawSource (U : Config N (SequenceAverages.N0 S))
    (h : Fine → ℝ) (μ : Fin 4) (i : Fin 20) : Forms →ₗ[ℂ] Scalars :=
  let t := vectorDivergenceTerm μ i
  let A := sD t.source.1 U t.source.2
  let dh := dF (aC S) A.σ (fun z => (h z : ℂ))
  { toFun := fun u x => t.sign • (dh x • A.T (u t.component) x)
    map_add' := by
      intro u v
      funext x
      simp only [Pi.add_apply, Shift.T_add, smul_add]
    map_smul' := by
      intro r u
      funext x
      simp only [Pi.smul_apply, Shift.T_smul, RingHom.id_apply, smul_smul]
      congr 1
      ring }

/-- Each divergence source is restricted to the Dirichlet sites. -/
def retainedVectorDivergenceSource (D : Set Fine) (U : Config N (SequenceAverages.N0 S))
    (h : Fine → ℝ) (μ : Fin 4) (i : Fin 20) : Forms →ₗ[ℂ] Scalars :=
  piD D ∘ₗ retainedVectorDivergenceRawSource U h μ i

theorem retained_vector_divergence_source_supported (D : Set Fine)
    (U : Config N (SequenceAverages.N0 S)) (h : Fine → ℝ) (μ : Fin 4) (i : Fin 20)
    (A : Forms) {x : Fine} (hx : x ∉ D) :
    retainedVectorDivergenceSource D U h μ i A x = 0 := by
  simp only [retainedVectorDivergenceSource, LinearMap.comp_apply, piD_apply, ite_eq_right hx]

private theorem vectorDivergenceSource_shift (U : Config N (SequenceAverages.N0 S))
    (b : Bool) (κ : Fin 4) (h : Fine → ℝ) (w : Scalars) (z : Fine) :
    dF (aC S) (sD b U κ).σ (fun x => (h x : ℂ)) z • (sD b U κ).T w z =
      walkCubeCutoffDifference b κ h z • Ad (U.val ⟨z, κ, b⟩) (w (walkCubeShift b κ z)) := by
  cases b <;> rfl

set_option maxHeartbeats 800000 in
-- The source component projects through the enumeration of the twenty terms.
/-- Each actual restricted source has the constant from the first
difference of the cutoff and the single-bond transport bound. -/
theorem retained_vector_divergence_source_bound (D : Set Fine)
    (U : Config N (SequenceAverages.N0 S)) (h : Fine → ℝ) {m : ℝ} (hm : 0 ≤ m)
    (hFirst : ∀ b κ x, ‖walkCubeCutoffDifference b κ h x‖ ≤ m)
    (hLink : ∀ b κ x, x ∈ D → walkCubeCutoffDifference b κ h x ≠ 0 →
      ∀ Z : Matrix (Fin N) (Fin N) ℂ, ‖Ad (U.val ⟨x, κ, b⟩) Z‖ ≤ 2 * ‖Z‖)
    (A : Forms) (μ : Fin 4) (i : Fin 20) (z : Fine) :
    ‖retainedVectorDivergenceSource D U h μ i A z‖ ≤
      2 * m * retainedVectorRegionNorm A (retainedVectorNeighbours z) := by
  classical
  let t := vectorDivergenceTerm μ i
  let W := sD t.source.1 U t.source.2
  let a := walkCubeCutoffDifference t.source.1 t.source.2 h z
  let v := A t.component (walkCubeShift t.source.1 t.source.2 z)
  let M := retainedVectorRegionNorm A (retainedVectorNeighbours z)
  have hM : 0 ≤ M := retained_vector_region_norm_nonneg _ _
  have hR : 0 ≤ 2 * m * M := mul_nonneg (mul_nonneg (by norm_num) hm) hM
  by_cases hz : z ∈ D
  · have hEq : retainedVectorDivergenceSource D U h μ i A z =
        t.sign • (a • Ad (U.val ⟨z, t.source.2, t.source.1⟩) v) := by
      simp only [retainedVectorDivergenceSource, LinearMap.comp_apply, piD_apply, ite_eq_left hz]
      change t.sign • (dF (aC S) W.σ (fun x => (h x : ℂ)) z • W.T (A t.component) z) = _
      exact congrArg (fun Z : Matrix (Fin N) (Fin N) ℂ => t.sign • Z)
        (vectorDivergenceSource_shift U t.source.1 t.source.2 h (A t.component) z)
    rw [hEq]
    by_cases hA : a = 0
    · rw [hA, zero_smul, smul_zero, norm_zero]
      exact hR
    · have hD : ‖a‖ ≤ m := hFirst t.source.1 t.source.2 z
      have hV : ‖v‖ ≤ M := retained_vector_region_value _ _ _ ⟨t.source.1, t.source.2, rfl⟩
      have hT := (hLink t.source.1 t.source.2 z hz hA v).trans
        (mul_le_mul_of_nonneg_left hV (by norm_num : (0 : ℝ) ≤ 2))
      have hs : ‖t.sign‖ = 1 := vectorDivergenceTerm_sign μ i
      rw [norm_smul, norm_smul, hs, one_mul]
      exact (mul_le_mul hD hT (norm_nonneg _) hm).trans_eq (by ring)
  · rw [retained_vector_divergence_source_supported D U h μ i A hz, norm_zero]
    exact hR

variable [NeZero N]

/-- The linear remainder includes the differences of the omitted boundary
values. Subtracting the full restricted divergence keeps the definition
on the original physical commutator. -/
def retainedVectorDivergenceRemainder {G : GaugeGroup N} (hG : G.LieInput)
    (D : Set Fine) (U : Config N (SequenceAverages.N0 S)) (h : Fine → ℝ) : Op :=
  retainedVectorCommutator hG U h - LinearMap.pi fun μ =>
    ∑ i : Fin 20,
      let dir := retainedVectorDivergenceDirection μ i
      retainedCommutatorSignedDiffL U dir.1 dir.2 ∘ₗ retainedVectorDivergenceSource D U h μ i

/-- Exact linear decomposition on all fine sites, evaluated on the
retained bonds in the commutator lemma. -/
theorem retained_vector_divergence_identity {G : GaugeGroup N} (hG : G.LieInput)
    (D : Set Fine) (U : Config N (SequenceAverages.N0 S)) (h : Fine → ℝ)
    (A : Forms) (μ : Fin 4) (x : Fine) :
    retainedVectorCommutator hG U h A μ x =
      (∑ i : Fin 20,
        let dir := retainedVectorDivergenceDirection μ i
        signedDiff dir.1 (aC S) U dir.2 (retainedVectorDivergenceSource D U h μ i A) x) +
      retainedVectorDivergenceRemainder hG D U h A μ x := by
  simp only [retainedVectorDivergenceRemainder, LinearMap.sub_apply, Pi.sub_apply,
    LinearMap.pi_apply, LinearMap.sum_apply, Finset.sum_apply, LinearMap.comp_apply,
    retainedCommutatorSignedDiffL_apply, add_sub_cancel]

omit [NeZero N] in
private theorem retained_vector_divergence_raw_term
    (U : Config N (SequenceAverages.N0 S)) (h : Fine → ℝ) (A : Forms)
    (μ : Fin 4) (i : Fin 20) (x : Fine) :
    let t := vectorDivergenceTerm μ i
    let W := sD t.source.1 U t.source.2
    let V := sD t.output.1 U t.output.2
    signedDiff t.output.1 (aC S) U t.output.2 (retainedVectorDivergenceRawSource U h μ i A) x =
      t.sign • V.D (aC S) (mulF (dF (aC S) W.σ (fun z => (h z : ℂ))) (W.T (A t.component))) x := by
  intro t W V
  rw [← retainedCommutatorSignedDiffL_apply]
  let g := mulF (dF (aC S) W.σ (fun z => (h z : ℂ))) (W.T (A t.component))
  change retainedCommutatorSignedDiffL U t.output.1 t.output.2 (t.sign • g) x = _
  rw [map_smul]
  rfl

omit [NeZero N] in
private theorem retained_vector_sum_ne (μ : Fin 4) (g : Fin 4 → Matrix (Fin N) (Fin N) ℂ) :
    ∑ ν : {ν : Fin 4 // ν ≠ μ}, g ν = ∑ ν : Fin 4, if ν ≠ μ then g ν else 0 := by
  classical
  rw [← Finset.sum_filter]
  exact (Finset.sum_subtype _ (fun _ => by simp) g).symm

private theorem vectorDivergenceIndex_sum {M : Type} [AddCommMonoid M] (μ : Fin 4)
    (g : VectorDivergenceTerm → M) :
    let pair (b d : Bool × Fin 4) (ν : Fin 4) (r : ℂ) :=
      g ⟨d, b, ν, r⟩ + g ⟨b, d, ν, r⟩
    (∑ i : Fin 20, g (vectorDivergenceTerm μ i)) =
      (∑ ν : {ν : Fin 4 // ν ≠ μ},
        (pair (false, ν) (true, μ) ν 1 + pair (false, ν) (true, ν) μ (-1))) +
      ∑ ν : Fin 4, pair (true, μ) (false, ν) ν (-1) := by
  intro pair
  let e := Fintype.equivFinOfCardEq (vectorDivergenceIndex_card μ)
  rw [← Equiv.sum_comp e (fun i => g (vectorDivergenceTerm μ i))]
  simp only [vectorDivergenceTerm, e, Equiv.symm_apply_apply]
  rw [Fintype.sum_prod_type, Fintype.sum_sum_type]
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, ite_true, Bool.false_eq_true, ite_false, pair]

omit [NeZero N] in
set_option maxHeartbeats 500000 in
-- The three product identities evaluate two signed shifts each.
private theorem retained_vector_divergence_raw_sum (U : Config N (SequenceAverages.N0 S))
    (h : Fine → ℝ) (A : Forms) (μ : Fin 4) (x : Fine) :
    let a := aC S
    let t (i : Fin 20) := vectorDivergenceTerm μ i
    let hf := fun z => (h z : ℂ)
    (∑ i : Fin 20, signedDiff (t i).output.1 a U (t i).output.2
      (retainedVectorDivergenceRawSource U h μ i A) x) =
      (∑ ν : Fin 4, if ν ≠ μ then
        divPart a (sBw U ν) (sFw U ν) hf (A μ) x -
          divPart a (sBw U ν) (sFw U μ) hf (A ν) x else 0) +
      ∑ ν : Fin 4, divPart a (sFw U μ) (sBw U ν) hf (A ν) x := by
  classical
  intro a t hf
  let g := fun t : VectorDivergenceTerm =>
    let W := sD t.source.1 U t.source.2
    let V := sD t.output.1 U t.output.2
    t.sign • V.D a (mulF (dF a W.σ hf) (W.T (A t.component))) x
  have hg :
      (∑ i : Fin 20, signedDiff (t i).output.1 a U (t i).output.2
        (retainedVectorDivergenceRawSource U h μ i A) x) =
      ∑ i : Fin 20, g (vectorDivergenceTerm μ i) :=
    Finset.sum_congr rfl fun i _ => retained_vector_divergence_raw_term U h A μ i x
  let p (b d : Bool × Fin 4) (ν : Fin 4) (s : ℂ) :=
    g ⟨d, b, ν, s⟩ + g ⟨b, d, ν, s⟩
  have hc (ν : Fin 4) : p (false, ν) (true, μ) ν 1 =
      -divPart a (sBw U ν) (sFw U μ) hf (A ν) x := by
    simp only [p, g, sD, one_smul, ite_true, Bool.false_eq_true, ite_false, divPart,
      Pi.neg_apply, Pi.sub_apply]
    abel
  have hd (ν : Fin 4) : p (false, ν) (true, ν) μ (-1) =
      divPart a (sBw U ν) (sFw U ν) hf (A μ) x := by
    simp only [p, g, sD, neg_one_smul, ite_true, Bool.false_eq_true, ite_false, divPart,
      Pi.neg_apply, Pi.sub_apply]
    abel
  have hb (ν : Fin 4) : p (true, μ) (false, ν) ν (-1) =
      divPart a (sFw U μ) (sBw U ν) hf (A ν) x := by
    simp only [p, g, sD, neg_one_smul, ite_true, Bool.false_eq_true, ite_false, divPart,
      Pi.neg_apply, Pi.sub_apply]
    abel
  have he :
      (∑ i : Fin 20, g (vectorDivergenceTerm μ i)) =
        (∑ ν : {ν : Fin 4 // ν ≠ μ}, (p (false, ν) (true, μ) ν 1 +
          p (false, ν) (true, ν) μ (-1))) +
        ∑ ν : Fin 4, p (true, μ) (false, ν) ν (-1) :=
    vectorDivergenceIndex_sum μ g
  have hNe := retained_vector_sum_ne μ (fun ν =>
    divPart a (sBw U ν) (sFw U ν) hf (A μ) x - divPart a (sBw U ν) (sFw U μ) hf (A ν) x)
  refine hg.trans (he.trans (congrArg₂ (· + ·) ?_ ?_))
  · refine Finset.sum_congr rfl (fun ν _ => ?_) |>.trans hNe
    rw [hc, hd, add_comm, ← sub_eq_add_neg]
  · exact Finset.sum_congr rfl fun ν _ => hb ν

/-- The linear remainder equals the sum of the ten second-difference
remainders, the curvature and constraint commutators, and the twenty
boundary values from the omitted neighbours. -/
theorem retained_vector_divergence_remainder_eq {G : GaugeGroup N} (hG : G.LieInput)
    (D : Set Fine) (U : Config N (SequenceAverages.N0 S)) (h : Fine → ℝ)
    (A : Forms) (μ : Fin 4) (x : Fine) :
    let a := aC S
    let hf := fun z => (h z : ℂ)
    let O := SequenceAverages.constraintOp S (fun _ => True)
      (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) U 1
    retainedVectorDivergenceRemainder hG D U h A μ x =
      (((∑ ν, if ν ≠ μ then
        restPart a (sBw U ν) (sFw U ν) hf (A μ) x -
          restPart a (sBw U ν) (sFw U μ) hf (A ν) x else 0) +
        ∑ ν, restPart a (sFw U μ) (sBw U ν) hf (A ν) x) +
      (hf x • hessOp' a hG U A μ x - hessOp' a hG U (mulF1 hf A) μ x) +
      (hf x • O A μ x - O (mulF1 hf A) μ x)) +
      ∑ i : Fin 20,
        let dir := retainedVectorDivergenceDirection μ i
        retainedCommutatorBoundary U D dir.1 dir.2 (retainedVectorDivergenceRawSource U h μ i A) x := by
  intro a hf O
  have hEq := Kvec_div a hG U O hf A μ x
  change retainedVectorCommutator hG U h A μ x = _ at hEq
  rw [← retained_vector_divergence_raw_sum U h A μ x] at hEq
  have hSplit :
      (∑ i : Fin 20, let dir := retainedVectorDivergenceDirection μ i
        signedDiff dir.1 a U dir.2 (retainedVectorDivergenceRawSource U h μ i A) x) =
      (∑ i : Fin 20, let dir := retainedVectorDivergenceDirection μ i
        signedDiff dir.1 a U dir.2 (retainedVectorDivergenceSource D U h μ i A) x) +
      ∑ i : Fin 20, let dir := retainedVectorDivergenceDirection μ i
        retainedCommutatorBoundary U D dir.1 dir.2 (retainedVectorDivergenceRawSource U h μ i A) x := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => congrFun
      (retained_commutator_boundary_split U D (retainedVectorDivergenceDirection μ i).1
        (retainedVectorDivergenceDirection μ i).2 (retainedVectorDivergenceRawSource U h μ i A)) x
  simp only [retainedVectorDivergenceDirection, a] at hSplit
  rw [hSplit] at hEq
  rw [retainedVectorDivergenceRemainder]
  simp only [LinearMap.sub_apply, Pi.sub_apply, LinearMap.pi_apply, LinearMap.sum_apply,
    Finset.sum_apply, LinearMap.comp_apply, retainedCommutatorSignedDiffL_apply,
    retainedVectorDivergenceDirection]
  rw [hEq]
  abel

omit [NeZero N] in
private theorem vectorDivergenceShift_near (b : Bool) (κ : Fin 4) (z : Fine) :
    Blocks.dinf (walkCubeShift b κ z) z ≤ 1 := by
  cases b
  · exact dinf_sub_unit z κ
  · exact dinf_add_unit z κ

omit [NeZero N] in
private theorem vectorSignedDiff_local_eq (U : Config N (SequenceAverages.N0 S))
    (b : Bool) (κ : Fin 4) (g g' : Scalars) (x : Fine)
    (hx : g x = g' x) (hy : g (walkCubeShift b κ x) = g' (walkCubeShift b κ x)) :
    signedDiff b (aC S) U κ g x = signedDiff b (aC S) U κ g' x := by
  cases b
  · change g (x - unit _ κ) = g' (x - unit _ κ) at hy
    simp only [signedDiff, Bool.false_eq_true, ite_false, Dbw, hy, hx]
  · change g (x + unit _ κ) = g' (x + unit _ κ) at hy
    simp only [signedDiff, ite_true, Dfw, hy, hx]

omit [NeZero N] in
private theorem vectorDivergenceSource_near_eq (D : Set Fine)
    (U : Config N (SequenceAverages.N0 S)) (h : Fine → ℝ) (μ : Fin 4) (i : Fin 20)
    (A A' : Forms) (z : Fine) (hEq : ∀ ν w, Blocks.dinf w z ≤ 1 → A ν w = A' ν w) :
    retainedVectorDivergenceSource D U h μ i A z =
      retainedVectorDivergenceSource D U h μ i A' z := by
  classical
  by_cases hz : z ∈ D
  · simp only [retainedVectorDivergenceSource, LinearMap.comp_apply, piD_apply, ite_eq_left hz]
    let t := vectorDivergenceTerm μ i
    let W := sD t.source.1 U t.source.2
    let dh := dF (aC S) W.σ (fun w => (h w : ℂ))
    change t.sign • (dh z • Ad (W.W z) (A t.component (W.σ z))) =
      t.sign • (dh z • Ad (W.W z) (A' t.component (W.σ z)))
    have hNear : Blocks.dinf (W.σ z) z ≤ 1 := by
      change Blocks.dinf ((sD t.source.1 U t.source.2).σ z) z ≤ 1
      rw [sD_σ]
      exact dinf_shv_le S t.source.1 t.source.2 z
    rw [hEq _ _ hNear]
  · rw [retained_vector_divergence_source_supported D U h μ i A hz,
      retained_vector_divergence_source_supported D U h μ i A' hz]

/-- The linear remainder only needs the original commutator value and the
form on the two-step stencil of the divergence. -/
theorem retained_vector_divergence_remainder_near_eq {G : GaugeGroup N} (hG : G.LieInput)
    (D : Set Fine) (U : Config N (SequenceAverages.N0 S)) (h : Fine → ℝ)
    (A A' : Forms) (μ : Fin 4) (x : Fine)
    (hEq : ∀ ν z, Blocks.dinf z x ≤ 2 → A ν z = A' ν z)
    (hK : retainedVectorCommutator hG U h A μ x = retainedVectorCommutator hG U h A' μ x) :
    retainedVectorDivergenceRemainder hG D U h A μ x =
      retainedVectorDivergenceRemainder hG D U h A' μ x := by
  simp only [retainedVectorDivergenceRemainder, LinearMap.sub_apply, Pi.sub_apply,
    LinearMap.pi_apply, LinearMap.sum_apply, Finset.sum_apply, LinearMap.comp_apply,
    retainedCommutatorSignedDiffL_apply, hK]
  apply congrArg (fun Z : Matrix (Fin N) (Fin N) ℂ => retainedVectorCommutator hG U h A' μ x - Z)
  refine Finset.sum_congr rfl fun i _ => ?_
  let b := (retainedVectorDivergenceDirection μ i).1
  let κ := (retainedVectorDivergenceDirection μ i).2
  let g := retainedVectorDivergenceSource D U h μ i A
  let g' := retainedVectorDivergenceSource D U h μ i A'
  have h (z : Fine) (hz : Blocks.dinf z x ≤ 1) : g z = g' z := by
    apply vectorDivergenceSource_near_eq
    intro ν w hw
    exact hEq ν w ((Blocks.dinf_triangle w z x).trans (Nat.add_le_add hw hz))
  have hx := h x (by rw [dinf_self'']; omega)
  have hy := h (walkCubeShift b κ x) (vectorDivergenceShift_near b κ x)
  exact vectorSignedDiff_local_eq U b κ g g' x hx hy

omit [NeZero N] in
private theorem vectorDivergenceSource_cutoff_zero (D : Set Fine)
    (U : Config N (SequenceAverages.N0 S)) (h : Fine → ℝ) (μ : Fin 4) (i : Fin 20)
    (A : Forms) (z : Fine) (hZero : ∀ w, Blocks.dinf w z ≤ 1 → h w = 0) :
    retainedVectorDivergenceSource D U h μ i A z = 0 := by
  classical
  by_cases hz : z ∈ D
  · simp only [retainedVectorDivergenceSource, LinearMap.comp_apply, piD_apply, ite_eq_left hz]
    let t := vectorDivergenceTerm μ i
    let W := sD t.source.1 U t.source.2
    change t.sign • (dF (aC S) W.σ (fun w => (h w : ℂ)) z • W.T (A t.component) z) = 0
    have hZ := hZero z (by rw [dinf_self'']; omega)
    have hW : h (W.σ z) = 0 := by
      apply hZero
      change Blocks.dinf ((sD t.source.1 U t.source.2).σ z) z ≤ 1
      rw [sD_σ]
      exact dinf_shv_le S t.source.1 t.source.2 z
    simp only [WalkCommutators.dF, hW, hZ, Complex.ofReal_zero, sub_self, mul_zero,
      zero_smul, smul_zero]
  · exact retained_vector_divergence_source_supported D U h μ i A hz

/-- A vanishing cutoff on the two-step stencil makes the remainder zero
where the physical commutator vanishes. -/
theorem retained_vector_divergence_remainder_cutoff_zero {G : GaugeGroup N} (hG : G.LieInput)
    (D : Set Fine) (U : Config N (SequenceAverages.N0 S)) (h : Fine → ℝ)
    (A : Forms) (μ : Fin 4) (x : Fine)
    (hZero : ∀ z, Blocks.dinf z x ≤ 2 → h z = 0)
    (hK : retainedVectorCommutator hG U h A μ x = 0) :
    retainedVectorDivergenceRemainder hG D U h A μ x = 0 := by
  simp only [retainedVectorDivergenceRemainder, LinearMap.sub_apply, Pi.sub_apply,
    LinearMap.pi_apply, LinearMap.sum_apply, Finset.sum_apply, LinearMap.comp_apply,
    retainedCommutatorSignedDiffL_apply, hK, zero_sub, neg_eq_zero]
  apply Finset.sum_eq_zero
  intro i _
  let b := (retainedVectorDivergenceDirection μ i).1
  let κ := (retainedVectorDivergenceDirection μ i).2
  let g := retainedVectorDivergenceSource D U h μ i A
  have hG (z : Fine) (hz : Blocks.dinf z x ≤ 1) : g z = 0 :=
    vectorDivergenceSource_cutoff_zero D U h μ i A z (fun w hw =>
      hZero w ((Blocks.dinf_triangle w z x).trans (Nat.add_le_add hw hz)))
  have hx := hG x (by rw [dinf_self'']; omega)
  have hy := hG (walkCubeShift b κ x) (vectorDivergenceShift_near b κ x)
  change signedDiff b (aC S) U κ g x = 0
  rw [vectorSignedDiff_local_eq U b κ g 0 x hx hy]
  have hz := map_zero (retainedCommutatorSignedDiffL U b κ)
  exact congrFun (retainedCommutatorSignedDiffL_apply U b κ 0 ▸ hz) x

end

end CoreLean.WalkLocal
