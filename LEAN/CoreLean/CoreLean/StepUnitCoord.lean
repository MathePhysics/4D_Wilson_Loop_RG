module

public import CoreLean.PresLieBase
public import CoreLean.UnitInverseAt
public import CoreLean.ConjAlgebra
public import Mathlib.Data.Matrix.ColumnRowPartitioned

@[expose] public section

/-! # Operators on the `𝔤`-valued data as matrices (for the Gaussian integrals of `def:fluctuation-activities`)

For a set `R` of bonds the functions on `R` with values in `𝔤` are the real combinations of the functions with the
value `e_a` at one bond, `(e_a)` the orthonormal basis `hsBasis` of `𝔤` for the pairing `⟨X, Y⟩ = tr XY`; those with values
in `𝔤^c` are the complex combinations.
* `cvec`, `cco`: the function with given coordinates, the coordinates of a function;
* `mop`: the matrix of an operator between the functions on two sets of bonds; `mop_mulVec`, `mop_comp`;
* `mop_norm_le`: the operator norm of the matrix from a bound of the operator in `Σ_c|μ(c)|²`;
* `mop_form`: the quadratic form of the matrix. -/

open scoped Classical Matrix Matrix.Norms.L2Operator
open Matrix

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkLocal RetainedUnit ConjAlgebra

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) {S : SeqDom}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- The orthonormal basis of `𝔤`. -/
def eb (a : Fin (Module.finrank ℝ (HS hG))) : Mat := ((hsBasis hG a : ↥(lieSub hG)) : Mat)

/-- The indices of the coordinates of the `𝔤`-valued functions on the set `R` of bonds. -/
abbrev Cix (R : Set (LBond S)) : Type := {c : LBond S // c ∈ R} × Fin (Module.finrank ℝ (HS hG))

lemma eb_lie (a : Fin (Module.finrank ℝ (HS hG))) : eb hG a ∈ G.lie := (hsBasis hG a).2

lemma eb_herm (a : Fin (Module.finrank ℝ (HS hG))) : (eb hG a)ᴴ = eb hG a := (GaugeGroup.mem_lie_iff.1 (eb_lie hG a)).2

lemma ntr_eb (a a' : Fin (Module.finrank ℝ (HS hG))) : ntr (eb hG a * eb hG a') = if a = a' then 1 else 0 := by
  have h := hsBasis_orthonormal hG a a'
  have e : ((ntr (eb hG a * eb hG a')).re : ℝ) = if a = a' then 1 else 0 := by
    rw [← h, hsInner, show ((hsBasis hG a : ↥(lieSub hG)) : Mat)ᴴ = eb hG a from eb_herm hG a]
    unfold ntr
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv, Complex.re_ofReal_mul, div_eq_inv_mul]
    rfl
  have him : (ntr (eb hG a * eb hG a')).im = 0 := by
    have h1 : starRingEnd ℂ (ntr (eb hG a * eb hG a')) = ntr (eb hG a * eb hG a') := by
      rw [← ntr_conjTranspose, conjTranspose_mul, eb_herm, eb_herm, ntr_mul_comm]
    exact Complex.conj_eq_iff_im.1 h1
  refine Complex.ext ?_ ?_
  · rw [e]; split_ifs <;> simp
  · rw [him]; split_ifs <;> simp

/-- The function on the bonds of `R` with the given coordinates, zero elsewhere. -/
def cvec (R : Set (LBond S)) (z : Cix hG R → ℂ) : LBond S → Mat := fun c =>
  if h : c ∈ R then ∑ a, z (⟨c, h⟩, a) • eb hG a else 0

/-- The coordinates of a function on the bonds of `R`. -/
def cco (R : Set (LBond S)) (f : LBond S → Mat) (i : Cix hG R) : ℂ := ntr (eb hG i.2 * f i.1.1)

lemma cvec_of_mem {R : Set (LBond S)} (z : Cix hG R → ℂ) (i : {c : LBond S // c ∈ R}) :
    cvec hG R z i.1 = ∑ a, z (i, a) • eb hG a := dite_eq_left i.2

lemma cvec_of_notMem {R : Set (LBond S)} (z : Cix hG R → ℂ) {c : LBond S} (hc : c ∉ R) : cvec hG R z c = 0 :=
  dite_eq_right hc

lemma cco_cvec {R : Set (LBond S)} (z : Cix hG R → ℂ) : cco hG R (cvec hG R z) = z := by
  funext i
  unfold cco
  rw [cvec_of_mem hG z i.1, Finset.mul_sum, ntr_sum, Finset.sum_eq_single i.2]
  · rw [mul_smul_comm, ntr_smul, ntr_eb, ite_eq_left rfl, mul_one]
  · intro a _ ha
    rw [mul_smul_comm, ntr_smul, ntr_eb, ite_eq_right (Ne.symm ha), mul_zero]
  · exact fun h => absurd (Finset.mem_univ _) h

/-- An element of `𝔤` is the combination of the basis with its coordinates. -/
lemma sum_eb_lie {X : Mat} (hX : X ∈ G.lie) : ∑ a, ntr (eb hG a * X) • eb hG a = X := by
  obtain ⟨r, hr⟩ : ∃ r : Fin (Module.finrank ℝ (HS hG)) → ℝ, X = ∑ a, ((r a : ℝ) : ℂ) • eb hG a := by
    obtain ⟨Y, rfl⟩ : ∃ Y : ↥(lieSub hG), (Y : Mat) = X := ⟨⟨X, hX⟩, rfl⟩
    refine ⟨fun a => (hsBasis hG).repr Y a, ?_⟩
    refine (congrArg Subtype.val ((hsBasis hG).sum_repr Y)).symm.trans ?_
    rw [Submodule.coe_sum]
    exact Finset.sum_congr rfl fun a _ => by rw [Submodule.coe_smul, Complex.coe_smul]; rfl
  have hc : ∀ a, ntr (eb hG a * X) = r a := fun a => by
    rw [hr, Finset.mul_sum, ntr_sum, Finset.sum_eq_single a]
    · rw [mul_smul_comm, ntr_smul, ntr_eb, ite_eq_left rfl, mul_one]
    · intro a' _ ha
      rw [mul_smul_comm, ntr_smul, ntr_eb, ite_eq_right (Ne.symm ha), mul_zero]
    · exact fun h => absurd (Finset.mem_univ _) h
  simp only [hc]
  exact hr.symm

/-- An element of `𝔤^c` is the combination of the basis with its coordinates. -/
lemma sum_eb_lieC {X : Mat} (hX : X ∈ G.lieC) : ∑ a, ntr (eb hG a * X) • eb hG a = X := by
  have hXs : Xᴴ ∈ G.lieC := CoreLean.GaugeGroup.conjTranspose_mem_lieC hX
  have h1 : (1 / 2 : ℂ) • (X + Xᴴ) ∈ G.lie := GaugeGroup.mem_lie_iff.2
    ⟨(G.lieCSubmodule hG).smul_mem _ ((G.lieCSubmodule hG).add_mem hX hXs), by
      rw [conjTranspose_smul, conjTranspose_add, conjTranspose_conjTranspose, add_comm]; congr 1; simp⟩
  have h2 : (-(Complex.I / 2)) • (X - Xᴴ) ∈ G.lie := GaugeGroup.mem_lie_iff.2
    ⟨(G.lieCSubmodule hG).smul_mem _ ((G.lieCSubmodule hG).sub_mem hX hXs), by
      rw [conjTranspose_smul, conjTranspose_sub, conjTranspose_conjTranspose, ← neg_sub X, smul_neg, ← neg_smul]
      congr 1; simp [neg_div]⟩
  have e : X = (1 / 2 : ℂ) • (X + Xᴴ) + Complex.I • ((-(Complex.I / 2)) • (X - Xᴴ)) := by
    rw [smul_smul, show Complex.I * -(Complex.I / 2) = 1 / 2 by
      rw [mul_neg, mul_div_assoc', Complex.I_mul_I]; ring, ← smul_add, add_add_sub_cancel, ← two_smul ℂ X, smul_smul]
    norm_num
  have k1 := sum_eb_lie hG h1
  have k2 := sum_eb_lie hG h2
  generalize (1 / 2 : ℂ) • (X + Xᴴ) = X₁ at e k1
  generalize (-(Complex.I / 2)) • (X - Xᴴ) = X₂ at e k2
  subst e
  have : ∀ a, ntr (eb hG a * (X₁ + Complex.I • X₂)) • eb hG a =
      ntr (eb hG a * X₁) • eb hG a + Complex.I • (ntr (eb hG a * X₂) • eb hG a) := fun a => by
    rw [mul_add, ntr_add', mul_smul_comm, ntr_smul, add_smul, mul_smul]
  simp only [this]
  rw [Finset.sum_add_distrib, ← Finset.smul_sum, k1, k2]

lemma cvec_cco {R : Set (LBond S)} {f : LBond S → Mat} (hf : ∀ c ∈ R, f c ∈ G.lieC) :
    cvec hG R (cco hG R f) = restrBonds R f := by
  funext c
  rw [restr_apply]
  by_cases hc : c ∈ R
  · rw [cvec_of_mem hG _ ⟨c, hc⟩, ite_eq_left hc]
    simp only [cco]
    exact sum_eb_lieC hG (hf c hc)
  · rw [cvec_of_notMem hG _ hc, ite_eq_right hc]

lemma eb_lieC (a : Fin (Module.finrank ℝ (HS hG))) : eb hG a ∈ G.lieC := (GaugeGroup.mem_lie_iff.1 (eb_lie hG a)).1

lemma cvec_lieC {R : Set (LBond S)} (z : Cix hG R → ℂ) (c : LBond S) : cvec hG R z c ∈ G.lieC := by
  by_cases hc : c ∈ R
  · rw [cvec_of_mem hG z ⟨c, hc⟩]
    exact (G.lieCSubmodule hG).sum_mem fun a _ => (G.lieCSubmodule hG).smul_mem _ (eb_lieC hG a)
  · rw [cvec_of_notMem hG z hc]; exact (G.lieCSubmodule hG).zero_mem

lemma cvec_herm {R : Set (LBond S)} (x : Cix hG R → ℝ) (c : LBond S) :
    (cvec hG R (fun i => (x i : ℂ)) c)ᴴ = cvec hG R (fun i => (x i : ℂ)) c := by
  by_cases hc : c ∈ R
  · rw [cvec_of_mem hG _ ⟨c, hc⟩, conjTranspose_sum]
    exact Finset.sum_congr rfl fun a _ => by rw [conjTranspose_smul, eb_herm]; simp
  · rw [cvec_of_notMem hG _ hc, conjTranspose_zero]

/-- **The norm of a function** is that of its coordinates. -/
lemma sum_hs2_cvec {R : Set (LBond S)} (z : Cix hG R → ℂ) : ∑ c, hs2 (cvec hG R z c) = ∑ i, ‖z i‖ ^ 2 := by
  have h1 : ∀ i : {c : LBond S // c ∈ R}, hs2 (cvec hG R z i.1) = ∑ a, ‖z (i, a)‖ ^ 2 := fun i => by
    rw [cvec_of_mem hG z i]
    unfold hs2
    rw [conjTranspose_sum, Finset.sum_mul, ntr_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum, ntr_sum, Finset.sum_eq_single a]
    · rw [conjTranspose_smul, eb_herm, smul_mul_smul_comm, ntr_smul, ntr_eb, ite_eq_left rfl, mul_one, Complex.star_def,
        ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    · intro a' _ ha
      rw [conjTranspose_smul, eb_herm, smul_mul_smul_comm, ntr_smul, ntr_eb, ite_eq_right (Ne.symm ha), mul_zero]
    · exact fun h => absurd (Finset.mem_univ _) h
  rw [Fintype.sum_prod_type, ← Finset.sum_congr rfl fun i _ => h1 i, sum_hs2_filter R _ fun c hc => cvec_of_notMem hG z hc]
  exact (Finset.sum_subtype _ (fun c => by simp) fun c => hs2 (cvec hG R z c))

/-- `cvec` is linear. -/
def cvecL (R : Set (LBond S)) : (Cix hG R → ℂ) →ₗ[ℂ] (LBond S → Mat) where
  toFun := cvec hG R
  map_add' z w := by
    funext c
    by_cases hc : c ∈ R
    · rw [Pi.add_apply, cvec_of_mem hG _ ⟨c, hc⟩, cvec_of_mem hG _ ⟨c, hc⟩, cvec_of_mem hG _ ⟨c, hc⟩,
        ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun a _ => add_smul _ _ _
    · rw [Pi.add_apply, cvec_of_notMem hG _ hc, cvec_of_notMem hG _ hc, cvec_of_notMem hG _ hc, add_zero]
  map_smul' t z := by
    funext c
    by_cases hc : c ∈ R
    · rw [Pi.smul_apply, cvec_of_mem hG _ ⟨c, hc⟩, cvec_of_mem hG _ ⟨c, hc⟩, RingHom.id_apply, Finset.smul_sum]
      exact Finset.sum_congr rfl fun a _ => by rw [Pi.smul_apply, smul_eq_mul, mul_smul]
    · rw [Pi.smul_apply, cvec_of_notMem hG _ hc, cvec_of_notMem hG _ hc, smul_zero]

/-- `cco` is linear. -/
def ccoL (R : Set (LBond S)) : (LBond S → Mat) →ₗ[ℂ] (Cix hG R → ℂ) where
  toFun := cco hG R
  map_add' f g := funext fun i => by
    show ntr (eb hG i.2 * (f i.1.1 + g i.1.1)) = _
    rw [mul_add, ntr_add']; rfl
  map_smul' t f := funext fun i => by
    show ntr (eb hG i.2 * (t • f i.1.1)) = _
    rw [mul_smul_comm, ntr_smul]; rfl

/-- **The matrix of an operator** between the functions on `R` and on `R'`. -/
def mop (R' R : Set (LBond S)) (A : (LBond S → Mat) →L[ℂ] (LBond S → Mat)) : Matrix (Cix hG R') (Cix hG R) ℂ :=
  LinearMap.toMatrix' ((ccoL hG R').comp ((A : (LBond S → Mat) →ₗ[ℂ] (LBond S → Mat)).comp (cvecL hG R)))

lemma mop_mulVec (R' R : Set (LBond S)) (A : (LBond S → Mat) →L[ℂ] (LBond S → Mat)) (z : Cix hG R → ℂ) :
    mop hG R' R A *ᵥ z = cco hG R' (A (cvec hG R z)) := by
  rw [mop, LinearMap.toMatrix'_mulVec]; rfl

lemma mop_add (R' R : Set (LBond S)) (A A' : (LBond S → Mat) →L[ℂ] (LBond S → Mat)) :
    mop hG R' R (A + A') = mop hG R' R A + mop hG R' R A' := by
  rw [mop, mop, mop, ← map_add]
  congr 1
  refine LinearMap.ext fun z => ?_
  exact (ccoL hG R').map_add _ _

lemma mop_sub (R' R : Set (LBond S)) (A A' : (LBond S → Mat) →L[ℂ] (LBond S → Mat)) :
    mop hG R' R (A - A') = mop hG R' R A - mop hG R' R A' := by
  rw [mop, mop, mop, ← map_sub]
  congr 1
  refine LinearMap.ext fun z => ?_
  exact (ccoL hG R').map_sub _ _

/-- **The matrix of a product** through the functions on `R''`. -/
lemma mop_comp (R' R'' R : Set (LBond S)) (A : (LBond S → Mat) →L[ℂ] (LBond S → Mat))
    {A' : (LBond S → Mat) →L[ℂ] (LBond S → Mat)} (hA' : PresLie G A') :
    mop hG R' R (A.comp ((restrBonds R'').comp A')) = mop hG R' R'' A * mop hG R'' R A' := by
  refine Matrix.toLin'.injective (LinearMap.ext fun z => ?_)
  rw [toLin'_apply, toLin'_apply, ← mulVec_mulVec, mop_mulVec, mop_mulVec, mop_mulVec,
    cvec_cco hG fun c _ => hA' _ (cvec_lieC hG z) c]
  rfl

/-- **The norm of the matrix** from a bound of the operator. -/
theorem mop_norm_le (R' R : Set (LBond S)) {A : (LBond S → Mat) →L[ℂ] (LBond S → Mat)} (hA : PresLie G A) {k : ℝ}
    (hk : 0 ≤ k) (h : ∀ μ : LBond S → Mat, (∀ c, c ∉ R → μ c = 0) →
      ∑ c ∈ Finset.univ.filter (· ∈ R'), hs2 (A μ c) ≤ k ^ 2 * ∑ c, hs2 (μ c)) : ‖mop hG R' R A‖ ≤ k := by
  rw [l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ hk fun z => ?_
  have h1 := h (cvec hG R (WithLp.ofLp z)) fun c hc => cvec_of_notMem hG _ hc
  rw [sum_hs2_cvec] at h1
  have h2 : ∑ c ∈ Finset.univ.filter (· ∈ R'), hs2 (A (cvec hG R (WithLp.ofLp z)) c) =
      ∑ i, ‖(mop hG R' R A *ᵥ (WithLp.ofLp z)) i‖ ^ 2 := by
    rw [mop_mulVec, ← sum_hs2_cvec hG, cvec_cco hG fun c _ => hA _ (cvec_lieC hG _) c,
      sum_hs2_filter R' _ fun c hc => by rw [restr_apply, ite_eq_right hc]]
    exact Finset.sum_congr rfl fun c hc => by rw [restr_apply, ite_eq_left (Finset.mem_filter.1 hc).2]
  rw [h2] at h1
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  refine (Real.sqrt_le_sqrt h1).trans ?_
  rw [Real.sqrt_mul (sq_nonneg k), Real.sqrt_sq hk]

/-- **The quadratic form of the matrix** at a real function. -/
lemma mop_form (R : Set (LBond S)) (A : (LBond S → Mat) →L[ℂ] (LBond S → Mat)) (hA : PresLie G A) (x : Cix hG R → ℝ) :
    ((fun i => (x i : ℂ)) ⬝ᵥ (mop hG R R A *ᵥ fun i => (x i : ℂ))) =
      ∑ c ∈ Finset.univ.filter (· ∈ R), ntr ((cvec hG R (fun i => (x i : ℂ)) c)ᴴ * A (cvec hG R fun i => (x i : ℂ)) c) := by
  rw [mop_mulVec, dotProduct, Fintype.sum_prod_type]
  have key : ∀ i : {c : LBond S // c ∈ R}, ∑ a, (x (i, a) : ℂ) * cco hG R (A (cvec hG R fun i => (x i : ℂ))) (i, a) =
      ntr ((cvec hG R (fun i => (x i : ℂ)) i.1)ᴴ * A (cvec hG R fun i => (x i : ℂ)) i.1) := fun i => by
    rw [cvec_herm, cvec_of_mem hG _ i, Finset.sum_mul, ntr_sum]
    exact Finset.sum_congr rfl fun a _ => by rw [smul_mul_assoc, ntr_smul]; rfl
  rw [Finset.sum_congr rfl fun i _ => key i]
  exact (Finset.sum_subtype _ (fun c => by simp) fun c =>
    ntr ((cvec hG R (fun i => (x i : ℂ)) c)ᴴ * A (cvec hG R fun i => (x i : ℂ)) c)).symm

end WalkFamilies
end CoreLean

end
