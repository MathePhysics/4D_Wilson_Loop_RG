import CoreLean.UnitLatticeIVUnit

/-! # The proof of `thm:unit-lattice`(iv)(a): the covariance of the kernel of the form

BALABAN_CORE.tex, l. 7929: under a gauge transformation `u` of `T^{(0)}` with values in `G`, applied to the pair, the
kernel of the form and the covariance at the transformed pair are those at the pair conjugated by the values of `u` at
the sites of `T^{(n)}`.
* The matrix `R` of `B ↦ Ad_ūB` in the coordinates `δ_b(e_a)` of the step is orthogonal (`coordMat_AdF_orthogonal`):
  on `𝔤` the coordinate `tr(e_a^*Y)` is the real coefficient `⟨e_a, Y⟩` of the orthonormal basis
  (`ntr_conjTranspose_mul_of_lie`, `sum_ntr_smul_hsBasis`), and `Ad_g` preserves `⟨·, ·⟩` (`hsInner_Ad`); the
  transformed coordinate fields expand as `Σ_k R(i, k)δ_{b_k}(e_{a_k}) = Ad_ū⁻¹δ_{b_i}(e_{a_i})`
  (`sum_coordMat_smul_fldO`). -/

open scoped Matrix.Norms.L2Operator Matrix

noncomputable section

namespace CoreLean
namespace RetainedUnit

open RelativeAverage

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-! ### The coordinates of the step and the adjoint action -/

section Coord

/-- `tr(X^*Y)` is real on `𝔤` and equals `⟨X, Y⟩` (both with the normalised trace): `X, Y` are Hermitian, so
`conj tr(XY) = tr(YX) = tr(XY)`. -/
lemma ntr_conjTranspose_mul_of_lie {G : GaugeGroup N} {X Y : Mat} (hX : X ∈ G.lie) (hY : Y ∈ G.lie) :
    ntr (Xᴴ * Y) = ((hsInner X Y : ℝ) : ℂ) := by
  set t := Matrix.trace (Xᴴ * Y) with ht
  have hs : (starRingEnd ℂ) t = t := by
    show star (Matrix.trace (Xᴴ * Y)) = Matrix.trace (Xᴴ * Y)
    rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hY.1, hX.1,
      Matrix.trace_mul_comm]
  have hr : ((t.re : ℝ) : ℂ) = t := Complex.conj_eq_iff_re.1 hs
  unfold ntr hsInner
  rw [← ht]
  conv_lhs => rw [← hr]
  push_cast
  ring

/-- `Ad_g` preserves `⟨X, Y⟩ = Re tr X^*Y` for a unitary `g`. -/
lemma hsInner_Ad {g : GLN} (hg : (g : Mat) ∈ Matrix.unitaryGroup (Fin N) ℂ) (X Y : Mat) :
    hsInner (Ad g X) (Ad g Y) = hsInner X Y := by
  unfold hsInner
  rw [SmallFieldDecay.Ad_conjTranspose hg, trace_Ad_mul, Ad_inv_Ad]

lemma Ad_Ad_inv_self (g : GLN) (X : Mat) : Ad g (Ad g⁻¹ X) = X := by
  rw [← Ad_mul, mul_inv_cancel, Ad_one]

lemma AdF_smul_form {n : ℕ} (w : Site n → GLN) (c : ℂ) (B : Form1 N n) : AdF w (c • B) = c • AdF w B := by
  funext μ z
  simp only [AdF, Pi.smul_apply, Ad_smul]

variable [NeZero N] {G : GaugeGroup N} (hG : G.LieInput)

/-- **The expansion in the orthonormal basis of `𝔤`**: `Y = Σ_a tr(e_a^*Y)e_a` for `Y ∈ 𝔤`. -/
lemma sum_ntr_smul_hsBasis {Y : Mat} (hY : Y ∈ G.lie) :
    ∑ a, ntr (((hsBasis hG a : ↥(lieSub hG)) : Mat)ᴴ * Y) • ((hsBasis hG a : ↥(lieSub hG)) : Mat) = Y := by
  let y : HS hG := (⟨Y, hY⟩ : ↥(lieSub hG))
  have h := (stdOrthonormalBasis ℝ (HS hG)).sum_repr' y
  have hval : ∀ (s : Finset (Fin (Module.finrank ℝ (HS hG)))) (f : Fin (Module.finrank ℝ (HS hG)) → HS hG),
      HS.val hG (∑ i ∈ s, f i) = ∑ i ∈ s, HS.val hG (f i) := fun s f => by
    induction s using Finset.induction_on with
    | empty => rfl
    | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, HS.val_add, ih]
  have he : ∀ a, ((hsBasis hG a : ↥(lieSub hG)) : Mat) = HS.val hG (stdOrthonormalBasis ℝ (HS hG) a) := fun a => by
    simp only [hsBasis, OrthonormalBasis.coe_toBasis]
    rfl
  have h2 := congrArg (HS.val hG) h
  rw [hval] at h2
  simp only [HS.val_smul] at h2
  refine Eq.trans (Finset.sum_congr rfl fun a _ => ?_) h2
  have ha : HS.val hG (stdOrthonormalBasis ℝ (HS hG) a) ∈ G.lie := by rw [← he a]; exact (hsBasis hG a).2
  rw [he a, ntr_conjTranspose_mul_of_lie ha hY]
  rfl

/-- **The matrix of `Ad_g` on `𝔤` is the transpose of that of `Ad_g⁻¹`**:
`Σ_a tr(e_c^*Ad_ge_a)e_a = Ad_g⁻¹e_c` for `g ∈ G`. -/
lemma sum_ntr_Ad_smul_hsBasis {g : GLN} (hg : g ∈ G.carrier) (c : Fin (Module.finrank ℝ (HS hG))) :
    ∑ a, ntr (((hsBasis hG c : ↥(lieSub hG)) : Mat)ᴴ * Ad g ((hsBasis hG a : ↥(lieSub hG)) : Mat)) •
      ((hsBasis hG a : ↥(lieSub hG)) : Mat) = Ad g⁻¹ ((hsBasis hG c : ↥(lieSub hG)) : Mat) := by
  have hY : Ad g⁻¹ ((hsBasis hG c : ↥(lieSub hG)) : Mat) ∈ G.lie :=
    GaugeGroup.Ad_mem_lie (G.carrier.inv_mem hg) (hsBasis hG c).2
  have key : ∀ a, ntr (((hsBasis hG c : ↥(lieSub hG)) : Mat)ᴴ * Ad g ((hsBasis hG a : ↥(lieSub hG)) : Mat)) =
      ntr (((hsBasis hG a : ↥(lieSub hG)) : Mat)ᴴ * Ad g⁻¹ ((hsBasis hG c : ↥(lieSub hG)) : Mat)) := fun a => by
    rw [ntr_conjTranspose_mul_of_lie (hsBasis hG c).2 (GaugeGroup.Ad_mem_lie hg (hsBasis hG a).2),
      ntr_conjTranspose_mul_of_lie (hsBasis hG a).2 hY,
      ← hsInner_Ad (G.unitary g hg) ((hsBasis hG a : ↥(lieSub hG)) : Mat)
        (Ad g⁻¹ ((hsBasis hG c : ↥(lieSub hG)) : Mat)), Ad_Ad_inv_self, hsInner_comm]
  exact (Finset.sum_congr rfl fun a _ => by rw [key a]).trans (sum_ntr_smul_hsBasis hG hY)

open Lattices SeqDom SequenceAverages MultiscaleAverages

/-- **The entries of the matrix of `B ↦ Ad_wB`**: `R(i, k) = 1_{b_i = b_k} tr(e_{a_i}^*Ad_{w(b_i)}e_{a_k})`. -/
lemma coordMat_AdF_apply (S : SeqDom) (n : ℕ) (Λ : Set (Tor (ellT S.L S.mT)))
    (w : Site (nn (hS S) S.mT S.k n) → GLN) (i k : IdxO hG S n Λ) :
    coordMat hG S n Λ Λ (AdF w) i k = if i.1 = k.1 then
      ntr (((hsBasis hG i.2 : ↥(lieSub hG)) : Mat)ᴴ * Ad (w i.1.1.2) ((hsBasis hG k.2 : ↥(lieSub hG)) : Mat))
      else 0 := by
  unfold coordMat fldO
  rw [AdF_deltaB, deltaB_apply]
  by_cases h : i.1 = k.1
  · have h' : i.1.1 = k.1.1 := congrArg Subtype.val h
    rw [if_pos h, if_pos (Prod.ext_iff.1 h'), h']
  · rw [if_neg h, if_neg fun h' => h (Subtype.ext (Prod.ext h'.1 h'.2)), Matrix.mul_zero]
    simp [ntr]

/-- **The transformed coordinate fields**: `Σ_k R(i, k)δ_{b_k}(e_{a_k}) = Ad_w⁻¹δ_{b_i}(e_{a_i})` for `w` with values
in `G`. -/
lemma sum_coordMat_smul_fldO (S : SeqDom) (n : ℕ) (Λ : Set (Tor (ellT S.L S.mT)))
    (w : Site (nn (hS S) S.mT S.k n) → GLN) (hw : ∀ z, w z ∈ G.carrier) (i : IdxO hG S n Λ) :
    ∑ k, coordMat hG S n Λ Λ (AdF w) i k • fldO hG S n Λ k = AdF (fun z => (w z)⁻¹) (fldO hG S n Λ i) := by
  classical
  simp only [coordMat_AdF_apply, ite_smul, zero_smul, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single i.1 (fun b _ hb => Finset.sum_eq_zero fun a _ => if_neg (Ne.symm hb))
    (fun h => absurd (Finset.mem_univ _) h)]
  simp only [↓reduceIte]
  unfold fldO
  simp only [← map_smul, ← map_sum]
  rw [AdF_deltaB, sum_ntr_Ad_smul_hsBasis hG (hw _)]

/-- **The matrix of `B ↦ Ad_wB` is orthogonal** for `w` with values in `G`: `RRᵀ = 1`. The coordinate `j` of
`Σ_k R(i, k)δ_{b_k}(e_{a_k}) = Ad_w⁻¹δ_{b_i}(e_{a_i})` after `Ad_w` is `tr(e_{a_j}^*δ_{b_i}(e_{a_i})(b_j)) = δ_{ij}`. -/
lemma coordMat_AdF_orthogonal (S : SeqDom) (n : ℕ) (Λ : Set (Tor (ellT S.L S.mT)))
    (w : Site (nn (hS S) S.mT S.k n) → GLN) (hw : ∀ z, w z ∈ G.carrier) :
    coordMat hG S n Λ Λ (AdF w) * (coordMat hG S n Λ Λ (AdF w)).transpose = 1 := by
  ext i j
  rw [Matrix.mul_apply]
  simp only [Matrix.transpose_apply]
  have hlin : ∑ k, coordMat hG S n Λ Λ (AdF w) i k * coordMat hG S n Λ Λ (AdF w) j k =
      ntr (((hsBasis hG j.2 : ↥(lieSub hG)) : Mat)ᴴ *
        (AdF w (∑ k, coordMat hG S n Λ Λ (AdF w) i k • fldO hG S n Λ k)) j.1.1.1 j.1.1.2) := by
    rw [AdF_sum]
    simp only [AdF_smul_form, Finset.sum_apply, Pi.smul_apply, Matrix.mul_sum, Matrix.mul_smul, ntr_sum, ntr_smul]
    rfl
  rw [hlin, sum_coordMat_smul_fldO hG S n Λ w hw i, AdF_AdF_inv]
  unfold fldO
  rw [deltaB_apply, Matrix.one_apply]
  by_cases h1 : i.1 = j.1
  · have h1' : i.1.1 = j.1.1 := congrArg Subtype.val h1
    rw [if_pos ⟨by rw [h1'], by rw [h1']⟩,
      ntr_conjTranspose_mul_of_lie (hsBasis hG j.2).2 (hsBasis hG i.2).2, hsBasis_orthonormal]
    by_cases h2 : i.2 = j.2
    · rw [if_pos h2.symm, if_pos (Prod.ext h1 h2)]
      simp
    · rw [if_neg (Ne.symm h2), if_neg fun h => h2 (congrArg Prod.snd h)]
      simp
  · rw [if_neg fun h => h1 (Subtype.ext (Prod.ext h.1 h.2).symm), if_neg fun h => h1 (congrArg Prod.fst h),
      Matrix.mul_zero]
    simp [ntr]

end Coord

/-! ### `C` is linear and the form read from `V` is bilinear -/

section Linear

open Lattices SeqDom SequenceAverages MultiscaleAverages RetainedGauge

lemma hmapV_add' (S : SeqDom) (n : ℕ) (V : Config N (nn (hS S) S.mT S.k n))
    (D D' : Fin 4 × Site (nn (hS S) S.mT S.k (n + 1)) → Mat) :
    hmapV S n V (fun c => D c + D' c) = hmapV S n V D + hmapV S n V D' := by
  simp only [hmapV, map_add, Finset.sum_add_distrib]

lemma hmapV_smul' (S : SeqDom) (n : ℕ) (V : Config N (nn (hS S) S.mT S.k n)) (a : ℂ)
    (D : Fin 4 × Site (nn (hS S) S.mT S.k (n + 1)) → Mat) :
    hmapV S n V (fun c => a • D c) = a • hmapV S n V D := by
  simp only [hmapV, map_smul, Finset.smul_sum]

lemma restrictStarV_add (S : SeqDom) (n : ℕ) (B B' : Form1 N (nn (hS S) S.mT S.k n)) :
    restrictStarV S n (B + B') = restrictStarV S n B + restrictStarV S n B' := by
  funext ν z
  simp only [restrictStarV, Pi.add_apply]
  split_ifs <;> simp

lemma restrictStarV_smul (S : SeqDom) (n : ℕ) (a : ℂ) (B : Form1 N (nn (hS S) S.mT S.k n)) :
    restrictStarV S n (a • B) = a • restrictStarV S n B := by
  funext ν z
  simp only [restrictStarV, Pi.smul_apply]
  split_ifs <;> simp

lemma CmapV_add (S : SeqDom) (n : ℕ) (V : Config N (nn (hS S) S.mT S.k n)) (B B' : Form1 N (nn (hS S) S.mT S.k n)) :
    CmapV S n V (B + B') = CmapV S n V B + CmapV S n V B' := by
  have e : (fun c : Fin 4 × Site (nn (hS S) S.mT S.k (n + 1)) => ((2 * hS S + 1 : ℕ) : ℂ) •
      Qt V (cm (hS S) S.mT S.k n c) c.1 (hS S) (restrictStarV S n (B + B'))) =
      fun c => ((2 * hS S + 1 : ℕ) : ℂ) • Qt V (cm (hS S) S.mT S.k n c) c.1 (hS S) (restrictStarV S n B) +
        ((2 * hS S + 1 : ℕ) : ℂ) • Qt V (cm (hS S) S.mT S.k n c) c.1 (hS S) (restrictStarV S n B') := by
    funext c
    rw [restrictStarV_add, map_add, smul_add]
  simp only [CmapV]
  rw [e, hmapV_add', restrictStarV_add]
  abel

lemma CmapV_smul (S : SeqDom) (n : ℕ) (V : Config N (nn (hS S) S.mT S.k n)) (a : ℂ)
    (B : Form1 N (nn (hS S) S.mT S.k n)) : CmapV S n V (a • B) = a • CmapV S n V B := by
  have e : (fun c : Fin 4 × Site (nn (hS S) S.mT S.k (n + 1)) => ((2 * hS S + 1 : ℕ) : ℂ) •
      Qt V (cm (hS S) S.mT S.k n c) c.1 (hS S) (restrictStarV S n (a • B))) =
      fun c => a • (((2 * hS S + 1 : ℕ) : ℂ) • Qt V (cm (hS S) S.mT S.k n c) c.1 (hS S) (restrictStarV S n B)) := by
    funext c
    rw [restrictStarV_smul, map_smul, smul_comm]
  simp only [CmapV]
  rw [e, hmapV_smul', restrictStarV_smul, smul_sub]

/-- `C` at `V^{(n)} = V` as a linear map. -/
def CmapVL (S : SeqDom) (n : ℕ) (V : Config N (nn (hS S) S.mT S.k n)) :
    Form1 N (nn (hS S) S.mT S.k n) →ₗ[ℂ] Form1 N (nn (hS S) S.mT S.k n) where
  toFun := CmapV S n V
  map_add' := CmapV_add S n V
  map_smul' := fun a B => CmapV_smul S n V a B

variable [NeZero N] {G : GaugeGroup N} (hG : G.LieInput)

lemma unitBilV_add_left (S : SeqDom) (n : ℕ) (ΩD : Set (Tor (ellT S.L S.mT)))
    (U : Config N (SequenceAverages.N0 (oldSeq S n))) (J : Form1 N (SequenceAverages.N0 (oldSeq S n)))
    (V : Config N (nn (hS S) S.mT S.k n)) (B₁ B₂ B' : Form1 N (nn (hS S) S.mT S.k n)) :
    unitBilV hG S n ΩD U J V (B₁ + B₂) B' = unitBilV hG S n ΩD U J V B₁ B' + unitBilV hG S n ΩD U J V B₂ B' := by
  simp only [unitBilV, embB_add, LinearMap.map_add₂, Ct2bil_add_left, hmapV_add', map_add, LinearMap.add_apply,
    G2bil_add_left]
  ring

lemma unitBilV_add_right (S : SeqDom) (n : ℕ) (ΩD : Set (Tor (ellT S.L S.mT)))
    (U : Config N (SequenceAverages.N0 (oldSeq S n))) (J : Form1 N (SequenceAverages.N0 (oldSeq S n)))
    (V : Config N (nn (hS S) S.mT S.k n)) (B B₁ B₂ : Form1 N (nn (hS S) S.mT S.k n)) :
    unitBilV hG S n ΩD U J V B (B₁ + B₂) = unitBilV hG S n ΩD U J V B B₁ + unitBilV hG S n ΩD U J V B B₂ := by
  simp only [unitBilV, embB_add, map_add, Ct2bil_add_right, hmapV_add', LinearMap.map_add₂, LinearMap.add_apply,
    G2bil_add_right]
  ring

lemma unitBilV_smul_left (S : SeqDom) (n : ℕ) (ΩD : Set (Tor (ellT S.L S.mT)))
    (U : Config N (SequenceAverages.N0 (oldSeq S n))) (J : Form1 N (SequenceAverages.N0 (oldSeq S n)))
    (V : Config N (nn (hS S) S.mT S.k n)) (a : ℂ) (B B' : Form1 N (nn (hS S) S.mT S.k n)) :
    unitBilV hG S n ΩD U J V (a • B) B' = a * unitBilV hG S n ΩD U J V B B' := by
  simp only [unitBilV, embB_smul, LinearMap.map_smul₂, Ct2bil_smul_left, hmapV_smul', map_smul, LinearMap.smul_apply,
    G2bil_smul_left, smul_eq_mul]
  ring

lemma unitBilV_smul_right (S : SeqDom) (n : ℕ) (ΩD : Set (Tor (ellT S.L S.mT)))
    (U : Config N (SequenceAverages.N0 (oldSeq S n))) (J : Form1 N (SequenceAverages.N0 (oldSeq S n)))
    (V : Config N (nn (hS S) S.mT S.k n)) (a : ℂ) (B B' : Form1 N (nn (hS S) S.mT S.k n)) :
    unitBilV hG S n ΩD U J V B (a • B') = a * unitBilV hG S n ΩD U J V B B' := by
  simp only [unitBilV, embB_smul, map_smul, Ct2bil_smul_right, hmapV_smul', LinearMap.map_smul₂, LinearMap.smul_apply,
    G2bil_smul_right, smul_eq_mul]
  ring

/-- The form read from `V` as a bilinear form. -/
def unitBilVL (S : SeqDom) (n : ℕ) (ΩD : Set (Tor (ellT S.L S.mT)))
    (U : Config N (SequenceAverages.N0 (oldSeq S n))) (J : Form1 N (SequenceAverages.N0 (oldSeq S n)))
    (V : Config N (nn (hS S) S.mT S.k n)) : LinearMap.BilinForm ℂ (Form1 N (nn (hS S) S.mT S.k n)) :=
  LinearMap.mk₂ ℂ (unitBilV hG S n ΩD U J V) (unitBilV_add_left hG S n ΩD U J V)
    (unitBilV_smul_left hG S n ΩD U J V) (unitBilV_add_right hG S n ΩD U J V) (unitBilV_smul_right hG S n ΩD U J V)

/-- **`C^*Δ^{(n)}C` read from `V`** as a bilinear form: `(P, Q) ↦ ⟨CP, Δ^{(n)}CQ⟩`. -/
def formC (S : SeqDom) (n : ℕ) (ΩD : Set (Tor (ellT S.L S.mT)))
    (U : Config N (SequenceAverages.N0 (oldSeq S n))) (J : Form1 N (SequenceAverages.N0 (oldSeq S n)))
    (V : Config N (nn (hS S) S.mT S.k n)) : LinearMap.BilinForm ℂ (Form1 N (nn (hS S) S.mT S.k n)) :=
  (unitBilVL hG S n ΩD U J V).compl₁₂ (CmapVL S n V) (CmapVL S n V)

omit [NeZero N] in
/-- The bilinear expansion `F(Σ_ka_kP_k, Σ_lb_lP_l) = Σ_kΣ_l a_kb_lF(P_k, P_l)`. -/
lemma bilin_sum_sum {ι E : Type*} [Fintype ι] [AddCommGroup E] [Module ℂ E] (F : LinearMap.BilinForm ℂ E)
    (a b : ι → ℂ) (P : ι → E) :
    F (∑ k, a k • P k) (∑ l, b l • P l) = ∑ k, ∑ l, a k * b l * F (P k) (P l) := by
  rw [map_sum F, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_smul F, LinearMap.smul_apply, map_sum (F (P k)), smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [map_smul (F (P k)), smul_eq_mul]
  ring

omit [NeZero N] in
/-- The symmetrised kernel conjugated by `R`: `½(F(X_i, X_j) + F(X_j, X_i))` with `X_i = Σ_kR(i, k)P_k` is
`(R Γ Rᵀ)(i, j)`, `Γ(k, l) = ½(F(P_k, P_l) + F(P_l, P_k))`. -/
lemma conj_sym_sum {ι : Type*} [Fintype ι] (R : Matrix ι ι ℂ) (F : ι → ι → ℂ) (i j : ι) :
    ((∑ k, ∑ l, R i k * R j l * F k l) + ∑ k, ∑ l, R j k * R i l * F k l) / 2 =
      (R * Matrix.of (fun k l => (F k l + F l k) / 2) * R.transpose) i j := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Finset.sum_mul]
  have h1 : ∑ k, ∑ l, R i k * R j l * F k l = ∑ l, ∑ k, R i k * R j l * F k l := Finset.sum_comm
  rw [h1, ← Finset.sum_add_distrib, Finset.sum_div]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [← Finset.sum_add_distrib, Finset.sum_div]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

omit [NeZero N] in
/-- The inverse of `RΓRᵀ` for an orthogonal `R`. -/
lemma inv_conj_orthogonal {ι : Type*} [Fintype ι] [DecidableEq ι] (R Γ : Matrix ι ι ℂ) (hR : R * R.transpose = 1) :
    (R * Γ * R.transpose)⁻¹ = R * Γ⁻¹ * R.transpose := by
  have hR' : R.transpose * R = 1 := mul_eq_one_comm.1 hR
  rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, Matrix.inv_eq_right_inv hR, Matrix.inv_eq_right_inv hR',
    Matrix.mul_assoc]

end Linear

/-! ### The invariance of the form and the covariance of its kernel -/

section Invariance

open Lattices SeqDom SequenceAverages MultiscaleAverages RetainedGauge

/-- `L^jx` is the site of `T^{(0)}` at the point of `x`. -/
lemma ups_eq_crd_levelPoint (S : SeqDom) {j : ℕ} (hj : j ≤ S.k) (x : Site (nn (hS S) S.mT S.k j)) :
    SFCov.ups (hS S) S.mT S.k j x = crd S 0 (levelPoint S j x) := by
  rw [← RetainedGauge.levelPoint_ups S hj x, RetainedInteriorStraddling.levelCoordinates S (Nat.zero_le _)]

/-- **The values of `u` at the sites of `T^{(n)}`** are `u ∘ L^n`. -/
lemma levelGauge_eq (S : SeqDom) {n : ℕ} (hn : n ≤ S.k) (u : Site (SequenceAverages.N0 S) → GLN) :
    levelGauge S n u = u ∘ SFCov.ups (hS S) S.mT S.k n := by
  funext z
  simp only [levelGauge, Function.comp_apply, ups_eq_crd_levelPoint S hn]

/-- **The gauge transformation at a bond of the layers which carries a bond of `T^{(n)}`** is the value of `u` at its
first end. -/
lemma uC_layer (S : SeqDom) (n : ℕ) (hn : n ≤ S.k) (u : Site (SequenceAverages.N0 (oldSeq S n)) → GLN)
    (c : SequenceIndex.LBond (oldSeq S n)) (z : Site (nn (hS S) S.mT S.k n)) (ν : Fin 4)
    (hc : ((n, levelPoint S n z, ν) : ℕ × Tor (ellT S.L S.mT) × Fin 4) = c.1) :
    SFCov.uC (oldSeq S n) u c = levelGauge S n u z := by
  obtain ⟨q, hq⟩ := c
  change ((n, levelPoint S n z, ν) : ℕ × Tor (ellT S.L S.mT) × Fin 4) = q at hc
  subst hc
  show u (SFCov.ups (hS S) S.mT S.k n (crd S n (levelPoint S n z))) = u (crd S 0 (levelPoint S n z))
  rw [RetainedInteriorStraddling.levelCoordinates S hn, ups_eq_crd_levelPoint S hn]

open Classical in
/-- **`B` as a function on the bonds of the layers is covariant**: `embB(Ad_ūB) = Ad_{u_c}embB(B)`. -/
lemma embB_gauge (S : SeqDom) (n : ℕ) (hn : n ≤ S.k) (u : Site (SequenceAverages.N0 (oldSeq S n)) → GLN)
    (B : Form1 N (nn (hS S) S.mT S.k n)) :
    embB S n (AdF (levelGauge S n u) B) = fun c => Ad (SFCov.uC (oldSeq S n) u c) (embB S n B c) := by
  funext c
  unfold embB
  split_ifs with hc
  · rw [Ad_smul, uC_layer S n hn u c hc.choose.2 hc.choose.1 hc.choose_spec.2]
    rfl
  · simp [Ad]

variable [NeZero N] {G : GaugeGroup N} (hG : G.LieInput)

/-- **The first term of the form is covariant**: `((QG₁Q^*)^{-1} − 𝖺)` at `(𝐔^u, Ad_u𝐉)` intertwines `Ad_{u_c}`
(`layerInverseG1_gauge`; `𝖺` is scalar). -/
lemma firstOp_gauge (S : SeqDom) (n : ℕ) (ΩD : Set (Tor (ellT S.L S.mT)))
    {W : Config N (SequenceAverages.N0 (oldSeq S n))} {u : Site (SequenceAverages.N0 (oldSeq S n)) → GLN}
    (hu : WalkLocal.GaugeCovHyp (S := oldSeq S n) G W u) (huG' : ∀ x, (u x)⁻¹ ∈ G.complexified)
    (hnl : ∀ l, 4 * hS (oldSeq S n) + 4 ≤ nn (hS (oldSeq S n)) (oldSeq S n).mT (oldSeq S n).k l)
    (hg : ∀ c : SequenceIndex.LBond (oldSeq S n),
      SFCov.QGood1 (hS (oldSeq S n)) (oldSeq S n).mT (oldSeq S n).k W c.1.1 c.1.2.2 (crd (oldSeq S n) c.1.1 c.1.2.1))
    (hV : WalkLocal.SecondCovHyp (S := oldSeq S n) W) (J : Form1 N (SequenceAverages.N0 (oldSeq S n)))
    (ν : SequenceIndex.LBond (oldSeq S n) → Mat) :
    firstOp hG S n ΩD (W.gauge u) (AdF u J) (fun c => Ad (SFCov.uC (oldSeq S n) u c) (ν c)) =
      fun c => Ad (SFCov.uC (oldSeq S n) u c) (firstOp hG S n ΩD W J ν c) := by
  have hJ : AdF u J = AdF1 u J := rfl
  unfold firstOp
  rw [LinearMap.sub_apply, LinearMap.sub_apply, hJ, WalkLocal.layerInverseG1_gauge hG hu huG' hnl hg hV ΩD J ν]
  funext c
  simp only [Pi.sub_apply, ConcretePairing.mulW, LinearMap.coe_mk, AddHom.coe_mk, Ad_sub, Ad_smul]

/-- **The form is invariant** (BALABAN_CORE.tex l. 7929): at `(𝐔^u, Ad_u𝐉)` with `V^{(n)} = V^ū`,
`⟨Ad_ūB, Δ^{(n)}Ad_ūB'⟩ = ⟨B, Δ^{(n)}B'⟩` (`embB_gauge`, `firstOp_gauge`, `pairLB_Ad`; `hmapV_Ct2bil_gauge`,
`dirichletH1_gauge`, `pairForm1_AdF1`; `G2bil_gauge`). -/
theorem unitBilV_gauge (S : SeqDom) (n : ℕ) (hn : n ≤ S.k) (ΩD : Set (Tor (ellT S.L S.mT)))
    {W : Config N (SequenceAverages.N0 (oldSeq S n))} {u : Site (SequenceAverages.N0 (oldSeq S n)) → GLN}
    (huG : ∀ x, u x ∈ G.carrier)
    (hu : WalkLocal.GaugeCovHyp (S := oldSeq S n) G W u) (huG' : ∀ x, (u x)⁻¹ ∈ G.complexified)
    (hnl : ∀ l, 4 * hS (oldSeq S n) + 4 ≤ nn (hS (oldSeq S n)) (oldSeq S n).mT (oldSeq S n).k l)
    (hg : ∀ c : SequenceIndex.LBond (oldSeq S n),
      SFCov.QGood1 (hS (oldSeq S n)) (oldSeq S n).mT (oldSeq S n).k W c.1.1 c.1.2.2 (crd (oldSeq S n) c.1.1 c.1.2.1))
    (hV : WalkLocal.SecondCovHyp (S := oldSeq S n) W) (J : Form1 N (SequenceAverages.N0 (oldSeq S n)))
    {V : Config N (nn (hS S) S.mT S.k n)} (hn' : 4 * hS S + 2 ≤ nn (hS S) S.mT S.k n)
    (hgood : ∀ y : Site (nn (hS S) S.mT S.k (n + 1)), levelPoint S (n + 1) y ∈ S.Γ (n + 1) →
      GoodAt V (up (hS S) S.mT S.k n y) (hS S))
    (B B' : Form1 N (nn (hS S) S.mT S.k n)) :
    unitBilV hG S n ΩD (W.gauge u) (AdF u J) (V.gauge (levelGauge S n u)) (AdF (levelGauge S n u) B)
        (AdF (levelGauge S n u) B') = unitBilV hG S n ΩD W J V B B' := by
  have hJ : AdF u J = AdF1 u J := rfl
  have hū : ∀ z, ((levelGauge S n u z : GLN) : Mat) ∈ Matrix.unitaryGroup (Fin N) ℂ := fun z => G.unitary _ (huG _)
  simp only [unitBilV]
  rw [hmapV_Ct2bil_gauge S n hn' V (levelGauge S n u) B B', embB_gauge S n hn u, embB_gauge S n hn u,
    embB_gauge S n hn u, G2bil_gauge S n hn' V _ hū hgood B B', firstOp_gauge hG S n ΩD hu huG' hnl hg hV J,
    WalkLocal.pairLB_Ad, hJ, WalkLocal.dirichletH1_gauge hG hu huG' hnl hg hV ΩD J, SFBounds.pairForm1_AdF1]

/-- **The kernel of the form is covariant** (`thm:unit-lattice`(iv)(a) at the level of the form): at `(𝐔^u, Ad_u𝐉)`
with `V^{(n)} = V^ū`, `Γ' = RΓRᵀ` and `Γ'⁻¹ = RΓ⁻¹Rᵀ` with `R` the orthogonal matrix of `B ↦ Ad_ūB`. The coordinate
field `δ_{b_i}(e_{a_i})` is `Ad_ū` of `X_i = Σ_kR(i, k)δ_{b_k}(e_{a_k})` (`sum_coordMat_smul_fldO`), `C` is covariant
(`CmapV_gauge`), the form invariant (`unitBilV_gauge`), and the form bilinear (`bilin_sum_sum`, `conj_sym_sum`). -/
theorem GamV_gauge_of (S : SeqDom) (n : ℕ) (hn : n ≤ S.k) (ΩD : Set (Tor (ellT S.L S.mT)))
    {W : Config N (SequenceAverages.N0 (oldSeq S n))} {u : Site (SequenceAverages.N0 (oldSeq S n)) → GLN}
    (huG : ∀ x, u x ∈ G.carrier)
    (hu : WalkLocal.GaugeCovHyp (S := oldSeq S n) G W u) (huG' : ∀ x, (u x)⁻¹ ∈ G.complexified)
    (hnl : ∀ l, 4 * hS (oldSeq S n) + 4 ≤ nn (hS (oldSeq S n)) (oldSeq S n).mT (oldSeq S n).k l)
    (hg : ∀ c : SequenceIndex.LBond (oldSeq S n),
      SFCov.QGood1 (hS (oldSeq S n)) (oldSeq S n).mT (oldSeq S n).k W c.1.1 c.1.2.2 (crd (oldSeq S n) c.1.1 c.1.2.1))
    (hV : WalkLocal.SecondCovHyp (S := oldSeq S n) W) (J : Form1 N (SequenceAverages.N0 (oldSeq S n)))
    {V : Config N (nn (hS S) S.mT S.k n)} (hn' : 4 * hS S + 2 ≤ nn (hS S) S.mT S.k n)
    (hgood : ∀ y : Site (nn (hS S) S.mT S.k (n + 1)), levelPoint S (n + 1) y ∈ S.Γ (n + 1) →
      GoodAt V (up (hS S) S.mT S.k n y) (hS S))
    (Λ : Set (Tor (ellT S.L S.mT))) :
    GamV hG S n ΩD (W.gauge u) (AdF u J) (V.gauge (levelGauge S n u)) Λ =
      coordMat hG S n Λ Λ (AdF (levelGauge S n u)) * GamV hG S n ΩD W J V Λ *
        (coordMat hG S n Λ Λ (AdF (levelGauge S n u))).transpose := by
  have hūG : ∀ z, levelGauge S n u z ∈ G.carrier := fun z => huG _
  have hC : ∀ i, CmapV S n (V.gauge (levelGauge S n u)) (fldO hG S n Λ i) =
      AdF (levelGauge S n u)
        (CmapV S n V (∑ k, coordMat hG S n Λ Λ (AdF (levelGauge S n u)) i k • fldO hG S n Λ k)) := fun i => by
    rw [← CmapV_gauge S n hn' V (levelGauge S n u), sum_coordMat_smul_fldO hG S n Λ _ hūG i, AdF_AdF_inv]
  have hΓ' : ∀ i j, GamV hG S n ΩD (W.gauge u) (AdF u J) (V.gauge (levelGauge S n u)) Λ i j =
      (formC hG S n ΩD W J V (∑ k, coordMat hG S n Λ Λ (AdF (levelGauge S n u)) i k • fldO hG S n Λ k)
          (∑ k, coordMat hG S n Λ Λ (AdF (levelGauge S n u)) j k • fldO hG S n Λ k) +
        formC hG S n ΩD W J V (∑ k, coordMat hG S n Λ Λ (AdF (levelGauge S n u)) j k • fldO hG S n Λ k)
          (∑ k, coordMat hG S n Λ Λ (AdF (levelGauge S n u)) i k • fldO hG S n Λ k)) / 2 := fun i j => by
    show (unitBilV hG S n ΩD (W.gauge u) (AdF u J) (V.gauge (levelGauge S n u))
        (CmapV S n (V.gauge (levelGauge S n u)) (fldO hG S n Λ i))
        (CmapV S n (V.gauge (levelGauge S n u)) (fldO hG S n Λ j)) +
      unitBilV hG S n ΩD (W.gauge u) (AdF u J) (V.gauge (levelGauge S n u))
        (CmapV S n (V.gauge (levelGauge S n u)) (fldO hG S n Λ j))
        (CmapV S n (V.gauge (levelGauge S n u)) (fldO hG S n Λ i))) / 2 = _
    rw [hC i, hC j, unitBilV_gauge hG S n hn ΩD huG hu huG' hnl hg hV J hn' hgood,
      unitBilV_gauge hG S n hn ΩD huG hu huG' hnl hg hV J hn' hgood]
    rfl
  ext i j
  rw [hΓ' i j, bilin_sum_sum, bilin_sum_sum]
  exact conj_sym_sum _ (fun k l => formC hG S n ΩD W J V (fldO hG S n Λ k) (fldO hG S n Λ l)) i j

end Invariance

end RetainedUnit
end CoreLean

end
