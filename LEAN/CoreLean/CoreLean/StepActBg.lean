/-
The Gaussian integral at the background (`lem:fluctuation-identity`(i) of BALABAN_CORE.tex, at the step).

* `mreal`: the real matrix of an operator of `𝔤`-valued functions, `real_pair`: the matrix of the root of the inverse;
* `ActStep.Bg`: the properties of the background quadruple, `GB` its operator `Γ_S`, `bgM` the Gaussian measure with the
  covariance `Γ_S⁻¹`;
* `bg_ops`: at `s = 1` the operators with parameters are `Γ_S` and `Γ_S^{-1/2}`;
* `bg_integral`: `∫F(A|_{Z₀}) dμ(A) = f(Z₀; 1)`.
-/
module

public import CoreLean.SecondEntry22
public import CoreLean.GaussCondVec
public import CoreLean.StepActProd

@[expose] public section

open Set MeasureTheory Filter
open scoped Classical Matrix Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkBridge WalkLocal PartitionUnity MultiscaleAverages
  RetainedGauge RetainedUnit SequenceOperators CompressedInverse ConcretePairing RetainedSmallField ComplexGauss
  ConjAlgebra ActStep Contracted Contracted.Grid

variable {N : ℕ} [NeZero N]

/-! ### The real matrix of an operator -/

section RealOp

variable {G : GaugeGroup N} (hG : G.LieInput) {T : SeqDom} (R : Set (LBond T))

lemma ntr_eb_real (a : Fin (Module.finrank ℝ (HS hG))) {X : Matrix (Fin N) (Fin N) ℂ} (hX : X ∈ G.lie) :
    ((ntr (eb hG a * X)).re : ℂ) = ntr (eb hG a * X) := by
  refine Complex.conj_eq_iff_re.1 ?_
  rw [← ntr_conjTranspose, Matrix.conjTranspose_mul, (GaugeGroup.mem_lie_iff.1 hX).2, eb_herm, ntr_mul_comm]

lemma cvec_realOn (x : Cix hG R → ℝ) : cvec hG R (cV x) ∈ realOn hG R :=
  (mem_realOn hG).2 ⟨by
    funext c
    rw [restr_apply]
    split_ifs with h
    · rfl
    · exact (cvec_of_notMem hG _ h).symm, fun c => GaugeGroup.mem_lie_iff.2 ⟨cvec_lieC hG _ c, cvec_herm hG x c⟩⟩

/-- The real matrix of an operator. -/
def mreal (B : (LBond T → Matrix (Fin N) (Fin N) ℂ) →L[ℂ] (LBond T → Matrix (Fin N) (Fin N) ℂ)) :
    Matrix (Cix hG R) (Cix hG R) ℝ := fun i j => (mop hG R R B i j).re

variable {R} {B B' : (LBond T → Matrix (Fin N) (Fin N) ℂ) →L[ℂ] (LBond T → Matrix (Fin N) (Fin N) ℂ)}
  (hB : ∀ μ ∈ realOn hG R, B μ ∈ realOn hG R) (hB' : ∀ μ ∈ realOn hG R, B' μ ∈ realOn hG R)

include hB in
lemma mreal_entry (i j : Cix hG R) : (mreal hG R B i j : ℂ) = ntr (eb hG i.2 * B (dl hG j.1.1 j.2) i.1.1) := by
  have h1 : mop hG R R B i j = ntr (eb hG i.2 * B (dl hG j.1.1 j.2) i.1.1) := by rw [mop_entry, cvec_single]
  have h2 : dl hG j.1.1 j.2 ∈ realOn hG R := by
    have h3 := cvec_realOn hG R (Pi.single j (1 : ℝ))
    have h4 : (cV (Pi.single j (1 : ℝ)) : Cix hG R → ℂ) = Pi.single j 1 := by
      funext k
      unfold cV
      by_cases hk : k = j
      · subst hk; simp
      · simp [Pi.single_eq_of_ne hk]
    rwa [h4, cvec_single] at h3
  show ((mop hG R R B i j).re : ℂ) = _
  rw [h1]
  exact ntr_eb_real hG i.2 (((mem_realOn hG).1 (hB _ h2)).2 _)

include hB in
lemma cvec_mreal (x : Cix hG R → ℝ) : cvec hG R (cV (mreal hG R B *ᵥ x)) = B (cvec hG R (cV x)) := by
  have h1 : cM (mreal hG R B) = mop hG R R B := by
    ext i j
    exact (mreal_entry hG hB i j).trans (by rw [mop_entry, cvec_single])
  obtain ⟨h2, h3⟩ := (mem_realOn hG).1 (hB _ (cvec_realOn hG R x))
  rw [cV_mulVec, h1, mop_mulVec, cvec_cco hG fun c _ => (GaugeGroup.mem_lie_iff.1 (h3 c)).1, h2]

lemma cvec_inj {x y : Cix hG R → ℝ} (h : cvec hG R (cV x) = cvec hG R (cV y)) : x = y := by
  have h1 := congrArg (cco hG R) h
  rw [cco_cvec, cco_cvec] at h1
  exact funext fun i => Complex.ofReal_injective (congrFun h1 i)

lemma formB_cvec (x y : Cix hG R → ℝ) : formB (cvec hG R (cV x)) (cvec hG R (cV y)) = x ⬝ᵥ y := by
  have h1 : ∀ i : {c : LBond T // c ∈ R}, (ntr ((cvec hG R (cV x) i.1)ᴴ * cvec hG R (cV y) i.1)).re =
      ∑ a, x (i, a) * y (i, a) := fun i => by
    rw [show (cvec hG R (cV x) i.1)ᴴ = cvec hG R (cV x) i.1 from cvec_herm hG x i.1, cvec_of_mem hG _ i, cvec_of_mem hG _ i,
      Finset.sum_mul, ntr_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum, ntr_sum, Finset.sum_eq_single a]
    · rw [smul_mul_smul_comm, ntr_smul, ntr_eb, ite_eq_left rfl, mul_one]
      show ((x (i, a) : ℂ) * (y (i, a) : ℂ)).re = _
      rw [← Complex.ofReal_mul, Complex.ofReal_re]
    · intro a' _ ha
      rw [smul_mul_smul_comm, ntr_smul, ntr_eb, ite_eq_right (Ne.symm ha), mul_zero]
    · exact fun h => absurd (Finset.mem_univ _) h
  unfold formB dotProduct
  rw [Fintype.sum_prod_type, ← Finset.sum_congr rfl fun i _ => h1 i,
    ← Finset.sum_filter_of_ne (p := (· ∈ R)) (fun c _ hc => by
      by_contra h
      exact hc (by rw [cvec_of_notMem hG (cV y) h, mul_zero]; simp [ntr]))]
  exact Finset.sum_subtype _ (fun c => by simp) fun c => (ntr ((cvec hG R (cV x) c)ᴴ * cvec hG R (cV y) c)).re

include hB in
lemma mreal_symm (hs : ∀ μ ∈ realOn hG R, ∀ ν ∈ realOn hG R, formB (B μ) ν = formB μ (B ν)) :
    (mreal hG R B)ᵀ = mreal hG R B := by
  ext i j
  have h := hs _ (cvec_realOn hG R (Pi.single i (1 : ℝ))) _ (cvec_realOn hG R (Pi.single j (1 : ℝ)))
  rw [← cvec_mreal hG hB, ← cvec_mreal hG hB, formB_cvec, formB_cvec, Matrix.mulVec_single_one, Matrix.mulVec_single_one,
    dotProduct_single_one, single_one_dotProduct] at h
  exact h

include hB hB' in
/-- **The matrix of the root of the inverse** of a positive operator. -/
theorem real_pair (hs : ∀ μ ∈ realOn hG R, ∀ ν ∈ realOn hG R, formB (B μ) ν = formB μ (B ν))
    (hs' : ∀ μ ∈ realOn hG R, ∀ ν ∈ realOn hG R, formB (B' μ) ν = formB μ (B' ν))
    (hp : ∀ μ ∈ realOn hG R, μ ≠ 0 → 0 < formB (B μ) μ) (hi : ∀ μ ∈ realOn hG R, B' (B' (B μ)) = μ) :
    (mreal hG R B).PosDef ∧ mreal hG R B' * (mreal hG R B')ᵀ = (mreal hG R B)⁻¹ := by
  refine ⟨Matrix.PosDef.of_dotProduct_mulVec_pos (isHermitian_of_symm (mreal_symm hG hB hs)) fun x hx => ?_, ?_⟩
  · have h0 : cvec hG R (cV x) ≠ 0 := fun h => hx (cvec_inj hG (h.trans (by
      funext c
      by_cases hc : c ∈ R
      · rw [cvec_of_mem hG _ ⟨c, hc⟩]; simp [cV]
      · rw [cvec_of_notMem hG _ hc]; rfl)))
    have h1 := hp _ (cvec_realOn hG R x) h0
    rw [hs _ (cvec_realOn hG R x) _ (cvec_realOn hG R x), ← cvec_mreal hG hB, formB_cvec] at h1
    exact h1
  · rw [mreal_symm hG hB' hs']
    refine (Matrix.inv_eq_left_inv (Matrix.ext_of_mulVec_single fun j => ?_)).symm
    refine cvec_inj hG ?_
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, cvec_mreal hG hB', cvec_mreal hG hB', cvec_mreal hG hB,
      hi _ (cvec_realOn hG R _), Matrix.one_mulVec]

end RealOp

/-! ### The operators at the background -/

set_option hygiene false in
local notation "TT" => walkSeq S n mw hmw hC

section Ops

variable {G : GaugeGroup N} (hG : G.LieInput) {rM : ℝ} {S : SeqDom} {n : ℕ} {mw : ℕ} {hmw : mw ≤ (oldSeq S n).mM}
  {hC : RetainedBaseCells (oldSeq S n) mw} (ΩD : Set (Tor (ellT S.L S.mT)))

/-- **The operator `Γ_S` of a quadruple**, on the data of the walk sequence. -/
def GB (Φ : Quad (TT) N) (σ : CoordSetting G (r0 (hS S) rM) (hS S) S.mT S.k n) (Sb : Set (Bd S n)) :
    (LBond (TT) → Matrix (Fin N) (Fin N) ℂ) →L[ℂ] (LBond (TT) → Matrix (Fin N) (Fin N) ℂ) :=
  GammaS hG S n ΩD Φ.U Φ.J σ Sb

/-- **The Gaussian measure with the covariance `Γ_S⁻¹`** of a quadruple, in the coordinates of the bonds of `S`. -/
def bgM (Φ : Quad (TT) N) (σ : CoordSetting G (r0 (hS S) rM) (hS S) S.mT S.k n) (Sb : Set (Bd S n)) :
    Measure (EuclideanSpace ℝ (Cix hG (ulpS S mw hmw hC Sb))) :=
  ProbabilityTheory.multivariateGaussian 0 (mreal hG (ulpS S mw hmw hC Sb) (GB hG ΩD Φ σ Sb))⁻¹

/-- The field with the coordinates `x` on the bonds of `R`. -/
def fldR (R : Set (LBond (TT))) (x : Cix hG R → ℝ) : Fd N S n := fun μ y =>
  ∑ c : LBond (TT), if key S n (μ, y) = c.1 then cvec hG R (cV x) c else 0

variable {hG} in
lemma fldR_of_eq {R : Set (LBond (TT))} (x : Cix hG R → ℝ) {b : Bd S n} {c : LBond (TT)} (h : key S n b = c.1) :
    fldR hG R x b.1 b.2 = cvec hG R (cV x) c := by
  unfold fldR
  rw [Finset.sum_eq_single c (fun c' _ hc' => ite_eq_right fun h' => hc' (Subtype.ext (h'.symm.trans h)))
    (fun h' => absurd (Finset.mem_univ c) h')]
  exact ite_eq_left h

variable {hG} in
lemma fldR_of_ne {R : Set (LBond (TT))} (x : Cix hG R → ℝ) {b : Bd S n} (h : ∀ c : LBond (TT), key S n b ≠ c.1) :
    fldR hG R x b.1 b.2 = 0 := Finset.sum_eq_zero fun c _ => ite_eq_right (h c)

variable {hG} in
lemma fldR_lie {R : Set (LBond (TT))} (x : Cix hG R → ℝ) (μ y) : fldR hG R x μ y ∈ G.lie := by
  by_cases h : ∃ c : LBond (TT), key S n (μ, y) = c.1
  · obtain ⟨c, hc⟩ := h
    rw [fldR_of_eq x (b := (μ, y)) hc]
    exact GaugeGroup.mem_lie_iff.2 ⟨cvec_lieC hG _ c, cvec_herm hG x c⟩
  · rw [fldR_of_ne x (b := (μ, y)) fun c hc => h ⟨c, hc⟩]
    exact G.zero_mem_lie

end Ops

variable {G : GaugeGroup N} {hG : G.LieInput} {rM : ℝ} {F : ActNums} {S : SeqDom} {n : ℕ} {hj : n + 1 ≤ S.k}
  {mw : ℕ} {hmw : mw ≤ (oldSeq S n).mM} {hC : RetainedBaseCells (oldSeq S n) mw} {γ CD : ℝ}

/-- **The properties of the background quadruple** which the Gaussian integral uses: it is real and admissible, and its
operator `Γ_S` is real, symmetric, and positive (`thm:unit-lattice`(i)). -/
structure ActStep.Bg {ΩD : Set (Tor (ellT S.L S.mT))} [Fact (S.IsWide ΩD)] (A : ActStep hG rM F hj hmw hC ΩD γ CD) (Sb : Set (Bd S n)) (Φ : Quad (TT) N)
    (σ : CoordSetting G (r0 (hS S) rM) (hS S) S.mT S.k n) : Prop where
  good : stGood (G := G) A.hD F.RW (F.dom G γ (T := TT) n (hM := A.hM) (hR := A.hR)) F.aw Φ
  conj : Φ.conj = Φ
  st : stσ Φ σ
  real : ∀ μ ∈ realOn hG (ulpS S mw hmw hC Sb), ∀ c, GB hG ΩD Φ σ Sb μ c ∈ G.lie
  symm : ∀ μ ∈ realOn hG (ulpS S mw hmw hC Sb), ∀ ν ∈ realOn hG (ulpS S mw hmw hC Sb),
    formB (GB hG ΩD Φ σ Sb μ) ν = formB μ (GB hG ΩD Φ σ Sb ν)
  pos : ∀ μ ∈ realOn hG (ulpS S mw hmw hC Sb), μ ≠ 0 → 0 < formB (GB hG ΩD Φ σ Sb μ) μ

variable {ΩD : Set (Tor (ellT S.L S.mT))} [Fact (S.IsWide ΩD)] (A : ActStep hG rM F hj hmw hC ΩD γ CD) {Sb : Set (Bd S n)} {Φ : Quad (TT) N}
  {σ : CoordSetting G (r0 (hS S) rM) (hS S) S.mT S.k n} {κ : ℝ}

lemma cf_unit (Z : Finset (scaleGrid S n).Idx) (ω : RWalk A.hD F.RW) :
    A.cf Z (A.ext0 Z Finset.univ fun _ => 1) ω = 1 := by
  rw [cf_eq]
  exact Finset.prod_eq_one fun C hC' => ite_eq_left ⟨Finset.mem_univ C, (Finset.mem_sdiff.1 hC').2⟩

/-- An expansion whose terms are restricted to `S` gives an operator which is restricted to `S`. -/
lemma restr_of_exp {I : Type} {K : I → Quad (TT) N → (LBond (TT) → Matrix (Fin N) (Fin N) ℂ) →L[ℂ] (LBond (TT) → Matrix (Fin N) (Fin N) ℂ)}
    {Kop : (LBond (TT) → Matrix (Fin N) (Fin N) ℂ) →L[ℂ] (LBond (TT) → Matrix (Fin N) (Fin N) ℂ)} (h : IsWalkExpansion K Φ Kop)
    (hr : ∀ ι, (restrS S n Sb).comp (K ι Φ) = K ι Φ ∧ (K ι Φ).comp (restrS S n Sb) = K ι Φ) (f) :
    Kop (restrBonds (ulpS S mw hmw hC Sb) f) = Kop f ∧ restrBonds (ulpS S mw hmw hC Sb) (Kop f) = Kop f := by
  have e : ∀ g : LBond (TT) → Matrix (Fin N) (Fin N) ℂ, restrS S n Sb g = restrBonds (ulpS S mw hmw hC Sb) g := fun g => by
    funext c
    refine (@WalkFamilies.restrS_apply N S n Sb g c).trans (Eq.trans ?_ (restr_apply (ulpS S mw hmw hC Sb) g c).symm)
    exact if_congr Iff.rfl rfl rfl
  constructor
  · refine (h _).unique ((h f).congr_fun fun ι => ?_)
    rw [← e]
    exact (congrArg (fun L : (LBond (TT) → Matrix (Fin N) (Fin N) ℂ) →L[ℂ] (LBond (TT) → Matrix (Fin N) (Fin N) ℂ) => L f) (hr ι).2)
  · refine ((restrBonds (ulpS S mw hmw hC Sb)).hasSum (h f)).unique ((h f).congr_fun fun ι => ?_)
    refine (e _).symm.trans ?_
    exact (congrArg (fun L : (LBond (TT) → Matrix (Fin N) (Fin N) ℂ) →L[ℂ] (LBond (TT) → Matrix (Fin N) (Fin N) ℂ) => L f) (hr ι).1)

/-- The value at `s = 1` of an operator with parameters. -/
lemma op_unit {I : Type} {ω : I → RWalk A.hD F.RW}
    {K : I → Quad (TT) N → (LBond (TT) → Matrix (Fin N) (Fin N) ℂ) →L[ℂ] (LBond (TT) → Matrix (Fin N) (Fin N) ℂ)}
    {Kop : (LBond (TT) → Matrix (Fin N) (Fin N) ℂ) →L[ℂ] (LBond (TT) → Matrix (Fin N) (Fin N) ℂ)} {Z : Finset (scaleGrid S n).Idx}
    (hsum : Summable fun ι => A.cf Z (A.ext0 Z Finset.univ fun _ => 1) (ω ι) • realD K hG ι Φ)
    (hΦ : Φ.conj = Φ) (hexp : IsWalkExpansion K Φ Kop)
    (hres : ∀ f, Kop (restrBonds (ulpS S mw hmw hC Sb) f) = Kop f)
    (hreal : ∀ μ ∈ realOn hG (ulpS S mw hmw hC Sb), ∀ c, Kop μ c ∈ G.lie)
    {f : LBond (TT) → Matrix (Fin N) (Fin N) ℂ} (hf : ∀ c, f c ∈ G.lieC) :
    (∑' ι, A.cf Z (A.ext0 Z Finset.univ fun _ => 1) (ω ι) • realD K hG ι Φ) f = Kop f := by
  have h1 := (ContinuousLinearMap.apply ℂ (LBond (TT) → Matrix (Fin N) (Fin N) ℂ) f).hasSum hsum.hasSum
  have h2 : HasSum (fun ι => realD K hG ι Φ f) (Kop f) := by
    refine real_expansion (dataConj hG _) (dataConj hG _) Φ hΦ Kop hexp (fun g hg hg' => ?_) f hf
    have h3 : restrBonds (ulpS S mw hmw hC Sb) g ∈ realOn hG (ulpS S mw hmw hC Sb) := (mem_realOn hG).2 ⟨by
      funext c; rw [restr_apply, restr_apply]; split_ifs <;> rfl, fun c => by
      rw [restr_apply]
      split_ifs
      · exact GaugeGroup.mem_lie_iff.2 ⟨hg c, congrFun hg' c⟩
      · exact G.zero_mem_lie⟩
    have h4 := hreal _ h3
    rw [hres] at h4
    exact ⟨fun c => (GaugeGroup.mem_lie_iff.1 (h4 c)).1, funext fun c => (GaugeGroup.mem_lie_iff.1 (h4 c)).2⟩
  refine h1.unique (h2.congr_fun fun ι => ?_)
  show (A.cf Z (A.ext0 Z Finset.univ fun _ => 1) (ω ι) • realD K hG ι Φ) f = _
  rw [cf_unit, one_smul]

/-- **At `s = 1` the operators with parameters** are `Γ_S` and `Γ_S^{-1/2}`. -/
theorem bg_ops (h : A.Bg Sb Φ σ) (hSb : Sb ⊆ bStarO S n) :
    ∃ Sq : (LBond (TT) → Matrix (Fin N) (Fin N) ℂ) →L[ℂ] (LBond (TT) → Matrix (Fin N) (Fin N) ℂ),
      (∀ μ ∈ realOn hG (ulpS S mw hmw hC Sb), GB hG ΩD Φ σ Sb μ ∈ realOn hG (ulpS S mw hmw hC Sb)) ∧
      (∀ μ ∈ realOn hG (ulpS S mw hmw hC Sb), Sq μ ∈ realOn hG (ulpS S mw hmw hC Sb)) ∧
      (∀ μ ∈ realOn hG (ulpS S mw hmw hC Sb), ∀ ν ∈ realOn hG (ulpS S mw hmw hC Sb), formB (Sq μ) ν = formB μ (Sq ν)) ∧
      (∀ μ ∈ realOn hG (ulpS S mw hmw hC Sb), Sq (Sq (GB hG ΩD Φ σ Sb μ)) = μ) ∧
      ∀ (Z : Finset (scaleGrid S n).Idx) (κ' : ℝ), A.Par Z Finset.univ (A.ext0 Z Finset.univ fun _ => 1) Φ κ' →
        ∀ f : LBond (TT) → Matrix (Fin N) (Fin N) ℂ, (∀ c, f c ∈ G.lieC) →
          A.opΓ Sb Z (A.ext0 Z Finset.univ fun _ => 1) Φ f = GB hG ΩD Φ σ Sb f ∧
          A.opT Sb Z (A.ext0 Z Finset.univ fun _ => 1) Φ f = Sq f := by
  obtain ⟨hP, hR'⟩ := A.fam Sb hSb
  have hexp : IsWalkExpansion (A.KΓ₀ Sb) Φ (GB hG ΩD Φ σ Sb) := by
    have h1 := IsWalkExpansion.sum ((hP.expF Φ h.good).2 σ h.st) (hP.expD Φ h.good σ h.st)
    intro f
    convert h1 f using 1
    exact (add_sub_cancel (GammaS hG S n ΩD Φ.U 0 σ Sb f) (GammaS hG S n ΩD Φ.U Φ.J σ Sb f)).symm
  have hres := fun f => restr_of_exp (Sb := Sb) hexp (fun ι => by
    rcases ι with ι | ι
    · exact hP.restrF ι Φ
    · exact hP.restrD ι Φ) f
  obtain ⟨Sq, q1, q2, q3⟩ := hR'.expT Φ h.good σ h.st h.real h.symm h.pos
  have hres' := fun f => restr_of_exp (Sb := Sb) (Kop := Sq) q2 (fun ι => hR'.restrT ι Φ) f
  refine ⟨Sq, fun μ hμ => (mem_realOn hG).2 ⟨(hres μ).2, h.real μ hμ⟩, fun μ hμ => (q3 μ hμ).1, fun μ hμ => (q3 μ hμ).2.2.2.1,
    fun μ hμ => (q3 μ hμ).2.1, fun Z κ' hp f hf => ⟨?_, ?_⟩⟩
  · exact op_unit A (A.summableΓ hp.hW hp.hs0 hp.hκ hp.hκM hp.hs hp.hΦ hSb) h.conj hexp (fun f => (hres f).1) h.real hf
  · exact op_unit A (A.summableT hp.hW hp.hs0 hp.hκ hp.hκM hp.hs hp.hΦ hSb) h.conj q2 (fun f => (hres' f).1)
      (fun μ hμ => ((mem_realOn hG).1 (q3 μ hμ).1).2) hf

/-! ### The integral -/

/-- The field on the bonds of `S₀(Z)`. -/
lemma cut_fldR (Z : Finset (scaleGrid S n).Idx) (x : Cix hG (A.uS Sb) → ℝ) (x₁ : Cix hG (A.u₀ Sb Z) → ℝ)
    (hx : ∀ (i : Cix hG (A.u₀ Sb Z)) (i' : Cix hG (A.uS Sb)), i'.1.1 = i.1.1 → i'.2 = i.2 → x₁ i = x i') :
    cut (S₀ S n Sb Z) (fldR hG (A.uS Sb) x) = A.fld Sb Z x₁ := by
  funext μ y
  show (if (μ, y) ∈ S₀ S n Sb Z then fldR hG (A.uS Sb) x μ y else 0) = _
  by_cases h : ∃ c : LBond (TT), key S n (μ, y) = c.1
  · obtain ⟨c, hc⟩ := h
    rw [A.fld_of_eq x₁ (b := (μ, y)) hc]
    by_cases hb : (μ, y) ∈ S₀ S n Sb Z
    · have h1 : c ∈ A.u₀ Sb Z := ⟨(μ, y), hb, hc⟩
      have h2 : c ∈ A.uS Sb := ⟨(μ, y), hb.1, hc⟩
      rw [ite_eq_left hb, fldR_of_eq x (b := (μ, y)) hc, cvec_of_mem hG _ ⟨c, h2⟩, cvec_of_mem hG _ ⟨c, h1⟩]
      exact Finset.sum_congr rfl fun a _ => by
        rw [show cV x₁ (⟨c, h1⟩, a) = cV x (⟨c, h2⟩, a) from congrArg _ (hx (⟨c, h1⟩, a) (⟨c, h2⟩, a) rfl rfl)]
    · rw [ite_eq_right hb, cvec_of_notMem hG _ fun h1 => hb ?_]
      obtain ⟨b, hb1, hb2⟩ := h1
      rwa [← key_injective (Nat.le_of_succ_le hj) (hb2.trans hc.symm)]
  · have h' : ∀ c : LBond (TT), key S n (μ, y) ≠ c.1 := fun c hc => h ⟨c, hc⟩
    rw [A.fld_of_ne x₁ (b := (μ, y)) h', fldR_of_ne x (b := (μ, y)) h', ite_self]

variable {𝔸 : Type*} [NormedCommRing 𝔸] [NormedAlgebra ℂ 𝔸] [CompleteSpace 𝔸]
  {cA CA Cr εV t : ℝ} (hc : ActConst F N (Module.finrank ℝ (HS hG)) cA CA Cr) (hcond : ActCond F S cA CA κ εV t)
  {U : Config N (SequenceAverages.N0 (TT))} (hU : ∀ μ x, U μ x ∈ G.carrier) (hSb : Sb ⊆ bStarO S n)

include hc hcond hU hSb in
/-- **`lem:fluctuation-identity`(i)**: the integral of a bounded function of the field on `S₀(Z)` with the covariance
`Γ_S⁻¹` of the background is the conditioned integral at `s = 1`. -/
theorem bg_integral {w : QuadCoord hG (S := TT)} (hw : A.AdmT Finset.univ CA U w) (h : A.Bg Sb (pt hG U w) σ)
    (Z : Finset (scaleGrid S n).Idx) {Ψ : Fd N S n → 𝔸} (hΨm : LieMeas (G := G) Ψ) {K : ℝ}
    (hΨ : ∀ B : Fd N S n, (∀ μ y, B μ y ∈ G.lie) → ‖Ψ B‖ ≤ K) :
    ∫ x, Ψ (cut (S₀ S n Sb Z) (fldR hG (A.uS Sb) (WithLp.ofLp x))) ∂(bgM hG ΩD (pt hG U w) σ Sb) =
      A.fI Sb Z (A.ext0 Z Finset.univ fun _ => 1) (pt hG U w) 0 Ψ := by
  have hn : n ≤ S.k := Nat.le_of_succ_le hj
  have hκ1 := kap_ge hcond.κ10
  have hκ' : 0 ≤ 4 * κ + 1 := by linarith only [hκ1]
  have hα0 := alpG_nonneg (N := N) hc.1.le ((S.L : ℝ) ^ S.mM)
  have hγ := F.γf_pos
  obtain ⟨η, b, b₂, τ, hη0, hα, hτ, hτ4, ht1, hall⟩ := A.forms_all hc hκ' hcond.κM hcond.exp hU hSb
  have hadm := hw 1 (by rw [norm_one]; exact ht1.le)
  rw [mixW_one] at hadm
  have p : A.Par Z Finset.univ (A.ext0 Z Finset.univ fun _ => 1) (pt hG U w) (4 * κ + 1) :=
    par_ext (Finset.subset_univ _) hκ' hcond.κM (fun _ => by rw [norm_one]; exact Real.one_le_exp hκ') hadm
  obtain ⟨hQ, hB, hB₂⟩ := hall Z Finset.univ p.hW _ p.hs0 p.hs w hw
  obtain ⟨Sq, g1, q1, q2, q3, hop⟩ := bg_ops A h hSb
  have hop := hop Z _ p
  obtain ⟨hpos, hTT⟩ := real_pair hG g1 q1 h.symm q2 h.pos q3
  -- the two parts of the bonds
  have hR : ∀ c, c ∈ A.uS Sb ↔ c ∈ A.u₀ Sb Z ∨ c ∈ A.u₁ Sb Z := fun c => by
    constructor
    · rintro ⟨b, hb, h2⟩
      by_cases hbZ : b ∈ S₀ S n Sb Z
      · exact Or.inl ⟨b, hbZ, h2⟩
      · exact Or.inr ⟨b, ⟨hb, hbZ⟩, h2⟩
    · rintro (⟨b, hb, h2⟩ | ⟨b, hb, h2⟩)
      · exact ⟨b, hb.1, h2⟩
      · exact ⟨b, hb.1, h2⟩
  have hd : ∀ c ∈ A.u₀ Sb Z, c ∉ A.u₁ Sb Z := by
    rintro c ⟨b, hb, h2⟩ ⟨b', hb', h2'⟩
    rw [key_injective hn (h2.trans h2'.symm)] at hb
    exact hb'.2 hb
  obtain ⟨e, he1, he2⟩ : ∃ e : Cix hG (A.u₀ Sb Z) ⊕ Cix hG (A.u₁ Sb Z) ≃ Cix hG (A.uS Sb),
      (∀ i, (e (Sum.inl i)).1.1 = i.1.1 ∧ (e (Sum.inl i)).2 = i.2) ∧ ∀ i, (e (Sum.inr i)).1.1 = i.1.1 ∧ (e (Sum.inr i)).2 = i.2 :=
    ⟨cixE hG hR hd, fun _ => ⟨rfl, rfl⟩, fun _ => ⟨rfl, rfl⟩⟩
  have hdl : ∀ (c₀ : LBond (TT)) (a c), dl hG c₀ a c ∈ G.lieC := fun c₀ a c => by
    unfold dl
    split_ifs
    · exact eb_lieC hG a
    · exact (G.lieCSubmodule hG).zero_mem
  -- the operator of the bonds of `S₀(Z)`
  have h0 : ∀ (i j : Cix hG (A.u₀ Sb Z)), ntr (eb hG i.2 * A.opΓ (S₀ S n Sb Z) Z (A.ext0 Z Finset.univ fun _ => 1) (pt hG U w)
      (dl hG j.1.1 j.2) i.1.1) = (mreal hG (A.uS Sb) (GB hG ΩD (pt hG U w) σ Sb) (e (Sum.inl i)) (e (Sum.inl j)) : ℂ) := fun i j => by
    rw [mreal_entry hG g1, (he1 i).1, (he1 i).2, (he1 j).1, (he1 j).2, ← (hop _ (hdl _ _)).1]
    have hsS := A.summableΓ p.hW p.hs0 p.hκ p.hκM p.hs p.hΦ hSb
    obtain ⟨K', k1, k2, k3⟩ := A.opΓ_sub (S₀_sub Sb Z)
    have hsS' := k1 _ _ _ (A.summableΓ p.hW p.hs0 p.hκ p.hκM p.hs p.hΦ ((S₀_sub Sb Z).trans hSb))
    rw [k2]
    have m1 := (ContinuousLinearMap.apply ℂ (LBond (TT) → Matrix (Fin N) (Fin N) ℂ) (dl hG j.1.1 j.2)).hasSum hsS.hasSum
    have m2 := (ContinuousLinearMap.apply ℂ (LBond (TT) → Matrix (Fin N) (Fin N) ℂ) (dl hG j.1.1 j.2)).hasSum hsS'.hasSum
    refine congrArg (fun X => ntr (eb hG i.2 * X)) ((Pi.hasSum.1 m2 i.1.1).unique ((Pi.hasSum.1 m1 i.1.1).congr_fun fun ι => ?_))
    show A.cf Z _ (A.ωΓ Sb ι) • K' ι (pt hG U w) (dl hG j.1.1 j.2) i.1.1 = A.cf Z _ (A.ωΓ Sb ι) • A.KΓ Sb ι (pt hG U w) (dl hG j.1.1 j.2) i.1.1
    have hsup : ∀ c, c ∉ ulpS S mw hmw hC (S₀ S n Sb Z) → dl hG j.1.1 j.2 c = 0 := fun c hc' =>
      ite_eq_right fun h' : c = j.1.1 => hc' (h' ▸ j.1.2)
    rw [k3 ι _ _ hsup _ i.1.2]
  have hsy := mreal_symm hG g1 h.symm
  have hQe : ∀ i j, A.Qs Sb Z (A.ext0 Z Finset.univ fun _ => 1) (pt hG U w) i j =
      mreal hG (A.uS Sb) (GB hG ΩD (pt hG U w) σ Sb) (e (Sum.inl i)) (e (Sum.inl j)) := fun i j => by
    rw [Qs_entry, h0, h0, ← congrFun (congrFun hsy (e (Sum.inl j))) (e (Sum.inl i)), Matrix.transpose_apply]
    ring
  have hBe : ∀ i k, A.Bs Sb Z (A.ext0 Z Finset.univ fun _ => 1) (pt hG U w) i k =
      ((∑ j, mreal hG (A.uS Sb) (GB hG ΩD (pt hG U w) σ Sb) (e (Sum.inl i)) (e (Sum.inr j)) *
        mreal hG (A.uS Sb) Sq (e (Sum.inr j)) k : ℝ) : ℂ) := fun i k => by
    rw [Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    show mop hG (A.u₀ Sb Z) (A.u₁ Sb Z) (A.opΓ Sb Z (A.ext0 Z Finset.univ fun _ => 1) (pt hG U w)) i j *
      mop hG (A.u₁ Sb Z) (A.uS Sb) (A.opT Sb Z (A.ext0 Z Finset.univ fun _ => 1) (pt hG U w)) j k = _
    rw [Complex.ofReal_mul, mreal_entry hG g1, mreal_entry hG q1, (he1 i).1, (he1 i).2, (he2 j).1, (he2 j).2,
      ← (hop _ (hdl _ _)).1, ← (hop _ (hdl _ _)).2, mop_entry, mop_entry, cvec_single, cvec_single]
  -- the integrand
  obtain ⟨Ψ', hΨ', hΨe⟩ := id hΨm
  have hsm : StronglyMeasurable fun x => Ψ (A.fld Sb Z x) := by
    rw [show (fun x => Ψ (A.fld Sb Z x)) = fun x => Ψ' (A.fld Sb Z x) from funext fun x => hΨe _ (A.fld_lie x)]
    exact hΨ'.comp_measurable A.fld_measurable
  have hbd : ∀ x, ‖Ψ (A.fld Sb Z x)‖ ≤ K := fun x => hΨ _ (A.fld_lie x)
  have hK : 0 ≤ K := (norm_nonneg _).trans (hbd 0)
  have hgr : ∀ x : Cix hG (A.u₀ Sb Z) → ℝ, ‖Ψ (A.fld Sb Z x)‖ ≤ K * Real.exp (1 / 2 * alpG N cA ((S.L : ℝ) ^ S.mM) * nsq x) := fun x =>
    (hbd x).trans (le_mul_of_one_le_right hK (Real.one_le_exp (mul_nonneg (mul_nonneg (by norm_num) hα0)
      (Finset.sum_nonneg fun _ _ => sq_nonneg _))))
  have hint := (condI_integral_le hQ (by linarith only [hγ]) hα0 hα hη0 _ (A.fld_meas (Sb := Sb) (Z := Z) hΨm) hgr
    (A.Bs Sb Z (A.ext0 Z Finset.univ fun _ => 1) (pt hG U w)) 0 hB hB₂ hτ hτ4).1
  have key := conditioning_vec e hpos (mreal hG (A.uS Sb) Sq) hTT hsm hbd hQe hBe hint
  refine Eq.trans ?_ key
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  exact congrArg Ψ (cut_fldR A Z _ _ fun i i' h1 h2 =>
    congrArg (WithLp.ofLp x) (Prod.ext (Subtype.ext ((he1 i).1.trans h1.symm)) ((he1 i).2.trans h2.symm)))

end WalkFamilies
end CoreLean

end
