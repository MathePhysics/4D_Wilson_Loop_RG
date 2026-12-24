module

public import CoreLean.StepIsoCoords
public import CoreLean.JacF

@[expose] public section

/-! # The first factor of the Jacobian under the isometries

BALABAN_CORE.tex, proof of `thm:small-field-step`(i), "The covariance": the product `∏_c σ₀|det(Lq_c)|` of the identity
`eq:step-torus-identity` is invariant under an isometry of the torus onto itself, since `Lq_c` at the image bond is `Lq_c`, or, in
a reflected direction, `Ad_{M(V)(c)⁻¹}(Lq_c)Ad_{V(b₀)}`, and `det(Ad_g|_𝔤)² = 1` (`prod_det_iso`). -/

open scoped Classical Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField
namespace SignedPerm

open Lattices SeqDom SequenceAverages SequenceIndex RetainedUnit RetainedGauge MultiscaleAverages RelativeAverage AxialReference
  LatticePaths AverageHolo BlockPaths WalkLocal

variable {N : ℕ} [NeZero N]
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-- `|det(-Ad_g|_𝔤)| = 1` for `g ∈ G`. -/
lemma abs_det_negAdL {G : GaugeGroup N} (hG : G.LieInput) {g : GLN} (hg : g ∈ G.carrier)
    (h : ∀ A ∈ G.lie, negAdL g A ∈ G.lie) : |LinearMap.det (JacReal.restrR hG (negAdL g) h)| = 1 := by
  have e : JacReal.restrR hG (negAdL g) h =
      (-1 : ℝ) • JacReal.restrR hG (AdL g) (fun _ hA => G.Ad_mem_lie hg hA) := by
    refine LinearMap.ext fun x => Subtype.ext ?_
    rw [LinearMap.smul_apply, neg_one_smul]
    rfl
  have h1 : |LinearMap.det (JacReal.restrR hG (AdL g) fun _ hA => G.Ad_mem_lie hg hA)| = 1 := by
    rcases sq_eq_one_iff.1 (JacReal.det_Ad_sq (hG := hG) hg) with h2 | h2
    · rw [h2, abs_one]
    · rw [h2, abs_neg, abs_one]
  rw [e, LinearMap.det_smul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, h1]

/-- `|det|` on `𝔤` does not change under the multiplication by `-Ad_g` from both sides. -/
lemma abs_det_conj {G : GaugeGroup N} (hG : G.LieInput) {a b : GLN} (ha : a ∈ G.carrier) (hb : b ∈ G.carrier)
    {T T' : Mat →L[ℂ] Mat} (e : T' = negAdL a * T * negAdL b) (hT : ∀ A ∈ G.lie, T A ∈ G.lie) (hT' : ∀ A ∈ G.lie, T' A ∈ G.lie) :
    |LinearMap.det (JacReal.restrR hG T' hT')| = |LinearMap.det (JacReal.restrR hG T hT)| := by
  have hn : ∀ {g : GLN}, g ∈ G.carrier → ∀ A ∈ G.lie, negAdL g A ∈ G.lie := fun hg A hA =>
    G.neg_mem_lie (G.Ad_mem_lie hg hA)
  have h1 : JacReal.restrR hG T' hT' =
      (JacReal.restrR hG (negAdL a) (hn ha)).comp ((JacReal.restrR hG T hT).comp (JacReal.restrR hG (negAdL b) (hn hb))) := by
    refine LinearMap.ext fun x => Subtype.ext ?_
    show T' x = negAdL a (T (negAdL b x))
    rw [e]
    rfl
  rw [h1, LinearMap.det_comp, LinearMap.det_comp, abs_mul, abs_mul, abs_det_negAdL hG ha, abs_det_negAdL hG hb, one_mul, mul_one]

variable {P : SignedPerm} {G : GaugeGroup N} {S : SeqDom} {n : ℕ} {t : Site (SequenceAverages.N0 S)} {rM : ℝ}
  {σ σ' : CoordSetting G (r0 (hS S) rM) (hS S) S.mT S.k n}

/-- **The product of the first factors of the Jacobian is invariant** (see the module documentation). -/
theorem prod_det_iso (I : P.SettingsIso S n t σ σ') (hG : G.LieInput) (hcO : ∀ c, c ∈ RetainedUnit.cO S n)
    {V V' : Config N (nn (hS S) S.mT S.k n)} (hV : σ.Vref = V) (hV' : σ'.Vref = V')
    (hq : ∀ c : Fin 4 × CoarseL (hS S) S.mT S.k n, ∀ B ∈ G.lie,
      qc V (RetainedUnit.cm (hS S) S.mT S.k n c) c.1 (hS S) B ∈ G.lie)
    (hq' : ∀ c : Fin 4 × CoarseL (hS S) S.mT S.k n, ∀ B ∈ G.lie,
      qc V' (RetainedUnit.cm (hS S) S.mT S.k n c) c.1 (hS S) B ∈ G.lie) (σ₀ : ℝ) :
    ∏ c : Fin 4 × CoarseL (hS S) S.mT S.k n, (σ₀ * |LinearMap.det (JacReal.restrR hG
        (JacF.Lq V' (RetainedUnit.cm (hS S) S.mT S.k n c) c.1 (hS S)) (JacF.Lq_mem_lie (hq' c)))|)⁻¹ =
      ∏ c : Fin 4 × CoarseL (hS S) S.mT S.k n, (σ₀ * |LinearMap.det (JacReal.restrR hG
        (JacF.Lq V (RetainedUnit.cm (hS S) S.mT S.k n c) c.1 (hS S)) (JacF.Lq_mem_lie (hq c)))|)⁻¹ := by
  subst hV hV'
  -- one bond
  have key : ∀ (c : Fin 4 × CoarseL (hS S) S.mT S.k n) (y' : Site (nn (hS S) S.mT S.k n)) (μ' : Fin 4),
      y' = (if P.neg c.1 then P.cNeg (levelTrans S n t) (RetainedUnit.cm (hS S) S.mT S.k n c) c.1 (hS S)
        else P.apply (RetainedUnit.cm (hS S) S.mT S.k n c) + levelTrans S n t) → μ' = P.σ c.1 →
      ∀ hq₁ : ∀ B ∈ G.lie, qc σ'.Vref y' μ' (hS S) B ∈ G.lie,
      |LinearMap.det (JacReal.restrR hG (JacF.Lq σ.Vref (RetainedUnit.cm (hS S) S.mT S.k n c) c.1 (hS S))
          (JacF.Lq_mem_lie (hq c)))| =
        |LinearMap.det (JacReal.restrR hG (JacF.Lq σ'.Vref y' μ' (hS S)) (JacF.Lq_mem_lie hq₁))| := by
    rintro c y' μ' hy rfl hq₁
    cases hf : P.neg c.1
    · rw [hf] at hy
      simp only [Bool.false_eq_true, ↓reduceIte] at hy
      subst hy
      have e : JacF.Lq σ'.Vref (P.apply (RetainedUnit.cm (hS S) S.mT S.k n c) + levelTrans S n t) (P.σ c.1) (hS S) =
          JacF.Lq σ.Vref (RetainedUnit.cm (hS S) S.mT S.k n c) c.1 (hS S) := by
        refine ContinuousLinearMap.ext fun Z => ?_
        unfold JacF.Lq
        rw [ContinuousLinearMap.smul_apply, ContinuousLinearMap.smul_apply, I.Vref, P.qc_config _ _ σ.Vref c.1 (hS S) hf]
      simp only [e]
    · rw [hf] at hy
      simp only [↓reduceIte] at hy
      subst hy
      refine (abs_det_conj hG (a := (avgM σ.Vref (RetainedUnit.cm (hS S) S.mT S.k n c) c.1 (hS S))⁻¹)
        (b := σ.Vref c.1 (RetainedUnit.bZero (RetainedUnit.cm (hS S) S.mT S.k n c) c.1 (hS S)).2)
        (G.carrier.inv_mem (I.MG c (hcO c))) (I.VG _ _) ?_ _ _).symm
      refine ContinuousLinearMap.ext fun Z => ?_
      have e := P.qc_config_neg (levelTrans S n t) (RetainedUnit.cm (hS S) S.mT S.k n c) σ.Vref c.1 (hS S) hf
        (I.loops c (hcO c) hf) (-Ad (σ.Vref c.1 (RetainedUnit.bZero (RetainedUnit.cm (hS S) S.mT S.k n c) c.1 (hS S)).2) Z)
      rw [Ad_neg, neg_neg, ← Ad_mul, inv_mul_cancel, Ad_one] at e
      unfold JacF.Lq
      rw [I.Vref]
      simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.mul_apply, negAdL_apply, e, Ad_smul, Ad_neg, smul_neg,
        map_neg]
  refine (Fintype.prod_equiv (P.bondEquiv (levelTrans S (n + 1) t)) _ _ fun c => ?_).symm
  exact congrArg (fun x : ℝ => (σ₀ * x)⁻¹)
    (key c _ _ (P.cm_bondImg S I.hn t I.ht c) (P.bondImg_fst (levelTrans S (n + 1) t) c) (hq' _))

end SignedPerm
end RetainedSmallField
end CoreLean

end

end
