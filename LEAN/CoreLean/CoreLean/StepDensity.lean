module

public import CoreLean.StepIsoCoords
public import CoreLean.StepDataExist
public import CoreLean.StepTorus

@[expose] public section

/-! # The density of the fluctuation integral, and the change of variables under an isometry

BALABAN_CORE.tex, proof of `thm:small-field-step`(i), "The covariance". The Gaussian integral times the fluctuation integral is
one integral over the `𝔤`-valued functions on `𝖻^*(Λ)` (`gauss_mul_integral`). By `eq:fluctuation-weight` and
`prop:localised-action`(i) its integrand, where the cut-offs do not vanish, is the exponential of
`-g^{-2}(𝒜(U_n) - 𝒜(U_{n+1}) + 𝐆) + Σ_cJ_c + Σ_b log(σ(B'(b))/σ₀) + Σ_τ(𝐄_τ(U_n) - 𝐄_τ(U_{n+1}))` (`StepGeometry.dExp`,
`FluctStep.dens_eq`): the weight `e^{-½⟨A, ΓA⟩}` cancels, and every term is invariant under the isometries.
* `isoCoord`: an isometry of the torus acts on the coordinates by a linear isometry;
* `FluctStep.integral_iso`: the integrals of two steps agree if their integrands correspond under it. -/

open Set MeasureTheory Filter
open scoped Classical Matrix Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean

namespace ComplexGauss

open Matrix WithLp ProbabilityTheory

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **The Gaussian measure as a density**: `∫e^{-½⟨x, Γx⟩}dx · ∫F dμ_{Γ⁻¹} = ∫e^{-½⟨x, Γx⟩}F(x)dx`. -/
theorem gauss_integral {Γ : Matrix ι ι ℝ} (hΓ : Γ.PosDef) (F : EuclideanSpace ℝ ι → ℂ) :
    ((∫ x : EuclideanSpace ℝ ι, Real.exp (-(1 / 2) * (ofLp x ⬝ᵥ (Γ *ᵥ ofLp x))) : ℝ) : ℂ) *
        ∫ x, F x ∂(multivariateGaussian 0 Γ⁻¹) =
      ∫ x : EuclideanSpace ℝ ι, ((Real.exp (-(1 / 2) * (ofLp x ⬝ᵥ (Γ *ᵥ ofLp x))) : ℝ) : ℂ) * F x := by
  have hr := (root_re_pos hΓ).1
  have hemb := (MeasurableEquiv.toLp 2 (ι → ℝ)).measurableEmbedding
  -- the integral in the density `c·e^{-½⟨x, Γx⟩}`
  have key : ∀ F : EuclideanSpace ℝ ι → ℂ, ∫ x, F x ∂(multivariateGaussian 0 Γ⁻¹) =
      ((root (cM Γ)).re : ℂ) *
        ∫ x : EuclideanSpace ℝ ι, ((Real.exp (-(1 / 2) * (ofLp x ⬝ᵥ (Γ *ᵥ ofLp x))) : ℝ) : ℂ) * F x := fun F => by
    have hg : gaussM Γ = volume.withDensity fun x => ((gdens Γ x).toNNReal : ENNReal) := rfl
    have hmeas : Measurable fun x => (gdens Γ x).toNNReal := (continuous_gdens Γ).measurable.real_toNNReal
    rw [← gaussM_eq hΓ]
    refine (hemb.integral_map _).trans ?_
    rw [hg, integral_withDensity_eq_integral_smul hmeas, ← integral_const_mul]
    refine Eq.trans (integral_congr_ae (Filter.Eventually.of_forall fun x => ?_))
      ((PiLp.volume_preserving_toLp ι).integral_comp hemb fun x : EuclideanSpace ℝ ι =>
        ((root (cM Γ)).re : ℂ) * (((Real.exp (-(1 / 2) * (ofLp x ⬝ᵥ (Γ *ᵥ ofLp x))) : ℝ) : ℂ) * F x))
    show (gdens Γ x).toNNReal • F (toLp 2 x) = _
    rw [NNReal.smul_def, Real.coe_toNNReal _ (gdens_nonneg hΓ x), Complex.real_smul, gdens, Complex.ofReal_mul, mul_assoc]
  -- the total mass is one
  have h1 := key fun _ => 1
  rw [integral_const, probReal_univ, one_smul] at h1
  simp only [mul_one] at h1
  rw [integral_complex_ofReal] at h1
  rw [key F, ← mul_assoc, mul_comm (((∫ x : EuclideanSpace ℝ ι, _ : ℝ)) : ℂ), ← h1, one_mul]

end ComplexGauss

namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkBridge WalkLocal PartitionUnity MultiscaleAverages
  RetainedGauge RetainedUnit RetainedVariational SequenceOperators CompressedInverse ConcretePairing RetainedSmallField ComplexGauss
  ConjAlgebra ActStep Contracted Contracted.Grid

variable {N : ℕ} [NeZero N]

/-! ### The coordinates of a field -/

section Coords

set_option hygiene false in
local notation "TT" => walkSeq S n mw hmw hC

variable {G : GaugeGroup N} (hG : G.LieInput) {S : SeqDom} {n : ℕ} {mw : ℕ} {hmw : mw ≤ (oldSeq S n).mM}
  {hC : RetainedBaseCells (oldSeq S n) mw} {Sb : Set (Bd S n)}

/-- The field of the coordinates `x` is the form of the data of `x`. -/
lemma fldR_eq_form (hn : n < S.k) (hSb : Sb ⊆ bO S n) (x : Cix hG (ulpS S mw hmw hC Sb) → ℝ) :
    fldR hG (ulpS S mw hmw hC Sb) x = formOfDataL S n Sb (cvec hG (ulpS S mw hmw hC Sb) (cV x)) := by
  funext μ y
  by_cases hb : ((μ, y) : Bd S n) ∈ Sb
  · refine (fldR_of_eq (hC := hC) x (b := (μ, y)) (c := lbOf hn (μ, y) (hSb hb)) rfl).trans ?_
    exact (formOfDataL_of_mem hn hSb _ (b := (μ, y)) hb).symm
  · refine Eq.trans ?_ (formOfDataL_of_not _ (b := (μ, y)) hb).symm
    by_cases h1 : ∃ c : LBond (TT), key S n (μ, y) = c.1
    · obtain ⟨c, hc⟩ := h1
      refine (fldR_of_eq x (b := (μ, y)) hc).trans (cvec_of_notMem hG _ fun h2 => hb ?_)
      obtain ⟨b, hb1, hb2⟩ := h2
      exact key_injective hn.le (hb2.trans hc.symm) ▸ hb1
    · exact fldR_of_ne x (b := (μ, y)) fun c hc => h1 ⟨c, hc⟩

/-- **The norm of the coordinates** is the norm of the field. -/
lemma sum_sq_fldR (hn : n < S.k) (hSb : Sb ⊆ bStarO S n) (x : Cix hG (ulpS S mw hmw hC Sb) → ℝ) :
    ∑ i, x i ^ 2 = ∑ b ∈ Finset.univ.filter (· ∈ bStarO S n), hs2 (fldR hG (ulpS S mw hmw hC Sb) x b.1 b.2) := by
  rw [fldR_eq_form hG hn (hSb.trans Set.sdiff_subset), sum_hs2_formOfData S n hn Sb hSb]
  refine Eq.trans ?_ (sum_hs2_filter (ulpS S mw hmw hC Sb) _ fun c hc => cvec_of_notMem hG _ hc)
  refine Eq.trans ?_ (sum_hs2_cvec hG (R := ulpS S mw hmw hC Sb) (cV x)).symm
  exact Finset.sum_congr rfl fun i _ => by
    show _ = ‖((x i : ℝ) : ℂ)‖ ^ 2
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]

/-- The coordinates of a real field on `Sb`. -/
def coF (B : Fd N S n) (i : Cix hG (ulpS S mw hmw hC Sb)) : ℝ :=
  (ntr (eb hG i.2 * B i.1.2.choose.1 i.1.2.choose.2)).re

lemma fldR_coF (hn : n < S.k) (hSb : Sb ⊆ bO S n) {B : Fd N S n} (hB : ∀ μ y, B μ y ∈ G.lie)
    (h0 : ∀ μ y, (μ, y) ∉ Sb → B μ y = 0) : fldR hG (ulpS S mw hmw hC Sb) (coF hG B) = B := by
  funext μ y
  by_cases hb : ((μ, y) : Bd S n) ∈ Sb
  · have hR : (lbOf hn (μ, y) (hSb hb) : LBond (TT)) ∈ ulpS S mw hmw hC Sb := ⟨(μ, y), hb, rfl⟩
    refine (fldR_of_eq (hC := hC) (coF hG B) (b := (μ, y)) (c := lbOf hn (μ, y) (hSb hb)) rfl).trans ?_
    refine (cvec_of_mem hG _ ⟨_, hR⟩).trans ?_
    have e : hR.choose = (μ, y) := key_injective hn.le hR.choose_spec.2
    refine Eq.trans (Finset.sum_congr rfl fun a _ => ?_) (sum_eb_lie hG (hB μ y))
    show (((ntr (eb hG a * B hR.choose.1 hR.choose.2)).re : ℝ) : ℂ) • eb hG a = _
    rw [e, ntr_eb_real hG a (hB μ y)]
  · rw [h0 μ y hb, fldR_eq_form hG hn hSb]
    exact formOfDataL_of_not _ (b := (μ, y)) hb

lemma fldR_add (x x' : Cix hG (ulpS S mw hmw hC Sb) → ℝ) : fldR hG (ulpS S mw hmw hC Sb) (x + x') =
    fldR hG (ulpS S mw hmw hC Sb) x + fldR hG (ulpS S mw hmw hC Sb) x' := by
  have h : cvec hG (ulpS S mw hmw hC Sb) (cV (x + x')) = cvec hG (ulpS S mw hmw hC Sb) (cV x) + cvec hG (ulpS S mw hmw hC Sb) (cV x') := by
    rw [show cV (x + x') = cV x + cV x' from funext fun i => Complex.ofReal_add _ _]
    exact map_add (cvecL hG _) _ _
  funext μ y
  unfold fldR
  rw [Pi.add_apply, Pi.add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [h]
  split_ifs
  · rfl
  · rw [add_zero]

lemma fldR_smul (r : ℝ) (x : Cix hG (ulpS S mw hmw hC Sb) → ℝ) : fldR hG (ulpS S mw hmw hC Sb) (r • x) =
    (r : ℂ) • fldR hG (ulpS S mw hmw hC Sb) x := by
  have h : cvec hG (ulpS S mw hmw hC Sb) (cV (r • x)) = (r : ℂ) • cvec hG (ulpS S mw hmw hC Sb) (cV x) := by
    rw [show cV (r • x) = (r : ℂ) • cV x from funext fun i => Complex.ofReal_mul _ _]
    exact map_smul (cvecL hG _) _ _
  funext μ y
  unfold fldR
  rw [Pi.smul_apply, Pi.smul_apply, Finset.smul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [h]
  split_ifs
  · rfl
  · rw [smul_zero]

variable (P : SignedPerm) (t : Site (SequenceAverages.N0 S)) (V : Config N (nn (hS S) S.mT S.k n))

/-- The transport of the fields on `Sb` is real and vanishes off `Sb`. -/
lemma iso_fldR (hn : n < S.k) (hSb : Sb ⊆ bO S n) (hbs : ∀ b, P.bondImg (SignedPerm.levelTrans S n t) b ∈ Sb ↔ b ∈ Sb)
    (hV : ∀ μ x, V μ x ∈ G.carrier) (x : Cix hG (ulpS S mw hmw hC Sb) → ℝ) :
    (∀ μ y, RetainedUnit.isoForm P (SignedPerm.levelTrans S n t) V (fldR hG (ulpS S mw hmw hC Sb) x) μ y ∈ G.lie) ∧
      ∀ μ y, (μ, y) ∉ Sb → RetainedUnit.isoForm P (SignedPerm.levelTrans S n t) V (fldR hG (ulpS S mw hmw hC Sb) x) μ y = 0 := by
  have key : ∀ b : Bd S n, RetainedUnit.isoForm P (SignedPerm.levelTrans S n t) V (fldR hG (ulpS S mw hmw hC Sb) x)
      (P.bondImg (SignedPerm.levelTrans S n t) b).1 (P.bondImg (SignedPerm.levelTrans S n t) b).2 = if P.neg b.1 then
        -Ad (V b.1 b.2)⁻¹ (fldR hG (ulpS S mw hmw hC Sb) x b.1 b.2) else fldR hG (ulpS S mw hmw hC Sb) x b.1 b.2 :=
    fun b => P.isoForm_at_bondImg (SignedPerm.levelTrans S n t) V _ b
  refine ⟨P.isoForm_lie hG _ hV (fldR_lie x), fun μ y h => ?_⟩
  · obtain ⟨b, hb⟩ := (P.bondEquiv (SignedPerm.levelTrans S n t)).surjective (μ, y)
    replace hb : P.bondImg (SignedPerm.levelTrans S n t) b = (μ, y) := hb
    have h1 := key b
    have h2 : fldR hG (ulpS S mw hmw hC Sb) x b.1 b.2 = 0 := by
      rw [fldR_eq_form hG hn hSb]
      exact formOfDataL_of_not _ fun h' => h (hb ▸ (hbs b).2 h')
    rw [hb, h2] at h1
    rw [h1]
    split_ifs
    · simp [Ad]
    · rfl

/-- **The isometry of the coordinates**: the field of `isoCoord x` is the transport of the field of `x`. -/
theorem isoCoord (hn : n + 1 ≤ S.k) (ht : S.ef t ∈ S.TL (n + 1)) (hΩ : ∀ i z, z ∈ S.Ω i ↔ P.applyT z + S.ef t ∈ S.Ω i)
    (hSb : Sb ⊆ bStarO S n) (hbs : ∀ b, P.bondImg (SignedPerm.levelTrans S n t) b ∈ Sb ↔ b ∈ Sb) (hV : ∀ μ x, V μ x ∈ G.carrier) :
    ∃ T : EuclideanSpace ℝ (Cix hG (ulpS S mw hmw hC Sb)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Cix hG (ulpS S mw hmw hC Sb)),
      ∀ x, fldR hG (ulpS S mw hmw hC Sb) (WithLp.ofLp (T x)) =
        RetainedUnit.isoForm P (SignedPerm.levelTrans S n t) V (fldR hG (ulpS S mw hmw hC Sb) (WithLp.ofLp x)) := by
  have hSbO : Sb ⊆ bO S n := hSb.trans Set.sdiff_subset
  -- the linear map
  let T₀ : EuclideanSpace ℝ (Cix hG (ulpS S mw hmw hC Sb)) →ₗ[ℝ] EuclideanSpace ℝ (Cix hG (ulpS S mw hmw hC Sb)) :=
    { toFun := fun x => WithLp.toLp 2 (coF hG (P.isoFormL (SignedPerm.levelTrans S n t) V (fldR hG (ulpS S mw hmw hC Sb) (WithLp.ofLp x))))
      map_add' := fun x x' => by
        refine PiLp.ext fun i => ?_
        show coF hG _ i = coF hG _ i + coF hG _ i
        rw [WithLp.ofLp_add, fldR_add, map_add]
        unfold coF
        rw [Pi.add_apply, Pi.add_apply, mul_add, ntr_add', Complex.add_re]
      map_smul' := fun r x => by
        refine PiLp.ext fun i => ?_
        show coF hG _ i = r * coF hG _ i
        rw [WithLp.ofLp_smul, fldR_smul, map_smul]
        unfold coF
        rw [Pi.smul_apply, Pi.smul_apply, mul_smul_comm, ntr_smul, Complex.re_ofReal_mul] }
  have hT₀ : ∀ x, fldR hG (ulpS S mw hmw hC Sb) (WithLp.ofLp (T₀ x)) =
      RetainedUnit.isoForm P (SignedPerm.levelTrans S n t) V (fldR hG (ulpS S mw hmw hC Sb) (WithLp.ofLp x)) := fun x => by
    obtain ⟨h1, h2⟩ := iso_fldR hG P t V hn hSbO hbs hV (WithLp.ofLp x)
    exact fldR_coF hG hn hSbO h1 h2
  have hnorm : ∀ x, ‖T₀ x‖ = ‖x‖ := fun x => by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
    refine (sum_sq_fldR hG hn hSb (WithLp.ofLp (T₀ x))).trans (Eq.trans ?_ (sum_sq_fldR hG hn hSb (WithLp.ofLp x)).symm)
    rw [hT₀]
    symm
    refine Finset.sum_equiv (P.bondEquiv (SignedPerm.levelTrans S n t)) (fun b => ?_) fun b _ => ?_
    · rw [Finset.mem_filter, Finset.mem_filter]
      exact and_congr (iff_of_true (Finset.mem_univ _) (Finset.mem_univ _)) (P.bStarO_iso S hn t ht hΩ b).symm
    · have h1 : RetainedUnit.isoForm P (SignedPerm.levelTrans S n t) V (fldR hG (ulpS S mw hmw hC Sb) (WithLp.ofLp x))
          (P.bondEquiv (SignedPerm.levelTrans S n t) b).1 (P.bondEquiv (SignedPerm.levelTrans S n t) b).2 = _ :=
        P.isoForm_at_bondImg (SignedPerm.levelTrans S n t) V _ b
      rw [h1]
      split_ifs
      · rw [hs2_neg, SFBounds.hs2_Ad_unitary (G.unitary _ (G.carrier.inv_mem (hV _ _)))]
      · rfl
  let T₁ : EuclideanSpace ℝ (Cix hG (ulpS S mw hmw hC Sb)) →ₗᵢ[ℝ] EuclideanSpace ℝ (Cix hG (ulpS S mw hmw hC Sb)) := ⟨T₀, hnorm⟩
  exact ⟨T₁.toLinearIsometryEquiv rfl, fun x => hT₀ x⟩

end Coords

/-! ### The density -/

section Density

variable {G : GaugeGroup N} {hG : G.LieInput} {R₀ : SeqDom} {P₀ : DerivedConstants hG R₀.L} {ν : SettingNumbers}
  {κ mm aV0 aV1 B₃ εBF cloc : ℝ} {k n mM : ℕ} {ρ : RefNumbers} {α₀ α₁ E₀ : ℝ}

/-- **The exponent of the density** at a field `A` and a minimal configuration `U_n` for the moved data. -/
def _root_.CoreLean.RetainedUnit.StepGeometry.dExp (𝒢 : StepGeometry hG R₀ P₀ ν κ mm aV0 aV1 B₃ εBF cloc k n mM) (𝒞 : StepCouplings ρ 𝒢 α₀ α₁ E₀) {rM : ℝ}
    (σ : CoordSetting G (r0 (hS 𝒢.S) rM) (hS 𝒢.S) 𝒢.S.mT 𝒢.S.k n) (A : 𝒢.Fld) (Un : Config N (SequenceAverages.N0 𝒢.S)) : ℂ :=
  -((𝒞.g : ℂ) ^ 2)⁻¹ * (actionOn (oldSeq 𝒢.S n) 𝒢.W Un - actionOn (oldSeq 𝒢.S n) 𝒢.W 𝒢.D.U + gaugeFix 𝒢.S n σ.Vref (Bprime σ ((𝒞.g : ℂ) • A))) +
      ((∑ c ∈ σ.cset, Jc σ hG (σ.Cmap ((𝒞.g : ℂ) • A)) c) +
        ∑ b ∈ σ.bset, Complex.log (detC hG (Bprime σ ((𝒞.g : ℂ) • A) b.1 b.2))) +
    ∑ᶠ (τ : OldTerm 𝒢.S) (_ : τ.Mem 𝒢.OD),
      (τ.value hG 𝒢.OD (fun j => (𝒞.T j).E) 𝒞.β Un - τ.value hG 𝒢.OD (fun j => (𝒞.T j).E) 𝒞.β 𝒢.D.U)

namespace FluctStep

variable {𝔫 : FluctNums} {𝒢 : StepGeometry hG R₀ P₀ ν κ mm aV0 aV1 B₃ εBF cloc k n mM} {𝒞 : StepCouplings ρ 𝒢 α₀ α₁ E₀}
  (X : FluctStep 𝔫 𝒢 𝒞) (𝒱 : LAPots 𝔫 hG R₀ P₀ ν κ mm aV0 aV1 B₃ εBF cloc k n mM ρ α₀ α₁ E₀)

/-- The product of the cut-offs. -/
def cutP (x : EuclideanSpace ℝ (Cix hG (ulpS 𝒢.S 𝔫.mw X.hmw X.hC 𝒢.bs))) : ℝ :=
  ∏ b ∈ Finset.univ.filter (· ∈ 𝒢.bs), X.cut.χ b (𝒞.g * ‖X.field x b.1 b.2‖)

/-- `⟨A, ΓA⟩` at the field with the coordinates `x`. -/
def quadF (x : EuclideanSpace ℝ (Cix hG (ulpS 𝒢.S 𝔫.mw X.hmw X.hC 𝒢.bs))) : ℝ :=
  formB (cvec hG (ulpS 𝒢.S 𝔫.mw X.hmw X.hC 𝒢.bs) (cV (WithLp.ofLp x)))
    (GB hG 𝒢.ΩD X.qBg X.σ 𝒢.bs (cvec hG (ulpS 𝒢.S 𝔫.mw X.hmw X.hC 𝒢.bs) (cV (WithLp.ofLp x))))

/-- **The integrand** with respect to the Lebesgue measure of the coordinates. -/
def dens (x : EuclideanSpace ℝ (Cix hG (ulpS 𝒢.S 𝔫.mw X.hmw X.hC 𝒢.bs))) : ℂ :=
  (X.cutP x : ℂ) * (((Real.exp (-(X.quadF x) / 2) : ℝ) : ℂ) *
    Complex.exp (∑ᶠ (Y : Set 𝒢.Tr) (_ : 𝒢.YMeets Y), (𝒱.Vb 𝒢 𝒞 Y).V (X.field x)))

/-- **The Gaussian integral times the fluctuation integral** is the integral of the density. -/
theorem gauss_mul_integral : (X.gauss : ℂ) * X.integral 𝒱 = ∫ x, X.dens 𝒱 x := by
  obtain ⟨Sq, hSq, -⟩ := bg_ops X.A X.bg X.bs_sub
  have hP := mreal_posDef hG _ hSq X.bg.symm X.bg.pos
  have hq : ∀ x, -(1 / 2) * (WithLp.ofLp x ⬝ᵥ (mreal hG (ulpS 𝒢.S 𝔫.mw X.hmw X.hC 𝒢.bs) (GB hG 𝒢.ΩD X.qBg X.σ 𝒢.bs) *ᵥ
      WithLp.ofLp x)) = -(X.quadF x) / 2 := fun x => by
    refine (congrArg (fun r : ℝ => -(1 / 2) * r) ((formB_cvec hG (R := ulpS 𝒢.S 𝔫.mw X.hmw X.hC 𝒢.bs) _ _).symm.trans
      (congrArg (formB _) (cvec_mreal hG hSq (WithLp.ofLp x))))).trans ?_
    show -(1 / 2) * X.quadF x = _
    ring
  have h := gauss_integral hP fun x => (X.cutP x : ℂ) *
    Complex.exp (∑ᶠ (Y : Set 𝒢.Tr) (_ : 𝒢.YMeets Y), (𝒱.Vb 𝒢 𝒞 Y).V (X.field x))
  refine (congrArg₂ (fun (a : ℝ) (b : ℂ) => (a : ℂ) * b) (integral_congr_ae (Eventually.of_forall fun x =>
    congrArg Real.exp (hq x).symm)) rfl).trans (h.trans (integral_congr_ae (Eventually.of_forall fun x => ?_)))
  refine (congrArg (fun r : ℝ => ((Real.exp r : ℝ) : ℂ) * ((X.cutP x : ℂ) *
    Complex.exp (∑ᶠ (Y : Set 𝒢.Tr) (_ : 𝒢.YMeets Y), (𝒱.Vb 𝒢 𝒞 Y).V (X.field x)))) (hq x)).trans ?_
  exact mul_left_comm _ _ _

/-- **`⟨A, ΓA⟩` is the unit form** at `CA`, for every setting of the bonds with the sets of the step at `V^{(n)}`. -/
theorem quadF_eq {σ : CoordSetting G (r0 (hS 𝒢.S) 𝔫.rM) (hS 𝒢.S) 𝒢.S.mT 𝒢.S.k n} (hσ : σ.Vref = 𝒢.D.Vn n)
    (hcs : ∀ c, c ∈ σ.cset ↔ c ∈ cO 𝒢.S n) (hbs : ∀ b ∈ bStarO 𝒢.S n, b ∈ σ.bStar) (x) :
    (X.quadF x : ℂ) = unitForm hG 𝒢.S n 𝒢.ΩD 𝒢.D.U (current (PairConcrete.aC (oldSeq 𝒢.S n)) hG 𝒢.D.U) σ
      (σ.Cmap (X.field x)) := by
  have hn : n < 𝒢.S.k := 𝒢.step.lt_k
  have hUG : ∀ μ x, 𝒢.D.U μ x ∈ G.carrier := 𝒢.D.U_G
  have hpt := pt_bgW (T := walkSeq 𝒢.S n 𝔫.mw X.hmw X.hC) hG hUG
  have hU : X.qBg.U = 𝒢.D.U := congrArg Quad.U hpt
  have hSbO : 𝒢.bs ⊆ bO 𝒢.S n := X.bs_sub.trans Set.sdiff_subset
  have hσX : X.σ.Vref = 𝒢.D.Vn n :=
    X.bg.st.1.trans (congrArg (fun V => RetainedUnit.Vq (hS 𝒢.S) 𝒢.S.mT 𝒢.S.k V n) hU)
  obtain ⟨hcX, hbX⟩ := setting_hyps X.bg.st.2.1 X.bg.st.2.2
  have hcσ : σ.cset = Finset.univ.filter (· ∈ cO 𝒢.S n) := Finset.ext fun c => by
    rw [hcs c, Finset.mem_filter]; simp
  -- the data of the field
  obtain ⟨μ, hμ⟩ : ∃ μ, μ = cvec hG (ulpS 𝒢.S 𝔫.mw X.hmw X.hC 𝒢.bs) (cV (WithLp.ofLp x)) := ⟨_, rfl⟩
  have hμr : μ ∈ realOn hG (ulpS 𝒢.S 𝔫.mw X.hmw X.hC 𝒢.bs) := by rw [hμ]; exact cvec_realOn hG _ _
  have hμl : ∀ c, μ c ∈ G.lie := ((mem_realOn hG).1 hμr).2
  have hfield : X.field x = formOfDataL 𝒢.S n 𝒢.bs μ := by rw [hμ]; exact fldR_eq_form hG hn hSbO _
  have hoff : ∀ ν z, (ν, z) ∉ bStarO 𝒢.S n → X.field x ν z = 0 := fun ν z h => X.field_off x fun h' => h (X.bs_sub h')
  have h1 := gammaS_pair hG hn 𝒢.ΩD X.qBg.U X.qBg.J X.σ hSbO hμl μ
  have h2 : (X.quadF x : ℂ) = ∑ c, ntr (μ c * GammaS hG 𝒢.S n 𝒢.ΩD X.qBg.U X.qBg.J X.σ 𝒢.bs μ c) := by
    unfold quadF formB
    rw [← hμ, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    have h3 := (GaugeGroup.mem_lie_iff.1 (hμl c)).2
    have h4 := (GaugeGroup.mem_lie_iff.1 (X.bg.real μ hμr c)).2
    have h5 := SFBounds.ntr_herm_im h3 h4
    show (((ntr ((μ c)ᴴ * GB hG 𝒢.ΩD X.qBg X.σ 𝒢.bs μ c)).re : ℝ) : ℂ) = ntr (μ c * GB hG 𝒢.ΩD X.qBg X.σ 𝒢.bs μ c)
    rw [h3]
    exact Complex.ext (Complex.ofReal_re _) ((Complex.ofReal_im _).trans h5.symm)
  refine h2.trans (h1.trans ?_)
  have hc1 : X.σ.Cmap (X.field x) = σ.Cmap (X.field x) := (Cmap_eq_CmapV_of X.σ hcX hbX _ hoff).trans
    ((congrArg (fun V => CmapV 𝒢.S n V (X.field x)) (hσX.trans hσ.symm)).trans (Cmap_eq_CmapV_of σ hcσ hbs _ hoff).symm)
  have hJ : X.qBg.J = current (PairConcrete.aC (oldSeq 𝒢.S n)) hG 𝒢.D.U :=
    (congrArg Quad.J hpt).trans (quad_J (T := walkSeq 𝒢.S n 𝔫.mw X.hmw X.hC) 𝒢.D.U _)
  rw [← hfield]
  refine (unitBil_eq_unitBilV hG X.σ hcX 𝒢.ΩD X.qBg.U X.qBg.J _ _).trans ?_
  refine (congrArg₂ (fun V B => unitBilV hG 𝒢.S n 𝒢.ΩD X.qBg.U X.qBg.J V B B) (hσX.trans hσ.symm) hc1).trans ?_
  refine (unitBil_eq_unitBilV hG σ hcσ 𝒢.ΩD X.qBg.U X.qBg.J _ _).symm.trans ?_
  exact congrArg₂ (fun U J => unitBil hG 𝒢.S n 𝒢.ΩD U J σ (σ.Cmap (X.field x)) (σ.Cmap (X.field x))) hU hJ

/-- **The density in the invariant form** (see the module documentation), for one setting `σ` of the bonds at `V^{(n)}`. -/
theorem dens_eq : ∃ σ : CoordSetting G (r0 (hS 𝒢.S) 𝔫.rM) (hS 𝒢.S) 𝒢.S.mT 𝒢.S.k n,
    σ.Vref = 𝒢.D.Vn n ∧ (∀ c, c ∈ σ.cset ↔ c ∈ cO 𝒢.S n) ∧ (∀ b, b ∈ σ.bset ↔ b ∈ bO 𝒢.S n) ∧ σ.IsReal ∧
    ∀ x, 𝒢.IsRealField 𝒞.g 𝔫.εf (X.field x) →
      ∀ Un, SupportedMinimalField (oldSeq 𝒢.S n) hG 𝒢.W aV0 (movedData 𝒢.S n 𝒢.D.U (Bprime σ ((𝒞.g : ℂ) • X.field x)))
          (restrictSupport (oldSeq 𝒢.S n) 𝒢.W Un) →
        X.dens 𝒱 x = (X.cutP x : ℂ) * Complex.exp (𝒢.dExp 𝒞 σ (X.field x) Un) := by
  obtain ⟨m₁, hm, σ, α, a₄, B_H, C₆, d, h1, h2, h3, h4, -, h6, h7⟩ := ((𝒱.clauses 𝒢).1 𝒞 X.bgArgs).1
  refine ⟨σ, h1, h2, h3, h4, fun x hx Un hUn => ?_⟩
  have hbs : ∀ b ∈ bStarO 𝒢.S n, b ∈ σ.bStar := fun b hb =>
    ⟨(h3 b).2 hb.1, fun ⟨c, hc, e⟩ => hb.2 ⟨c, (h2 c).1 hc, e⟩⟩
  have e6 := h6 _ hx Un hUn
  have e7 := h7 _ hx Un hUn
  have hg : (𝒞.g : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 𝒞.g_pos.ne'
  -- `⟨CgA, ΔCgA⟩ = g²⟨A, ΓA⟩`
  have hq : unitForm hG 𝒢.S n 𝒢.ΩD 𝒢.D.U (current (PairConcrete.aC (oldSeq 𝒢.S n)) hG 𝒢.D.U) σ
      (σ.Cmap ((𝒞.g : ℂ) • X.field x)) = (𝒞.g : ℂ) ^ 2 * (X.quadF x : ℂ) := by
    rw [X.quadF_eq h1 h2 hbs x]
    have e1 : σ.Cmap ((𝒞.g : ℂ) • X.field x) = (𝒞.g : ℂ) • σ.Cmap (X.field x) := (CmapL σ).map_smul _ _
    have gen : ∀ (F : 𝒢.Fld →ₗ[ℂ] 𝒢.Fld →ₗ[ℂ] ℂ) (c : ℂ) (v : 𝒢.Fld), F (c • v) (c • v) = c ^ 2 * F v v := fun F c v => by
      rw [map_smul, map_smul, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul]
      ring
    exact (congrArg (fun B => unitForm hG 𝒢.S n 𝒢.ΩD 𝒢.D.U (current (PairConcrete.aC (oldSeq 𝒢.S n)) hG 𝒢.D.U) σ B) e1).trans
      (gen (unitBilL hG 𝒢.S n 𝒢.ΩD 𝒢.D.U (current (PairConcrete.aC (oldSeq 𝒢.S n)) hG 𝒢.D.U) σ) _ _)
  rw [hq] at e6
  have hs : (((Real.exp (-(X.quadF x) / 2) : ℝ) : ℂ) *
      Complex.exp (∑ᶠ (Y : Set 𝒢.Tr) (_ : 𝒢.YMeets Y), (𝒱.Vb 𝒢 𝒞 Y).V (X.field x))) =
        Complex.exp (𝒢.dExp 𝒞 σ (X.field x) Un) := by
    rw [Complex.ofReal_exp, ← Complex.exp_add, ← e7]
    refine congrArg Complex.exp ?_
    have alg : ∀ g a s f q r : ℂ, g ≠ 0 → -(g ^ 2)⁻¹ * a + s = -(1 / 2) * (g ^ 2)⁻¹ * (g ^ 2 * q) + r →
        -q / 2 + (r + f) = -(g ^ 2)⁻¹ * a + s + f := fun g a s f q r h0 h => by
      rw [h, mul_assoc, inv_mul_cancel_left₀ (pow_ne_zero 2 h0)]
      ring
    have e8 : ((-(X.quadF x) / 2 : ℝ) : ℂ) = -(X.quadF x : ℂ) / 2 := by push_cast; ring
    exact (congrArg (· + _) e8).trans (alg _ _ _ _ _ _ hg e6)
  unfold dens
  rw [hs]

end FluctStep

/-! ### Two steps related by an isometry -/

/-- The data of a step on the torus as data on a support which is the torus. -/
@[simps V ε₁ U]
def _root_.CoreLean.RetainedUnit.StepData.ofUniv {S : SeqDom} {W : Set (Site (SequenceAverages.N0 S))} (hW : W = Set.univ) (D : StepData hG S aV0 aV1 B₃ εBF) : StepData hG S aV0 aV1 B₃ εBF W where
  V := D.V
  ε₁ := D.ε₁
  ε₁_nonneg := D.ε₁_nonneg
  ε₁_BF := D.ε₁_BF
  ε₁_small := D.ε₁_small
  V_G := D.V_G
  regular_on := by subst hW; exact D.regular_on
  U := D.U
  U_G := D.U_G
  U_outside := by subst hW; exact D.U_outside
  U_regular_on := by subst hW; exact D.U_regular_on
  minimal_on := by subst hW; exact D.minimal_on
  critical_on := by subst hW; exact D.critical_on
  axial := D.axial

/-- If the support is the torus, then `U_{n+1}` is regular. -/
theorem _root_.CoreLean.RetainedUnit.StepData.U_regular_of_univ {S : SeqDom} {W : Set (Site (SequenceAverages.N0 S))} (hW : W = Set.univ) (D : StepData hG S aV0 aV1 B₃ εBF W) :
    RegularField S hG D.U (B₃ * D.ε₁) := by
  subst hW
  exact D.U_regular

/-- If the support is the torus, then `U_{n+1}` is critical. -/
theorem _root_.CoreLean.RetainedUnit.StepData.critical_of_univ {S : SeqDom} {W : Set (Site (SequenceAverages.N0 S))} (hW : W = Set.univ) (D : StepData hG S aV0 aV1 B₃ εBF W) :
    CriticalField S hG D.U := by
  subst hW
  exact D.critical

/-- On a support which is the torus, a minimal configuration of the torus is a minimal configuration on the support. -/
theorem supportedMinimalField_of_univ {T : SeqDom} {W : Set (Site (SequenceAverages.N0 T))} (hW : W = Set.univ) {a : ℝ}
    {V : LBond T → (Matrix (Fin N) (Fin N) ℂ)ˣ} {U : Config N (SequenceAverages.N0 T)} (hU : RetainedVariational.MinimalField T hG a V U) :
    SupportedMinimalField T hG W a V (restrictSupport T W U) := by
  subst hW
  exact (supportedMinimalField_restrictSupport_univ_iff T hG (StepData.nonneg_of_regular hU.2.1) _ _).2 hU

/-- On a support which is the torus, the action of the support is the action, for configurations with values in `G`. -/
theorem actionOn_of_univ {T : SeqDom} {W : Set (Site (SequenceAverages.N0 T))} (hW : W = Set.univ) {U : Config N (SequenceAverages.N0 T)}
    (hU : LatticeKappa.IsGField G U) : actionOn T W U = action U := by
  subst hW
  exact (congrArg Complex.ofReal (supportAction_univ T U)).trans
    (Complex.ext (Complex.ofReal_re _) ((Complex.ofReal_im _).trans (action_im_zero_of_real T G hU).symm))

/-- The geometry of a step with other data. -/
abbrev _root_.CoreLean.RetainedUnit.StepGeometry.withD (𝒢 : StepGeometry hG R₀ P₀ ν κ mm aV0 aV1 B₃ εBF cloc k n mM)
    (D : StepData hG 𝒢.S aV0 aV1 B₃ εBF 𝒢.W) (h : B₃ * D.ε₁ ≤ cloc) : StepGeometry hG R₀ P₀ ν κ mm aV0 aV1 B₃ εBF cloc k n mM :=
  { 𝒢 with D := D, small := h }

/-- **The integrals of two steps agree** if the settings differ by the data only, the cut-offs are those of one function, and
the exponents of the densities correspond under an isometry, for one minimal configuration at each side. -/
theorem FluctStep.integral_iso {𝔫 : FluctNums} {𝒢 : StepGeometry hG R₀ P₀ ν κ mm aV0 aV1 B₃ εBF cloc k n mM}
    {𝒞 : StepCouplings ρ 𝒢 α₀ α₁ E₀} (X : FluctStep 𝔫 𝒢 𝒞) (𝒱 : LAPots 𝔫 hG R₀ P₀ ν κ mm aV0 aV1 B₃ εBF cloc k n mM ρ α₀ α₁ E₀)
    {D' : StepData hG 𝒢.S aV0 aV1 B₃ εBF 𝒢.W} {h' : B₃ * D'.ε₁ ≤ cloc} {𝒞' : StepCouplings ρ (𝒢.withD D' h') α₀ α₁ E₀}
    (X' : FluctStep 𝔫 (𝒢.withD D' h') 𝒞') (hg : 𝒞'.g = 𝒞.g) {χ₀ : ℝ → ℝ} (hχ : ∀ b, X.cut.χ b = χ₀) (hχ' : ∀ b, X'.cut.χ b = χ₀)
    (P : SignedPerm) {t : Site (SequenceAverages.N0 𝒢.S)} (ht : 𝒢.S.ef t ∈ 𝒢.S.TL (n + 1))
    (hΩ : ∀ i z, z ∈ 𝒢.S.Ω i ↔ P.applyT z + 𝒢.S.ef t ∈ 𝒢.S.Ω i)
    (hbs : ∀ b, P.bondImg (SignedPerm.levelTrans 𝒢.S n t) b ∈ 𝒢.bs ↔ b ∈ 𝒢.bs) (hV : ∀ μ x, 𝒢.D.Vn n μ x ∈ G.carrier)
    (hE : ∀ σ σ' : CoordSetting G (r0 (hS 𝒢.S) 𝔫.rM) (hS 𝒢.S) 𝒢.S.mT 𝒢.S.k n,
      σ.Vref = 𝒢.D.Vn n → (∀ c, c ∈ σ.cset ↔ c ∈ cO 𝒢.S n) → (∀ b, b ∈ σ.bset ↔ b ∈ bO 𝒢.S n) → σ.IsReal →
      σ'.Vref = D'.Vn n → (∀ c, c ∈ σ'.cset ↔ c ∈ cO 𝒢.S n) → (∀ b, b ∈ σ'.bset ↔ b ∈ bO 𝒢.S n) → σ'.IsReal →
      ∀ A, 𝒢.IsRealField 𝒞.g 𝔫.εf A →
        ∃ Un Un', SupportedMinimalField (oldSeq 𝒢.S n) hG 𝒢.W aV0 (movedData 𝒢.S n 𝒢.D.U (Bprime σ ((𝒞.g : ℂ) • A)))
            (restrictSupport (oldSeq 𝒢.S n) 𝒢.W Un) ∧
          SupportedMinimalField (oldSeq 𝒢.S n) hG 𝒢.W aV0 (movedData 𝒢.S n D'.U (Bprime σ' ((𝒞.g : ℂ) •
            RetainedUnit.isoForm P (SignedPerm.levelTrans 𝒢.S n t) (𝒢.D.Vn n) A))) (restrictSupport (oldSeq 𝒢.S n) 𝒢.W Un') ∧
          (𝒢.withD D' h').dExp 𝒞' σ' (RetainedUnit.isoForm P (SignedPerm.levelTrans 𝒢.S n t) (𝒢.D.Vn n) A) Un' = 𝒢.dExp 𝒞 σ A Un) :
    (X'.gauss : ℂ) * X'.integral 𝒱 = (X.gauss : ℂ) * X.integral 𝒱 := by
  have hn : n < 𝒢.S.k := 𝒢.step.lt_k
  rw [X.gauss_mul_integral, X'.gauss_mul_integral]
  obtain ⟨T, hT⟩ := isoCoord (mw := 𝔫.mw) (hmw := X.hmw) (hC := X.hC) hG P t (𝒢.D.Vn n) hn ht hΩ X.bs_sub hbs hV
  refine (T.measurePreserving.integral_comp T.toHomeomorph.measurableEmbedding (X'.dens 𝒱)).symm.trans ?_
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  show X'.dens 𝒱 (T x) = X.dens 𝒱 x
  have hf : X'.field (T x) = RetainedUnit.isoForm P (SignedPerm.levelTrans 𝒢.S n t) (𝒢.D.Vn n) (X.field x) := hT x
  have hnb : ∀ b, ‖X'.field (T x) (P.bondImg (SignedPerm.levelTrans 𝒢.S n t) b).1 (P.bondImg (SignedPerm.levelTrans 𝒢.S n t) b).2‖ =
      ‖X.field x b.1 b.2‖ := fun b => by
    rw [hf, P.isoForm_at_bondImg]
    split_ifs
    · rw [norm_neg, GaugeGroup.opNorm_Ad (G.carrier.inv_mem (hV _ _))]
    · rfl
  -- the cut-offs
  have hcut : X'.cutP (T x) = X.cutP x := by
    unfold FluctStep.cutP
    symm
    refine Finset.prod_equiv (P.bondEquiv (SignedPerm.levelTrans 𝒢.S n t)) (fun b => ?_) fun b _ => ?_
    · rw [Finset.mem_filter, Finset.mem_filter]
      exact and_congr (iff_of_true (Finset.mem_univ _) (Finset.mem_univ _)) (hbs b).symm
    · rw [hχ, hχ', hg]
      exact congrArg (fun r => χ₀ (𝒞.g * r)) (hnb b).symm
  by_cases hx : ∀ b ∈ 𝒢.bs, 𝒞.g * ‖X.field x b.1 b.2‖ < 𝔫.εf
  · have hA := X.field_real x hx
    have hx' : ∀ b ∈ 𝒢.bs, 𝒞'.g * ‖X'.field (T x) b.1 b.2‖ < 𝔫.εf := fun b hb => by
      obtain ⟨b₀, hb₀⟩ := (P.bondEquiv (SignedPerm.levelTrans 𝒢.S n t)).surjective b
      replace hb₀ : P.bondImg (SignedPerm.levelTrans 𝒢.S n t) b₀ = b := hb₀
      rw [← hb₀, hnb, hg]
      exact hx b₀ ((hbs b₀).1 (hb₀ ▸ hb))
    have hA' := X'.field_real (T x) hx'
    obtain ⟨σ, s1, s2, s3, s4, hd⟩ := X.dens_eq 𝒱
    obtain ⟨σ', s1', s2', s3', s4', hd'⟩ := X'.dens_eq 𝒱
    obtain ⟨Un, Un', hU, hU', hEq⟩ := hE σ σ' s1 s2 s3 s4 s1' s2' s3' s4' _ hA
    rw [hd x hA Un hU, hd' (T x) hA' Un' (by rw [hf, hg]; exact hU'), hcut, hf, hEq]
  · -- a cut-off vanishes at both sides
    push Not at hx
    obtain ⟨b, hb, hb'⟩ := hx
    have h0 : X.cutP x = 0 := Finset.prod_eq_zero (Finset.mem_filter.2 ⟨Finset.mem_univ b, hb⟩) (X.cut.zero b _ hb')
    unfold FluctStep.dens
    rw [hcut, h0, Complex.ofReal_zero, zero_mul, zero_mul]

end Density

end WalkFamilies

end CoreLean

end

end
