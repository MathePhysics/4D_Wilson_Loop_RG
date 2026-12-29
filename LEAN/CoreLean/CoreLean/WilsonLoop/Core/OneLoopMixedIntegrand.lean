module

public import CoreLean.WilsonLoop.Core.OneLoopMixedJet
public import CoreLean.WilsonLoop.Core.OneLoopCoerciveIntegrand
public import CoreLean.WilsonLoop.Core.OneLoopFibreShift
public import CoreLean.WilsonLoop.ForMathlib.Analysis.CStarAlgebra.Matrix.HilbertSchmidt

/-!
# The one-loop integrand of a mixed second derivative

For a family `F(x, y)` of operators of two fields, the mixed derivative of `log det F` at `0`, in
`y` along the conjugate plane wave and in `x` along the plane wave of `q`, is the sum over the
fibres `χ` of `tr_χ(F⁻¹ ∂_y ∂ₓ F) - tr_χ(F⁻¹ ∂_y F F⁻¹ ∂ₓ F)`.  This is the integrand of the vertex
of the current term (Supplement `S-eq:theta-trace`: `x` is the background, `y` the current).  If `F`
has a one-loop mixed jet and is coercive at `0`, the integrand is a sum of two one-loop symbols,
with the internal lines at `χ, χ + ψ_q` and at `χ - ψ_q, χ`.

## Main definitions

* `mixedFibreIntegrand σ e b F q χ`: the integrand, with `b` in the place of `F(0)⁻¹`.
* `OneLoopFibreSymbol.clmComp`: the image of a one-loop symbol under a continuous linear map.

## Main statements

* `OneLoopFibreSymbol.exists_sum`: finite sums of one-loop symbols.
* `mixedFibreIntegrand_apply_eq`: the integrand from a family of one field.
* `IsOneLoopMixedJet.exists_oneLoopFibreSymbol_mixedFibreIntegrand_of_coercive`.

## References

* Supplement `S-prop:current-terms`(d), `S-eq:theta-trace`, `S-lem:one-loop-lipschitz`.
-/

@[expose] public section

open Filter Representation AddAction Module Matrix

noncomputable section

namespace CoreLean.WilsonLoop

open scoped LinearMap.ModuleTopology InnerProductSpace Topology Matrix.Norms.L2Operator

/-! ### Images and sums of one-loop symbols -/

namespace OneLoopFibreSymbol

variable {α : Type*} {l : Filter α} {K : α → ℕ} [∀ a, NeZero (K a)] {d : ℕ}
  {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E']
  [NormedSpace ℝ E'] {D M : ℝ}

/-- The image of the summands under a continuous linear map `φ`, with the constant `‖φ‖ M`. -/
@[simps]
def clmComp (φ : E →L[ℝ] E') (u : OneLoopFibreSymbol l K d E D M) :
    OneLoopFibreSymbol l K d E' D (‖φ‖ * M) where
  fibre a q χ := φ (u.fibre a q χ)
  symbol p' p := φ (u.symbol p' p)
  isSymbol := u.isSymbol.map φ.continuous
  bound := u.bound.clm_comp φ

/-- **A finite sum of one-loop symbols** of the same degree, with the sum of the constants. -/
theorem exists_sum {κ : Type*} (s : Finset κ) {M : κ → ℝ}
    (u : ∀ i, OneLoopFibreSymbol l K d E D (M i)) :
    ∃ v : OneLoopFibreSymbol l K d E D (∑ i ∈ s, M i),
      ∀ a q χ, v.fibre a q χ = ∑ i ∈ s, (u i).fibre a q χ := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨⟨fun _ _ _ ↦ 0, 0, .const _ 0, .zero le_rfl⟩, fun _ _ _ ↦ rfl⟩
  | insert i s hi ih =>
    obtain ⟨v, hv⟩ := ih
    refine ⟨((u i).add v).mono (Finset.sum_insert hi).ge, fun a q χ ↦ ?_⟩
    simp only [mono_fibre, add_fibre, hv, Finset.sum_insert hi]

end OneLoopFibreSymbol

/-! ### The integrand -/

section Integrand

variable {K : ℕ} [NeZero K] {E V W : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [AddCommGroup W] [Module ℂ W]
  (σ : Representation ℂ (Multiplicative (Site K)) W) (e : RealForm V W)

/-- **The one-loop integrand of a mixed second derivative** (Supplement `S-eq:theta-trace`): the
matrix at the plane waves of `q` of
`(y, x) ↦ tr_χ(b ∂_y ∂ₓ F(0)) - tr_χ(b ∂_y F(0) b ∂ₓ F(0))`, for a family `F(x, y)` of operators of
two fields and `b` in the place of `F(0)⁻¹`. -/
def mixedFibreIntegrand (b : V →L[ℝ] V)
    (F : (Fin 4 × Site K → E) × (Fin 4 × Site K → E) → V →L[ℝ] V) (q : Site K)
    (χ : AddChar (Site K) ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  planeWaveForm ((fibreOneLoopForm σ e χ b (fderiv ℝ F 0) (fderiv ℝ (fderiv ℝ F) 0)).bilinearComp
    (ContinuousLinearMap.inr ℝ _ _) (ContinuousLinearMap.inl ℝ _ _)) q

/-- The entry `(μ, ν)` of a form at the plane waves reads its values at the components `μ`, `ν`. -/
private theorem planeWaveForm_apply_eq
    {Φ Ψ : (Fin 4 × Site K → E) →L[ℝ] (Fin 4 × Site K → E) →L[ℝ] ℂ}
    {μ ν μ' ν' : Fin 4} (h : ∀ (x y : Site K) (X : E),
      Φ (Pi.single (μ, x) X) (Pi.single (ν, y) X) = Ψ (Pi.single (μ', x) X) (Pi.single (ν', y) X))
    (q : Site K) : planeWaveForm Φ q μ ν = planeWaveForm Ψ q μ' ν' := by
  have key (Φ : (Fin 4 × Site K → E) →L[ℝ] (Fin 4 × Site K → E) →L[ℝ] ℂ) (μ ν : Fin 4) (X : E) :
      LinearMap.extendSingle₂ Φ.toLinearMap₁₂ X (star (planeWaveField q (Pi.single μ 1)))
        (planeWaveField q (Pi.single ν 1)) = ∑ x, ∑ y,
          (star (planeWaveField q (Pi.single μ 1)) (μ, x) *
            planeWaveField q (Pi.single ν 1) (ν, y)) •
              Φ (Pi.single (μ, x) X) (Pi.single (ν, y) X) := by
    rw [LinearMap.extendSingle₂, Fintype.sum_prod_type, Finset.sum_eq_single μ
      (fun k _ hk ↦ by simp [planeWaveField, hk]) (by simp)]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Fintype.sum_prod_type, Finset.sum_eq_single ν
      (fun k _ hk ↦ by simp [planeWaveField, hk]) (by simp)]
    rfl
  rw [planeWaveForm_apply, planeWaveForm_apply]
  simp only [key, h]
  simp [planeWaveField]

/-- **The integrand of a mixed derivative from a family of one field with the same mixed jet**
(`componentField`): its entry `(μ, ν)` is the entry `(0, 1)` of the integrand of that family. -/
theorem mixedFibreIntegrand_apply_eq {b : V →L[ℝ] V}
    {F : (Fin 4 × Site K → E) × (Fin 4 × Site K → E) → V →L[ℝ] V}
    {A : (Fin 4 × Site K → E) → V →L[ℝ] V} {μ ν : Fin 4} (hF : ContDiffAt ℝ 2 F 0)
    (hA : ContDiffAt ℝ 2 A 0)
    (h : MixedJetEq (fun p ↦ F (componentField E _ 1 ν p.1, componentField E _ 0 μ p.2))
      fun p ↦ A (componentField E _ 1 1 p.1 + componentField E _ 0 0 p.2)) (q : Site K)
    (χ : AddChar (Site K) ℂ) :
    mixedFibreIntegrand σ e b F q χ μ ν = blochFibreIntegrand σ e b A q χ 0 1 := by
  set J := (componentField E (Site K) 1 ν).prodMap (componentField E (Site K) 0 μ)
  set I := (componentField E (Site K) 1 1).coprod (componentField E (Site K) 0 0)
  have hF' : ContDiffAt ℝ 2 F (J 0) := by rwa [map_zero]
  have hA' : ContDiffAt ℝ 2 A (I 0) := by rwa [map_zero]
  have h1 (u) : fderiv ℝ F 0 (J u) = fderiv ℝ A 0 (I u) := by
    have h₁ := ((hF'.differentiableAt two_ne_zero).hasFDerivAt.comp 0 J.hasFDerivAt).fderiv
    have h₂ := ((hA'.differentiableAt two_ne_zero).hasFDerivAt.comp 0 I.hasFDerivAt).fderiv
    rw [map_zero] at h₁ h₂
    exact (congr($h₁ u)).symm.trans ((congr($(h.fderiv_zero) u)).trans (congr($h₂ u)))
  have h2 (x y) : fderiv ℝ (fderiv ℝ F) 0 (J (x, 0)) (J (0, y)) =
      fderiv ℝ (fderiv ℝ A) 0 (I (x, 0)) (I (0, y)) := by
    have h₁ := J.fderiv_fderiv_comp_right_apply hF' (x, 0) (0, y)
    have h₂ := I.fderiv_fderiv_comp_right_apply hA' (x, 0) (0, y)
    rw [map_zero] at h₁ h₂
    exact h₁.symm.trans ((h.fderiv_fderiv_zero x y).trans h₂)
  have hsF := hF.isSymmSndFDerivAt (by simp)
  have hsA := hA.isSymmSndFDerivAt (by simp)
  rw [blochFibreIntegrand_eq_planeWaveForm, mixedFibreIntegrand]
  refine planeWaveForm_apply_eq (fun x y X ↦ ?_) q
  have hJ₁ : J (Pi.single (1, y) X, 0) = (Pi.single (ν, y) X, 0) := by
    simp [J, componentField_single]
  have hJ₂ : J (0, Pi.single (0, x) X) = (0, Pi.single (μ, x) X) := by
    simp [J, componentField_single]
  have hI₁ : I (Pi.single (1, y) X, 0) = Pi.single (1, y) X := by simp [I, componentField_single]
  have hI₂ : I (0, Pi.single (0, x) X) = Pi.single (0, x) X := by simp [I, componentField_single]
  have e₁ := h1 (Pi.single (1, y) X, 0)
  have e₂ := h1 (0, Pi.single (0, x) X)
  have e₃ := h2 (Pi.single (1, y) X) (Pi.single (0, x) X)
  rw [hJ₁, hI₁] at e₁
  rw [hJ₂, hI₂] at e₂
  rw [hJ₁, hJ₂, hI₁, hI₂, hsF.eq, hsA.eq] at e₃
  simp only [ContinuousLinearMap.bilinearComp_apply, ContinuousLinearMap.inr_apply,
    ContinuousLinearMap.inl_apply, fibreOneLoopForm_apply, e₁, e₂, e₃]

end Integrand

/-! ### The one-loop symbols -/

section Symbols

variable {D E E₀ V₀ : Type*} [Fintype D]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup E₀] [InnerProductSpace ℝ E₀] [FiniteDimensional ℝ E₀]
  [AddCommGroup V₀] [Module ℂ V₀] {α : Type*} {l : Filter α} {K : α → ℕ} [∀ a, NeZero (K a)]
  {Y : α → Type*} [∀ a, Fintype (Y a)] [∀ a, AddAction (Site (K a)) (Y a)]
  {c : ∀ a, FundamentalChart (Site (K a)) D (Y a)} {e₀ : RealForm E₀ V₀}
  {ρ : ∀ a, Representation ℝ (Multiplicative (Site (K a))) (PiLp 2 fun _ : Y a ↦ E₀)}

/-- The entry `(0, 1)` of a matrix, put at `(μ, ν)`. -/
private def entryL (μ ν : Fin 4) : Matrix (Fin 4) (Fin 4) ℂ →L[ℝ] Matrix (Fin 4) (Fin 4) ℂ :=
  LinearMap.mkContinuous
    { toFun X := Matrix.single μ ν (X 0 1)
      map_add' X Y := by simp [Matrix.single_add]
      map_smul' r X := by simp [Matrix.smul_single] } 1 fun X ↦ by
    refine (l2_opNorm_le_sqrt_sum_norm_apply_sq _).trans ?_
    rw [one_mul]
    refine le_trans (le_of_eq ?_) (norm_apply_le_l2_opNorm X 0 1)
    rw [Finset.sum_eq_single μ (fun i _ hi ↦ by simp [Ne.symm hi]) (by simp),
      Finset.sum_eq_single ν (fun j _ hj ↦ by simp [Ne.symm hj]) (by simp)]
    simp

private theorem norm_entryL_le (μ ν : Fin 4) : ‖entryL μ ν‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- **The integrand of the mixed derivative of a coercive family** (Supplement
`S-prop:current-terms`(d), `S-eq:theta-trace`): if `F(x, y)` has a one-loop mixed jet with the cost
`κ` of an insertion and is coercive at `0`, its integrand at the fibres off `ℤψ_q` is a sum of two
one-loop symbols of the degree `2κ`, one of them at the internal momentum `χ - ψ_q`. -/
theorem IsOneLoopMixedJet.exists_oneLoopFibreSymbol_mixedFibreIntegrand_of_coercive [l.NeBot]
    (hK : Tendsto K l atTop)
    {F : ∀ a, Site (K a) → (Fin 4 × Site (K a) → E) × (Fin 4 × Site (K a) → E) →
      PiLp 2 (fun _ : Y a ↦ E₀) →L[ℝ] PiLp 2 fun _ : Y a ↦ E₀} {κ M γ d : ℝ}
    (hF : IsOneLoopMixedJet l c c e₀ e₀ ρ ρ F 0 κ M)
    (hF2 : ∀ᶠ a in l, ∀ q, ContDiffAt ℝ 2 (F a q) 0) (hγ : 0 < γ)
    (hc : ∀ᶠ a in l, ∀ q f, γ * ‖f‖ ^ 2 ≤ ⟪f, F a q 0 f⟫_ℝ) (hd : 2 * κ ≤ d) :
    ∃ τ τ' : OneLoopFibreSymbol l K 4 (Matrix (Fin 4) (Fin 4) ℂ) d
        (16 * (64 * finrank ℂ (D → V₀) * (2 * coerciveInverseConst γ M * M +
          8 * coerciveInverseConst γ M ^ 2 * M ^ 2))),
      ∀ᶠ a in l, ∀ q : Site (K a), q ≠ 0 → ∀ χ ∉ AddSubgroup.zmultiples (planeWave q),
        mixedFibreIntegrand (translation ℂ V₀ (Site (K a)) (Y a))
            (RealForm.piLp (fun _ : Y a ↦ e₀) 2) (Ring.inverse (F a q 0)) (F a q) q χ =
          τ.fibre a q χ + τ'.fibre a q (χ - planeWave q) := by
  set C := 64 * finrank ℂ (D → V₀) * (2 * coerciveInverseConst γ M * M +
    8 * coerciveInverseConst γ M ^ 2 * M ^ 2)
  choose A hA hd' using hF
  have h0 (μ ν) : ∀ᶠ a in l, ∀ q, F a q 0 = A μ ν a q 0 := (hd' μ ν).mono fun a ha q ↦ by
    simpa [Prod.mk_zero_zero] using (ha q).apply_zero
  choose τ τ' hτ using fun μ ν ↦ (hA μ ν).exists_oneLoopFibreSymbol_blochFibreIntegrand_of_coercive
    hK hγ ((hc.and (h0 μ ν)).mono fun a ha q ↦ ha.2 q ▸ ha.1 q) hd
  have hC : 0 ≤ C := (τ 0 0).bound.nonneg
  have hs (u : ∀ _ _ : Fin 4, OneLoopFibreSymbol l K 4 (Matrix (Fin 4) (Fin 4) ℂ) d C) :
      ∃ v : OneLoopFibreSymbol l K 4 (Matrix (Fin 4) (Fin 4) ℂ) d (16 * C),
        ∀ a q χ μ ν, v.fibre a q χ μ ν = (u μ ν).fibre a q χ 0 1 := by
    obtain ⟨v, hv⟩ := OneLoopFibreSymbol.exists_sum Finset.univ
      fun i : Fin 4 × Fin 4 ↦ (u i.1 i.2).clmComp (entryL i.1 i.2)
    refine ⟨v.mono ?_, fun a q χ μ ν ↦ ?_⟩
    · refine (Finset.sum_le_sum fun i _ ↦
        mul_le_of_le_one_left hC (norm_entryL_le i.1 i.2)).trans ?_
      simp
    · rw [OneLoopFibreSymbol.mono_fibre, hv, Matrix.sum_apply, Finset.sum_eq_single (μ, ν)]
      · simp [entryL]
      · rintro ⟨i, j⟩ - hij
        simp only [OneLoopFibreSymbol.clmComp_fibre, entryL, LinearMap.mkContinuous_apply,
          LinearMap.coe_mk, AddHom.coe_mk]
        exact Matrix.single_apply_of_ne _ _ _ _ _ fun h ↦ hij (Prod.ext h.1 h.2)
      · simp
  obtain ⟨t, ht⟩ := hs τ
  obtain ⟨t', ht'⟩ := hs τ'
  refine ⟨t, t', ?_⟩
  have hA2 : ∀ᶠ a in l, ∀ μ ν q, ContDiffAt ℝ 2 (A μ ν a q) 0 := by
    simp only [eventually_all]
    exact fun μ ν ↦ (hA μ ν).elim fun _ h ↦ h.1.contDiffAt
  filter_upwards [hF2, hA2, eventually_all.2 fun μ ↦ eventually_all.2 (h0 μ),
    eventually_all.2 fun μ ↦ eventually_all.2 (hd' μ),
    eventually_all.2 fun μ ↦ eventually_all.2 (hτ μ)] with a hF2 hA2 h0 hd' hτ q hq χ hχ
  ext μ ν
  rw [mixedFibreIntegrand_apply_eq _ _ (hF2 q) (hA2 μ ν q) (hd' μ ν q), h0 μ ν q,
    hτ μ ν q hq χ hχ, Matrix.add_apply, Matrix.add_apply, ht, ht']

end Symbols

end CoreLean.WilsonLoop
