module

public import CoreLean.WilsonLoop.Core.FibreSymbolCoercive
public import CoreLean.WilsonLoop.Core.OneLoopVertexFamily
public import CoreLean.WilsonLoop.Core.TorusSymbolBounds
public import CoreLean.WilsonLoop.Core.VertexFamilyIntegrand
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Calculus.FDeriv.RingInverse
public import CoreLean.WilsonLoop.ForMathlib.Analysis.InnerProductSpace.Compression

/-!
# One-loop bounds of the inverse of a coercive vertex family

Let `A(B)` be a vertex family with one-loop bounds of the degree `0` at `B = 0`.  If the operators
`A(0)` are coercive on the tori with a constant `γ`, then so is the symbol of `A(0)` at every
momentum `p ≢ 0`, by continuity.  Its inverse has norm at most `γ⁻¹`, and the derivative of the
inverse is `-s⁻¹ s' s⁻¹`.  So the family of the inverses has one-loop bounds with a constant which
depends on `γ` and on the constant of `A` only (Supplement `S-prop:current-terms`(d),
`S-lem:coercive-step`).

## Main statements

* `IsSingularFactor.ringInverse_of_coercive`: the inverse of a family of operators of a
  Hilbert space.
* `IsVertexFamilyAlong.symbol_ringInverse_zero_of_coercive`: the symbol of the inverse at `0` of a
  coercive vertex family, and its bounds.
* `IsOneLoopVertexFamily.ringInverse_of_coercive`: the inverse of a coercive vertex family.

## References

* Supplement `S-lem:coercive-step`, `S-prop:current-terms`(d), `S-sec:symbols` ("Symbols").
-/

@[expose] public section

open Filter Representation AddAction
open scoped InnerProductSpace

noncomputable section

namespace CoreLean.WilsonLoop

open scoped LinearMap.ModuleTopology

attribute [local instance] AddAction.prodSnd

/-- The constant of the bounds of the inverse of a symbol which is bounded by `M` and coercive with
the constant `γ`. -/
def coerciveInverseConst (γ M : ℝ) : ℝ := γ⁻¹ + γ⁻¹ ^ 2 * M

/-- The constant of the family of the inverses of a family with the constant `M` which is coercive
at `0` with the constant `γ`: that of the vertices of an inverse
(`IsOneLoopVertexFamily.ringInverse`), for the bound `coerciveInverseConst γ M` at `0`. -/
def coerciveInverseJetConst (γ M : ℝ) : ℝ :=
  coerciveInverseConst γ M + 4 * coerciveInverseConst γ M ^ 2 * M +
    16 * coerciveInverseConst γ M ^ 3 * M ^ 2

/-- **The inverse of a coercive symbol** which is a regular factor is a regular factor. -/
theorem IsSingularFactor.ringInverse_of_coercive {ι H : Type*} [Fintype ι]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {s : EuclideanSpace ℝ ι → H →L[ℂ] H} {M γ : ℝ} (h : IsSingularFactor 0 M s) (hγ : 0 < γ)
    (hc : ∀ q, 0 < momentumDist q → ∀ v, γ * ‖v‖ ^ 2 ≤ RCLike.re ⟪v, s q v⟫_ℂ) :
    IsSingularFactor 0 (coerciveInverseConst γ M) fun q ↦ Ring.inverse (s q) := by
  rw [coerciveInverseConst]
  have hu (q) (hq : 0 < momentumDist q) :=
    ContinuousLinearMap.isUnit_of_forall_mul_sq_le_re_inner hγ (hc q hq)
  refine ⟨fun ℓ hℓ q ↦ by beta_reduce; rw [h.periodic ℓ hℓ q],
    fun q hq ↦ (h.differentiableAt q hq).inverse (hu q hq), fun q hq ↦ ?_, fun q hq ↦ ?_⟩
  · have hM : 0 ≤ M := by
      have := (norm_nonneg _).trans (h.norm_le q hq)
      rwa [neg_zero, Real.rpow_zero, mul_one] at this
    rw [neg_zero, Real.rpow_zero, mul_one]
    refine (ContinuousLinearMap.norm_ringInverse_le_of_forall_mul_sq_le_re_inner hγ
      (hc q hq)).trans (le_add_of_nonneg_right (by positivity))
  · have hn := ContinuousLinearMap.norm_ringInverse_le_of_forall_mul_sq_le_re_inner hγ (hc q hq)
    refine (norm_fderiv_ringInverse_le (h.differentiableAt q hq) (hu q hq)).trans ((mul_le_mul
      (pow_le_pow_left₀ (norm_nonneg _) hn 2) (h.norm_fderiv_le q hq) (norm_nonneg _)
        (by positivity)).trans ?_)
    have h0 : 0 ≤ (momentumDist q)⁻¹ := inv_nonneg.2 hq.le
    rw [neg_zero, Real.rpow_zero, mul_one, mul_one, ← mul_assoc]
    gcongr
    exact le_add_of_nonneg_left (inv_nonneg.2 hγ.le)

namespace IsOneLoopVertexFamily

variable {D E E₀ V₀ : Type*} [Fintype D]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup E₀] [InnerProductSpace ℝ E₀] [FiniteDimensional ℝ E₀]
  [AddCommGroup V₀] [Module ℂ V₀] {α : Type*} {K : α → ℕ} [∀ a, NeZero (K a)]
  {Y : α → Type*} [∀ a, Fintype (Y a)] [∀ a, AddAction (Site (K a)) (Y a)] {l : Filter α}
  {c : ∀ a, FundamentalChart (Site (K a)) D (Y a)} {e₀ : RealForm E₀ V₀}
  {ρ : ∀ a, Representation ℝ (Multiplicative (Site (K a))) (PiLp 2 fun _ : Y a ↦ E₀)}
  {A : ∀ a, Site (K a) → (Fin 4 × Site (K a) → E) →
    PiLp 2 (fun _ : Y a ↦ E₀) →L[ℝ] PiLp 2 fun _ : Y a ↦ E₀} {κ M γ : ℝ}

omit [FiniteDimensional ℝ E] in
/-- **The symbol at `0` of a coercive family is coercive** (Supplement `S-lem:coercive-step`) at
the momenta `p ≢ 0`, with the same constant. -/
theorem _root_.CoreLean.WilsonLoop.IsVertexFamilyAlong.mul_sq_le_re_inner_cellL [l.NeBot]
    (hK : Tendsto K l atTop) {s : VertexSymbols E D V₀ D V₀}
    (hA : IsVertexFamilyAlong l c c (fun a ↦ RealForm.piLp (fun _ : Y a ↦ e₀) 2)
      (fun a ↦ RealForm.piLp (fun _ : Y a ↦ e₀) 2) ρ ρ A s)
    (hc : ∀ᶠ a in l, ∀ q f, γ * ‖f‖ ^ 2 ≤ ⟪f, A a q 0 f⟫_ℝ) {p : EuclideanSpace ℝ (Fin 4)}
    (hp : 0 < momentumDist p) (v : PiLp 2 fun _ : D ↦ e₀.WithInner) :
    γ * ‖v‖ ^ 2 ≤ RCLike.re ⟪v, e₀.cellL e₀ (s.f₀ p) v⟫_ℂ := by
  have := e₀.finiteDimensional_complex
  let C : Set (Module.End ℂ (D → V₀)) :=
    {T | ∀ v, γ * ‖v‖ ^ 2 ≤ RCLike.re ⟪v, e₀.cellL e₀ T v⟫_ℂ}
  have hC : IsClosed C := by
    simp only [C, Set.ofPred_forall]
    refine isClosed_iInter fun v ↦ isClosed_le continuous_const ?_
    have h1 : Continuous fun T : Module.End ℂ (D → V₀) ↦ e₀.cellL e₀ T v :=
      ((ContinuousLinearMap.apply ℂ _ v).toLinearMap ∘ₗ
        (e₀.cellL e₀).toLinearMap).continuous_of_finiteDimensional
    exact RCLike.continuous_re.comp (continuous_const.inner h1)
  refine IsTorusSymbolAlong.mapsTo_torusSymbolRegularSet_of_zsmul_ne_zero hA.symbol_zero hK
    one_ne_zero hC ?_
    (x := (p, p)) ⟨hp, by simpa using hp⟩ v
  filter_upwards [hA.isCovariantNear, hc] with a ha hca q _ q' _ v
  have hT := hA.isComplexification_left a |>.isIntertwiningMap_extend
    (ha q).isIntertwiningMap_apply_zero
  obtain ⟨v, rfl⟩ := (e₀.cellEquiv D).surjective v
  have h := mul_re_sesqExtend_le_re_sesqExtend_blochFibre_extend (c a) e₀ hT (hca q)
    (planeWave q') v
  rw [← RealForm.inner_cellEquiv, ← RealForm.inner_cellEquiv] at h
  rw [RealForm.cellL_apply, LinearEquiv.symm_apply_apply, RealForm.extendHom_self]
  rw [norm_sq_eq_re_inner (𝕜 := ℂ)]
  exact h

omit [FiniteDimensional ℝ E] in
/-- **The inverse at `0` of a coercive family has a bounded symbol** (Supplement
`S-lem:coercive-step`), the inverse of the symbol of the family. -/
theorem _root_.CoreLean.WilsonLoop.IsVertexFamilyAlong.symbol_ringInverse_zero_of_coercive
    [l.NeBot] (hK : Tendsto K l atTop) {s : VertexSymbols E D V₀ D V₀}
    (hA : IsVertexFamilyAlong l c c (fun a ↦ RealForm.piLp (fun _ : Y a ↦ e₀) 2)
      (fun a ↦ RealForm.piLp (fun _ : Y a ↦ e₀) 2) ρ ρ A s)
    (hs : IsSingularFactor 0 M fun q ↦ e₀.cellL e₀ (s.f₀ q)) (hγ : 0 < γ)
    (hc : ∀ᶠ a in l, ∀ q f, γ * ‖f‖ ^ 2 ≤ ⟪f, A a q 0 f⟫_ℝ) :
    IsTorusSymbolAlong l K {0} (fun a q' q ↦ blochFibre (c a) (c a) (planeWave q')
        ((RealForm.piLp (fun _ : Y a ↦ e₀) 2).extend (Ring.inverse (A a q 0)).toLinearMap))
          (fun p' _ ↦ Ring.inverse (s.f₀ p')) ∧
      IsSingularFactor 0 (coerciveInverseConst γ M)
        fun q ↦ e₀.cellL e₀ (Ring.inverse (s.f₀ q)) := by
  have := e₀.finiteDimensional_complex
  have hl (p) (hp : 0 < momentumDist p) := hA.mul_sq_le_re_inner_cellL hK hc hp
  refine ⟨hA.isTorusSymbolAlong_blochFibre_extend_ringInverse_zero (hc.mono fun a ha q ↦
    ContinuousLinearMap.isUnit_of_forall_mul_sq_le_re_inner hγ (ha q)) fun p hp ↦
      e₀.isUnit_cellL_iff.1 (ContinuousLinearMap.isUnit_of_forall_mul_sq_le_re_inner hγ
        (hl p hp)), ?_⟩
  simp only [RealForm.cellL_ringInverse]
  exact hs.ringInverse_of_coercive hγ fun p hp ↦ hl p hp

/-- **The bounds of the inverse of a coercive family** (Supplement `S-prop:current-terms`(d),
`S-lem:coercive-step`): every insertion costs what it costs in the family. -/
theorem ringInverse_of_coercive [l.NeBot] (hK : Tendsto K l atTop)
    (hA : IsOneLoopVertexFamily l c c e₀ e₀ ρ ρ A 0 κ M) (hγ : 0 < γ)
    (hc : ∀ᶠ a in l, ∀ q f, γ * ‖f‖ ^ 2 ≤ ⟪f, A a q 0 f⟫_ℝ) :
    IsOneLoopVertexFamily l c c e₀ e₀ ρ ρ (fun a q b ↦ Ring.inverse (A a q b)) 0 κ
      (coerciveInverseJetConst γ M) := by
  have ⟨s, hs, hsb⟩ := hA
  obtain ⟨h₀, h₁⟩ := hs.symbol_ringInverse_zero_of_coercive hK hsb.zero_order hγ hc
  have h := hA.ringInverse (hc.mono fun a ha q ↦
    ContinuousLinearMap.isUnit_of_forall_mul_sq_le_re_inner hγ (ha q)) h₀ h₁ le_rfl le_rfl
  rwa [zero_add, zero_add] at h

end IsOneLoopVertexFamily

end CoreLean.WilsonLoop
