module

public import CoreLean.WilsonLoop.Core.TopVertexSymbols
public import CoreLean.WilsonLoop.Core.VertexCalculus
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Normed.Operator.ExtendSingle
public import CoreLean.WilsonLoop.ForMathlib.RepresentationTheory.BlochFibreNorm

/-!
# The fibres of the vertices from the norms of the derivatives of a family

Supplement `S-prop:top-level`(c), "The analytic term": the kernels of the vertices of a family of
operators whose first two derivatives at the zero field are bounded, as operators on `ℓ²` against
the supremum of the fields, are bounded at every momentum.  A vertex at a plane wave shifts the
characters, and on the fields of one character the norm of the supremum and the norm per cell are
comparable (`ForMathlib/RepresentationTheory/BlochFibreNorm.lean`), so that the fibres are bounded
with constants which do not depend on the torus.

## Main statements

* `WilsonLoop.norm_toWithInner_complexVertex_le`, `norm_toWithInner_complexVertex₂_le`: the vertices
  at complex fields of modulus at most `1` are bounded in the extended inner products.
* `WilsonLoop.hasTopFibreVertexBoundsAlong_of_norm_fderiv_le`: **the bounds `S-eq:top-vertices` for
  a covariant family with bounded derivatives**, without the weight.

## References

* Supplement `S-prop:top-level`(c), `S-eq:top-vertices`, `S-lem:top-taylor`(ii).
-/

@[expose] public section

open AddAction Filter Representation

noncomputable section

namespace CoreLean.WilsonLoop

section Vertex

variable {β E V W V₁ W₁ : Type*} [Fintype β] [DecidableEq β] [NormedAddCommGroup E]
  [NormedSpace ℝ E] [NormedAddCommGroup V] [InnerProductSpace ℝ V] [NormedAddCommGroup W]
  [InnerProductSpace ℝ W] [AddCommGroup V₁] [Module ℂ V₁] [AddCommGroup W₁] [Module ℂ W₁]
  (e : RealForm V V₁) (e' : RealForm W W₁) {A : (β → E) → V →L[ℝ] W} {C : ℝ}

/-- The map `T ↦ T̃ x` into the extended inner product space. -/
private def evalExtend (x : V₁) : (V →L[ℝ] W) →ₗ[ℝ] e'.WithInner :=
  ((e'.toWithInner.toLinearMap ∘ₗ LinearMap.applyₗ x).restrictScalars ℝ) ∘ₗ
    e.extendHom e' ∘ₗ ContinuousLinearMap.coeLM ℝ

private theorem norm_evalExtend_le (x : V₁) (T : V →L[ℝ] W) :
    ‖evalExtend e e' x T‖ ≤ ‖e.toWithInner x‖ * ‖T‖ :=
  (RealForm.norm_toWithInner_extendHom_le e e' (norm_nonneg T) T.le_opNorm x).trans_eq
    (mul_comm _ _)

/-- **The vertex of first order is bounded in `ℓ²`** by the bound of the derivative, at the complex
fields `w ⊗ X` with `|w| ≤ 1`. -/
theorem norm_toWithInner_complexVertex_le (hC : 0 ≤ C) (hA : ∀ B, ‖fderiv ℝ A 0 B‖ ≤ C * ‖B‖)
    (X : E) {w : β → ℂ} (hw : ∀ b, ‖w b‖ ≤ 1) (x : V₁) :
    ‖e'.toWithInner (complexVertex e e' A X w x)‖ ≤ 2 * C * ‖X‖ * ‖e.toWithInner x‖ := by
  have h : e'.toWithInner (complexVertex e e' A X w x) =
      (evalExtend e e' x ∘ₗ (fderiv ℝ A 0 : (β → E) →ₗ[ℝ] V →L[ℝ] W)).extendSingle X w := by
    rw [complexVertex_apply, LinearMap.extendSingle_apply, LinearMap.sum_apply, map_sum]
    exact Finset.sum_congr rfl fun b _ ↦ by rw [LinearMap.smul_apply, map_smul]; rfl
  rw [h]
  refine (LinearMap.norm_extendSingle_le_mul (C := ‖e.toWithInner x‖ * C) (by positivity)
    (fun B ↦ ?_) X hw).trans_eq (by ring)
  refine (norm_evalExtend_le e e' x _).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (hA B) (norm_nonneg _)

/-- **The vertex of second order is bounded in `ℓ²`** by the bound of the second derivative, at the
complex fields `w ⊗ X`, `w' ⊗ X` with `|w|, |w'| ≤ 1`. -/
theorem norm_toWithInner_complexVertex₂_le (hC : 0 ≤ C)
    (hA : ∀ B B', ‖fderiv ℝ (fderiv ℝ A) 0 B B'‖ ≤ C * ‖B‖ * ‖B'‖)
    (X : E) {w w' : β → ℂ} (hw : ∀ b, ‖w b‖ ≤ 1) (hw' : ∀ b, ‖w' b‖ ≤ 1) (x : V₁) :
    ‖e'.toWithInner (complexVertex₂ e e' A X w w' x)‖ ≤
      4 * C * ‖X‖ ^ 2 * ‖e.toWithInner x‖ := by
  have h : e'.toWithInner (complexVertex₂ e e' A X w w' x) =
      LinearMap.extendSingle₂
        ((fderiv ℝ (fderiv ℝ A) 0).toLinearMap₁₂.compr₂ (evalExtend e e' x)) X w w' := by
    rw [complexVertex₂_apply, LinearMap.extendSingle₂, LinearMap.sum_apply, map_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [LinearMap.sum_apply, map_sum]
    exact Finset.sum_congr rfl fun b' _ ↦ by rw [LinearMap.smul_apply, map_smul]; rfl
  rw [h]
  refine (LinearMap.norm_extendSingle₂_le_mul (C := ‖e.toWithInner x‖ * C) (by positivity)
    (fun B B' ↦ ?_) X hw hw').trans_eq (by ring)
  refine (norm_evalExtend_le e e' x _).trans ?_
  rw [mul_assoc, mul_assoc, ← mul_assoc C]
  exact mul_le_mul_of_nonneg_left (hA B B') (norm_nonneg _)

end Vertex

/-! ### The bounds of the vertices at plane waves -/

/-- The values of a plane wave of a unit amplitude are at most `1`. -/
theorem norm_planeWaveField_single_le {K : ℕ} [NeZero K] (q : Site K) (ν : Fin 4)
    (b : Fin 4 × Site K) : ‖planeWaveField q (Pi.single ν 1) b‖ ≤ 1 := by
  rw [planeWaveField, norm_mul, AddChar.norm_apply, mul_one, Pi.single_apply]
  split_ifs <;> simp

/-- The values of the conjugate of a plane wave of a unit amplitude are at most `1`. -/
theorem norm_star_planeWaveField_single_le {K : ℕ} [NeZero K] (q : Site K) (ν : Fin 4)
    (b : Fin 4 × Site K) : ‖star (planeWaveField q (Pi.single ν 1)) b‖ ≤ 1 := by
  rw [Pi.star_apply, norm_star]
  exact norm_planeWaveField_single_le q ν b

attribute [local instance] AddAction.prodSnd

/-- **The bounds `S-eq:top-vertices` for a covariant family with bounded derivatives** (Supplement
`S-prop:top-level`(c), "The analytic term"): if the families `A a q` of operators on `ℓ²` are
covariant under the translations near the zero field, and `‖DA(0)[B]‖ ≤ C₁ ‖B‖_∞`,
`‖D²A(0)[B, B']‖ ≤ C₂ ‖B‖_∞ ‖B'‖_∞` with constants which do not depend on the torus nor on the
label, then the fibres of the vertices are bounded without the weight.  The constant involves the
number of the points of a cell and the comparison `a`, `b` of the norms of the values. -/
theorem hasTopFibreVertexBoundsAlong_of_norm_fderiv_le {D E F V' α : Type*} [Fintype D]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [NormedAddCommGroup V'] [NormedSpace ℂ V'] [FiniteDimensional ℂ V'] (e : RealForm F V')
    {l : Filter α} {K : α → ℕ} [∀ i, NeZero (K i)] {Y : α → Type*} [∀ i, Fintype (Y i)]
    [∀ i, AddAction (Site (K i)) (Y i)]
    (c : ∀ i, FundamentalChart (Site (K i)) D (Y i))
    {ρ : ∀ i, Representation ℝ (Multiplicative (Site (K i))) (PiLp 2 fun _ : Y i ↦ F)}
    (hρ : ∀ i, (RealForm.piLp (fun _ : Y i ↦ e) 2).IsComplexification (ρ i)
      (translation ℂ V' (Site (K i)) (Y i)))
    {A : ∀ i, Site (K i) → (Fin 4 × Site (K i) → E) →
      (PiLp 2 fun _ : Y i ↦ F) →L[ℝ] PiLp 2 fun _ : Y i ↦ F}
    (hA : ∀ i q, (translation ℝ E (Site (K i)) (Fin 4 × Site (K i))).IsCovariantNear
      (ρ i) (ρ i) (A i q) 0)
    {a b C₁ C₂ : ℝ} (ha₀ : 0 ≤ a) (hb₀ : 0 ≤ b) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (ha : ∀ v, ‖e.toWithInner v‖ ≤ a * ‖v‖) (hb : ∀ v, ‖v‖ ≤ b * ‖e.toWithInner v‖)
    (h₁ : ∀ i q B, ‖fderiv ℝ (A i q) 0 B‖ ≤ C₁ * ‖B‖)
    (h₂ : ∀ i q B B', ‖fderiv ℝ (fderiv ℝ (A i q)) 0 B B'‖ ≤ C₂ * ‖B‖ * ‖B'‖) :
    HasTopFibreVertexBoundsAlong l c (fun i ↦ RealForm.piLp (fun _ : Y i ↦ e) 2) A
      (b * √(Fintype.card D) * a * (2 * C₁ + 4 * C₂)) := by
  have hk : 0 ≤ b * √(Fintype.card D) * a := by positivity
  have key {i : α} {q' : Site (K i)} {ψ : AddChar (Site (K i)) ℂ} {C r : ℝ} (hC : 0 ≤ C)
      (hr : C ≤ (2 * C₁ + 4 * C₂) * r) {M : (Y i → V') →ₗ[ℂ] (Y i → V')}
      (hM : ∀ x, ‖(RealForm.piLp (fun _ : Y i ↦ e) 2).toWithInner (M x)‖ ≤
        C * ‖(RealForm.piLp (fun _ : Y i ↦ e) 2).toWithInner x‖)
      (hψ : (translation ℂ V' (Site (K i)) (Y i)).IsTwistedIntertwiningMap
        (translation ℂ V' (Site (K i)) (Y i)) ψ M) :
      ‖LinearMap.toContinuousLinearMap (blochFibre (c i) (c i) (planeWave q') M)‖ ≤
        b * √(Fintype.card D) * a * (2 * C₁ + 4 * C₂) * r := by
    refine (e.norm_toContinuousLinearMap_blochFibre_le_of_toWithInner (c i) e (c i) ha₀ hb₀ hC ha hb
      hM (hψ.mapsTo_isotypic _)).trans ?_
    calc b * C * √(Fintype.card D) * a = b * √(Fintype.card D) * a * C := by ring
      _ ≤ b * √(Fintype.card D) * a * ((2 * C₁ + 4 * C₂) * r) := by gcongr
      _ = _ := by ring
  refine ⟨fun ν X ↦ .of_forall fun i q _ q' _ ↦ ?_, fun μ X ↦ .of_forall fun i q _ q' _ ↦ ?_,
    fun μ ν X ↦ .of_forall fun i q _ q' _ ↦ ?_⟩
  · exact key (by positivity) (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg X))
      (norm_toWithInner_complexVertex_le _ _ hC₁ (h₁ i q) X (norm_planeWaveField_single_le q ν))
      (isTwistedIntertwiningMap_complexVertex (hρ i) (hρ i) (hA i q) X
        (planeWaveField_mem_isotypic q _))
  · exact key (by positivity) (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg X))
      (norm_toWithInner_complexVertex_le _ _ hC₁ (h₁ i q) X
        (norm_star_planeWaveField_single_le q μ))
      (isTwistedIntertwiningMap_complexVertex (hρ i) (hρ i) (hA i q) X
        (star_planeWaveField_mem_isotypic q _))
  · have hw := one_le_topVertexWeight (torusMomentum q') (torusMomentum q)
    refine (key (r := ‖X‖ ^ 2) (by positivity)
      (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _))
      (norm_toWithInner_complexVertex₂_le _ _ hC₂ (h₂ i q) X
        (norm_star_planeWaveField_single_le q μ) (norm_planeWaveField_single_le q ν))
      (isTwistedIntertwiningMap_complexVertex₂ (hρ i) (hρ i) (hA i q) X
        (star_planeWaveField_mem_isotypic q _) (planeWaveField_mem_isotypic q _))).trans ?_
    exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by positivity) hw) (sq_nonneg _)

end CoreLean.WilsonLoop
