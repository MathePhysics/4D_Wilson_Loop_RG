module

public import CoreLean.WilsonLoop.ForMathlib.LinearAlgebra.Matrix.GeneralLinearGroup.ZariskiClosureUnitary
public import Mathlib.Analysis.Analytic.Constructions

/-!
# Representations of compact matrix groups extend to the Zariski closure

Let `H` be a closed subgroup of `GL_n(𝕜)`, `𝕜 = ℝ` or `ℂ`, of unitary matrices.  The matrix
coefficients of a continuous finite-dimensional representation `ρ` of `H` are the restrictions of
regular functions on `GL_n(𝕜)`, the polynomials in the entries of `g` and `g⁻¹`.  Hence `ρ`
extends to a homomorphism of the Zariski closure of `H`, given by regular functions, and in one way
only.  For `𝕜 = ℂ` the closure is the complexification of `H` and the extension is holomorphic.

## Main definitions

* `Matrix.GeneralLinearGroup.regularExtension`: the extension of `ρ` to the Zariski closure.

## Main statements

* `Matrix.GeneralLinearGroup.exists_mem_regularFunctions_restrict_eq`: the matrix coefficients of
  `ρ` are restrictions of regular functions.
* `Matrix.GeneralLinearGroup.eq_of_mem_zariskiClosure`: regular functions which agree on `H` agree
  on its Zariski closure.
* `Matrix.GeneralLinearGroup.exists_regularExtension`: the extension exists.
* `Matrix.GeneralLinearGroup.regularExtension_of_mem`: the extension restricts to `ρ`.
* `Matrix.GeneralLinearGroup.exists_mem_regularFunctions_regularExtension_eq`: its matrix
  coefficients are regular functions.
* `Matrix.GeneralLinearGroup.eq_regularExtension`: these two properties determine the extension.
* `Matrix.GeneralLinearGroup.analyticAt_comp_of_mem_regularFunctions`: a regular function is
  analytic along a family `g` for which `g` and `g⁻¹` have analytic entries.

## Implementation notes

The regular functions are dense in `C(H, 𝕜)` (Stone–Weierstrass).  For the Haar measure of `H` the
map `b ↦ (∫ b(h) ρ(h⁻¹)_{kl} dh)_l` from `C(H, 𝕜)` to a space of finite dimension therefore takes
all its values on regular functions.  Let `b_{ik}` be regular with the same value as `ρ_{ik}`.
Then `ρ(g)_{ij} = ∑_k ∫ ρ(h)_{ik} ρ(h⁻¹g)_{kj} dh = ∑_k ∫ b_{ik}(gh) ρ(h⁻¹)_{kj} dh`, which is
regular in `g` by the comultiplication.  Neither irreducibility nor the orthogonality relations are
used.

## References

* C. Chevalley, *Theory of Lie Groups I*, Chapter VI, §VII–IX.
-/

@[expose] public section

open Matrix MeasureTheory

namespace Matrix.GeneralLinearGroup

variable {n m 𝕜 : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] [RCLike 𝕜]
  {H : Subgroup (GL n 𝕜)}

/-! ### Regular functions on a subgroup and on its closure -/

/-- Regular functions which agree on `H` agree on the Zariski closure of `H`. -/
theorem eq_of_mem_zariskiClosure {f f' : C(GL n 𝕜, 𝕜)} (hf : f ∈ regularFunctions n 𝕜)
    (hf' : f' ∈ regularFunctions n 𝕜) (h : ∀ g ∈ H, f g = f' g) {g : GL n 𝕜}
    (hg : g ∈ zariskiClosure H) : f g = f' g :=
  sub_eq_zero.1 (hg (f - f') (sub_mem hf hf') fun x hx ↦ sub_eq_zero.2 (h x hx))

/-- The restriction of the continuous functions on `GL_n(𝕜)` to a subgroup. -/
def restrictAlgHom (H : Subgroup (GL n 𝕜)) : C(GL n 𝕜, 𝕜) →ₐ[𝕜] C(H, 𝕜) :=
  ContinuousMap.compRightAlgHom 𝕜 𝕜 ⟨Subtype.val, continuous_subtype_val⟩

@[simp]
theorem restrictAlgHom_apply (f : C(GL n 𝕜, 𝕜)) (h : H) : restrictAlgHom H f h = f h :=
  rfl

/-- **The regular functions are dense in the continuous functions on a compact group of unitary
matrices**, by the Stone–Weierstrass theorem: on `H` the conjugate of an entry of `g` is an entry of
`g⁻¹`. -/
theorem dense_map_regularFunctions [CompactSpace H]
    (hH : ∀ h ∈ H, (h : Matrix n n 𝕜) ∈ unitaryGroup n 𝕜) :
    Dense ((regularFunctions n 𝕜).map (restrictAlgHom H) : Set C(H, 𝕜)) := by
  have hstar (g : H) : star (g : GL n 𝕜) = (g : GL n 𝕜)⁻¹ :=
    eq_inv_of_mul_eq_one_left (Units.ext (mem_unitaryGroup_iff'.1 (hH g g.2)))
  let A : StarSubalgebra 𝕜 C(H, 𝕜) :=
    { (regularFunctions n 𝕜).map (restrictAlgHom H) with
      star_mem' := by
        rintro _ ⟨f, hf, rfl⟩
        refine ⟨_, star_comp_star_mem_regularFunctions (comp_inv_mem_regularFunctions hf), ?_⟩
        ext s
        simp [hstar s] }
  have hsep : A.SeparatesPoints := by
    intro s t hst
    obtain ⟨i, j, hij⟩ : ∃ i j, ((s : GL n 𝕜) : Matrix n n 𝕜) i j ≠
        ((t : GL n 𝕜) : Matrix n n 𝕜) i j := by
      by_contra h
      simp only [not_exists, not_not] at h
      exact hst (Subtype.ext (Units.ext (Matrix.ext h)))
    exact ⟨_, ⟨_, ⟨entry i j, entry_mem_regularFunctions i j, rfl⟩, rfl⟩, hij⟩
  intro ψ
  change ψ ∈ closure (A : Set C(H, 𝕜))
  rw [← StarSubalgebra.topologicalClosure_coe,
    ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints A hsep]
  trivial

/-! ### The matrix coefficients of a representation -/

/-- The map `b ↦ (∫ b w_l dμ)_l` for finitely many continuous functions `w_l` on a compact space. -/
private noncomputable def pairingCLM {K : Type*} [TopologicalSpace K] [CompactSpace K]
    [MeasurableSpace K] [OpensMeasurableSpace K] (μ : Measure K) [IsFiniteMeasure μ]
    (w : m → C(K, 𝕜)) : C(K, 𝕜) →L[𝕜] (m → 𝕜) :=
  ContinuousLinearMap.pi fun l ↦ LinearMap.mkContinuous
    { toFun b := ∫ h, b h * w l h ∂μ
      map_add' b b' := by
        have hint (b : C(K, 𝕜)) : Integrable (fun h ↦ b h * w l h) μ :=
          (b * w l).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
        simp only [ContinuousMap.add_apply, add_mul]
        exact integral_add (hint b) (hint b')
      map_smul' c b := by
        simp only [ContinuousMap.smul_apply, smul_eq_mul, mul_assoc, RingHom.id_apply]
        exact integral_const_mul _ _ }
    (‖w l‖ * μ.real Set.univ) fun b ↦ by
      refine (norm_integral_le_of_norm_le_const (C := ‖b‖ * ‖w l‖) (.of_forall fun h ↦ ?_)).trans
        (by rw [mul_comm ‖b‖, mul_right_comm])
      rw [norm_mul]
      exact mul_le_mul (b.norm_coe_le_norm h) ((w l).norm_coe_le_norm h) (norm_nonneg _)
        (norm_nonneg _)

omit [Fintype m] [DecidableEq m] in
private theorem pairingCLM_apply {K : Type*} [TopologicalSpace K] [CompactSpace K]
    [MeasurableSpace K] [OpensMeasurableSpace K] (μ : Measure K) [IsFiniteMeasure μ]
    (w : m → C(K, 𝕜)) (b : C(K, 𝕜)) (l : m) : pairingCLM μ w b l = ∫ h, b h * w l h ∂μ :=
  rfl

/-- **The matrix coefficients of a continuous representation of a compact group of unitary matrices
are restrictions of regular functions**, polynomials in the entries of `g` and `g⁻¹`. -/
theorem exists_mem_regularFunctions_restrict_eq [CompactSpace H]
    (hH : ∀ h ∈ H, (h : Matrix n n 𝕜) ∈ unitaryGroup n 𝕜) {ρ : H →* Matrix m m 𝕜}
    (hρ : Continuous ρ) (i j : m) :
    ∃ f ∈ regularFunctions n 𝕜, ∀ h : H, f h = ρ h i j := by
  borelize ↥H
  let μ : Measure H := Measure.haarMeasure ⊤
  have hμ : μ Set.univ = 1 :=
    Measure.haarMeasure_self (K₀ := (⊤ : TopologicalSpace.PositiveCompacts H))
  -- the coefficients `ρ_{ik}(h)` and `ρ_{kl}(h⁻¹)`
  let c (i k : m) : C(H, 𝕜) := ⟨fun h ↦ ρ h i k, hρ.matrix_elem i k⟩
  let w (k l : m) : C(H, 𝕜) := ⟨fun h ↦ ρ h⁻¹ k l, (hρ.comp continuous_inv).matrix_elem k l⟩
  -- regular functions with the same integrals against the `w k l` as `c i k`
  have hb (k : m) : ∃ b ∈ regularFunctions n 𝕜,
      ∀ l, ∫ h : H, b h * ρ h⁻¹ k l ∂μ = ∫ h : H, ρ h i k * ρ h⁻¹ k l ∂μ := by
    let S : Submodule 𝕜 C(H, 𝕜) :=
      Subalgebra.toSubmodule ((regularFunctions n 𝕜).map (restrictAlgHom H))
    have hcl : IsClosed (S.map (pairingCLM μ (w k)).toLinearMap : Set (m → 𝕜)) :=
      Submodule.isClosed_of_finiteDimensional _
    have hmem : pairingCLM μ (w k) (c i k) ∈ S.map (pairingCLM μ (w k)).toLinearMap := by
      refine hcl.closure_subset (map_mem_closure (pairingCLM μ (w k)).continuous
        (dense_map_regularFunctions hH (c i k)) fun b hb ↦ ?_)
      exact Submodule.mem_map_of_mem (p := S) hb
    obtain ⟨_, ⟨b, hb, rfl⟩, he⟩ := hmem
    exact ⟨b, hb, fun l ↦ congrFun he l⟩
  choose b hb hbint using hb
  -- `f(g) = ∑_k ∫ b_{ik}(gh) ρ(h⁻¹)_{kj} dh`
  have hF (k : m) : ∃ F ∈ regularFunctions n 𝕜,
      ∀ g : GL n 𝕜, F g = ∫ h : H, b k (g * h) * ρ h⁻¹ k j ∂μ := by
    obtain ⟨r, a, d, ha, -, had⟩ := exists_sum_mul_eq_apply_mul (hb k)
    refine ⟨∑ l, (∫ h : H, d l h * ρ h⁻¹ k j ∂μ) • a l,
      sum_mem fun l _ ↦ Subalgebra.smul_mem _ (ha l) _, fun g ↦ ?_⟩
    have hint (l : Fin r) : Integrable (fun h : H ↦ a l g * (d l h * ρ h⁻¹ k j)) μ :=
      ((restrictAlgHom H (d l) * w k j).continuous.integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)).const_mul _
    simp only [had, Finset.sum_mul, mul_assoc, integral_finsetSum _ fun l _ ↦ hint l,
      integral_const_mul, ContinuousMap.coe_sum, ContinuousMap.coe_smul, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, mul_comm]
  choose F hF hFint using hF
  refine ⟨∑ k, F k, sum_mem fun k _ ↦ hF k, fun g ↦ ?_⟩
  have hint (f f' : C(H, 𝕜)) : Integrable (fun h ↦ f h * f' h) μ :=
    (f * f').continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hsubst (k : m) : F k g = ∑ l, (∫ h : H, ρ h i k * ρ h⁻¹ k l ∂μ) * ρ g l j := by
    have h1 := integral_mul_left_eq_self (μ := μ) (fun h : H ↦ b k h * ρ (h⁻¹ * g) k j) g
    have h2 (h : H) : b k h * ρ (h⁻¹ * g) k j = ∑ l, b k h * ρ h⁻¹ k l * ρ g l j := by
      rw [map_mul, Matrix.mul_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun l _ ↦ (mul_assoc _ _ _).symm
    simp only [_root_.mul_inv_rev, inv_mul_cancel_right, Subgroup.coe_mul] at h1
    have h3 (l : m) : Integrable (fun h : H ↦ b k h * ρ h⁻¹ k l * ρ g l j) μ :=
      (hint (restrictAlgHom H (b k)) (w k l)).mul_const (ρ g l j)
    rw [hFint, h1, integral_congr_ae (.of_forall h2), integral_finsetSum _ fun l _ ↦ h3 l]
    exact Finset.sum_congr rfl fun l _ ↦ by rw [integral_mul_const, hbint]
  have hone (l : m) : ∑ k, ∫ h : H, ρ h i k * ρ h⁻¹ k l ∂μ = (1 : Matrix m m 𝕜) i l := by
    have h1 (h : H) : ∑ k, ρ h i k * ρ h⁻¹ k l = (1 : Matrix m m 𝕜) i l := by
      rw [← Matrix.mul_apply, ← map_mul, mul_inv_cancel, map_one]
    have h2 (k : m) : Integrable (fun h : H ↦ ρ h i k * ρ h⁻¹ k l) μ := hint (c i k) (w k l)
    rw [← integral_finsetSum _ fun k _ ↦ h2 k,
      integral_congr_ae (.of_forall h1), integral_const, Measure.real, hμ, ENNReal.toReal_one,
      one_smul]
  rw [ContinuousMap.coe_sum, Finset.sum_apply, Finset.sum_congr rfl fun k _ ↦ hsubst k,
    Finset.sum_comm, ← one_mul (ρ g), Matrix.mul_apply]
  exact Finset.sum_congr rfl fun l _ ↦ by rw [← Finset.sum_mul, hone, one_mul]

/-! ### The extension of a representation -/

section Extension

omit [DecidableEq m] in
/-- Two matrices of regular functions with `P(h) P'(k) = P''(hk)` on `H` have the same product on
the Zariski closure of `H`. -/
private theorem mul_eq_of_mem_zariskiClosure {P : m → m → C(GL n 𝕜, 𝕜)}
    (hP : ∀ i j, P i j ∈ regularFunctions n 𝕜)
    (hmul : ∀ g ∈ H, ∀ h ∈ H, ∀ i j, P i j (g * h) = ∑ k, P i k g * P k j h) {g h : GL n 𝕜}
    (hg : g ∈ zariskiClosure H) (hh : h ∈ zariskiClosure H) (i j : m) :
    P i j (g * h) = ∑ k, P i k g * P k j h := by
  -- first for `g ∈ H`, then for `g` in the closure
  have h1 : ∀ g ∈ H, P i j (g * h) = ∑ k, P i k g * P k j h := fun g hg ↦ by
    have := eq_of_mem_zariskiClosure (f' := ∑ k, P i k g • P k j)
      (comp_mul_left_mem_regularFunctions g (hP i j))
      (sum_mem fun k _ ↦ Subalgebra.smul_mem _ (hP k j) _)
      (fun h hh ↦ by simpa using hmul g hg h hh i j) hh
    simpa using this
  have := eq_of_mem_zariskiClosure (f' := ∑ k, P k j h • P i k)
    (comp_mul_right_mem_regularFunctions h (hP i j))
    (sum_mem fun k _ ↦ Subalgebra.smul_mem _ (hP i k) _)
    (fun g hg ↦ by simpa [mul_comm] using h1 g hg) hg
  simpa [mul_comm] using this

variable [CompactSpace H] (hH : ∀ h ∈ H, (h : Matrix n n 𝕜) ∈ unitaryGroup n 𝕜)
  {ρ : H →* Matrix m m 𝕜} (hρ : Continuous ρ)

/-- The matrix coefficients of the extension: regular functions which restrict to those of `ρ`. -/
private noncomputable def regularCoefficient (i j : m) : C(GL n 𝕜, 𝕜) :=
  (exists_mem_regularFunctions_restrict_eq hH hρ i j).choose

private theorem regularCoefficient_mem (i j : m) :
    regularCoefficient hH hρ i j ∈ regularFunctions n 𝕜 :=
  (exists_mem_regularFunctions_restrict_eq hH hρ i j).choose_spec.1

private theorem regularCoefficient_apply (i j : m) (h : H) :
    regularCoefficient hH hρ i j h = ρ h i j :=
  (exists_mem_regularFunctions_restrict_eq hH hρ i j).choose_spec.2 h

include hH hρ in
/-- The extension of `ρ` exists: a homomorphism of the Zariski closure with regular matrix
coefficients which restricts to `ρ`. -/
theorem exists_regularExtension :
    ∃ ρ' : zariskiClosure H →* Matrix m m 𝕜,
      (∀ i j, ∃ f ∈ regularFunctions n 𝕜, ∀ g, ρ' g i j = f g) ∧
        ∀ h : H, ρ' ⟨h, le_zariskiClosure H h.2⟩ = ρ h := by
  refine ⟨
    { toFun g := .of fun i j ↦ regularCoefficient hH hρ i j g
      map_one' := ?_
      map_mul' g h := ?_ },
    fun i j ↦ ⟨_, regularCoefficient_mem hH hρ i j, fun _ ↦ rfl⟩,
    fun h ↦ Matrix.ext fun i j ↦ regularCoefficient_apply hH hρ i j h⟩
  · ext i j
    exact (regularCoefficient_apply hH hρ i j 1).trans (by rw [map_one])
  · ext i j
    rw [Matrix.mul_apply]
    refine mul_eq_of_mem_zariskiClosure (regularCoefficient_mem hH hρ)
      (fun g hg h hh i j ↦ ?_) g.2 h.2 i j
    refine (regularCoefficient_apply hH hρ i j (⟨g, hg⟩ * ⟨h, hh⟩)).trans ?_
    rw [map_mul, Matrix.mul_apply]
    exact Finset.sum_congr rfl fun k _ ↦ congrArg₂ (· * ·)
      (regularCoefficient_apply hH hρ i k ⟨g, hg⟩).symm
      (regularCoefficient_apply hH hρ k j ⟨h, hh⟩).symm

/-- **The extension of a continuous representation of a compact group `H` of unitary matrices to
the Zariski closure of `H`**: the homomorphism with regular matrix coefficients
(`exists_mem_regularFunctions_regularExtension_eq`) which restricts to the representation
(`regularExtension_of_mem`).  These two properties determine it (`eq_regularExtension`). -/
noncomputable def regularExtension : zariskiClosure H →* Matrix m m 𝕜 :=
  (exists_regularExtension hH hρ).choose

/-- The matrix coefficients of the extension are regular functions. -/
theorem exists_mem_regularFunctions_regularExtension_eq (i j : m) :
    ∃ f ∈ regularFunctions n 𝕜, ∀ g, regularExtension hH hρ g i j = f g :=
  (exists_regularExtension hH hρ).choose_spec.1 i j

/-- The extension restricts to the representation. -/
@[simp]
theorem regularExtension_of_mem (h : H) :
    regularExtension hH hρ ⟨h, le_zariskiClosure H h.2⟩ = ρ h :=
  (exists_regularExtension hH hρ).choose_spec.2 h

/-- **The extension is unique**: a homomorphism of the Zariski closure with regular matrix
coefficients which restricts to `ρ` is the extension of `ρ`. -/
theorem eq_regularExtension {ρ' : zariskiClosure H →* Matrix m m 𝕜}
    (hreg : ∀ i j, ∃ f ∈ regularFunctions n 𝕜, ∀ g, ρ' g i j = f g)
    (hres : ∀ h : H, ρ' ⟨h, le_zariskiClosure H h.2⟩ = ρ h) : ρ' = regularExtension hH hρ := by
  ext g i j
  obtain ⟨f, hf, hfe⟩ := hreg i j
  obtain ⟨f', hf', hfe'⟩ := exists_mem_regularFunctions_regularExtension_eq hH hρ i j
  rw [hfe, hfe']
  refine eq_of_mem_zariskiClosure hf hf' (fun h hh ↦ ?_) g.2
  have := congrFun₂ ((hres ⟨h, hh⟩).trans (regularExtension_of_mem hH hρ ⟨h, hh⟩).symm) i j
  rwa [hfe, hfe'] at this

end Extension

/-! ### Analyticity -/

/-- **Regular functions are analytic**: along a family `g` of invertible matrices for which the
entries of `g` and of `g⁻¹` are analytic at a point, a regular function is analytic there. -/
theorem analyticAt_comp_of_mem_regularFunctions {E : Type*} [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] {g : E → GL n 𝕜} {x : E}
    (hg : ∀ i j, AnalyticAt 𝕜 (fun y ↦ (g y : Matrix n n 𝕜) i j) x)
    (hg' : ∀ i j, AnalyticAt 𝕜 (fun y ↦ ((g y)⁻¹ : GL n 𝕜).val i j) x) {f : C(GL n 𝕜, 𝕜)}
    (hf : f ∈ regularFunctions n 𝕜) : AnalyticAt 𝕜 (fun y ↦ f (g y)) x := by
  induction hf using Algebra.adjoin_induction with
  | mem f hf =>
    obtain ⟨p, rfl⟩ | ⟨p, rfl⟩ := hf
    exacts [hg p.1 p.2, hg' p.1 p.2]
  | algebraMap r => exact analyticAt_const
  | add f₁ f₂ _ _ h₁ h₂ => exact h₁.add h₂
  | mul f₁ f₂ _ _ h₁ h₂ => exact h₁.mul h₂

end Matrix.GeneralLinearGroup
