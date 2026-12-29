module

public import CoreLean.WilsonLoop.ForMathlib.LinearAlgebra.Complex.RealFormCell
public import CoreLean.WilsonLoop.ForMathlib.RepresentationTheory.BlochFibre
public import CoreLean.WilsonLoop.ForMathlib.RepresentationTheory.FundamentalChartExpect

/-!
# The Bloch fibres in the norm of the supremum

A finite abelian group `H` acts on a finite set `X` with the fundamental domain `D`.  The norms of
the values of a Bloch field are invariant under `H`, so that its supremum and its energy per cell
are comparable, with constants which do not depend on `H` or `X`.  Hence the Bloch fibre of an
operator is bounded once the operator is bounded, in the norm of the supremum, on the fields of one
character, and for this it is enough to bound its sesquilinear form per cell on Bloch fields.

## Main statements

* `Representation.norm_blochWave`: a Bloch wave has the supremum of its amplitude.
* `Representation.norm_toContinuousLinearMap_blochFibre_le`: a bound on the fields of a character
  bounds the fibre.
* `RealForm.sq_norm_cellEquiv_le`, `RealForm.card_mul_sum_sq_norm_of_mem_isotypic`,
  `RealForm.card_mul_sq_norm_le_of_mem_isotypic`, `RealForm.norm_toWithInner_piLp_le`: the energy
  of a Bloch field and its supremum.
* `RealForm.norm_toWithInner_extendHom_le`, `RealForm.norm_extendHom_le_of_mem_isotypic`: the
  complex extension of an operator bounded in `ℓ²`, in the extended inner products and, on Bloch
  fields, in the norm of the supremum; `RealForm.norm_apply_le_of_mem_isotypic` is the same for
  every complex operator.
* `RealForm.norm_toContinuousLinearMap_blochFibre_le_of_toWithInner`: the fibre from a bound in
  `ℓ²`.
* `RealForm.norm_toContinuousLinearMap_blochFibre_le_of_sesqExtend`: the fibre from the form.
-/

@[expose] public section

open AddAction Representation
open scoped InnerProductSpace

noncomputable section

namespace Representation

variable {H D D' X Y V W : Type*} [AddCommGroup H] [Finite H] [AddAction H X] [AddAction H Y]
  [Fintype D] [Fintype D'] [Fintype X] [Fintype Y]
  [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedAddCommGroup W] [NormedSpace ℂ W]
  (c : FundamentalChart H D X) (c' : FundamentalChart H D' Y) {χ : AddChar H ℂ}

/-- **A Bloch wave has the supremum of its amplitude on the cell.** -/
theorem norm_blochWave (χ : AddChar H ℂ) (v : D → V) : ‖blochWave c χ v‖ = ‖v‖ := by
  have h (p : H × D) : ‖blochWave c χ v (c.equiv p)‖ = ‖v p.2‖ := by
    rw [← Prod.mk.eta (p := p), blochWave_apply_equiv, norm_smul, AddChar.norm_apply, one_mul]
  refine le_antisymm ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun x ↦ ?_)
    ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun d ↦ ?_)
  · rw [← c.equiv.apply_symm_apply x, h]
    exact norm_le_pi_norm v _
  · rw [← h (0, d)]
    exact norm_le_pi_norm (blochWave c χ v) _

omit [Finite H] in
theorem norm_blochRestrict_le (f : X → V) : ‖blochRestrict ℂ c f‖ ≤ ‖f‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun _ ↦ norm_le_pi_norm f _

/-- **The norm of a Bloch fibre from the fields of its character.** -/
theorem norm_toContinuousLinearMap_blochFibre_le [FiniteDimensional ℂ V]
    {M : (X → V) →ₗ[ℂ] (Y → W)} {K : ℝ} (hK : 0 ≤ K)
    (h : ∀ x ∈ (translation ℂ V H X).isotypic χ, ‖M x‖ ≤ K * ‖x‖) :
    ‖LinearMap.toContinuousLinearMap (blochFibre c c' χ M)‖ ≤ K :=
  ContinuousLinearMap.opNorm_le_bound _ hK fun v ↦ by
    rw [LinearMap.coe_toContinuousLinearMap', blochFibre_apply, ← norm_blochWave c χ v]
    exact (norm_blochRestrict_le c' _).trans (h _ (blochWave_mem_isotypic c χ v))

end Representation

namespace RealForm

/-- **The complex extension of a bounded operator is bounded by the same constant**, in the
extended inner products. -/
theorem norm_toWithInner_extendHom_le {E E' V V' : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [NormedAddCommGroup E'] [InnerProductSpace ℝ E'] [AddCommGroup V]
    [Module ℂ V] [AddCommGroup V'] [Module ℂ V'] (e : RealForm E V) (e' : RealForm E' V')
    {T : E →ₗ[ℝ] E'} {C : ℝ} (hC : 0 ≤ C) (hT : ∀ x, ‖T x‖ ≤ C * ‖x‖) (x : V) :
    ‖e'.toWithInner (e.extendHom e' T x)‖ ≤ C * ‖e.toWithInner x‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 ?_
  obtain ⟨⟨u, v⟩, rfl⟩ := e.equiv.surjective x
  rw [extendHom_equiv, mul_pow, norm_toWithInner_sq, norm_toWithInner_sq, reHom_equiv, reHom_equiv,
    imHom_equiv, imHom_equiv, mul_add, ← mul_pow, ← mul_pow]
  gcongr <;> exact hT _

variable {H D X E V : Type*} [AddCommGroup H] [Fintype H] [AddAction H X]
  [Fintype D] [Fintype X] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℂ V] (e : RealForm E V)
  (c : FundamentalChart H D X) {χ : AddChar H ℂ}

include c in
/-- **The energy per cell is at most the square of the supremum**, times the number of the points
of a cell. -/
theorem sq_norm_cellEquiv_le {a : ℝ} (ha₀ : 0 ≤ a) (ha : ∀ v, ‖e.toWithInner v‖ ≤ a * ‖v‖)
    (f : X → V) : ‖e.cellEquiv X f‖ ^ 2 ≤
      Fintype.card H * (Fintype.card D * (a * ‖f‖) ^ 2) := by
  rw [PiLp.norm_sq_eq_of_L2]
  refine (Finset.sum_le_card_nsmul _ _ _ fun x _ ↦ pow_le_pow_left₀ (norm_nonneg _)
    ((ha (f x)).trans (mul_le_mul_of_nonneg_left (norm_le_pi_norm f x) ha₀)) 2).trans_eq ?_
  rw [Finset.card_univ, ← Fintype.card_congr c.equiv, Fintype.card_prod, nsmul_eq_mul, Nat.cast_mul,
    mul_assoc]

/-- **The energy of a Bloch field is `|H|` times its energy on a cell.** -/
theorem card_mul_sum_sq_norm_of_mem_isotypic {f : X → V}
    (hf : f ∈ (translation ℂ V H X).isotypic χ) :
    Fintype.card H * ∑ t, ‖e.toWithInner (f (c.equiv (0, t)))‖ ^ 2 = ‖e.cellEquiv X f‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, ← nsmul_eq_mul]
  refine (c.sum_eq_card_smul_sum_of_invariant (fun x ↦ ‖e.toWithInner (f x)‖ ^ 2) fun g x ↦ ?_).symm
  have := congrFun (hf g) x
  rw [translation_apply, toAdd_ofAdd, Pi.smul_apply] at this
  rw [this, map_smul, norm_smul, AddChar.norm_apply, one_mul]

omit [Fintype D] in
include c in
/-- **The supremum of a Bloch field is bounded by its energy per cell.** -/
theorem card_mul_sq_norm_le_of_mem_isotypic [Finite D] {b : ℝ}
    (h : ∀ v, ‖v‖ ≤ b * ‖e.toWithInner v‖) {f : X → V}
    (hf : f ∈ (translation ℂ V H X).isotypic χ) :
    Fintype.card H * ‖f‖ ^ 2 ≤ b ^ 2 * ‖e.cellEquiv X f‖ ^ 2 := by
  cases nonempty_fintype D
  have hH : (0 : ℝ) < Fintype.card H := Nat.cast_pos.2 Fintype.card_pos
  have hx (x : X) : Fintype.card H * ‖f x‖ ^ 2 ≤ b ^ 2 * ‖e.cellEquiv X f‖ ^ 2 := by
    obtain ⟨⟨g, t⟩, rfl⟩ := c.equiv.surjective x
    have hg := congrFun (hf g) (c.equiv (0, t))
    rw [translation_apply, toAdd_ofAdd, Pi.smul_apply, ← c.equiv_eq_vadd] at hg
    rw [hg, norm_smul, AddChar.norm_apply, one_mul, ← e.card_mul_sum_sq_norm_of_mem_isotypic c hf,
      mul_left_comm]
    refine mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ (norm_nonneg _) (h _) 2).trans ?_) hH.le
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left (Finset.single_le_sum
      (f := fun t ↦ ‖e.toWithInner (f (c.equiv (0, t)))‖ ^ 2) (fun _ _ ↦ sq_nonneg _)
      (Finset.mem_univ t)) (sq_nonneg b)
  have hs : ‖f‖ ≤ √((Fintype.card H : ℝ)⁻¹ * (b ^ 2 * ‖e.cellEquiv X f‖ ^ 2)) := by
    refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun x ↦ Real.le_sqrt_of_sq_le ?_
    rw [le_inv_mul_iff₀ hH]
    exact hx x
  have := pow_le_pow_left₀ (norm_nonneg _) hs 2
  rwa [Real.sq_sqrt (by positivity), le_inv_mul_iff₀ hH] at this

/-- The norm of the extended inner product is bounded by the norm of the values. -/
theorem exists_norm_toWithInner_le [FiniteDimensional ℝ E] :
    ∃ a ≥ (0 : ℝ), ∀ v, ‖e.toWithInner v‖ ≤ a * ‖v‖ :=
  have := e.finiteDimensional_complex
  ⟨‖LinearMap.toContinuousLinearMap e.toWithInner.toLinearMap‖, norm_nonneg _, fun v ↦
    (LinearMap.toContinuousLinearMap e.toWithInner.toLinearMap).le_opNorm v⟩

/-- The norm of the values is bounded by the norm of the extended inner product. -/
theorem exists_norm_le_toWithInner [FiniteDimensional ℝ E] :
    ∃ b ≥ (0 : ℝ), ∀ v, ‖v‖ ≤ b * ‖e.toWithInner v‖ :=
  ⟨‖LinearMap.toContinuousLinearMap e.toWithInner.symm.toLinearMap‖, norm_nonneg _, fun v ↦
    (LinearMap.toContinuousLinearMap e.toWithInner.symm.toLinearMap).le_opNorm (e.toWithInner v)⟩

/-- **The norm of the functions on a set** is that of the real form of the functions. -/
theorem norm_toWithInner_piLp (f : X → V) :
    ‖(RealForm.piLp (fun _ : X ↦ e) 2).toWithInner f‖ = ‖e.cellEquiv X f‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sq_cellEquiv,
    norm_sq_eq_re_inner (𝕜 := ℂ), inner_toWithInner]
  rfl

include c in
/-- **The norm of a field is at most `|H|^{1/2}` times its supremum**, times the square root of the
number of the points of a cell. -/
theorem norm_toWithInner_piLp_le {a : ℝ} (ha₀ : 0 ≤ a) (ha : ∀ v, ‖e.toWithInner v‖ ≤ a * ‖v‖)
    (f : X → V) : ‖(RealForm.piLp (fun _ : X ↦ e) 2).toWithInner f‖ ≤
      √(Fintype.card H) * (√(Fintype.card D) * (a * ‖f‖)) := by
  rw [norm_toWithInner_piLp]
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 ((e.sq_norm_cellEquiv_le c ha₀ ha f).trans_eq
    ?_)
  rw [mul_pow √_, mul_pow √_, Real.sq_sqrt (Nat.cast_nonneg _), Real.sq_sqrt (Nat.cast_nonneg _)]

variable {D' Y E' V' : Type*} [AddAction H Y] [Fintype Y] [NormedAddCommGroup E']
  [InnerProductSpace ℝ E'] [NormedAddCommGroup V'] [NormedSpace ℂ V'] (e' : RealForm E' V')
  (c' : FundamentalChart H D' Y)

omit [Fintype H] in
include c c' in
/-- **A complex operator bounded in `ℓ²` on Bloch fields, in the norm of the supremum**: a bound `C`
in the extended inner products gives a bound of the suprema which depends only on `C`, on the norms
of the values and on the number of the points of a cell of the argument, where the value is a Bloch
field. -/
theorem norm_apply_le_of_mem_isotypic [Finite H] [Finite D']
    {a b C : ℝ} (ha₀ : 0 ≤ a) (hb₀ : 0 ≤ b) (hC : 0 ≤ C)
    (ha : ∀ v, ‖e.toWithInner v‖ ≤ a * ‖v‖) (hb : ∀ v, ‖v‖ ≤ b * ‖e'.toWithInner v‖)
    {M : (X → V) →ₗ[ℂ] (Y → V')} {x : X → V}
    (hM : ‖(RealForm.piLp (fun _ : Y ↦ e') 2).toWithInner (M x)‖ ≤
      C * ‖(RealForm.piLp (fun _ : X ↦ e) 2).toWithInner x‖)
    (hx : M x ∈ (translation ℂ V' H Y).isotypic χ) :
    ‖M x‖ ≤ b * C * √(Fintype.card D) * a * ‖x‖ := by
  cases nonempty_fintype H
  have hH : (0 : ℝ) < Fintype.card H := Nat.cast_pos.2 Fintype.card_pos
  have h₁ := e'.card_mul_sq_norm_le_of_mem_isotypic c' hb hx
  rw [norm_toWithInner_piLp, norm_toWithInner_piLp] at hM
  have h₃ := e.sq_norm_cellEquiv_le c ha₀ ha x
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 ?_
  refine le_of_mul_le_mul_left ?_ hH
  calc _ ≤ b ^ 2 * (C * ‖e.cellEquiv X x‖) ^ 2 := h₁.trans (by gcongr)
    _ = b ^ 2 * C ^ 2 * ‖e.cellEquiv X x‖ ^ 2 := by ring
    _ ≤ b ^ 2 * C ^ 2 * (Fintype.card H * (Fintype.card D * (a * ‖x‖) ^ 2)) := by gcongr
    _ = _ := by
      rw [mul_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
      ring

omit [Fintype H] in
include c c' in
/-- **The complex extension of a bounded operator on Bloch fields, in the norm of the supremum**:
the case of `norm_apply_le_of_mem_isotypic` where the operator is the extension of a real operator
with the bound `C` in `ℓ²` (`norm_toWithInner_extendHom_le`). -/
theorem norm_extendHom_le_of_mem_isotypic [Finite H] [Finite D']
    {a b C : ℝ} (ha₀ : 0 ≤ a) (hb₀ : 0 ≤ b) (hC : 0 ≤ C)
    (ha : ∀ v, ‖e.toWithInner v‖ ≤ a * ‖v‖) (hb : ∀ v, ‖v‖ ≤ b * ‖e'.toWithInner v‖)
    {T : (PiLp 2 fun _ : X ↦ E) →ₗ[ℝ] PiLp 2 fun _ : Y ↦ E'} (hT : ∀ x, ‖T x‖ ≤ C * ‖x‖)
    {x : X → V} (hx : (RealForm.piLp (fun _ : X ↦ e) 2).extendHom
      (RealForm.piLp (fun _ : Y ↦ e') 2) T x ∈ (translation ℂ V' H Y).isotypic χ) :
    ‖(RealForm.piLp (fun _ : X ↦ e) 2).extendHom (RealForm.piLp (fun _ : Y ↦ e') 2) T x‖ ≤
      b * C * √(Fintype.card D) * a * ‖x‖ :=
  norm_apply_le_of_mem_isotypic e c e' c' ha₀ hb₀ hC ha hb
    (norm_toWithInner_extendHom_le _ _ hC hT x) hx

omit [Fintype H] in
/-- **The fibre of an operator bounded in `ℓ²`**: if a complex operator `M` has the bound `C` in the
extended inner products and carries the fields of the character `χ` into those of `χ'`, its fibre at
`χ` is bounded, in the norm of the supremum, by a constant which does not depend on the group. -/
theorem norm_toContinuousLinearMap_blochFibre_le_of_toWithInner [Finite H] [FiniteDimensional ℂ V]
    [Fintype D']
    {a b C : ℝ} (ha₀ : 0 ≤ a) (hb₀ : 0 ≤ b) (hC : 0 ≤ C)
    (ha : ∀ v, ‖e.toWithInner v‖ ≤ a * ‖v‖) (hb : ∀ v, ‖v‖ ≤ b * ‖e'.toWithInner v‖)
    {χ' : AddChar H ℂ} {M : (X → V) →ₗ[ℂ] (Y → V')}
    (hM : ∀ x, ‖(RealForm.piLp (fun _ : Y ↦ e') 2).toWithInner (M x)‖ ≤
      C * ‖(RealForm.piLp (fun _ : X ↦ e) 2).toWithInner x‖)
    (hχ : Set.MapsTo M ((translation ℂ V H X).isotypic χ) ((translation ℂ V' H Y).isotypic χ')) :
    ‖LinearMap.toContinuousLinearMap (blochFibre c c' χ M)‖ ≤
      b * C * √(Fintype.card D) * a :=
  norm_toContinuousLinearMap_blochFibre_le c c' (by positivity) fun x hx ↦
    norm_apply_le_of_mem_isotypic e c e' c' ha₀ hb₀ hC ha hb (hM x) (hχ hx)

/-- **The fibre of an operator from its sesquilinear form per cell on Bloch fields**: if `M` carries
the fields of the character `χ` into those of `χ'`, and `|H|⁻¹ |⟨M x, y⟩| ≤ K ‖x‖_∞ ‖y‖_∞` for `x`
and `y` of these characters, then the fibre of `M` at `χ` is bounded by `b² K`. -/
theorem norm_toContinuousLinearMap_blochFibre_le_of_sesqExtend [FiniteDimensional ℂ V] {b K : ℝ}
    (hK : 0 ≤ K) (h : ∀ v, ‖v‖ ≤ b * ‖e.toWithInner v‖) {χ' : AddChar H ℂ}
    {M : Module.End ℂ (X → V)}
    (hM : ∀ x ∈ (translation ℂ V H X).isotypic χ, M x ∈ (translation ℂ V H X).isotypic χ')
    (hS : ∀ x ∈ (translation ℂ V H X).isotypic χ, ∀ y ∈ (translation ℂ V H X).isotypic χ',
      ‖(Fintype.card H : ℂ)⁻¹ * (RealForm.piLp (fun _ : X ↦ e) 2).sesqExtend
        (innerₗ (PiLp 2 fun _ : X ↦ E)) (M x) y‖ ≤ K * ‖x‖ * ‖y‖) :
    ‖LinearMap.toContinuousLinearMap (blochFibre c c χ M)‖ ≤ b ^ 2 * K := by
  refine norm_toContinuousLinearMap_blochFibre_le c c (by positivity) fun x hx ↦ ?_
  have hH : (0 : ℝ) < Fintype.card H := Nat.cast_pos.2 Fintype.card_pos
  have h₁ := e.card_mul_sq_norm_le_of_mem_isotypic c h (hM x hx)
  have h₂ := hS x hx (M x) (hM x hx)
  rw [norm_mul, norm_inv, Complex.norm_natCast, inv_mul_le_iff₀ hH] at h₂
  rw [norm_sq_cellEquiv] at h₁
  have h₃ := h₁.trans (mul_le_mul_of_nonneg_left ((Complex.re_le_norm _).trans h₂) (sq_nonneg b))
  rcases (norm_nonneg (M x)).eq_or_lt with h0 | h0
  · rw [← h0]
    positivity
  · refine le_of_mul_le_mul_left ?_ (mul_pos hH h0)
    linarith

end RealForm
