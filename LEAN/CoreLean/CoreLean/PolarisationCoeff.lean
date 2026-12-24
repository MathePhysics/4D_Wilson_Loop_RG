module

public import CoreLean.WardIdentities
public import CoreLean.InvariantForm
public import Mathlib.Analysis.CStarAlgebra.Matrix

@[expose] public section

/-! # `def:polarisation`(ii) and `prop:polarisation`(iii): the coefficients `Π(b, b')` and the Ward identity

BALABAN_CORE.tex (`7b1bc7ee4571`), after `def:polarisation`: "the bilinear form `(X, Y) ↦ Π(X1_b, Y1_{b'})` on
`𝔤 × 𝔤` … is invariant under the adjoint action …; an invariant bilinear form on a compact simple Lie algebra is a
multiple of the trace form", and the proof of `prop:polarisation`(iii): "`Π(B₁, B₂)` is its second derivative in the
sense of Lemma `lem:ward` … Lemma `lem:ward`(ii) gives `Π(dλ, B₁) = 0`".

For the data `W` of `lem:ward` (`WardData`) with `𝔤^c = W.gc` closed under the conjugate transpose and the second form
`D₂ = W.D 2`:
* `D₂` is invariant under the adjoint action of a constant `Z ∈ 𝔤^c` (`D2_ad_invariant`, from `lem:ward`(iii) with the
  constant `λ = −iZ`, for which `dλ = 0` and `δ_λB = [Z, B]`); this needs `𝔤^c = [𝔤^c, 𝔤^c]` (`Perfect`);
* if the adjoint action on `𝔤^c` is irreducible, there are numbers `Π(b, b')` with
  `D₂[B₁, B₂] = Σ_{b,b'}Π(b, b')tr B₁(b)B₂(b')` for the `𝔤^c`-valued fields (`D2_coefficients`), unique if `𝔤^c ≠ 0`
  (`coefficients_unique`), and `Π(b, b') = Π(b', b)` (`coefficients_symm`);
* `Σ_bΠ(b, b')(dλ)(b) = 0` for every function `λ` with values in `ℂ` (`coefficients_ward`, `lem:ward`(ii) with
  `λT`, `tr T² ≠ 0`).
* `single`, `D2_ad_invariant`, `D2_expand`, `D2_coefficients`, `coefficients_unique`, `coefficients_symm`,
  `coefficients_ward`. -/

open Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder

noncomputable section

namespace CoreLean
namespace Ward

variable {N : ℕ} [NeZero N]
variable {Bd St : Type*} [Fintype Bd] [Fintype St] [DecidableEq Bd]
variable (W : WardData (Matrix (Fin N) (Fin N) ℂ) Bd St)

namespace WardData

/-- The field `X1_b`. -/
def single (b : Bd) (X : Matrix (Fin N) (Fin N) ℂ) : Bd → Matrix (Fin N) (Fin N) ℂ := Pi.single b X

omit [NeZero N] in
lemma single_mem {b : Bd} {X : Matrix (Fin N) (Fin N) ℂ} (hX : X ∈ W.gc) (b' : Bd) : single b X b' ∈ W.gc := by
  unfold single
  by_cases h : b' = b
  · subst h; simpa using hX
  · simp [h, W.gc.zero_mem]

omit [DecidableEq Bd] in
/-- **`D₂` is invariant under the adjoint action**: `D₂[[Z, B₁], B₂] + D₂[B₁, [Z, B₂]] = 0`. -/
theorem D2_ad_invariant (hperf : W.Perfect) {Z : Matrix (Fin N) (Fin N) ℂ} (hZ : Z ∈ W.gc)
    (B₁ B₂ : Bd → Matrix (Fin N) (Fin N) ℂ) (hB₁ : ∀ b, B₁ b ∈ W.gc) (hB₂ : ∀ b, B₂ b ∈ W.gc) :
    W.D 2 ![fun b => com Z (B₁ b), B₂] + W.D 2 ![B₁, fun b => com Z (B₂ b)] = 0 := by
  have hl : ∀ x : St, (fun _ : St => (-Complex.I) • Z) x ∈ W.gc := fun _ => W.gc.smul_mem _ hZ
  have h := W.ward_three hperf (fun _ => (-Complex.I) • Z) hl B₁ B₂ hB₁ hB₂
  have hdl : W.dl (fun _ : St => (-Complex.I) • Z) = 0 := by funext b; simp [dl]
  have hδ : ∀ B : Bd → Matrix (Fin N) (Fin N) ℂ, W.δ (fun _ => (-Complex.I) • Z) B = fun b => com Z (B b) := by
    intro B; funext b
    simp only [δ, hdl, Pi.zero_apply, com, mul_zero, zero_mul, sub_zero, smul_zero, Matrix.smul_mul,
      Matrix.mul_smul, ← smul_sub, smul_smul]
    simp
  have h0 : W.D 3 ![B₁, B₂, W.dl (fun _ : St => (-Complex.I) • Z)] = 0 := by
    rw [hdl]
    exact (W.D 3).map_coord_zero (2 : Fin 3) rfl
  rw [h0, hδ, hδ, W.D2_swap B₂] at h
  linear_combination -h

omit [NeZero N] in
/-- A form `D₂` on the fields is the sum of its values on the fields `X1_b`. -/
theorem D2_expand (B₁ B₂ : Bd → Matrix (Fin N) (Fin N) ℂ) :
    W.D 2 ![B₁, B₂] = ∑ b, ∑ b', W.D 2 ![single b (B₁ b), single b' (B₂ b')] := by
  have e : ∀ B : Bd → Matrix (Fin N) (Fin N) ℂ, B = ∑ b, single b (B b) := fun B => by
    unfold single; exact (Finset.univ_sum_single B).symm
  conv_lhs => rw [e B₁, e B₂]
  have h1 : ∀ (s : Finset Bd) (Y : Bd → Matrix (Fin N) (Fin N) ℂ),
      W.D 2 ![∑ b ∈ s, single b (B₁ b), Y] = ∑ b ∈ s, W.D 2 ![single b (B₁ b), Y] := by
    intro s Y
    induction s using Finset.cons_induction with
    | empty =>
      simp only [Finset.sum_empty]
      exact (W.D 2).map_coord_zero (0 : Fin 2) rfl
    | cons a s ha IH => rw [Finset.sum_cons, ml2_add0, IH, Finset.sum_cons]
  have h2 : ∀ (s : Finset Bd) (X : Bd → Matrix (Fin N) (Fin N) ℂ),
      W.D 2 ![X, ∑ b ∈ s, single b (B₂ b)] = ∑ b ∈ s, W.D 2 ![X, single b (B₂ b)] := by
    intro s X
    induction s using Finset.cons_induction with
    | empty =>
      simp only [Finset.sum_empty]
      exact (W.D 2).map_coord_zero (1 : Fin 2) rfl
    | cons a s ha IH => rw [Finset.sum_cons, ml2_add1, IH, Finset.sum_cons]
  rw [h1]
  exact Finset.sum_congr rfl fun b _ => h2 _ _

omit [DecidableEq Bd] in
/-- **A simple `𝔤^c` is perfect**: if the adjoint action on `𝔤^c` is irreducible and some commutator is not `0`, the
commutators span `𝔤^c` (their span is invariant under the adjoint action and not `0`). -/
theorem perfect_of_simple (hirr : InvariantForm.AdIrreducible W.gc)
    (hne : ∃ X ∈ W.gc, ∃ Y ∈ W.gc, com X Y ≠ 0) : W.Perfect := by
  set S := Submodule.span ℂ {w | ∃ a ∈ W.gc, ∃ c ∈ W.gc, w = com a c} with hS
  have hSV : S ≤ W.gc := Submodule.span_le.2 fun w ⟨a, ha, c, hc, hw⟩ => hw ▸ W.com_mem ha hc
  have hinv : ∀ X ∈ W.gc, ∀ Y ∈ S, InvariantForm.com X Y ∈ S := fun X hX Y hY =>
    Submodule.subset_span ⟨X, hX, Y, hSV hY, rfl⟩
  rcases hirr S hSV hinv with h | h
  · obtain ⟨X, hX, Y, hY, hXY⟩ := hne
    have : com X Y ∈ S := Submodule.subset_span ⟨X, hX, Y, hY, rfl⟩
    rw [h, Submodule.mem_bot] at this
    exact absurd this hXY
  · intro v hv
    rw [← h] at hv
    exact hv

omit [NeZero N] [Fintype Bd] in
lemma single_add (b : Bd) (X Y : Matrix (Fin N) (Fin N) ℂ) : single b (X + Y) = single b X + single b Y :=
  Pi.single_add (f := fun _ : Bd => Matrix (Fin N) (Fin N) ℂ) b X Y

omit [NeZero N] [Fintype Bd] in
lemma single_smul (b : Bd) (c : ℂ) (X : Matrix (Fin N) (Fin N) ℂ) : single b (c • X) = c • single b X := by
  funext b'
  by_cases h : b' = b
  · subst h; simp [single]
  · simp [single, h]

/-- The form `(X, Y) ↦ D₂[X1_b, Y1_{b'}]` on `𝔤^c`. -/
def pairForm (b b' : Bd) : LinearMap.BilinForm ℂ W.gc :=
  LinearMap.mk₂ ℂ (fun X Y : W.gc => W.D 2 ![single b (X : Matrix (Fin N) (Fin N) ℂ), single b' (Y : Matrix (Fin N) (Fin N) ℂ)])
    (fun X X' Y => by
      rw [Submodule.coe_add, single_add]
      exact ml2_add0 _ _ _ _)
    (fun c X Y => by
      rw [Submodule.coe_smul, single_smul, smul_eq_mul, W.D2_swap, ml2_smul1, W.D2_swap])
    (fun X Y Y' => by
      rw [Submodule.coe_add, single_add]
      exact ml2_add1 _ _ _ _)
    (fun c X Y => by
      rw [Submodule.coe_smul, single_smul, smul_eq_mul]
      exact ml2_smul1 _ _ _ _)

omit [NeZero N] [Fintype Bd] in
lemma single_com (b : Bd) (Z X : Matrix (Fin N) (Fin N) ℂ) :
    single b (com Z X) = fun b' => com Z (single b X b') := by
  funext b'
  unfold single
  by_cases h : b' = b
  · subst h; simp
  · simp [h, com]

/-- **The coefficients `Π(b, b')`** (`def:polarisation`(ii)). -/
theorem D2_coefficients (hperf : W.Perfect) (hstar : ∀ X ∈ W.gc, Xᴴ ∈ W.gc)
    (hirr : InvariantForm.AdIrreducible W.gc) :
    ∃ P : Bd → Bd → ℂ, ∀ B₁ B₂ : Bd → Matrix (Fin N) (Fin N) ℂ, (∀ b, B₁ b ∈ W.gc) → (∀ b, B₂ b ∈ W.gc) →
      W.D 2 ![B₁, B₂] = ∑ b, ∑ b', P b b' * trace (B₁ b * B₂ b') := by
  have hcom : ∀ X ∈ W.gc, ∀ Y ∈ W.gc, InvariantForm.com X Y ∈ W.gc := fun X hX Y hY => W.gc_lie X hX Y hY
  have hc : ∀ b b', ∃ c : ℂ, ∀ X Y : W.gc, W.pairForm b b' X Y =
      c * trace ((X : Matrix (Fin N) (Fin N) ℂ) * (Y : Matrix (Fin N) (Fin N) ℂ)) := fun b b' => by
    refine InvariantForm.invariant_form_eq_trace W.gc hcom hstar hirr (W.pairForm b b') fun Z X Y => ?_
    show W.D 2 ![single b (com (Z : Matrix (Fin N) (Fin N) ℂ) X), single b' (Y : Matrix (Fin N) (Fin N) ℂ)] +
      W.D 2 ![single b (X : Matrix (Fin N) (Fin N) ℂ), single b' (com (Z : Matrix (Fin N) (Fin N) ℂ) Y)] = 0
    rw [single_com, single_com]
    exact W.D2_ad_invariant hperf Z.2 _ _ (W.single_mem X.2) (W.single_mem Y.2)
  choose P hP using hc
  refine ⟨P, fun B₁ B₂ hB₁ hB₂ => ?_⟩
  rw [W.D2_expand]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun b' _ => ?_
  exact hP b b' ⟨B₁ b, hB₁ b⟩ ⟨B₂ b', hB₂ b'⟩

omit [NeZero N] in
/-- **The coefficients are unique** if `𝔤^c ≠ 0` and `𝔤^c` is closed under the conjugate transpose. -/
theorem coefficients_unique (hstar : ∀ X ∈ W.gc, Xᴴ ∈ W.gc) {T : Matrix (Fin N) (Fin N) ℂ} (hT : T ∈ W.gc)
    (hT0 : T ≠ 0) {P P' : Bd → Bd → ℂ}
    (hP : ∀ B₁ B₂ : Bd → Matrix (Fin N) (Fin N) ℂ, (∀ b, B₁ b ∈ W.gc) → (∀ b, B₂ b ∈ W.gc) →
      W.D 2 ![B₁, B₂] = ∑ b, ∑ b', P b b' * trace (B₁ b * B₂ b'))
    (hP' : ∀ B₁ B₂ : Bd → Matrix (Fin N) (Fin N) ℂ, (∀ b, B₁ b ∈ W.gc) → (∀ b, B₂ b ∈ W.gc) →
      W.D 2 ![B₁, B₂] = ∑ b, ∑ b', P' b b' * trace (B₁ b * B₂ b')) : P = P' := by
  have hval : ∀ (Q : Bd → Bd → ℂ) (b₀ b₀' : Bd),
      (∑ b, ∑ b', Q b b' * trace (single b₀ T b * single b₀' Tᴴ b')) = Q b₀ b₀' * trace (T * Tᴴ) := by
    intro Q b₀ b₀'
    rw [Finset.sum_eq_single b₀ (fun b _ hb => by simp [single, hb]) (by simp),
      Finset.sum_eq_single b₀' (fun b _ hb => by simp [single, hb]) (by simp)]
    simp [single]
  have htr : trace (T * Tᴴ) ≠ 0 := fun h => hT0 (trace_mul_conjTranspose_self_eq_zero_iff.1 h)
  funext b₀ b₀'
  have h1 := hP (single b₀ T) (single b₀' Tᴴ) (W.single_mem hT) (W.single_mem (hstar T hT))
  have h2 := hP' (single b₀ T) (single b₀' Tᴴ) (W.single_mem hT) (W.single_mem (hstar T hT))
  rw [hval] at h1 h2
  exact mul_right_cancel₀ htr (h1.symm.trans h2)

/-- **`Π(b, b') = Π(b', b)`.** -/
theorem coefficients_symm (hstar : ∀ X ∈ W.gc, Xᴴ ∈ W.gc) {T : Matrix (Fin N) (Fin N) ℂ} (hT : T ∈ W.gc)
    (hT0 : T ≠ 0) {P : Bd → Bd → ℂ}
    (hP : ∀ B₁ B₂ : Bd → Matrix (Fin N) (Fin N) ℂ, (∀ b, B₁ b ∈ W.gc) → (∀ b, B₂ b ∈ W.gc) →
      W.D 2 ![B₁, B₂] = ∑ b, ∑ b', P b b' * trace (B₁ b * B₂ b')) (b b' : Bd) : P b b' = P b' b := by
  have hP' : ∀ B₁ B₂ : Bd → Matrix (Fin N) (Fin N) ℂ, (∀ b, B₁ b ∈ W.gc) → (∀ b, B₂ b ∈ W.gc) →
      W.D 2 ![B₁, B₂] = ∑ b, ∑ b', P b' b * trace (B₁ b * B₂ b') := fun B₁ B₂ hB₁ hB₂ => by
    rw [W.D2_swap, hP B₂ B₁ hB₂ hB₁, Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun c' _ => ?_
    rw [trace_mul_comm]
  exact congrFun (congrFun (W.coefficients_unique hstar hT hT0 hP hP') b) b'

/-- **The Ward identity of the coefficients** (`prop:polarisation`(iii)): `Σ_bΠ(b, b')(dλ)(b) = 0`. -/
theorem coefficients_ward (hperf : W.Perfect) {T : Matrix (Fin N) (Fin N) ℂ} (hT : T ∈ W.gc)
    (htr : trace (T * T) ≠ 0) {P : Bd → Bd → ℂ}
    (hP : ∀ B₁ B₂ : Bd → Matrix (Fin N) (Fin N) ℂ, (∀ b, B₁ b ∈ W.gc) → (∀ b, B₂ b ∈ W.gc) →
      W.D 2 ![B₁, B₂] = ∑ b, ∑ b', P b b' * trace (B₁ b * B₂ b')) (lam : St → ℂ) (b' : Bd) :
    ∑ b, P b b' * (lam (W.pl b) - lam (W.mn b)) = 0 := by
  have hl : ∀ x, (fun x => lam x • T) x ∈ W.gc := fun x => W.gc.smul_mem _ hT
  have h := W.ward_ii hperf (fun x => lam x • T) hl (single b' T) (W.single_mem hT)
  have hdl : ∀ b, W.dl (fun x => lam x • T) b = (lam (W.pl b) - lam (W.mn b)) • T := fun b => by
    simp [dl, sub_smul]
  rw [hP _ _ (W.dl_mem _ hl) (W.single_mem hT)] at h
  have hs : ∀ b, (∑ b'', P b b'' * trace (W.dl (fun x => lam x • T) b * single b' T b'')) =
      P b b' * (lam (W.pl b) - lam (W.mn b)) * trace (T * T) := fun b => by
    rw [Finset.sum_eq_single b' (fun c _ hc => by simp [single, hc]) (by simp)]
    simp only [single, Pi.single_eq_same, hdl, Matrix.smul_mul, trace_smul, smul_eq_mul]
    ring
  simp only [hs, ← Finset.sum_mul] at h
  exact (mul_eq_zero.1 h).resolve_right htr

end WardData
end Ward
end CoreLean

end
