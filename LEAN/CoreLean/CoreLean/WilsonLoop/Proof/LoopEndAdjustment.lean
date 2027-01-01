module

public import CoreLean.WilsonLoop.Core.LoopWordConj

/-!
# Adjustment of a closed tensor word at the ends of its intervals — Supplement `lem:loop-pull-back`

In the comparison of two runs the intervals of a matched group of run B exceed those of run A by
arcs `γ⁻` (at the beginning) and `γ⁺` (at the end). Supplement `eq:adjusted-insertion` multiplies
the insertion of run B by the inverse transports along these arcs,
`Ỹ = π(U(γ⁻))⁻¹ Y π(U(γ⁺))⁻¹`, factor by factor, and the arcs of the loop between the intervals
take up the transports: the word of run B is unchanged. Only the field of run B occurs here; its
comparison with the field of run A is a separate step.

This file proves the algebra of that adjustment, in any group and any normed algebras.

## Main statements

* `CoreLean.WilsonLoop.end_adjustment_eq`: Supplement `eq:end-adjustment`,
  `G(x') R(x', x) G(x)⁻¹ = U(x', x)`, from the two cases of its proof; and
  `CoreLean.WilsonLoop.end_adjustment_reverse_eq`, the same at the other end of the interval.
* `PiTensorProduct.unitsConjL_adjustment`: with these relations at both ends of every slot, the
  adjustment of a piece evaluated in the frames of run B is the piece, with its representatives
  moved, evaluated in the frames of run A.
* `CoreLean.WilsonLoop.familyLoopsWord_adjusted`: the word of a family is unchanged when the
  frames at the ends of the arcs are changed and the insertions, already conjugated by units, take
  up the change.
* `CoreLean.WilsonLoop.familyLoopsWord_endAdjustment`: the words of run B are unchanged when its
  insertions are replaced by the adjusted ones and its intervals by those of run A.
* `CoreLean.WilsonLoop.familyLoopsWord_loop_pull_back`: Supplement `lem:loop-pull-back`, the
  adjustment commutes with the evaluation of the pieces in the closed word.

## Implementation notes

* `PiTensorProduct.unitsConjL 𝕜 l r` multiplies each factor by `l` on the left and by `r⁻¹` on the
  right. So the adjustment by the transports `u` along `γ⁻` and `v` along `γ⁺` is
  `unitsConjL 𝕜 u⁻¹ v`.
* The arc `γ⁻` runs from the end of the interval of run B to that of run A, and `γ⁺` from the end
  of the interval of run A to that of run B. The transport of the arc of run A between two
  intervals is thus that along `γ⁺` of the interval before it, times that of run B, times that
  along `γ⁻` of the interval after it.
* The axial condition and the gauge of the argument enter only as the relations assumed in
  `end_adjustment_eq`. For a representation, apply it to the identity in the group.
* An adjustment by unitary units preserves the projective norm:
  `PiTensorProduct.norm_unitsConjL_apply`.

## References

Supplement (`Continuum Limit Manuscripts/BALABAN_SUPPLEMENT.tex`), `def:matched-groups`,
`eq:adjusted-insertion`, `lem:loop-pull-back`, `eq:end-adjustment`.
-/

public section

open PiTensorProduct

open scoped TensorProduct

namespace CoreLean.WilsonLoop

section Group

variable {G : Type*} [Group G]

/-- **The transport at an adjusted end** (Supplement `eq:end-adjustment`):
`G(x') R(x', x) G(x)⁻¹ = U(x', x)`, where `x'` is the end of the interval of run B and `x` that of
run A, `G = P (t κ)⁻¹`, and `R(x', x) = t(x') t(x)⁻¹` is the representative, whose axial part from
`x'` to `x` is `1`. Primed letters are values at `x'`. The two cases are those of the source: in
a treated component `P(x') = U(x', x) P(x)` and `κ` is the same at both points (there it is `1`);
outside, `P = 1` and `κ(x') = κ(x) U(x, x')`. -/
theorem end_adjustment_eq (P P' t t' k k' U : G)
    (h : P' = U * P ∧ k' = k ∨ P' = P ∧ P = 1 ∧ k' = k * U⁻¹) :
    P' * (t' * k')⁻¹ * (t' * t⁻¹) * (P * (t * k)⁻¹)⁻¹ = U := by
  obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ := h <;> group

/-- **The transport at the other adjusted end** (Supplement `eq:end-adjustment`, "Reversal gives
the other end"): `G(x) R(x, x') G(x')⁻¹ = U(x, x')`, in the notation of `end_adjustment_eq`, with
`U = U(x', x)`. -/
theorem end_adjustment_reverse_eq (P P' t t' k k' U : G)
    (h : P' = U * P ∧ k' = k ∨ P' = P ∧ P = 1 ∧ k' = k * U⁻¹) :
    P * (t * k)⁻¹ * (t * t'⁻¹) * (P' * (t' * k')⁻¹)⁻¹ = U⁻¹ := by
  rw [← end_adjustment_eq P P' t t' k k' U h]
  group

end Group

end CoreLean.WilsonLoop

namespace PiTensorProduct

/-- **The adjustment of a piece at both ends** (Supplement `lem:loop-pull-back`, on the tensor of
one group): on each slot let `g₁ r g₀⁻¹ = u` at the beginning and `h₀ s h₁⁻¹ = v` at the end
(`eq:end-adjustment`), with `g₀`, `h₀` the frames at the ends of the interval of run A, `g₁`, `h₁`
those of run B, and `r`, `s` the representatives between them. Then the adjustment
`u⁻¹ · v⁻¹` of `Y` evaluated in the frames of run B is `r⁻¹ Y s⁻¹` evaluated in those of run A.
The tensor `Y` need not be elementary. -/
theorem unitsConjL_adjustment {𝕜 I : Type*} [NontriviallyNormedField 𝕜] [Fintype I]
    {A : I → Type*} [∀ i, SeminormedRing (A i)] [∀ i, NormedAlgebra 𝕜 (A i)]
    (g₀ g₁ h₀ h₁ u v r s : ∀ i, (A i)ˣ) (Y : ⨂[𝕜] i, A i)
    (hu : ∀ i, g₁ i * r i * (g₀ i)⁻¹ = u i) (hv : ∀ i, h₀ i * s i * (h₁ i)⁻¹ = v i) :
    unitsConjL 𝕜 u⁻¹ v (unitsConjL 𝕜 g₁ h₁ Y) =
      unitsConjL 𝕜 g₀ h₀ (unitsConjL 𝕜 r⁻¹ s Y) := by
  have hl : u⁻¹ * g₁ = g₀ * r⁻¹ := funext fun i ↦ by simp [← hu, mul_assoc]
  have hr : v * h₁ = h₀ * s := funext fun i ↦ by simp [← hv]
  rw [← mul_apply_eq_comp, ← mul_apply_eq_comp, ← unitsConjL_mul, ← unitsConjL_mul, hl, hr]

end PiTensorProduct

namespace CoreLean.WilsonLoop

variable {𝕜 κ α : Type*} [NontriviallyNormedField 𝕜] [Fintype κ] [DecidableEq κ] {n : κ → ℕ}
  {A : κ → Type*} [∀ c, NormedRing (A c)] [∀ c, NormedAlgebra 𝕜 (A c)]

/-- **The word of a family with adjusted ends** (Supplement, after `def:matched-groups`: "the
factors of `eq:adjusted-insertion` cancel"). The transport `T_{c,j}` becomes
`s_{c,j} T_{c,j} e_{c,j}⁻¹`, and an insertion which is already conjugated by units `g`, `h` takes
up the change: at the place `(c, j)`, between the transports `j` and `j + 1`, its units become
`e_{c,j} g` and `s_{c,j+1} h`. The word is unchanged for class functions `τ_c`.

If the frames change only at the moved ends, `s_{c,j+1}` is the transport along the extra arc `γ⁺`
after the place `j`, and `e_{c,j}` the inverse of that along the extra arc `γ⁻` before it, so that
the insertion is multiplied by the two inverses, as in `eq:adjusted-insertion`
(`familyLoopsWord_endAdjustment`). The loop `c` is cut in its arc `0`, whose two parts are the
transports `0` and `n c`; the frames at the cut agree, `s_{c,0} = e_{c,n c}`, also if `n c = 0`. -/
theorem familyLoopsWord_adjusted (τ : ∀ c, A c →L[𝕜] 𝕜) (T : ∀ c, Fin (n c + 1) → A c)
    (s e : ∀ c, Fin (n c + 1) → (A c)ˣ) (b : α → Finset (Σ c, Fin (n c))) (M : Finset α)
    (Y : ∀ a : M, ⨂[𝕜] p : b a, A p.1.1) (g h l r : ∀ a : M, ∀ p : b a, (A p.1.1)ˣ)
    (hτ : ∀ c, IsClassFunction (τ c)) (hse : ∀ c, s c 0 = e c (Fin.last (n c)))
    (hl : ∀ a p, l a p = e p.1.1 p.1.2.castSucc * g a p)
    (hr : ∀ a p, r a p = s p.1.1 p.1.2.succ * h a p) :
    familyLoopsWord τ (fun c j ↦ s c j * T c j * ↑(e c j)⁻¹) b M
        (fun a ↦ unitsConjL 𝕜 (l a) (r a) (Y a)) =
      familyLoopsWord τ T b M (fun a ↦ unitsConjL 𝕜 (g a) (h a) (Y a)) := by
  rw [← familyLoopsWord_units_conj hτ T s e hse b M]
  congr 1 with a
  rw [← mul_apply_eq_comp, ← unitsConjL_mul]
  exact congr(unitsConjL 𝕜 $(funext (hl a)) $(funext (hr a)) (Y a))

/-- **The words of run B are unchanged by the adjustment** (Supplement `eq:adjusted-insertion` and
the paragraph after `def:matched-groups`). At each place `p` let `u p` be the transport along `γ⁻`
and `v p` that along `γ⁺`, both `1` at an end which is not moved. Replace each insertion `Y` by
`u⁻¹ Y v⁻¹`, factor by factor, and the transport of each arc of run B by that of the arc of run A,
which is `v` of the place before it, times the transport of run B, times `u` of the place after it.
The word is the same. No arc is added at the cut of a loop, which is the entry `1` of `Fin.cons`
and `Fin.snoc`: the cut lies in the part of an arc common to the two runs. -/
theorem familyLoopsWord_endAdjustment (τ : ∀ c, A c →L[𝕜] 𝕜) (hτ : ∀ c, IsClassFunction (τ c))
    (T : ∀ c, Fin (n c + 1) → A c) (u v : ∀ p : Σ c, Fin (n c), (A p.1)ˣ)
    (b : α → Finset (Σ c, Fin (n c))) (M : Finset α) (Y : ∀ a : M, ⨂[𝕜] p : b a, A p.1.1) :
    familyLoopsWord τ
        (fun c j ↦ ↑(Fin.cons (α := fun _ ↦ (A c)ˣ) 1 (fun i ↦ v ⟨c, i⟩) j) * T c j *
          ↑(Fin.snoc (α := fun _ ↦ (A c)ˣ) (fun i ↦ u ⟨c, i⟩) 1 j)) b M
        (fun a ↦ unitsConjL 𝕜 (fun p : b a ↦ (u p.1)⁻¹) (fun p ↦ v p.1) (Y a)) =
      familyLoopsWord τ T b M Y := by
  simpa using familyLoopsWord_adjusted τ T (fun c ↦ Fin.cons 1 fun i ↦ v ⟨c, i⟩)
    (fun c j ↦ (Fin.snoc (α := fun _ ↦ (A c)ˣ) (fun i ↦ u ⟨c, i⟩) 1 j)⁻¹) b M Y 1 1
    (fun a p ↦ (u p.1)⁻¹) (fun a p ↦ v p.1) hτ (by simp) (by simp) (by simp)

/-- **Adjustment at a vertex** (Supplement `lem:loop-pull-back`): the adjustment commutes with the
evaluation of the pieces in the closed word. The pieces `Y_a` are evaluated in the word of run B in
the frames `g₁`, `h₁` at the ends of its intervals. With the frames `g₀`, `h₀` at the ends of the
intervals of run A, the representatives `r`, `s` between the two ends, and `eq:end-adjustment` at
both ends of every interval (`end_adjustment_eq`, `end_adjustment_reverse_eq`), the word is that of
the arcs of run A at the pieces `r⁻¹ Y_a s⁻¹` evaluated in the frames of run A. -/
theorem familyLoopsWord_loop_pull_back (τ : ∀ c, A c →L[𝕜] 𝕜) (hτ : ∀ c, IsClassFunction (τ c))
    (T : ∀ c, Fin (n c + 1) → A c) (u v : ∀ p : Σ c, Fin (n c), (A p.1)ˣ)
    (b : α → Finset (Σ c, Fin (n c))) (M : Finset α) (Y : ∀ a : M, ⨂[𝕜] p : b a, A p.1.1)
    (g₀ g₁ h₀ h₁ r s : ∀ a : M, ∀ p : b a, (A p.1.1)ˣ)
    (hu : ∀ a p, g₁ a p * r a p * (g₀ a p)⁻¹ = u p.1)
    (hv : ∀ a p, h₀ a p * s a p * (h₁ a p)⁻¹ = v p.1) :
    familyLoopsWord τ
        (fun c j ↦ ↑(Fin.cons (α := fun _ ↦ (A c)ˣ) 1 (fun i ↦ v ⟨c, i⟩) j) * T c j *
          ↑(Fin.snoc (α := fun _ ↦ (A c)ˣ) (fun i ↦ u ⟨c, i⟩) 1 j)) b M
        (fun a ↦ unitsConjL 𝕜 (g₀ a) (h₀ a) (unitsConjL 𝕜 (r a)⁻¹ (s a) (Y a))) =
      familyLoopsWord τ T b M (fun a ↦ unitsConjL 𝕜 (g₁ a) (h₁ a) (Y a)) := by
  rw [← familyLoopsWord_endAdjustment τ hτ T u v b M]
  congr 1 with a
  exact (unitsConjL_adjustment (g₀ a) (g₁ a) (h₀ a) (h₁ a) (fun p ↦ u p.1) (fun p ↦ v p.1)
    (r a) (s a) (Y a) (hu a) (hv a)).symm

end CoreLean.WilsonLoop
