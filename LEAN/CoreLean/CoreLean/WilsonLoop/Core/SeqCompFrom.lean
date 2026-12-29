module

public import CoreLean.WilsonLoop.Core.ExactDecomposition
public import CoreLean.WilsonLoop.ForMathlib.RepresentationTheory.Basic

/-!
# The composite of a sequence of maps between two levels

For maps `E 0 → E 1 → ⋯` the composite `seqComp f j : E 0 → E j` starts at the level `0`.  The
composite `seqCompFrom f h : E i → E j` starts at any level `i ≤ j`: the averages `Q_{i → j}` from
the level `i` to the level `j`, with `Q_j = Q_{i → j} Q_i`.

## Main definitions

* `seqCompFrom f h`: the composite from the level `i` to the level `j`, `h : i ≤ j`.

## Main statements

* `seqCompFrom_comp_seqComp`: `Q_{i → j} Q_i = Q_j`; `seqCompFrom_eq_comp`: the first step apart.
* `seqCompFrom_add`: it is the composite `seqComp` of the shifted sequence.
* `isIntertwiningMap_seqCompFrom`: a composite of intertwining maps is intertwining.

## References

* Core `eq:composite-linear-part`; Supplement `S-cor:one-step`.
-/

@[expose] public section

noncomputable section

namespace CoreLean.WilsonLoop

variable {R : Type*} [Semiring R] {E : ℕ → Type*} [∀ j, AddCommMonoid (E j)] [∀ j, Module R (E j)]

/-- **The composite of a sequence of maps from the level `i` to the level `j`**,
`f (j - 1) ∘ ⋯ ∘ f i`. -/
def seqCompFrom (f : ∀ j, E j →ₗ[R] E (j + 1)) {i j : ℕ} (h : i ≤ j) : E i →ₗ[R] E j :=
  Nat.leRec (motive := fun j _ ↦ E i →ₗ[R] E j) LinearMap.id (fun j _ g ↦ f j ∘ₗ g) h

variable (f : ∀ j, E j →ₗ[R] E (j + 1)) {i j k : ℕ}

@[simp]
theorem seqCompFrom_self (i : ℕ) : seqCompFrom f (le_refl i) = LinearMap.id :=
  Nat.leRec_self ..

theorem seqCompFrom_succ (h : i ≤ j) :
    seqCompFrom f (h.trans j.le_succ) = f j ∘ₗ seqCompFrom f h :=
  Nat.leRec_succ ..

/-- The composite from the level `0`. -/
theorem seqCompFrom_zero : ∀ j : ℕ, seqCompFrom f (Nat.zero_le j) = seqComp f j
  | 0 => seqCompFrom_self f 0
  | j + 1 => by rw [seqCompFrom_succ f (Nat.zero_le j), seqCompFrom_zero j, seqComp_succ]

/-- The composite is that of the shifted sequence. -/
theorem seqCompFrom_add (i : ℕ) : ∀ k : ℕ, seqCompFrom f (Nat.le_add_right i k) =
    seqComp (E := fun l ↦ E (i + l)) (fun l ↦ f (i + l)) k
  | 0 => seqCompFrom_self f i
  | k + 1 => by
    rw [seqCompFrom_succ f (Nat.le_add_right i k), seqCompFrom_add i k]
    rfl

theorem seqCompFrom_trans (hij : i ≤ j) (hjk : j ≤ k) :
    seqCompFrom f (hij.trans hjk) = seqCompFrom f hjk ∘ₗ seqCompFrom f hij := by
  induction k, hjk using Nat.le_induction with
  | base => rw [seqCompFrom_self, LinearMap.id_comp]
  | succ k hjk ih =>
    rw [seqCompFrom_succ f (hij.trans hjk), seqCompFrom_succ f hjk, ih, LinearMap.comp_assoc]

/-- **`Q_{i → j} Q_i = Q_j`.** -/
theorem seqCompFrom_comp_seqComp (hij : i ≤ j) :
    seqCompFrom f hij ∘ₗ seqComp f i = seqComp f j := by
  rw [← seqCompFrom_zero, ← seqCompFrom_zero, ← seqCompFrom_trans]

/-- The first step of the composite. -/
theorem seqCompFrom_eq_comp (h : i + 1 ≤ j) :
    seqCompFrom f (Nat.le_of_succ_le h) = seqCompFrom f h ∘ₗ f i := by
  rw [seqCompFrom_trans f i.le_succ h, seqCompFrom_succ f le_rfl, seqCompFrom_self,
    LinearMap.comp_id]

/-- **A composite of maps which commute with representations commutes with them.** -/
theorem isIntertwiningMap_seqCompFrom {R Γ : Type*} [CommSemiring R] [Monoid Γ] {E : ℕ → Type*}
    [∀ j, AddCommMonoid (E j)] [∀ j, Module R (E j)] {ρ : ∀ j, Representation R Γ (E j)}
    {f : ∀ j, E j →ₗ[R] E (j + 1)} {i j : ℕ} (hij : i ≤ j)
    (h : ∀ l < j, (ρ l).IsIntertwiningMap (ρ (l + 1)) (f l)) :
    (ρ i).IsIntertwiningMap (ρ j) (seqCompFrom f hij) := by
  induction j, hij using Nat.le_induction with
  | base => simpa only [seqCompFrom_self] using Representation.isIntertwiningMap_id (ρ i)
  | succ j hij ih =>
    rw [seqCompFrom_succ f hij]
    exact (h j j.lt_succ_self).comp (ih fun l hl ↦ h l (hl.trans j.lt_succ_self))

end CoreLean.WilsonLoop
