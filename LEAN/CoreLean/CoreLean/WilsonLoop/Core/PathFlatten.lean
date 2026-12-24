module

public import CoreLean.WilsonLoop.Sanity.Gauge

@[expose] public section

/-!
# Paths: concatenations, flattens, and products along a path under conjugations

Complements to `CoreLean.WilsonLoop.IsPathFromTo` (`Sanity/Gauge.lean`): a concatenation is a path
if and only if it is a path followed by a path (`CoreLean.WilsonLoop.isPathFromTo_append`), a
flatten of lists is a path if and only if the lists are paths between consecutive sites
(`CoreLean.WilsonLoop.isPathFromTo_flatten`), and the end of a path is determined by its beginning
(`CoreLean.WilsonLoop.IsPathFromTo.right_unique`), and the beginning of a nonempty path by its bonds
(`CoreLean.WilsonLoop.IsPathFromTo.left_unique`).  On a closed path each bond ends where the next
one begins, cyclically (`CoreLean.WilsonLoop.IsPathFromTo.plus_getElem`), and the path read from
any of its bonds is closed (`CoreLean.WilsonLoop.IsPathFromTo.rotate`,
`CoreLean.WilsonLoop.IsPathFromTo.exists_rotate`).  The loops of [WL] are
cut into arcs and intervals (`sec:dressed-loops`(a), (c)); these lemmas give the sites between the
pieces.

The product of factors `g(b₋) u(b) g(b₊)⁻¹` along a path from `x` to `y` is
`g(x) (Π_b u(b)) g(y)⁻¹` (`CoreLean.WilsonLoop.IsPathFromTo.prod_map_units_mul_mul_inv`), for units
`g` of any monoid: the transformation law of a parallel transport under a gauge transformation, in
the generality of transports with values in any monoid (the transports of complex configurations,
the operators `π(U(b))` of a representation).

## Main statements

* `CoreLean.WilsonLoop.isPathFromTo_append`, `CoreLean.WilsonLoop.isPathFromTo_flatten`: the
  splitting of a path at a concatenation and at a flatten.
* `CoreLean.WilsonLoop.IsPathFromTo.prod_map_units_mul_mul_inv`: products along a path under
  conjugations at the sites.

## Implementation notes

* `CoreLean.WilsonLoop.hol_gauge` (`Sanity/Gauge.lean`) is the case of the transports of a
  configuration with values in `GL_N(ℂ)`; it is proved there by its own induction.

## References

* [WL] (`WILSON_LOOPS_CONTINUUM_LIMIT.tex`), Section `sec:dressed-loops`(a), (c),
  def:dressed-loop(iii) (`eq:covariance-law`).
-/

namespace CoreLean.WilsonLoop

variable {n : ℕ}

/-- The end of a path is determined by its beginning and its bonds. -/
theorem IsPathFromTo.right_unique {x y y' : Site n} {γ : List (Bond n)} (h : IsPathFromTo x γ y)
    (h' : IsPathFromTo x γ y') : y = y' := by
  induction γ generalizing x with
  | nil => exact (isPathFromTo_nil.1 h).symm.trans (isPathFromTo_nil.1 h')
  | cons b γ ih => exact ih (isPathFromTo_cons.1 h).2 (isPathFromTo_cons.1 h').2

/-- The beginning of a nonempty path is determined by its bonds: it is the initial site of the
first bond. -/
theorem IsPathFromTo.left_unique {x x' y y' : Site n} {γ : List (Bond n)}
    (h : IsPathFromTo x γ y) (h' : IsPathFromTo x' γ y') (hγ : γ ≠ []) : x = x' := by
  obtain ⟨b, γ, rfl⟩ := List.exists_cons_of_ne_nil hγ
  exact (isPathFromTo_cons.1 h).1.symm.trans (isPathFromTo_cons.1 h').1

/-- **A concatenation is a path** from `x` to `z` if and only if it is a path from `x` to some
`y` followed by a path from `y` to `z`. -/
theorem isPathFromTo_append {x z : Site n} {γ₁ γ₂ : List (Bond n)} :
    IsPathFromTo x (γ₁ ++ γ₂) z ↔ ∃ y, IsPathFromTo x γ₁ y ∧ IsPathFromTo y γ₂ z := by
  refine ⟨fun h ↦ ?_, fun ⟨y, h₁, h₂⟩ ↦ h₁.append h₂⟩
  induction γ₁ generalizing x with
  | nil => exact ⟨x, rfl, h⟩
  | cons b γ ih =>
    obtain ⟨hb, h⟩ := isPathFromTo_cons.1 h
    obtain ⟨y, h₁, h₂⟩ := ih h
    exact ⟨y, isPathFromTo_cons.2 ⟨hb, h₁⟩, h₂⟩

/-- **A flatten of paths**: the concatenation of the lists `L_0, …, L_{m-1}` is a path from `x` to
`y` if and only if there are sites `x = v_0, v_1, …, v_m = y` with each `L_i` a path from `v_i` to
`v_{i+1}`. -/
theorem isPathFromTo_flatten {x y : Site n} {L : List (List (Bond n))} :
    IsPathFromTo x L.flatten y ↔ ∃ v : Fin (L.length + 1) → Site n, v 0 = x ∧
      v (Fin.last _) = y ∧ ∀ i : Fin L.length, IsPathFromTo (v i.castSucc) L[i] (v i.succ) := by
  induction L generalizing x with
  | nil => exact ⟨fun h ↦ ⟨fun _ ↦ x, rfl, h, fun i ↦ i.elim0⟩, fun ⟨v, h0, h1, _⟩ ↦ h0 ▸ h1⟩
  | cons γ L ih =>
    rw [List.flatten_cons, isPathFromTo_append]
    constructor
    · rintro ⟨z, hγ, hL⟩
      obtain ⟨v, h0, h1, hv⟩ := ih.1 hL
      refine ⟨Fin.cons x v, rfl,
        (Fin.cons_succ (α := fun _ ↦ Site n) x v (Fin.last _)).trans h1, Fin.cases ?_ fun i ↦ ?_⟩
      · simpa [h0] using hγ
      · simpa using hv i
    · rintro ⟨v, h0, h1, hv⟩
      refine ⟨v 1, by simpa [h0] using hv 0, ih.2 ⟨fun i ↦ v i.succ, rfl, by simpa using h1,
        fun i ↦ by simpa using hv i.succ⟩⟩

/-- **On a closed path each bond ends where the next one begins**, cyclically: the bond `i` ends
at the initial site of the bond `i + 1` modulo the length. -/
theorem IsPathFromTo.plus_getElem {x : Site n} {γ : List (Bond n)} (h : IsPathFromTo x γ x)
    {i : ℕ} (hi : i < γ.length) :
    γ[i].plus = (γ[(i + 1) % γ.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hi))).site := by
  have hz : i < (γ.zip (γ.rotate 1)).length := by simpa using hi
  simpa [List.getElem_rotate] using h.closed _ (List.getElem_mem hz)

/-- **A closed path rotated is closed**: a path from `x` to `x`, read from its bond `k`, is a path
from the initial site of that bond to itself. -/
theorem IsPathFromTo.rotate {x : Site n} {γ : List (Bond n)} (h : IsPathFromTo x γ x) {k : ℕ}
    (hk : k < γ.length) : IsPathFromTo γ[k].site (γ.rotate k) γ[k].site := by
  rw [← List.take_append_drop k γ, isPathFromTo_append] at h
  obtain ⟨y, h₁, h₂⟩ := h
  have hy : γ[k].site = y := by
    rw [List.drop_eq_getElem_cons hk] at h₂
    exact (isPathFromTo_cons.1 h₂).1
  rw [hy, List.rotate_eq_drop_append_take hk.le]
  exact h₂.append h₁

/-- **A closed path read from any position is closed**: for every `k`, the rotation of a closed
path by `k` is a path from some site to itself. -/
theorem IsPathFromTo.exists_rotate {x : Site n} {γ : List (Bond n)} (h : IsPathFromTo x γ x)
    (k : ℕ) : ∃ y, IsPathFromTo y (γ.rotate k) y := by
  rcases eq_or_ne γ [] with rfl | hγ
  · exact ⟨x, by simp⟩
  · rw [← List.rotate_mod]
    exact ⟨_, h.rotate (Nat.mod_lt _ (List.length_pos_iff.2 hγ))⟩

/-- **Gauge covariance of products along a path**: for units `g` at the sites and factors `u` at
the bonds of a path `γ` from `x` to `y`, `∏_{b ∈ γ} g(b₋) u(b) g(b₊)⁻¹ = g(x) (∏_{b ∈ γ} u(b))
g(y)⁻¹`, the products taken along the path. -/
theorem IsPathFromTo.prod_map_units_mul_mul_inv {M : Type*} [Monoid M] {x y : Site n}
    {γ : List (Bond n)} (h : IsPathFromTo x γ y) (g : Site n → Mˣ) (u : Bond n → M) :
    (γ.map fun b ↦ (g b.site : M) * u b * ↑(g b.plus)⁻¹).prod =
      g x * (γ.map u).prod * ↑(g y)⁻¹ := by
  induction γ generalizing x with
  | nil => simp [isPathFromTo_nil.1 h]
  | cons b γ ih =>
    obtain ⟨rfl, hγ⟩ := isPathFromTo_cons.1 h
    rw [List.map_cons, List.prod_cons, ih hγ, List.map_cons, List.prod_cons]
    simp only [mul_assoc, Units.inv_mul_cancel_left]

end CoreLean.WilsonLoop
