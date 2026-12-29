module

public import CoreLean.WilsonLoop.Core.LoopFilling
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Tactic.FinCases

/-!
# The tree of two boxes and the plaquettes which fill its closed paths

For boxes `P ⊃ P'` of points of `ℤ⁴` with `P'` in the interior of `P`, the tree of `(P, P')` (Core, `def:box-fluctuation`(ii)) is the union, over the points
`x` of `P \ P'`, of a path `τ_x` from the first corner of `P` to `x`. If `x₀` is at most the least coordinate `y₀⁻` of `P'`, the path changes the
coordinates in the order `3, 2, 1, 0`; otherwise it changes the coordinates `3` and `2`, then the coordinate `0` to its greatest value in `P`, then the
coordinate `1`, and then the coordinate `0` to the value `x₀`.

* `LatticePath.Boxes.steps x`, `LatticePath.Boxes.tau x`: the path `τ_x`; `LatticePath.Boxes.shell_of_mem_verts`: it stays in `P \ P'`.
-/

@[expose] public section

namespace CoreLean.WilsonLoop.LatticePath

/-- `n` increasing steps of the direction `μ`. -/
def seg (μ : Fin 4) (n : ℕ) : List Step := List.replicate n (μ, true)

/-- `n` decreasing steps of the direction `μ`. -/
def down (μ : Fin 4) (n : ℕ) : List Step := List.replicate n (μ, false)

theorem walkEnd_seg_self (p : Pt) (μ : Fin 4) (n : ℕ) : walkEnd p (seg μ n) μ = p μ + n := by
  induction n generalizing p with
  | zero => simp [seg, walkEnd]
  | succ n ih =>
    have h := ih (p + e μ)
    simp only [seg, List.replicate_succ, walkEnd, stepTo, ite_true] at h ⊢
    rw [h, Pi.add_apply, e_self]; push_cast; ring

theorem walkEnd_seg_of_ne (p : Pt) {μ ν : Fin 4} (h : ν ≠ μ) (n : ℕ) : walkEnd p (seg μ n) ν = p ν := by
  induction n generalizing p with
  | zero => simp [seg, walkEnd]
  | succ n ih =>
    have h' := ih (p + e μ)
    simp only [seg, List.replicate_succ, walkEnd, stepTo, ite_true] at h' ⊢
    rw [h', Pi.add_apply, e_of_ne h, add_zero]

theorem walkEnd_down_self (p : Pt) (μ : Fin 4) (n : ℕ) : walkEnd p (down μ n) μ = p μ - n := by
  induction n generalizing p with
  | zero => simp [down, walkEnd]
  | succ n ih =>
    have h := ih (p - e μ)
    simp only [down, List.replicate_succ, walkEnd, stepTo, Bool.false_eq_true, ite_false] at h ⊢
    rw [h, Pi.sub_apply, e_self]; push_cast; ring

theorem walkEnd_down_of_ne (p : Pt) {μ ν : Fin 4} (h : ν ≠ μ) (n : ℕ) : walkEnd p (down μ n) ν = p ν := by
  induction n generalizing p with
  | zero => simp [down, walkEnd]
  | succ n ih =>
    have h' := ih (p - e μ)
    simp only [down, List.replicate_succ, walkEnd, stepTo, Bool.false_eq_true, ite_false] at h' ⊢
    rw [h', Pi.sub_apply, e_of_ne h, sub_zero]

theorem of_mem_verts_seg {p z : Pt} {μ : Fin 4} {n : ℕ} (h : z ∈ verts p (seg μ n)) :
    (∀ ν, ν ≠ μ → z ν = p ν) ∧ p μ ≤ z μ ∧ z μ ≤ p μ + n := by
  induction n generalizing p with
  | zero =>
    obtain rfl : z = p := by simpa [seg, verts] using h
    exact ⟨fun _ _ => rfl, le_rfl, by simp⟩
  | succ n ih =>
    simp only [seg, List.replicate_succ, verts, stepTo, ite_true, List.mem_cons] at h
    rcases h with rfl | h
    · exact ⟨fun _ _ => rfl, le_rfl, by push_cast; omega⟩
    · obtain ⟨h1, h2, h3⟩ := ih h
      rw [Pi.add_apply, e_self] at h2 h3
      refine ⟨fun ν hν => by rw [h1 ν hν, Pi.add_apply, e_of_ne hν, add_zero], by omega, by push_cast; omega⟩

theorem of_mem_verts_down {p z : Pt} {μ : Fin 4} {n : ℕ} (h : z ∈ verts p (down μ n)) :
    (∀ ν, ν ≠ μ → z ν = p ν) ∧ p μ - n ≤ z μ ∧ z μ ≤ p μ := by
  induction n generalizing p with
  | zero =>
    obtain rfl : z = p := by simpa [down, verts] using h
    exact ⟨fun _ _ => rfl, by simp, le_rfl⟩
  | succ n ih =>
    simp only [down, List.replicate_succ, verts, stepTo, Bool.false_eq_true, ite_false, List.mem_cons] at h
    rcases h with rfl | h
    · exact ⟨fun _ _ => rfl, by push_cast; omega, le_rfl⟩
    · obtain ⟨h1, h2, h3⟩ := ih h
      rw [Pi.sub_apply, e_self] at h2 h3
      refine ⟨fun ν hν => by rw [h1 ν hν, Pi.sub_apply, e_of_ne hν, sub_zero], by push_cast; omega, by omega⟩

/-- Two boxes `P = ∏ {a_μ, …, b_μ}` and `P' = ∏ {c_μ, …, d_μ}` with `a_μ < c_μ ≤ d_μ < b_μ`. -/
structure Boxes where
  /-- The first corner of `P`. -/
  a : Pt
  /-- The last corner of `P`. -/
  b : Pt
  /-- The first corner of `P'`. -/
  c : Pt
  /-- The last corner of `P'`. -/
  d : Pt
  hac : ∀ μ, a μ < c μ
  hcd : ∀ μ, c μ ≤ d μ
  hdb : ∀ μ, d μ < b μ

namespace Boxes

variable (B : Boxes)

/-- The points of `P \ P'`. -/
def Shell (x : Pt) : Prop := (∀ μ, B.a μ ≤ x μ ∧ x μ ≤ B.b μ) ∧ ∃ μ, x μ < B.c μ ∨ B.d μ < x μ

/-- The steps of the path `τ_x` (Core, `def:box-fluctuation`(ii)). -/
def steps (x : Pt) : List Step :=
  if x 0 ≤ B.c 0 then
    seg 3 (x 3 - B.a 3).toNat ++ (seg 2 (x 2 - B.a 2).toNat ++ (seg 1 (x 1 - B.a 1).toNat ++ seg 0 (x 0 - B.a 0).toNat))
  else
    seg 3 (x 3 - B.a 3).toNat ++ (seg 2 (x 2 - B.a 2).toNat ++ (seg 0 (B.b 0 - B.a 0).toNat ++
      (seg 1 (x 1 - B.a 1).toNat ++ down 0 (B.b 0 - x 0).toNat)))

/-- The path `τ_x` from the first corner of `P` to `x`. -/
def tau (x : Pt) : Path := walk B.a (B.steps x)

variable {B}

private theorem ends (p : Pt) (n : ℕ) :
    (∀ μ, walkEnd p (seg μ n) μ = p μ + n) ∧ (∀ μ ν, ν ≠ μ → walkEnd p (seg μ n) ν = p ν) ∧
      (∀ μ, walkEnd p (down μ n) μ = p μ - n) ∧ ∀ μ ν, ν ≠ μ → walkEnd p (down μ n) ν = p ν :=
  ⟨fun μ => walkEnd_seg_self p μ n, fun _ _ h => walkEnd_seg_of_ne p h n, fun μ => walkEnd_down_self p μ n,
    fun _ _ h => walkEnd_down_of_ne p h n⟩

theorem walkEnd_steps {x : Pt} (hx : ∀ μ, B.a μ ≤ x μ ∧ x μ ≤ B.b μ) : walkEnd B.a (B.steps x) = x := by
  have h0 := hx 0; have h1 := hx 1; have h2 := hx 2; have h3 := hx 3
  unfold steps
  split
  · funext μ
    fin_cases μ <;> simp [walkEnd_append, ends] <;> omega
  · funext μ
    fin_cases μ <;> simp [walkEnd_append, ends] <;> omega

/-- **The paths `τ_x` stay in `P \ P'`** (Core, the proof of `lem:box-extension`). -/
theorem shell_of_mem_verts {x z : Pt} (hx : B.Shell x) (hz : z ∈ verts B.a (B.steps x)) : B.Shell z := by
  obtain ⟨hb, μ, hμ⟩ := hx
  have h0 := hb 0; have h1 := hb 1; have h2 := hb 2; have h3 := hb 3
  have a0 := B.hac 0; have a1 := B.hac 1; have a2 := B.hac 2; have a3 := B.hac 3
  have c0 := B.hcd 0; have c1 := B.hcd 1; have c2 := B.hcd 2; have c3 := B.hcd 3
  have d0 := B.hdb 0; have d1 := B.hdb 1; have d2 := B.hdb 2; have d3 := B.hdb 3
  have key : (∀ ν, B.a ν ≤ z ν ∧ z ν ≤ B.b ν) ∧
      (z 0 < B.c 0 ∨ B.d 0 < z 0 ∨ z 1 < B.c 1 ∨ B.d 1 < z 1 ∨ z 2 < B.c 2 ∨ B.d 2 < z 2 ∨ z 3 < B.c 3 ∨ B.d 3 < z 3) := by
    have hμ' : x 0 < B.c 0 ∨ B.d 0 < x 0 ∨ x 1 < B.c 1 ∨ B.d 1 < x 1 ∨ x 2 < B.c 2 ∨ B.d 2 < x 2 ∨ x 3 < B.c 3 ∨ B.d 3 < x 3 := by
      fin_cases μ <;> simp at hμ <;> omega
    unfold steps at hz
    split at hz
    · simp only [mem_verts_append] at hz
      rcases hz with hz | hz | hz | hz <;> obtain ⟨e1, e2, e3⟩ := of_mem_verts_seg hz
      · have k0 := e1 0 (by decide); have k1 := e1 1 (by decide); have k2 := e1 2 (by decide)
        exact ⟨fun ν => by fin_cases ν <;> simp <;> omega, by omega⟩
      · have k0 := e1 0 (by decide); have k1 := e1 1 (by decide); have k2 := e1 3 (by decide)
        simp [ends] at k0 k1 k2 e2 e3
        exact ⟨fun ν => by fin_cases ν <;> simp <;> omega, by omega⟩
      · have k0 := e1 0 (by decide); have k1 := e1 2 (by decide); have k2 := e1 3 (by decide)
        simp [ends] at k0 k1 k2 e2 e3
        exact ⟨fun ν => by fin_cases ν <;> simp <;> omega, by omega⟩
      · have k0 := e1 1 (by decide); have k1 := e1 2 (by decide); have k2 := e1 3 (by decide)
        simp [ends] at k0 k1 k2 e2 e3
        exact ⟨fun ν => by fin_cases ν <;> simp <;> omega, by omega⟩
    · simp only [mem_verts_append] at hz
      rcases hz with hz | hz | hz | hz | hz
      · obtain ⟨e1, e2, e3⟩ := of_mem_verts_seg hz
        have k0 := e1 0 (by decide); have k1 := e1 1 (by decide); have k2 := e1 2 (by decide)
        exact ⟨fun ν => by fin_cases ν <;> simp <;> omega, by omega⟩
      · obtain ⟨e1, e2, e3⟩ := of_mem_verts_seg hz
        have k0 := e1 0 (by decide); have k1 := e1 1 (by decide); have k2 := e1 3 (by decide)
        simp [ends] at k0 k1 k2 e2 e3
        exact ⟨fun ν => by fin_cases ν <;> simp <;> omega, by omega⟩
      · obtain ⟨e1, e2, e3⟩ := of_mem_verts_seg hz
        have k0 := e1 1 (by decide); have k1 := e1 2 (by decide); have k2 := e1 3 (by decide)
        simp [ends] at k0 k1 k2 e2 e3
        exact ⟨fun ν => by fin_cases ν <;> simp <;> omega, by omega⟩
      · obtain ⟨e1, e2, e3⟩ := of_mem_verts_seg hz
        have k0 := e1 0 (by decide); have k1 := e1 2 (by decide); have k2 := e1 3 (by decide)
        simp [ends] at k0 k1 k2 e2 e3
        exact ⟨fun ν => by fin_cases ν <;> simp <;> omega, by omega⟩
      · obtain ⟨e1, e2, e3⟩ := of_mem_verts_down hz
        have k0 := e1 1 (by decide); have k1 := e1 2 (by decide); have k2 := e1 3 (by decide)
        simp [ends] at k0 k1 k2 e2 e3
        exact ⟨fun ν => by fin_cases ν <;> simp <;> omega, by omega⟩
  refine ⟨key.1, ?_⟩
  rcases key.2 with h | h | h | h | h | h | h | h
  exacts [⟨0, .inl h⟩, ⟨0, .inr h⟩, ⟨1, .inl h⟩, ⟨1, .inr h⟩, ⟨2, .inl h⟩, ⟨2, .inr h⟩, ⟨3, .inl h⟩, ⟨3, .inr h⟩]

end Boxes

end CoreLean.WilsonLoop.LatticePath
