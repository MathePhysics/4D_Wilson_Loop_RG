module

public import CoreLean.WilsonLoop.Core.TwoBoxSeam

/-!
# The loops of a tree of two boxes (Core, `lem:tree-loops`)

For a path `π` of bonds of `P \ P'` from `x` to `x'`, monotone in each coordinate, with `ℓ` bonds of which `s` are seam bonds, the closed path
`τ_x π τ_{x'}⁻¹` is filled by a family of at most `4K(ℓ - s) + 5K²s` plaquettes of `P \ P'`, in which every plaquette occurs at most `4 + s` times
(`LatticePath.Boxes.exists_isFilling_path`). The two clauses of the statement on gauge fields and on functions with values in `𝔤` are the images of this identity
of the free group under the homomorphisms which they define (`LatticePath.IsFilling.exists_lift_eq`, `LatticePath.IsFilling.exists_sum_eq`).
-/

@[expose] public section

namespace CoreLean.WilsonLoop.LatticePath

namespace Boxes

variable (B : Boxes)

/-- The number of the seam bonds of the path from `x` with the steps `l`: the bonds `(y, y + e₀)` with `y₀ = y₀⁻`. -/
def seams : Pt → List Step → ℕ
  | _, [] => 0
  | x, s :: l => (if s.1 = 0 ∧ stepBase x s 0 = B.c 0 then 1 else 0) + seams (stepTo x s) l

theorem seams_le (x : Pt) (l : List Step) : B.seams x l ≤ l.length := by
  induction l generalizing x with
  | nil => simp [seams]
  | cons s l ih =>
    have := ih (stepTo x s)
    simp only [seams, List.length_cons]
    split <;> omega

variable {B}

/-- The closed path of one step, in either direction. -/
theorem exists_isFilling_step {K : ℕ} (hK : ∀ ν, B.b ν - B.a ν < K) {x : Pt} {s : Step} (hx : B.Shell x) (hx' : B.Shell (stepTo x s)) :
    ∃ F : Multiset Plq, IsFilling (B.tau x * stepBd x s * (B.tau (stepTo x s))⁻¹) F ∧
      F.card ≤ (if s.1 = 0 ∧ stepBase x s 0 = B.c 0 then 5 * K ^ 2 else 4 * K) ∧ (∀ q ∈ F, q.In B.Shell) ∧
      ∀ q, F.count q ≤ (if s.1 = 0 ∧ stepBase x s 0 = B.c 0 then 1 else 0) +
        if (q.1.1 = s.1 ∨ q.1.2 = s.1) ∧ q.2 s.1 = stepBase x s s.1 then 2 else 0 := by
  obtain ⟨μ, σ⟩ := s
  -- the increasing step
  have up : ∀ y, B.Shell y → B.Shell (y + e μ) → ∃ F : Multiset Plq, IsFilling (B.tau y * bd μ y * (B.tau (y + e μ))⁻¹) F ∧
      F.card ≤ (if μ = 0 ∧ y 0 = B.c 0 then 5 * K ^ 2 else 4 * K) ∧ (∀ q ∈ F, q.In B.Shell) ∧
      ∀ q, F.count q ≤ (if μ = 0 ∧ y 0 = B.c 0 then 1 else 0) + if (q.1.1 = μ ∨ q.1.2 = μ) ∧ q.2 μ = y μ then 2 else 0 := by
    intro y hy hy'
    by_cases hs : μ = 0 ∧ y 0 = B.c 0
    · obtain ⟨rfl, h0⟩ := hs
      obtain ⟨F, h1, h2, h3, h4⟩ := exists_isFilling_seam hK hy h0
      refine ⟨F, h1, by rwa [ite_eq_left ⟨rfl, h0⟩], h3, fun q => ?_⟩
      rw [ite_eq_left ⟨rfl, h0⟩]
      exact (h4 q).trans (Nat.le_add_right _ _)
    · obtain ⟨F, h1, h2, h3, h4⟩ := exists_isFilling_bond hK hy hy' hs
      refine ⟨F, h1, by rwa [ite_eq_right hs], h3, fun q => ?_⟩
      rw [ite_eq_right hs, zero_add]
      exact h4 q
  cases σ
  · simp only [stepTo, stepBase, stepBd, Bool.false_eq_true, ite_false] at hx' ⊢
    obtain ⟨F, h1, h2⟩ := up (x - e μ) hx' (by rwa [sub_add_cancel])
    refine ⟨F, h1.inv.congr ?_ rfl, h2⟩
    rw [sub_add_cancel]; group
  · simp only [stepTo, stepBase, stepBd, ite_true] at hx' ⊢
    exact up x hx hx'

/-- **The loops of a tree of two boxes** (Core, `lem:tree-loops`). Let `P` have at most `K` points on a side, and let `π` be a path in `P \ P'` from `x`
with the steps `l`, monotone in each coordinate. The closed path `τ_x π τ_{x'}⁻¹` is filled by a family of at most `4K(ℓ - s) + 5K²s` plaquettes of
`P \ P'`, in which every plaquette occurs at most `4 + s` times. -/
theorem exists_isFilling_path {K : ℕ} (hK : ∀ ν, B.b ν - B.a ν < K) (x : Pt) (l : List Step) (hl : ∀ y ∈ verts x l, B.Shell y)
    {σ : Fin 4 → Bool} (hσ : ∀ s ∈ l, s.2 = σ s.1) :
    ∃ F : Multiset Plq, IsFilling (B.tau x * walk x l * (B.tau (walkEnd x l))⁻¹) F ∧
      F.card ≤ 4 * K * (l.length - B.seams x l) + 5 * K ^ 2 * B.seams x l ∧ (∀ q ∈ F, q.In B.Shell) ∧ ∀ q, F.count q ≤ 4 + B.seams x l := by
  -- the coordinate `ν` of `q` is still ahead of the path
  let ahead : Pt → Plq → Fin 4 → Prop := fun x q ν => if σ ν then x ν ≤ q.2 ν else q.2 ν < x ν
  classical
  have main : ∀ (l : List Step) (x : Pt), (∀ y ∈ verts x l, B.Shell y) → (∀ s ∈ l, s.2 = σ s.1) →
      ∃ F : Multiset Plq, IsFilling (B.tau x * walk x l * (B.tau (walkEnd x l))⁻¹) F ∧
        F.card ≤ 4 * K * (l.length - B.seams x l) + 5 * K ^ 2 * B.seams x l ∧ (∀ q ∈ F, q.In B.Shell) ∧
        ∀ q, F.count q ≤ B.seams x l + ((if ahead x q q.1.1 then 2 else 0) + if ahead x q q.1.2 then 2 else 0) := by
    intro l
    induction l with
    | nil => exact fun x _ _ => ⟨0, IsFilling.one.congr (by simp [walk, walkEnd]) rfl, by simp, by simp, by simp⟩
    | cons s l ih =>
      intro x hl hσ
      simp only [verts, List.mem_cons, forall_eq_or_imp] at hl
      simp only [List.mem_cons, forall_eq_or_imp] at hσ
      obtain ⟨F, h1, h2, h3, h4⟩ := exists_isFilling_step hK hl.1 (hl.2 _ (mem_verts_self _ _))
      obtain ⟨F', h1', h2', h3', h4'⟩ := ih (stepTo x s) hl.2 hσ.2
      have hle := B.seams_le (stepTo x s) l
      refine ⟨F + F', (h1.mul h1').congr (by simp only [walk, walkEnd]; group) rfl, ?_, fun q hq => (Multiset.mem_add.1 hq).elim (h3 q) (h3' q),
        fun q => ?_⟩
      · rw [Multiset.card_add]
        simp only [seams, List.length_cons]
        split_ifs at h2 ⊢
        · rw [show l.length + 1 - (1 + B.seams (stepTo x s) l) = l.length - B.seams (stepTo x s) l by omega, Nat.mul_add]
          omega
        · rw [show l.length + 1 - (0 + B.seams (stepTo x s) l) = l.length - B.seams (stepTo x s) l + 1 by omega, Nat.mul_add, zero_add]
          omega
      · have k1 := h4 q
        have k2 := h4' q
        -- a step of the direction `ν` passes one level of the coordinate `ν`, and leaves the other coordinates
        have pass : ∀ ν, (if ahead (stepTo x s) q ν then 2 else 0) + (if ν = s.1 ∧ q.2 s.1 = stepBase x s s.1 then 2 else 0) ≤
            if ahead x q ν then 2 else 0 := by
          intro ν
          obtain ⟨μ, τ⟩ := s
          obtain rfl : τ = σ μ := hσ.1
          by_cases hν : ν = μ
          · subst hν
            simp only [ahead, stepTo, stepBase]
            cases σ ν
            · simp only [Bool.false_eq_true, ite_false, Pi.sub_apply, e_self, true_and]
              split_ifs <;> omega
            · simp only [ite_true, Pi.add_apply, e_self, true_and]
              split_ifs <;> omega
          · have hx : stepTo x (μ, σ μ) ν = x ν := by
              simp only [stepTo]; split
              · rw [Pi.add_apply, e_of_ne hν, add_zero]
              · rw [Pi.sub_apply, e_of_ne hν, sub_zero]
            have e0 : (if ν = μ ∧ q.2 μ = stepBase x (μ, σ μ) μ then 2 else 0) = 0 := ite_eq_right fun h => hν h.1
            refine (Nat.add_le_add_left e0.le _).trans ?_
            rw [add_zero]
            exact ite_le_ite (fun h => by simpa only [ahead, hx] using h) 2
        have p1 := pass q.1.1
        have p2 := pass q.1.2
        have hor : (if (q.1.1 = s.1 ∨ q.1.2 = s.1) ∧ q.2 s.1 = stepBase x s s.1 then 2 else 0) ≤
            (if q.1.1 = s.1 ∧ q.2 s.1 = stepBase x s s.1 then 2 else 0) + if q.1.2 = s.1 ∧ q.2 s.1 = stepBase x s s.1 then 2 else 0 := by
          by_cases h : q.2 s.1 = stepBase x s s.1 <;> by_cases h1 : q.1.1 = s.1 <;> by_cases h2 : q.1.2 = s.1 <;> simp [h, h1, h2]
        rw [Multiset.count_add]
        simp only [seams]
        omega
  obtain ⟨F, h1, h2, h3, h4⟩ := main l x hl hσ
  refine ⟨F, h1, h2, h3, fun q => (h4 q).trans ?_⟩
  split_ifs <;> omega

end Boxes

/-- **The sum of a function along a filled path** is a sum of the values `±(dB)(p)` over the plaquettes, one for each member of the family. -/
theorem IsFilling.exists_sum_eq {A : Type*} [AddCommGroup A] (β : Fin 4 × Pt → A) {g : Path} {F : Multiset Plq} (hg : IsFilling g F) :
    ∃ l : List (Bool × Plq), ((l.map Prod.snd : List Plq) : Multiset Plq) = F ∧
      Multiplicative.toAdd (FreeGroup.lift (fun b => Multiplicative.ofAdd (β b)) g) =
        (l.map fun q => (if q.1 then (1 : ℤ) else -1) • (β (q.2.1.1, q.2.2) + β (q.2.1.2, q.2.2 + e q.2.1.1) -
          β (q.2.1.1, q.2.2 + e q.2.1.2) - β (q.2.1.2, q.2.2))).sum := by
  obtain ⟨l, rfl, rfl⟩ := hg
  refine ⟨l.map Prod.snd, by rw [List.map_map]; rfl, ?_⟩
  induction l with
  | nil => simp
  | cons q l ih =>
    rw [List.map_cons, List.prod_cons, map_mul, toAdd_mul, ih, List.map_cons, List.map_cons, List.sum_cons]
    congr 1
    rcases q with ⟨a, _ | _, p⟩ <;> simp [conjBdry, bdry, bd] <;> abel

end CoreLean.WilsonLoop.LatticePath
