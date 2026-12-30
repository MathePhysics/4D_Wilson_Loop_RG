module

public import CoreLean.WilsonLoop.Core.AssignedTermSum
public import CoreLean.WilsonLoop.Core.CellFineField

/-!
# The exponential bound on an assigned function

Core, `cor:assigned-terms`(iii). At a fixed domain the terms are indexed by their
old or new labels and their outer triples. The estimate uses the count of the old
bounds with the remaining domain rate, before the summation over triples.
-/

@[expose] public section

open Finset Real
open scoped Classical Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Cubes CubeGrid

variable {C : CubeSystem} {n : ℕ}

/-- The two families of regular terms at the current scale are counted by their
base points. Each pair is counted at the unique cube of its base point. -/
theorem Label.sum_assigned_baseDomains_le (ℓ : Label C n)
    (Y : Finset (C.pi n ℓ.ord_le).Idx)
    (I : Finset ((C.cells n ℓ.ord_le).Idx × Finset (C.pi n ℓ.ord_le).Idx))
    (hI : ∀ p ∈ I, p.2 ∈ ℓ.baseDomains ℓ.ord_le p.1) :
    ∑ p ∈ I with p.2 ⊆ Y, exp (-(kappaC * (C.pi n ℓ.ord_le).linSize p.2)) ≤
      #Y * ((C.M : ℝ) ^ 4 * PolymerGrid.D7) := by
  let g := C.pi n ℓ.ord_le
  let c := C.cells n ℓ.ord_le
  let key := fun p : c.Idx × Finset g.Idx ↦ g.cubeOf (c.centre p.1)
  have hkey : ∀ p ∈ I.filter (fun p ↦ p.2 ⊆ Y), key p ∈ Y := by
    intro p hp
    obtain ⟨hi, hy⟩ := mem_filter.1 hp
    exact hy (mem_unionSites.1 (mem_pointsIn.1 (mem_filter.1 (hI p hi)).2.1))
  rw [← sum_fiberwise_of_maps_to hkey, ← nsmul_eq_mul, ← sum_const]
  refine sum_le_sum fun b _ ↦ sum_cellPairs_exp_le ℓ.ord_le le_rfl (b := b) ?_
  intro p hp
  obtain ⟨hp', he⟩ := mem_filter.1 hp
  obtain ⟨h₁, h₂, _⟩ := mem_filter.1 (hI p (mem_filter.1 hp').1)
  exact ⟨h₁, h₂, mem_pointsIn.2 (mem_sites.2 he)⟩


/-- A bound per connected set gives the count required below. One factor of
`exp (d(Y))` is available for the marked cubes of body expansions. -/
theorem CubeGrid.assigned_cost_le {n : ℕ} [NeZero n] {g : CubeGrid n}
    {ι : Type*} {I : Finset ι} {B : ι → Finset g.Idx} {M : ι → ℝ} {Y : Finset g.Idx}
    {H : ℝ} (hY : IsConn Y) (hH : 0 ≤ H) (hb : ∀ i ∈ I, IsConn (B i))
    (hm : ∀ P ∈ domains g.num, P ⊆ Y → ∑ i ∈ I with B i = P, M i ≤ H * exp (g.linSize Y)) :
    ∑ i ∈ I with B i ⊆ Y, M i * exp (-(kappaC * g.linSize (B i))) ≤
      (H * 2 ^ 9 * PolymerGrid.D7) * exp (2 * g.linSize Y) := by
  have hD := PolymerGrid.D7_pos
  refine (g.sum_assigned_terms_le Y _ B M (mul_nonneg hH (exp_pos (g.linSize Y)).le)
    (fun i hi ↦ ⟨hb i (mem_filter.1 hi).1, (mem_filter.1 hi).2⟩) ?_).trans ?_
  swap
  · have h := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (card_le_exp_linSize hY) hD.le)
        (mul_nonneg hH (exp_pos (g.linSize Y)).le)
    refine h.trans_eq ?_
    rw [two_mul, exp_add]
    ring
  · intro P hp hsub
    have he : ((I.filter fun i ↦ B i ⊆ Y).filter fun i ↦ B i = P) =
        I.filter (fun i ↦ B i = P) := by
      ext i
      simp only [mem_filter]
      exact ⟨fun h ↦ ⟨h.1.1, h.2⟩, fun h ↦ ⟨⟨h.1, h.2.symm ▸ hsub⟩, h.2⟩⟩
    rw [he]
    exact hm P hp hsub

namespace StepFrame

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]
  {t : FormedTerm C G n} {ρ : t.1.label.RChoice} {ι β : Type*}

omit [NeZero N] in
/-- **The estimate on the actual assigned sum**. Here `M i` and `kT i` are the
prefactor and rate of the term before division. The empty triple has the lower
bound `d` on the size of the term. For a term with no empty triple this condition
is vacuous. The count `hcost` concerns only unexpanded terms. -/
theorem norm_assignedRest_le {Y : Finset (C.pi n t.1.label.ord_le).Idx}
    (hY : Y ∈ restDomains ρ) (hR : 180 ≤ C.R n)
    {a k k₁ d H : ℝ} (hk : 0 ≤ k + 3) (ha : 0 ≤ a)
    (h₁ : 420 * (k + 3) + 2 * a ≤ k₁ - 1) (ha' : 3 * 2 ^ 9 * exp (-a) ≤ 1)
    (I : Finset ι) (K : Finset β) (u : ι × β → AssignedIndex (C.pi n t.1.label.ord_le).num)
    (v : ι × β → ℂ) (B : ι → Finset (C.pi n t.1.label.ord_le).Idx)
    (σ : β → ℕ → Finset (C.pi n t.1.label.ord_le).Idx) (q : ι × β → ℕ)
    (M kT : ι → ℝ) (hM : ∀ i ∈ I, 0 ≤ M i) (hT : ∀ i ∈ I, k + kappaC + 4 ≤ kT i)
    (hinj : Set.InjOn (fun j ↦ (σ j 0, σ j 1, σ j 2)) ↑K)
    (hcost : ∑ i ∈ I with B i ⊆ Y,
      M i * exp (-(kappaC * (C.pi n t.1.label.ord_le).linSize (B i))) ≤
        H * exp (2 * (C.pi n t.1.label.ord_le).linSize Y))
    (hv : ∀ i ∈ I, ∀ j ∈ K, let X := fun X : ρ.treated ↦ X.val
      let J := t.1.label.pieceSources ρ.treated
      let g := C.pi n t.1.label.ord_le
      (∀ l, ¬(u (i, j)).original X ⊆ assignedBodies ρ l) →
      (u (i, j)).weight X J (C.R n) Y ≠ 0 → v (i, j) ≠ 0 →
      (u (i, j)).CanLink X J (C.R n) ∧ (u (i, j)).CountsAt g X J Y (B i) (σ j) (q (i, j)) ∧
      ((∀ l < 3, σ j l = ∅) → d ≤ g.linSize (B i)) ∧
      ‖v (i, j)‖ ≤ M i * exp (-(kT i) * g.linSize (B i)) * exp (-(k₁ - 1) * q (i, j))) :
    ‖assignedRest ρ (I ×ˢ K) u v Y‖ ≤
      H * (exp (-d) + exp (-a * (C.R n - 1 : ℕ))) * exp 1 *
        exp (-k * (C.pi n t.1.label.ord_le).linSize Y) := by
  let g := C.pi n t.1.label.ord_le
  let X := fun X : ρ.treated ↦ X.val
  let J := t.1.label.pieceSources ρ.treated
  let W := exp (-d) + exp (-a * (C.R n - 1 : ℕ))
  let E := exp (-(k + 3) * g.linSize Y)
  let F := fun i j ↦ if ∀ l, ¬(u (i, j)).original X ⊆ assignedBodies ρ l then
    ((u (i, j)).weight X J (C.R n) Y : ℂ) * (u (i, j)).signedValue (v (i, j)) else 0
  have hc : IsConn Y := mem_domains.1 (mem_filter.1 hY).1
  have hF (i) (hi : i ∈ I) (j) (hj : j ∈ K) (hne : F i j ≠ 0) :
      B i ⊆ Y ∧ (∀ l < 3, σ j l ⊆ Y) ∧ ‖F i j‖ ≤
        M i * W * exp (-(kappaC * g.linSize (B i))) * E *
        (exp (-a) ^ #(σ j 0) * exp (-a) ^ #(σ j 1) * exp (-a) ^ #(σ j 2)) := by
    unfold F at hne ⊢
    split at hne
    next hout =>
      rw [ite_eq_left hout]
      have hw : (u (i, j)).weight X J (C.R n) Y ≠ 0 := fun he ↦
        hne (by rw [he, Complex.ofReal_zero, zero_mul])
      have hz : v (i, j) ≠ 0 := by
        intro he
        apply hne
        rw [he]
        cases u (i, j) <;> simp [AssignedIndex.signedValue]
      obtain ⟨hl, hq, hd, hb⟩ := hv i hi j hj hout hw hz
      exact ⟨(AssignedIndex.assigned_size hR hl hq hw).2.1,
        AssignedIndex.norm_assigned_mul_le hR hl hq (hM i hi) hk (hT i hi) ha h₁ hd hb hw⟩
    exact (hne rfl).elim
  unfold assignedRest AssignedIndex.assignedValue
  rw [sum_filter, sum_product]
  change ‖∑ i ∈ I, ∑ j ∈ K, F i j‖ ≤ _
  rw [← sum_filter_of_ne (p := fun i ↦ B i ⊆ Y) (fun i hi hne ↦ by
    by_contra hn
    exact hne (sum_eq_zero fun j hj ↦ by_contra fun h ↦ hn (hF i hi j hj h).1))]
  refine (norm_sum_le _ _).trans ((sum_le_sum fun i hi ↦
    norm_sum_assigned_triples_le hc ha' K (F i) σ
      (show 0 ≤ M i * W * exp (-(kappaC * g.linSize (B i))) * E by
        have := hM i (mem_filter.1 hi).1
        unfold W E
        positivity) hinj (fun j hj h ↦ (hF i (mem_filter.1 hi).1 j hj h).2)).trans ?_)
  simp only [mul_right_comm (M _) W, ← sum_mul]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hcost (show 0 ≤ W by unfold W; positivity))
      (show 0 ≤ E from (exp_pos _).le)) (exp_pos _).le).trans_eq ?_
  unfold E
  have he : exp (2 * g.linSize Y) * exp (-(k + 3) * g.linSize Y) *
      exp (1 + g.linSize Y) = exp 1 * exp (-k * g.linSize Y) := by
    rw [← exp_add, ← exp_add, ← exp_add]
    congr 1
    ring
  change H * exp (2 * g.linSize Y) * W * exp (-(k + 3) * g.linSize Y) *
    exp (1 + g.linSize Y) = H * W * exp 1 * exp (-k * g.linSize Y)
  rw [mul_assoc (H * W), ← he]
  ring

end StepFrame

end CoreLean.WilsonLoop

end
