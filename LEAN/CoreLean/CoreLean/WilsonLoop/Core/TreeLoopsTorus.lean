module

public import CoreLean.WilsonLoop.Core.ShellForest
public import CoreLean.WilsonLoop.Core.TreeLoops

/-!
# The loops of the tree of two boxes on the torus

The tree of a pair of boxes on the torus is the set of bonds `shellTree` (Core, `def:box-fluctuation`(ii)). This file carries the paths `τ_x` and the
fillings of their closed paths (Core, `lem:tree-loops`; `LatticePath.Boxes.exists_isFilling_path`) from `ℤ⁴` to the torus.

* `LatticePath.Boxes.isTreeBond_of_mem_bonds`: the bonds of the paths `τ_x` satisfy the rule of the tree.
* `LatticePath.shellBoxes`, `LatticePath.proj`: a pair of boxes on the torus in the coordinates relative to the corner of the outer box.
* `LatticePath.mem_shellTree_of_mem_bonds`: the bonds of `τ_x` are bonds of `shellTree`, so that two fields which agree on the tree have the same transport
  along `τ_x` (`LatticePath.lift_walk_congr`).
* `LatticePath.IsFilling.norm_lift_sub_one_le`: the holonomy of a filled path differs from `1` by at most the sum of the deviations of the plaquettes.
* `LatticePath.norm_lift_walk_mul_inv_sub_one_le`: two fields which agree on the tree of the two boxes.
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator

namespace CoreLean.WilsonLoop.LatticePath

/-! ### The bonds of a path -/

/-- The bonds of the path from `x` with the steps `l`. -/
def bonds : Pt → List Step → List (Fin 4 × Pt)
  | _, [] => []
  | x, s :: l => (s.1, stepBase x s) :: bonds (stepTo x s) l

theorem mem_bonds_append {x : Pt} {l l' : List Step} {b : Fin 4 × Pt} : b ∈ bonds x (l ++ l') ↔ b ∈ bonds x l ∨ b ∈ bonds (walkEnd x l) l' := by
  induction l generalizing x with
  | nil => simp [bonds, walkEnd]
  | cons s l ih => simp only [List.cons_append, bonds, List.mem_cons, ih, walkEnd, or_assoc]

theorem mem_verts_of_mem_bonds {x : Pt} {l : List Step} {b : Fin 4 × Pt} (h : b ∈ bonds x l) : b.2 ∈ verts x l ∧ b.2 + e b.1 ∈ verts x l := by
  induction l generalizing x with
  | nil => simp [bonds] at h
  | cons s l ih =>
    simp only [bonds, List.mem_cons] at h
    rcases h with rfl | h
    · exact stepBase_mem x s (· ∈ verts x (s :: l)) (mem_verts_self _ _) (List.mem_cons_of_mem _ (mem_verts_self _ _))
    · exact ⟨List.mem_cons_of_mem _ (ih h).1, List.mem_cons_of_mem _ (ih h).2⟩

theorem walkEnd_mem_verts (x : Pt) (l : List Step) : walkEnd x l ∈ verts x l := by
  have h := mem_verts_append (x := x) (z := walkEnd x l) (l := l) (l' := [])
  rw [List.append_nil] at h
  exact h.2 (.inr (mem_verts_self _ _))

/-- Two fields which agree on the bonds of a path have the same transport along it. -/
theorem lift_walk_congr {H : Type*} [Group H] {V W : Fin 4 × Pt → H} {x : Pt} {l : List Step} (h : ∀ b ∈ bonds x l, V b = W b) :
    FreeGroup.lift V (walk x l) = FreeGroup.lift W (walk x l) := by
  induction l generalizing x with
  | nil => simp [walk]
  | cons s l ih =>
    simp only [bonds, List.mem_cons, forall_eq_or_imp] at h
    rw [walk, map_mul, map_mul, ih h.2]
    congr 1
    obtain ⟨μ, _ | _⟩ := s <;> simpa [stepBd, bd, stepBase] using h.1

theorem of_mem_bonds_seg {p : Pt} {μ : Fin 4} {n : ℕ} {b : Fin 4 × Pt} (h : b ∈ bonds p (seg μ n)) :
    b.1 = μ ∧ (∀ ν, ν ≠ μ → b.2 ν = p ν) ∧ p μ ≤ b.2 μ ∧ b.2 μ < p μ + n := by
  have hμ : b.1 = μ := by
    clear * - h
    induction n generalizing p with
    | zero => simp [seg, bonds] at h
    | succ n ih =>
      simp only [seg, List.replicate_succ, bonds, List.mem_cons] at h
      rcases h with rfl | h
      · rfl
      · exact ih h
  obtain ⟨h1, h2⟩ := mem_verts_of_mem_bonds h
  obtain ⟨a1, a2, -⟩ := of_mem_verts_seg h1
  obtain ⟨-, -, b3⟩ := of_mem_verts_seg h2
  rw [hμ, Pi.add_apply, e_self] at b3
  exact ⟨hμ, a1, a2, by omega⟩

theorem of_mem_bonds_down {p : Pt} {μ : Fin 4} {n : ℕ} {b : Fin 4 × Pt} (h : b ∈ bonds p (down μ n)) :
    b.1 = μ ∧ (∀ ν, ν ≠ μ → b.2 ν = p ν) ∧ p μ - n ≤ b.2 μ ∧ b.2 μ < p μ := by
  have hμ : b.1 = μ := by
    clear * - h
    induction n generalizing p with
    | zero => simp [down, bonds] at h
    | succ n ih =>
      simp only [down, List.replicate_succ, bonds, List.mem_cons] at h
      rcases h with rfl | h
      · rfl
      · exact ih h
  obtain ⟨h1, h2⟩ := mem_verts_of_mem_bonds h
  obtain ⟨a1, a2, -⟩ := of_mem_verts_down h1
  obtain ⟨-, -, b3⟩ := of_mem_verts_down h2
  rw [hμ, Pi.add_apply, e_self] at b3
  exact ⟨hμ, a1, a2, by omega⟩

namespace Boxes

variable (B : Boxes)

/-- The rule of the tree of `(P, P')` for a bond, besides the condition that its ends lie in `P \ P'` (`mem_shellTree_box_iff`). -/
def IsTreeBond (b : Fin 4 × Pt) : Prop :=
  ((∀ ν < b.1, b.2 ν = B.a ν) ∨ (b.1 = 1 ∧ b.2 0 = B.b 0)) ∧ ¬ (b.1 = 0 ∧ B.a 1 < b.2 1 ∧ b.2 0 = B.c 0)

variable {B}

/-- **The bonds of the paths `τ_x` satisfy the rule of the tree.** -/
theorem isTreeBond_of_mem_bonds {x : Pt} (hx : B.Shell x) {b : Fin 4 × Pt} (hb : b ∈ bonds B.a (B.steps x)) :
    B.IsTreeBond b ∧ B.Shell b.2 ∧ B.Shell (b.2 + e b.1) := by
  refine ⟨?_, shell_of_mem_verts hx (mem_verts_of_mem_bonds hb).1, shell_of_mem_verts hx (mem_verts_of_mem_bonds hb).2⟩
  have h0 := hx.1 0
  have a0 := B.hac 0
  have c0 := B.hcd 0
  have d0 := B.hdb 0
  have s0 := fun (p : Pt) (n : ℕ) => walkEnd_seg_of_ne p (show (0 : Fin 4) ≠ 3 by decide) n
  have s1 := fun (p : Pt) (n : ℕ) => walkEnd_seg_of_ne p (show (0 : Fin 4) ≠ 2 by decide) n
  have s2 := fun (p : Pt) (n : ℕ) => walkEnd_seg_of_ne p (show (0 : Fin 4) ≠ 1 by decide) n
  have t0 := fun (p : Pt) (n : ℕ) => walkEnd_seg_of_ne p (show (1 : Fin 4) ≠ 3 by decide) n
  have t1 := fun (p : Pt) (n : ℕ) => walkEnd_seg_of_ne p (show (1 : Fin 4) ≠ 2 by decide) n
  -- a bond of the direction `3`, `2`, `1` with the lower coordinates of the corner
  have low : ∀ μ : Fin 4, b.1 = μ → (∀ ν < μ, b.2 ν = B.a ν) → (μ = 0 → ¬ (B.a 1 < b.2 1 ∧ b.2 0 = B.c 0)) → B.IsTreeBond b :=
    fun μ hμ h h' => ⟨.inl (hμ ▸ h), fun k => h' (hμ.symm.trans k.1) k.2⟩
  have l3 : ∀ ν : Fin 4, ν < 3 → ν = 0 ∨ ν = 1 ∨ ν = 2 := by decide
  have l2 : ∀ ν : Fin 4, ν < 2 → ν = 0 ∨ ν = 1 := by decide
  have l1 : ∀ ν : Fin 4, ν < 1 → ν = 0 := by decide
  have l0 : ∀ ν : Fin 4, ¬ ν < 0 := by decide
  unfold steps at hb
  split at hb
  · simp only [mem_bonds_append] at hb
    rcases hb with hb | hb | hb | hb <;> obtain ⟨e1, e2, e3, e4⟩ := of_mem_bonds_seg hb
    · refine low 3 e1 (fun ν hν => ?_) (fun h => absurd h (by decide))
      rcases l3 ν hν with rfl | rfl | rfl <;> exact e2 _ (by decide)
    · refine low 2 e1 (fun ν hν => ?_) (fun h => absurd h (by decide))
      rcases l2 ν hν with rfl | rfl
      · rw [e2 _ (by decide), s0]
      · rw [e2 _ (by decide), t0]
    · refine low 1 e1 (fun ν hν => ?_) (fun h => absurd h (by decide))
      rcases l1 ν hν with rfl
      rw [e2 _ (by decide), s1, s0]
    · refine low 0 e1 (fun ν hν => absurd hν (l0 ν)) fun _ h => ?_
      rw [s2, s1, s0] at e4
      omega
  · simp only [mem_bonds_append] at hb
    rcases hb with hb | hb | hb | hb | hb
    · obtain ⟨e1, e2, e3, e4⟩ := of_mem_bonds_seg hb
      refine low 3 e1 (fun ν hν => ?_) (fun h => absurd h (by decide))
      rcases l3 ν hν with rfl | rfl | rfl <;> exact e2 _ (by decide)
    · obtain ⟨e1, e2, e3, e4⟩ := of_mem_bonds_seg hb
      refine low 2 e1 (fun ν hν => ?_) (fun h => absurd h (by decide))
      rcases l2 ν hν with rfl | rfl
      · rw [e2 _ (by decide), s0]
      · rw [e2 _ (by decide), t0]
    · obtain ⟨e1, e2, e3, e4⟩ := of_mem_bonds_seg hb
      refine low 0 e1 (fun ν hν => absurd hν (l0 ν)) fun _ h => ?_
      have := e2 1 (by decide)
      rw [t1, t0] at this
      omega
    · obtain ⟨e1, e2, e3, e4⟩ := of_mem_bonds_seg hb
      refine ⟨.inr ⟨e1, ?_⟩, fun h => absurd (e1.symm.trans h.1) (by decide)⟩
      rw [e2 0 (by decide), walkEnd_seg_self, s1, s0]
      omega
    · obtain ⟨e1, e2, e3, e4⟩ := of_mem_bonds_down hb
      refine low 0 e1 (fun ν hν => absurd hν (l0 ν)) fun _ h => ?_
      rw [s2, walkEnd_seg_self, s1, s0] at e3
      omega

end Boxes

/-! ### The tree on the torus -/

section Torus

variable {m : ℕ} [NeZero m]

/-- The pair of a box with `ℓ_μ` points in the direction `μ` and of the box with `s_μ` points inside it whose first corner has the coordinates `r_μ`, in the
coordinates relative to the first corner of the outer box. -/
def shellBoxes (ℓv r s : Fin 4 → ℕ) (hr : ∀ μ, 0 < r μ) (hs : ∀ μ, 0 < s μ) (hrs : ∀ μ, r μ + s μ < ℓv μ) : Boxes where
  a := 0
  b := fun μ => ℓv μ - 1
  c := fun μ => r μ
  d := fun μ => r μ + s μ - 1
  hac := fun μ => by have := hr μ; simp only [Pi.zero_apply]; omega
  hcd := fun μ => by have := hs μ; omega
  hdb := fun μ => by have := hrs μ; omega

/-- The point of the torus with the coordinates `z` relative to `x₀`. -/
def proj (x₀ : Site m) (z : Pt) : Site m := fun μ => x₀ μ + ((z μ : ℤ) : ZMod m)

variable {x₀ : Site m} {ℓv r s : Fin 4 → ℕ} {hr : ∀ μ, 0 < r μ} {hs : ∀ μ, 0 < s μ} {hrs : ∀ μ, r μ + s μ < ℓv μ}

theorem proj_add_e (x₀ : Site m) (z : Pt) (μ : Fin 4) : proj x₀ (z + e μ) = proj x₀ z + unit m μ := by
  funext ν
  by_cases h : ν = μ
  · subst h
    simp [proj, e, unit, add_assoc]
  · simp [proj, e, unit, h]

theorem val_proj_sub (hℓ : ∀ μ, ℓv μ < m) {z : Pt} (hz : (shellBoxes ℓv r s hr hs hrs).Shell z) (μ : Fin 4) :
    (((proj x₀ z μ - x₀ μ).val : ℕ) : ℤ) = z μ := by
  have h1 : (0 : ℤ) ≤ z μ := (hz.1 μ).1
  have h2 : z μ ≤ ℓv μ - 1 := (hz.1 μ).2
  have h3 := hℓ μ
  rw [proj, add_sub_cancel_left, ZMod.val_intCast, Int.emod_eq_of_lt h1 (by omega)]

theorem proj_mem (hℓ : ∀ μ, ℓv μ < m) {z : Pt} (hz : (shellBoxes ℓv r s hr hs hrs).Shell z) :
    proj x₀ z ∈ Cubes.box x₀ ℓv \ Cubes.box (pt x₀ r) s := by
  have hv := val_proj_sub (x₀ := x₀) hℓ hz
  rw [mem_sdiff, mem_box_iff_val, mem_box_pt_iff_val fun μ => (hrs μ).trans (hℓ μ)]
  refine ⟨fun μ => ?_, fun h => ?_⟩
  · have h2 : z μ ≤ ℓv μ - 1 := (hz.1 μ).2
    have := hv μ
    omega
  · obtain ⟨μ, hμ⟩ := hz.2
    have h1 := h μ
    have h2 := hv μ
    change z μ < (r μ : ℤ) ∨ (r μ : ℤ) + s μ - 1 < z μ at hμ
    omega

/-- **The bonds of the paths `τ_x` are bonds of the tree** `shellTree` of the two boxes on the torus. -/
theorem mem_shellTree_of_mem_bonds (hℓ : ∀ μ, ℓv μ < m) {x : Pt} (hx : (shellBoxes ℓv r s hr hs hrs).Shell x) {b : Fin 4 × Pt}
    (hb : b ∈ bonds 0 ((shellBoxes ℓv r s hr hs hrs).steps x)) :
    (b.1, proj x₀ b.2) ∈ shellTree (Cubes.box x₀ ℓv) (Cubes.box (pt x₀ r) s) := by
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := Boxes.isTreeBond_of_mem_bonds hx hb
  have hv := val_proj_sub (x₀ := x₀) hℓ h3
  rw [mem_shellTree_box_iff hℓ hs hrs]
  refine ⟨proj_mem hℓ h3, proj_add_e x₀ b.2 b.1 ▸ proj_mem hℓ h4, ?_, fun h => h2 ⟨h.1, ?_, ?_⟩⟩
  · refine h1.imp (fun h ν hν => ?_) fun h => ⟨h.1, ?_⟩
    · have := hv ν
      have h0 : b.2 ν = 0 := h ν hν
      dsimp only
      omega
    · have := hv 0
      have h0 : b.2 0 = ℓv 0 - 1 := h.2
      dsimp only
      omega
  · have := hv 1
    have := h.2.1
    change (0 : ℤ) < b.2 1
    dsimp only at this
    omega
  · have := hv 0
    have := h.2.2
    change b.2 0 = (r 0 : ℤ)
    dsimp only at this
    omega

end Torus

/-! ### The holonomy of a filled path in a gauge group -/

section Norm

variable {N : ℕ} {G : GaugeGroup N}

/-- The deviation `‖g - 1‖` of an element of the group from `1`, in the operator norm. -/
noncomputable def dev (g : G.carrier) : ℝ := ‖((g : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) - 1‖

private theorem mem_unitary (g : G.carrier) :
    ((g : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) ∈ unitary (Matrix (Fin N) (Fin N) ℂ) :=
  G.unitary _ g.2

/-- The deviation of a product is at most the sum of the deviations. -/
theorem dev_mul_le (g h : G.carrier) : dev (g * h) ≤ dev g + dev h := by
  have e : (((g * h : G.carrier) : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) - 1 =
      ((g : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) * (((h : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) - 1) +
        (((g : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) - 1) := by
    rw [Subgroup.coe_mul, Units.val_mul, mul_sub, mul_one]; abel
  rw [dev, e]
  refine (norm_add_le _ _).trans ?_
  rw [CStarRing.norm_mem_unitary_mul _ (mem_unitary g), add_comm]
  exact le_rfl

/-- An element and its inverse have the same deviation. -/
theorem dev_inv (g : G.carrier) : dev g⁻¹ = dev g := by
  have e : ((g : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) *
      ((((g⁻¹ : G.carrier) : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) - 1) =
        -(((g : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) - 1) := by
    rw [mul_sub, mul_one, Subgroup.coe_inv, Units.mul_inv, neg_sub]
  rw [dev, ← CStarRing.norm_mem_unitary_mul _ (mem_unitary g), e, norm_neg, dev]

/-- Conjugate elements have the same deviation. -/
theorem dev_conj (a g : G.carrier) : dev (a * g * a⁻¹) = dev g := by
  have e : (((a * g * a⁻¹ : G.carrier) : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) - 1 =
      ((a : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) * (((g : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) - 1) *
        (((a⁻¹ : G.carrier) : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) := by
    rw [mul_sub, sub_mul, mul_one, Subgroup.coe_mul, Subgroup.coe_mul, Units.val_mul, Units.val_mul, Subgroup.coe_inv, Units.mul_inv]
  rw [dev, e, CStarRing.norm_mul_mem_unitary _ (mem_unitary a⁻¹), CStarRing.norm_mem_unitary_mul _ (mem_unitary a), dev]

/-- **The holonomy of a filled path** differs from `1` by at most `#F η`, if the holonomies of the plaquettes of the family `F` differ from `1` by at most
`η`. -/
theorem IsFilling.norm_lift_sub_one_le {V : Fin 4 × Pt → G.carrier} {g : Path} {F : Multiset Plq} (hg : IsFilling g F) {η : ℝ}
    (h : ∀ q ∈ F, ‖((FreeGroup.lift V (bdry q.1.1 q.1.2 q.2) : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ η) :
    ‖((FreeGroup.lift V g : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ F.card * η := by
  obtain ⟨l, rfl, rfl⟩ := hg
  change dev _ ≤ _
  induction l with
  | nil => simp [dev]
  | cons q l ih =>
    simp only [List.map_cons, Multiset.mem_coe, List.mem_cons, forall_eq_or_imp] at h
    have h2 := ih fun p hp => h.2 p (Multiset.mem_coe.1 hp)
    have h1 : dev (FreeGroup.lift V (conjBdry q)) ≤ η := by
      rcases q with ⟨a, _ | _, p⟩
      · simp only [conjBdry, Bool.false_eq_true, ite_false, map_mul, map_inv, dev_conj, dev_inv]; exact h.1
      · simp only [conjBdry, ite_true, map_mul, map_inv, dev_conj]; exact h.1
    rw [List.map_cons, List.prod_cons, map_mul]
    refine (dev_mul_le _ _).trans ?_
    simp only [List.map_cons, Multiset.coe_card, List.length_cons, List.length_map] at h2 ⊢
    push_cast
    linarith

/-- **Two fields which agree on the tree of two boxes** (Core, `lem:box-tree-values`(i), the comparison): on a path from `x` with the steps `l` in
`P \ P'`, which is monotone in each coordinate, the transports of the two fields differ by at most the sum of the deviations of the plaquettes of the two
fields in `P \ P'`, `4K(ℓ - s) + 5K²s` of each. -/
theorem norm_lift_walk_mul_inv_sub_one_le {m : ℕ} [NeZero m] {x₀ : Site m} {ℓv r s : Fin 4 → ℕ} {hr : ∀ μ, 0 < r μ} {hs : ∀ μ, 0 < s μ}
    {hrs : ∀ μ, r μ + s μ < ℓv μ} (hℓ : ∀ μ, ℓv μ < m) {K : ℕ} (hK : ∀ μ, ℓv μ ≤ K) {V V' : GField G m}
    (hV : ∀ b ∈ shellTree (Cubes.box x₀ ℓv) (Cubes.box (pt x₀ r) s), V b.1 b.2 = V' b.1 b.2) {η η' : ℝ}
    (h : ∀ q : Plq, q.In (shellBoxes ℓv r s hr hs hrs).Shell →
      ‖((FreeGroup.lift (fun b : Fin 4 × Pt => V b.1 (proj x₀ b.2)) (bdry q.1.1 q.1.2 q.2) : (Matrix (Fin N) (Fin N) ℂ)ˣ) :
        Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ η)
    (h' : ∀ q : Plq, q.In (shellBoxes ℓv r s hr hs hrs).Shell →
      ‖((FreeGroup.lift (fun b : Fin 4 × Pt => V' b.1 (proj x₀ b.2)) (bdry q.1.1 q.1.2 q.2) : (Matrix (Fin N) (Fin N) ℂ)ˣ) :
        Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ η')
    (hη : 0 ≤ η) (hη' : 0 ≤ η') {x : Pt} {l : List Step} (hl : ∀ y ∈ verts x l, (shellBoxes ℓv r s hr hs hrs).Shell y) {σ : Fin 4 → Bool}
    (hσ : ∀ t ∈ l, t.2 = σ t.1) :
    ‖(((FreeGroup.lift (fun b : Fin 4 × Pt => V b.1 (proj x₀ b.2)) (walk x l) *
        (FreeGroup.lift (fun b : Fin 4 × Pt => V' b.1 (proj x₀ b.2)) (walk x l))⁻¹ : G.carrier) : (Matrix (Fin N) (Fin N) ℂ)ˣ) :
        Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤
      ((4 * K * (l.length - (shellBoxes ℓv r s hr hs hrs).seams x l) + 5 * K ^ 2 * (shellBoxes ℓv r s hr hs hrs).seams x l : ℕ) : ℝ) *
        (η + η') := by
  set B := shellBoxes ℓv r s hr hs hrs with hB
  obtain ⟨F, hF, hc, hin, -⟩ := B.exists_isFilling_path (K := K)
    (fun ν => by change (ℓv ν : ℤ) - 1 - 0 < K; have := hK ν; omega) x l hl hσ
  have key := hF.norm_lift_sub_one_le (V := fun b => V b.1 (proj x₀ b.2)) fun q hq => h q (hin q hq)
  have key' := hF.norm_lift_sub_one_le (V := fun b => V' b.1 (proj x₀ b.2)) fun q hq => h' q (hin q hq)
  have tree : ∀ y, B.Shell y → FreeGroup.lift (fun b : Fin 4 × Pt => V b.1 (proj x₀ b.2)) (B.tau y) =
      FreeGroup.lift (fun b : Fin 4 × Pt => V' b.1 (proj x₀ b.2)) (B.tau y) := fun y hy =>
    lift_walk_congr fun b hb => hV _ (mem_shellTree_of_mem_bonds hℓ hy hb)
  have t1 := tree x (hl x (mem_verts_self x l))
  have t2 := tree (walkEnd x l) (hl _ (walkEnd_mem_verts x l))
  rw [map_mul, map_mul, map_inv] at key key'
  rw [← t1, ← t2] at key'
  generalize FreeGroup.lift (fun b : Fin 4 × Pt => V b.1 (proj x₀ b.2)) (B.tau x) = p at key key'
  generalize FreeGroup.lift (fun b : Fin 4 × Pt => V b.1 (proj x₀ b.2)) (B.tau (walkEnd x l)) = q at key key'
  generalize FreeGroup.lift (fun b : Fin 4 × Pt => V b.1 (proj x₀ b.2)) (walk x l) = g at key ⊢
  generalize FreeGroup.lift (fun b : Fin 4 × Pt => V' b.1 (proj x₀ b.2)) (walk x l) = g' at key' ⊢
  change dev (g * g'⁻¹) ≤ _
  change dev (p * g * q⁻¹) ≤ _ at key
  change dev (p * g' * q⁻¹) ≤ _ at key'
  have e1 : p * (g * g'⁻¹) * p⁻¹ = p * g * q⁻¹ * (p * g' * q⁻¹)⁻¹ := by group
  rw [← dev_conj p, e1]
  refine (dev_mul_le _ _).trans ?_
  rw [dev_inv, mul_add]
  have hcR : (F.card : ℝ) ≤ _ := Nat.cast_le.2 hc
  exact add_le_add (key.trans (mul_le_mul_of_nonneg_right hcR hη)) (key'.trans (mul_le_mul_of_nonneg_right hcR hη'))

end Norm

end CoreLean.WilsonLoop.LatticePath
