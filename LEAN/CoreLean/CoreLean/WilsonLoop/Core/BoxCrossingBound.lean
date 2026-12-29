module

public import CoreLean.WilsonLoop.Core.BoxCrossingLoop

/-!
# Two fields on a bond which enters the inner box

The closed path of a bond from `P \ P'` to the outermost layer of `P'` (`LatticePath.Boxes.exists_isFilling_crossing`) with the path in the finer lattice
(`LatticePath.Boxes.IsRefinement.exists_isFilling_refine`) gives the second case of Core, `lem:box-tree-values`, in the coordinates of `ℤ⁴`.

* `LatticePath.dev_lift_walk_refine_le`: the change (b) of the closed path, from a path in the lattice of `P'` to the path in the finer lattice.
* `LatticePath.dev_crossing_le`: two fields which agree on the trees and on the bond between them differ on the bond by at most
  `40K²(η + η') + 30K²(η_f + η'_f) + 5K(κ + κ')` (part (i)).
* `LatticePath.norm_crossing_le`, `LatticePath.sq_norm_crossing_le`: a function with values in a normed space which vanishes on the trees is on the bond at most the sum
  of the norms of its differential over the plaquettes of the two fillings, and `5Kκ` (part (ii)).
-/

@[expose] public section

namespace CoreLean.WilsonLoop.LatticePath

open Boxes

open scoped Matrix.Norms.L2Operator

/-- The path of `n` decreasing steps is the inverse of the path of `n` increasing steps. -/
theorem walk_replicate_false (p : Pt) (μ : Fin 4) (n : ℕ) :
    walk (p + (n : ℤ) • e μ) (List.replicate n (μ, false)) = (walk p (List.replicate n (μ, true)))⁻¹ := by
  induction n generalizing p with
  | zero => simp [walk]
  | succ n ih =>
    have h1 : walk p (List.replicate (n + 1) (μ, true)) = stepBd p (μ, true) * walk (p + e μ) (List.replicate n (μ, true)) := rfl
    have h2 : List.replicate (n + 1) (μ, false) = List.replicate n (μ, false) ++ [(μ, false)] := List.replicate_succ'
    have h3 : p + ((n + 1 : ℕ) : ℤ) • e μ = p + e μ + (n : ℤ) • e μ := by push_cast; module
    rw [h1, h2, h3, walk_append, ih, walkEnd_replicate, mul_inv_rev]
    simp [walk, stepBd]

/-- The number of plaquettes of the closed path of one step. -/
theorem step_card_le {B : Boxes} {K : ℕ} (hK : ∀ ν, B.b ν - B.a ν < K) {p : Prop} [Decidable p] : (if p then 5 * K ^ 2 else 4 * K) ≤ 5 * K ^ 2 := by
  have hK1 : 1 ≤ K := by have := hK 0; have := B.hac 0; have := B.hcd 0; have := B.hdb 0; omega
  have : K ≤ K ^ 2 := by rw [pow_two]; exact Nat.le_mul_of_pos_left K hK1
  split <;> omega

section Group

variable {N : ℕ} {G : GaugeGroup N} {S F : Boxes} {L h : ℕ}

theorem dev_one : dev (1 : G.carrier) = 0 := by simp [dev]

theorem dev_nonneg (g : G.carrier) : 0 ≤ dev g := norm_nonneg _

/-- **The change (b) of the closed path** (Core, `lem:box-tree-values`): if on every bond of the outermost layer the field `V` is within `κ` of the transport of the
finer field `W` along the straight path between the centres of the blocks, the two transports along a path with `l` bonds differ by at most `lκ`. -/
theorem dev_lift_walk_refine_le {V W : Fin 4 × Pt → G.carrier} {κ : ℝ}
    (hκ : ∀ μ w, S.Shell w → S.Shell (w + e μ) →
      dev (V (μ, w) * (FreeGroup.lift W (walk (centrePt S F L h w) (List.replicate L (μ, true))))⁻¹) ≤ κ)
    {v : Pt} {l : List Step} (hl : ∀ y ∈ verts v l, S.Shell y) :
    dev (FreeGroup.lift V (walk v l) * (FreeGroup.lift W (walk (centrePt S F L h v) (refineSteps L l)))⁻¹) ≤ l.length * κ := by
  induction l generalizing v with
  | nil => simp [walk, refineSteps, dev_one]
  | cons s l ih =>
    simp only [verts, List.mem_cons, forall_eq_or_imp] at hl
    have h1 := ih hl.2
    have h2 : dev (FreeGroup.lift V (stepBd v s) * (FreeGroup.lift W (walk (centrePt S F L h v) (List.replicate L s)))⁻¹) ≤ κ := by
      obtain ⟨μ, τ⟩ := s
      have h3 := hl.2 _ (mem_verts_self _ _)
      cases τ
      · simp only [stepTo, Bool.false_eq_true, ite_false] at h3
        have h4 := hκ μ (v - e μ) h3 (by rw [sub_add_cancel]; exact hl.1)
        have h5 : centrePt S F L h v = centrePt S F L h (v - e μ) + (L : ℤ) • e μ := by
          have := walkEnd_centrePt (S := S) (F := F) (L := L) (h := h) (v - e μ) (μ, true)
          rw [walkEnd_replicate] at this
          simpa [stepTo] using this.symm
        rw [h5, walk_replicate_false, map_inv, inv_inv]
        have h6 : FreeGroup.lift V (stepBd v (μ, false)) = (V (μ, v - e μ))⁻¹ := by simp [stepBd, bd]
        rw [h6]
        generalize FreeGroup.lift W (walk (centrePt S F L h (v - e μ)) (List.replicate L (μ, true))) = b at h4 ⊢
        generalize V (μ, v - e μ) = a at h4 ⊢
        rw [show a⁻¹ * b = a⁻¹ * (a * b⁻¹)⁻¹ * a⁻¹⁻¹ by group, dev_conj, dev_inv]
        exact h4
      · simp only [stepTo, ite_true] at h3
        have h6 : FreeGroup.lift V (stepBd v (μ, true)) = V (μ, v) := by simp [stepBd, bd]
        rw [h6]
        exact hκ μ v hl.1 h3
    have h7 : walk (centrePt S F L h v) (refineSteps L (s :: l)) =
        walk (centrePt S F L h v) (List.replicate L s) * walk (centrePt S F L h (stepTo v s)) (refineSteps L l) := by
      rw [refineSteps, List.flatMap_cons, walk_append, walkEnd_centrePt]; rfl
    rw [h7, walk, map_mul, map_mul]
    generalize FreeGroup.lift V (stepBd v s) = a at h2 ⊢
    generalize FreeGroup.lift W (walk (centrePt S F L h v) (List.replicate L s)) = b at h2 ⊢
    generalize FreeGroup.lift V (walk (stepTo v s) l) = c at h1 ⊢
    generalize FreeGroup.lift W (walk (centrePt S F L h (stepTo v s)) (refineSteps L l)) = d at h1 ⊢
    rw [show a * c * (b * d)⁻¹ = a * (c * d⁻¹) * a⁻¹ * (a * b⁻¹) by group]
    refine (dev_mul_le _ _).trans ?_
    rw [dev_conj, List.length_cons]
    push_cast
    linarith

variable {B : Boxes}

/-- **Two fields on a bond which enters the inner box** (Core, `lem:box-tree-values`(i), the second case, in the coordinates of `ℤ⁴`). The fields `V`, `V'` agree
along the tree of `(P, P')` and on the bond of the direction `0` to the first corner of `P'`, and the finer fields `W`, `W'` along the tree of the next pair of boxes.
The plaquettes with their corners in `P \ P⁻` are within `η`, `η'` of `1` for `V`, `V'`, those of the shell of the finer lattice within `η_f`, `η'_f` for `W`, `W'`, and
on the bonds of the outermost layer of `P'` the coarse fields are within `κ`, `κ'` of the transports of the finer ones along the straight paths between the centres. -/
theorem dev_crossing_le (hB : ∀ μ, B.c μ + 1 < B.d μ) (H : IsRefinement (B.surface hB) F L h) {K : ℕ} (hK : ∀ ν, B.b ν - B.a ν < K)
    (hKF : ∀ ν, F.b ν - F.a ν < K) {V V' W W' : Fin 4 × Pt → G.carrier}
    (hT : ∀ x, B.Shell x → FreeGroup.lift V (B.tau x) = FreeGroup.lift V' (B.tau x)) (he : V (0, B.c - e 0) = V' (0, B.c - e 0))
    (hTF : ∀ x, F.Shell x → FreeGroup.lift W (F.tau x) = FreeGroup.lift W' (F.tau x)) {η η' ηF ηF' κ κ' : ℝ}
    (hη : ∀ q : Plq, q.In (B.shrink hB).Shell → dev (FreeGroup.lift V (bdry q.1.1 q.1.2 q.2)) ≤ η)
    (hη' : ∀ q : Plq, q.In (B.shrink hB).Shell → dev (FreeGroup.lift V' (bdry q.1.1 q.1.2 q.2)) ≤ η')
    (hηF : ∀ q : Plq, q.In F.Shell → dev (FreeGroup.lift W (bdry q.1.1 q.1.2 q.2)) ≤ ηF)
    (hηF' : ∀ q : Plq, q.In F.Shell → dev (FreeGroup.lift W' (bdry q.1.1 q.1.2 q.2)) ≤ ηF')
    (h0 : 0 ≤ η) (h0' : 0 ≤ η') (h0F : 0 ≤ ηF) (h0F' : 0 ≤ ηF') (h0κ : 0 ≤ κ) (h0κ' : 0 ≤ κ')
    (hκ : ∀ μ w, (B.surface hB).Shell w → (B.surface hB).Shell (w + e μ) →
      dev (V (μ, w) * (FreeGroup.lift W (walk (centrePt (B.surface hB) F L h w) (List.replicate L (μ, true))))⁻¹) ≤ κ)
    (hκ' : ∀ μ w, (B.surface hB).Shell w → (B.surface hB).Shell (w + e μ) →
      dev (V' (μ, w) * (FreeGroup.lift W' (walk (centrePt (B.surface hB) F L h w) (List.replicate L (μ, true))))⁻¹) ≤ κ')
    {x : Pt} {s : Step} (hx : B.Shell x) (hy : (B.surface hB).Shell (stepTo x s)) :
    dev (FreeGroup.lift V (stepBd x s) * (FreeGroup.lift V' (stepBd x s))⁻¹) ≤
      40 * K ^ 2 * (η + η') + 30 * K ^ 2 * (ηF + ηF') + 5 * K * (κ + κ') := by
  obtain ⟨Q, q1, q2, q3, -⟩ := exists_isFilling_crossing hB hK hx hy
  obtain ⟨R, r1, r2, r3, -⟩ := H.exists_isFilling_refine hKF hy
  obtain ⟨-, -, -, -, -, hlen⟩ := (B.surface hB).exists_steps_eq_append (k := K)
    (fun ν => by have := hK ν; have := B.hac ν; have := B.hdb ν; change B.d ν - B.c ν ≤ _; omega) hy.1
  have hv : ∀ z ∈ verts B.c ((B.surface hB).steps (stepTo x s)), (B.surface hB).Shell z := fun z hz => (B.surface hB).shell_of_mem_verts hy hz
  have hsc := (B.surface hB).shell_of_mem_verts hy (mem_verts_self (B.surface hB).a _)
  -- the six factors
  have card : ∀ {T : Multiset Plq} {n : ℕ} {t : ℝ}, T.card ≤ n → 0 ≤ t → (T.card : ℝ) * t ≤ n * t := fun hT ht =>
    mul_le_mul_of_nonneg_right (by exact_mod_cast hT) ht
  have a1 := (show dev _ ≤ _ from q1.norm_lift_sub_one_le (V := V) fun q hq => hη q (q3 q hq)).trans (card q2 h0)
  have a2 := (show dev _ ≤ _ from q1.norm_lift_sub_one_le (V := V') fun q hq => hη' q (q3 q hq)).trans (card q2 h0')
  have a3 := (show dev _ ≤ _ from r1.norm_lift_sub_one_le (V := W) fun q hq => hηF q (r3 q hq)).trans (card r2 h0F)
  have a4 := (show dev _ ≤ _ from r1.norm_lift_sub_one_le (V := W') fun q hq => hηF' q (r3 q hq)).trans (card r2 h0F')
  have hl' : (((B.surface hB).steps (stepTo x s)).length : ℝ) ≤ 5 * K := by exact_mod_cast hlen
  have a5 := (dev_lift_walk_refine_le hκ hv).trans (mul_le_mul_of_nonneg_right hl' h0κ)
  have a6 := (dev_lift_walk_refine_le hκ' hv).trans (mul_le_mul_of_nonneg_right hl' h0κ')
  -- the algebra of the closed path
  have t1 := hT x hx
  have t2 := hT _ (shell_corner_sub (B := B))
  have t3 := hTF _ (H.shell_centrePt hsc)
  have t4 := hTF _ (H.shell_centrePt hy)
  have t5 : FreeGroup.lift V (bd 0 (B.c - e 0)) = FreeGroup.lift V' (bd 0 (B.c - e 0)) := by simpa [bd] using he
  simp only [map_mul, map_inv] at a1 a2 a3 a4
  rw [← t1, ← t2, ← t5] at a2
  rw [← t3, ← t4] at a4
  change dev (_ * (FreeGroup.lift W (walk (centrePt (B.surface hB) F L h (B.surface hB).a) _))⁻¹) ≤ _ at a5
  change dev (_ * (FreeGroup.lift W' (walk (centrePt (B.surface hB) F L h (B.surface hB).a) _))⁻¹) ≤ _ at a6
  generalize FreeGroup.lift W (walk (centrePt (B.surface hB) F L h (B.surface hB).a) (refineSteps L ((B.surface hB).steps (stepTo x s)))) = f at a3 a5
  generalize FreeGroup.lift W' (walk (centrePt (B.surface hB) F L h (B.surface hB).a) (refineSteps L ((B.surface hB).steps (stepTo x s)))) = f' at a4 a6
  generalize FreeGroup.lift V (walk B.c ((B.surface hB).steps (stepTo x s))) = c at a1 a5
  generalize FreeGroup.lift V' (walk B.c ((B.surface hB).steps (stepTo x s))) = c' at a2 a6
  generalize FreeGroup.lift V (stepBd x s) = g at a1 ⊢
  generalize FreeGroup.lift V' (stepBd x s) = g' at a2 ⊢
  generalize FreeGroup.lift V (B.tau x) = T at a1 a2
  generalize FreeGroup.lift V (B.tau (B.c - e 0)) = T' at a1 a2
  generalize FreeGroup.lift V (bd 0 (B.c - e 0)) = b at a1 a2
  generalize FreeGroup.lift W (F.tau (centrePt (B.surface hB) F L h (B.surface hB).a)) = R₀ at a3 a4
  generalize FreeGroup.lift W (F.tau (centrePt (B.surface hB) F L h (stepTo x s))) = R₁ at a3 a4
  have key : g * g'⁻¹ = T⁻¹ * ((T * g * c⁻¹ * b⁻¹ * T'⁻¹) * ((T' * b) * ((c * f⁻¹) * (R₀⁻¹ * ((R₀ * f * R₁⁻¹) * (R₀ * f' * R₁⁻¹)⁻¹) * R₀⁻¹⁻¹) * (c' * f'⁻¹)⁻¹) * (T' * b)⁻¹) *
      (T * g' * c'⁻¹ * b⁻¹ * T'⁻¹)⁻¹) * T⁻¹⁻¹ := by group
  rw [key, dev_conj]
  have b1 := dev_mul_le (R₀ * f * R₁⁻¹) (R₀ * f' * R₁⁻¹)⁻¹
  rw [dev_inv] at b1
  have b2 := dev_mul_le ((c * f⁻¹) * (R₀⁻¹ * ((R₀ * f * R₁⁻¹) * (R₀ * f' * R₁⁻¹)⁻¹) * R₀⁻¹⁻¹)) (c' * f'⁻¹)⁻¹
  have b3 := dev_mul_le (c * f⁻¹) (R₀⁻¹ * ((R₀ * f * R₁⁻¹) * (R₀ * f' * R₁⁻¹)⁻¹) * R₀⁻¹⁻¹)
  rw [dev_inv] at b2
  rw [dev_conj] at b3
  refine (dev_mul_le _ _).trans ?_
  rw [dev_inv]
  refine (add_le_add_left (dev_mul_le _ _) _).trans ?_
  rw [dev_conj]
  push_cast at a1 a2 a3 a4
  linarith

/-- **Two fields on a bond of `P \ P'`** (Core, `lem:box-tree-values`(i), the first case): if they agree along the tree of `(P, P')`, they differ by at most
`5K²(η + η')`. -/
theorem dev_step_le {K : ℕ} (hK : ∀ ν, B.b ν - B.a ν < K) {V V' : Fin 4 × Pt → G.carrier}
    (hT : ∀ x, B.Shell x → FreeGroup.lift V (B.tau x) = FreeGroup.lift V' (B.tau x)) {η η' : ℝ}
    (hη : ∀ q : Plq, q.In B.Shell → dev (FreeGroup.lift V (bdry q.1.1 q.1.2 q.2)) ≤ η)
    (hη' : ∀ q : Plq, q.In B.Shell → dev (FreeGroup.lift V' (bdry q.1.1 q.1.2 q.2)) ≤ η') (h0 : 0 ≤ η) (h0' : 0 ≤ η')
    {x : Pt} {s : Step} (hx : B.Shell x) (hy : B.Shell (stepTo x s)) :
    dev (FreeGroup.lift V (stepBd x s) * (FreeGroup.lift V' (stepBd x s))⁻¹) ≤ 5 * K ^ 2 * (η + η') := by
  obtain ⟨Q, q1, q2, q3, -⟩ := exists_isFilling_step hK hx hy
  have q4 := q2.trans (step_card_le hK)
  have a1 := (show dev _ ≤ _ from q1.norm_lift_sub_one_le (V := V) fun q hq => hη q (q3 q hq)).trans
    (mul_le_mul_of_nonneg_right (Nat.cast_le.2 q4) h0)
  have a2 := (show dev _ ≤ _ from q1.norm_lift_sub_one_le (V := V') fun q hq => hη' q (q3 q hq)).trans
    (mul_le_mul_of_nonneg_right (Nat.cast_le.2 q4) h0')
  simp only [map_mul, map_inv] at a1 a2
  rw [← hT x hx, ← hT _ hy] at a2
  generalize FreeGroup.lift V (stepBd x s) = g at a1 ⊢
  generalize FreeGroup.lift V' (stepBd x s) = g' at a2 ⊢
  generalize FreeGroup.lift V (B.tau x) = T at a1 a2
  generalize FreeGroup.lift V (B.tau (stepTo x s)) = T' at a1 a2
  rw [show g * g'⁻¹ = T⁻¹ * ((T * g * T'⁻¹) * (T * g' * T'⁻¹)⁻¹) * T⁻¹⁻¹ by group, dev_conj]
  refine (dev_mul_le _ _).trans ?_
  rw [dev_inv]
  push_cast at a1 a2
  linarith

end Group

section Linear

variable {E : Type*} [NormedAddCommGroup E] {S F B : Boxes} {L h : ℕ}

/-- The differential of a function `β` on the bonds at a plaquette. -/
def dPlq (β : Fin 4 × Pt → E) (q : Plq) : E :=
  β (q.1.1, q.2) + β (q.1.2, q.2 + e q.1.1) - β (q.1.1, q.2 + e q.1.2) - β (q.1.2, q.2)

/-- The sum of a function `β` on the bonds along a path. -/
def pathSum (β : Fin 4 × Pt → E) (g : Path) : E :=
  Multiplicative.toAdd (FreeGroup.lift (fun b => Multiplicative.ofAdd (β b)) g)

theorem pathSum_mul (β : Fin 4 × Pt → E) (g g' : Path) : pathSum β (g * g') = pathSum β g + pathSum β g' := by
  simp [pathSum]

theorem pathSum_inv (β : Fin 4 × Pt → E) (g : Path) : pathSum β g⁻¹ = -pathSum β g := by simp [pathSum]

theorem pathSum_bd (β : Fin 4 × Pt → E) (μ : Fin 4) (x : Pt) : pathSum β (bd μ x) = β (μ, x) := by simp [pathSum, bd]

/-- The sum along a filled path is at most the sum of the norms of the differential over the family. -/
theorem IsFilling.norm_pathSum_le (β : Fin 4 × Pt → E) {g : Path} {T : Multiset Plq} (hg : IsFilling g T) :
    ‖pathSum β g‖ ≤ (T.map fun q => ‖dPlq β q‖).sum := by
  obtain ⟨l, rfl, h⟩ := hg.exists_sum_eq β
  have hl : ∀ l : List E, ‖l.sum‖ ≤ (l.map norm).sum := fun l => by
    simpa only [Multiset.sum_coe, Multiset.map_coe] using norm_multiset_sum_le (l : Multiset E)
  rw [pathSum, h, Multiset.map_coe, Multiset.sum_coe, List.map_map]
  refine (hl _).trans (le_of_eq ?_)
  rw [List.map_map]
  congr 1
  refine List.map_congr_left fun q _ => ?_
  simp only [Function.comp, dPlq]
  split <;> simp only [one_smul, neg_smul, norm_neg]

/-- **The Cauchy–Schwarz inequality for a family with repetitions**: a sum over a family of at most `n` members of `P`, no one of which occurs more than `m` times. -/
theorem sq_sum_map_le {f : Plq → ℝ} {T : Multiset Plq} {P : Finset Plq} {n m : ℕ} (hn : T.card ≤ n) (hm : ∀ q, T.count q ≤ m)
    (hP : ∀ q ∈ T, q ∈ P) : (T.map f).sum ^ 2 ≤ n * m * ∑ q ∈ P, f q ^ 2 := by
  classical
  have hsub : T.toFinset ⊆ P := fun q hq => hP q (Multiset.mem_toFinset.1 hq)
  have h1 : (T.map f).sum = ∑ q ∈ T.toFinset, (T.count q : ℝ) * f q := by
    rw [Finset.sum_multiset_map_count]; simp only [nsmul_eq_mul]
  have h2 : ∑ q ∈ T.toFinset, (T.count q : ℝ) = T.card := by
    rw [← Nat.cast_sum, Multiset.toFinset_sum_count_eq]
  have h3 : (∑ q ∈ T.toFinset, (T.count q : ℝ) * f q) ^ 2 ≤ (∑ q ∈ T.toFinset, (T.count q : ℝ)) * ∑ q ∈ T.toFinset, (T.count q : ℝ) * f q ^ 2 :=
    Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun _ _ => Nat.cast_nonneg _) (fun _ _ => by positivity) fun q _ => le_of_eq (by ring)
  have h4 : ∑ q ∈ T.toFinset, (T.count q : ℝ) * f q ^ 2 ≤ m * ∑ q ∈ P, f q ^ 2 := by
    rw [Finset.mul_sum]
    exact (Finset.sum_le_sum fun q _ => mul_le_mul_of_nonneg_right (Nat.cast_le.2 (hm q)) (sq_nonneg _)).trans
      (Finset.sum_le_sum_of_subset_of_nonneg hsub fun q _ _ => by positivity)
  rw [h1, mul_assoc]
  refine h3.trans ?_
  rw [h2]
  exact mul_le_mul (Nat.cast_le.2 hn) h4 (Finset.sum_nonneg fun q _ => by positivity) (Nat.cast_nonneg _)

/-- The change (b) of the closed path for a function on the bonds. -/
theorem norm_pathSum_walk_sub_refine_le {β γ : Fin 4 × Pt → E} {κ : ℝ}
    (hκ : ∀ μ w, S.Shell w → S.Shell (w + e μ) → ‖β (μ, w) - pathSum γ (walk (centrePt S F L h w) (List.replicate L (μ, true)))‖ ≤ κ)
    {v : Pt} {l : List Step} (hl : ∀ y ∈ verts v l, S.Shell y) :
    ‖pathSum β (walk v l) - pathSum γ (walk (centrePt S F L h v) (refineSteps L l))‖ ≤ l.length * κ := by
  induction l generalizing v with
  | nil => simp [walk, refineSteps, pathSum]
  | cons s l ih =>
    simp only [verts, List.mem_cons, forall_eq_or_imp] at hl
    have h1 := ih hl.2
    have h2 : ‖pathSum β (stepBd v s) - pathSum γ (walk (centrePt S F L h v) (List.replicate L s))‖ ≤ κ := by
      obtain ⟨μ, τ⟩ := s
      have h3 := hl.2 _ (mem_verts_self _ _)
      cases τ
      · simp only [stepTo, Bool.false_eq_true, ite_false] at h3
        have h4 := hκ μ (v - e μ) h3 (by rw [sub_add_cancel]; exact hl.1)
        have h5 : centrePt S F L h v = centrePt S F L h (v - e μ) + (L : ℤ) • e μ := by
          have := walkEnd_centrePt (S := S) (F := F) (L := L) (h := h) (v - e μ) (μ, true)
          rw [walkEnd_replicate] at this
          simpa [stepTo] using this.symm
        rw [h5, walk_replicate_false, pathSum_inv, show stepBd v (μ, false) = (bd μ (v - e μ))⁻¹ from rfl, pathSum_inv, pathSum_bd, neg_sub_neg, norm_sub_rev]
        exact h4
      · simp only [stepTo, ite_true] at h3
        rw [show stepBd v (μ, true) = bd μ v from rfl, pathSum_bd]
        exact hκ μ v hl.1 h3
    have h7 : walk (centrePt S F L h v) (refineSteps L (s :: l)) =
        walk (centrePt S F L h v) (List.replicate L s) * walk (centrePt S F L h (stepTo v s)) (refineSteps L l) := by
      rw [refineSteps, List.flatMap_cons, walk_append, walkEnd_centrePt]; rfl
    rw [h7, walk, pathSum_mul, pathSum_mul, add_sub_add_comm, List.length_cons]
    refine (norm_add_le _ _).trans ?_
    push_cast
    linarith

/-- **A function on a bond which enters the inner box** (Core, `lem:box-tree-values`(ii), the second case, in the coordinates of `ℤ⁴`). The function `β` vanishes on the
tree of `(P, P')` and on the bond of the direction `0` to the first corner of `P'`, the function `γ` on the bonds of the finer lattice vanishes on the tree of the next
pair of boxes, and on the bonds of the outermost layer of `P'` the function `β` is within `κ` of the sum of `γ` along the straight path between the centres. The squares
of the norms of the differentials are summed over sets `Π` and `Π_f` which contain the plaquettes of the two shells. -/
theorem sq_norm_crossing_le (hB : ∀ μ, B.c μ + 1 < B.d μ) (H : IsRefinement (B.surface hB) F L h) {K : ℕ} (hK : ∀ ν, B.b ν - B.a ν < K)
    (hKF : ∀ ν, F.b ν - F.a ν < K) {β γ : Fin 4 × Pt → E} (hT : ∀ x, B.Shell x → pathSum β (B.tau x) = 0) (he : β (0, B.c - e 0) = 0)
    (hTF : ∀ x, F.Shell x → pathSum γ (F.tau x) = 0) {P PF : Finset Plq} (hP : ∀ q : Plq, q.In (B.shrink hB).Shell → q ∈ P)
    (hPF : ∀ q : Plq, q.In F.Shell → q ∈ PF) {κ : ℝ} (h0κ : 0 ≤ κ)
    (hκ : ∀ μ w, (B.surface hB).Shell w → (B.surface hB).Shell (w + e μ) →
      ‖β (μ, w) - pathSum γ (walk (centrePt (B.surface hB) F L h w) (List.replicate L (μ, true)))‖ ≤ κ)
    {x : Pt} {s : Step} (hx : B.Shell x) (hy : (B.surface hB).Shell (stepTo x s)) :
    ‖pathSum β (stepBd x s)‖ ^ 2 ≤ K ^ 2 * (1680 * ∑ q ∈ P, ‖dPlq β q‖ ^ 2 + 900 * ∑ q ∈ PF, ‖dPlq γ q‖ ^ 2 + 75 * κ ^ 2) := by
  obtain ⟨Q, q1, q2, q3, q4⟩ := exists_isFilling_crossing hB hK hx hy
  obtain ⟨R, r1, r2, r3, r4⟩ := H.exists_isFilling_refine hKF hy
  obtain ⟨-, -, -, -, -, hlen⟩ := (B.surface hB).exists_steps_eq_append (k := K)
    (fun ν => by have := hK ν; have := B.hac ν; have := B.hdb ν; change B.d ν - B.c ν ≤ _; omega) hy.1
  have hv : ∀ z ∈ verts B.c ((B.surface hB).steps (stepTo x s)), (B.surface hB).Shell z := fun z hz => (B.surface hB).shell_of_mem_verts hy hz
  have hsc := (B.surface hB).shell_of_mem_verts hy (mem_verts_self (B.surface hB).a _)
  have hl' : (((B.surface hB).steps (stepTo x s)).length : ℝ) ≤ 5 * K := by exact_mod_cast hlen
  have a1 := q1.norm_pathSum_le β
  have a2 := r1.norm_pathSum_le γ
  have a3 := (norm_pathSum_walk_sub_refine_le hκ hv).trans (mul_le_mul_of_nonneg_right hl' h0κ)
  have b1 := sq_sum_map_le (f := fun q => ‖dPlq β q‖) q2 q4 fun q hq => hP q (q3 q hq)
  have b2 := sq_sum_map_le (f := fun q => ‖dPlq γ q‖) r2 r4 fun q hq => hPF q (r3 q hq)
  simp only [pathSum_mul, pathSum_inv, pathSum_bd, hT x hx, hT _ (shell_corner_sub (B := B)), he, hTF _ (H.shell_centrePt hsc), hTF _ (H.shell_centrePt hy),
    zero_add, neg_zero, add_zero] at a1 a2
  change ‖pathSum β (walk B.c _) - pathSum γ (walk (centrePt (B.surface hB) F L h (B.surface hB).a) _)‖ ≤ _ at a3
  generalize pathSum γ (walk (centrePt (B.surface hB) F L h (B.surface hB).a) (refineSteps L ((B.surface hB).steps (stepTo x s)))) = f at a2 a3
  generalize pathSum β (walk B.c ((B.surface hB).steps (stepTo x s))) = c at a1 a3
  generalize pathSum β (stepBd x s) = g at a1 ⊢
  generalize (Q.map fun q => ‖dPlq β q‖).sum = A at a1 b1
  generalize (R.map fun q => ‖dPlq γ q‖).sum = A' at a2 b2
  have c1 : ‖g‖ ≤ A + A' + 5 * K * κ := by
    calc ‖g‖ = ‖(g + -c) + f + (c - f)‖ := by congr 1; abel
      _ ≤ ‖g + -c‖ + ‖f‖ + ‖c - f‖ := norm_add₃_le
      _ ≤ _ := add_le_add (add_le_add a1 a2) a3
  have c2 : ‖g‖ ^ 2 ≤ (A + A' + 5 * K * κ) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) c1 2
  have c3 : (A + A' + 5 * K * κ) ^ 2 ≤ 3 * (A ^ 2 + A' ^ 2 + (5 * K * κ) ^ 2) := by
    linarith [sq_nonneg (A - A'), sq_nonneg (A - 5 * K * κ), sq_nonneg (A' - 5 * K * κ)]
  push_cast at b1 b2
  refine c2.trans (c3.trans ?_)
  linarith

/-- **A function on a bond of `P \ P'`** (Core, `lem:box-tree-values`(ii), the first case): if it vanishes on the tree of `(P, P')`, its square is at most `15K²` times
the sum of the squares of its differential. -/
theorem sq_norm_step_le {K : ℕ} (hK : ∀ ν, B.b ν - B.a ν < K) {β : Fin 4 × Pt → E} (hT : ∀ x, B.Shell x → pathSum β (B.tau x) = 0)
    {P : Finset Plq} (hP : ∀ q : Plq, q.In B.Shell → q ∈ P) {x : Pt} {s : Step} (hx : B.Shell x) (hy : B.Shell (stepTo x s)) :
    ‖pathSum β (stepBd x s)‖ ^ 2 ≤ 15 * K ^ 2 * ∑ q ∈ P, ‖dPlq β q‖ ^ 2 := by
  obtain ⟨Q, q1, q2, q3, q4⟩ := exists_isFilling_step hK hx hy
  have a1 := q1.norm_pathSum_le β
  have b1 := sq_sum_map_le (f := fun q => ‖dPlq β q‖) (n := 5 * K ^ 2) (m := 3) (q2.trans (step_card_le hK)) (fun q => (q4 q).trans (by split_ifs <;> omega))
    fun q hq => hP q (q3 q hq)
  simp only [pathSum_mul, pathSum_inv, hT x hx, hT _ hy, zero_add, neg_zero, add_zero] at a1
  refine (pow_le_pow_left₀ (norm_nonneg _) a1 2).trans (b1.trans (le_of_eq ?_))
  push_cast; ring

end Linear

end CoreLean.WilsonLoop.LatticePath
