module

public import CoreLean.WilsonLoop.Core.AssignedTermShares
public import CoreLean.WilsonLoop.Core.DomainSum
public import CoreLean.WilsonLoop.Core.CollectedBound

/-!
# Counting the terms assigned to a domain

Core, `cor:assigned-terms`(iii), `prop:r-local-terms`(iii). First reserve decay in the
size of the term and half the excess decay in the parameter count. The sum over triples
uses only the cubes of the assigned domain. In particular no count of linkings or of
minimising inner sets enters the bound.
-/

@[expose] public section

open Finset Real
open scoped Classical

noncomputable section

namespace CoreLean.WilsonLoop

open Cubes

namespace Cubes

theorem assignedMean_le_one {ι α : Type*} {I : Finset ι} {f : ι → α → ℝ} {Y : α}
    (h : ∀ i ∈ I, f i Y ≤ 1) : assignedMean I f Y ≤ 1 := by
  rcases I.eq_empty_or_nonempty with rfl | hi
  · simp [assignedMean]
  have hp : (0 : ℝ) < #I := by exact_mod_cast card_pos.2 hi
  refine (div_le_iff₀ hp).2 ?_
  simpa using (sum_le_sum h)

theorem assignedPiece_le_one {m : ℕ} [NeZero m] {N A P D Y : Finset (Fin 4 → ZMod m)}
    {σ : ℕ → Finset (Fin 4 → ZMod m)} {R : ℕ} :
    assignedPiece N A P D σ R Y ≤ 1 := by
  refine assignedMean_le_one fun T _ ↦ assignedMean_le_one fun Λ _ ↦ ?_
  unfold assignedPair
  split <;> norm_num

/-- No overcount even when distinct marks yield the same domain. -/
theorem assignedBody_le_one {m : ℕ} [NeZero m] {N A P D Y : Finset (Fin 4 → ZMod m)}
    {σ : ℕ → Finset (Fin 4 → ZMod m)} {R : ℕ} :
    assignedBody N A P D σ R Y ≤ 1 :=
  assignedMean_le_one fun _ _ ↦ assignedPiece_le_one

end Cubes

namespace CubeGrid

variable {n : ℕ} [NeZero n] {g : CubeGrid n} {Y B S : Finset g.Idx}
  {κ : Type*} [Fintype κ] {X J : κ → Finset g.Idx} {σ : ℕ → Finset g.Idx}
  {R : ℕ} {a k kT k₁ M : ℝ}

/-- The factor which remains after charging for the linked domain, the connected set
and the three subsets. -/
def assignedReserve (g : CubeGrid n) (B : Finset g.Idx) (a : ℝ) (q : ℕ) : ℝ :=
  exp (-g.linSize B - a * q)

/-- The numerical inequality in the proof of `cor:assigned-terms`(iii). -/
theorem assigned_decay {v : ℂ} {q : ℕ} (hM : 0 ≤ M) (hk : 0 ≤ k + 3)
    (hT : k + kappaC + 4 ≤ kT) (ha : 0 ≤ a) (h₁ : 420 * (k + 3) + 2 * a ≤ k₁ - 1)
    (hd : g.linSize Y ≤ g.linSize B + 420 * q)
    (hq : #(σ 0) + #(σ 1) + #(σ 2) ≤ q)
    (hv : ‖v‖ ≤ M * exp (-kT * g.linSize B) * exp (-(k₁ - 1) * q)) :
    ‖v‖ ≤ M * g.assignedReserve B a q * exp (-(kappaC * g.linSize B)) *
      exp (-(k + 3) * g.linSize Y) *
      (exp (-a) ^ #(σ 0) * exp (-a) ^ #(σ 1) * exp (-a) ^ #(σ 2)) := by
  have hc : (#(σ 0) : ℝ) + #(σ 1) + #(σ 2) ≤ q := by exact_mod_cast hq
  refine hv.trans ?_
  simp only [assignedReserve, ← exp_nat_mul, mul_assoc, ← exp_add]
  refine mul_le_mul_of_nonneg_left (exp_le_exp.2 ?_) hM
  linarith only [mul_le_mul_of_nonneg_left hd hk, mul_le_mul_of_nonneg_left hc ha,
    mul_le_mul_of_nonneg_right hT (linSize_nonneg B),
    mul_le_mul_of_nonneg_right h₁ (Nat.cast_nonneg (α := ℝ) q)]

/-- **The bound for the share on one domain**. The connectivity and minimal joins
come from the coefficient when its value is nonzero. -/
theorem norm_assignedShare_mul_le {v : ℂ} (hM : 0 ≤ M) (hk : 0 ≤ k + 3)
    (hT : k + kappaC + 4 ≤ kT) (ha : 0 ≤ a) (h₁ : 420 * (k + 3) + 2 * a ≤ k₁ - 1)
    (hg : PieceGeometry X J B S R) (hσ : ∀ i < 3, Disjoint (σ i) (innerCubes X))
    (hc : v ≠ 0 → ((nearGraph g.num 3).induce
      (indexDomain X (B ∪ S) σ 3 : Set g.Idx)).Connected)
    (hv : ‖v‖ ≤ M * exp (-kT * g.linSize B) * exp (-(k₁ - 1) * pieceCount X J σ 3)) :
    ‖(assignedShare X J B S σ R Y : ℂ) * v‖ ≤
      M * g.assignedReserve B a (pieceCount X J σ 3) * exp (-(kappaC * g.linSize B)) *
        exp (-(k + 3) * g.linSize Y) *
        (exp (-a) ^ #(σ 0) * exp (-a) ^ #(σ 1) * exp (-a) ^ #(σ 2)) := by
  by_cases hz : v = 0
  · rw [hz, mul_zero, norm_zero]
    unfold assignedReserve
    positivity
  by_cases hy : assignedShare X J B S σ R Y = 0
  · rw [hy, Complex.ofReal_zero, zero_mul, norm_zero]
    unfold assignedReserve
    positivity
  rw [norm_mul, Complex.norm_real, assignedShare, Real.norm_of_nonneg (assignedPiece_nonneg _)]
  refine (mul_le_of_le_one_left (norm_nonneg v) assignedPiece_le_one).trans ?_
  obtain ⟨T, ht, Λ, hl, rfl⟩ := exists_of_assignedShare_ne_zero hy
  refine assigned_decay hM hk hT ha h₁ (linSize_linkedUnion_le hg hσ ht (hc hz) hl) ?_ hv
  simp only [pieceCount, sum_range_succ, sum_range_zero]
  omega

/-- A nonempty triple pays the reserved exponential in `R`; for an empty triple
the reserve is the exponential of the size of the term. -/
theorem assignedReserve_le (hg : PieceGeometry X J B S R) (ha : 0 ≤ a)
    (hσ : ∀ i < 3, Disjoint (σ i) (innerCubes X)) (hy : assignedShare X J B S σ R Y ≠ 0)
    {d : ℝ} (hd : (∀ i < 3, σ i = ∅) → d ≤ g.linSize B) :
    g.assignedReserve B a (pieceCount X J σ 3) ≤ exp (-d) + exp (-a * R) := by
  unfold assignedReserve
  by_cases he : ∀ i < 3, σ i = ∅
  · refine le_add_of_le_of_nonneg (exp_le_exp.2 ?_) (exp_pos _).le
    exact (sub_le_self _ (mul_nonneg ha (Nat.cast_nonneg _))).trans (neg_le_neg (hd he))
  push Not at he
  obtain ⟨i, hi, hne⟩ := he
  obtain ⟨T, ht, _, _, _⟩ := exists_of_assignedShare_ne_zero hy
  have hq : (R : ℝ) ≤ pieceCount (g := g) X J σ 3 := by
    exact_mod_cast (lt_pieceCount (g := g) hg hσ ht hi hne).le
  refine le_add_of_nonneg_of_le (exp_pos _).le (exp_le_exp.2 ?_)
  linarith only [linSize_nonneg B, mul_le_mul_of_nonneg_left hq ha]

/-- The three powerset sums of `cor:assigned-terms`(iii). -/
theorem sum_assigned_triples_le (hY : IsConn Y) (ha : 3 * 2 ^ 9 * exp (-a) ≤ 1) :
    (∑ U ∈ Y.powerset, ∑ V ∈ Y.powerset, ∑ W ∈ Y.powerset,
      exp (-a) ^ #U * exp (-a) ^ #V * exp (-a) ^ #W) ≤ exp (1 + g.linSize Y) := by
  have hpow : ∑ U ∈ Y.powerset, exp (-a) ^ #U = (1 + exp (-a)) ^ #Y := by
    simpa only [prod_const] using (prod_one_add (f := fun _ ↦ exp (-a)) Y).symm
  simp only [← mul_sum, ← sum_mul, hpow]
  have he : (1 + exp (-a)) ^ #Y ≤ exp ((#Y : ℝ) * exp (-a)) := by
    rw [exp_nat_mul]
    exact pow_le_pow_left₀ (by positivity) (by rw [add_comm]; exact add_one_le_exp _) _
  have hp := pow_le_pow_left₀ (by positivity) he 3
  rw [show (3 : ℕ) = 2 + 1 by rfl, pow_succ, sq, pow_succ, sq] at hp
  refine hp.trans ?_
  rw [← exp_add, ← exp_add, exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_right (card_le_two_pow_nine_mul g hY) (exp_pos (-a)).le,
    mul_le_mul_of_nonneg_right ha (add_nonneg zero_le_one (linSize_nonneg Y))]

/-- The sets of the terms in `Y`, counted once each, with the rate left for the
domain sum. -/
theorem sum_assigned_sets_le (g : CubeGrid n) (Y : Finset g.Idx) :
    ∑ B ∈ domains g.num with B ⊆ Y, exp (-(kappaC * g.linSize B)) ≤
      #Y * PolymerGrid.D7 := by
  let f := fun B ↦ exp (-(kappaC * g.linSize B))
  calc
    _ ≤ ∑ c ∈ Y, ∑ B ∈ domains g.num with c ∈ B, f B := by
      simp only [sum_filter]
      rw [sum_comm (s := Y)]
      refine sum_le_sum fun B hB ↦ ?_
      split
      next h =>
        obtain ⟨c, hc⟩ := (mem_domains.1 hB).nonempty
        exact (ite_eq_left hc).symm.le.trans (single_le_sum (f := fun x ↦ if x ∈ B then f B else 0)
          (fun _ _ ↦ by unfold f; split <;> positivity) (h hc))
      next => exact sum_nonneg fun _ _ ↦ by unfold f; split <;> positivity
    _ ≤ ∑ _c ∈ Y, PolymerGrid.D7 := sum_le_sum fun c _ ↦
      g.sum_exp_neg_linSize_le_D7 le_rfl c
    _ = _ := by rw [sum_const, nsmul_eq_mul]


variable {ι : Type*}

/-- Count triples for one term. A term at the pair can be included with just the
empty triple. Several linkings of the same triple have already been averaged. -/
theorem norm_sum_assigned_triples_le (hY : IsConn Y) (ha : 3 * 2 ^ 9 * exp (-a) ≤ 1)
    (I : Finset ι) (v : ι → ℂ) (σ : ι → ℕ → Finset g.Idx) (hM : 0 ≤ M)
    (hinj : Set.InjOn (fun i ↦ (σ i 0, σ i 1, σ i 2)) ↑I)
    (h : ∀ i ∈ I, v i ≠ 0 → (∀ j < 3, σ i j ⊆ Y) ∧
      ‖v i‖ ≤ M * (exp (-a) ^ #(σ i 0) * exp (-a) ^ #(σ i 1) * exp (-a) ^ #(σ i 2))) :
    ‖∑ i ∈ I, v i‖ ≤ M * exp (1 + g.linSize Y) := by
  let f := fun p : Finset g.Idx × Finset g.Idx × Finset g.Idx ↦
    M * (exp (-a) ^ #p.1 * exp (-a) ^ #p.2.1 * exp (-a) ^ #p.2.2)
  rw [← sum_filter_ne_zero I]
  refine (norm_sum_le _ _).trans (le_trans (b := ∑ p ∈ Y.powerset ×ˢ Y.powerset ×ˢ Y.powerset,
    f p) ?_ ?_)
  · refine sum_le_sum_of_injOn (fun i ↦ (σ i 0, σ i 1, σ i 2))
      (hinj.mono (filter_subset _ _)) ?_ ?_ (fun _ _ _ ↦ by unfold f; positivity)
    · intro p hp
      obtain ⟨i, hi, rfl⟩ := mem_image.1 hp
      have hs := (h i (mem_filter.1 hi).1 (mem_filter.1 hi).2).1
      exact mem_product.2 ⟨mem_powerset.2 (hs 0 (by decide)), mem_product.2
        ⟨mem_powerset.2 (hs 1 (by decide)), mem_powerset.2 (hs 2 (by decide))⟩⟩
    · exact fun i hi ↦ (h i (mem_filter.1 hi).1 (mem_filter.1 hi).2).2
  · simp only [sum_product, f, ← mul_sum]
    simpa only [← mul_sum] using mul_le_mul_of_nonneg_left (sum_assigned_triples_le hY ha) hM

/-- Count terms with a common set together. The multiplicity includes base points,
scales and kinds of terms. -/
theorem sum_assigned_terms_le (g : CubeGrid n) (Y : Finset g.Idx)
    (I : Finset ι) (P : ι → Finset g.Idx) (W : ι → ℝ) (hM : 0 ≤ M)
    (hP : ∀ i ∈ I, IsConn (P i) ∧ P i ⊆ Y)
    (hW : ∀ B ∈ domains g.num, B ⊆ Y → ∑ i ∈ I with P i = B, W i ≤ M) :
    ∑ i ∈ I, W i * exp (-(kappaC * g.linSize (P i))) ≤ M * (#Y * PolymerGrid.D7) := by
  let D := (domains g.num).filter fun B ↦ B ⊆ Y
  have hm : ∀ i ∈ I, P i ∈ D := fun i hi ↦ mem_filter.2
    ⟨mem_domains.2 (hP i hi).1, (hP i hi).2⟩
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (g.sum_assigned_sets_le Y) hM)
  rw [← sum_fiberwise_of_maps_to hm, mul_sum]
  refine sum_le_sum fun B hB ↦ ?_
  have hb := hW B (mem_filter.1 hB).1 (mem_filter.1 hB).2
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hb (exp_pos _).le)
  rw [sum_mul]
  exact le_of_eq (sum_congr rfl fun i hi ↦ by rw [(mem_filter.1 hi).2])

/-- **The exponential bound for the sum on one domain** (Core, `cor:assigned-terms`(iii)).
`I` indexes terms whose sets lie in `Y`; `W` includes the reserved small factors. -/
theorem norm_sum_assigned_le {β : Type*} (hY : IsConn Y) (ha : 3 * 2 ^ 9 * exp (-a) ≤ 1)
    (I : Finset ι) (P : ι → Finset g.Idx) (W : ι → ℝ) (hM : 0 ≤ M)
    (hP : ∀ i ∈ I, IsConn (P i) ∧ P i ⊆ Y) (hw : ∀ i ∈ I, 0 ≤ W i)
    (hW : ∀ B ∈ domains g.num, B ⊆ Y → ∑ i ∈ I with P i = B, W i ≤ M)
    (K : ι → Finset β) (v : ι → β → ℂ) (σ : β → ℕ → Finset g.Idx)
    (hinj : ∀ i ∈ I, Set.InjOn (fun u ↦ (σ u 0, σ u 1, σ u 2)) ↑(K i))
    (h : ∀ i ∈ I, ∀ u ∈ K i, v i u ≠ 0 → (∀ j < 3, σ u j ⊆ Y) ∧
      ‖v i u‖ ≤ W i * exp (-(kappaC * g.linSize (P i))) * exp (-(k + 3) * g.linSize Y) *
        (exp (-a) ^ #(σ u 0) * exp (-a) ^ #(σ u 1) * exp (-a) ^ #(σ u 2))) :
    ‖∑ i ∈ I, ∑ u ∈ K i, v i u‖ ≤
      (M * 2 ^ 9 * PolymerGrid.D7 * exp 1) * exp (-k * g.linSize Y) := by
  have hD := PolymerGrid.D7_pos
  have he := g.sum_assigned_terms_le Y I P W hM hP hW
  refine (norm_sum_le _ _).trans ((sum_le_sum fun i hi ↦ norm_sum_assigned_triples_le
    hY ha (K i) (v i) σ (mul_nonneg (mul_nonneg (hw i hi) (exp_pos _).le)
      (exp_pos _).le) (hinj i hi) (h i hi)).trans ?_)
  rw [← sum_mul, ← sum_mul]
  have hd := he.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (card_le_exp_linSize hY) hD.le) hM)
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hd (exp_pos _).le)
    (exp_pos _).le).trans ?_
  have hr : exp (g.linSize Y) * exp (-(k + 3) * g.linSize Y) * exp (1 + g.linSize Y) ≤
      exp 1 * exp (-k * g.linSize Y) := by
    rw [← exp_add, ← exp_add, ← exp_add, exp_le_exp]
    linarith only [linSize_nonneg Y]
  convert mul_le_mul_of_nonneg_left hr
    (show 0 ≤ M * 2 ^ 9 * PolymerGrid.D7 by positivity) using 1 <;> ring

/-- The constants in the core give the required split of the parameter exponent. -/
theorem assigned_rate {k' : ℝ} (hk : k' ≤ 2 * k) (h₁ : 2 ^ 10 * k ≤ k₁) :
    420 * (k' + 3) + 2 * ((184 * k - 1261) / 2) ≤ k₁ - 1 := by
  linarith


open Filter in
/-- Uniform smallness of the reserves of `cor:assigned-terms`(iii). Put `x = ℓ_n`.
A power of the inverse coupling contributes a linear term in the exponent. This
also permits any fixed power of the coupling on the right by increasing `b`. -/
theorem eventually_assigned_small {a ε : ℝ} (ha : 0 < a) (hε : 0 < ε)
    (p b C : ℝ) (hC : 0 ≤ C) :
    ∀ᶠ x : ℝ in atTop, ∀ R : ℝ, x ^ 2 ≤ R →
      C * x ^ p * exp (b * x - a * R) ≤ ε := by
  have ht := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero p 1 zero_lt_one).const_mul C
  rw [mul_zero] at ht
  filter_upwards [ht.eventually (gt_mem_nhds hε), eventually_ge_atTop 0,
      eventually_ge_atTop ((b + 1) / a)] with x hx hp hb R hr
  have he : b * x - a * R ≤ -1 * x := by
    linarith only [mul_le_mul_of_nonneg_right ((div_le_iff₀ ha).1 hb) hp,
      mul_le_mul_of_nonneg_left hr ha.le]
  refine (mul_le_mul_of_nonneg_left (exp_le_exp.2 he) (by positivity : 0 ≤ C * x ^ p)).trans ?_
  rw [mul_assoc]
  exact hx.le

end CubeGrid

end CoreLean.WilsonLoop

end
