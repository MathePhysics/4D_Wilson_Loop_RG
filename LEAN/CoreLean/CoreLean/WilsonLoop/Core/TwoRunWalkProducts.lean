module

public import CoreLean.WalkLemmaStatements
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Convex.Combination
public import CoreLean.WilsonLoop.ForMathlib.Topology.Algebra.Module.ContinuousLinearMap.Comp

/-!
# Products of walk terms at two cutoffs

The algebra and (W3) of the Supplement, `lem:two-run-calculus`(i).

* `chainComp_sub_eq_sum` inserts one defect in the restricted product of Core
  `lem:walk-calculus`(ii). The spaces can differ both between positions and between runs.
* `HasFibreMajorant` records (W3) of Core `def:walk-expansion` for an arbitrary first key.
  `HasFibreMajorant.centerMass` and `sum_mul_centerMass_apply` give the defect numbers
  of Supplement `def:two-run-families`, including when all the errors vanish.
* `HasFibreMajorant.mixedProduct` counts the linked tuples and averages over the defect
  position. The number of possible next keys is the only geometric input to the count.

## Implementation notes

`HasLinkBound.sum_prod_le` generalizes `WalkFamilies.chain_majorant` to arbitrary first keys.
For tuples satisfying `WalkFamilies.ChainLinked`, use `RWalk.key` and `linkKeys`.
The bound `card_linkKeys_le` needs the separation hypothesis of `WalkFamilies.chain_majorant`.
At smaller separation the application must supply its own count of possible next keys.

The common kernel in `chainComp_sub_le` is supplied by the mixed block estimates. The
triangle inequality there is a separate input, as in `ObjKind.IsSeminormKind.add_le`.
-/

@[expose] public section

noncomputable section

namespace CoreLean.WilsonLoop

open WalkFamilies Finset

section Averaging

variable {T κ J : Type*}

/-- Nonnegative walk numbers and their common finite-subset bound on each fibre
(Core `eq:walk-expansion-majorant`). For walks, take `key` to be `RWalk.key`,
whose radius lies in `Fin (RW + 1)` as required by `linkKeys`. -/
structure HasFibreMajorant (key : T → κ) (b : T → ℝ) (B : ℝ) : Prop where
  nonneg : ∀ t, 0 ≤ b t
  bound_nonneg : 0 ≤ B
  sum_le : ∀ k (s : Finset T), (∀ t ∈ s, key t = k) → ∑ t ∈ s, b t ≤ B

variable {key : T → κ} {b : T → ℝ} {B B' : ℝ}

/-- Increase the bound in Core `eq:walk-expansion-majorant`, in particular to the larger
of the two runs' bounds (Supplement `def:two-run-families`). -/
theorem HasFibreMajorant.mono (hb : HasFibreMajorant key b B) (h : B ≤ B') :
    HasFibreMajorant key b B' := by
  exact ⟨hb.nonneg, hb.bound_nonneg.trans h, fun k s hs => (hb.sum_le k s hs).trans h⟩

/-- Sum (W3) over the possible next keys (Core `lem:walk-calculus`(ii)). -/
theorem HasFibreMajorant.sum_le_of_mapsTo (hb : HasFibreMajorant key b B)
    {s : Finset T} {keys : Finset κ} (hs : ∀ t ∈ s, key t ∈ keys) :
    ∑ t ∈ s, b t ≤ keys.card * B := by
  classical
  rw [← sum_fiberwise_of_maps_to hs, ← nsmul_eq_mul, ← sum_const (s := keys)]
  exact sum_le_sum fun k _ => hb.sum_le k _ fun _ ht => (mem_filter.mp ht).2

variable [Fintype J] {ε : J → ℝ} {β : J → T → ℝ}

/-- Removing the denominator of the weighted mean in Supplement `lem:two-run-calculus`(i).
When the denominator vanishes every weight vanishes as well. -/
theorem sum_mul_centerMass_apply (hε : ∀ i, 0 ≤ ε i) (β : J → T → ℝ) (t : T) :
    (∑ i, ε i) * univ.centerMass ε β t = ∑ i, ε i * β i t := by
  simpa only [Pi.smul_apply, smul_eq_mul, Finset.sum_apply] using
    congrFun (univ.sum_smul_centerMass β (fun i _ => hε i)) t

/-- The weighted mean in Supplement `lem:two-run-calculus`(i) preserves the exact bound
of Core `eq:walk-expansion-majorant`, also for an empty family or zero total weight. -/
theorem HasFibreMajorant.centerMass (hε : ∀ i, 0 ≤ ε i) (hB : 0 ≤ B)
    (hβ : ∀ i, HasFibreMajorant key (β i) B) :
    HasFibreMajorant key (univ.centerMass ε β) B := by
  have hsum := sum_nonneg (s := univ) fun i _ => hε i
  refine ⟨fun t => ?_, hB, fun k s hs => ?_⟩
  · simp only [Finset.centerMass, Pi.smul_apply, smul_eq_mul, Finset.sum_apply]
    exact mul_nonneg (inv_nonneg.mpr hsum)
      (sum_nonneg fun i _ => mul_nonneg (hε i) ((hβ i).nonneg t))
  · rcases hsum.eq_or_lt with h | h
    · simpa [Finset.centerMass, ← h] using hB
    apply le_of_mul_le_mul_left _ h
    rw [mul_sum, sum_mul]
    simp_rw [sum_mul_centerMass_apply hε]
    rw [sum_comm]
    exact sum_le_sum fun i _ => by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left ((hβ i).sum_le k s hs) (hε i)

/-- Combine mixed estimates with a common kernel factor (Supplement
`lem:two-run-calculus`(i), Core `eq:walk-expansion-term`). Only the value at zero
and subadditivity of the output block seminorm are used. -/
theorem le_sum_mul_centerMass_of_subadditive {E : Type*} [AddCommMonoid E]
    (p : E → ℝ) (hp : p 0 ≤ 0) (hadd : ∀ x y, p (x + y) ≤ p x + p y)
    (hε : ∀ i, 0 ≤ ε i) (β : J → T → ℝ) (t : T) (K : ℝ) (v : J → E)
    (hv : ∀ i, p (v i) ≤ ε i * β i t * K) :
    p (∑ i, v i) ≤ (∑ i, ε i) * univ.centerMass ε β t * K := by
  rw [sum_mul_centerMass_apply hε, sum_mul]
  exact (le_sum_of_subadditive p hp hadd univ v).trans (sum_le_sum fun i _ => hv i)

end Averaging

/-- A mixed product with `D i` inserted at position `i` (Supplement `lem:two-run-calculus`(i)).
Keep the A restrictions through position `i` and the B restrictions from `i + 1` onwards. -/
def chainDefectTerm : (n : ℕ) → (A B : Fin (n + 1) → Type) →
    [∀ i, NormedAddCommGroup (A i)] → [∀ i, NormedSpace ℂ (A i)] →
    [∀ i, NormedAddCommGroup (B i)] → [∀ i, NormedSpace ℂ (B i)] →
    (RA : ∀ i, A i →L[ℂ] A i) → (RB : ∀ i, B i →L[ℂ] B i) →
    (KA : ∀ i : Fin n, A i.succ →L[ℂ] A i.castSucc) →
    (KB : ∀ i : Fin n, B i.succ →L[ℂ] B i.castSucc) →
    (D : ∀ i : Fin n, B i.succ →L[ℂ] A i.castSucc) →
    Fin n → B (Fin.last n) →L[ℂ] A 0
  | 0, _, _, _, _, _, _, _, _, _, _, _, i => i.elim0
  | n + 1, A, B, _, _, _, _, RA, RB, KA, KB, D, i =>
    Fin.cases
      ((RA 0).comp ((D 0).comp (chainComp n (fun j => B j.succ)
        (fun j => RB j.succ) (fun j => KB j.succ))))
      (fun j => (RA 0).comp ((KA 0).comp (chainDefectTerm n
        (fun k => A k.succ) (fun k => B k.succ) (fun k => RA k.succ) (fun k => RB k.succ)
        (fun k => KA k.succ) (fun k => KB k.succ) (fun k => D k.succ) j))) i

section Recursion

variable {n : ℕ} (A B : Fin (n + 2) → Type)
    [∀ i, NormedAddCommGroup (A i)] [∀ i, NormedSpace ℂ (A i)]
    [∀ i, NormedAddCommGroup (B i)] [∀ i, NormedSpace ℂ (B i)]
    (RA : ∀ i, A i →L[ℂ] A i) (RB : ∀ i, B i →L[ℂ] B i)
    (KA : ∀ i : Fin (n + 1), A i.succ →L[ℂ] A i.castSucc)
    (KB : ∀ i : Fin (n + 1), B i.succ →L[ℂ] B i.castSucc)
    (D : ∀ i : Fin (n + 1), B i.succ →L[ℂ] A i.castSucc)

/-- A defect in the first factor leaves a B tail (Supplement `lem:two-run-calculus`(i)). -/
@[simp] theorem chainDefectTerm_zero :
    chainDefectTerm (n + 1) A B RA RB KA KB D 0 =
      (RA 0).comp ((D 0).comp (chainComp n (fun j => B j.succ)
        (fun j => RB j.succ) (fun j => KB j.succ))) :=
  rfl

/-- A later defect leaves the A head intact (Supplement `lem:two-run-calculus`(i)). -/
@[simp] theorem chainDefectTerm_succ (i : Fin n) :
    chainDefectTerm (n + 1) A B RA RB KA KB D i.succ =
      (RA 0).comp ((KA 0).comp (chainDefectTerm n
        (fun k => A k.succ) (fun k => B k.succ) (fun k => RA k.succ) (fun k => RB k.succ)
        (fun k => KA k.succ) (fun k => KB k.succ) (fun k => D k.succ) i)) :=
  rfl

end Recursion

section Products

variable (n : ℕ) (A B : Fin (n + 1) → Type)
    [∀ i, NormedAddCommGroup (A i)] [∀ i, NormedSpace ℂ (A i)]
    [∀ i, NormedAddCommGroup (B i)] [∀ i, NormedSpace ℂ (B i)]
    (RA : ∀ i, A i →L[ℂ] A i) (RB : ∀ i, B i →L[ℂ] B i)
    (KA : ∀ i : Fin n, A i.succ →L[ℂ] A i.castSucc)
    (KB : ∀ i : Fin n, B i.succ →L[ℂ] B i.castSucc)
    (P : ∀ i, B i →L[ℂ] A i)

variable {n A B} in
/-- The defects of the individual factors in Supplement `lem:two-run-calculus`(i).
At position `i`, compare after the B factor or before the A factor. -/
def chainDefect (i : Fin n) : B i.succ →L[ℂ] A i.castSucc :=
  (P i.castSucc).comp (KB i) - (KA i).comp (P i.succ)

variable {n A B} in
@[simp] theorem chainDefect_apply (i : Fin n) :
    chainDefect KA KB P i = (P i.castSucc).comp (KB i) - (KA i).comp (P i.succ) :=
  rfl

/-- The telescope of Supplement `lem:two-run-calculus`(i) for restrictions commuting with
the comparisons. At length zero this is just commutation at the sole position. -/
theorem chainComp_sub_eq_sum (hR : ∀ i, (P i).comp (RB i) = (RA i).comp (P i)) :
    (P 0).comp (chainComp n B RB KB) - (chainComp n A RA KA).comp (P (Fin.last n)) =
      ∑ i, chainDefectTerm n A B RA RB KA KB (chainDefect KA KB P) i := by
  induction n with
  | zero =>
    rw [chainComp, chainComp, Fin.sum_univ_zero, sub_eq_zero]
    exact hR 0
  | succ n ih =>
    have ht := ih (fun i => A i.succ) (fun i => B i.succ)
      (fun i => RA i.succ) (fun i => RB i.succ)
      (fun i => KA i.succ) (fun i => KB i.succ) (fun i => P i.succ)
      (fun i => hR i.succ)
    let u := chainComp n (fun i => A i.succ) (fun i => RA i.succ) (fun i => KA i.succ)
    let v := chainComp n (fun i => B i.succ) (fun i => RB i.succ) (fun i => KB i.succ)
    have step := ContinuousLinearMap.comp_sub_comp_eq_add
      (P 0) (P (Fin.succ 0)) (P (Fin.last n).succ) (KA 0) (KB 0) u v
    rw [ht] at step
    rw [Fin.sum_univ_succ, chainDefectTerm_zero, chainDefect_apply]
    simp_rw [chainDefectTerm_succ]
    -- Unfold the head of `chainComp` to identify `Fin.castSucc 0` with `0` before using `hR`.
    change ((P 0).comp (RB 0)).comp ((KB 0).comp v) -
      (RA 0).comp (((KA 0).comp u).comp (P (Fin.last n).succ)) = _
    rw [hR 0]
    refine (ContinuousLinearMap.comp_sub (RA 0) ((P 0).comp ((KB 0).comp v))
      (((KA 0).comp u).comp (P (Fin.last n).succ))).symm.trans ?_
    refine (congrArg (RA 0).comp step).trans ?_
    rw [ContinuousLinearMap.comp_add]
    refine congrArg₂ (· + ·) rfl ?_
    exact ContinuousLinearMap.comp_finsetSum ((RA 0).comp (KA 0)) _

/-- Apply the mixed bounds to the actual product difference (Supplement
`lem:two-run-calculus`(i)). The common factor `K` can include the spacing and the
kernel sum of Core `eq:walk-expansion-term` with the enlarged end cubes. -/
theorem chainComp_sub_le (hR : ∀ i, (P i).comp (RB i) = (RA i).comp (P i))
    (p : A 0 → ℝ) (hp : p 0 ≤ 0) (hadd : ∀ x y, p (x + y) ≤ p x + p y)
    {ε : Fin n → ℝ} (hε : ∀ i, 0 ≤ ε i) {T : Type*} (β : Fin n → T → ℝ)
    (t : T) (K : ℝ) (x : B (Fin.last n))
    (hterm : ∀ i, p (chainDefectTerm n A B RA RB KA KB (chainDefect KA KB P) i x) ≤
      ε i * β i t * K) :
    p (P 0 (chainComp n B RB KB x) - chainComp n A RA KA (P (Fin.last n) x)) ≤
      (∑ i, ε i) * univ.centerMass ε β t * K := by
  have h := congrArg (fun F : B (Fin.last n) →L[ℂ] A 0 => F x)
    (chainComp_sub_eq_sum n A B RA RB KA KB P hR)
  simp only [sub_apply, ContinuousLinearMap.comp_apply, _root_.sum_apply] at h
  rw [h]
  exact le_sum_mul_centerMass_of_subadditive p hp hadd hε β t K _ hterm

end Products

section Linked

variable {T κ : Type*} {m : ℕ} {I : Fin (m + 1) → Type*}
    {key : ∀ j, I j → κ} {f : T → ∀ j, I j} {N : ℝ}

/-- The link count used in Core `lem:walk-calculus`(ii). On the family `T` of tuples,
each entry determines at most `N` possible first keys for its successor. -/
def HasLinkBound (key : ∀ j, I j → κ) (f : T → ∀ j, I j) (N : ℝ) : Prop :=
  ∀ (i : Fin m) (x : I i.castSucc), ∃ keys : Finset κ, (keys.card : ℝ) ≤ N ∧
    ∀ t, f t i.castSucc = x → key i.succ (f t i.succ) ∈ keys

/-- The product count in Core `lem:walk-calculus`(ii) for arbitrary keys. Allow a set
of initial keys so that the induction applies to the tails over a fixed head. -/
theorem HasLinkBound.sum_prod_le (hlink : HasLinkBound key f N) (hN : 0 ≤ N)
    {b : ∀ j, I j → ℝ} {B : Fin (m + 1) → ℝ}
    (hb : ∀ j, HasFibreMajorant (key j) (b j) (B j))
    (s : Finset T) (hinj : Set.InjOn f s) (keys : Finset κ)
    (hs : ∀ t ∈ s, key 0 (f t 0) ∈ keys) :
    ∑ t ∈ s, ∏ j, b j (f t j) ≤ keys.card * (N ^ m * ∏ j, B j) := by
  classical
  induction m generalizing s keys <;>
  have head : ∑ x ∈ s.image (fun t => f t 0), b 0 x ≤ keys.card * B 0 := by
    apply (hb 0).sum_le_of_mapsTo
    intro x hx
    obtain ⟨t, ht, rfl⟩ := mem_image.mp hx
    exact hs t ht
  case zero =>
    have h : Set.InjOn (fun t => f t 0) s := by
      intro t ht u hu e
      apply hinj ht hu
      funext i
      rw [show i = 0 from Fin.ext (Nat.lt_one_iff.mp i.isLt)]
      exact e
    rw [sum_image h] at head
    simpa using head
  case succ m ih =>
    let C := N ^ m * ∏ j : Fin (m + 1), B j.succ
    have hC : 0 ≤ C := mul_nonneg (pow_nonneg hN _)
      (prod_nonneg fun j _ => (hb j.succ).bound_nonneg)
    have htail : HasLinkBound (fun j => key j.succ) (fun t j => f t j.succ) N :=
      fun i => hlink i.succ
    have hfib (x : I 0) :
        ∑ t ∈ s with f t 0 = x, ∏ j, b j (f t j) ≤ b 0 x * (N * C) := by
      obtain ⟨K, hK, hx⟩ := hlink 0 x
      let S := s.filter fun t => f t 0 = x
      have hi : Set.InjOn (fun t j => f t (Fin.succ j)) S := by
        intro t ht u hu e
        obtain ⟨hts, htx⟩ := mem_filter.mp ht
        obtain ⟨hus, hux⟩ := mem_filter.mp hu
        apply hinj hts hus
        exact funext (Fin.cases (htx.trans hux.symm) (congrFun e))
      have hsum : ∑ t ∈ S, ∏ j : Fin (m + 1), b j.succ (f t j.succ) ≤ K.card * C :=
        ih htail (fun j => hb j.succ) S hi K (fun t ht => hx t (mem_filter.mp ht).2)
      refine le_trans ?_ (mul_le_mul_of_nonneg_left
        (hsum.trans (mul_le_mul_of_nonneg_right hK hC)) ((hb 0).nonneg x))
      rw [mul_sum]
      exact le_of_eq (sum_congr rfl fun t ht => by
        rw [Fin.prod_univ_succ, (mem_filter.mp ht).2])
    rw [← sum_fiberwise_of_maps_to (g := fun t => f t 0) (t := s.image fun t => f t 0)
      (fun t ht => mem_image_of_mem _ ht)]
    refine (sum_le_sum fun x _ => hfib x).trans ?_
    rw [← sum_mul]
    refine (mul_le_mul_of_nonneg_right head (mul_nonneg hN hC)).trans_eq ?_
    rw [Fin.prod_univ_succ, pow_succ]
    unfold C
    ring

/-- The linked product with composition factor `c ^ m` satisfies (W3) for a single
initial key (Core `lem:walk-calculus`(ii)). For the subtype of linked tuples take
`f = Subtype.val`, with injectivity given by `Subtype.val_injective`. -/
theorem HasFibreMajorant.linkedProduct {c : ℝ} (hc : 0 ≤ c) (hN : 0 ≤ N)
    (hf : Function.Injective f) (hlink : HasLinkBound key f N)
    {b : ∀ j, I j → ℝ} {B : Fin (m + 1) → ℝ}
    (hb : ∀ j, HasFibreMajorant (key j) (b j) (B j)) :
    HasFibreMajorant (fun t => key 0 (f t 0)) (fun t => c ^ m * ∏ j, b j (f t j))
      (c ^ m * (N ^ m * ∏ j, B j)) := by
  classical
  have hc' := pow_nonneg hc m
  refine ⟨fun t => mul_nonneg hc' (prod_nonneg fun j _ => (hb j).nonneg (f t j)),
    mul_nonneg hc' (mul_nonneg (pow_nonneg hN _) (prod_nonneg fun j _ =>
      (hb j).bound_nonneg)), fun k s hs => ?_⟩
  have h := hlink.sum_prod_le hN hb s hf.injOn {k} fun t ht => mem_singleton.mpr (hs t ht)
  rw [card_singleton, Nat.cast_one, one_mul] at h
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left h hc'

/-- The number `β⁽ⁱ⁾` in Supplement `lem:two-run-calculus`(i), with `c = c₁(δ)L^S`.
The defect number replaces just the factor at `i`. -/
def mixedWalkWeight (c : ℝ) (a b d : ∀ j, I j → ℝ) (f : T → ∀ j, I j)
    (i : Fin (m + 1)) (t : T) : ℝ :=
  c ^ m * ∏ j, (if j < i then a j else if j = i then d j else b j) (f t j)

variable {c : ℝ} {a b d : ∀ j, I j → ℝ} {A B : Fin (m + 1) → ℝ}

/-- Each mixed product satisfies (W3) with the same constant (Supplement
`lem:two-run-calculus`(i)). The composition factor `c ^ m` is separate from the link
count `N ^ m` in Core `lem:walk-calculus`(ii). -/
theorem HasFibreMajorant.mixedTerm (hc : 0 ≤ c) (hN : 0 ≤ N)
    (hf : Function.Injective f) (hlink : HasLinkBound key f N)
    (ha : ∀ j, HasFibreMajorant (key j) (a j) (A j))
    (hb : ∀ j, HasFibreMajorant (key j) (b j) (B j))
    (hd : ∀ j, HasFibreMajorant (key j) (d j) (max (A j) (B j))) (i : Fin (m + 1)) :
    HasFibreMajorant (fun t => key 0 (f t 0)) (mixedWalkWeight c a b d f i)
      (c ^ m * (N ^ m * ∏ j, max (A j) (B j))) := by
  unfold mixedWalkWeight
  apply linkedProduct hc hN hf hlink
  intro j
  split_ifs
  · exact (ha j).mono (le_max_left _ _)
  · exact hd j
  · exact (hb j).mono (le_max_right _ _)

/-- The averaged numbers for the linked tuples satisfy (W3) with the product constant
of Core `lem:walk-calculus`(ii), unchanged by the number or size of the defects
(Supplement `lem:two-run-calculus`(i)). -/
theorem HasFibreMajorant.mixedProduct (hc : 0 ≤ c) (hN : 0 ≤ N)
    (hf : Function.Injective f) (hlink : HasLinkBound key f N)
    (ha : ∀ j, HasFibreMajorant (key j) (a j) (A j))
    (hb : ∀ j, HasFibreMajorant (key j) (b j) (B j))
    (hd : ∀ j, HasFibreMajorant (key j) (d j) (max (A j) (B j)))
    {ε : Fin (m + 1) → ℝ} (hε : ∀ i, 0 ≤ ε i) :
    HasFibreMajorant (fun t => key 0 (f t 0))
      (univ.centerMass ε (mixedWalkWeight c a b d f))
      (c ^ m * (N ^ m * ∏ j, max (A j) (B j))) := by
  have h := mixedTerm hc hN hf hlink ha hb hd
  exact centerMass hε (h 0).bound_nonneg h

end Linked

end CoreLean.WilsonLoop
