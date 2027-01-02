module

public import CoreLean.WilsonLoop.Proof.StepGroup

/-!
# The production sum at a cube or traversal

## Main definitions and statements

* `StepGroup.IsSingleMember` means the group's only constituent is an old member.
* `StepGroup.IsMadeAt` excludes the groups satisfying `StepGroup.IsSingleMember`.
* `StepGroup.SizeBound` is the cube estimate of [WL] `thm:size-bound`.
* `StepGroup.tsum_indicator_isMadeAt_le_two_mul` passes from a bound at every cube to a cube or a
  traversal, which two cubes cover.
* `StepGroup.SizeBound.tsum_indicator_le_of_isMadeAt` is the case of the cube estimate.
* `StepGroup.tsum_production_le` gives [WL] `eq:size-bound`, including the spare exponent.

## Implementation notes

The product bounds and the total on the right are parameters. This lets the same argument
apply on other evaluation sets and to other lists of vertex kinds. Starting sites suffice
to charge a traversal to at most two cubes, even when the block size is one.

## References

[WL] `lem:group-covering`, `thm:size-bound`, `eq:size-bound-new`, `cor:production-bound`.
-/

@[expose] public section

open Finset
open scoped ENNReal

noncomputable section

namespace CoreLean.WilsonLoop

variable {κ : Type*} [DecidableEq κ]

/-- [WL] `cor:production-bound`. For a fixed traversal choose at most two cubes which
meet every group at that traversal. The cubes depend only on the loop and traversal. -/
theorem IsStepLoops.exists_cubes_of_traversal {n m s : ℕ} [NeZero n] [NeZero m]
    {γ : κ → List (Bond n)} {h : s * m = n} {ℓ : κ → Loop m} {Λ : ℝ} {a : ℕ}
    (hγ : IsStepLoops γ s m h ℓ Λ a) {g : CubeGrid n} (hs : s ≤ g.side) (t : κ × ℕ) :
    ∃ u : Finset g.Idx, #u ≤ 2 ∧ ∀ W : InsertionGroup g γ, t ∈ W.traversalsAt s →
      ∃ Δ ∈ u, Δ ∈ W.domain := by
  subst h
  have hpos : 0 < s := Nat.pos_of_mul_pos_right (NeZero.pos (s * m))
  let L := (ℓ t.1).refine s hpos
  refine ⟨(Icc (s * t.2) (s * t.2 + (s - 1))).image (fun j ↦ g.cubeOf (L.siteAt j)),
    ?_, ?_⟩
  · refine (L.card_image_cubeOf_siteAt_le_of_forall_not_isCornerAt g ?_).trans ?_
    · intro j hj hj' hcorner
      obtain ⟨i, rfl⟩ := (ℓ t.1).dvd_of_isCornerAt_refine s hpos hcorner
      have hi := (Nat.mul_lt_mul_left hpos).mp hj
      have hle := Nat.mul_le_mul_left s hi
      rw [Nat.mul_succ] at hle
      omega
    · rw [Nat.add_sub_cancel_left, Nat.div_eq_of_lt (by omega)]
  · intro W hW
    obtain ⟨⟨c, p⟩, hp, rfl⟩ := mem_image.1 hW
    refine ⟨_, ?_, W.bondCubes_subset_domain hp (CubeGrid.cubeOf_site_mem_bondCubes _)⟩
    refine mem_image.2 ⟨p, mem_Icc.2 ?_, ?_⟩
    · have := Nat.div_add_mod p.val s
      have := Nat.mod_lt p.val hpos
      dsimp only
      omega
    · change g.cubeOf (((ℓ c).refine s hpos).siteAt p) = g.cubeOf ((γ c).get p).site
      clear hp hW L
      revert p
      rw [hγ.eq_bonds_refine hpos c]
      intro p
      simp [Loop.siteAt, Nat.mod_eq_of_lt p.isLt]

namespace StepGroup

variable {C : CubeSystem} {γ : κ → List (Bond C.size)} {k : ℕ} {hk : k + 1 ≤ C.k}
  {N : ℕ} {G : GaugeGroup N} {t : CoreTerm C G k} {d : κ → ℕ}
  {F : DressedLoopForm t γ (d := d)} {P : Finset (Finset (C.pi (k + 1) hk).Idx)}

/-- A group consisting of a single old member and nothing else, excluded from the
sums of [WL] `thm:size-bound` and `cor:production-bound`. -/
def IsSingleMember (A : StepGroup hk F P) : Prop :=
  ∃ W, A.constituents = {.inl (.inl W)}

/-- The single-member case of [WL] `def:groups-of-step` in terms of constituents. -/
theorem isSingleMember_iff (A : StepGroup hk F P) :
    A.IsSingleMember ↔ ∃ W, A.constituents = {.inl (.inl W)} :=
  Iff.rfl

variable [Finite κ] (A : StepGroup hk F P)

/-- [WL] `cor:production-bound`. A new group at a traversal or a cube, with the
single-member groups of `def:groups-of-step` removed. -/
def IsMadeAt (p : (κ × ℕ) ⊕ (C.pi (k + 1) hk).Idx) : Prop :=
  ¬ A.IsSingleMember ∧
    p.elim (fun r ↦ r ∈ A.toInsertionGroup.traversalsAt (C.L ^ (k + 1)))
      (fun Δ ↦ Δ ∈ A.toInsertionGroup.domain)

variable {A} in
/-- A group with the cube `Δ` in its domain is a single old member or is made at `Δ`. -/
theorem isSingleMember_or_isMadeAt {Δ : (C.pi (k + 1) hk).Idx}
    (hΔ : Δ ∈ A.toInsertionGroup.domain) : A.IsSingleMember ∨ A.IsMadeAt (.inr Δ) :=
  or_iff_not_imp_left.mpr fun hs ↦ ⟨hs, hΔ⟩

/-- The size and extent weight of a group of the step, including its cube count
([WL] `eq:size-bound-new`, `eq:size-bound`). The exponent is `θ + b σ + νe ext`. -/
def weightedSize (θ b νe : ℝ) (S : ℝ≥0∞) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (θ + b * A.toInsertionGroup.size C.M +
    νe * A.toInsertionGroup.extent C.M (boxConstant * C.M)) *
      A.toInsertionGroup.domain.card) * S

/-- The cube estimate of [WL] `thm:size-bound`, `eq:size-bound-new`, with the
product majorants `B` and the bracket of rooted totals `R`. Under `Eα + Eβ + Eo ≤ ν / 2`,
`thm:size-bound` must supply this estimate with `B G = P(G)` from `eq:group-product` and
`R = sizeBoundTotal ν Eα Eβ Eo` for the totals of `eq:rooted-totals`. -/
def SizeBound (ν νe R : ℝ) (B : StepGroup hk F P → ℝ) : Prop :=
  ∀ Δ, ∑' A : StepGroup hk F P, {A | A.IsMadeAt (.inr Δ)}.indicator
    (fun A ↦ A.weightedSize 0 (5 / 2 * ν) νe (ENNReal.ofReal (B A))) A ≤
      ENNReal.ofReal (Real.exp (2 * ν) / ν * R)

variable {ν νe R : ℝ}

/-- [WL] `cor:production-bound`. Flat subtraction costs one unit of the size exponent
and the weight `θ` costs at most a sixteenth, leaving seven sixteenths. -/
theorem weightedSize_le {θ r B : ℝ} {S : ℝ≥0∞} (hν : 0 ≤ ν) (hr : r ≤ 7 / 16)
    (hθ : θ ≤ ν * A.toInsertionGroup.size C.M / 16)
    (hS : S ≤ ENNReal.ofReal (3 * Real.exp (ν * A.toInsertionGroup.size C.M) * B)) :
    A.weightedSize θ ((1 + r) * ν) νe S ≤
      3 * A.weightedSize 0 (5 / 2 * ν) νe (ENNReal.ofReal B) := by
  set σ := A.toInsertionGroup.size C.M
  have hσ : 0 ≤ σ := zero_le_one.trans (A.toInsertionGroup.one_le_size C.M)
  have hexp (e : ℝ) : θ + (1 + r) * ν * σ + e + ν * σ ≤ 0 + 5 / 2 * ν * σ + e := by
    linarith [mul_le_mul_of_nonneg_right hr (mul_nonneg hν hσ)]
  unfold weightedSize
  refine (mul_le_mul' le_rfl hS).trans ?_
  rw [ENNReal.ofReal_mul (by positivity : 0 ≤ 3 * Real.exp (ν * σ)),
    ← mul_assoc, ← mul_assoc (3 : ℝ≥0∞)]
  refine mul_le_mul' ?_ le_rfl
  rw [← ENNReal.ofReal_ofNat (n := 3), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 3)]
  apply ENNReal.ofReal_le_ofReal
  have rearrange (x y n : ℝ) :
      Real.exp x * n * (3 * Real.exp y) = 3 * (Real.exp (x + y) * n) := by
    rw [Real.exp_add]
    ring
  rw [rearrange]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (hexp _)) (Nat.cast_nonneg _))
    (by norm_num)

/-- At most two fixed cubes cover the groups made at a given cube or traversal
([WL] `cor:production-bound`). -/
theorem exists_cubes_of_isMadeAt {m : ℕ} [NeZero m] {h : C.L ^ (k + 1) * m = C.size}
    {ℓ : κ → Loop m} {Λ : ℝ} {a : ℕ}
    (hγ : IsStepLoops γ (C.L ^ (k + 1)) m h ℓ Λ a)
    (p : (κ × ℕ) ⊕ (C.pi (k + 1) hk).Idx) :
    ∃ u : Finset (C.pi (k + 1) hk).Idx, #u ≤ 2 ∧
      ∀ A : StepGroup hk F P, A.IsMadeAt p → ∃ Δ ∈ u, A.IsMadeAt (.inr Δ) := by
  cases p with
  | inr Δ => exact ⟨{Δ}, by simp, fun A hA ↦ ⟨Δ, mem_singleton_self _, hA⟩⟩
  | inl v =>
    have hs : C.L ^ (k + 1) ≤ (C.pi (k + 1) hk).side := by
      rw [C.pi_side]
      exact Nat.le_mul_of_pos_left _ (pow_pos C.L_pos _)
    obtain ⟨u, hu, h⟩ := hγ.exists_cubes_of_traversal hs v
    refine ⟨u, hu, fun A hA ↦ ?_⟩
    obtain ⟨Δ, hΔ, hmem⟩ := h A.toInsertionGroup hA.2
    exact ⟨Δ, hΔ, hA.1, hmem⟩

/-- The two cubes in the proof of [WL] `cor:production-bound`. If the sum of `f` over the groups
made at a cube is at most `E`, for every cube, then its sum over the groups made at a cube or a
traversal is at most `2 E`. -/
theorem tsum_indicator_isMadeAt_le_two_mul {m : ℕ} [NeZero m]
    {h : C.L ^ (k + 1) * m = C.size} {ℓ : κ → Loop m} {Λ : ℝ} {a : ℕ}
    (hγ : IsStepLoops γ (C.L ^ (k + 1)) m h ℓ Λ a) {f : StepGroup hk F P → ℝ≥0∞} {E : ℝ≥0∞}
    (hE : ∀ Δ, ∑' A : StepGroup hk F P, {A | A.IsMadeAt (.inr Δ)}.indicator f A ≤ E)
    (p : (κ × ℕ) ⊕ (C.pi (k + 1) hk).Idx) :
    ∑' A : StepGroup hk F P, {A | A.IsMadeAt p}.indicator f A ≤ 2 * E := by
  obtain ⟨u, hu, hcov⟩ := exists_cubes_of_isMadeAt (F := F) (P := P) hγ p
  calc
    _ ≤ ∑ Δ ∈ u, ∑' A : StepGroup hk F P, {A | A.IsMadeAt (.inr Δ)}.indicator f A := by
      refine ENNReal.tsum_indicator_le_sum_tsum_indicator fun A hA ↦ ?_
      obtain ⟨Δ, hΔ, hmem⟩ := hcov A hA
      exact ⟨Δ, hΔ, hmem, le_rfl⟩
    _ ≤ ∑ _Δ ∈ u, E := sum_le_sum fun Δ _ ↦ hE Δ
    _ ≤ 2 * E := by
      rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul' (by exact_mod_cast hu) le_rfl

/-- The sum over two cubes in the proof of [WL] `cor:production-bound`. Any weights `f` on a set
`𝒜` of groups made at `p` which are at most `K` times the summand of `eq:size-bound-new` have
their sum bounded by twice the cube estimate, times `K`. -/
theorem SizeBound.tsum_indicator_le_of_isMadeAt {m : ℕ} [NeZero m]
    {h : C.L ^ (k + 1) * m = C.size} {ℓ : κ → Loop m} {Λ : ℝ} {a : ℕ}
    {B : StepGroup hk F P → ℝ} (hB : SizeBound ν νe R B)
    (hγ : IsStepLoops γ (C.L ^ (k + 1)) m h ℓ Λ a) (p : (κ × ℕ) ⊕ (C.pi (k + 1) hk).Idx)
    {𝒜 : Set (StepGroup hk F P)} (h𝒜 : ∀ A ∈ 𝒜, A.IsMadeAt p)
    {f : StepGroup hk F P → ℝ≥0∞} {K : ℝ≥0∞}
    (hf : ∀ A ∈ 𝒜, f A ≤ K * A.weightedSize 0 (5 / 2 * ν) νe (ENNReal.ofReal (B A))) :
    ∑' A, 𝒜.indicator f A ≤ ENNReal.ofReal (2 * Real.exp (2 * ν) / ν * R) * K := by
  let w := fun A : StepGroup hk F P ↦ A.weightedSize 0 (5 / 2 * ν) νe (ENNReal.ofReal (B A))
  calc
    _ ≤ ∑' A : StepGroup hk F P, {A | A.IsMadeAt p}.indicator (fun A ↦ K * w A) A := by
      refine tsum_le_tsum (Set.indicator_le fun A hA ↦ ?_)
      rw [Set.indicator_of_mem (s := {A : StepGroup hk F P | A.IsMadeAt p}) (h𝒜 A hA)]
      exact hf A hA
    _ ≤ 2 * (K * ENNReal.ofReal (Real.exp (2 * ν) / ν * R)) := by
      refine tsum_indicator_isMadeAt_le_two_mul hγ (fun Δ ↦ ?_) p
      simp_rw [Set.indicator_mul_right _ (fun _ ↦ K) w, ENNReal.tsum_mul_left]
      exact mul_le_mul' le_rfl (hB Δ)
    _ = _ := by
      rw [show 2 * Real.exp (2 * ν) / ν * R = 2 * (Real.exp (2 * ν) / ν * R) by ring,
        ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat]
      ring

/-- [WL] `cor:production-bound`, `eq:size-bound`. Take `r = 0` for the production clause
and `r = 7/16` for the cross and wrapping species. Only an upper bound on `θ` is needed. -/
theorem tsum_production_le {m : ℕ} [NeZero m] {h : C.L ^ (k + 1) * m = C.size}
    {ℓ : κ → Loop m} {Λ : ℝ} {a : ℕ}
    (hγ : IsStepLoops γ (C.L ^ (k + 1)) m h ℓ Λ a)
    {B θ : StepGroup hk F P → ℝ} {S : StepGroup hk F P → ℝ≥0∞}
    (hB : SizeBound ν νe R B) (hν : 0 ≤ ν) {r : ℝ} (hr : r ≤ 7 / 16)
    (p : (κ × ℕ) ⊕ (C.pi (k + 1) hk).Idx)
    (hθ : ∀ A, A.IsMadeAt p → θ A ≤ ν * A.toInsertionGroup.size C.M / 16)
    (hS : ∀ A, A.IsMadeAt p →
      S A ≤ ENNReal.ofReal (3 * Real.exp (ν * A.toInsertionGroup.size C.M) * B A)) :
    ∑' A : StepGroup hk F P, {A | A.IsMadeAt p}.indicator
      (fun A ↦ A.weightedSize (θ A) ((1 + r) * ν) νe (S A)) A ≤
        ENNReal.ofReal (6 * Real.exp (2 * ν) / ν * R) := by
  refine (hB.tsum_indicator_le_of_isMadeAt hγ p (fun _ hA ↦ hA)
    fun A hA ↦ A.weightedSize_le hν hr (hθ A hA) (hS A hA)).trans_eq ?_
  rw [← ENNReal.ofReal_ofNat (n := 3), ← ENNReal.ofReal_mul' (by norm_num)]
  congr 1
  ring

end StepGroup

end CoreLean.WilsonLoop
