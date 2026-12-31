module

public import CoreLean.WilsonLoop.Proof.InteriorGroups
public import CoreLean.WilsonLoop.Proof.ProductionBound
public import CoreLean.WilsonLoop.Proof.RootedSums

/-!
# Attachment to a new large-field region

## Main definitions

* `InsertionGroup.IsAttachedToRegion` tests the comparison regions at production.
* `attachmentDecay` expresses the decay of [WL] `eq:region-attached` in fine units.

## Main statements

* `InsertionGroup.tsum_attached_le` spends one quarter of the extent weight on a
  subfamily, allowing groups made at different steps.
* `DressedLoopForm.IsDressed.tsum_attached_carried_le` sums the old supremum clause
  over the `L` subtraversals. The cover retains the reach inequality for the tail clause.
* `StepGroup.tsum_attached_made_le` transfers the production estimate on the union
  of the spaces to the attached interior groups, without a traversal count.

## Implementation notes

Work before the operation and the choice of the new form. Take `Z = (Ω (k + 1))ᶜ`.
The collar enters only in the test for interior groups. The attached set of the old
flat form is empty and has no role in the geometric test.

## References

[WL] `def:dressed-loop`, `prop:carried-real`(ii), `prop:interior-groups`(iii),
`prop:region-attached`.
-/

@[expose] public section

open Finset CoreLean.Blocks
open scoped ENNReal

noncomputable section

namespace CoreLean.WilsonLoop

variable {n : ℕ} {κ : Type*} {γ : κ → List (Bond n)}

/-- The factor `exp(-νe d / (4 M))` of [WL] `eq:region-attached`. One unit of the
scale of `p` is `s` fine bonds. Infinite separation gives zero. -/
def attachmentDecay (γ : κ → List (Bond n)) (s M : ℕ) (νe : ℝ) (p : κ × ℕ)
    (Z : Finset (Site n)) : ℝ :=
  expDecay (νe / (4 * M * s)) (setDist (traversalSites γ s p) Z)

@[simp]
theorem attachmentDecay_empty (γ : κ → List (Bond n)) (s M : ℕ) (νe : ℝ) (p : κ × ℕ) :
    attachmentDecay γ s M νe p ∅ = 0 := by
  simp [attachmentDecay]

namespace InsertionGroup

variable [NeZero n] [DecidableEq κ] {g : CubeGrid n} {W : InsertionGroup g γ} {M R₀ : ℕ}
  {Z : Finset (Site n)} {s' : ℕ} {p : κ × ℕ}

/-- Attachment in [WL] `sec:new-region`, just before `prop:region-attached`.
Some comparison region at a traversal of the production step meets `Z`. -/
def IsAttachedToRegion (W : InsertionGroup g γ) (M R₀ : ℕ) (Z : Finset (Site n)) : Prop :=
  ∃ m ∈ W.traversals M, ∃ x ∈ W.comparisonRegion M R₀ m, x ∈ Z

/-- In [WL] `sec:new-region`, the groups left for the deviation estimate are exactly
those whose comparison regions all stay inside `Ω`. -/
theorem not_isAttachedToRegion_compl_iff (Ω : Finset (Site n)) :
    ¬W.IsAttachedToRegion M R₀ Ωᶜ ↔
      ∀ p ∈ W.traversals M, W.comparisonRegion M R₀ p ⊆ Ω := by
  simp [IsAttachedToRegion, Finset.subset_iff]

/-- Enlargement of the region preserves attachment ([WL] after `eq:region-attached`,
where the complement of `Ω` is contained in the complement of `Λ`). -/
theorem IsAttachedToRegion.mono (h : W.IsAttachedToRegion M R₀ Z)
    {Z' : Finset (Site n)} (hZ : Z ⊆ Z') : W.IsAttachedToRegion M R₀ Z' := by
  obtain ⟨p, hp, x, hx, hxZ⟩ := h
  exact ⟨p, hp, x, hx, hZ hxZ⟩

@[simp]
theorem not_isAttachedToRegion_empty (W : InsertionGroup g γ) (M R₀ : ℕ) :
    ¬W.IsAttachedToRegion M R₀ ∅ := by
  simp [IsAttachedToRegion]

/-- [WL] `prop:region-attached`. A production traversal in `p` gives the centre
of the extent ball. The comparison region meeting `Z` may belong to another traversal. -/
theorem IsAttachedToRegion.setDist_le_extentRadius (h : W.IsAttachedToRegion M R₀ Z)
    (hs' : 0 < s') (hd : g.side / M ∣ s') (hp : p ∈ W.traversalsAt s') :
    setDist (traversalSites γ s' p) Z ≤ W.extentRadius M R₀ := by
  obtain ⟨m, hm, x, hx, hxZ⟩ := h
  have hs := Nat.pos_of_dvd_of_pos hd hs'
  obtain ⟨q, hq, hqp⟩ := W.exists_mem_traversalsAt_liesIn hs hd hp
  have hx' := W.extentRadius_spec (M := M) (R₀ := R₀) hq
    (mem_union_right _ (mem_biUnion.2 ⟨m, hm, hx⟩))
  obtain ⟨y, hy, hxy⟩ := mem_siteNbhd.1 hx'
  have hyp := traversalSites_subset_of_liesIn γ hs hd hqp hy
  refine (Finset.inf_le (f := fun y ↦ infDinf y Z) hyp).trans ((infDinf_le hxZ).trans ?_)
  rw [dinf_comm]
  exact_mod_cast hxy

/-- [WL] `prop:region-attached`. The fine distance is finite and, measured in
units of the later step and divided by `M`, is bounded by the extent at production. -/
theorem IsAttachedToRegion.le_extent (h : W.IsAttachedToRegion M R₀ Z)
    (hs' : 0 < s') (hd : g.side / M ∣ s') (hp : p ∈ W.traversalsAt s') :
    ∃ r : ℕ, setDist (traversalSites γ s' p) Z = r ∧
      (r : ℝ) / s' / M ≤ W.extent M R₀ := by
  have hr := h.setDist_le_extentRadius hs' hd hp
  obtain ⟨r, he⟩ := ENat.ne_top_iff_exists.1 (ne_top_of_le_ne_top (ENat.natCast_ne_top _) hr)
  refine ⟨r, he.symm, ?_⟩
  rw [← he] at hr
  rw [extent, Nat.cast_mul, mul_comm (M : ℝ), ← div_div]
  refine div_le_div_of_nonneg_right (div_le_div₀ (by positivity) ?_ ?_ ?_) (by positivity)
  · exact_mod_cast hr
  · exact_mod_cast Nat.pos_of_dvd_of_pos hd hs'
  · exact_mod_cast Nat.le_of_dvd hs' hd

/-- Pointwise payment of the distance factor from [WL] `eq:region-attached`.
The remaining exponent `a` can include both the interaction and the size. -/
theorem IsAttachedToRegion.exp_le_mul_attachmentDecay (h : W.IsAttachedToRegion M R₀ Z)
    (hs' : 0 < s') (hd : g.side / M ∣ s') (hp : p ∈ W.traversalsAt s')
    {νe : ℝ} (hν : 0 ≤ νe) (a : ℝ) :
    Real.exp (a + 3 / 4 * νe * W.extent M R₀) ≤
      Real.exp (a + νe * W.extent M R₀) * attachmentDecay γ s' M νe p Z := by
  obtain ⟨r, hr, hle⟩ := h.le_extent hs' hd hp
  rw [attachmentDecay, hr, expDecay_natCast, ← Real.exp_add, Real.exp_le_exp]
  have he : νe / (4 * M * s') * r = νe * ((r : ℝ) / s' / M) / 4 := by
    simp only [div_eq_mul_inv, mul_inv]
    ring
  rw [he]
  linarith [mul_le_mul_of_nonneg_left hle hν]

/-- [WL] `prop:region-attached`, both lines. Restrict a weighted sum at `p` to
attached groups. The grid may vary with the index and the factor `f` is arbitrary.
No summability or finiteness of the weights is required. -/
theorem tsum_attached_le {ι : Type*} {grid : ι → CubeGrid n}
    (group : ∀ i, InsertionGroup (grid i) γ) (A : Set ι) (a : ι → ℝ) (f : ι → ℝ≥0∞)
    (Z : Finset (Site n)) {νe : ℝ} (hν : 0 ≤ νe) (hs' : 0 < s')
    (hA : ∀ i ∈ A, (grid i).side / M ∣ s' ∧ p ∈ (group i).traversalsAt s')
    {B : ℝ≥0∞} (hB : ∑' i, A.indicator (fun i ↦
      ENNReal.ofReal (Real.exp (a i + νe * (group i).extent M R₀)) * f i) i ≤ B) :
    ∑' i, {i | i ∈ A ∧ (group i).IsAttachedToRegion M R₀ Z}.indicator
      (fun i ↦ ENNReal.ofReal (Real.exp (a i + 3 / 4 * νe * (group i).extent M R₀)) * f i) i ≤
        B * ENNReal.ofReal (attachmentDecay γ s' M νe p Z) := by
  refine le_trans ?_ (mul_le_mul' hB le_rfl)
  rw [← ENNReal.tsum_mul_right]
  refine tsum_le_tsum fun i ↦ ?_
  by_cases hi : i ∈ {i | i ∈ A ∧ (group i).IsAttachedToRegion M R₀ Z}
  · rw [Set.indicator_of_mem hi, Set.indicator_of_mem hi.1,
      mul_right_comm _ (f i), ← ENNReal.ofReal_mul (Real.exp_pos _).le]
    exact mul_le_mul' (ENNReal.ofReal_le_ofReal
      (hi.2.exp_le_mul_attachmentDecay hs' (hA i hi.1).1 (hA i hi.1).2 hν _)) le_rfl
  · rw [Set.indicator_of_notMem hi]
    exact zero_le

end InsertionGroup

/-! ### Carried groups -/

variable {C : CubeSystem} [DecidableEq κ] {γ : κ → List (Bond C.size)}
  {k : ℕ} {hk : k ≤ C.k} {N : ℕ} {G : GaugeGroup N} {t : CoreTerm C G k}
  {d : κ → ℕ} {F : DressedLoopForm t γ (d := d)}
  {Λ : ℝ} {c : DressedLoopConstants Λ}

/-- The traversal cover in [WL] `prop:carried-real`(ii) and `prop:region-attached`.
One of the `L` subtraversals meets the group and has at least the reach at `p`. -/
theorem TermGroup.exists_mem_Ico_stepReachIndex_le (W : TermGroup C γ hk) {p : κ × ℕ}
    (hp : p ∈ W.2.traversalsAt (C.L ^ (k + 1))) :
    ∃ i ∈ Ico (p.2 * C.L) (p.2 * C.L + C.L),
      (p.1, i) ∈ W.2.traversalsAt (C.L ^ k) ∧
      W.stepReachIndex (C.L ^ (k + 1)) p ≤ W.stepReachIndex (C.L ^ k) (p.1, i) := by
  obtain ⟨⟨u, i⟩, hi, hsub, hr⟩ := W.exists_stepReachIndex_le W.1.isLt hp
  obtain ⟨hu, he⟩ := hsub
  change u = p.1 at hu
  subst u
  have hdiv : i / C.L = p.2 := by
    simpa only [pow_succ', Nat.mul_div_mul_right _ _ (pow_pos C.L_pos k)] using he
  refine ⟨i, ?_, hi, hr⟩
  rw [mem_Ico, ← hdiv]
  exact ⟨Nat.div_mul_le_self _ _, Nat.lt_div_mul_add C.L_pos⟩

namespace DressedLoopForm.IsDressed

variable [Fintype κ] {π : ∀ i, UnitaryRep G (d i)} {b : DressedLoopBounds}
  {a : ℂ} {hG : G.LieInput}

/-- Sum [WL] `eq:sup-clause` over the old traversals in `p` for any selection of
old deviation groups meeting `p` ([WL] `prop:region-attached`, first line). -/
theorem tsum_supWeight_succ_le (h : F.IsDressed π c b a hG) (hflat : t.label.NoLargeFields)
    (p : κ × ℕ) (A : Set (TermGroup C γ t.label.ord_le))
    (hA : ∀ W ∈ A, F.IsDeviationSpecies W ∧ p ∈ W.2.traversalsAt (C.L ^ (k + 1))) :
    ∑' W, A.indicator (F.supWeight c) W ≤ C.L * ENNReal.ofReal b.supBound := by
  let I := Ico (p.2 * C.L) (p.2 * C.L + C.L)
  calc
    _ ≤ ∑ i ∈ I, ∑' W, (F.deviationGroups (p.1, i)).indicator (F.supWeight c) W := by
      refine ENNReal.tsum_indicator_le_sum_tsum_indicator fun W hW ↦ ?_
      obtain ⟨hdev, hp⟩ := hA W hW
      obtain ⟨i, hi, hm, -⟩ := W.exists_mem_Ico_stepReachIndex_le hp
      exact ⟨i, hi, ⟨hdev, hm⟩, le_rfl⟩
    _ ≤ ∑ _i ∈ I, ENNReal.ofReal b.supBound :=
      sum_le_sum fun i _ ↦ h.tsum_stepNorm_le hflat (p.1, i)
    _ = _ := by simp [I, nsmul_eq_mul]

/-- [WL] `eq:region-attached`, first line. Take `A` to be the carried old deviation
groups at the new traversal `p`. The supremum is still that of step `k`. For the run,
`b.supBound = C_c ρ_k` by `ParameterConstants.TubeSetting.runBounds`. -/
theorem tsum_attached_carried_le (h : F.IsDressed π c b a hG) (hflat : t.label.NoLargeFields)
    (p : κ × ℕ) (Z : Finset (Site C.size)) (A : Set (TermGroup C γ t.label.ord_le))
    (hA : ∀ W ∈ A, F.IsDeviationSpecies W ∧ p ∈ W.2.traversalsAt (C.L ^ (k + 1))) :
    ∑' W, {W | W ∈ A ∧ W.2.IsAttachedToRegion C.M (boxConstant * C.M) Z}.indicator
      (fun W ↦ ENNReal.ofReal (Real.exp (F.θ W + supSizeRate * c.ν * W.2.size +
        3 / 4 * extentRate c.ν Λ * W.extent)) * F.stepNorm W) W ≤
      C.L * ENNReal.ofReal b.supBound *
        ENNReal.ofReal (attachmentDecay γ (C.L ^ (k + 1)) C.M (extentRate c.ν Λ) p Z) := by
  refine InsertionGroup.tsum_attached_le (p := p) (M := C.M) (R₀ := boxConstant * C.M)
    (grid := fun W : TermGroup C γ t.label.ord_le ↦ C.groupGrid t.label.ord_le W.1)
    (fun W ↦ W.2.toInsertionGroup) A (fun W ↦ F.θ W + supSizeRate * c.ν * W.2.size)
    F.stepNorm Z c.extentRate_pos.le (pow_pos C.L_pos (k + 1)) ?_
    (h.tsum_supWeight_succ_le hflat p A hA)
  intro W hW
  refine ⟨?_, (hA W hW).2⟩
  rw [← W.termGroupScale_eq_side_div]
  exact pow_dvd_pow _ (Nat.succ_le_succ W.1.isLt.le)

end DressedLoopForm.IsDressed

/-! ### Interior groups made at the new step -/

namespace StepGroup

variable [Finite κ] {hk' : k + 1 ≤ C.k} {P : Finset (Finset (C.pi (k + 1) hk').Idx)}

/-- [WL] `sec:new-region`. Groups made at `p` with one interval which embed.
`Embeds` already includes the one-interval condition. -/
def IsMadeEmbeddingAt (B : StepGroup hk' F P) (p : κ × ℕ) : Prop :=
  B.IsMadeAt (.inl p) ∧
    B.toInsertionGroup.Embeds C.M (boxConstant * C.M) (C.cellNum (k + 1))

/-- [WL] `prop:region-attached`, second line, from the interior production total.
This applies to any selection at the traversal, with any production sizes `S`. -/
theorem tsum_attached_weightedSize_le (p : κ × ℕ) (Z : Finset (Site C.size))
    (A : Set (StepGroup hk' F P)) (hA : ∀ B ∈ A, B.IsMadeAt (.inl p))
    (θ : StepGroup hk' F P → ℝ) (S : StepGroup hk' F P → ℝ≥0∞)
    {K : ℝ≥0∞}
    (hS : ∑' B, A.indicator (fun B ↦
      B.weightedSize (θ B) c.ν (extentRate c.ν Λ) (S B)) B ≤ K) :
    ∑' B, {B | B ∈ A ∧ B.toInsertionGroup.IsAttachedToRegion C.M (boxConstant * C.M) Z}.indicator
      (fun B ↦ B.weightedSize (θ B) c.ν (3 / 4 * extentRate c.ν Λ) (S B)) B ≤
      K * ENNReal.ofReal (attachmentDecay γ (C.L ^ (k + 1)) C.M (extentRate c.ν Λ) p Z) := by
  simp only [weightedSize, ENNReal.ofReal_mul (Real.exp_pos _).le, ENNReal.ofReal_natCast,
    mul_assoc (ENNReal.ofReal _)] at hS ⊢
  refine InsertionGroup.tsum_attached_le (p := p) (M := C.M) (R₀ := boxConstant * C.M)
    (grid := fun _ : StepGroup hk' F P ↦ C.pi (k + 1) hk') (γ := γ)
    (fun B ↦ B.toInsertionGroup) A
    (fun B ↦ θ B + c.ν * B.toInsertionGroup.size C.M)
    (fun B ↦ (#B.toInsertionGroup.domain : ℝ≥0∞) * S B) Z c.extentRate_pos.le
    (pow_pos C.L_pos (k + 1)) ?_ hS
  intro B hB
  refine ⟨?_, (hA B hB).2⟩
  rw [C.pi_side, CubeSystem.M, Nat.mul_div_cancel_left _ (pow_pos C.L_pos _)]

/-- [WL] `eq:region-attached`, second line, via `prop:interior-groups`(iii).
The common insertion `Y` and subtracted number `z` are indexed by the flat group.
The input uses the supremum on `S₀ ∪ S`, the conclusion only that on `S`. In the run
`b'.productionBound = 2 C_{S'} ρ_{k+1}`. No dressed form at the new step is needed. -/
theorem tsum_attached_made_le (p : κ × ℕ) (Z Λ' : Finset (Site C.size)) (q : ℕ)
    (c : DressedLoopConstants Λ) (b' : DressedLoopBounds)
    {X E : StepGroup hk' F (Cubes.domains (C.pi (k + 1) hk').num) → Type*}
    [∀ B, NormedAddCommGroup (E B)]
    (S S₀ : ∀ B, Set (X B)) (Y : ∀ B, X B → E B)
    (z : StepGroup hk' F (Cubes.domains (C.pi (k + 1) hk').num) → ℂ)
    (θ : StepGroup hk' F (Cubes.domains (C.pi (k + 1) hk').num) → ℝ)
    (hflat : ∑' B, {B : StepGroup hk' F (Cubes.domains (C.pi (k + 1) hk').num) |
        B.IsMadeEmbeddingAt p}.indicator (fun B ↦
          B.weightedSize (θ B) c.ν (extentRate c.ν Λ)
            ((⨆ x ∈ S₀ B ∪ S B, ‖Y B x‖ₑ) + ‖z B‖ₑ)) B ≤ ENNReal.ofReal b'.productionBound) :
    ∑' B, {B : StepGroup hk' F (Cubes.polymersMeeting ((C.pi (k + 1) hk').inner Λ')) |
        (B.IsInterior Λ' q ∧ B.toFlat.IsMadeEmbeddingAt p) ∧
          B.toInsertionGroup.IsAttachedToRegion C.M (boxConstant * C.M) Z}.indicator
      (fun B ↦ B.weightedSize (θ B.toFlat) c.ν (3 / 4 * extentRate c.ν Λ)
        ((⨆ x ∈ S B.toFlat, ‖Y B.toFlat x‖ₑ) + ‖z B.toFlat‖ₑ)) B ≤
      ENNReal.ofReal b'.productionBound *
        ENNReal.ofReal (attachmentDecay γ (C.L ^ (k + 1)) C.M (extentRate c.ν Λ) p Z) := by
  refine tsum_attached_weightedSize_le (c := c) p Z
    {B : StepGroup hk' F (Cubes.polymersMeeting ((C.pi (k + 1) hk').inner Λ')) |
      B.IsInterior Λ' q ∧ B.toFlat.IsMadeEmbeddingAt p}
    (fun _ hB ↦ hB.2.1) (fun B ↦ θ B.toFlat)
    (fun B ↦ (⨆ x ∈ S B.toFlat, ‖Y B.toFlat x‖ₑ) + ‖z B.toFlat‖ₑ) ?_
  have hcompare := tsum_production_interior_le Λ' q {B | B.IsMadeEmbeddingAt p} S S₀ Y z
    (fun B ↦ ENNReal.ofReal (Real.exp (θ B + c.ν * B.toInsertionGroup.size C.M +
      extentRate c.ν Λ * B.toInsertionGroup.extent C.M (boxConstant * C.M))))
  simp only [weightedSize, ENNReal.ofReal_mul (Real.exp_pos _).le, ENNReal.ofReal_natCast]
    at hflat ⊢
  simp only [toInsertionGroup_toFlat] at hcompare
  exact hcompare.trans hflat

end StepGroup

end CoreLean.WilsonLoop
