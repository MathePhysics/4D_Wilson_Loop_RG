module

public import CoreLean.BlockInverseGamOf
public import CoreLean.GridGamOf
public import CoreLean.WilsonLoop.Core.BlockSeminormKinds
public import CoreLean.WilsonLoop.Core.TwoRunCloseProducts

/-!
# Block bounds of operators, and the stability of an inverse on a set of bonds

The inverse `Γ` on a set `T` of bonds of an operator `F = 1_T F 1_T` on the data (`gamOf`) depends
on `F` as the resolvent does: if two such operators have inverses on `T` with exponentially decaying
block norms and `F₂ - F₁` has the block bound `η`, then `Γ₂ - Γ₁` has the block bound `Cη`.

## Main statements

* `HasBlockBound.mono`, `HasBlockBound.neg`, `HasBlockBound.sub`: block bounds (Core
  `def:block-bounds`) on a set of sites.
* `hasBlockBound_univ_iff`, `HasBlockBound.comp`: block bounds on the whole lattice, and their
  product for spacings which are all equal.
* `HasBlockBound.gamOf_sub`: the stability of the inverses on `T`.

## Implementation notes

* `gamOf T F` is `-(1 - 1_T)` if `F` is not invertible on `T`.  The bound holds in that case too.
  If neither operator is invertible then the difference is zero.  If exactly one is, then
  `1 + Γ₁(F₂ - F₁)` has a kernel, so `1 ≤ C'η`, and the bounds of `Γ₁` and `Γ₂` suffice.
* The operators are those of one run.  The operators of the other run are read there
  (Supplement `sec:two-run-families`).

## References

* Supplement `lem:two-run-calculus`(ii).
* Core `def:block-bounds`, `lem:block-inverse-walks`(ii).
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SeqDom SequenceAverages SequenceIndex WalkBridge WalkLocal WalkFamilies

variable {N : ℕ} {S : SeqDom}

/-! ### Block bounds -/

section BlockBounds

variable {E₁ E₂ E₃ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℂ E₁] [NormedAddCommGroup E₂]
  [NormedSpace ℂ E₂] [NormedAddCommGroup E₃] [NormedSpace ℂ E₃]
  {κ₁ : ObjKind (N := N) (S := S) E₁} {κ₂ : ObjKind (N := N) (S := S) E₂}
  {κ₃ : ObjKind (N := N) (S := S) E₃} {U : Config N (SequenceAverages.N0 S)} {T T' : E₁ → E₂}
  {b b' δ δ' δ'' a : ℝ} {p p' : ℤ} {X : Set (Site (SequenceAverages.N0 S))}

/-- A block bound (Core `def:block-bounds`) on the whole lattice is the inequality for the block
norms. -/
theorem hasBlockBound_univ_iff (hκ₁ : ∀ f, κ₁.rest Set.univ f = f) :
    HasBlockBound κ₁ κ₂ U T Set.univ b p δ ↔ ∀ f (y : Bp S), κ₂.blk U (T f) y ≤
      b * vectorBlockSpacing S y.1 ^ p * ∑ y' : Bp S, Real.exp (-(δ * S.dF y.1 y'.1)) *
        κ₁.blk U f y' := by
  simp [HasBlockBound, hκ₁]

/-- Block bounds (Core `def:block-bounds`) are monotone in the constant and in the rate. -/
theorem _root_.CoreLean.WalkFamilies.HasBlockBound.mono (h₀ : ∀ f y, 0 ≤ κ₁.blk U f y)
    (h : HasBlockBound κ₁ κ₂ U T X b p δ) (hb₀ : 0 ≤ b) (hb : b ≤ b') (hδ : δ' ≤ δ) :
    HasBlockBound κ₁ κ₂ U T X b' p δ' := by
  refine ⟨h.1, h.2.1, fun f y hy ↦ (h.2.2 f y hy).trans ?_⟩
  have ha := (zpow_pos (vectorBlockSpacing_pos S y.1) p).le
  refine mul_le_mul (mul_le_mul_of_nonneg_right hb ha) (Finset.sum_le_sum fun y' _ ↦
    mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right hδ
      (S.dF_nonneg _ _)))) (h₀ f y')) ?_ (mul_nonneg (hb₀.trans hb) ha)
  exact Finset.sum_nonneg fun y' _ ↦ mul_nonneg (Real.exp_pos _).le (h₀ f y')

/-- The negative of an operator has the same block bound (Core `def:block-bounds`). -/
theorem _root_.CoreLean.WalkFamilies.HasBlockBound.neg (hκ₂ : κ₂.HasSeminormBlocks)
    (h : HasBlockBound κ₁ κ₂ U T X b p δ) : HasBlockBound κ₁ κ₂ U (fun f ↦ -T f) X b p δ :=
  ⟨fun f ↦ congrArg _ (h.1 f), fun f y hy ↦ (hκ₂.blk_neg _ _ _).trans (h.2.1 f y hy),
    fun f y hy ↦ (hκ₂.blk_neg _ _ _).trans_le (h.2.2 f y hy)⟩

/-- The difference of two operators has the sum of their block bounds (Core `def:block-bounds`). -/
theorem _root_.CoreLean.WalkFamilies.HasBlockBound.sub (hκ₂ : κ₂.HasSeminormBlocks)
    (h : HasBlockBound κ₁ κ₂ U T X b p δ) (h' : HasBlockBound κ₁ κ₂ U T' X b' p δ) :
    HasBlockBound κ₁ κ₂ U (fun f ↦ T f - T' f) X (b + b') p δ := by
  have hle (f) (y : Bp S) : κ₂.blk U (T f - T' f) y ≤ κ₂.blk U (T f) y + κ₂.blk U (T' f) y := by
    rw [sub_eq_add_neg, ← hκ₂.blk_neg U (T' f)]
    exact hκ₂.add_le _ _ _ y
  refine ⟨fun f ↦ congrArg₂ _ (h.1 f) (h'.1 f), fun f y hy ↦ ?_, fun f y hy ↦ ?_⟩
  · refine le_antisymm ((hle f y).trans_eq ?_) (hκ₂.nonneg _ _ _)
    rw [h.2.1 f y hy, h'.2.1 f y hy, add_zero]
  · rw [add_mul, add_mul]
    exact (hle f y).trans (add_le_add (h.2.2 f y hy) (h'.2.2 f y hy))

/-- **The product of two operators with block bounds** (Core `lem:walk-expansion-product`(i) for
block bounds), where all spacings are equal. -/
theorem _root_.CoreLean.WalkFamilies.HasBlockBound.comp {T₂ : E₂ → E₃}
    (hκ₁ : ∀ f, κ₁.rest Set.univ f = f) (hκ₂ : ∀ f, κ₂.rest Set.univ f = f) (hδ : 0 < δ)
    (hδ₀ : 0 ≤ δ'') (hδ₁ : δ'' ≤ δ') (hδ₂ : δ'' ≤ 3 / 4 * δ)
    (hr : S.toContSeq.r1 (1 / 4) δ ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (ha₀ : 0 < a) (ha : ∀ x, vectorBlockSpacing S x = a) (hb : 0 ≤ b) (hb' : 0 ≤ b')
    (h₀ : ∀ f y, 0 ≤ κ₁.blk U f y) (h₂ : HasBlockBound κ₂ κ₃ U T₂ Set.univ b p δ)
    (h₁ : HasBlockBound κ₁ κ₂ U T Set.univ b' p' δ') :
    HasBlockBound κ₁ κ₃ U (fun f ↦ T₂ (T f)) Set.univ (S.toContSeq.c1 (1 / 4) δ * (b * b'))
      (p + p') δ'' := by
  rw [hasBlockBound_univ_iff hκ₂] at h₂
  rw [hasBlockBound_univ_iff hκ₁] at h₁ ⊢
  intro f y
  have hker := sum_exp_mul_le hδ hδ₀ hδ₁ hδ₂ hr (d₁ := fun y m ↦ S.dF y.1 m.1)
    (d₂ := fun y m ↦ S.dF y.1 m.1) (d₃ := fun y m ↦ S.dF y.1 m.1) (s := .univ) (t := .univ)
    (fun _ _ ↦ le_rfl) (fun _ _ ↦ S.dF_nonneg _ _) (fun _ _ _ ↦ S.dF_triangle _ _ _) (h₀ f)
    (mul_nonneg hb' (zpow_pos ha₀ p').le) (fun m _ ↦ ha m.1 ▸ h₁ f m) y
  refine (h₂ (T f) y).trans ((mul_le_mul_of_nonneg_left hker (mul_nonneg hb
    (zpow_pos (vectorBlockSpacing_pos S y.1) p).le)).trans_eq ?_)
  rw [ha, zpow_add₀ ha₀.ne']
  ring

end BlockBounds

/-! ### The inverse on a set of bonds -/

section GamOf

theorem dataKind_rest_univ (f : LBond S → Matrix (Fin N) (Fin N) ℂ) :
    (dataKind (N := N) S).rest Set.univ f = f :=
  funext fun _ ↦ ite_eq_left (Set.mem_univ _)

variable [NeZero N] {T : Set (LBond S)}
  {F F₁ F₂ : (LBond S → Matrix (Fin N) (Fin N) ℂ) →L[ℂ] (LBond S → Matrix (Fin N) (Fin N) ℂ)}

theorem compRestr_mul_of_restrBonds_comp (hF : (restrBonds T).comp F = F) :
    compRestr T * F = 0 := by
  rw [← hF]
  exact (ContinuousLinearMap.comp_assoc _ _ _).symm.trans
    ((congrArg (·.comp F) (compRestr_restr T)).trans (ContinuousLinearMap.zero_comp F))

theorem mul_compRestr_of_comp_restrBonds (hF : F.comp (restrBonds T) = F) :
    F * compRestr T = 0 := by
  rw [← hF]
  exact (ContinuousLinearMap.comp_assoc _ _ _).trans
    ((congrArg F.comp (restr_compRestr T)).trans (ContinuousLinearMap.comp_zero F))

/-- **The resolvent identity** for the inverses on `T` of two operators on the data on `T` (Core
`lem:block-inverse-walks`(ii)). -/
theorem gamOf_sub_gamOf (hl₁ : (restrBonds T).comp F₁ = F₁) (hl₂ : (restrBonds T).comp F₂ = F₂)
    (hr₁ : F₁.comp (restrBonds T) = F₁) (hr₂ : F₂.comp (restrBonds T) = F₂)
    (h₁ : IsUnit (F₁ + compRestr T)) (h₂ : IsUnit (F₂ + compRestr T)) :
    gamOf T F₂ - gamOf T F₁ = -(gamOf T F₁ * ((F₂ - F₁) * gamOf T F₂)) := by
  have hl : compRestr T * (F₂ - F₁) = 0 := by
    rw [mul_sub, compRestr_mul_of_restrBonds_comp hl₁, compRestr_mul_of_restrBonds_comp hl₂,
      sub_zero]
  have hr : (F₂ - F₁) * compRestr T = 0 := by
    rw [sub_mul, mul_compRestr_of_comp_restrBonds hr₁, mul_compRestr_of_comp_restrBonds hr₂,
      sub_zero]
  have hi₁ := Ring.inverse_mul_cancel _ h₁
  have hi₂ := Ring.mul_inverse_cancel _ h₂
  set G₁ := Ring.inverse (F₁ + compRestr T)
  set G₂ := Ring.inverse (F₂ + compRestr T)
  have hG : G₂ - G₁ = -(G₁ * ((F₂ - F₁) * G₂)) := by
    have e : F₂ - F₁ = (F₂ + compRestr T) - (F₁ + compRestr T) := by abel
    rw [e, sub_mul, mul_sub, hi₂, ← mul_assoc, hi₁, one_mul, mul_one, neg_sub]
  have hg (F : (LBond S → Matrix (Fin N) (Fin N) ℂ) →L[ℂ] (LBond S → Matrix (Fin N) (Fin N) ℂ)) :
      gamOf T F = Ring.inverse (F + compRestr T) - compRestr T := rfl
  rw [hg, hg, sub_sub_sub_cancel_right, hG, mul_sub (F₂ - F₁), hr, sub_zero,
    sub_mul _ (compRestr T), ← mul_assoc (compRestr T), hl, zero_mul, sub_zero]

/-- If exactly one of two operators on the data on `T` has an inverse `Γ₁` on `T`, then
`1 + Γ₁(F₂ - F₁)` has a kernel (Core `lem:block-inverse-walks`(ii)). -/
theorem exists_eq_neg_gamOf_apply (hl₁ : (restrBonds T).comp F₁ = F₁)
    (hl₂ : (restrBonds T).comp F₂ = F₂) (h₁ : IsUnit (F₁ + compRestr T))
    (h₂ : ¬IsUnit (F₂ + compRestr T)) :
    ∃ f : LBond S → Matrix (Fin N) (Fin N) ℂ, f ≠ 0 ∧ f = -gamOf T F₁ ((F₂ - F₁) f) := by
  have hker : ¬∀ f : LBond S → Matrix (Fin N) (Fin N) ℂ,
      (F₂ + compRestr (N := N) T) f = 0 → f = 0 := fun h ↦
    h₂ (GridMaps.clm_isUnit_of_injective _ ((injective_iff_map_eq_zero _).2 h))
  push Not at hker
  obtain ⟨f, hf, hf₀⟩ := hker
  refine ⟨f, hf₀, ?_⟩
  have hl : compRestr T * (F₂ - F₁) = 0 := by
    rw [mul_sub, compRestr_mul_of_restrBonds_comp hl₁, compRestr_mul_of_restrBonds_comp hl₂,
      sub_zero]
  have hD : (F₂ - F₁) f = -((F₁ + compRestr (N := N) T) f) := by
    have e : F₂ - F₁ = (F₂ + compRestr T) - (F₁ + compRestr T) := by abel
    rw [e, sub_apply, hf, zero_sub]
  have hi := DFunLike.congr_fun (Ring.inverse_mul_cancel _ h₁) f
  have hl' : compRestr (N := N) T ((F₂ - F₁) f) = 0 := DFunLike.congr_fun hl f
  change f = -(Ring.inverse (F₁ + compRestr (N := N) T) ((F₂ - F₁) f) -
    compRestr (N := N) T ((F₂ - F₁) f))
  rw [hl', sub_zero, hD, map_neg, neg_neg]
  exact hi.symm

variable {U : Config N (SequenceAverages.N0 S)} {CΓ η δ a : ℝ} {p : ℤ}

/-- If exactly one of two operators on the data on `T` has an inverse on `T`, then their difference
is not small (Core `lem:block-inverse-walks`(ii)). -/
theorem one_le_of_not_isUnit (hl₁ : (restrBonds T).comp F₁ = F₁)
    (hl₂ : (restrBonds T).comp F₂ = F₂) (hδ : 0 < δ)
    (hr : S.toContSeq.r1 (1 / 4) δ ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ)) (ha₀ : 0 < a)
    (ha : ∀ x, vectorBlockSpacing S x = a) (hCΓ : 0 ≤ CΓ) (hη : 0 ≤ η)
    (hΓ : HasBlockBound (dataKind S) (dataKind S) U (gamOf T F₁) Set.univ CΓ (-p) δ)
    (hF : HasBlockBound (dataKind S) (dataKind S) U ⇑(F₂ - F₁) Set.univ η p δ)
    (h₁ : IsUnit (F₁ + compRestr T)) (h₂ : ¬IsUnit (F₂ + compRestr T)) :
    1 ≤ S.toContSeq.c1 (1 / 4) δ ^ 2 * (CΓ * η) := by
  obtain ⟨f, hf₀, hf⟩ := exists_eq_neg_gamOf_apply hl₁ hl₂ h₁ h₂
  have hκ : (dataKind (N := N) S).HasSeminormBlocks :=
    dataKind_isContinuousBlockSeminorm.hasSeminormBlocks
  set c := S.toContSeq.c1 (1 / 4) δ
  have hc : 0 ≤ c := c1_nonneg _ _
  have h := (hasBlockBound_univ_iff dataKind_rest_univ).1 ((hΓ.comp dataKind_rest_univ
    dataKind_rest_univ hδ (by positivity : 0 ≤ δ / 4) (by linarith) (by linarith) hr ha₀ ha hCΓ hη
    (hκ.nonneg U) hF).neg hκ) f
  -- a point where the block norm of `f` is maximal
  obtain ⟨b, hb⟩ := Function.ne_iff.1 hf₀
  have hne : Nonempty (Bp S) := ⟨layerInitialCenter b⟩
  obtain ⟨y, hy⟩ := Finite.exists_max fun y ↦ (dataKind (N := N) S).blk U f y
  have hpos : 0 < (dataKind (N := N) S).blk U f y :=
    (norm_pos_iff.2 hb).trans_le ((le_dataKind_blk S U f rfl).trans (hy _))
  refine le_of_mul_le_mul_right ?_ hpos
  rw [one_mul]
  calc (dataKind (N := N) S).blk U f y
      = (dataKind (N := N) S).blk U (-gamOf T F₁ ((F₂ - F₁) f)) y := by rw [← hf]
    _ ≤ c * (CΓ * η) * ∑ y' : Bp S, Real.exp (-(δ / 4 * S.dF y.1 y'.1)) *
        (dataKind (N := N) S).blk U f y' := by
      refine (h y).trans_eq ?_
      rw [neg_add_cancel, zpow_zero, mul_one]
    _ ≤ c * (CΓ * η) * (c * (dataKind (N := N) S).blk U f y) := by
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      refine (Finset.sum_le_sum fun y' _ ↦ mul_le_mul_of_nonneg_left (hy y')
        (Real.exp_pos _).le).trans ?_
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right (sum_exp_dB_le hδ hr y) hpos.le
    _ = c ^ 2 * (CΓ * η) * (dataKind (N := N) S).blk U f y := by ring

/-- **The stability of the inverse on a set of bonds** (Supplement `lem:two-run-calculus`(ii), for
the local inverses `Γ_□` of Core `lem:block-inverse-walks`(ii)): if the operators `F₁`, `F₂` on the
data on `T` have inverses on `T` with the block bound `C_Γ`, and `F₂ - F₁` has the block bound `η`,
then the difference of the inverses has the block bound `Cη`, at half the rate. -/
theorem _root_.CoreLean.WalkFamilies.HasBlockBound.gamOf_sub
    (hl₁ : (restrBonds T).comp F₁ = F₁) (hl₂ : (restrBonds T).comp F₂ = F₂)
    (hr₁ : F₁.comp (restrBonds T) = F₁) (hr₂ : F₂.comp (restrBonds T) = F₂) (hδ : 0 < δ)
    (hr : S.toContSeq.r1 (1 / 4) δ ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ)) (ha₀ : 0 < a)
    (ha : ∀ x, vectorBlockSpacing S x = a) (hCΓ : 0 ≤ CΓ) (hη : 0 ≤ η)
    (hΓ₁ : HasBlockBound (dataKind S) (dataKind S) U (gamOf T F₁) Set.univ CΓ (-p) δ)
    (hΓ₂ : HasBlockBound (dataKind S) (dataKind S) U (gamOf T F₂) Set.univ CΓ (-p) δ)
    (hF : HasBlockBound (dataKind S) (dataKind S) U ⇑(F₂ - F₁) Set.univ η p δ) :
    HasBlockBound (dataKind S) (dataKind S) U ⇑(gamOf T F₂ - gamOf T F₁) Set.univ
      (2 * S.toContSeq.c1 (1 / 4) δ ^ 2 * CΓ ^ 2 * η) (-p) (δ / 2) := by
  have hκ : (dataKind (N := N) S).HasSeminormBlocks :=
    dataKind_isContinuousBlockSeminorm.hasSeminormBlocks
  have hc : 0 ≤ S.toContSeq.c1 (1 / 4) δ := c1_nonneg _ _
  have hδ₀ := (half_pos hδ).le
  -- the bound if exactly one of the two operators has an inverse
  have hmixed (h : 1 ≤ S.toContSeq.c1 (1 / 4) δ ^ 2 * (CΓ * η)) :
      HasBlockBound (dataKind S) (dataKind S) U ⇑(gamOf T F₂ - gamOf T F₁) Set.univ
        (2 * S.toContSeq.c1 (1 / 4) δ ^ 2 * CΓ ^ 2 * η) (-p) (δ / 2) := by
    refine (hΓ₂.sub hκ hΓ₁).mono (hκ.nonneg U) (by linarith) ?_
      (half_le_self hδ.le)
    nlinarith [mul_le_mul_of_nonneg_left h hCΓ]
  by_cases h₁ : IsUnit (F₁ + compRestr T) <;> by_cases h₂ : IsUnit (F₂ + compRestr T)
  · have h := (hΓ₁.comp dataKind_rest_univ dataKind_rest_univ hδ hδ₀ le_rfl (by linarith) hr ha₀ ha
      hCΓ (by positivity) (hκ.nonneg U) (hF.comp dataKind_rest_univ dataKind_rest_univ hδ hδ₀
        (half_le_self hδ.le) (by linarith) hr ha₀ ha hη hCΓ (hκ.nonneg U) hΓ₂)).neg hκ
    rw [gamOf_sub_gamOf hl₁ hl₂ hr₁ hr₂ h₁ h₂]
    rw [add_neg_cancel, add_zero] at h
    refine HasBlockBound.mono (hκ.nonneg U) h (by positivity) ?_ le_rfl
    nlinarith [mul_nonneg (mul_nonneg (pow_nonneg hc 2) (pow_nonneg hCΓ 2)) hη]
  · exact hmixed (one_le_of_not_isUnit hl₁ hl₂ hδ hr ha₀ ha hCΓ hη hΓ₁ hF h₁ h₂)
  · refine hmixed (one_le_of_not_isUnit hl₂ hl₁ hδ hr ha₀ ha hCΓ hη hΓ₂ ?_ h₂ h₁)
    rw [← neg_sub F₂ F₁]
    exact hF.neg hκ
  · have h₀ : gamOf T F₂ - gamOf T F₁ = 0 := by
      simp only [gamOf, Ring.inverse_non_unit _ h₁, Ring.inverse_non_unit _ h₂, sub_self]
    rw [h₀, hasBlockBound_univ_iff dataKind_rest_univ]
    intro f y
    refine (hκ.blk_zero U y).trans_le (mul_nonneg (mul_nonneg (by positivity)
      (zpow_pos (vectorBlockSpacing_pos S y.1) _).le) (Finset.sum_nonneg fun y' _ ↦
        mul_nonneg (Real.exp_pos _).le (hκ.nonneg U f y')))

end GamOf

end CoreLean.WilsonLoop
