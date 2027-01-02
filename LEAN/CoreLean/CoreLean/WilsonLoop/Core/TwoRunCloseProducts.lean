module

public import CoreLean.WilsonLoop.Core.BlockSeminorm
public import CoreLean.WilsonLoop.Core.TwoRunWalkProducts
public import CoreLean.WilsonLoop.Core.TwoRunWalkSetting
public import CoreLean.WalkProdIdx

/-!
# Products and sums of close families of two runs

The calculus of the closeness of the walk families of two runs (`AreCloseFamiliesAt`) on the torus.

## Main definitions

* `WalkFamilies.ObjKind.HasSeminormBlocks`: the block norms are seminorms, which need not dominate
  the norm.
* `WalkFamilies.RWalk.kernelSum`: the sum on the right of the bound of a walk term.
* `HasWalkBounds`: the bounds of a family of walk terms at one quadruple.
* `walkProductConst`: the constant `c₁(¼, δ) N''` of the products of walk terms.

## Main statements

* `exists_close_prodK`: the products of close families are close, with the sum of the two errors
  (Supplement `lem:two-run-calculus`(i) for two factors).
* `AreCloseFamiliesAt.sumElim`, `mono`, `rescale`, `neg`: sums, monotonicity, the exchange of a
  factor between the numbers `b'_ι` and the error, and signs.
* `TwoRunWalkSetting.IsClose.mono`: the closeness with the gain `(a₀/a_n)^a` is monotone.
* `UniformlyOnTwoRuns.and`, `UniformlyOnTwoRuns.mono`: uniform statements about two runs have common
  numbers, and pass to consequences.

## Implementation notes

* With the maps `π₁, π₂, π₃` of the three kinds,
  `π₃K₁ᴮK₂ᴮf - K₁ᴬK₂ᴬπ₁f = (π₃K₁ᴮ - K₁ᴬπ₂)(K₂ᴮf) + K₁ᴬ(π₂K₂ᴮf - K₂ᴬπ₁f)`.
  This uses the linearity of the terms, and not that of the maps.
* On the torus all spacings are `a_n`, so the powers of the spacings multiply without a loss.
* The defects read `□̃^{r+5}` and the terms read `□̃^{r+4}`.  So the product asks that the
  restrictions of the first kind of run B are compatible (`ObjKind.RestCompat`).
* Of the block norms the product uses only that those of the first kind of run B and of the middle
  kind of run A are nonnegative, and that those of the last kind of run A are seminorms
  (`ObjKind.HasSeminormBlocks`).  They need not dominate the norm: those of the data on `𝐁`
  (`pointDataKind`) do not (`pointDataKind_isBlockNorm_iff_sc_eq_zero`).

## References

* Supplement `def:two-run-families`, `lem:two-run-calculus`(i).
* Core `lem:walk-expansion-product`(i), `lem:walk-calculus`(ii).
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

/-! ### Kinds whose block norms are seminorms -/

namespace CoreLean.WalkFamilies

open Lattices SeqDom

variable {N : ℕ} {S : SeqDom} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {κ : ObjKind (N := N) (S := S) E}

/-- **The block norms `[·]_y` are seminorms** (Core `def:block-bounds`).  This is
`ObjKind.IsBlockSeminorm` without the domination of the norm, which the data on `𝐁`
(`pointDataKind`) do not have. -/
structure ObjKind.HasSeminormBlocks (κ : ObjKind (N := N) (S := S) E) : Prop where
  /-- `[f + g]_y ≤ [f]_y + [g]_y`. -/
  add_le : ∀ U f g y, κ.blk U (f + g) y ≤ κ.blk U f y + κ.blk U g y
  /-- `[cf]_y = |c| [f]_y`. -/
  smul : ∀ U (c : ℂ) f y, κ.blk U (c • f) y = ‖c‖ * κ.blk U f y

namespace ObjKind.HasSeminormBlocks

variable (h : κ.HasSeminormBlocks)
include h

theorem blk_zero (U y) : κ.blk U 0 y = 0 := by
  simpa using h.smul U 0 0 y

theorem blk_neg (U f y) : κ.blk U (-f) y = κ.blk U f y := by
  simpa using h.smul U (-1) f y

theorem nonneg (U f y) : 0 ≤ κ.blk U f y := by
  have := h.add_le U f (-f) y
  rw [add_neg_cancel, h.blk_zero, h.blk_neg] at this
  linarith

end ObjKind.HasSeminormBlocks

theorem ObjKind.IsBlockSeminorm.hasSeminormBlocks (h : κ.IsBlockSeminorm) : κ.HasSeminormBlocks :=
  ⟨h.add_le, h.smul⟩

/-- The block norms `‖μ(y)‖` of the data on `𝐁` are seminorms (Core `def:block-bounds`(iii)). -/
theorem pointDataKind_hasSeminormBlocks : (pointDataKind (N := N) (S := S)).HasSeminormBlocks :=
  ⟨fun _ _ _ _ ↦ norm_add_le _ _, fun _ c f y ↦ norm_smul c (f y.1)⟩

end CoreLean.WalkFamilies

namespace CoreLean.WilsonLoop

open Lattices SeqDom SequenceAverages SequenceIndex WalkBridge WalkLocal WalkFamilies

variable {N : ℕ}

/-! ### The spacings on the torus -/

section Spacing

variable {A : SeqDom} {sh : A.IsLocalShift} {n : ℕ}

/-- All points of run A have the spacing `a_n` (Supplement `def:two-run-step`). -/
theorem _root_.CoreLean.Lattices.SeqDom.IsLocalShift.IsTorusStep.vectorBlockSpacing_eq
    (h : sh.IsTorusStep n) (x : Site (SequenceAverages.N0 A)) :
    vectorBlockSpacing A x = sp A.L A.k n := by
  rw [vectorBlockSpacing_eq_sp, h.isFull.sc_eq]

/-- All points of run B have the spacing `a_n` of run A (Supplement `def:two-run-step`). -/
theorem _root_.CoreLean.Lattices.SeqDom.IsLocalShift.IsTorusStep.vectorBlockSpacing_fine_eq
    (h : sh.IsTorusStep n) (x : Site (SequenceAverages.N0 sh.fine)) :
    vectorBlockSpacing sh.fine x = sp A.L A.k n := by
  rw [vectorBlockSpacing_eq_sp, h.isFull_fine.sc_eq]
  exact A.sp_shift n

end Spacing

/-! ### The numbers of linked pairs -/

/-- **The constant `c₁(¼, δ) N''`** of the products of two families of walk terms (Core
`lem:walk-expansion-product`(i)), for the side `L` and the radius `R_W`. -/
def walkProductConst (L RW : ℕ) (δ : ℝ) : ℝ :=
  2 ^ 21 * (L : ℝ) ^ 8 * Real.exp (2 * (1 / 4 * δ)) * (1 / 4 * δ)⁻¹ ^ 4 * countN2 L RW

theorem c1_mul_countN2 (S : SeqDom) (RW : ℕ) (δ : ℝ) :
    S.toContSeq.c1 (1 / 4) δ * countN2 S.L RW = walkProductConst S.L RW δ :=
  rfl

theorem countN2_nonneg (L RW : ℕ) : 0 ≤ countN2 L RW := by unfold countN2; positivity

theorem walkProductConst_nonneg (L RW : ℕ) (δ : ℝ) : 0 ≤ walkProductConst L RW δ :=
  mul_nonneg (by positivity) (countN2_nonneg L RW)

/-- **(W3) for linked pairs** (Core `lem:walk-expansion-product`(i)): if each first index has at
most `n` keys of second indices, the products `b₁b₂` have the bound `n B₁ B₂`. -/
theorem HasFibreMajorant.linkedPair {T I₁ I₂ κ : Type} {key₁ : I₁ → κ} {key₂ : I₂ → κ}
    {b₁ : I₁ → ℝ} {b₂ : I₂ → ℝ} {B₁ B₂ n : ℝ} {f : T → I₁ × I₂} (hn : 0 ≤ n)
    (hf : Function.Injective f)
    (hlink : ∀ x, ∃ keys : Finset κ, (keys.card : ℝ) ≤ n ∧ ∀ t, (f t).1 = x → key₂ (f t).2 ∈ keys)
    (h₁ : HasFibreMajorant key₁ b₁ B₁) (h₂ : HasFibreMajorant key₂ b₂ B₂) :
    HasFibreMajorant (fun t ↦ key₁ (f t).1) (fun t ↦ b₁ (f t).1 * b₂ (f t).2) (n * (B₁ * B₂)) := by
  have h := HasFibreMajorant.linkedProduct (m := 1) (I := Fin.cons I₁ fun _ ↦ I₂)
    (key := Fin.cons key₁ fun _ ↦ key₂) (f := fun t ↦ Fin.cons (f t).1 fun _ ↦ (f t).2)
    (b := Fin.cons b₁ fun _ ↦ b₂) (B := Fin.cons B₁ fun _ ↦ B₂) zero_le_one hn
    (fun t t' e ↦ hf (Prod.ext (congrFun e 0) (congrFun e 1)))
    (Fin.cases hlink fun i ↦ i.elim0) (Fin.cases h₁ fun _ ↦ h₂)
  simp only [pow_one, one_mul] at h
  refine ⟨fun t ↦ mul_nonneg (h₁.nonneg _) (h₂.nonneg _),
    mul_nonneg hn (mul_nonneg h₁.bound_nonneg h₂.bound_nonneg), fun k s hs ↦ ?_⟩
  have hB := h.sum_le k s hs
  rw [Fin.prod_univ_two] at hB
  exact (Finset.sum_congr rfl fun t _ ↦ (Fin.prod_univ_two _).symm).trans_le hB

section Kernel

variable {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R} {ΩD : Set (Tor (ellT S.L S.mT))}
  {hD : GridDirichlet S hM hR ΩD} {RW : ℕ}

/-- (W3) of Core `eq:walk-expansion-majorant` in the terms of the keys of the walks. -/
theorem hasFibreMajorant_key_iff {I : Type*} {ω : I → RWalk hD RW} {b : I → ℝ} {B : ℝ}
    (hb : ∀ ι, 0 ≤ b ι) (hB : 0 ≤ B) :
    HasFibreMajorant (fun ι ↦ (ω ι).key) b B ↔
      ∀ (q : Cube S hM hR) (r : ℕ) (s : Finset I), (∀ ι ∈ s, (ω ι).first = (q, r)) →
        ∑ ι ∈ s, b ι ≤ B := by
  refine ⟨fun h q r s hs ↦ ?_, fun h ↦ ⟨hb, hB, fun k s hs ↦ h k.1 k.2 s fun ι hι ↦ ?_⟩⟩
  · obtain rfl | ⟨ι₀, h₀⟩ := s.eq_empty_or_nonempty
    · simpa using hB
    · exact h.sum_le (ω ι₀).key s fun ι hι ↦ by
        simp only [RWalk.key, hs ι hι, hs ι₀ h₀]
  · rw [← hs ι hι]
    rfl

open Classical in
/-- **The sum on the right of Core `eq:walk-expansion-term`**: `Σ_{y'} e^{-δd_ω(y, y')} u_{y'}` over
the points `y'` of `𝐁` in `□̃^{r+k}`, for the last cube `□` of the walk and its radius `r`. -/
def _root_.CoreLean.WalkFamilies.RWalk.kernelSum (ω : RWalk hD RW) (δ : ℝ) (k : ℕ) (u : Bp S → ℝ)
    (y : Site (SequenceAverages.N0 S)) : ℝ :=
  ∑ y' : Bp S with y'.1 ∈ enl ω.last.1 (ω.last.2 + k), Real.exp (-(δ * ω.dist y y'.1)) * u y'

theorem _root_.CoreLean.WalkFamilies.RWalk.kernelSum_nonneg (ω : RWalk hD RW) (δ : ℝ) (k : ℕ)
    {u : Bp S → ℝ} (hu : ∀ y, 0 ≤ u y) (y : Site (SequenceAverages.N0 S)) :
    0 ≤ ω.kernelSum δ k u y :=
  Finset.sum_nonneg fun y' _ ↦ mul_nonneg (Real.exp_pos _).le (hu y')

/-- The sums of Core `eq:walk-expansion-term` decrease in the rate and increase in the
enlargement of the last cube. -/
theorem _root_.CoreLean.WalkFamilies.RWalk.kernelSum_mono (ω : RWalk hD RW) {δ δ' : ℝ} {k k' : ℕ}
    {u : Bp S → ℝ} (hu : ∀ y, 0 ≤ u y) (hδ : δ' ≤ δ) (hk : k ≤ k')
    (y : Site (SequenceAverages.N0 S)) : ω.kernelSum δ k u y ≤ ω.kernelSum δ' k' u y := by
  classical
  refine (Finset.sum_le_sum_of_subset_of_nonneg (fun y' hy' ↦ ?_) fun y' _ _ ↦
    mul_nonneg (Real.exp_pos _).le (hu y')).trans (Finset.sum_le_sum fun y' _ ↦
      mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (neg_le_neg
        (mul_le_mul_of_nonneg_right hδ (ω.dist_nonneg y y'.1)))) (hu y'))
  rw [Finset.mem_filter] at hy' ⊢
  exact ⟨hy'.1, enl_mono _ (Nat.add_le_add_left hk _) hy'.2⟩

/-- **The sum over the middle point of a product** (Core `lem:walk-expansion-product`), for three
distances on `𝐁` with `d₃(y, y') ≤ d₁(y, m) + d₂(m, y')` and `d ≤ d₁`:
`Σ_m e^{-δd₁(y, m)} v_m ≤ c₁(¼, δ) β Σ_{y'} e^{-δ''d₃(y, y')} u_{y'}` if
`v_m ≤ β Σ_{y'} e^{-δ'd₂(m, y')} u_{y'}`, for `δ'' ≤ δ'` and `δ'' ≤ 3δ/4`.  With `δ' = δ`
and `δ'' = δ/2` this is the step of part (i).  With `δ' = δ'' = δ/2` no rate is lost when it is
iterated, as part (ii) needs. -/
theorem sum_exp_mul_le {δ δ' δ'' : ℝ} (hδ : 0 < δ) (h₀ : 0 ≤ δ'') (h₁ : δ'' ≤ δ')
    (h₂ : δ'' ≤ 3 / 4 * δ) (hr : S.toContSeq.r1 (1 / 4) δ ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    {d₁ d₂ d₃ : Bp S → Bp S → ℝ} (hd₁ : ∀ y m, S.dF y.1 m.1 ≤ d₁ y m) (hd₂ : ∀ m y', 0 ≤ d₂ m y')
    (hd₃ : ∀ y m y', d₃ y y' ≤ d₁ y m + d₂ m y') {s t : Finset (Bp S)} {u v : Bp S → ℝ}
    (hu : ∀ y, 0 ≤ u y) {β : ℝ} (hβ : 0 ≤ β)
    (hv : ∀ m ∈ s, v m ≤ β * ∑ y' ∈ t, Real.exp (-(δ' * d₂ m y')) * u y') (y : Bp S) :
    ∑ m ∈ s, Real.exp (-(δ * d₁ y m)) * v m ≤
      S.toContSeq.c1 (1 / 4) δ * β * ∑ y' ∈ t, Real.exp (-(δ'' * d₃ y y')) * u y' := by
  set U := ∑ y' ∈ t, Real.exp (-(δ'' * d₃ y y')) * u y' with hU
  have hU₀ : 0 ≤ U := Finset.sum_nonneg fun y' _ ↦ mul_nonneg (Real.exp_pos _).le (hu y')
  have hexp (m y' : Bp S) : Real.exp (-(δ * d₁ y m)) * Real.exp (-(δ' * d₂ m y')) ≤
      Real.exp (-(δ / 4 * (retainedCompositionSetting S).d y m)) *
        Real.exp (-(δ'' * d₃ y y')) := by
    rw [← Real.exp_add, ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have h₁ : (retainedCompositionSetting S).d y m ≤ d₁ y m := hd₁ y m
    nlinarith [hd₃ y m y', (S.dF_nonneg y.1 m.1).trans (hd₁ y m), hd₂ m y']
  have hterm (m) (hm : m ∈ s) : Real.exp (-(δ * d₁ y m)) * v m ≤
      Real.exp (-(δ / 4 * (retainedCompositionSetting S).d y m)) * (β * U) := by
    refine (mul_le_mul_of_nonneg_left (hv m hm) (Real.exp_pos _).le).trans ?_
    rw [mul_left_comm, mul_left_comm _ β, hU, Finset.mul_sum, Finset.mul_sum _ _ (Real.exp _)]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun y' _ ↦ ?_) hβ
    rw [← mul_assoc, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hexp m y') (hu y')
  calc
    _ ≤ ∑ m ∈ s, Real.exp (-(δ / 4 * (retainedCompositionSetting S).d y m)) * (β * U) :=
      Finset.sum_le_sum hterm
    _ ≤ ∑ m, Real.exp (-(δ / 4 * (retainedCompositionSetting S).d y m)) * (β * U) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦
        mul_nonneg (Real.exp_pos _).le (mul_nonneg hβ hU₀)
    _ ≤ S.toContSeq.c1 (1 / 4) δ * (β * U) := by
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right (sum_exp_dB_le hδ hr y) (mul_nonneg hβ hU₀)
    _ = _ := (mul_assoc _ _ _).symm

/-- `sum_exp_mul_le` for the distances of two linked walks and of their composition (Core
`lem:walk-expansion-product`). -/
theorem sum_exp_dist_mul_le {δ δ' δ'' : ℝ} (hδ : 0 < δ) (h₀ : 0 ≤ δ'') (h₁ : δ'' ≤ δ')
    (h₂ : δ'' ≤ 3 / 4 * δ) (hr : S.toContSeq.r1 (1 / 4) δ ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    {ω ω' : RWalk hD RW} (hl : ω.Linked ω') {s t : Finset (Bp S)} {u v : Bp S → ℝ}
    (hu : ∀ y, 0 ≤ u y) {β : ℝ} (hβ : 0 ≤ β)
    (hv : ∀ m ∈ s, v m ≤ β * ∑ y' ∈ t, Real.exp (-(δ' * ω'.dist m.1 y'.1)) * u y') (y : Bp S) :
    ∑ m ∈ s, Real.exp (-(δ * ω.dist y.1 m.1)) * v m ≤
      S.toContSeq.c1 (1 / 4) δ * β *
        ∑ y' ∈ t, Real.exp (-(δ'' * (RWalk.compose hl).dist y.1 y'.1)) * u y' :=
  sum_exp_mul_le hδ h₀ h₁ h₂ hr (d₁ := fun y m ↦ ω.dist y.1 m.1) (d₂ := fun m y' ↦ ω'.dist m.1 y'.1)
    (fun _ _ ↦ dF_le_dist ω _ _) (fun _ _ ↦ ω'.dist_nonneg _ _)
    (fun _ _ _ ↦ dist_append_le ω ω' _ _ _ _) hu hβ hv y

/-- `sum_exp_dist_mul_le` for the sums of Core `eq:walk-expansion-term`: the last cube of the
composed walk is that of the second walk. -/
theorem sum_exp_dist_mul_le_kernelSum {δ δ' δ'' : ℝ} (hδ : 0 < δ) (h₀ : 0 ≤ δ'') (h₁ : δ'' ≤ δ')
    (h₂ : δ'' ≤ 3 / 4 * δ) (hr : S.toContSeq.r1 (1 / 4) δ ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    {ω ω' : RWalk hD RW} (hl : ω.Linked ω') {s : Finset (Bp S)} {k : ℕ} {u v : Bp S → ℝ}
    (hu : ∀ y, 0 ≤ u y) {β : ℝ} (hβ : 0 ≤ β) (hv : ∀ m ∈ s, v m ≤ β * ω'.kernelSum δ' k u m.1)
    (y : Bp S) :
    ∑ m ∈ s, Real.exp (-(δ * ω.dist y.1 m.1)) * v m ≤
      S.toContSeq.c1 (1 / 4) δ * β * (RWalk.compose hl).kernelSum δ'' k u y.1 := by
  rw [RWalk.kernelSum, RWalk.compose_last hl]
  exact sum_exp_dist_mul_le hδ h₀ h₁ h₂ hr hl hu hβ hv y

end Kernel

/-! ### The bounds of a family at one quadruple -/

section Bounds

variable {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R} {ΩD : Set (Tor (ellT S.L S.mT))}
  {hD : GridDirichlet S hM hR ΩD} {RW : ℕ} {E₁ E₂ : Type*} [NormedAddCommGroup E₁]
  [NormedSpace ℂ E₁] [NormedAddCommGroup E₂] [NormedSpace ℂ E₂]

/-- **The bounds (W1) and (W3) of a family of walk terms at one quadruple** `Φ`, for the walks in
the set `X` (Core `def:walk-expansion`).  These are the properties of a family which its products
and its closeness to another family use.  Unlike those of `IsWalkFamily`, they pass to products and
series for all kinds of objects whose block norms are nonnegative. -/
structure HasWalkBounds (κ₁ : ObjKind (N := N) (S := S) E₁) (κ₂ : ObjKind (N := N) (S := S) E₂)
    (X : Set (Site (SequenceAverages.N0 S))) {I : Type*} (ω : I → RWalk hD RW)
    (K : I → Quad S N → E₁ →L[ℂ] E₂) (Φ : Quad S N) (p : ℤ) (B δ : ℝ) (b : I → ℝ) : Prop where
  /-- The numbers `b_ι` are nonnegative. -/
  nonneg : ∀ ι, 0 ≤ b ι
  /-- (W3). -/
  majorant : ∀ (q : Cube S hM hR) (r : ℕ) (s : Finset I), (∀ ι ∈ s, (ω ι).first = (q, r)) →
    ∑ ι ∈ s, b ι ≤ B
  /-- (W1): the input is read on the last cube. -/
  reads_last : ∀ ι, (ω ι).X ⊆ X → ∀ f,
    K ι Φ f = K ι Φ (κ₁.rest (enl (ω ι).last.1 ((ω ι).last.2 + 4)) f)
  /-- (W1): the output vanishes off the first cube. -/
  vanishes_first : ∀ ι, (ω ι).X ⊆ X → ∀ f (y : Bp S),
    y.1 ∉ enl (ω ι).first.1 ((ω ι).first.2 + 4) → κ₂.blk Φ.U (K ι Φ f) y = 0
  /-- (W1), Core `eq:walk-expansion-term`. -/
  bound : ∀ ι, (ω ι).X ⊆ X → ∀ f (y : Bp S), y.1 ∈ enl (ω ι).first.1 ((ω ι).first.2 + 4) →
    κ₂.blk Φ.U (K ι Φ f) y ≤
      b ι * vectorBlockSpacing S y.1 ^ p * (ω ι).kernelSum δ 4 (κ₁.blk Φ.U f) y.1

variable {κ₁ : ObjKind (N := N) (S := S) E₁} {κ₂ : ObjKind (N := N) (S := S) E₂}
  {X : Set (Site (SequenceAverages.N0 S))} {I : Type*} {ω : I → RWalk hD RW}
  {K : I → Quad S N → E₁ →L[ℂ] E₂} {Φ : Quad S N} {p : ℤ} {B δ : ℝ} {b : I → ℝ}

/-- A family of walk terms (Core `def:walk-expansion`) has its bounds at every quadruple which is
admissible on `X`. -/
theorem _root_.CoreLean.WalkFamilies.IsWalkFamily.hasWalkBounds {G : GaugeGroup N}
    {𝔔 : DomFamily (S := S) (hM := hM) (hR := hR) (N := N)}
    (h : IsWalkFamily G κ₁ κ₂ 𝔔 B p δ ω b K) (hΦ : WalkFamilies.Admissible hD RW 𝔔 X Φ) :
    HasWalkBounds κ₁ κ₂ X ω K Φ p B δ b :=
  ⟨h.b_nonneg, h.majorant, fun ι hX ↦ h.reads_last ι Φ (hΦ.mono hX),
    fun ι hX ↦ h.vanishes_first ι Φ (hΦ.mono hX), fun ι hX ↦ h.bound ι Φ (hΦ.mono hX)⟩

/-- A part of a family of walk terms (Core `def:walk-expansion`) has the same bounds. -/
theorem HasWalkBounds.comp_injective (h : HasWalkBounds κ₁ κ₂ X ω K Φ p B δ b) {J : Type*}
    {i : J → I} (hi : Function.Injective i) :
    HasWalkBounds κ₁ κ₂ X (ω ∘ i) (K ∘ i) Φ p B δ (b ∘ i) := by
  refine ⟨fun j ↦ h.nonneg _, fun q r s hs ↦ ?_, fun j ↦ h.reads_last _,
    fun j ↦ h.vanishes_first _, fun j ↦ h.bound _⟩
  refine (Finset.sum_map s ⟨i, hi⟩ b).symm.trans_le (h.majorant q r _ fun x hx ↦ ?_)
  obtain ⟨j, hj, rfl⟩ := Finset.mem_map.1 hx
  exact hs j hj

/-- The bound of Core `eq:walk-expansion-term` at all points. -/
theorem HasWalkBounds.blk_le (h : HasWalkBounds κ₁ κ₂ X ω K Φ p B δ b)
    (hκ₁ : ∀ U f y, 0 ≤ κ₁.blk U f y) {ι : I} (hX : (ω ι).X ⊆ X) (f : E₁) (y : Bp S) :
    κ₂.blk Φ.U (K ι Φ f) y ≤
      b ι * vectorBlockSpacing S y.1 ^ p * (ω ι).kernelSum δ 4 (κ₁.blk Φ.U f) y.1 := by
  by_cases hy : y.1 ∈ enl (ω ι).first.1 ((ω ι).first.2 + 4)
  · exact h.bound ι hX f y hy
  · rw [h.vanishes_first ι hX f y hy]
    exact mul_nonneg (mul_nonneg (h.nonneg ι) (zpow_pos (vectorBlockSpacing_pos S y.1) p).le)
      (RWalk.kernelSum_nonneg _ _ _ (hκ₁ _ _) _)

end Bounds

/-! ### Products -/

section Products

variable {A : SeqDom} {sh : A.IsLocalShift} {hM : 12 ≤ A.L ^ A.mM} {hR : 12 * A.L ≤ A.R}
  {ΩD : Set (Tor (ellT A.L A.mT))} {hD : GridDirichlet A hM hR ΩD}
  {hD' : GridDirichlet sh.fine hM hR ΩD} {RW : ℕ}

/-- If the walk of run B is a walk of the set `Y`, so is the same walk of run A (Supplement
`def:two-run-families`). -/
theorem IsSameWalk.X_subset {ω : RWalk hD RW} {ω' : RWalk hD' RW} (h : IsSameWalk sh ω ω')
    {Y : Set (Tor (ellT A.L A.mT))} (hY : ω'.X ⊆ sh.fine.ef ⁻¹' Y) : ω.X ⊆ A.ef ⁻¹' Y := by
  intro x hx
  simp only [RWalk.X, Set.mem_iUnion, exists_prop] at hx
  obtain ⟨c, hc, hxc⟩ := hx
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hc
  have hi' : i < ω'.cubes.length := h.length_eq ▸ hi
  obtain ⟨hq, hr⟩ := h.get hi hi'
  obtain ⟨z, hz⟩ := sh.exists_fine_ef_eq x
  have hzX : z ∈ ω'.X := by
    simp only [RWalk.X, Set.mem_iUnion, exists_prop]
    refine ⟨ω'.cubes[i], List.getElem_mem hi', ?_⟩
    simp only [List.get_eq_getElem] at hq hr
    rw [hr]
    exact (hq.mem_enl_iff_of_ef_eq _ hz).2 hxc
  have := hY hzX
  rwa [Set.mem_preimage, hz] at this

/-- The numbers of a family of run B, at the same walks of run A, satisfy (W3) there (Supplement
`lem:two-run-calculus`(i)). -/
theorem HasFibreMajorant.comp_isSameWalk {I J : Type*} {ω : I → RWalk hD RW}
    {ω' : J → RWalk hD' RW} {e : I ≃ J} (he : ∀ ι, IsSameWalk sh (ω ι) (ω' (e ι))) {b : J → ℝ}
    {B : ℝ} (hb : HasFibreMajorant (fun ι ↦ (ω' ι).key) b B) :
    HasFibreMajorant (fun ι ↦ (ω ι).key) (b ∘ e) B := by
  refine ⟨fun ι ↦ hb.nonneg _, hb.bound_nonneg, fun k s hs ↦ ?_⟩
  obtain rfl | ⟨ι₀, h₀⟩ := s.eq_empty_or_nonempty
  · simpa using hb.bound_nonneg
  refine (Finset.sum_map s e.toEmbedding b).symm.trans_le ?_
  refine hb.sum_le (ω' (e ι₀)).key _ fun j hj ↦ ?_
  obtain ⟨ι, hι, rfl⟩ := Finset.mem_map.1 hj
  have hk : (ω ι).key = (ω ι₀).key := (hs ι hι).trans (hs ι₀ h₀).symm
  simp only [RWalk.key, Prod.mk.injEq, Fin.mk.injEq] at hk
  simp only [RWalk.key, Equiv.coe_toEmbedding, Prod.mk.injEq, Fin.mk.injEq, (he ι).first_snd,
    (he ι₀).first_snd]
  exact ⟨(he ι).first.right_unique (hk.1 ▸ (he ι₀).first), hk.2⟩

variable {E₁ E₂ E₃ F₁ F₂ F₃ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℂ E₁]
  [NormedAddCommGroup E₂] [NormedSpace ℂ E₂] [NormedAddCommGroup E₃] [NormedSpace ℂ E₃]
  [NormedAddCommGroup F₁] [NormedSpace ℂ F₁] [NormedAddCommGroup F₂] [NormedSpace ℂ F₂]
  [NormedAddCommGroup F₃] [NormedSpace ℂ F₃] {κ₁ : ObjKind (N := N) (S := sh.fine) F₁}
  {κ₂ : ObjKind (N := N) (S := sh.fine) F₂} {κ₂' : ObjKind (N := N) (S := A) E₂}
  {κ₃ : ObjKind (N := N) (S := A) E₃} {π₁ : F₁ → E₁} {π₂ : F₂ → E₂} {π₃ : F₃ → E₃}
  {I₁ I₂ J₁ J₂ : Type} {ω₁ : I₁ → RWalk hD RW} {ω₂ : I₂ → RWalk hD RW}
  {ω₁' : J₁ → RWalk hD' RW} {ω₂' : J₂ → RWalk hD' RW} {K₁ : I₁ → Quad A N → E₂ →L[ℂ] E₃}
  {K₂ : I₂ → Quad A N → E₁ →L[ℂ] E₂} {K₁' : J₁ → Quad sh.fine N → F₂ →L[ℂ] F₃}
  {K₂' : J₂ → Quad sh.fine N → F₁ →L[ℂ] F₂} {b₁ : I₁ → ℝ} {b₂ : J₂ → ℝ}
  {Y : Set (Tor (ellT A.L A.mT))} {Φ : Quad A N} {Φ' : Quad sh.fine N} {p₁ p₂ : ℤ}
  {B₁ B₂ ε₁ ε₂ a δ δ' δ'' : ℝ} {e₁ : I₁ ≃ J₁} {e₂ : I₂ ≃ J₂} {d₁ : I₁ → ℝ} {d₂ : I₂ → ℝ}

/-- The bound of the defects (Supplement `def:two-run-families`) at all points. -/
theorem HasDefectBounds.blk_le (hε₂ : 0 ≤ ε₂) (hκ₁ : ∀ U f y, 0 ≤ κ₁.blk U f y)
    (h₂ : HasDefectBounds sh κ₁ κ₂' π₁ π₂ Y ω₂ K₂ ω₂' K₂' Φ Φ' p₂ B₂ ε₂ δ e₂ d₂) {ι₂ : I₂}
    (hX₂ : (ω₂' (e₂ ι₂)).X ⊆ sh.fine.ef ⁻¹' Y) (f : F₁) {y : Bp A} {z : Bp sh.fine}
    (hz : sh.fine.ef z.1 = A.ef y.1) :
    κ₂'.blk Φ.U (π₂ (K₂' (e₂ ι₂) Φ' f) - K₂ ι₂ Φ (π₁ f)) y ≤
      ε₂ * d₂ ι₂ * vectorBlockSpacing A y.1 ^ p₂ *
        (ω₂' (e₂ ι₂)).kernelSum δ 5 (κ₁.blk Φ'.U f) z.1 := by
  by_cases hy : y.1 ∈ enl (ω₂ ι₂).first.1 ((ω₂ ι₂).first.2 + 5)
  · exact h₂.bound ι₂ hX₂ f y z hz hy
  · rw [h₂.vanishes_first ι₂ hX₂ f y hy]
    exact mul_nonneg (mul_nonneg (mul_nonneg hε₂ (h₂.nonneg _))
      (zpow_pos (vectorBlockSpacing_pos A y.1) _).le) (RWalk.kernelSum_nonneg _ _ _ (hκ₁ _ _) _)

/-- **The defect of a factor after an object of run B** (Supplement `lem:two-run-calculus`(i)): the
bound of `(π₃K₁ᴮ - K₁ᴬπ₂)g` for an object `g` with the bound of a walk linked to that of the
factor. -/
theorem HasDefectBounds.blk_comp_le (hδ : 0 < δ) (hδ₀ : 0 ≤ δ'') (hδ₁ : δ'' ≤ δ')
    (hδ₂ : δ'' ≤ 3 / 4 * δ)
    (hr : sh.fine.toContSeq.r1 (1 / 4) δ ≤ ((sh.fine.R * sh.fine.L ^ sh.fine.mM : ℕ) : ℝ))
    (hε₁ : 0 ≤ ε₁)
    (h₁ : HasDefectBounds sh κ₂ κ₃ π₂ π₃ Y ω₁ K₁ ω₁' K₁' Φ Φ' p₁ B₁ ε₁ δ e₁ d₁) {ι₁ : I₁}
    {ω : RWalk hD' RW} (hl : (ω₁' (e₁ ι₁)).Linked ω) (hX₁ : (ω₁' (e₁ ι₁)).X ⊆ sh.fine.ef ⁻¹' Y)
    {g : F₂} {k : ℕ} {u : Bp sh.fine → ℝ} (hu : ∀ y, 0 ≤ u y) {β : ℝ} (hβ : 0 ≤ β)
    (hv : ∀ m, κ₂.blk Φ'.U g m ≤ β * ω.kernelSum δ' k u m.1) {y : Bp A} {z : Bp sh.fine}
    (hz : sh.fine.ef z.1 = A.ef y.1) :
    κ₃.blk Φ.U (π₃ (K₁' (e₁ ι₁) Φ' g) - K₁ ι₁ Φ (π₂ g)) y ≤
      ε₁ * d₁ ι₁ * vectorBlockSpacing A y.1 ^ p₁ * (sh.fine.toContSeq.c1 (1 / 4) δ * β *
        (RWalk.compose hl).kernelSum δ'' k u z.1) := by
  have hc : 0 ≤ ε₁ * d₁ ι₁ * vectorBlockSpacing A y.1 ^ p₁ :=
    mul_nonneg (mul_nonneg hε₁ (h₁.nonneg _)) (zpow_pos (vectorBlockSpacing_pos A y.1) _).le
  by_cases hy : y.1 ∈ enl (ω₁ ι₁).first.1 ((ω₁ ι₁).first.2 + 5)
  · exact (h₁.bound ι₁ hX₁ g y z hz hy).trans (mul_le_mul_of_nonneg_left
      (sum_exp_dist_mul_le_kernelSum hδ hδ₀ hδ₁ hδ₂ hr hl hu hβ (fun m _ ↦ hv m) z) hc)
  · rw [h₁.vanishes_first ι₁ hX₁ g y hy]
    exact mul_nonneg hc (mul_nonneg (mul_nonneg (c1_nonneg _ _) hβ)
      (RWalk.kernelSum_nonneg _ _ _ hu _))

/-- **A factor of run A after an object bounded by a walk of run B** (Supplement
`lem:two-run-calculus`(i)): the bound of `K₁ᴬg`.  The sum over the middle points of run A is one
over those of run B, and the distances of run B are smaller (`IsSameWalk.dist_le`). -/
theorem HasWalkBounds.blk_le_of_isSameWalk (hE : sh.E = Set.univ) (hδ : 0 < δ) (hδ₀ : 0 ≤ δ'')
    (hδ₁ : δ'' ≤ δ') (hδ₂ : δ'' ≤ 3 / 4 * δ)
    (hr : sh.fine.toContSeq.r1 (1 / 4) δ ≤ ((sh.fine.R * sh.fine.L ^ sh.fine.mM : ℕ) : ℝ))
    (hκ₂' : ∀ U f y, 0 ≤ κ₂'.blk U f y)
    (hK₁ : HasWalkBounds κ₂' κ₃ (A.ef ⁻¹' Y) ω₁ K₁ Φ p₁ B₁ δ b₁) {ι₁ : I₁} {ω ω' : RWalk hD' RW}
    (hω : IsSameWalk sh (ω₁ ι₁) ω) (hl : ω.Linked ω') (hX : ω.X ⊆ sh.fine.ef ⁻¹' Y) {g : E₂}
    {k : ℕ} {u : Bp sh.fine → ℝ} (hu : ∀ y, 0 ≤ u y) {β : ℝ} (hβ : 0 ≤ β)
    (hv : ∀ (m : Bp A) (z : Bp sh.fine), sh.fine.ef z.1 = A.ef m.1 →
      κ₂'.blk Φ.U g m ≤ β * ω'.kernelSum δ' k u z.1) {y : Bp A} {z : Bp sh.fine}
    (hz : sh.fine.ef z.1 = A.ef y.1) :
    κ₃.blk Φ.U (K₁ ι₁ Φ g) y ≤
      b₁ ι₁ * vectorBlockSpacing A y.1 ^ p₁ * (sh.fine.toContSeq.c1 (1 / 4) δ * β *
        (RWalk.compose hl).kernelSum δ'' k u z.1) := by
  classical
  obtain ⟨e, he⟩ := IsLocalShift.exists_detEquiv hE
  refine (hK₁.blk_le hκ₂' (hω.X_subset hX) g y).trans (mul_le_mul_of_nonneg_left ?_
    (mul_nonneg (hK₁.nonneg _) (zpow_pos (vectorBlockSpacing_pos A y.1) _).le))
  have hker := sum_exp_dist_mul_le_kernelSum hδ hδ₀ hδ₁ hδ₂ hr hl (s := Finset.univ)
    (v := fun m ↦ κ₂'.blk Φ.U g (e.symm m)) hu hβ
    (fun m _ ↦ hv _ m (by rw [← he, e.apply_symm_apply])) z
  refine le_trans ?_ hker
  rw [← Equiv.sum_comp e]
  refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun m _ _ ↦
    mul_nonneg (Real.exp_pos _).le (hκ₂' _ _ _)).trans (Finset.sum_le_sum fun m _ ↦ ?_)
  rw [e.symm_apply_apply]
  refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (neg_le_neg ?_)) (hκ₂' _ _ _)
  exact mul_le_mul_of_nonneg_left (hω.dist_le hE hz (he m)) hδ.le

/-- **The defect of the outer factor** (Supplement `lem:two-run-calculus`(i), the term with
`D^{(1)}`): the bound of `(π₃K₁ᴮ - K₁ᴬπ₂)(K₂ᴮf)`. -/
theorem HasDefectBounds.blk_outer_le (hδ : 0 < δ) (hδ₀ : 0 ≤ δ'') (hδ₁ : δ'' ≤ δ')
    (hδ₂ : δ'' ≤ 3 / 4 * δ)
    (hr : sh.fine.toContSeq.r1 (1 / 4) δ ≤ ((sh.fine.R * sh.fine.L ^ sh.fine.mM : ℕ) : ℝ))
    (ha : ∀ x, vectorBlockSpacing A x = a) (ha' : ∀ x, vectorBlockSpacing sh.fine x = a)
    (ha₀ : 0 < a) (hε₁ : 0 ≤ ε₁) (hκ₁ : ∀ U f y, 0 ≤ κ₁.blk U f y)
    (h₁ : HasDefectBounds sh κ₂ κ₃ π₂ π₃ Y ω₁ K₁ ω₁' K₁' Φ Φ' p₁ B₁ ε₁ δ e₁ d₁)
    (hK₂' : HasWalkBounds κ₁ κ₂ (sh.fine.ef ⁻¹' Y) ω₂' K₂' Φ' p₂ B₂ δ' b₂) {ι₁ : I₁} {j₂ : J₂}
    (hl : (ω₁' (e₁ ι₁)).Linked (ω₂' j₂)) (hX₁ : (ω₁' (e₁ ι₁)).X ⊆ sh.fine.ef ⁻¹' Y)
    (hX₂ : (ω₂' j₂).X ⊆ sh.fine.ef ⁻¹' Y) (f : F₁) {y : Bp A} {z : Bp sh.fine}
    (hz : sh.fine.ef z.1 = A.ef y.1) :
    κ₃.blk Φ.U (π₃ (K₁' (e₁ ι₁) Φ' (K₂' j₂ Φ' f)) - K₁ ι₁ Φ (π₂ (K₂' j₂ Φ' f))) y ≤
      ε₁ * (sh.fine.toContSeq.c1 (1 / 4) δ * (d₁ ι₁ * b₂ j₂)) *
        (a ^ (p₁ + p₂) * (RWalk.compose hl).kernelSum δ'' 5 (κ₁.blk Φ'.U f) z.1) := by
  have hβ : 0 ≤ b₂ j₂ * a ^ p₂ := mul_nonneg (hK₂'.nonneg _) (zpow_pos ha₀ p₂).le
  refine (h₁.blk_comp_le (k := 5) hδ hδ₀ hδ₁ hδ₂ hr hε₁ hl hX₁ (hκ₁ Φ'.U f) hβ
    (fun m ↦ ?_) hz).trans_eq ?_
  · rw [← ha' m.1] at hβ ⊢
    exact (hK₂'.blk_le hκ₁ hX₂ f m).trans (mul_le_mul_of_nonneg_left
      (RWalk.kernelSum_mono _ (hκ₁ Φ'.U f) le_rfl (Nat.le_succ 4) _) hβ)
  · rw [ha, zpow_add₀ ha₀.ne']
    ring

/-- **The defect of the inner factor** (Supplement `lem:two-run-calculus`(i), the term with
`D^{(2)}`): the bound of `K₁ᴬ(π₂K₂ᴮf - K₂ᴬπ₁f)`. -/
theorem HasDefectBounds.blk_inner_le (hE : sh.E = Set.univ) (hδ : 0 < δ) (hδ₀ : 0 ≤ δ'')
    (hδ₁ : δ'' ≤ δ') (hδ₂ : δ'' ≤ 3 / 4 * δ)
    (hr : sh.fine.toContSeq.r1 (1 / 4) δ ≤ ((sh.fine.R * sh.fine.L ^ sh.fine.mM : ℕ) : ℝ))
    (ha : ∀ x, vectorBlockSpacing A x = a) (ha₀ : 0 < a) (hε₂ : 0 ≤ ε₂)
    (hκ₁ : ∀ U f y, 0 ≤ κ₁.blk U f y) (hκ₂' : ∀ U f y, 0 ≤ κ₂'.blk U f y)
    (hK₁ : HasWalkBounds κ₂' κ₃ (A.ef ⁻¹' Y) ω₁ K₁ Φ p₁ B₁ δ b₁)
    (h₂ : HasDefectBounds sh κ₁ κ₂' π₁ π₂ Y ω₂ K₂ ω₂' K₂' Φ Φ' p₂ B₂ ε₂ δ' e₂ d₂) {ι₁ : I₁}
    {ι₂ : I₂} {ω : RWalk hD' RW} (hω : IsSameWalk sh (ω₁ ι₁) ω) (hl : ω.Linked (ω₂' (e₂ ι₂)))
    (hX₁ : ω.X ⊆ sh.fine.ef ⁻¹' Y) (hX₂ : (ω₂' (e₂ ι₂)).X ⊆ sh.fine.ef ⁻¹' Y) (f : F₁) {y : Bp A}
    {z : Bp sh.fine} (hz : sh.fine.ef z.1 = A.ef y.1) :
    κ₃.blk Φ.U (K₁ ι₁ Φ (π₂ (K₂' (e₂ ι₂) Φ' f) - K₂ ι₂ Φ (π₁ f))) y ≤
      ε₂ * (sh.fine.toContSeq.c1 (1 / 4) δ * (b₁ ι₁ * d₂ ι₂)) *
        (a ^ (p₁ + p₂) * (RWalk.compose hl).kernelSum δ'' 5 (κ₁.blk Φ'.U f) z.1) := by
  refine (hK₁.blk_le_of_isSameWalk hE hδ hδ₀ hδ₁ hδ₂ hr hκ₂' hω hl hX₁ (hκ₁ Φ'.U f)
    (mul_nonneg (mul_nonneg hε₂ (h₂.nonneg _)) (zpow_pos ha₀ p₂).le)
    (fun m z hz ↦ ha m.1 ▸ h₂.blk_le hε₂ hκ₁ hX₂ f hz) hz).trans_eq ?_
  rw [ha, zpow_add₀ ha₀.ne']
  ring

/-- **Products of close families on the torus** (Supplement `lem:two-run-calculus`(i) for two
factors), with all spacings equal to `a`: the error is `ε₁ + ε₂`, and the numbers are the mean of
`c₁b₁'b₂` and `c₁b₁b₂'` with the weights `ε₁`, `ε₂`.  The rates of the factors are `δ` and `δ'`, and
that of the product is any `δ'' ≤ δ'` with `δ'' ≤ 3δ/4`. -/
theorem HasDefectBounds.prodK (hE : sh.E = Set.univ) (hsep : 27 * ((20 + 2 * RW) * A.L) ≤ A.R)
    (hδ : 0 < δ) (hδ₀ : 0 ≤ δ'') (hδ₁ : δ'' ≤ δ') (hδ₂ : δ'' ≤ 3 / 4 * δ)
    (hr : sh.fine.toContSeq.r1 (1 / 4) δ ≤ ((sh.fine.R * sh.fine.L ^ sh.fine.mM : ℕ) : ℝ))
    (ha : ∀ x, vectorBlockSpacing A x = a) (ha' : ∀ x, vectorBlockSpacing sh.fine x = a)
    (ha₀ : 0 < a) (hB₁ : 0 ≤ B₁) (hB₂ : 0 ≤ B₂) (hε₁ : 0 ≤ ε₁) (hε₂ : 0 ≤ ε₂)
    (hκ₁ : ∀ U f y, 0 ≤ κ₁.blk U f y) (hrest : κ₁.RestCompat)
    (hκ₂' : ∀ U f y, 0 ≤ κ₂'.blk U f y) (hκ₃ : κ₃.HasSeminormBlocks)
    (hK₁ : HasWalkBounds κ₂' κ₃ (A.ef ⁻¹' Y) ω₁ K₁ Φ p₁ B₁ δ b₁)
    (hK₂' : HasWalkBounds κ₁ κ₂ (sh.fine.ef ⁻¹' Y) ω₂' K₂' Φ' p₂ B₂ δ' b₂)
    (h₁ : HasDefectBounds sh κ₂ κ₃ π₂ π₃ Y ω₁ K₁ ω₁' K₁' Φ Φ' p₁ B₁ ε₁ δ e₁ d₁)
    (h₂ : HasDefectBounds sh κ₁ κ₂' π₁ π₂ Y ω₂ K₂ ω₂' K₂' Φ Φ' p₂ B₂ ε₂ δ' e₂ d₂) :
    HasDefectBounds sh κ₁ κ₃ π₁ π₃ Y (prodW ω₁ ω₂) (WalkFamilies.prodK K₁ K₂) (prodW ω₁' ω₂')
      (WalkFamilies.prodK K₁' K₂') Φ Φ' (p₁ + p₂)
      (sh.fine.toContSeq.c1 (1 / 4) δ * (countN2 A.L RW * (B₁ * B₂))) (ε₁ + ε₂) δ''
      ((e₁.prodCongr e₂).subtypeEquiv fun q ↦
        (IsSameWalk.linked_iff hE (h₁.walk q.1) (h₂.walk q.2)).symm)
      (Finset.univ.centerMass ![ε₁, ε₂]
        ![fun x ↦ sh.fine.toContSeq.c1 (1 / 4) δ * (d₁ x.1.1 * b₂ (e₂ x.1.2)),
          fun x ↦ sh.fine.toContSeq.c1 (1 / 4) δ * (b₁ x.1.1 * d₂ x.1.2)]) := by
  classical
  set c := sh.fine.toContSeq.c1 (1 / 4) δ with hc
  have hc₀ : 0 ≤ c := c1_nonneg _ _
  have hN := countN2_nonneg A.L RW
  have hε : ∀ i, 0 ≤ ![ε₁, ε₂] i := Fin.forall_fin_two.2 ⟨hε₁, hε₂⟩
  -- (W3) for the products of the numbers of two families
  have hpair {t₁ : I₁ → ℝ} {t₂ : I₂ → ℝ} (ht₁ : HasFibreMajorant (fun ι ↦ (ω₁ ι).key) t₁ B₁)
      (ht₂ : HasFibreMajorant (fun ι ↦ (ω₂ ι).key) t₂ B₂) :
      HasFibreMajorant (fun x : ProdIdx ω₁ ω₂ ↦ (ω₁ x.1.1).key)
        (fun x ↦ c * (t₁ x.1.1 * t₂ x.1.2)) (c * (countN2 A.L RW * (B₁ * B₂))) := by
    have h := HasFibreMajorant.linkedPair (f := fun x : ProdIdx ω₁ ω₂ ↦ x.1) hN
      Subtype.val_injective (fun ι ↦ ⟨linkKeys (ω₁ ι), card_linkKeys_le hsep _, fun x hx ↦ by
        subst hx; exact key_mem_linkKeys x.2⟩) ht₁ ht₂
    exact ⟨fun x ↦ mul_nonneg hc₀ (h.nonneg x), mul_nonneg hc₀ h.bound_nonneg, fun k s hs ↦ by
      rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left (h.sum_le k s hs) hc₀⟩
  have hd₁ := (hasFibreMajorant_key_iff h₁.nonneg hB₁).2 h₁.majorant
  have hd₂ := (hasFibreMajorant_key_iff h₂.nonneg hB₂).2 h₂.majorant
  have hb₁ := (hasFibreMajorant_key_iff hK₁.nonneg hB₁).2 hK₁.majorant
  have hb₂ := ((hasFibreMajorant_key_iff hK₂'.nonneg hB₂).2 hK₂'.majorant).comp_isSameWalk h₂.walk
  have hmaj := HasFibreMajorant.centerMass (key := fun x : ProdIdx ω₁ ω₂ ↦ (ω₁ x.1.1).key)
    (β := ![fun x ↦ c * (d₁ x.1.1 * b₂ (e₂ x.1.2)), fun x ↦ c * (b₁ x.1.1 * d₂ x.1.2)]) hε
    (mul_nonneg hc₀ (mul_nonneg hN (mul_nonneg hB₁ hB₂)))
    (Fin.forall_fin_two.2 ⟨hpair hd₁ hb₂, hpair hb₁ hd₂⟩)
  -- the two defects
  have hsplit (x : ProdIdx ω₁ ω₂) (f : F₁) :
      π₃ (K₁' (e₁ x.1.1) Φ' (K₂' (e₂ x.1.2) Φ' f)) - K₁ x.1.1 Φ (K₂ x.1.2 Φ (π₁ f)) =
        (π₃ (K₁' (e₁ x.1.1) Φ' (K₂' (e₂ x.1.2) Φ' f)) -
          K₁ x.1.1 Φ (π₂ (K₂' (e₂ x.1.2) Φ' f))) +
        K₁ x.1.1 Φ (π₂ (K₂' (e₂ x.1.2) Φ' f) - K₂ x.1.2 Φ (π₁ f)) := by
    rw [map_sub, sub_add_sub_cancel]
  have hX {x : ProdIdx ω₁ ω₂}
      {hl : (ω₁' (e₁ x.1.1)).Linked (ω₂' (e₂ x.1.2))}
      (h : (RWalk.compose hl).X ⊆ sh.fine.ef ⁻¹' Y) :
      (ω₁' (e₁ x.1.1)).X ⊆ sh.fine.ef ⁻¹' Y ∧ (ω₂' (e₂ x.1.2)).X ⊆ sh.fine.ef ⁻¹' Y := by
    rwa [RWalk.compose_X, Set.union_subset_iff] at h
  refine ⟨fun x ↦ (h₁.walk x.1.1).compose (h₂.walk x.1.2) x.2 _, hmaj.nonneg, ?_, ?_, ?_, ?_⟩
  · refine (hasFibreMajorant_key_iff hmaj.nonneg hmaj.bound_nonneg).1 ?_
    simpa only [RWalk.key, prodW, RWalk.compose_first] using hmaj
  · intro x hx f f' hf
    obtain ⟨-, hX₂⟩ := hX hx
    have hl := (IsSameWalk.linked_iff hE (h₁.walk x.1.1) (h₂.walk x.1.2)).2 x.2
    have hlast : (RWalk.compose hl).last = (ω₂' (e₂ x.1.2)).last := RWalk.compose_last hl
    change κ₁.rest (enl (RWalk.compose hl).last.1 ((RWalk.compose hl).last.2 + 5)) f =
      κ₁.rest (enl (RWalk.compose hl).last.1 ((RWalk.compose hl).last.2 + 5)) f' at hf
    rw [hlast] at hf
    have hK : K₂' (e₂ x.1.2) Φ' f = K₂' (e₂ x.1.2) Φ' f' := by
      have hsub := enl_mono (ω₂' (e₂ x.1.2)).last.1 (Nat.le_succ ((ω₂' (e₂ x.1.2)).last.2 + 4))
      rw [hK₂'.reads_last _ hX₂ f, hK₂'.reads_last _ hX₂ f', ← hrest _ _ f hsub,
        ← hrest _ _ f' hsub]
      exact congrArg (fun g ↦ K₂' _ Φ' (κ₁.rest _ g)) hf
    refine (hsplit x f).trans (Eq.trans ?_ (hsplit x f').symm)
    rw [h₂.reads_last x.1.2 hX₂ f f' hf, hK]
  · intro x hx f y hy
    obtain ⟨hX₁, -⟩ := hX hx
    rw [prodW, RWalk.compose_first] at hy
    refine le_antisymm ?_ (hκ₃.nonneg _ _ _)
    refine (congrArg (κ₃.blk Φ.U · y) (hsplit x f)).trans_le ((hκ₃.add_le _ _ _ y).trans ?_)
    rw [h₁.vanishes_first x.1.1 hX₁ _ y hy, hK₁.vanishes_first x.1.1
      ((h₁.walk x.1.1).X_subset hX₁) _ y fun h ↦ hy (enl_mono _ (Nat.le_succ _) h),
      add_zero]
  · intro x hx f y z hz hy
    obtain ⟨hX₁, hX₂⟩ := hX hx
    have hl := (IsSameWalk.linked_iff hE (h₁.walk x.1.1) (h₂.walk x.1.2)).2 x.2
    rw [prodW, RWalk.compose_first] at hy
    have ho := h₁.blk_outer_le hδ hδ₀ hδ₁ hδ₂ hr ha ha' ha₀ hε₁ hκ₁ hK₂' hl hX₁ hX₂ f hz
    have hi := HasDefectBounds.blk_inner_le hE hδ hδ₀ hδ₁ hδ₂ hr ha ha₀ hε₂ hκ₁ hκ₂' hK₁ h₂
      (h₁.walk x.1.1) hl hX₁ hX₂ f hz
    have hmean := le_sum_mul_centerMass_of_subadditive (fun g ↦ κ₃.blk Φ.U g y)
      (hκ₃.blk_zero Φ.U y).le (fun g g' ↦ hκ₃.add_le Φ.U g g' y) hε
      ![fun x ↦ c * (d₁ x.1.1 * b₂ (e₂ x.1.2)), fun x ↦ c * (b₁ x.1.1 * d₂ x.1.2)] x _
      ![π₃ (K₁' (e₁ x.1.1) Φ' (K₂' (e₂ x.1.2) Φ' f)) - K₁ x.1.1 Φ (π₂ (K₂' (e₂ x.1.2) Φ' f)),
        K₁ x.1.1 Φ (π₂ (K₂' (e₂ x.1.2) Φ' f) - K₂ x.1.2 Φ (π₁ f))]
      (Fin.forall_fin_two.2 ⟨ho, hi⟩)
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hmean
    refine (congrArg (κ₃.blk Φ.U · y) (hsplit x f)).trans_le (hmean.trans_eq ?_)
    rw [ha, ← mul_assoc]
    rfl

end Products

/-- **The products of close families are close** (Supplement `lem:two-run-calculus`(i) for two
factors, on the torus; Core `lem:walk-calculus`(ii)).  The constant depends on `L`, `R_W` and `δ`
only.  The rate is `δ/2`, so that a product of three factors, by iteration, has the rate `δ/4` of
the source.  The restrictions of the first kind of run B have to be compatible
(`ObjKind.RestCompat`), as the defects read their argument on `□̃^{r+5}` and the terms on
`□̃^{r+4}`. -/
theorem exists_close_prodK (L RW : ℕ) (δ : ℝ) (hδ : 0 < δ) (p₁ p₂ : ℤ) :
    ∃ C > 0, ∀ {A : SeqDom} {sh : A.IsLocalShift} {n : ℕ} {hM : 12 ≤ A.L ^ A.mM}
      {hR : 12 * A.L ≤ A.R} {ΩD : Set (Tor (ellT A.L A.mT))} {hD : GridDirichlet A hM hR ΩD}
      {hD' : GridDirichlet sh.fine hM hR ΩD}, A.L = L → sh.IsTorusStep n →
      27 * ((20 + 2 * RW) * A.L) ≤ A.R →
      A.toContSeq.r1 (1 / 4) δ ≤ ((A.R * A.L ^ A.mM : ℕ) : ℝ) →
    ∀ {E₁ E₂ E₃ F₁ F₂ F₃ : Type} [NormedAddCommGroup E₁] [NormedSpace ℂ E₁] [NormedAddCommGroup E₂]
      [NormedSpace ℂ E₂] [NormedAddCommGroup E₃] [NormedSpace ℂ E₃] [NormedAddCommGroup F₁]
      [NormedSpace ℂ F₁] [NormedAddCommGroup F₂] [NormedSpace ℂ F₂] [NormedAddCommGroup F₃]
      [NormedSpace ℂ F₃] {κ₁ : ObjKind (N := N) (S := sh.fine) F₁}
      {κ₂ : ObjKind (N := N) (S := sh.fine) F₂} {κ₂' : ObjKind (N := N) (S := A) E₂}
      {κ₃ : ObjKind (N := N) (S := A) E₃} {π₁ : F₁ → E₁} {π₂ : F₂ → E₂} {π₃ : F₃ → E₃}
      {I₁ I₂ J₁ J₂ : Type} {ω₁ : I₁ → RWalk hD RW} {ω₂ : I₂ → RWalk hD RW}
      {ω₁' : J₁ → RWalk hD' RW} {ω₂' : J₂ → RWalk hD' RW} {K₁ : I₁ → Quad A N → E₂ →L[ℂ] E₃}
      {K₂ : I₂ → Quad A N → E₁ →L[ℂ] E₂} {K₁' : J₁ → Quad sh.fine N → F₂ →L[ℂ] F₃}
      {K₂' : J₂ → Quad sh.fine N → F₁ →L[ℂ] F₂} {G : GaugeGroup N} {𝔔 𝔔'} {b₁ : I₁ → ℝ}
      {b₂ : J₂ → ℝ} {Y : Set (Tor (ellT A.L A.mT))} {Φ : Quad A N} {Φ' : Quad sh.fine N}
      {B₁ B₂ ε₁ ε₂ : ℝ}, 0 ≤ B₁ → 0 ≤ B₂ → 0 ≤ ε₁ → 0 ≤ ε₂ →
      (∀ U f y, 0 ≤ κ₁.blk U f y) → κ₁.RestCompat → (∀ U f y, 0 ≤ κ₂'.blk U f y) →
      κ₃.HasSeminormBlocks →
      WalkFamilies.Admissible hD RW 𝔔 (A.ef ⁻¹' Y) Φ →
      WalkFamilies.Admissible hD' RW 𝔔' (sh.fine.ef ⁻¹' Y) Φ' →
      IsWalkFamily G κ₂' κ₃ 𝔔 B₁ p₁ δ ω₁ b₁ K₁ →
      IsWalkFamily G κ₁ κ₂ 𝔔' B₂ p₂ δ ω₂' b₂ K₂' →
      AreCloseFamiliesAt sh κ₂ κ₃ π₂ π₃ Y ω₁ K₁ ω₁' K₁' Φ Φ' p₁ B₁ ε₁ δ →
      AreCloseFamiliesAt sh κ₁ κ₂' π₁ π₂ Y ω₂ K₂ ω₂' K₂' Φ Φ' p₂ B₂ ε₂ δ →
      AreCloseFamiliesAt sh κ₁ κ₃ π₁ π₃ Y (prodW ω₁ ω₂) (prodK K₁ K₂) (prodW ω₁' ω₂')
        (prodK K₁' K₂') Φ Φ' (p₁ + p₂) (C * (B₁ * B₂)) (ε₁ + ε₂) (δ / 2) := by
  have hC := walkProductConst_nonneg L RW δ
  refine ⟨walkProductConst L RW δ + 1, by positivity, ?_⟩
  intro A sh n hM hR ΩD hD hD' hL hn hsep hr
  subst hL
  intro E₁ E₂ E₃ F₁ F₂ F₃ _ _ _ _ _ _ _ _ _ _ _ _ κ₁ κ₂ κ₂' κ₃ π₁ π₂ π₃ I₁ I₂ J₁ J₂ ω₁ ω₂ ω₁' ω₂'
    K₁ K₂ K₁' K₂' G 𝔔 𝔔' b₁ b₂ Y Φ Φ' B₁ B₂ ε₁ ε₂ hB₁ hB₂ hε₁ hε₂ hκ₁ hrest hκ₂' hκ₃ hΦ hΦ' hK₁
    hK₂' ⟨e₁, d₁, h₁⟩ ⟨e₂, d₂, h₂⟩
  have h := HasDefectBounds.prodK hn.E_eq hsep hδ (half_pos hδ).le (half_le_self hδ.le)
    (by linarith) hr hn.vectorBlockSpacing_eq
    hn.vectorBlockSpacing_fine_eq (SeqDom.sp_pos A.Lpos n) hB₁ hB₂ hε₁ hε₂ hκ₁ hrest hκ₂' hκ₃
    (hK₁.hasWalkBounds hΦ) (hK₂'.hasWalkBounds hΦ') h₁ h₂
  refine ⟨_, _, { h with majorant := fun q r s hs ↦ (h.majorant q r s hs).trans ?_ }⟩
  rw [← mul_assoc]
  change walkProductConst A.L RW δ * (B₁ * B₂) ≤ _
  nlinarith [mul_nonneg hB₁ hB₂]

/-! ### Sums, signs and monotonicity -/

section Sums

variable {A : SeqDom} {sh : A.IsLocalShift} {hM : 12 ≤ A.L ^ A.mM} {hR : 12 * A.L ≤ A.R}
  {hM' : 12 ≤ sh.fine.L ^ sh.fine.mM} {hR' : 12 * sh.fine.L ≤ sh.fine.R}
  {ΩA : Set (Tor (ellT A.L A.mT))} {ΩB : Set (Tor (ellT sh.fine.L sh.fine.mT))}
  {hD : GridDirichlet A hM hR ΩA} {hD' : GridDirichlet sh.fine hM' hR' ΩB} {RW RW' : ℕ}
  {E₁ E₂ F₁ F₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℂ E₁] [NormedAddCommGroup E₂]
  [NormedSpace ℂ E₂] [NormedAddCommGroup F₁] [NormedSpace ℂ F₁] [NormedAddCommGroup F₂]
  [NormedSpace ℂ F₂] {κ₁ : ObjKind (N := N) (S := sh.fine) F₁}
  {κ₂ : ObjKind (N := N) (S := A) E₂} {π₁ : F₁ → E₁} {π₂ : F₂ → E₂} {Y : Set (Tor (ellT A.L A.mT))}
  {I J I' J' : Type} {ω : I → RWalk hD RW} {ω₂ : J → RWalk hD RW} {ω' : I' → RWalk hD' RW'}
  {ω₂' : J' → RWalk hD' RW'} {K : I → Quad A N → E₁ →L[ℂ] E₂} {K₂ : J → Quad A N → E₁ →L[ℂ] E₂}
  {K' : I' → Quad sh.fine N → F₁ →L[ℂ] F₂} {K₂' : J' → Quad sh.fine N → F₁ →L[ℂ] F₂}
  {Φ : Quad A N} {Φ' : Quad sh.fine N} {p : ℤ} {B B₂ ε ε' δ δ' : ℝ}

/-- **The sum of two close families is close** (Supplement `lem:two-run-calculus`): the two families
side by side, with the sum of the constants of (W3). -/
theorem AreCloseFamiliesAt.sumElim
    (h : AreCloseFamiliesAt sh κ₁ κ₂ π₁ π₂ Y ω K ω' K' Φ Φ' p B ε δ)
    (h₂ : AreCloseFamiliesAt sh κ₁ κ₂ π₁ π₂ Y ω₂ K₂ ω₂' K₂' Φ Φ' p B₂ ε δ) :
    AreCloseFamiliesAt sh κ₁ κ₂ π₁ π₂ Y (Sum.elim ω ω₂) (Sum.elim K K₂) (Sum.elim ω' ω₂')
      (Sum.elim K' K₂') Φ Φ' p (B + B₂) ε δ := by
  obtain ⟨e, b, h⟩ := h
  obtain ⟨e₂, b₂, h₂⟩ := h₂
  refine ⟨e.sumCongr e₂, Sum.elim b b₂, Sum.rec h.walk h₂.walk, Sum.rec h.nonneg h₂.nonneg, ?_,
    Sum.rec h.reads_last h₂.reads_last, Sum.rec h.vanishes_first h₂.vanishes_first,
    Sum.rec h.bound h₂.bound⟩
  intro q r s hs
  rw [Finset.sum_sum_eq_sum_toLeft_add_sum_toRight]
  exact add_le_add (h.majorant q r _ fun ι hι ↦ hs _ (Finset.mem_toLeft.1 hι))
    (h₂.majorant q r _ fun ι hι ↦ hs _ (Finset.mem_toRight.1 hι))

/-- The bounds of the defects (Supplement `def:two-run-families`) are monotone in the constant of
(W3), the error and the rate, for given numbers.  Unlike `HasDefectBounds.mono` this needs only that
the block norms are nonnegative. -/
theorem HasDefectBounds.mono_of_blk_nonneg (hκ : ∀ U f y, 0 ≤ κ₁.blk U f y) {e : I ≃ I'} {b : I → ℝ}
    (h : HasDefectBounds sh κ₁ κ₂ π₁ π₂ Y ω K ω' K' Φ Φ' p B ε δ e b) (hB : B ≤ B₂) (hε : 0 ≤ ε)
    (hδ : δ' ≤ δ) (hε' : ε ≤ ε') :
    HasDefectBounds sh κ₁ κ₂ π₁ π₂ Y ω K ω' K' Φ Φ' p B₂ ε' δ' e b := by
  refine { h with
    majorant := fun q r s hs ↦ (h.majorant q r s hs).trans hB
    bound := fun ι hX f y z hz hy ↦ (h.bound ι hX f y z hz hy).trans ?_ }
  have ha := (zpow_pos (vectorBlockSpacing_pos A y.1) p).le
  have hb := h.nonneg ι
  refine mul_le_mul (by gcongr) (Finset.sum_le_sum fun y' _ ↦ ?_)
    (Finset.sum_nonneg fun y' _ ↦ mul_nonneg (Real.exp_pos _).le (hκ _ _ _))
    (mul_nonneg (mul_nonneg (hε.trans hε') hb) ha)
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (neg_le_neg
    (mul_le_mul_of_nonneg_right hδ (RWalk.dist_nonneg _ _ _)))) (hκ _ _ _)

/-- Closeness (Supplement `def:two-run-families`) is monotone in the constant of (W3), the error and
the rate. -/
theorem AreCloseFamiliesAt.mono (hκ : ∀ U f y, 0 ≤ κ₁.blk U f y)
    (h : AreCloseFamiliesAt sh κ₁ κ₂ π₁ π₂ Y ω K ω' K' Φ Φ' p B ε δ) (hB : B ≤ B₂) (hε : 0 ≤ ε)
    (hδ : δ' ≤ δ) (hε' : ε ≤ ε') :
    AreCloseFamiliesAt sh κ₁ κ₂ π₁ π₂ Y ω K ω' K' Φ Φ' p B₂ ε' δ' := by
  obtain ⟨e, b, h⟩ := h
  exact ⟨e, b, h.mono_of_blk_nonneg hκ hB hε hδ hε'⟩

/-- A factor moves between the numbers `b'_ι` and the error (Supplement `def:two-run-families`), for
given numbers. -/
theorem HasDefectBounds.rescale {t : ℝ} (ht : 0 < t) {e : I ≃ I'} {b : I → ℝ}
    (h : HasDefectBounds sh κ₁ κ₂ π₁ π₂ Y ω K ω' K' Φ Φ' p B ε δ e b) :
    HasDefectBounds sh κ₁ κ₂ π₁ π₂ Y ω K ω' K' Φ Φ' p (t * B) (ε / t) δ e fun ι ↦ t * b ι :=
  { h with
    nonneg := fun ι ↦ mul_nonneg ht.le (h.nonneg ι)
    majorant := fun q r s hs ↦ by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (h.majorant q r s hs) ht.le
    bound := fun ι hX f y z hz hy ↦ by
      rw [← mul_assoc, div_mul_cancel₀ _ ht.ne']
      exact h.bound ι hX f y z hz hy }

/-- **A part of two close families** (Supplement `def:two-run-families`): the defects of the terms
of corresponding sets of indices. -/
theorem HasDefectBounds.comp_injective {e : I ≃ I'} {b : I → ℝ}
    (h : HasDefectBounds sh κ₁ κ₂ π₁ π₂ Y ω K ω' K' Φ Φ' p B ε δ e b) {i : J → I}
    (hi : Function.Injective i) {i' : J' → I'} {e' : J ≃ J'} (he : ∀ j, i' (e' j) = e (i j)) :
    HasDefectBounds sh κ₁ κ₂ π₁ π₂ Y (ω ∘ i) (K ∘ i) (ω' ∘ i') (K' ∘ i') Φ Φ' p B ε δ e'
      (b ∘ i) := by
  refine ⟨fun j ↦ ?_, fun j ↦ h.nonneg _, fun q r s hs ↦ ?_, fun j ↦ ?_, fun j ↦ ?_, fun j ↦ ?_⟩
  · simpa only [Function.comp_apply, he] using h.walk (i j)
  · refine (Finset.sum_map s ⟨i, hi⟩ b).symm.trans_le (h.majorant q r _ fun x hx ↦ ?_)
    obtain ⟨j, hj, rfl⟩ := Finset.mem_map.1 hx
    exact hs j hj
  · simpa only [Function.comp_apply, he] using h.reads_last (i j)
  · simpa only [Function.comp_apply, he] using h.vanishes_first (i j)
  · have hb := h.bound (i j)
    rw [← he j] at hb
    exact hb

/-- A factor moves between the numbers `b'_ι` and the error (Supplement `def:two-run-families`). -/
theorem AreCloseFamiliesAt.rescale {t : ℝ} (ht : 0 < t)
    (h : AreCloseFamiliesAt sh κ₁ κ₂ π₁ π₂ Y ω K ω' K' Φ Φ' p B ε δ) :
    AreCloseFamiliesAt sh κ₁ κ₂ π₁ π₂ Y ω K ω' K' Φ Φ' p (t * B) (ε / t) δ := by
  obtain ⟨e, b, h⟩ := h
  exact ⟨e, _, h.rescale ht⟩

/-- The negatives of close families are close (Supplement `def:two-run-families`), if the map of the
outputs is odd. -/
theorem AreCloseFamiliesAt.neg (hκ : κ₂.HasSeminormBlocks) (hπ : ∀ f, π₂ (-f) = -π₂ f)
    (h : AreCloseFamiliesAt sh κ₁ κ₂ π₁ π₂ Y ω K ω' K' Φ Φ' p B ε δ) :
    AreCloseFamiliesAt sh κ₁ κ₂ π₁ π₂ Y ω (fun i Ψ ↦ -K i Ψ) ω' (fun i Ψ ↦ -K' i Ψ) Φ Φ' p B ε
      δ := by
  obtain ⟨e, b, h⟩ := h
  have hneg (ι f) : π₂ ((-K' (e ι) Φ') f) - (-K ι Φ) (π₁ f) =
      -(π₂ (K' (e ι) Φ' f) - K ι Φ (π₁ f)) := by
    rw [neg_apply, neg_apply, hπ, neg_sub_neg, neg_sub]
  refine ⟨e, b, { h with
    reads_last := fun ι hX f f' hf ↦ ?_
    vanishes_first := fun ι hX f y hy ↦ ?_
    bound := fun ι hX f y z hz hy ↦ ?_ }⟩
  · rw [hneg, hneg, h.reads_last ι hX f f' hf]
  · rw [hneg, hκ.blk_neg, h.vanishes_first ι hX f y hy]
  · rw [hneg, hκ.blk_neg]
    exact h.bound ι hX f y z hz hy

end Sums

/-- **Closeness with the gain `(a₀/a_n)^a`** (Supplement `def:two-run-families`) is monotone in the
constant, the exponent and the rate, as `a₀/a_n ≤ 1`. -/
theorem TwoRunWalkSetting.IsClose.mono {W : TwoRunWalkSetting N} {RW : ℕ} {E₁ E₂ F₁ F₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℂ E₁] [NormedAddCommGroup E₂] [NormedSpace ℂ E₂]
    [NormedAddCommGroup F₁] [NormedSpace ℂ F₁] [NormedAddCommGroup F₂] [NormedSpace ℂ F₂]
    {IA IB : Type} {κ₁ : ObjKind (N := N) (S := W.sh.fine) F₁} {κ₂ : ObjKind (N := N) (S := W.A) E₂}
    {π₁ : F₁ → E₁} {π₂ : F₂ → E₂} {ωA : IA → RWalk W.hD RW} {KA : IA → Quad W.A N → E₁ →L[ℂ] E₂}
    {ωB : IB → RWalk W.hD' RW} {KB : IB → Quad W.sh.fine N → F₁ →L[ℂ] F₂} {p : ℤ}
    {C C' a a' δ δ' : ℝ} (hκ : ∀ U f y, 0 ≤ κ₁.blk U f y) (hC₀ : 0 ≤ C) (hC : C ≤ C') (ha : a' ≤ a)
    (hδ : δ' ≤ δ) (h : W.IsClose κ₁ κ₂ π₁ π₂ ωA KA ωB KB p C a δ) :
    W.IsClose κ₁ κ₂ π₁ π₂ ωA KA ωB KB p C' a' δ' :=
  AreCloseFamiliesAt.mono hκ h hC (mul_nonneg hC₀ (Real.rpow_nonneg W.gain_pos.le _)) hδ
    (mul_le_mul hC (Real.rpow_le_rpow_of_exponent_ge W.gain_pos W.gain_le_one ha)
      (Real.rpow_nonneg W.gain_pos.le _) (hC₀.trans hC))

/-! ### Uniform statements -/

section Uniform

variable [NeZero N] {G : GaugeGroup N} {L RW RX : ℕ} {β : ℝ}

/-- The conditions of Supplement `lem:two-run-one-cube` for larger thresholds imply those for
smaller ones. -/
theorem TwoRunWalkSetting.IsAdmissible.anti {W : TwoRunWalkSetting N}
    {m₀ m₀' e₀ e₀' mM : ℕ} {cc cE γ : ℝ} (hm : m₀' ≤ m₀) (he : e₀' ≤ e₀)
    (h : W.IsAdmissible G L RW RX m₀ e₀ mM β cc cE γ) :
    W.IsAdmissible G L RW RX m₀' e₀' mM β cc cE γ :=
  { h with
    le_m := hm.trans h.le_m
    le_e := he.trans h.le_e }

variable {P Q : TwoRunWalkSetting N → (C δ γ : ℝ) → Prop}

/-- **Two uniform statements about two runs have common numbers** (Supplement
`prop:two-run-families`), if both pass to larger constants and smaller rates. -/
theorem UniformlyOnTwoRuns.and
    (hP : ∀ {W C C' δ δ' γ}, 0 < C → C ≤ C' → 0 < δ' → δ' ≤ δ → P W C δ γ → P W C' δ' γ)
    (hQ : ∀ {W C C' δ δ' γ}, 0 < C → C ≤ C' → 0 < δ' → δ' ≤ δ → Q W C δ γ → Q W C' δ' γ)
    (h : UniformlyOnTwoRuns G L RW RX β P) (h' : UniformlyOnTwoRuns G L RW RX β Q) :
    UniformlyOnTwoRuns G L RW RX β fun W C δ γ ↦ P W C δ γ ∧ Q W C δ γ := by
  obtain ⟨m₀, e₀, mw, c, δ, hc, hδ, h⟩ := h
  obtain ⟨m₀', e₀', mw', c', δ', hc', hδ', h'⟩ := h'
  have hδδ' := lt_min hδ hδ'
  refine ⟨max m₀ m₀', max e₀ e₀', max mw mw', min c c', min δ δ', lt_min hc hc', hδδ',
    fun mM hmM ↦ ?_⟩
  obtain ⟨C, hC, γ₀, hγ₀, h⟩ := h mM ((le_max_left _ _).trans hmM)
  obtain ⟨C', hC', γ₀', hγ₀', h'⟩ := h' mM ((le_max_right _ _).trans hmM)
  refine ⟨max C C', lt_max_of_lt_left hC, min γ₀ γ₀', lt_min hγ₀ hγ₀', ?_⟩
  intro cc cE γ hcc hccc hcE hcEc hγ hγγ W hW
  obtain ⟨hcE₁, hcE₂⟩ := le_min_iff.1 hcEc
  constructor
  · refine hP hC (le_max_left _ _) hδδ' (min_le_left _ _) ?_
    exact h cc cE γ hcc (hccc.trans (min_le_left _ _)) hcE
      (le_min (hcE₁.trans (min_le_left _ _)) hcE₂) hγ (hγγ.trans (min_le_left _ _)) W
      (hW.anti (le_max_left _ _) (le_max_left _ _))
  · refine hQ hC' (le_max_right _ _) hδδ' (min_le_right _ _) ?_
    exact h' cc cE γ hcc (hccc.trans (min_le_right _ _)) hcE
      (le_min (hcE₁.trans (min_le_right _ _)) hcE₂) hγ (hγγ.trans (min_le_right _ _)) W
      (hW.anti (le_max_right _ _) (le_max_right _ _))

/-- A uniform statement about two runs (Supplement `prop:two-run-families`) passes to a
consequence. -/
theorem UniformlyOnTwoRuns.mono (h : UniformlyOnTwoRuns G L RW RX β P)
    (hPQ : ∀ {W C δ γ}, 0 < C → 0 < δ → P W C δ γ → Q W C δ γ) :
    UniformlyOnTwoRuns G L RW RX β Q := by
  obtain ⟨m₀, e₀, mw, c, δ, hc, hδ, h⟩ := h
  refine ⟨m₀, e₀, mw, c, δ, hc, hδ, fun mM hmM ↦ ?_⟩
  obtain ⟨C, hC, γ₀, hγ₀, h⟩ := h mM hmM
  exact ⟨C, hC, γ₀, hγ₀, fun cc cE γ h₁ h₂ h₃ h₄ h₅ h₆ W hW ↦
    hPQ hC hδ (h cc cE γ h₁ h₂ h₃ h₄ h₅ h₆ W hW)⟩

end Uniform

end CoreLean.WilsonLoop
