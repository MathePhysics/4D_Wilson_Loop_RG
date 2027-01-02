module

public import CoreLean.WalkSer
public import CoreLean.WilsonLoop.Core.TwoRunCloseProducts

/-!
# The Neumann series of close families of two runs

If the families of `𝓡` of two runs are close and small, so are the families of the products along
chains, `𝓡_{ι₁}⋯𝓡_{ιₘ}` with `m ≥ 1` and consecutive walks linked, which expand `(1 - 𝓡)⁻¹ - 1`.

## Main definitions

* `serIdxEquiv`: the chains of linked walks of the two runs correspond.

## Main statements

* `HasWalkBounds.prodK`, `HasWalkBounds.serK`: the bounds of the products and of the series of one
  run.
* `AreCloseFamiliesAt.serK`, `exists_close_serK`: the series of close families are close
  (Supplement `lem:two-run-calculus`(ii)).
* `AreCloseFamiliesAt.sum_prodK_serK`: the same for `K₀ ⊕ K₀𝓡_{ι₁}⋯𝓡_{ιₘ}`.

## Implementation notes

* With `D_ι = ΠK^B_ι - K^A_ιΠ`, the defect of a chain `ι :: l` is `D_ι K^B_l + K^A_ι D_l`.  By
  induction it has the bound `ε m c^{m-1} Π_i n_i` with `n = b + b' + d`, the sum of the numbers of
  run A, of run B and of the defect.  As `m ≤ 2^m`, the numbers `c^{m-1} Π_i 2n_i` serve, and the
  count of the chains of one run (`WalkFamilies.chains_majorant`) applies to them.  So the factor
  `m` of Supplement `prop:two-run-families` costs the constant `12` and no rate.
* No rate is lost in the induction: the factor in front has the rate `δ`, the tail has the rate
  `δ' ≤ 3δ/4`, and so has the product (`sum_exp_dist_mul_le`).
* Of the block norms and the restrictions only `ObjKind.HasSeminormBlocks`, or the nonnegativity,
  and `ObjKind.RestCompat` are used, which all kinds of objects of the walks have.

## References

* Supplement `def:two-run-families`, `lem:two-run-calculus`, `prop:two-run-families`.
* Core `def:walk-expansion`, `lem:walk-expansion-product`.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SeqDom SequenceAverages SequenceIndex WalkBridge WalkLocal WalkFamilies

variable {N : ℕ}

/-! ### Products and series in one run -/

section OneRun

variable {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R} {ΩD : Set (Tor (ellT S.L S.mT))}
  {hD : GridDirichlet S hM hR ΩD} {RW : ℕ} {E₁ E₂ E₃ : Type*} [NormedAddCommGroup E₁]
  [NormedSpace ℂ E₁] [NormedAddCommGroup E₂] [NormedSpace ℂ E₂] [NormedAddCommGroup E₃]
  [NormedSpace ℂ E₃] {κ₁ : ObjKind (N := N) (S := S) E₁} {κ₂ : ObjKind (N := N) (S := S) E₂}
  {κ₃ : ObjKind (N := N) (S := S) E₃} {X : Set (Site (SequenceAverages.N0 S))} {I J : Type}
  {ω : I → RWalk hD RW} {ω' : J → RWalk hD RW} {K : I → Quad S N → E₂ →L[ℂ] E₃}
  {K' : J → Quad S N → E₁ →L[ℂ] E₂} {Φ : Quad S N} {p p' : ℤ} {B B' δ δ' δ'' : ℝ} {b : I → ℝ}
  {b' : J → ℝ}

/-- The bounds of a family (Core `def:walk-expansion`) are monotone in the constant and in the
rate. -/
theorem HasWalkBounds.mono (hκ₂ : ∀ U f y, 0 ≤ κ₂.blk U f y)
    (h : HasWalkBounds κ₂ κ₃ X ω K Φ p B δ b) (hB : B ≤ B') (hδ : δ' ≤ δ) :
    HasWalkBounds κ₂ κ₃ X ω K Φ p B' δ' b :=
  { h with
    majorant := fun q r s hs ↦ (h.majorant q r s hs).trans hB
    bound := fun ι hX f y hy ↦ (h.bound ι hX f y hy).trans (mul_le_mul_of_nonneg_left
      (RWalk.kernelSum_mono _ (hκ₂ _ _) hδ le_rfl _)
      (mul_nonneg (h.nonneg ι) (zpow_pos (vectorBlockSpacing_pos S y.1) p).le)) }

/-- The negatives of the terms (Core `def:walk-expansion`) have the same bounds. -/
theorem HasWalkBounds.neg (hκ₃ : κ₃.HasSeminormBlocks)
    (h : HasWalkBounds κ₂ κ₃ X ω K Φ p B δ b) :
    HasWalkBounds κ₂ κ₃ X ω (fun i Ψ ↦ -K i Ψ) Φ p B δ b :=
  { h with
    reads_last := fun ι hX f ↦ congrArg Neg.neg (h.reads_last ι hX f)
    vanishes_first := fun ι hX f y hy ↦ (hκ₃.blk_neg _ _ _).trans (h.vanishes_first ι hX f y hy)
    bound := fun ι hX f y hy ↦ (hκ₃.blk_neg _ _ _).trans_le (h.bound ι hX f y hy) }

/-- **A factor after an object bounded by a walk** (Core `lem:walk-expansion-product`(i)): the
bound of `K_ιg` for an object `g` with the bound of a walk linked to that of the factor. -/
theorem HasWalkBounds.blk_comp_le (hδ : 0 < δ) (hδ₀ : 0 ≤ δ'') (hδ₁ : δ'' ≤ δ')
    (hδ₂ : δ'' ≤ 3 / 4 * δ) (hr : S.toContSeq.r1 (1 / 4) δ ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (h : HasWalkBounds κ₂ κ₃ X ω K Φ p B δ b) {ι : I} (hX : (ω ι).X ⊆ X) {ω₀ : RWalk hD RW}
    (hl : (ω ι).Linked ω₀) {g : E₂} {k : ℕ} {u : Bp S → ℝ} (hu : ∀ y, 0 ≤ u y) {β : ℝ}
    (hβ : 0 ≤ β) (hv : ∀ m, κ₂.blk Φ.U g m ≤ β * ω₀.kernelSum δ' k u m.1) (y : Bp S) :
    κ₃.blk Φ.U (K ι Φ g) y ≤ b ι * vectorBlockSpacing S y.1 ^ p *
      (S.toContSeq.c1 (1 / 4) δ * β * (RWalk.compose hl).kernelSum δ'' k u y.1) := by
  have hc : 0 ≤ b ι * vectorBlockSpacing S y.1 ^ p :=
    mul_nonneg (h.nonneg ι) (zpow_pos (vectorBlockSpacing_pos S y.1) p).le
  by_cases hy : y.1 ∈ enl (ω ι).first.1 ((ω ι).first.2 + 4)
  · exact (h.bound ι hX g y hy).trans (mul_le_mul_of_nonneg_left
      (sum_exp_dist_mul_le_kernelSum hδ hδ₀ hδ₁ hδ₂ hr hl hu hβ (fun m _ ↦ hv m) y) hc)
  · rw [h.vanishes_first ι hX g y hy]
    exact mul_nonneg hc (mul_nonneg (mul_nonneg (c1_nonneg _ _) hβ)
      (RWalk.kernelSum_nonneg _ _ _ hu _))

/-- **The products of two families** (Core `lem:walk-expansion-product`(i)) in the terms of their
bounds at one quadruple, where all spacings are equal to `a`. -/
theorem HasWalkBounds.prodK (hsep : 27 * ((20 + 2 * RW) * S.L) ≤ S.R) (hδ : 0 < δ) (hδ₀ : 0 ≤ δ'')
    (hδ₁ : δ'' ≤ δ') (hδ₂ : δ'' ≤ 3 / 4 * δ)
    (hr : S.toContSeq.r1 (1 / 4) δ ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ)) {a : ℝ} (ha₀ : 0 < a)
    (ha : ∀ x, vectorBlockSpacing S x = a) (hB : 0 ≤ B) (hB' : 0 ≤ B')
    (hκ₁ : ∀ U f y, 0 ≤ κ₁.blk U f y) (h : HasWalkBounds κ₂ κ₃ X ω K Φ p B δ b)
    (h' : HasWalkBounds κ₁ κ₂ X ω' K' Φ p' B' δ' b') :
    HasWalkBounds κ₁ κ₃ X (prodW ω ω') (WalkFamilies.prodK K K') Φ (p + p')
      (walkProductConst S.L RW δ * (B * B')) δ''
      (fun x ↦ S.toContSeq.c1 (1 / 4) δ * (b x.1.1 * b' x.1.2)) := by
  have hc : 0 ≤ S.toContSeq.c1 (1 / 4) δ := c1_nonneg _ _
  have hX {x : ProdIdx ω ω'} (hx : (prodW ω ω' x).X ⊆ X) : (ω x.1.1).X ⊆ X ∧ (ω' x.1.2).X ⊆ X := by
    rwa [prodW_X, Set.union_subset_iff] at hx
  refine ⟨fun x ↦ mul_nonneg hc (mul_nonneg (h.nonneg _) (h'.nonneg _)), ?_, ?_, ?_, ?_⟩
  · have hm := HasFibreMajorant.linkedPair (f := fun x : ProdIdx ω ω' ↦ x.1)
      (countN2_nonneg S.L RW) Subtype.val_injective
      (fun ι ↦ ⟨linkKeys (ω ι), card_linkKeys_le hsep _, fun x hx ↦ by
        subst hx; exact key_mem_linkKeys x.2⟩)
      ((hasFibreMajorant_key_iff h.nonneg hB).2 h.majorant)
      ((hasFibreMajorant_key_iff h'.nonneg hB').2 h'.majorant)
    intro q r s hs
    rw [← Finset.mul_sum, ← c1_mul_countN2, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hc
    refine (hasFibreMajorant_key_iff (ω := prodW ω ω') hm.nonneg hm.bound_nonneg).1 ?_ q r s hs
    simpa only [RWalk.key, prodW, RWalk.compose_first] using hm
  · intro x hx f
    rw [RWalk.compose_last]
    exact congrArg (K x.1.1 Φ) (h'.reads_last _ (hX hx).2 f)
  · intro x hx f y hy
    rw [RWalk.compose_first] at hy
    exact h.vanishes_first _ (hX hx).1 _ y hy
  · intro x hx f y _
    refine (h.blk_comp_le hδ hδ₀ hδ₁ hδ₂ hr (hX hx).1 x.2 (hκ₁ Φ.U f)
      (mul_nonneg (h'.nonneg _) (zpow_pos ha₀ p').le)
      (fun m ↦ ha m.1 ▸ h'.blk_le hκ₁ (hX hx).2 f m) y).trans_eq ?_
    rw [ha, zpow_add₀ ha₀.ne']
    ring

/-! ### Chains -/

private theorem prod_map_nonneg {n : I → ℝ} (hn : ∀ i, 0 ≤ n i) (l : List I) :
    0 ≤ (l.map n).prod :=
  List.prod_nonneg fun _ hx ↦ by
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hx
    exact hn i

/-- The first walk of a chain is linked to the walk of the rest (Core
`lem:walk-expansion-product`(ii)). -/
theorem linked_chainRW {ι ι' : I} {l : List I}
    (hch : (ι :: ι' :: l).IsChain fun a b ↦ (ω a).Linked (ω b)) :
    (ω ι).Linked (chainRW ω (ι' :: l) (List.cons_ne_nil _ _) hch.tail) :=
  (linked_chainRW_iff _ _ _ _).2 (List.isChain_cons_cons.1 hch).1

/-- A chain of at least two walks is its first walk composed with the rest (Core
`lem:walk-expansion-product`(ii)). -/
theorem chainRW_cons {ι ι' : I} {l : List I}
    (hch : (ι :: ι' :: l).IsChain fun a b ↦ (ω a).Linked (ω b)) :
    chainRW ω (ι :: ι' :: l) (List.cons_ne_nil _ _) hch = RWalk.compose (linked_chainRW hch) :=
  RWalk.ext_cubes rfl

theorem chainRW_singleton {ι : I} (hch : [ι].IsChain fun a b ↦ (ω a).Linked (ω b)) :
    chainRW ω [ι] (List.cons_ne_nil _ _) hch = ω ι :=
  RWalk.ext_cubes (List.append_nil _)

theorem X_subset_of_chainRW_subset {l : List I} {hne : l ≠ []}
    {hch : l.IsChain fun a b ↦ (ω a).Linked (ω b)} (h : (chainRW ω l hne hch).X ⊆ X) :
    ∀ ι ∈ l, (ω ι).X ⊆ X := by
  rw [chainRW_X] at h
  exact fun ι hι x hx ↦ h (Set.mem_iUnion₂.2 ⟨ι, hι, hx⟩)

/-- **(W3) for the numbers of the chains** (Core `lem:walk-expansion-product`(ii)): numbers with
the bound `θ` for every first cube have the bound `2θ` along the chains, if `c₁(¼, δ)N''θ ≤ ½`.
This is `WalkFamilies.chains_majorant` for a family whose terms vanish. -/
theorem sum_chain_prod_le (hsep : 27 * ((20 + 2 * RW) * S.L) ≤ S.R) {θ : ℝ} {n : I → ℝ}
    (hn : ∀ ι, 0 ≤ n ι) (hθ : ∀ (q : Cube S hM hR) (r : ℕ) (s : Finset I),
      (∀ ι ∈ s, (ω ι).first = (q, r)) → ∑ ι ∈ s, n ι ≤ θ)
    (hsmall : walkProductConst S.L RW δ * θ ≤ 1 / 2) (q : Cube S hM hR) (r : ℕ)
    (s : Finset (SerIdx ω)) (hs : ∀ j ∈ s, (serW ω j).first = (q, r)) :
    ∑ j ∈ s, S.toContSeq.c1 (1 / 4) δ ^ (j.1.length - 1) * (j.1.map n).prod ≤ 2 * θ := by
  let κ : ObjKind (N := 0) (S := S) ℂ := ⟨fun _ _ _ ↦ 0, fun _ f ↦ f, fun _ f ↦ f⟩
  let G : GaugeGroup 0 := ⟨⊥, fun U hU ↦ Subgroup.mem_bot.1 hU ▸ one_mem _⟩
  have h : IsWalkFamily G κ κ (fun _ _ ↦ Set.univ) θ 0 δ ω n fun _ _ ↦ 0 :=
    ⟨hn, fun _ _ _ _ ↦ rfl, fun _ _ _ _ _ _ ↦ rfl, fun _ _ _ _ _ _ ↦ by simp [κ],
      fun _ _ _ _ ↦ rfl, fun _ _ _ _ _ _ _ _ _ ↦ analyticAt_const,
      fun _ _ _ _ _ _ _ ↦ rfl, hθ⟩
  exact chains_majorant h hsep (c1_nonneg _ _) hsmall q r s hs

section Series

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {κ : ObjKind (N := N) (S := S) E}
  {R : I → Quad S N → E →L[ℂ] E} {θ : ℝ}

/-- **(W1) along a chain** (Core `lem:walk-expansion-product`(ii)): the bound of
`𝓡_{ι₁}⋯𝓡_{ιₘ}f` with the number `c^{m-1} b_{ι₁}⋯b_{ιₘ}`, `c = c₁(¼, δ)`, and any rate
`δ' ≤ 3δ/4`. -/
theorem HasWalkBounds.blk_chainProd_le (hδ : 0 < δ) (hδ₀ : 0 ≤ δ') (hδ₁ : δ' ≤ 3 / 4 * δ)
    (hr : S.toContSeq.r1 (1 / 4) δ ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (hκ : ∀ U f y, 0 ≤ κ.blk U f y) (h : HasWalkBounds κ κ X ω R Φ 0 θ δ b) (f : E) :
    ∀ (l : List I) (ι : I) (hch : (ι :: l).IsChain fun a b ↦ (ω a).Linked (ω b)),
      (∀ i ∈ ι :: l, (ω i).X ⊆ X) → ∀ y : Bp S,
      κ.blk Φ.U (chainProd R (ι :: l) Φ f) y ≤
        S.toContSeq.c1 (1 / 4) δ ^ l.length * ((ι :: l).map b).prod *
          (chainRW ω (ι :: l) (List.cons_ne_nil _ _) hch).kernelSum δ' 4 (κ.blk Φ.U f) y.1
  | [], ι, hch, hX, y => by
    have h₁ := h.blk_le hκ (hX ι List.mem_cons_self) f y
    rw [zpow_zero, mul_one] at h₁
    rw [chainRW_singleton]
    simpa [chainProd] using h₁.trans (mul_le_mul_of_nonneg_left
      (RWalk.kernelSum_mono _ (hκ Φ.U f) (by linarith) le_rfl _) (h.nonneg ι))
  | ι' :: l, ι, hch, hX, y => by
    have hX' : ∀ i ∈ ι' :: l, (ω i).X ⊆ X := fun i hi ↦ hX i (List.mem_cons_of_mem _ hi)
    have ih := HasWalkBounds.blk_chainProd_le hδ hδ₀ hδ₁ hr hκ h f l ι' hch.tail hX'
    have hβ : 0 ≤ S.toContSeq.c1 (1 / 4) δ ^ l.length * ((ι' :: l).map b).prod :=
      mul_nonneg (pow_nonneg (c1_nonneg _ _) _) (prod_map_nonneg h.nonneg _)
    refine (h.blk_comp_le hδ hδ₀ le_rfl hδ₁ hr (hX ι List.mem_cons_self) (linked_chainRW hch)
      (hκ Φ.U f) hβ ih y).trans_eq ?_
    rw [chainRW_cons, zpow_zero, List.length_cons, pow_succ, List.map_cons (l := ι' :: l),
      List.prod_cons]
    ring

/-- **The input of a chain is read on its last cube** (Core `lem:walk-expansion-product`(ii)). -/
theorem HasWalkBounds.chainProd_eq_rest (h : HasWalkBounds κ κ X ω R Φ p θ δ b) :
    ∀ {l : List I} (hne : l ≠ []), (∀ i ∈ l, (ω i).X ⊆ X) → ∀ f,
      chainProd R l Φ f = chainProd R l Φ
        (κ.rest (enl (ω (l.getLast hne)).last.1 ((ω (l.getLast hne)).last.2 + 4)) f)
  | [ι], _, hX, f => h.reads_last ι (hX ι List.mem_cons_self) f
  | ι :: ι' :: l, _, hX, f =>
    congrArg (R ι Φ) (h.chainProd_eq_rest (List.cons_ne_nil ι' l)
      (fun i hi ↦ hX i (List.mem_cons_of_mem _ hi)) f)

/-- **The series of a family** (Core `lem:walk-expansion-product`(ii)) in the terms of its bounds at
one quadruple: if `c₁(¼, δ)N''θ ≤ ½`, the products along the chains have the constant `2θ` and any
rate `δ' ≤ 3δ/4`. -/
theorem HasWalkBounds.serK (hsep : 27 * ((20 + 2 * RW) * S.L) ≤ S.R) (hδ : 0 < δ) (hδ₀ : 0 ≤ δ')
    (hδ₁ : δ' ≤ 3 / 4 * δ) (hr : S.toContSeq.r1 (1 / 4) δ ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (hκ : ∀ U f y, 0 ≤ κ.blk U f y) (hθ : walkProductConst S.L RW δ * θ ≤ 1 / 2)
    (h : HasWalkBounds κ κ X ω R Φ 0 θ δ b) :
    HasWalkBounds κ κ X (serW ω) (WalkFamilies.serK R) Φ 0 (2 * θ) δ'
      (fun j ↦ S.toContSeq.c1 (1 / 4) δ ^ (j.1.length - 1) * (j.1.map b).prod) := by
  refine ⟨fun j ↦ mul_nonneg (pow_nonneg (c1_nonneg _ _) _)
    (prod_map_nonneg h.nonneg _), sum_chain_prod_le hsep h.nonneg h.majorant hθ,
    fun j hj f ↦ ?_, ?_, ?_⟩
  · obtain ⟨l, hne, hch⟩ := j
    have hX := X_subset_of_chainRW_subset hj
    rw [chainRW_last]
    exact h.chainProd_eq_rest hne hX f
  · rintro ⟨_ | ⟨ι, l⟩, hne, hch⟩ hj f y hy
    · exact absurd rfl hne
    · rw [serW, chainRW_first] at hy
      exact h.vanishes_first ι (X_subset_of_chainRW_subset hj ι List.mem_cons_self) _ y hy
  · rintro ⟨_ | ⟨ι, l⟩, hne, hch⟩ hj f y -
    · exact absurd rfl hne
    · rw [zpow_zero, mul_one]
      exact h.blk_chainProd_le hδ hδ₀ hδ₁ hr hκ f l ι hch (X_subset_of_chainRW_subset hj) y

end Series

end OneRun

/-! ### Products and series of close families -/

section TwoRuns

variable {A : SeqDom} {sh : A.IsLocalShift} {n : ℕ} {hM : 12 ≤ A.L ^ A.mM} {hR : 12 * A.L ≤ A.R}
  {ΩD : Set (Tor (ellT A.L A.mT))} {hD : GridDirichlet A hM hR ΩD}
  {hD' : GridDirichlet sh.fine hM hR ΩD} {RW : ℕ} {Y : Set (Tor (ellT A.L A.mT))} {Φ : Quad A N}
  {Φ' : Quad sh.fine N}

section Products

variable {E₁ E₂ E₃ F₁ F₂ F₃ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℂ E₁]
  [NormedAddCommGroup E₂] [NormedSpace ℂ E₂] [NormedAddCommGroup E₃] [NormedSpace ℂ E₃]
  [NormedAddCommGroup F₁] [NormedSpace ℂ F₁] [NormedAddCommGroup F₂] [NormedSpace ℂ F₂]
  [NormedAddCommGroup F₃] [NormedSpace ℂ F₃] {κ₁ : ObjKind (N := N) (S := sh.fine) F₁}
  {κ₂ : ObjKind (N := N) (S := sh.fine) F₂} {κ₂' : ObjKind (N := N) (S := A) E₂}
  {κ₃ : ObjKind (N := N) (S := A) E₃} {π₁ : F₁ → E₁} {π₂ : F₂ → E₂} {π₃ : F₃ → E₃}
  {I₁ I₂ J₁ J₂ : Type} {ω₁ : I₁ → RWalk hD RW} {ω₂ : I₂ → RWalk hD RW}
  {ω₁' : J₁ → RWalk hD' RW} {ω₂' : J₂ → RWalk hD' RW} {K₁ : I₁ → Quad A N → E₂ →L[ℂ] E₃}
  {K₂ : I₂ → Quad A N → E₁ →L[ℂ] E₂} {K₁' : J₁ → Quad sh.fine N → F₂ →L[ℂ] F₃}
  {K₂' : J₂ → Quad sh.fine N → F₁ →L[ℂ] F₂} {b₁ : I₁ → ℝ} {b₂ : J₂ → ℝ} {p p₁ p₂ : ℤ}
  {B B₁ B₂ ε ε₁ ε₂ δ δ' δ'' : ℝ}

/-- **The products of close families are close** (Supplement `lem:two-run-calculus`(i) for two
factors, on the torus), for factors with the rates `δ`, `δ'`, and any rate `δ'' ≤ δ'` with
`δ'' ≤ 3δ/4`.  Of the one-run bounds it uses those of run A for the outer factor and those of
run B for the inner one.  `exists_close_prodK` is the case `δ' = δ`, `δ'' = δ/2`. -/
theorem AreCloseFamiliesAt.prodK (hn : sh.IsTorusStep n)
    (hsep : 27 * ((20 + 2 * RW) * A.L) ≤ A.R) (hδ : 0 < δ) (hδ₀ : 0 ≤ δ'') (hδ₁ : δ'' ≤ δ')
    (hδ₂ : δ'' ≤ 3 / 4 * δ) (hr : A.toContSeq.r1 (1 / 4) δ ≤ ((A.R * A.L ^ A.mM : ℕ) : ℝ))
    (hB₁ : 0 ≤ B₁) (hB₂ : 0 ≤ B₂) (hε₁ : 0 ≤ ε₁) (hε₂ : 0 ≤ ε₂)
    (hκ₁ : ∀ U f y, 0 ≤ κ₁.blk U f y) (hrest : κ₁.RestCompat)
    (hκ₂' : ∀ U f y, 0 ≤ κ₂'.blk U f y) (hκ₃ : κ₃.HasSeminormBlocks)
    (hK₁ : HasWalkBounds κ₂' κ₃ (A.ef ⁻¹' Y) ω₁ K₁ Φ p₁ B₁ δ b₁)
    (hK₂' : HasWalkBounds κ₁ κ₂ (sh.fine.ef ⁻¹' Y) ω₂' K₂' Φ' p₂ B₂ δ' b₂)
    (h₁ : AreCloseFamiliesAt sh κ₂ κ₃ π₂ π₃ Y ω₁ K₁ ω₁' K₁' Φ Φ' p₁ B₁ ε₁ δ)
    (h₂ : AreCloseFamiliesAt sh κ₁ κ₂' π₁ π₂ Y ω₂ K₂ ω₂' K₂' Φ Φ' p₂ B₂ ε₂ δ') :
    AreCloseFamiliesAt sh κ₁ κ₃ π₁ π₃ Y (prodW ω₁ ω₂) (WalkFamilies.prodK K₁ K₂) (prodW ω₁' ω₂')
      (WalkFamilies.prodK K₁' K₂') Φ Φ' (p₁ + p₂) (walkProductConst A.L RW δ * (B₁ * B₂))
      (ε₁ + ε₂) δ'' := by
  obtain ⟨e₁, d₁, h₁⟩ := h₁
  obtain ⟨e₂, d₂, h₂⟩ := h₂
  have h := HasDefectBounds.prodK hn.E_eq hsep hδ hδ₀ hδ₁ hδ₂ hr hn.vectorBlockSpacing_eq
    hn.vectorBlockSpacing_fine_eq (SeqDom.sp_pos A.Lpos n) hB₁ hB₂ hε₁ hε₂ hκ₁ hrest hκ₂' hκ₃
    hK₁ hK₂' h₁ h₂
  refine ⟨_, _, { h with majorant := fun q r s hs ↦ (h.majorant q r s hs).trans_eq ?_ }⟩
  exact (mul_assoc _ _ _).symm

/-- Closeness (Supplement `def:two-run-families`) does not depend on the names of the indices. -/
theorem AreCloseFamiliesAt.reindex
    (h : AreCloseFamiliesAt sh κ₂ κ₃ π₂ π₃ Y ω₁ K₁ ω₁' K₁' Φ Φ' p B ε δ) (e : I₂ ≃ I₁)
    (e' : J₂ ≃ J₁) (hω : ∀ i, ω₂ i = ω₁ (e i)) (hω' : ∀ i, ω₂' i = ω₁' (e' i))
    {K : I₂ → Quad A N → E₂ →L[ℂ] E₃} {K' : J₂ → Quad sh.fine N → F₂ →L[ℂ] F₃}
    (hK : ∀ i, K i = K₁ (e i)) (hK' : ∀ i, K' i = K₁' (e' i)) :
    AreCloseFamiliesAt sh κ₂ κ₃ π₂ π₃ Y ω₂ K ω₂' K' Φ Φ' p B ε δ := by
  obtain ⟨e₁, b, h⟩ := h
  obtain rfl := funext hω
  obtain rfl := funext hω'
  obtain rfl := funext hK
  obtain rfl := funext hK'
  have he (i : I₂) : e' ((e.trans (e₁.trans e'.symm)) i) = e₁ (e i) := by simp
  refine ⟨e.trans (e₁.trans e'.symm), b ∘ e, fun i ↦ ?_, fun i ↦ h.nonneg _, fun q r s hs ↦ ?_,
    fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_⟩
  · rw [he]; exact h.walk (e i)
  · refine (Finset.sum_map s e.toEmbedding b).symm.trans_le (h.majorant q r _ fun j hj ↦ ?_)
    obtain ⟨i, hi, rfl⟩ := Finset.mem_map.1 hj
    exact hs i hi
  · rw [he]; exact h.reads_last (e i)
  · rw [he]; exact h.vanishes_first (e i)
  · rw [he]; exact h.bound (e i)

end Products

section Series

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F]
  [NormedSpace ℂ F] {κ : ObjKind (N := N) (S := A) E} {κ' : ObjKind (N := N) (S := sh.fine) F}
  {π : F → E} {I J : Type} {ω : I → RWalk hD RW} {ω' : J → RWalk hD' RW}
  {K : I → Quad A N → E →L[ℂ] E} {K' : J → Quad sh.fine N → F →L[ℂ] F} {b : I → ℝ} {b' : J → ℝ}
  {θ ε δ δ' : ℝ} {e : I ≃ J} {d : I → ℝ}

/-- The walks of corresponding chains are the same (Supplement `sec:two-run-families`). -/
theorem IsSameWalk.chainRW (he : ∀ ι, IsSameWalk sh (ω ι) (ω' (e ι))) {l : List I} {hne hch}
    {hne' hch'} :
    IsSameWalk sh (WalkFamilies.chainRW ω l hne hch)
      (WalkFamilies.chainRW ω' (l.map e) hne' hch') := by
  have key (l : List I) : List.Forall₂ (fun c c' ↦ IsSameCube sh c.1 c'.1 ∧ c'.2 = c.2)
      (l.map fun ι ↦ (ω ι).cubes).flatten ((l.map e).map fun ι ↦ (ω' ι).cubes).flatten := by
    induction l with
    | nil => exact .nil
    | cons ι l ih => exact List.rel_append (he ι) ih
  exact key l

/-- The chains of the two runs correspond (Supplement `sec:two-run-families`). -/
def serIdxEquiv (hE : sh.E = Set.univ) (he : ∀ ι, IsSameWalk sh (ω ι) (ω' (e ι))) :
    SerIdx ω ≃ SerIdx ω' :=
  (Equiv.listEquivOfEquiv e).subtypeEquiv fun l ↦ and_congr (by simp [Equiv.listEquivOfEquiv]) (by
    simp only [Equiv.listEquivOfEquiv, Equiv.coe_fn_mk, List.isChain_map,
      IsSameWalk.linked_iff hE (he _) (he _)])

/-- The defect of a chain (Supplement `lem:two-run-calculus`(i)): that of the first factor, and
that of the tail. -/
theorem chainProd_defect_cons (ι : I) (l : List I) (f : F) :
    π (chainProd K' ((ι :: l).map e) Φ' f) - chainProd K (ι :: l) Φ (π f) =
      (π (K' (e ι) Φ' (chainProd K' (l.map e) Φ' f)) -
        K ι Φ (π (chainProd K' (l.map e) Φ' f))) +
      K ι Φ (π (chainProd K' (l.map e) Φ' f) - chainProd K l Φ (π f)) := by
  rw [map_sub, sub_add_sub_cancel]
  rfl

/-- **The bound of the defect of a chain** (Supplement `lem:two-run-calculus`(ii)): `m` terms with
one defect each, with the numbers `n = b + b' + d` of run A, run B and the defect, and no loss of
the rate after the first step. -/
theorem HasDefectBounds.blk_chainProd_le (hE : sh.E = Set.univ) (hδ : 0 < δ) (hδ₀ : 0 ≤ δ')
    (hδ₁ : δ' ≤ 3 / 4 * δ)
    (hr : A.toContSeq.r1 (1 / 4) δ ≤ ((A.R * A.L ^ A.mM : ℕ) : ℝ)) (hε : 0 ≤ ε)
    (hκ' : ∀ U f y, 0 ≤ κ'.blk U f y) (hκ : κ.HasSeminormBlocks)
    (hK : HasWalkBounds κ κ (A.ef ⁻¹' Y) ω K Φ 0 θ δ b)
    (hK' : HasWalkBounds κ' κ' (sh.fine.ef ⁻¹' Y) ω' K' Φ' 0 θ δ b')
    (h : HasDefectBounds sh κ' κ π π Y ω K ω' K' Φ Φ' 0 θ ε δ e d) (f : F) :
    ∀ (l : List I) (ι : I) (hch : ((ι :: l).map e).IsChain fun a b ↦ (ω' a).Linked (ω' b)),
      (∀ j ∈ (ι :: l).map e, (ω' j).X ⊆ sh.fine.ef ⁻¹' Y) →
      ∀ (y : Bp A) (z : Bp sh.fine), sh.fine.ef z.1 = A.ef y.1 →
      κ.blk Φ.U (π (chainProd K' ((ι :: l).map e) Φ' f) - chainProd K (ι :: l) Φ (π f)) y ≤
        ε * ((l.length + 1) * (A.toContSeq.c1 (1 / 4) δ ^ l.length *
          ((ι :: l).map fun i ↦ b i + b' (e i) + d i).prod)) *
          (WalkFamilies.chainRW ω' ((ι :: l).map e) (List.cons_ne_nil _ _) hch).kernelSum δ' 5
            (κ'.blk Φ'.U f) z.1
  | [], ι, hch, hX, y, z, hz => by
    have h₁ := h.blk_le hε hκ' (hX (e ι) List.mem_cons_self) f hz
    rw [zpow_zero, mul_one] at h₁
    have h₂ := RWalk.kernelSum_mono (ω' (e ι)) (hκ' Φ'.U f) (show δ' ≤ δ by linarith)
      (le_refl 5) z.1
    have hd : d ι ≤ b ι + b' (e ι) + d ι := by linarith [hK.nonneg ι, hK'.nonneg (e ι)]
    have h₃ := h₁.trans (mul_le_mul (mul_le_mul_of_nonneg_left hd hε) h₂
      (RWalk.kernelSum_nonneg _ _ _ (hκ' _ _) _)
      (mul_nonneg hε ((h.nonneg ι).trans hd)))
    have hw : WalkFamilies.chainRW ω' ([ι].map e) (List.cons_ne_nil _ _) hch = ω' (e ι) :=
      chainRW_singleton hch
    rw [hw]
    simpa [chainProd] using h₃
  | ι' :: l, ι, hch, hX, y, z, hz => by
    have hX' : ∀ j ∈ (ι' :: l).map e, (ω' j).X ⊆ sh.fine.ef ⁻¹' Y :=
      fun j hj ↦ hX j (List.mem_cons_of_mem _ hj)
    have hXι := hX (e ι) List.mem_cons_self
    have hu := hκ' Φ'.U f
    have hc : 0 ≤ A.toContSeq.c1 (1 / 4) δ := c1_nonneg _ _
    have hn (i : I) : 0 ≤ b i + b' (e i) + d i :=
      add_nonneg (add_nonneg (hK.nonneg i) (hK'.nonneg _)) (h.nonneg i)
    have hl := linked_chainRW (ω := ω') hch
    -- the tail of run B
    have hB := HasWalkBounds.blk_chainProd_le (ω := ω') hδ hδ₀ hδ₁ hr hκ' hK' f (l.map e) (e ι')
      hch.tail hX'
    -- the defect of the tail
    have ih := HasDefectBounds.blk_chainProd_le hE hδ hδ₀ hδ₁ hr hε hκ' hκ hK hK' h f l ι' hch.tail
      hX'
    set c := A.toContSeq.c1 (1 / 4) δ with hcdef
    set P := c ^ l.length * ((ι' :: l).map fun i ↦ b i + b' (e i) + d i).prod with hP
    have hP₀ : 0 ≤ P := mul_nonneg (pow_nonneg hc _) (prod_map_nonneg hn _)
    have hBP : c ^ (l.map e).length * ((e ι' :: l.map e).map b').prod ≤ P := by
      rw [List.length_map, hP, ← List.map_cons, List.map_map]
      refine mul_le_mul_of_nonneg_left (List.prod_map_le_prod_map₀ _ _
        (fun i _ ↦ hK'.nonneg _) fun i _ ↦ ?_) (pow_nonneg hc _)
      simp only [Function.comp_apply]
      linarith [hK.nonneg i, h.nonneg i]
    have ho := h.blk_comp_le hδ hδ₀ le_rfl hδ₁ hr hε hl hXι hu hP₀ (fun m ↦
      (hB m).trans (mul_le_mul hBP (RWalk.kernelSum_mono _ hu le_rfl (Nat.le_succ 4) _)
        (RWalk.kernelSum_nonneg _ _ _ hu _) hP₀)) hz
    have hi := hK.blk_le_of_isSameWalk hE hδ hδ₀ le_rfl hδ₁ hr hκ.nonneg (h.walk ι) hl hXι hu
      (mul_nonneg hε (mul_nonneg (by positivity) hP₀)) ih hz
    rw [show sh.fine.toContSeq.c1 (1 / 4) δ = c from rfl] at ho hi
    have hw : WalkFamilies.chainRW ω' ((ι :: ι' :: l).map e) (List.cons_ne_nil _ _) hch =
        RWalk.compose hl := chainRW_cons hch
    rw [chainProd_defect_cons, hw]
    refine (hκ.add_le _ _ _ y).trans ((add_le_add ho hi).trans ?_)
    set k := (RWalk.compose hl).kernelSum δ' 5 (κ'.blk Φ'.U f) z.1
    have hk : 0 ≤ k := RWalk.kernelSum_nonneg _ _ _ hu _
    rw [zpow_zero, mul_one, mul_one, List.map_cons (l := ι' :: l), List.prod_cons,
      List.length_cons, pow_succ]
    have hkey : d ι + b ι * (l.length + 1) ≤
        ((l.length + 1 : ℕ) + 1) * (b ι + b' (e ι) + d ι) := by
      push_cast
      nlinarith [hK.nonneg ι, hK'.nonneg (e ι), h.nonneg ι,
        mul_nonneg (Nat.cast_nonneg (α := ℝ) l.length) (h.nonneg ι),
        mul_nonneg (Nat.cast_nonneg (α := ℝ) l.length) (hK'.nonneg (e ι))]
    calc
      _ = (d ι + b ι * (l.length + 1)) * (ε * c * P * k) := by ring
      _ ≤ ((l.length + 1 : ℕ) + 1) * (b ι + b' (e ι) + d ι) * (ε * c * P * k) :=
        mul_le_mul_of_nonneg_right hkey (by positivity)
      _ = _ := by rw [hP]; ring

/-- **The defect of a chain reads its argument on the last cube** (Supplement
`def:two-run-families`), if the restrictions of run B are compatible. -/
theorem HasDefectBounds.chainProd_reads_last (hrest : κ'.RestCompat)
    (hK' : HasWalkBounds κ' κ' (sh.fine.ef ⁻¹' Y) ω' K' Φ' 0 θ δ b')
    (h : HasDefectBounds sh κ' κ π π Y ω K ω' K' Φ Φ' 0 θ ε δ e d) {f f' : F} :
    ∀ {l : List I} (hne : l ≠ []), (∀ i ∈ l, (ω' (e i)).X ⊆ sh.fine.ef ⁻¹' Y) →
      κ'.rest (enl (ω' (e (l.getLast hne))).last.1 ((ω' (e (l.getLast hne))).last.2 + 5)) f =
        κ'.rest (enl (ω' (e (l.getLast hne))).last.1 ((ω' (e (l.getLast hne))).last.2 + 5)) f' →
      π (chainProd K' (l.map e) Φ' f) - chainProd K l Φ (π f) =
        π (chainProd K' (l.map e) Φ' f') - chainProd K l Φ (π f')
  | [ι], _, hX, hf => h.reads_last ι (hX ι List.mem_cons_self) f f' hf
  | ι :: ι' :: l, _, hX, hf => by
    have hX' : ∀ i ∈ ι' :: l, (ω' (e i)).X ⊆ sh.fine.ef ⁻¹' Y :=
      fun i hi ↦ hX i (List.mem_cons_of_mem _ hi)
    have hne : ι' :: l ≠ [] := List.cons_ne_nil _ _
    have hT : chainProd K' ((ι' :: l).map e) Φ' f = chainProd K' ((ι' :: l).map e) Φ' f' := by
      have hread := hK'.chainProd_eq_rest (l := (ι' :: l).map e) (List.cons_ne_nil _ _)
        (by simpa using hX')
      rw [hread f, hread f', List.getLast_map]
      have hsub := enl_mono (ω' (e ((ι' :: l).getLast hne))).last.1
        (Nat.le_succ ((ω' (e ((ι' :: l).getLast hne))).last.2 + 4))
      rw [← hrest _ _ f hsub, ← hrest _ _ f' hsub]
      exact congrArg (fun g ↦ chainProd K' _ Φ' (κ'.rest _ g)) hf
    have ih := HasDefectBounds.chainProd_reads_last hrest hK' h hne hX' hf
    rw [hT] at ih
    rw [chainProd_defect_cons ι (ι' :: l) f, chainProd_defect_cons ι (ι' :: l) f', hT, ih]

/-- **The Neumann series of close families are close** (Supplement `lem:two-run-calculus`(ii)), in
the small regime `12 c₁(¼, δ)N''θ ≤ 1` of Core `lem:walk-expansion-product`(ii).  The products
`𝓡_{ι₁}⋯𝓡_{ιₘ}` with `m ≥ 1` and consecutive walks linked have the same error `ε`, the constant
`12θ` and any rate `δ' ≤ 3δ/4`. -/
theorem AreCloseFamiliesAt.serK (hE : sh.E = Set.univ)
    (hsep : 27 * ((20 + 2 * RW) * A.L) ≤ A.R) (hδ : 0 < δ) (hδ₀ : 0 ≤ δ') (hδ₁ : δ' ≤ 3 / 4 * δ)
    (hr : A.toContSeq.r1 (1 / 4) δ ≤ ((A.R * A.L ^ A.mM : ℕ) : ℝ)) (hε : 0 ≤ ε)
    (hθ : 12 * (walkProductConst A.L RW δ * θ) ≤ 1)
    (hκ' : ∀ U f y, 0 ≤ κ'.blk U f y) (hrest : κ'.RestCompat) (hκ : κ.HasSeminormBlocks)
    (hK : HasWalkBounds κ κ (A.ef ⁻¹' Y) ω K Φ 0 θ δ b)
    (hK' : HasWalkBounds κ' κ' (sh.fine.ef ⁻¹' Y) ω' K' Φ' 0 θ δ b')
    (h : AreCloseFamiliesAt sh κ' κ π π Y ω K ω' K' Φ Φ' 0 θ ε δ) :
    AreCloseFamiliesAt sh κ' κ π π Y (serW ω) (WalkFamilies.serK K) (serW ω')
      (WalkFamilies.serK K') Φ Φ' 0 (12 * θ) ε δ' := by
  obtain ⟨e, d, h⟩ := h
  have hc : 0 ≤ A.toContSeq.c1 (1 / 4) δ := c1_nonneg _ _
  set m : I → ℝ := fun i ↦ b i + b' (e i) + d i with hm
  have hm₀ (i : I) : 0 ≤ m i := add_nonneg (add_nonneg (hK.nonneg i) (hK'.nonneg _)) (h.nonneg i)
  have hm₂ (i : I) : 0 ≤ 2 * m i := mul_nonneg zero_le_two (hm₀ i)
  refine ⟨serIdxEquiv hE h.walk,
    fun j ↦ A.toContSeq.c1 (1 / 4) δ ^ (j.1.length - 1) * (j.1.map fun i ↦ 2 * m i).prod,
    fun j ↦ IsSameWalk.chainRW h.walk, fun j ↦ mul_nonneg (pow_nonneg hc _)
      (prod_map_nonneg hm₂ _), ?_, ?_, ?_, ?_⟩
  · have hmaj (q : Cube A hM hR) (r : ℕ) (s : Finset I) (hs : ∀ ι ∈ s, (ω ι).first = (q, r)) :
        ∑ ι ∈ s, 2 * m ι ≤ 6 * θ := by
      -- (W3) for the numbers of run B, at the same walks
      have hb' : ∑ ι ∈ s, b' (e ι) ≤ θ := by
        obtain rfl | ⟨ι₀, h₀⟩ := s.eq_empty_or_nonempty
        · simpa using hK.majorant q r ∅ (by simp)
        refine (Finset.sum_map s e.toEmbedding b').symm.trans_le
          (hK'.majorant (ω' (e ι₀)).first.1 r _ fun j hj ↦ ?_)
        obtain ⟨ι, hι, rfl⟩ := Finset.mem_map.1 hj
        refine Prod.ext (IsSameCube.right_unique (h.walk ι).first ?_) ?_
        · rw [hs ι hι, ← hs ι₀ h₀]; exact (h.walk ι₀).first
        · exact (h.walk ι).first_snd.trans (congrArg Prod.snd (hs ι hι))
      rw [← Finset.mul_sum, hm, Finset.sum_add_distrib, Finset.sum_add_distrib]
      linarith [hK.majorant q r s hs, h.majorant q r s hs]
    intro q r s hs
    exact (sum_chain_prod_le hsep hm₂ hmaj (by linarith) q r s hs).trans_eq (by ring)
  · rintro ⟨l, hne, hch⟩ hj f f' hf
    have hX := X_subset_of_chainRW_subset hj
    refine h.chainProd_reads_last hrest hK' hne (fun i hi ↦ hX _ (List.mem_map_of_mem hi)) ?_
    have hlast : (serW ω' (serIdxEquiv hE h.walk ⟨l, hne, hch⟩)).last =
        (ω' (e (l.getLast hne))).last := by
      refine (chainRW_last _ _ _ _).trans (congrArg (fun i ↦ (ω' i).last) ?_)
      exact List.getLast_map _
    rwa [hlast] at hf
  · rintro ⟨_ | ⟨ι, l⟩, hne, hch⟩ hj f y hy
    · exact absurd rfl hne
    have hX := X_subset_of_chainRW_subset hj (e ι) List.mem_cons_self
    rw [serW, chainRW_first] at hy
    refine le_antisymm ?_ (hκ.nonneg _ _ _)
    refine (congrArg (κ.blk Φ.U · y) (chainProd_defect_cons ι l f)).trans_le
      ((hκ.add_le _ _ _ y).trans ?_)
    rw [h.vanishes_first ι hX _ y hy, hK.vanishes_first ι ((h.walk ι).X_subset hX) _ y
      fun h ↦ hy (enl_mono _ (Nat.le_succ _) h), add_zero]
  · rintro ⟨_ | ⟨ι, l⟩, hne, hch⟩ hj f y z hz -
    · exact absurd rfl hne
    have hch' := (serIdxEquiv hE h.walk ⟨ι :: l, hne, hch⟩).2.2
    refine (h.blk_chainProd_le hE hδ hδ₀ hδ₁ hr hε hκ' hκ hK hK' f l ι hch'
      (X_subset_of_chainRW_subset hj) y z hz).trans ?_
    rw [zpow_zero, mul_one]
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hε)
      (RWalk.kernelSum_nonneg _ _ _ (hκ' _ _) _)
    -- `m ≤ 2^m`
    have hpow : ((l.length : ℝ) + 1) ≤ 2 ^ (l.length + 1) := by
      exact_mod_cast (Nat.lt_two_pow_self (n := l.length + 1)).le
    have hprod : ((ι :: l).map fun i ↦ 2 * m i).prod =
        2 ^ (l.length + 1) * ((ι :: l).map m).prod := by
      rw [List.prod_map_mul, List.map_const', List.prod_replicate, List.length_cons]
    rw [hprod, List.length_cons, Nat.add_sub_cancel, mul_left_comm (_ ^ l.length)]
    exact mul_le_mul_of_nonneg_right hpow
      (mul_nonneg (pow_nonneg hc _) (prod_map_nonneg hm₀ _))

/-- **The family `K₀ ⊕ K₀𝓡_{ι₁}⋯𝓡_{ιₘ}`** of `K₀(1 - 𝓡)⁻¹` (Supplement `lem:two-run-calculus`(ii),
the parametrix times the Neumann series): if the families of `K₀` and of `𝓡` are close and that of
`𝓡` is small, so is this family, with the constant `2B₀` and the error `ε₀ + ε`. -/
theorem AreCloseFamiliesAt.sum_prodK_serK {E₂ F₂ : Type*} [NormedAddCommGroup E₂]
    [NormedSpace ℂ E₂] [NormedAddCommGroup F₂] [NormedSpace ℂ F₂]
    {κ₂ : ObjKind (N := N) (S := A) E₂} {π₂ : F₂ → E₂} {I₀ J₀ : Type} {ω₀ : I₀ → RWalk hD RW}
    {ω₀' : J₀ → RWalk hD' RW} {K₀ : I₀ → Quad A N → E →L[ℂ] E₂}
    {K₀' : J₀ → Quad sh.fine N → F →L[ℂ] F₂} {b₀ : I₀ → ℝ} {p : ℤ} {B₀ ε₀ : ℝ}
    (hn : sh.IsTorusStep n) (hsep : 27 * ((20 + 2 * RW) * A.L) ≤ A.R) (hδ : 0 < δ)
    (hr : A.toContSeq.r1 (1 / 4) δ ≤ ((A.R * A.L ^ A.mM : ℕ) : ℝ)) (hB₀ : 0 ≤ B₀) (hθ₀ : 0 ≤ θ)
    (hε₀ : 0 ≤ ε₀) (hε : 0 ≤ ε) (hθ : 12 * (walkProductConst A.L RW δ * θ) ≤ 1)
    (hκ' : ∀ U f y, 0 ≤ κ'.blk U f y) (hrest : κ'.RestCompat) (hκ : κ.HasSeminormBlocks)
    (hκ₂ : κ₂.HasSeminormBlocks) (hK₀ : HasWalkBounds κ κ₂ (A.ef ⁻¹' Y) ω₀ K₀ Φ p B₀ δ b₀)
    (hK : HasWalkBounds κ κ (A.ef ⁻¹' Y) ω K Φ 0 θ δ b)
    (hK' : HasWalkBounds κ' κ' (sh.fine.ef ⁻¹' Y) ω' K' Φ' 0 θ δ b')
    (h₀ : AreCloseFamiliesAt sh κ' κ₂ π π₂ Y ω₀ K₀ ω₀' K₀' Φ Φ' p B₀ ε₀ δ)
    (h : AreCloseFamiliesAt sh κ' κ π π Y ω K ω' K' Φ Φ' 0 θ ε δ) :
    AreCloseFamiliesAt sh κ' κ₂ π π₂ Y (Sum.elim ω₀ (prodW ω₀ (serW ω)))
      (Sum.elim K₀ (WalkFamilies.prodK K₀ (WalkFamilies.serK K)))
      (Sum.elim ω₀' (prodW ω₀' (serW ω')))
      (Sum.elim K₀' (WalkFamilies.prodK K₀' (WalkFamilies.serK K'))) Φ Φ' p (2 * B₀) (ε₀ + ε)
      (δ / 2) := by
  have hδ₀ := (half_pos hδ).le
  have hδ₁ : δ / 2 ≤ 3 / 4 * δ := by linarith
  have hser := h.serK hn.E_eq hsep hδ hδ₀ hδ₁ hr hε hθ hκ' hrest hκ hK hK'
  have hserB := (HasWalkBounds.serK (S := sh.fine) hsep hδ hδ₀ hδ₁ hr hκ'
    (show walkProductConst A.L RW δ * θ ≤ 1 / 2 by linarith) hK').mono hκ'
    (show 2 * θ ≤ 12 * θ by linarith) le_rfl
  have hprod := h₀.prodK hn hsep hδ hδ₀ le_rfl hδ₁ hr hB₀ (by linarith) hε₀ hε hκ' hrest hκ.nonneg
    hκ₂ hK₀ hserB hser
  rw [add_zero] at hprod
  rw [two_mul]
  exact (h₀.mono hκ' le_rfl hε₀ (half_le_self hδ.le) (le_add_of_nonneg_right hε)).sumElim
    (hprod.mono hκ' (by nlinarith) (add_nonneg hε₀ hε) le_rfl le_rfl)

end Series

end TwoRuns

/-! ### The uniform statements -/

/-- A threshold for the small regime of Core `lem:walk-expansion-product`(ii), which depends on `L`,
`R_W` and the rate only. -/
theorem exists_small_regime (C : ℝ) (hC : 0 ≤ C) :
    ∃ c > 0, ∀ {θ : ℝ}, 0 ≤ θ → θ ≤ c → 12 * (C * θ) ≤ 1 := by
  refine ⟨(12 * C + 1)⁻¹, by positivity, fun {θ} h₀ h ↦ ?_⟩
  have h₁ : (12 * C + 1) * θ ≤ 1 :=
    (le_inv_mul_iff₀ (by positivity)).1 (by rwa [mul_one])
  linarith

/-- **The Neumann series of close families are close** (Supplement `lem:two-run-calculus`(ii)), in
the small regime of Core `lem:walk-expansion-product`(ii).  The threshold and the constant depend on
`L`, `R_W` and `δ` only.  The error is that of the family. -/
theorem exists_close_serK (L RW : ℕ) (δ : ℝ) (hδ : 0 < δ) :
    ∃ c > 0, ∃ C > 0, ∀ {A : SeqDom} {sh : A.IsLocalShift} {hM : 12 ≤ A.L ^ A.mM}
      {hR : 12 * A.L ≤ A.R} {ΩD : Set (Tor (ellT A.L A.mT))} {hD : GridDirichlet A hM hR ΩD}
      {hD' : GridDirichlet sh.fine hM hR ΩD}, A.L = L → sh.E = Set.univ →
      27 * ((20 + 2 * RW) * A.L) ≤ A.R →
      A.toContSeq.r1 (1 / 4) δ ≤ ((A.R * A.L ^ A.mM : ℕ) : ℝ) →
    ∀ {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F]
      {κ : ObjKind (N := N) (S := A) E} {κ' : ObjKind (N := N) (S := sh.fine) F} {π : F → E}
      {I J : Type} {ω : I → RWalk hD RW} {ω' : J → RWalk hD' RW} {K : I → Quad A N → E →L[ℂ] E}
      {K' : J → Quad sh.fine N → F →L[ℂ] F} {b : I → ℝ} {b' : J → ℝ}
      {Y : Set (Tor (ellT A.L A.mT))} {Φ : Quad A N} {Φ' : Quad sh.fine N} {θ ε : ℝ},
      0 ≤ θ → θ ≤ c → 0 ≤ ε → κ.HasSeminormBlocks → (∀ U f y, 0 ≤ κ'.blk U f y) → κ'.RestCompat →
      HasWalkBounds κ κ (A.ef ⁻¹' Y) ω K Φ 0 θ δ b →
      HasWalkBounds κ' κ' (sh.fine.ef ⁻¹' Y) ω' K' Φ' 0 θ δ b' →
      AreCloseFamiliesAt sh κ' κ π π Y ω K ω' K' Φ Φ' 0 θ ε δ →
      AreCloseFamiliesAt sh κ' κ π π Y (serW ω) (serK K) (serW ω') (serK K') Φ Φ' 0 (C * θ) ε
        (δ / 2) := by
  obtain ⟨c, hc, h⟩ := exists_small_regime _ (walkProductConst_nonneg L RW δ)
  refine ⟨c, hc, 12, by norm_num, ?_⟩
  rintro A sh hM hR ΩD hD hD' rfl hE hsep hr
  intro E F _ _ _ _ κ κ' π I J ω ω' K K' b b' Y Φ Φ' θ ε hθ₀ hθ hε hκ hκ' hrest hK hK' hclose
  exact hclose.serK hE hsep hδ (half_pos hδ).le (by linarith) hr hε (h hθ₀ hθ) hκ' hrest hκ hK hK'

end CoreLean.WilsonLoop
