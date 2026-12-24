module

public import CoreLean.WalkProductSetup

@[expose] public section

/-! # `lem:walk-expansion-product`(i): products of families of walk terms

BALABAN_CORE.tex, l. 9780–9790 (statement) and the proof of (i). For families `(K_ι)` and `(K'_{ι'})` on `𝔔` with
`(B, p, δ)` and `(B', p', δ)`:

* `prod_unlinked`: `K_ιK'_{ι'} = 0` at the admissible quadruples if the walks are not linked (the input of `K_ι` is read
  at the points of `𝐁` of the last enlarged cube of `ω(ι)`, where the block norms of `K'_{ι'}f` vanish;
  `WalkProduct.product_unlinked` and the domination of the norm by the block norms);
* `prod_family`: the products of the linked pairs, with the composed walks and the numbers `c₁(¼, δ)L^{|p'|}b_ιb_{ι'}`,
  form a family with `(c₁(¼, δ)L^{|p'|}N''BB', p + p', δ/2)`: (W1) from `WalkProduct.product_bound`, (W2) termwise,
  (W3) by the count `N''` of the keys `(□', r')` meeting the last enlarged cube (`card_meet_le`);
* `prod_expansion`: where the families are expansions of `K` and `K'`, the products are an expansion of `KK'` (the series
  converges absolutely in the finite-dimensional space of the outputs, its terms being bounded by `b_ιb_{ι'}` times a
  number depending on the input only, and `Σ b_ιb_{ι'}` over the linked pairs being finite by (W3) and the count). -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages WalkBridge WalkLocal PartitionUnity

variable {N : ℕ} {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}
variable {ΩD : Set (Tor (ellT S.L S.mT))} {hD : GridDirichlet S hM hR ΩD} {RW : ℕ}

local notation "Fine" => Site (SequenceAverages.N0 S)

lemma Admissible.mono {𝔔 : DomFamily (S := S) (hM := hM) (hR := hR) (N := N)} {X Y : Set Fine} {Φ : Quad S N}
    (h : Admissible hD RW 𝔔 Y Φ) (hXY : X ⊆ Y) : Admissible hD RW 𝔔 X Φ :=
  fun q r hq hr hX => h q r hq hr (hX.trans hXY)

lemma Quad.EqOn.mono {Φ Φ' : Quad S N} {X Y : Set Fine} (h : Φ.EqOn Φ' Y) (hXY : X ⊆ Y) : Φ.EqOn Φ' X :=
  ⟨fun x hx => h.1 x (hXY hx), fun μ x hx hx' => h.2.1 μ x (hXY hx) (hXY hx'),
    fun μ ν x h1 h2 h3 h4 => h.2.2 μ ν x (hXY h1) (hXY h2) (hXY h3) (hXY h4)⟩

lemma linked_junction {ω ω' : RWalk hD RW} (h : ω.Linked ω') :
    (enl ω.last.1 (ω.last.2 + 4) ∩ enl ω'.first.1 (ω'.first.2 + 4)).Nonempty :=
  let ⟨y, h1, h2⟩ := h; ⟨y.1, h1, h2⟩

lemma RWalk.first_mem (ω : RWalk hD RW) : ω.first ∈ ω.cubes := List.head_mem ω.ne

lemma RWalk.last_mem (ω : RWalk hD RW) : ω.last ∈ ω.cubes := List.getLast_mem ω.ne

/-- The composed walk of a linked pair. -/
def RWalk.compose {ω ω' : RWalk hD RW} (h : ω.Linked ω') : RWalk hD RW := ω.append ω' (linked_junction h)

open Classical in
/-- **The keys of the walks linked to a walk**: `(□', r')` with `□̃'^{r'+4}` meeting the last enlarged cube. -/
def linkKeys (ω : RWalk hD RW) : Finset (Cube S hM hR × Fin (RW + 1)) :=
  Finset.univ.filter fun pr => (toDomainsDirichlet S hM hR hD).InD pr.1 ∧
    ∃ x, x ∈ enl ω.last.1 (ω.last.2 + 4) ∧ x ∈ enl pr.1 (pr.2 + 4)

/-- The key `(□, r)` of the first cube of a walk, the radius in `Fin (R_W + 1)`. -/
def RWalk.key (ω : RWalk hD RW) : Cube S hM hR × Fin (RW + 1) :=
  (ω.first.1, ⟨ω.first.2, Nat.lt_succ_of_le (ω.mem _ ω.first_mem).2⟩)

lemma key_mem_linkKeys {ω ω' : RWalk hD RW} (h : ω.Linked ω') : ω'.key ∈ linkKeys ω := by
  classical
  obtain ⟨y, h1, h2⟩ := h
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (ω'.mem _ ω'.first_mem).1, y.1, h1, h2⟩

lemma card_linkKeys_le (hsep : 27 * ((20 + 2 * RW) * S.L) ≤ S.R) (ω : RWalk hD RW) :
    ((linkKeys ω).card : ℝ) ≤ countN2 S.L RW := by
  classical
  have h := card_meet_le hD hsep (ω.mem _ ω.last_mem).1 (ω.mem _ ω.last_mem).2
  have h' : (linkKeys ω).card ≤ 5 * (RW + 1) * (2 * (2 * RW + 10) * S.L ^ 2 + 1) ^ 4 := h
  unfold countN2
  exact_mod_cast h'

section Families

variable {G : GaugeGroup N} {𝔔 : DomFamily (S := S) (hM := hM) (hR := hR) (N := N)}

/-- **(W3) summed over the keys**: `Σ_{ι ∈ s} b_ι ≤ #𝒟(R_W + 1)B` for every finite set of indices. -/
lemma sum_b_le {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℂ E₁] [NormedAddCommGroup E₂]
    [NormedSpace ℂ E₂] {κ₁ : ObjKind (S := S) E₁} {κ₂ : ObjKind (S := S) E₂} {B : ℝ} {p : ℤ} {δ : ℝ} {I : Type*}
    {ω : I → RWalk hD RW} {b : I → ℝ} {K : I → Quad S N → E₁ →L[ℂ] E₂}
    (h : IsWalkFamily G κ₁ κ₂ 𝔔 B p δ ω b K) (s : Finset I) :
    ∑ ι ∈ s, b ι ≤ (Fintype.card (Cube S hM hR × Fin (RW + 1)) : ℝ) * B := by
  classical
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun ι => (ω ι).key) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
  have hB : ∀ k : Cube S hM hR × Fin (RW + 1), ∑ ι ∈ s with (ω ι).key = k, b ι ≤ B := by
    intro k
    refine h.majorant k.1 k.2 _ fun ι hι => ?_
    have hk := (Finset.mem_filter.mp hι).2
    simp only [RWalk.key] at hk
    rw [← hk]
  calc ∑ k, ∑ ι ∈ s with (ω ι).key = k, b ι ≤ ∑ _k : Cube S hM hR × Fin (RW + 1), B := Finset.sum_le_sum fun k _ => hB k
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- **The sum of the numbers of the indices linked to a fixed walk**: at most `N''B'` (the keys of the linked walks
are at most `N''`, and (W3) at each key). -/
lemma sum_linked_le {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℂ E₁] [NormedAddCommGroup E₂]
    [NormedSpace ℂ E₂] {κ₁ : ObjKind (S := S) E₁} {κ₂ : ObjKind (S := S) E₂} {B' : ℝ} {p' : ℤ} {δ : ℝ} {I' : Type*}
    {ω' : I' → RWalk hD RW} {b' : I' → ℝ} {K' : I' → Quad S N → E₁ →L[ℂ] E₂}
    (h : IsWalkFamily G κ₁ κ₂ 𝔔 B' p' δ ω' b' K') (hsep : 27 * ((20 + 2 * RW) * S.L) ≤ S.R) (hB' : 0 ≤ B')
    (ω : RWalk hD RW) (T : Finset I') (hT : ∀ ι' ∈ T, ω.Linked (ω' ι')) :
    ∑ ι' ∈ T, b' ι' ≤ countN2 S.L RW * B' := by
  classical
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun ι' => (ω' ι').key) (t := linkKeys ω)
    (fun ι' hι' => key_mem_linkKeys (hT ι' hι'))]
  have hB : ∀ k : Cube S hM hR × Fin (RW + 1), ∑ ι' ∈ T with (ω' ι').key = k, b' ι' ≤ B' := by
    intro k
    refine h.majorant k.1 k.2 _ fun ι' hι' => ?_
    have hk := (Finset.mem_filter.mp hι').2
    simp only [RWalk.key] at hk
    rw [← hk]
  calc ∑ k ∈ linkKeys ω, ∑ ι' ∈ T with (ω' ι').key = k, b' ι' ≤ ∑ _k ∈ linkKeys ω, B' :=
        Finset.sum_le_sum fun k _ => hB k
    _ = (linkKeys ω).card * B' := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ countN2 S.L RW * B' := mul_le_mul_of_nonneg_right (card_linkKeys_le hsep ω) hB'

end Families

section Products

variable {G : GaugeGroup N} {𝔔 : DomFamily (S := S) (hM := hM) (hR := hR) (N := N)}
variable {E₁ E₂ E₃ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℂ E₁] [NormedAddCommGroup E₂] [NormedSpace ℂ E₂]
  [NormedAddCommGroup E₃] [NormedSpace ℂ E₃]
variable {κ₁ : ObjKind (S := S) E₁} {κ₂ : ObjKind (S := S) E₂} {κ₃ : ObjKind (S := S) E₃}
variable {B B' : ℝ} {p p' : ℤ} {δ : ℝ} {I I' : Type*} {ω : I → RWalk hD RW} {b : I → ℝ}
  {K : I → Quad S N → E₂ →L[ℂ] E₃} {ω' : I' → RWalk hD RW} {b' : I' → ℝ} {K' : I' → Quad S N → E₁ →L[ℂ] E₂}

open Classical in
lemma disjoint_of_not_linked {ω₁ ω₂ : RWalk hD RW} (h : ¬ ω₁.Linked ω₂) :
    Disjoint ((walksB hD).last ω₁.toCL) ((walksB hD).first ω₂.toCL) := by
  rw [Finset.disjoint_left]
  intro y hy hy'
  exact h ⟨y, (mem_last_toCL _ y).1 hy, (mem_first_toCL _ y).1 hy'⟩

/-- **The products of the pairs which are not linked vanish.** -/
theorem prod_unlinked (hK : IsWalkFamily G κ₂ κ₃ 𝔔 B p δ ω b K) (hK' : IsWalkFamily G κ₁ κ₂ 𝔔 B' p' δ ω' b' K')
    (hκ₃ : κ₃.IsBlockNorm) (ι : I) (ι' : I') (Φ : Quad S N)
    (hΦ : Admissible hD RW 𝔔 ((ω ι).X ∪ (ω' ι').X) Φ) (hnl : ¬ (ω ι).Linked (ω' ι')) :
    (K ι Φ).comp (K' ι' Φ) = 0 := by
  refine ContinuousLinearMap.ext fun f => ?_
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.zero_apply]
  obtain ⟨C, hC⟩ := hκ₃.dominates Φ.U
  have hblk : ∀ y, κ₃.blk Φ.U (K ι Φ (K' ι' Φ f)) y = 0 := fun y =>
    WalkProduct.product_unlinked (hκ₃.nonneg Φ.U) (hK.toBound (hΦ.mono Set.subset_union_left))
      (hK'.toBound (hΦ.mono Set.subset_union_right)) (disjoint_of_not_linked hnl) f y
  have h := hC (K ι Φ (K' ι' Φ f))
  simp only [hblk, Finset.sum_const_zero, mul_zero] at h
  exact norm_le_zero_iff.mp h

lemma RWalk.compose_X {ω₁ ω₂ : RWalk hD RW} (h : ω₁.Linked ω₂) : (RWalk.compose h).X = ω₁.X ∪ ω₂.X :=
  RWalk.append_X _ _ _

lemma RWalk.compose_first {ω₁ ω₂ : RWalk hD RW} (h : ω₁.Linked ω₂) : (RWalk.compose h).first = ω₁.first :=
  RWalk.append_first _ _ _

lemma RWalk.compose_last {ω₁ ω₂ : RWalk hD RW} (h : ω₁.Linked ω₂) : (RWalk.compose h).last = ω₂.last :=
  RWalk.append_last _ _ _

lemma c1_nonneg (α δ : ℝ) : 0 ≤ (S.toContSeq).c1 α δ := by
  unfold Summation.ContSeq.c1; positivity

lemma natAbs_rpow (p : ℤ) : (S.L : ℝ) ^ |(p : ℝ)| = (S.L : ℝ) ^ p.natAbs := by
  rw [← Real.rpow_natCast]
  congr 1
  rw [Nat.cast_natAbs, Int.cast_abs]

/-- **(i): the products of the linked pairs form a family** with `(c₁(¼, δ)L^{|p'|}N''BB', p + p', δ/2)`. -/
theorem prod_family (hsep : 27 * ((20 + 2 * RW) * S.L) ≤ S.R) (hK : IsWalkFamily G κ₂ κ₃ 𝔔 B p δ ω b K)
    (hK' : IsWalkFamily G κ₁ κ₂ 𝔔 B' p' δ ω' b' K') (hκ₁ : κ₁.IsBlockNorm) (hκ₂ : κ₂.IsBlockNorm) (hδ : 0 < δ)
    (hr1 : (S.toContSeq).r1 (1 / 4) δ ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (hp' : 4 * |(p' : ℝ)| * Real.log S.L ≤ δ * ((S.R * S.L ^ S.mM : ℕ) : ℝ)) :
    IsWalkFamily G κ₁ κ₃ 𝔔 ((S.toContSeq).c1 (1 / 4) δ * (S.L : ℝ) ^ p'.natAbs * countN2 S.L RW * B * B')
      (p + p') (δ / 2) (fun x : {q : I × I' // (ω q.1).Linked (ω' q.2)} => RWalk.compose x.2)
      (fun x => (S.toContSeq).c1 (1 / 4) δ * (S.L : ℝ) ^ p'.natAbs * b x.1.1 * b' x.1.2)
      (fun x Φ => (K x.1.1 Φ).comp (K' x.1.2 Φ)) := by
  have hc0 : 0 ≤ (S.toContSeq).c1 (1 / 4) δ * (S.L : ℝ) ^ p'.natAbs :=
    mul_nonneg (c1_nonneg _ _) (by positivity)
  have hadm1 : ∀ (x : {q : I × I' // (ω q.1).Linked (ω' q.2)}) Φ,
      Admissible hD RW 𝔔 (RWalk.compose x.2).X Φ → Admissible hD RW 𝔔 (ω x.1.1).X Φ := fun x Φ h =>
    h.mono (by rw [RWalk.compose_X]; exact Set.subset_union_left)
  have hadm2 : ∀ (x : {q : I × I' // (ω q.1).Linked (ω' q.2)}) Φ,
      Admissible hD RW 𝔔 (RWalk.compose x.2).X Φ → Admissible hD RW 𝔔 (ω' x.1.2).X Φ := fun x Φ h =>
    h.mono (by rw [RWalk.compose_X]; exact Set.subset_union_right)
  refine ⟨fun x => mul_nonneg (mul_nonneg hc0 (hK.b_nonneg _)) (hK'.b_nonneg _), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- (W1): the input is read on the last cube
    intro x Φ hΦ f
    rw [RWalk.compose_last]
    show K x.1.1 Φ (K' x.1.2 Φ f) = K x.1.1 Φ (K' x.1.2 Φ _)
    rw [hK'.reads_last x.1.2 Φ (hadm2 x Φ hΦ) f]
  · -- (W1): the output vanishes off the first cube
    intro x Φ hΦ f y hy
    rw [RWalk.compose_first] at hy
    exact hK.vanishes_first x.1.1 Φ (hadm1 x Φ hΦ) (K' x.1.2 Φ f) y hy
  · -- (W1): the bound
    intro x Φ hΦ f y hy
    have hB := WalkProduct.product_bound (B := retainedCompositionSetting S) (W := walksB hD)
      (n₁ := κ₃.blk Φ.U) (n₂ := κ₂.blk Φ.U) (n₃ := κ₁.blk Φ.U) (hκ₂.nonneg Φ.U) (hκ₁.nonneg Φ.U)
      (fun l y y' => l.dF_le y.1 y'.1) hδ (sum_exp_dB_le hδ hr1) (hK.b_nonneg x.1.1) (hK'.b_nonneg x.1.2) hp'
      (hK.toBound (hadm1 x Φ hΦ)) (hK'.toBound (hadm2 x Φ hΦ))
    rw [← toCL_append (ω x.1.1) (ω' x.1.2) (linked_junction x.2)] at hB
    have h := (bound_of_Bound (ω := RWalk.compose x.2) hB).2 f y hy
    refine h.trans (le_of_eq ?_)
    show (S.toContSeq).c1 (1 / 4) δ * (S.L : ℝ) ^ |(p' : ℝ)| * b x.1.1 * b' x.1.2 * _ * _ = _
    rw [natAbs_rpow]
  · -- (W2): locality
    intro x Φ Φ' hEq
    rw [RWalk.compose_X] at hEq
    show (K x.1.1 Φ).comp (K' x.1.2 Φ) = (K x.1.1 Φ').comp (K' x.1.2 Φ')
    rw [hK.local_quad x.1.1 Φ Φ' (hEq.mono Set.subset_union_left),
      hK'.local_quad x.1.2 Φ Φ' (hEq.mono Set.subset_union_right)]
  · -- (W2): holomorphy
    intro x U v W _ _ φ hv hΦ
    have h1 := hK.holo x.1.1 U v φ hv (hadm1 x _ hΦ)
    have h2 := hK'.holo x.1.2 U v φ hv (hadm2 x _ hΦ)
    exact ((ContinuousLinearMap.compL ℂ E₁ E₂ E₃).analyticAt_bilinear _).comp (h1.prod h2)
  · -- (W2): covariance
    intro x Φ u hu hΦ hΦu f
    show K x.1.1 (Φ.gauge u) (K' x.1.2 (Φ.gauge u) (κ₁.act u f)) = κ₃.act u (K x.1.1 Φ (K' x.1.2 Φ f))
    rw [hK'.covariant x.1.2 Φ u hu (hadm2 x Φ hΦ) (hadm2 x _ hΦu) f]
    exact hK.covariant x.1.1 Φ u hu (hadm1 x Φ hΦ) (hadm1 x _ hΦu) _
  · -- (W3)
    classical
    intro q r s hs
    have hB0 : 0 ≤ B := by simpa using hK.majorant q r ∅ (by simp)
    have hB'0 : 0 ≤ B' := by simpa using hK'.majorant q r ∅ (by simp)
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun x => x.1.1) (t := s.image fun x => x.1.1)
      (fun x hx => Finset.mem_image_of_mem _ hx)]
    have hfib : ∀ ι ∈ s.image (fun x => x.1.1),
        ∑ x ∈ s with x.1.1 = ι, (S.toContSeq).c1 (1 / 4) δ * (S.L : ℝ) ^ p'.natAbs * b x.1.1 * b' x.1.2 ≤
          (S.toContSeq).c1 (1 / 4) δ * (S.L : ℝ) ^ p'.natAbs * b ι * (countN2 S.L RW * B') := by
      intro ι _
      have e : ∑ x ∈ s with x.1.1 = ι, (S.toContSeq).c1 (1 / 4) δ * (S.L : ℝ) ^ p'.natAbs * b x.1.1 * b' x.1.2 =
          (S.toContSeq).c1 (1 / 4) δ * (S.L : ℝ) ^ p'.natAbs * b ι * ∑ x ∈ s with x.1.1 = ι, b' x.1.2 := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun x hx => by rw [(Finset.mem_filter.mp hx).2]
      rw [e]
      refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hc0 (hK.b_nonneg ι))
      have hinj : Set.InjOn (fun x : {q : I × I' // (ω q.1).Linked (ω' q.2)} => x.1.2)
          ((s.filter fun x => x.1.1 = ι : Finset _) : Set _) := by
        intro x hx x' hx' hxx'
        have h1 := (Finset.mem_filter.mp hx).2
        have h2 := (Finset.mem_filter.mp hx').2
        exact Subtype.ext (Prod.ext (h1.trans h2.symm) hxx')
      rw [← Finset.sum_image hinj]
      refine sum_linked_le hK' hsep hB'0 (ω ι) _ fun ι' hι' => ?_
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hι'
      have := (Finset.mem_filter.mp hx).2
      rw [← this]
      exact x.2
    calc ∑ ι ∈ s.image (fun x => x.1.1), ∑ x ∈ s with x.1.1 = ι,
          (S.toContSeq).c1 (1 / 4) δ * (S.L : ℝ) ^ p'.natAbs * b x.1.1 * b' x.1.2
        ≤ ∑ ι ∈ s.image (fun x => x.1.1),
            (S.toContSeq).c1 (1 / 4) δ * (S.L : ℝ) ^ p'.natAbs * b ι * (countN2 S.L RW * B') :=
          Finset.sum_le_sum hfib
      _ = (S.toContSeq).c1 (1 / 4) δ * (S.L : ℝ) ^ p'.natAbs * (countN2 S.L RW * B') *
            ∑ ι ∈ s.image (fun x => x.1.1), b ι := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun ι _ => by ring
      _ ≤ (S.toContSeq).c1 (1 / 4) δ * (S.L : ℝ) ^ p'.natAbs * (countN2 S.L RW * B') * B := by
          refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hc0 (mul_nonneg (by unfold countN2; positivity) hB'0))
          refine hK.majorant q r _ fun ι hι => ?_
          obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hι
          rw [← RWalk.compose_first x.2]
          exact hs x hx
      _ = _ := by ring

open Classical in
/-- **The numbers of the linked pairs are summable**: every finite sum is at most
`#𝒟(R_W + 1) max(B, 0) · N'' max(B', 0)`. -/
lemma summable_linked (hsep : 27 * ((20 + 2 * RW) * S.L) ≤ S.R) (hK : IsWalkFamily G κ₂ κ₃ 𝔔 B p δ ω b K)
    (hK' : IsWalkFamily G κ₁ κ₂ 𝔔 B' p' δ ω' b' K') :
    Summable fun q : I × I' => if (ω q.1).Linked (ω' q.2) then b q.1 * b' q.2 else 0 := by
  classical
  have hg0 : ∀ q : I × I', 0 ≤ (if (ω q.1).Linked (ω' q.2) then b q.1 * b' q.2 else 0) := fun q => by
    split_ifs
    · exact mul_nonneg (hK.b_nonneg _) (hK'.b_nonneg _)
    · exact le_rfl
  have hN0 : 0 ≤ countN2 S.L RW := by unfold countN2; positivity
  refine summable_of_sum_le hg0 (c := (Fintype.card (Cube S hM hR × Fin (RW + 1)) * max B 0) *
    (countN2 S.L RW * max B' 0)) fun u => ?_
  by_cases hne : ∃ q ∈ u, (ω q.1).Linked (ω' q.2)
  · obtain ⟨q₀, -, -⟩ := hne
    have hB0 : 0 ≤ B := by simpa using hK.majorant (ω q₀.1).first.1 (ω q₀.1).first.2 ∅ (by simp)
    have hB'0 : 0 ≤ B' := by simpa using hK'.majorant (ω' q₀.2).first.1 (ω' q₀.2).first.2 ∅ (by simp)
    rw [max_eq_left hB0, max_eq_left hB'0]
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun q => q.1) (t := u.image fun q => q.1)
      (fun q hq => Finset.mem_image_of_mem _ hq)]
    have hfib : ∀ ι ∈ u.image (fun q => q.1),
        ∑ q ∈ u with q.1 = ι, (if (ω q.1).Linked (ω' q.2) then b q.1 * b' q.2 else 0) ≤
          b ι * (countN2 S.L RW * B') := by
      intro ι _
      have e : ∑ q ∈ u with q.1 = ι, (if (ω q.1).Linked (ω' q.2) then b q.1 * b' q.2 else 0) =
          b ι * ∑ q ∈ u with q.1 = ι, (if (ω q.1).Linked (ω' q.2) then b' q.2 else 0) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun q hq => ?_
        rw [(Finset.mem_filter.mp hq).2]
        split_ifs <;> ring
      rw [e, ← Finset.sum_filter]
      refine mul_le_mul_of_nonneg_left ?_ (hK.b_nonneg ι)
      have hinj : Set.InjOn (fun q : I × I' => q.2)
          (((u.filter fun q => q.1 = ι).filter fun q => (ω q.1).Linked (ω' q.2) : Finset _) : Set _) := by
        intro q hq q' hq' hqq'
        have h1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).2
        have h2 := (Finset.mem_filter.mp (Finset.mem_filter.mp hq').1).2
        exact Prod.ext (h1.trans h2.symm) hqq'
      rw [← Finset.sum_image hinj]
      refine sum_linked_le hK' hsep hB'0 (ω ι) _ fun ι' hι' => ?_
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hι'
      have h1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).2
      have h2 := (Finset.mem_filter.mp hq).2
      rw [← h1]
      exact h2
    calc ∑ ι ∈ u.image (fun q => q.1), ∑ q ∈ u with q.1 = ι,
          (if (ω q.1).Linked (ω' q.2) then b q.1 * b' q.2 else 0)
        ≤ ∑ ι ∈ u.image (fun q => q.1), b ι * (countN2 S.L RW * B') := Finset.sum_le_sum hfib
      _ = (∑ ι ∈ u.image (fun q => q.1), b ι) * (countN2 S.L RW * B') := by rw [Finset.sum_mul]
      _ ≤ (Fintype.card (Cube S hM hR × Fin (RW + 1)) * B) * (countN2 S.L RW * B') :=
          mul_le_mul_of_nonneg_right (sum_b_le hK _) (mul_nonneg hN0 hB'0)
  · push_neg at hne
    rw [Finset.sum_eq_zero fun q hq => if_neg (hne q hq)]
    exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (le_max_right _ _)) (mul_nonneg hN0 (le_max_right _ _))

/-- **The norm of the product term of a linked pair** at an admissible quadruple on `T^{(0)}`: at most
`max(C, 0)c₁(¼, δ)L^{|p'|}(Σ_y a_y^{p+p'}Σ_{y'}[f]_{y'}) b_ιb_{ι'}`, `C` the constant of the domination of the norm by the
block norms (the exponentials of (W1) being at most `1`). -/
lemma prod_term_norm_le (hsep : 27 * ((20 + 2 * RW) * S.L) ≤ S.R)
    (hK : IsWalkFamily G κ₂ κ₃ 𝔔 B p δ ω b K) (hK' : IsWalkFamily G κ₁ κ₂ 𝔔 B' p' δ ω' b' K')
    (hκ₁ : κ₁.IsBlockNorm) (hκ₂ : κ₂.IsBlockNorm) (hκ₃ : κ₃.IsBlockNorm) (hδ : 0 < δ)
    (hr1 : (S.toContSeq).r1 (1 / 4) δ ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (hp' : 4 * |(p' : ℝ)| * Real.log S.L ≤ δ * ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (Φ : Quad S N) (hΦ : Admissible hD RW 𝔔 Set.univ Φ) (f : E₁) {C : ℝ}
    (hC : ∀ g, ‖g‖ ≤ C * ∑ y, κ₃.blk Φ.U g y) (q : I × I') (hl : (ω q.1).Linked (ω' q.2)) :
    ‖K q.1 Φ (K' q.2 Φ f)‖ ≤ (max C 0 * ((S.toContSeq).c1 (1 / 4) δ * (S.L : ℝ) ^ p'.natAbs) *
      ∑ y : Bp S, vectorBlockSpacing S y.1 ^ (p + p') * ∑ y' : Bp S, κ₁.blk Φ.U f y') * (b q.1 * b' q.2) := by
  classical
  have hPF := prod_family hsep hK hK' hκ₁ hκ₂ hδ hr1 hp'
  have hc0 : 0 ≤ (S.toContSeq).c1 (1 / 4) δ * (S.L : ℝ) ^ p'.natAbs := mul_nonneg (c1_nonneg _ _) (by positivity)
  let x : {q : I × I' // (ω q.1).Linked (ω' q.2)} := ⟨q, hl⟩
  have hcbb : 0 ≤ (S.toContSeq).c1 (1 / 4) δ * (S.L : ℝ) ^ p'.natAbs * b q.1 * b' q.2 :=
    mul_nonneg (mul_nonneg hc0 (hK.b_nonneg _)) (hK'.b_nonneg _)
  have hblk : ∀ y : Bp S, κ₃.blk Φ.U (K q.1 Φ (K' q.2 Φ f)) y ≤
      (S.toContSeq).c1 (1 / 4) δ * (S.L : ℝ) ^ p'.natAbs * b q.1 * b' q.2 *
        (vectorBlockSpacing S y.1 ^ (p + p') * ∑ y' : Bp S, κ₁.blk Φ.U f y') := by
    intro y
    have hR : 0 ≤ (S.toContSeq).c1 (1 / 4) δ * (S.L : ℝ) ^ p'.natAbs * b q.1 * b' q.2 *
        (vectorBlockSpacing S y.1 ^ (p + p') * ∑ y' : Bp S, κ₁.blk Φ.U f y') :=
      mul_nonneg hcbb (mul_nonneg (zpow_nonneg (vectorBlockSpacing_pos S y.1).le _)
        (Finset.sum_nonneg fun y' _ => hκ₁.nonneg Φ.U f y'))
    by_cases hy : y.1 ∈ enl (RWalk.compose x.2).first.1 ((RWalk.compose x.2).first.2 + 4)
    · refine (hPF.bound x Φ (hΦ.mono (Set.subset_univ _)) f y hy).trans ?_
      rw [mul_assoc ((S.toContSeq).c1 (1 / 4) δ * (S.L : ℝ) ^ p'.natAbs * b q.1 * b' q.2)]
      refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_
        (zpow_nonneg (vectorBlockSpacing_pos S y.1).le _)) hcbb
      refine (Finset.sum_le_sum fun y' _ => mul_le_of_le_one_left (hκ₁.nonneg Φ.U f y')
        (Real.exp_le_one_iff.mpr (by
          have := (RWalk.compose x.2).dist_nonneg y.1 y'.1
          nlinarith))).trans ?_
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        fun y' _ _ => hκ₁.nonneg Φ.U f y'
    · exact (le_of_eq (hPF.vanishes_first x Φ (hΦ.mono (Set.subset_univ _)) f y hy)).trans hR
  calc ‖K q.1 Φ (K' q.2 Φ f)‖ ≤ C * ∑ y, κ₃.blk Φ.U (K q.1 Φ (K' q.2 Φ f)) y := hC _
    _ ≤ max C 0 * ∑ y, κ₃.blk Φ.U (K q.1 Φ (K' q.2 Φ f)) y :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) (Finset.sum_nonneg fun y _ => hκ₃.nonneg Φ.U _ y)
    _ ≤ max C 0 * ∑ y : Bp S, (S.toContSeq).c1 (1 / 4) δ * (S.L : ℝ) ^ p'.natAbs * b q.1 * b' q.2 *
          (vectorBlockSpacing S y.1 ^ (p + p') * ∑ y' : Bp S, κ₁.blk Φ.U f y') :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun y _ => hblk y) (le_max_right _ _)
    _ = _ := by rw [← Finset.mul_sum]; ring

/-- The terms of the pairs which are not linked vanish at an admissible quadruple on `T^{(0)}`. -/
lemma prod_term_zero (hK : IsWalkFamily G κ₂ κ₃ 𝔔 B p δ ω b K) (hK' : IsWalkFamily G κ₁ κ₂ 𝔔 B' p' δ ω' b' K')
    (hκ₃ : κ₃.IsBlockNorm) (Φ : Quad S N) (hΦ : Admissible hD RW 𝔔 Set.univ Φ) (f : E₁) (q : I × I')
    (hnl : ¬ (ω q.1).Linked (ω' q.2)) : K q.1 Φ (K' q.2 Φ f) = 0 :=
  congrArg (fun T : E₁ →L[ℂ] E₃ => T f) (prod_unlinked hK hK' hκ₃ q.1 q.2 Φ (hΦ.mono (Set.subset_univ _)) hnl)

/-- **The double series over all pairs** converges to `K(K'f)` (absolutely, in the finite-dimensional output space). -/
lemma prod_hasSum_pairs [FiniteDimensional ℂ E₃] (hsep : 27 * ((20 + 2 * RW) * S.L) ≤ S.R)
    (hK : IsWalkFamily G κ₂ κ₃ 𝔔 B p δ ω b K) (hK' : IsWalkFamily G κ₁ κ₂ 𝔔 B' p' δ ω' b' K')
    (hκ₁ : κ₁.IsBlockNorm) (hκ₂ : κ₂.IsBlockNorm) (hκ₃ : κ₃.IsBlockNorm) (hδ : 0 < δ)
    (hr1 : (S.toContSeq).r1 (1 / 4) δ ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (hp' : 4 * |(p' : ℝ)| * Real.log S.L ≤ δ * ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (Φ : Quad S N) (Kop : E₂ →L[ℂ] E₃) (Kop' : E₁ →L[ℂ] E₂) (hΦ : Admissible hD RW 𝔔 Set.univ Φ)
    (hexp : IsWalkExpansion K Φ Kop) (hexp' : IsWalkExpansion K' Φ Kop') (f : E₁) :
    HasSum (fun q : I × I' => K q.1 Φ (K' q.2 Φ f)) (Kop (Kop' f)) := by
  classical
  have := FiniteDimensional.completeSpace ℂ E₃
  obtain ⟨C, hC⟩ := hκ₃.dominates Φ.U
  have hnorm : ∀ q : I × I', ‖K q.1 Φ (K' q.2 Φ f)‖ ≤
      (max C 0 * ((S.toContSeq).c1 (1 / 4) δ * (S.L : ℝ) ^ p'.natAbs) *
        ∑ y : Bp S, vectorBlockSpacing S y.1 ^ (p + p') * ∑ y' : Bp S, κ₁.blk Φ.U f y') *
      (if (ω q.1).Linked (ω' q.2) then b q.1 * b' q.2 else 0) := by
    intro q
    by_cases hl : (ω q.1).Linked (ω' q.2)
    · rw [if_pos hl]
      exact prod_term_norm_le hsep hK hK' hκ₁ hκ₂ hκ₃ hδ hr1 hp' Φ hΦ f hC q hl
    · rw [if_neg hl, mul_zero, prod_term_zero hK hK' hκ₃ Φ hΦ f q hl, norm_zero]
  have hsumF : Summable fun q : I × I' => K q.1 Φ (K' q.2 Φ f) :=
    Summable.of_norm_bounded ((summable_linked hsep hK hK').mul_left _) hnorm
  have hfib : ∀ ι, HasSum (fun ι' => K ι Φ (K' ι' Φ f)) (K ι Φ (Kop' f)) := fun ι => (K ι Φ).hasSum (hexp' f)
  have htsum : ∑' q : I × I', K q.1 Φ (K' q.2 Φ f) = Kop (Kop' f) := by
    rw [hsumF.tsum_prod' fun ι => (hfib ι).summable]
    rw [show (fun ι => ∑' ι', K ι Φ (K' ι' Φ f)) = fun ι => K ι Φ (Kop' f) from
      funext fun ι => (hfib ι).tsum_eq]
    exact (hexp (Kop' f)).tsum_eq
  rw [← htsum]
  exact hsumF.hasSum

/-- **(i): the products are an expansion of `KK'`** where the families are expansions of `K` and `K'`. -/
theorem prod_expansion [FiniteDimensional ℂ E₃] (hsep : 27 * ((20 + 2 * RW) * S.L) ≤ S.R)
    (hK : IsWalkFamily G κ₂ κ₃ 𝔔 B p δ ω b K) (hK' : IsWalkFamily G κ₁ κ₂ 𝔔 B' p' δ ω' b' K')
    (hκ₁ : κ₁.IsBlockNorm) (hκ₂ : κ₂.IsBlockNorm) (hκ₃ : κ₃.IsBlockNorm) (hδ : 0 < δ)
    (hr1 : (S.toContSeq).r1 (1 / 4) δ ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (hp' : 4 * |(p' : ℝ)| * Real.log S.L ≤ δ * ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (Φ : Quad S N) (Kop : E₂ →L[ℂ] E₃) (Kop' : E₁ →L[ℂ] E₂) (hΦ : Admissible hD RW 𝔔 Set.univ Φ)
    (hexp : IsWalkExpansion K Φ Kop) (hexp' : IsWalkExpansion K' Φ Kop') :
    IsWalkExpansion (fun (x : {q : I × I' // (ω q.1).Linked (ω' q.2)}) Φ => (K x.1.1 Φ).comp (K' x.1.2 Φ)) Φ
      (Kop.comp Kop') := by
  intro f
  simp only [ContinuousLinearMap.comp_apply]
  have hall := prod_hasSum_pairs hsep hK hK' hκ₁ hκ₂ hκ₃ hδ hr1 hp' Φ Kop Kop' hΦ hexp hexp' f
  have hout : ∀ q ∉ Set.range (Subtype.val : {q : I × I' // (ω q.1).Linked (ω' q.2)} → I × I'),
      K q.1 Φ (K' q.2 Φ f) = 0 := fun q hq =>
    prod_term_zero hK hK' hκ₃ Φ hΦ f q fun hl => hq ⟨⟨q, hl⟩, rfl⟩
  exact (Subtype.val_injective.hasSum_iff hout).mpr hall

end Products

end WalkFamilies
end CoreLean

end
