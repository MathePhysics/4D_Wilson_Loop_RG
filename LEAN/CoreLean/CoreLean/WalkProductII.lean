module

public import CoreLean.WalkProductChain

@[expose] public section

/-! # `lem:walk-expansion-product`(ii): the products along chains of linked walks

BALABAN_CORE.tex, l. 9780 (ii). For a family `(𝓡_ι)` from a kind to itself with `(θ, 0, δ)` and a chain `ι₁, …, ιₙ` of
indices with consecutive walks linked, the product `𝓡_{ι₁}⋯𝓡_{ιₙ}` with the walk `chainRW` and the number
`c'^{n-1}b_{ι₁}⋯b_{ιₙ}`, `c' = c₁(½, δ/2)`:

* (W1) (`chain_bound`): `WalkProduct.series_bound` (the induction `eq:summation` at the rate `δ/4` with `α = ½`), applied
  to the factors of the chain (the other indices replaced by `0`, which has every bound);
* (W1) reading and vanishing, (W2) locality, holomorphy, covariance: by induction along the chain;
* (W3) (`chains_majorant`): `chain_pairs_le`, by induction on the length, with `c'N''θ ≤ ½`;
* (W4) (`chain_expansion`): `T = Σ_j 𝓡_j` converges (`family_summable`); a chain is its first index followed by a
  chain linked to it or nothing (`chainSplit`), so `T = 𝓡 + 𝓡T`, the unlinked products vanishing (`term_comp_zero`);
  `I + T` is a right inverse of `I - 𝓡`, hence an inverse in finite dimension.

`walk_expansion_product` proves `WalkExpansionProductStatement`, (i) from `WalkProductI`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages WalkBridge WalkLocal PartitionUnity

variable {N : ℕ} {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}
variable {ΩD : Set (Tor (ellT S.L S.mT))} {hD : GridDirichlet S hM hR ΩD} {RW : ℕ}

/-- **`eq:summation` with `α = ½` at the rate `δ/2`** on the points of `𝐁`: `Σ_{y''} e^{-δd(y, y'')/4} ≤ c₁(½, δ/2)`. -/
lemma sum_exp_dB_le_half {δ : ℝ} (hδ : 0 < δ)
    (hRM : (S.toContSeq).r1 (1 / 2) (δ / 2) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ)) (y : Bp S) :
    ∑ y'' : Bp S, Real.exp (-(δ / 4 * (retainedCompositionSetting S).d y y'')) ≤
      (S.toContSeq).c1 (1 / 2) (δ / 2) := by
  classical
  have h := S.summation_fine (α := 1 / 2) (δ := δ / 2) (by norm_num) (by positivity) hRM y.2
  rw [Finset.sum_subtype _ (fun _ => Iff.rfl)] at h
  refine le_of_eq_of_le (Finset.sum_congr rfl fun y'' _ => ?_) h
  show Real.exp (-(δ / 4 * dB S y y'')) = Real.exp (-(1 / 2 * (δ / 2) * S.dF y.1 y''.1))
  simp only [dB]
  ring_nf

section Terms

variable {G : GaugeGroup N} {𝔔 : DomFamily (S := S) (hM := hM) (hR := hR) (N := N)}
variable {E₁ E₂ E₃ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℂ E₁] [NormedAddCommGroup E₂] [NormedSpace ℂ E₂]
  [NormedAddCommGroup E₃] [NormedSpace ℂ E₃]
variable {κ₁ : ObjKind (S := S) E₁} {κ₂ : ObjKind (S := S) E₂} {κ₃ : ObjKind (S := S) E₃}
variable {B B' : ℝ} {p p' : ℤ} {δ δ' : ℝ} {I I' : Type*} {ω : I → RWalk hD RW} {b : I → ℝ}
  {K : I → Quad S N → E₂ →L[ℂ] E₃} {ω' : I' → RWalk hD RW} {b' : I' → ℝ} {K' : I' → Quad S N → E₁ →L[ℂ] E₂}

open Classical in
/-- **The norm of a term** at a quadruple admissible on its walk: at most `max(C, 0)(Σ_y a_y^p Σ_{y'}[f]_{y'})b_ι`,
`C` the constant of the domination of the norm by the block norms (the exponentials of (W1) being at most `1`). -/
lemma term_norm_le (hK : IsWalkFamily G κ₂ κ₃ 𝔔 B p δ ω b K) (hκ₂ : κ₂.IsBlockNorm) (hκ₃ : κ₃.IsBlockNorm)
    (hδ : 0 ≤ δ) (Φ : Quad S N) (ι : I) (hΦ : Admissible hD RW 𝔔 (ω ι).X Φ) (f : E₂) {C : ℝ}
    (hC : ∀ g, ‖g‖ ≤ C * ∑ y, κ₃.blk Φ.U g y) :
    ‖K ι Φ f‖ ≤ (max C 0 * ∑ y : Bp S, vectorBlockSpacing S y.1 ^ p * ∑ y' : Bp S, κ₂.blk Φ.U f y') * b ι := by
  have hblk : ∀ y : Bp S, κ₃.blk Φ.U (K ι Φ f) y ≤
      b ι * (vectorBlockSpacing S y.1 ^ p * ∑ y' : Bp S, κ₂.blk Φ.U f y') := by
    intro y
    have hR0 : 0 ≤ b ι * (vectorBlockSpacing S y.1 ^ p * ∑ y' : Bp S, κ₂.blk Φ.U f y') :=
      mul_nonneg (hK.b_nonneg ι) (mul_nonneg (zpow_nonneg (vectorBlockSpacing_pos S y.1).le _)
        (Finset.sum_nonneg fun y' _ => hκ₂.nonneg Φ.U f y'))
    by_cases hy : y.1 ∈ enl (ω ι).first.1 ((ω ι).first.2 + 4)
    · refine (hK.bound ι Φ hΦ f y hy).trans ?_
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_
        (zpow_nonneg (vectorBlockSpacing_pos S y.1).le _)) (hK.b_nonneg ι)
      refine (Finset.sum_le_sum fun y' _ => mul_le_of_le_one_left (hκ₂.nonneg Φ.U f y')
        (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hδ ((ω ι).dist_nonneg y.1 y'.1))))).trans ?_
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        fun y' _ _ => hκ₂.nonneg Φ.U f y'
    · exact (le_of_eq (hK.vanishes_first ι Φ hΦ f y hy)).trans hR0
  calc ‖K ι Φ f‖ ≤ C * ∑ y, κ₃.blk Φ.U (K ι Φ f) y := hC _
    _ ≤ max C 0 * ∑ y, κ₃.blk Φ.U (K ι Φ f) y :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) (Finset.sum_nonneg fun y _ => hκ₃.nonneg Φ.U _ y)
    _ ≤ max C 0 * ∑ y : Bp S, b ι * (vectorBlockSpacing S y.1 ^ p * ∑ y' : Bp S, κ₂.blk Φ.U f y') :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun y _ => hblk y) (le_max_right _ _)
    _ = _ := by rw [← Finset.mul_sum]; ring

/-- **The terms of a family are summable** at a quadruple admissible on `T^{(0)}` (finite-dimensional output space):
their norms are at most a constant times `b_ι`, and `Σ_ι b_ι` converges by (W3). -/
lemma family_summable [FiniteDimensional ℂ E₃] (hK : IsWalkFamily G κ₂ κ₃ 𝔔 B p δ ω b K)
    (hκ₂ : κ₂.IsBlockNorm) (hκ₃ : κ₃.IsBlockNorm) (hδ : 0 ≤ δ) (Φ : Quad S N)
    (hΦ : Admissible hD RW 𝔔 Set.univ Φ) (f : E₂) : Summable fun ι => K ι Φ f := by
  have := FiniteDimensional.completeSpace ℂ E₃
  obtain ⟨C, hC⟩ := hκ₃.dominates Φ.U
  have hb : Summable b := summable_of_sum_le hK.b_nonneg fun u => sum_b_le hK u
  exact Summable.of_norm_bounded (hb.mul_left _) fun ι =>
    term_norm_le hK hκ₂ hκ₃ hδ Φ ι (hΦ.mono (Set.subset_univ _)) f hC

open Classical in
/-- **A term vanishes after a term whose walk is not linked to it** (the rates of the two families arbitrary): the
first reads its input on the last enlarged cube of its walk, where the output of the second vanishes. -/
lemma term_comp_zero (hK : IsWalkFamily G κ₂ κ₃ 𝔔 B p δ ω b K)
    (hK' : IsWalkFamily G κ₁ κ₂ 𝔔 B' p' δ' ω' b' K') (hκ₃ : κ₃.IsBlockNorm) (ι : I) (ι' : I') (Φ : Quad S N)
    (hΦ : Admissible hD RW 𝔔 (ω ι).X Φ) (hΦ' : Admissible hD RW 𝔔 (ω' ι').X Φ)
    (hnl : ¬ (ω ι).Linked (ω' ι')) (f : E₁) : K ι Φ (K' ι' Φ f) = 0 := by
  obtain ⟨C, hC⟩ := hκ₃.dominates Φ.U
  have hblk : ∀ y, κ₃.blk Φ.U (K ι Φ (K' ι' Φ f)) y = 0 := by
    intro y
    by_cases hy : y.1 ∈ enl (ω ι).first.1 ((ω ι).first.2 + 4)
    · refine le_antisymm ((hK.bound ι Φ hΦ _ y hy).trans (le_of_eq ?_)) (hκ₃.nonneg Φ.U _ y)
      rw [Finset.sum_eq_zero fun y' hy' => by
        rw [hK'.vanishes_first ι' Φ hΦ' f y' fun h => hnl ⟨y', (Finset.mem_filter.mp hy').2, h⟩, mul_zero],
        mul_zero]
    · exact hK.vanishes_first ι Φ hΦ _ y hy
  have h := hC (K ι Φ (K' ι' Φ f))
  simp only [hblk, Finset.sum_const_zero, mul_zero] at h
  exact norm_le_zero_iff.mp h

end Terms

/-- The tail of the list `ι :: l` of a pair `(ι, l)`, `l ≠ []`, as a pair. -/
def pairTail {I : Type*} : I × List I → I × List I
  | (ι, []) => (ι, [])
  | (_, ι :: l) => (ι, l)

lemma pairTail_spec {I : Type*} : ∀ (x : I × List I), x.2 ≠ [] → x.2 = (pairTail x).1 :: (pairTail x).2
  | (_, []), h => absurd rfl h
  | (_, _ :: _), _ => rfl

lemma isChain_cons_head {I : Type*} {r : I → I → Prop} {a : I} {l : List I} (hne : l ≠ [])
    (h : r a (l.head hne)) (hl : l.IsChain r) : (a :: l).IsChain r := by
  obtain ⟨c, l', rfl⟩ := List.exists_cons_of_ne_nil hne
  exact List.isChain_cons_cons.mpr ⟨h, hl⟩

open Classical in
/-- **The sums over chains, by induction on the length** (`eq:walk-expansion-majorant` for the series): numbers
`b_ι ≥ 0` with keys `k(ι)` such that `Σ b_ι ≤ θ` over every finite set of indices with one key, a relation `link` such
that the indices linked to `ι` have keys in a set `𝒦(ι)` of at most `N` keys, and `c' ≥ 0` with `c'Nθ ≤ ½`. Then for a
finite set of pairs `(ι, l)` (the chains `ι :: l`) with `|l| < m`, consecutive indices linked, and `k(ι)` fixed,
`Σ c'^{|l|}b_ιΠ_{ι' ∈ l}b_{ι'} ≤ 2θ`. The chains of length one contribute at most `θ`; the longer ones, grouped by
the first index `ι`, contribute `b_ιc'Σ(…)` over the tails, which grouped by the key of their first index give at most
`N · 2θ` by induction; so at most `θ · 2c'Nθ ≤ θ`. -/
theorem chain_pairs_le {I κ : Type*} (b : I → ℝ) (key : I → κ) (link : I → I → Prop) (lk : I → Finset κ)
    {N θ c' : ℝ} (hb : ∀ ι, 0 ≤ b ι) (hlk : ∀ ι ι', link ι ι' → key ι' ∈ lk ι)
    (hN : ∀ ι, ((lk ι).card : ℝ) ≤ N) (hN0 : 0 ≤ N)
    (hθ : ∀ k (s : Finset I), (∀ ι ∈ s, key ι = k) → ∑ ι ∈ s, b ι ≤ θ) (hc' : 0 ≤ c')
    (hsmall : c' * N * θ ≤ 1 / 2) :
    ∀ (m : ℕ) (k : κ) (s : Finset (I × List I)),
      (∀ x ∈ s, x.2.length < m ∧ (x.1 :: x.2).IsChain link ∧ key x.1 = k) →
      ∑ x ∈ s, c' ^ x.2.length * (b x.1 * (x.2.map b).prod) ≤ 2 * θ := by
  intro m
  induction m with
  | zero =>
    intro k s hs
    have h0 : 0 ≤ θ := by simpa using hθ k ∅ (by simp)
    rw [Finset.sum_eq_zero fun x hx => absurd (hs x hx).1 (Nat.not_lt_zero _)]
    linarith
  | succ m ih =>
    intro k s hs
    have h0 : 0 ≤ θ := by simpa using hθ k ∅ (by simp)
    -- the chains of length one
    have h1 : ∑ x ∈ s with x.2 = [], c' ^ x.2.length * (b x.1 * (x.2.map b).prod) ≤ θ := by
      have hinj : Set.InjOn (fun x : I × List I => x.1)
          ((s.filter fun x => x.2 = [] : Finset _) : Set (I × List I)) := by
        intro x hx x' hx' hxx'
        exact Prod.ext hxx' ((Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hx').2.symm)
      have e : ∑ x ∈ s with x.2 = [], c' ^ x.2.length * (b x.1 * (x.2.map b).prod) =
          ∑ ι ∈ (s.filter fun x => x.2 = []).image (fun x => x.1), b ι := by
        rw [Finset.sum_image hinj]
        refine Finset.sum_congr rfl fun x hx => ?_
        rw [(Finset.mem_filter.mp hx).2]
        simp
      rw [e]
      refine hθ k _ fun ι hι => ?_
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hι
      exact (hs x (Finset.mem_filter.mp hx).1).2.2
    -- the longer chains
    have h2 : ∀ t ⊆ s, (∀ x ∈ t, x.2 ≠ []) →
        ∑ x ∈ t, c' ^ x.2.length * (b x.1 * (x.2.map b).prod) ≤ θ := by
      intro t hts htne
      have hmaps : ∀ x ∈ t, x.1 ∈ t.image fun x => x.1 := fun x hx => Finset.mem_image_of_mem _ hx
      rw [← Finset.sum_fiberwise_of_maps_to hmaps]
      have hfib : ∀ ι ∈ t.image (fun x => x.1),
          ∑ x ∈ t with x.1 = ι, c' ^ x.2.length * (b x.1 * (x.2.map b).prod) ≤ b ι * (c' * (N * (2 * θ))) := by
        intro ι _
        have hinj : Set.InjOn pairTail ((t.filter fun x => x.1 = ι : Finset _) : Set (I × List I)) := by
          intro x hx x' hx' hxx'
          have hx1 := Finset.mem_filter.mp hx
          have hx1' := Finset.mem_filter.mp hx'
          refine Prod.ext (hx1.2.trans hx1'.2.symm) ?_
          rw [pairTail_spec x (htne x hx1.1), pairTail_spec x' (htne x' hx1'.1), hxx']
        have e : ∑ x ∈ t with x.1 = ι, c' ^ x.2.length * (b x.1 * (x.2.map b).prod) =
            b ι * (c' * ∑ x' ∈ (t.filter fun x => x.1 = ι).image pairTail,
              c' ^ x'.2.length * (b x'.1 * (x'.2.map b).prod)) := by
          rw [Finset.sum_image hinj, Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun x hx => ?_
          have hx1 := Finset.mem_filter.mp hx
          rw [pairTail_spec x (htne x hx1.1), hx1.2]
          simp only [List.length_cons, List.map_cons, List.prod_cons, pow_succ]
          ring
        rw [e]
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ hc') (hb ι)
        have hT : ∀ x' ∈ (t.filter fun x => x.1 = ι).image pairTail, link ι x'.1 ∧
            x'.2.length < m ∧ (x'.1 :: x'.2).IsChain link := by
          intro x' hx'
          obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hx'
          have hx1 := Finset.mem_filter.mp hx
          have hsx := hs x (hts hx1.1)
          have hch := hsx.2.1
          have hlen := hsx.1
          rw [pairTail_spec x (htne x hx1.1), hx1.2] at hch
          rw [pairTail_spec x (htne x hx1.1), List.length_cons] at hlen
          obtain ⟨hl, hch'⟩ := List.isChain_cons_cons.mp hch
          exact ⟨hl, by omega, hch'⟩
        have hkeys : ∀ x' ∈ (t.filter fun x => x.1 = ι).image pairTail, key x'.1 ∈ lk ι :=
          fun x' hx' => hlk ι x'.1 (hT x' hx').1
        rw [← Finset.sum_fiberwise_of_maps_to hkeys]
        calc _ ≤ ∑ _k ∈ lk ι, 2 * θ := Finset.sum_le_sum fun k' _ => ih k' _ fun x' hx' =>
              ⟨(hT x' (Finset.mem_filter.mp hx').1).2.1, (hT x' (Finset.mem_filter.mp hx').1).2.2,
                (Finset.mem_filter.mp hx').2⟩
          _ = (lk ι).card * (2 * θ) := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ N * (2 * θ) := mul_le_mul_of_nonneg_right (hN ι) (by linarith)
      calc _ ≤ ∑ ι ∈ t.image (fun x => x.1), b ι * (c' * (N * (2 * θ))) := Finset.sum_le_sum hfib
        _ = (∑ ι ∈ t.image (fun x => x.1), b ι) * (c' * (N * (2 * θ))) := by rw [Finset.sum_mul]
        _ ≤ θ * 1 := by
            refine mul_le_mul (hθ k _ fun ι hι => ?_) ?_ (mul_nonneg hc' (mul_nonneg hN0 (by linarith))) h0
            · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hι
              exact (hs x (hts hx)).2.2
            · rw [show c' * (N * (2 * θ)) = 2 * (c' * N * θ) by ring]
              linarith
        _ = θ := mul_one θ
    rw [← Finset.sum_filter_add_sum_filter_not s (fun x => x.2 = [])]
    have h2' := h2 (s.filter fun x => ¬ x.2 = []) (Finset.filter_subset _ _)
      (fun x hx => (Finset.mem_filter.mp hx).2)
    linarith

section Series

variable {G : GaugeGroup N} {𝔔 : DomFamily (S := S) (hM := hM) (hR := hR) (N := N)}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {κ : ObjKind (S := S) E}
variable {θ δ : ℝ} {I : Type*} {ω : I → RWalk hD RW} {b : I → ℝ} {R : I → Quad S N → E →L[ℂ] E}

/-- The product along a list of indices, as a right fold. -/
def chainProd (R : I → Quad S N → E →L[ℂ] E) (l : List I) (Φ : Quad S N) : E →L[ℂ] E :=
  l.foldr (fun ι T => (R ι Φ).comp T) (ContinuousLinearMap.id ℂ E)

lemma blk_zero (hκ : κ.IsBlockNorm) (U : Config N (SequenceAverages.N0 S)) (y : Bp S) : κ.blk U 0 y = 0 := by
  have h := hκ.smul U 0 0 y
  rw [zero_smul, norm_zero, zero_mul] at h
  exact h

lemma Admissible.mono_chain {l : List I} (hne) (hch) {Φ : Quad S N}
    (hΦ : Admissible hD RW 𝔔 (chainRW ω l hne hch).X Φ) {ι : I} (hι : ι ∈ l) :
    Admissible hD RW 𝔔 (ω ι).X Φ :=
  hΦ.mono (by rw [chainRW_X]; exact fun x hx => Set.mem_iUnion₂.mpr ⟨ι, hι, hx⟩)

lemma EqOn.mono_chain {l : List I} (hne) (hch) {Φ Φ' : Quad S N}
    (hEq : Φ.EqOn Φ' (chainRW ω l hne hch).X) {ι : I} (hι : ι ∈ l) : Φ.EqOn Φ' (ω ι).X :=
  hEq.mono (by rw [chainRW_X]; exact fun x hx => Set.mem_iUnion₂.mpr ⟨ι, hι, hx⟩)

open Classical in
/-- **(W1) for the products along a chain**: the bound with the number `c'^{n-1}b_{ι₁}⋯b_{ιₙ}`, the exponent `0`, and
the rate `δ/2`, at every quadruple admissible on the walk of the chain. -/
theorem chain_bound (hR : IsWalkFamily G κ κ 𝔔 θ 0 δ ω b R) (hκ : κ.IsBlockNorm) (hδ : 0 < δ)
    (hr1 : (S.toContSeq).r1 (1 / 2) (δ / 2) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ)) (ι₁ : I) (l : List I) (hne) (hch)
    (Φ : Quad S N) (hΦ : Admissible hD RW 𝔔 (chainRW ω (ι₁ :: l) hne hch).X Φ) :
    WalkProduct.Bound (retainedCompositionSetting S) (walksB hD) (κ.blk Φ.U) (κ.blk Φ.U)
      (chainProd R (ι₁ :: l) Φ) (chainRW ω (ι₁ :: l) hne hch).toCL
      ((S.toContSeq).c1 (1 / 2) (δ / 2) ^ l.length * b ι₁ * (l.map b).prod) 0 (δ / 2) 0 := by
  -- the factors of the chain, the other indices replaced by `0`
  let Rt : I → E → E := fun ι => if ι ∈ ι₁ :: l then ⇑(R ι Φ) else 0
  have hRt : ∀ ι, WalkProduct.Bound (retainedCompositionSetting S) (walksB hD) (κ.blk Φ.U) (κ.blk Φ.U) (Rt ι)
      (ω ι).toCL (b ι) 0 δ 0 := by
    intro ι
    by_cases hι : ι ∈ ι₁ :: l
    · simp only [Rt, if_pos hι]
      exact hR.toBound (Admissible.mono_chain hne hch hΦ hι)
    · simp only [Rt, if_neg hι]
      intro f
      refine ⟨fun y _ => blk_zero hκ Φ.U y, fun y _ => ?_⟩
      rw [Pi.zero_apply, blk_zero hκ Φ.U y]
      exact mul_nonneg (mul_nonneg (hR.b_nonneg ι) (zpow_pos ((retainedCompositionSetting S).a_pos _) _).le)
        (Finset.sum_nonneg fun y' _ => mul_nonneg (Real.exp_pos _).le (hκ.nonneg Φ.U f y'))
  have h := WalkProduct.series_bound (B := retainedCompositionSetting S) (W := walksB hD) (hκ.nonneg Φ.U)
    (fun l y y' => l.dF_le y.1 y'.1) (fun y y' => S.dF_comm y.1 y'.1) (fun y y' y'' => S.dF_triangle _ _ _) hδ
    (c1_nonneg _ _) (sum_exp_dB_le_half hδ hr1) Rt (fun ι => (ω ι).toCL) b hR.b_nonneg hRt ι₁ l
  -- the factors along the chain are those of `R`
  have hop : WalkProduct.chainOp Rt ι₁ l = ⇑(chainProd R (ι₁ :: l) Φ) := by
    have e : ∀ (l' : List I), (∀ ι ∈ l', ι ∈ ι₁ :: l) → ∀ P : E → E,
        l'.foldl (fun P ι => P ∘ Rt ι) P = l'.foldl (fun P ι => P ∘ ⇑(R ι Φ)) P := by
      intro l' hl'
      induction l' with
      | nil => intro P; rfl
      | cons ι l' ih =>
        intro P
        rw [List.foldl_cons, List.foldl_cons]
        have hι : ι ∈ ι₁ :: l := hl' ι List.mem_cons_self
        rw [show Rt ι = ⇑(R ι Φ) from if_pos hι]
        exact ih (fun ι' hι' => hl' ι' (List.mem_cons_of_mem _ hι')) _
    unfold WalkProduct.chainOp
    rw [e l (fun ι hι => List.mem_cons_of_mem _ hι), show Rt ι₁ = ⇑(R ι₁ Φ) from if_pos List.mem_cons_self]
    exact (foldr_eq_chainOp (fun ι => R ι Φ) ι₁ l).symm
  rw [hop, ← chainRW_toCL ω ι₁ l hne hch] at h
  exact h

lemma chainProd_cons (ι : I) (l : List I) (Φ : Quad S N) :
    chainProd R (ι :: l) Φ = (R ι Φ).comp (chainProd R l Φ) := rfl

/-- **(W1) along a chain: the input is read on the last cube.** -/
lemma chain_reads (hR : IsWalkFamily G κ κ 𝔔 θ 0 δ ω b R) :
    ∀ (l : List I) (hne : l ≠ []) (Φ : Quad S N), (∀ ι ∈ l, Admissible hD RW 𝔔 (ω ι).X Φ) → ∀ f,
      chainProd R l Φ f = chainProd R l Φ
        (κ.rest (enl (ω (l.getLast hne)).last.1 ((ω (l.getLast hne)).last.2 + 4)) f)
  | [], hne, _, _, _ => absurd rfl hne
  | [ι], _, Φ, hΦ, f => by
    simp only [chainProd_cons, List.getLast_singleton]
    show R ι Φ f = R ι Φ (κ.rest _ f)
    exact hR.reads_last ι Φ (hΦ ι List.mem_cons_self) f
  | ι :: ι' :: l, hne, Φ, hΦ, f => by
    rw [chainProd_cons, List.getLast_cons_cons]
    show R ι Φ (chainProd R (ι' :: l) Φ f) = R ι Φ (chainProd R (ι' :: l) Φ _)
    rw [chain_reads hR (ι' :: l) (by simp) Φ (fun ι'' h => hΦ ι'' (List.mem_cons_of_mem _ h)) f]

/-- **(W2) along a chain: locality.** -/
lemma chain_local (hR : IsWalkFamily G κ κ 𝔔 θ 0 δ ω b R) :
    ∀ (l : List I) (Φ Φ' : Quad S N), (∀ ι ∈ l, Φ.EqOn Φ' (ω ι).X) → chainProd R l Φ = chainProd R l Φ'
  | [], _, _, _ => rfl
  | ι :: l, Φ, Φ', h => by
    rw [chainProd_cons, chainProd_cons, hR.local_quad ι Φ Φ' (h ι List.mem_cons_self),
      chain_local hR l Φ Φ' (fun ι' h' => h ι' (List.mem_cons_of_mem _ h'))]

/-- **(W2) along a chain: holomorphy.** -/
lemma chain_holo (hR : IsWalkFamily G κ κ 𝔔 θ 0 δ ω b R) {W : Type} [NormedAddCommGroup W] [NormedSpace ℂ W]
    (U : Config N (SequenceAverages.N0 S))
    (v : Form1 N (SequenceAverages.N0 S) × Form2 N (SequenceAverages.N0 S) × Form0 N (SequenceAverages.N0 S) ×
      Form1 N (SequenceAverages.N0 S))
    (φ : W →L[ℂ] (Form1 N (SequenceAverages.N0 S) × Form2 N (SequenceAverages.N0 S) ×
      Form0 N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S)))
    (hv : ∀ w, LieCQuad G (v + φ w)) :
    ∀ (l : List I), (∀ ι ∈ l, Admissible hD RW 𝔔 (ω ι).X (Quad.move U v)) →
      AnalyticAt ℂ (fun w => chainProd R l (Quad.move U (v + φ w))) 0
  | [], _ => analyticAt_const
  | ι :: l, h => by
    have h1 := hR.holo ι U v φ hv (h ι List.mem_cons_self)
    have h2 := chain_holo hR U v φ hv l (fun ι' h' => h ι' (List.mem_cons_of_mem _ h'))
    exact ((ContinuousLinearMap.compL ℂ E E E).analyticAt_bilinear _).comp (h1.prod h2)

/-- **(W2) along a chain: covariance.** -/
lemma chain_cov (hR : IsWalkFamily G κ κ 𝔔 θ 0 δ ω b R) :
    ∀ (l : List I) (Φ : Quad S N) (u : Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ),
      (∀ x, u x ∈ G.complexified) → (∀ ι ∈ l, Admissible hD RW 𝔔 (ω ι).X Φ) →
      (∀ ι ∈ l, Admissible hD RW 𝔔 (ω ι).X (Φ.gauge u)) → ∀ f,
        chainProd R l (Φ.gauge u) (κ.act u f) = κ.act u (chainProd R l Φ f)
  | [], _, _, _, _, _, f => by
    show (ContinuousLinearMap.id ℂ E) (κ.act _ f) = κ.act _ ((ContinuousLinearMap.id ℂ E) f)
    simp
  | ι :: l, Φ, u, hu, hΦ, hΦu, f => by
    rw [chainProd_cons, chainProd_cons]
    show R ι (Φ.gauge u) (chainProd R l (Φ.gauge u) (κ.act u f)) = κ.act u (R ι Φ (chainProd R l Φ f))
    rw [chain_cov hR l Φ u hu (fun ι' h' => hΦ ι' (List.mem_cons_of_mem _ h'))
      (fun ι' h' => hΦu ι' (List.mem_cons_of_mem _ h')) f]
    exact hR.covariant ι Φ u hu (hΦ ι List.mem_cons_self) (hΦu ι List.mem_cons_self) _

variable (ω) in
/-- **The chains**: the nonempty lists of indices with consecutive walks linked. -/
abbrev Chains := {l : List I // l ≠ [] ∧ l.IsChain fun ι ι' => (ω ι).Linked (ω ι')}

lemma chainRW_first' (l : List I) (hne : l ≠ []) (hch : l.IsChain fun ι ι' => (ω ι).Linked (ω ι')) :
    (chainRW ω l hne hch).first = (ω (l.head hne)).first := by
  obtain ⟨ι, l', rfl⟩ := List.exists_cons_of_ne_nil hne
  exact chainRW_first ω ι l' hne hch

lemma linked_chainRW_iff (ω₀ : RWalk hD RW) (l : List I) (hne : l ≠ [])
    (hch : l.IsChain fun ι ι' => (ω ι).Linked (ω ι')) :
    ω₀.Linked (chainRW ω l hne hch) ↔ ω₀.Linked (ω (l.head hne)) := by
  unfold RWalk.Linked
  rw [chainRW_first']

open Classical in
/-- **(W3) for the chains `(ι, l)` (the lists `ι :: l`) with `|l| < m`** whose first walk has a given first cube
(`chain_pairs_le` with the keys the first cubes, the keys linked to `ω(ι)` the image of `linkKeys (ω ι)`, at most
`N''` by `card_linkKeys_le`). -/
lemma pairs_majorant (hRf : IsWalkFamily G κ κ 𝔔 θ 0 δ ω b R) (hsep : 27 * ((20 + 2 * RW) * S.L) ≤ S.R)
    {c' : ℝ} (hc' : 0 ≤ c') (hsmall : c' * countN2 S.L RW * θ ≤ 1 / 2) (m : ℕ) (k : Cube S hM hR × ℕ)
    (s : Finset (I × List I))
    (hs : ∀ x ∈ s, x.2.length < m ∧ (x.1 :: x.2).IsChain (fun ι ι' => (ω ι).Linked (ω ι')) ∧
      (ω x.1).first = k) :
    ∑ x ∈ s, c' ^ x.2.length * (b x.1 * (x.2.map b).prod) ≤ 2 * θ := by
  have hN0 : 0 ≤ countN2 S.L RW := by unfold countN2; positivity
  refine chain_pairs_le b (fun ι => (ω ι).first) (fun ι ι' => (ω ι).Linked (ω ι'))
    (fun ι => (linkKeys (ω ι)).image fun pr => (pr.1, (pr.2 : ℕ))) hRf.b_nonneg
    (fun ι ι' h => Finset.mem_image.mpr ⟨(ω ι').key, key_mem_linkKeys h, rfl⟩)
    (fun ι => (Nat.cast_le.mpr Finset.card_image_le).trans (card_linkKeys_le hsep _)) hN0
    (fun k' s' hs' => hRf.majorant k'.1 k'.2 s' hs') hc' hsmall m k s hs

open Classical in
/-- **(W3) for the chains**: the sum of the numbers `c'^{n-1}b_{ι₁}⋯b_{ιₙ}` of a finite set of chains whose walks have a
given first cube is at most `2θ` (`pairs_majorant`, the chain `ι₁ ⋯ ιₙ` as the pair `(ι₁, ι₂ ⋯ ιₙ)`). -/
lemma chains_majorant (hRf : IsWalkFamily G κ κ 𝔔 θ 0 δ ω b R) (hsep : 27 * ((20 + 2 * RW) * S.L) ≤ S.R)
    {c' : ℝ} (hc' : 0 ≤ c') (hsmall : c' * countN2 S.L RW * θ ≤ 1 / 2) (q : Cube S hM hR) (r : ℕ)
    (s : Finset (Chains ω)) (hs : ∀ j ∈ s, (chainRW ω j.1 j.2.1 j.2.2).first = (q, r)) :
    ∑ j ∈ s, c' ^ (j.1.length - 1) * (j.1.map b).prod ≤ 2 * θ := by
  obtain ⟨φ, hφdef⟩ : ∃ φ : Chains ω → I × List I, ∀ j, φ j = (j.1.head j.2.1, j.1.tail) := ⟨_, fun _ => rfl⟩
  have hφ : ∀ j : Chains ω, (φ j).1 :: (φ j).2 = j.1 := fun j => by
    rw [hφdef]
    exact List.cons_head_tail j.2.1
  have hinj : Set.InjOn φ (s : Set (Chains ω)) := by
    intro j _ j' _ h
    apply Subtype.ext
    rw [← hφ j, ← hφ j', h]
  have e : ∑ j ∈ s, c' ^ (j.1.length - 1) * (j.1.map b).prod =
      ∑ x ∈ s.image φ, c' ^ x.2.length * (b x.1 * (x.2.map b).prod) := by
    rw [Finset.sum_image hinj]
    refine Finset.sum_congr rfl fun j _ => ?_
    conv_lhs => rw [← hφ j]
    simp only [List.length_cons, Nat.add_sub_cancel, List.map_cons, List.prod_cons]
  rw [e]
  refine pairs_majorant hRf hsep hc' hsmall (s.sup fun j => j.1.length) (q, r) _ fun x hx => ?_
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx
  refine ⟨?_, ?_, ?_⟩
  · have h1 : j.1.length ≤ s.sup fun j => j.1.length := Finset.le_sup (f := fun j : Chains ω => j.1.length) hj
    have h2 : (φ j).2.length + 1 = j.1.length := by rw [← hφ j, List.length_cons]
    omega
  · rw [hφ j]
    exact j.2.2
  · have h3 : (φ j).1 = j.1.head j.2.1 := by rw [hφdef]
    rw [h3, ← chainRW_first' j.1 j.2.1 j.2.2]
    exact hs j hj

/-- **(ii): the products along the chains form a family** with `(2θ, 0, δ/2)`: (W1) by `chain_bound`, the reading
and vanishing, (W2) by induction along the chain, (W3) by `chains_majorant`. -/
theorem chain_family (hR : IsWalkFamily G κ κ 𝔔 θ 0 δ ω b R) (hκ : κ.IsBlockNorm) (hδ : 0 < δ)
    (hr1 : (S.toContSeq).r1 (1 / 2) (δ / 2) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (hsep : 27 * ((20 + 2 * RW) * S.L) ≤ S.R)
    (hsmall : (S.toContSeq).c1 (1 / 2) (δ / 2) * countN2 S.L RW * θ ≤ 1 / 2) :
    IsWalkFamily G κ κ 𝔔 (2 * θ) 0 (δ / 2) (fun j : Chains ω => chainRW ω j.1 j.2.1 j.2.2)
      (fun j => (S.toContSeq).c1 (1 / 2) (δ / 2) ^ (j.1.length - 1) * (j.1.map b).prod)
      (fun j Φ => chainProd R j.1 Φ) := by
  refine ⟨fun j => ?_, fun j Φ hΦ f => ?_, fun j Φ hΦ f y hy => ?_, fun j Φ hΦ f y hy => ?_,
    fun j Φ Φ' h => ?_, fun j U v _ _ _ φ hv h => ?_, fun j Φ u hu hΦ hΦu f => ?_, fun q r s hs => ?_⟩
  · exact mul_nonneg (pow_nonneg (c1_nonneg _ _) _) (List.prod_nonneg fun x hx => by
      obtain ⟨ι, -, rfl⟩ := List.mem_map.mp hx
      exact hR.b_nonneg ι)
  · rw [chainRW_last]
    exact chain_reads hR j.1 j.2.1 Φ (fun ι hι => Admissible.mono_chain j.2.1 j.2.2 hΦ hι) f
  · obtain ⟨l, hne, hch⟩ := j
    obtain ⟨ι, l', rfl⟩ := List.exists_cons_of_ne_nil hne
    dsimp only at hy ⊢
    rw [chainRW_first] at hy
    rw [chainProd_cons, ContinuousLinearMap.comp_apply]
    exact hR.vanishes_first ι Φ (Admissible.mono_chain hne hch hΦ List.mem_cons_self) _ y hy
  · obtain ⟨l, hne, hch⟩ := j
    obtain ⟨ι, l', rfl⟩ := List.exists_cons_of_ne_nil hne
    have h := (bound_of_Bound (chain_bound hR hκ hδ hr1 ι l' hne hch Φ hΦ)).2 f y hy
    refine h.trans (le_of_eq ?_)
    simp only [List.length_cons, Nat.add_sub_cancel, List.map_cons, List.prod_cons]
    ring
  · exact chain_local hR j.1 Φ Φ' (fun ι hι => EqOn.mono_chain j.2.1 j.2.2 h hι)
  · exact chain_holo hR U v φ hv j.1 (fun ι hι => Admissible.mono_chain j.2.1 j.2.2 h hι)
  · exact chain_cov hR j.1 Φ u hu (fun ι hι => Admissible.mono_chain j.2.1 j.2.2 hΦ hι)
      (fun ι hι => Admissible.mono_chain j.2.1 j.2.2 hΦu hι) f
  · exact chains_majorant hR hsep (c1_nonneg _ _) hsmall q r s hs

variable (ω) in
/-- The pairs of an index and a chain whose first walk is linked to the walk of the index. -/
abbrev ConsIdx := {x : I × Chains ω // (ω x.1).Linked (ω (x.2.1.head x.2.2.1))}

/-- **A chain is a single index or an index followed by a chain linked to it.** -/
def chainSplit : I ⊕ ConsIdx ω → Chains ω
  | Sum.inl ι => ⟨[ι], List.cons_ne_nil _ _, List.isChain_singleton _⟩
  | Sum.inr x => ⟨x.1.1 :: x.1.2.1, List.cons_ne_nil _ _, isChain_cons_head x.1.2.2.1 x.2 x.1.2.2.2⟩

lemma chainSplit_bijective : Function.Bijective (chainSplit (ω := ω)) := by
  constructor
  · rintro (ι | x) (ι' | x') h <;> have h' := congrArg Subtype.val h <;>
      simp only [chainSplit, List.cons.injEq, and_true] at h'
    · rw [h']
    · exact absurd h'.2.symm x'.1.2.2.1
    · exact absurd h'.2 x.1.2.2.1
    · exact congrArg Sum.inr (Subtype.ext (Prod.ext h'.1 (Subtype.ext h'.2)))
  · rintro ⟨l, hne, hch⟩
    obtain ⟨ι, l', rfl⟩ := List.exists_cons_of_ne_nil hne
    by_cases hl' : l' = []
    · subst hl'
      exact ⟨Sum.inl ι, rfl⟩
    · obtain ⟨c, l'', rfl⟩ := List.exists_cons_of_ne_nil hl'
      obtain ⟨hlink, hch'⟩ := List.isChain_cons_cons.mp hch
      exact ⟨Sum.inr ⟨(ι, ⟨c :: l'', hl', hch'⟩), hlink⟩, rfl⟩

/-- **(ii): `I - 𝓡` is invertible and the products along the chains are an expansion of `(I - 𝓡)⁻¹ - I`** at a
quadruple admissible on `T^{(0)}`, where `(𝓡_ι)` is an expansion of `𝓡` there. With `T = Σ_j 𝓡_j` (summable by
`family_summable`), splitting a chain into its first index and the rest (`chainSplit`) gives `T = 𝓡 + 𝓡T`, the products
of the pairs which are not linked vanishing (`term_comp_zero`); so `(I - 𝓡)(I + T) = I`, and `(I + T)(I - 𝓡) = I` in
finite dimension. -/
theorem chain_expansion [FiniteDimensional ℂ E] (hR : IsWalkFamily G κ κ 𝔔 θ 0 δ ω b R) (hκ : κ.IsBlockNorm)
    (hδ : 0 < δ) (hr1 : (S.toContSeq).r1 (1 / 2) (δ / 2) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (hsep : 27 * ((20 + 2 * RW) * S.L) ≤ S.R)
    (hsmall : (S.toContSeq).c1 (1 / 2) (δ / 2) * countN2 S.L RW * θ ≤ 1 / 2)
    (Φ : Quad S N) (Rop : E →L[ℂ] E) (hΦ : Admissible hD RW 𝔔 Set.univ Φ) (hexp : IsWalkExpansion R Φ Rop) :
    ∃ Inv : E →L[ℂ] E, (ContinuousLinearMap.id ℂ E - Rop).comp Inv = ContinuousLinearMap.id ℂ E ∧
      Inv.comp (ContinuousLinearMap.id ℂ E - Rop) = ContinuousLinearMap.id ℂ E ∧
      IsWalkExpansion (fun (j : Chains ω) Φ => chainProd R j.1 Φ) Φ (Inv - ContinuousLinearMap.id ℂ E) := by
  have := FiniteDimensional.completeSpace ℂ E
  have hJ := chain_family hR hκ hδ hr1 hsep hsmall
  have hsumJ : ∀ f, Summable fun j : Chains ω => chainProd R j.1 Φ f := fun f =>
    family_summable hJ hκ hκ (by linarith) Φ hΦ f
  -- the operator `T = Σ_j 𝓡_j`
  obtain ⟨T, hT⟩ : ∃ T : E →L[ℂ] E, ∀ f, T f = ∑' j : Chains ω, chainProd R j.1 Φ f :=
    ⟨LinearMap.toContinuousLinearMap
      { toFun := fun f => ∑' j : Chains ω, chainProd R j.1 Φ f
        map_add' := fun f g => by
          simp only [map_add]
          exact (hsumJ f).tsum_add (hsumJ g)
        map_smul' := fun c f => by
          simp only [map_smul, RingHom.id_apply]
          exact (hsumJ f).tsum_const_smul c }, fun f => by rw [LinearMap.coe_toContinuousLinearMap']; rfl⟩
  -- `T = 𝓡 + 𝓡T`
  have hkey : ∀ f, T f = Rop f + Rop (T f) := by
    intro f
    obtain ⟨e, he⟩ : ∃ e : I ⊕ ConsIdx ω ≃ Chains ω, ⇑e = chainSplit :=
      ⟨Equiv.ofBijective _ chainSplit_bijective, rfl⟩
    -- the chains of length one
    have h1 : HasSum (fun ι => chainProd R [ι] Φ f) (Rop f) := by
      have e1 : (fun ι => chainProd R [ι] Φ f) = fun ι => R ι Φ f := funext fun ι => rfl
      rw [e1]
      exact hexp f
    -- the longer chains: the products of the pairs `(ι, j)`, those which are not linked vanishing
    have hout : ∀ q ∉ Set.range (Subtype.val : ConsIdx ω → I × Chains ω),
        R q.1 Φ (chainProd R q.2.1 Φ f) = 0 := by
      intro q hq
      refine term_comp_zero hR hJ hκ q.1 q.2 Φ (hΦ.mono (Set.subset_univ _)) (hΦ.mono (Set.subset_univ _)) ?_ f
      show ¬ (ω q.1).Linked (chainRW ω q.2.1 q.2.2.1 q.2.2.2)
      rw [linked_chainRW_iff]
      exact fun hl => hq ⟨⟨q, hl⟩, rfl⟩
    have hsumP : Summable fun x : ConsIdx ω => R x.1.1 Φ (chainProd R x.1.2.1 Φ f) := by
      have hs := ((e.summable_iff).mpr (hsumJ f)).comp_injective Sum.inr_injective
      rw [he] at hs
      exact hs
    have hsumG : Summable fun q : I × Chains ω => R q.1 Φ (chainProd R q.2.1 Φ f) :=
      (Subtype.val_injective.summable_iff hout).mp hsumP
    have hfib : ∀ ι, HasSum (fun j : Chains ω => R ι Φ (chainProd R j.1 Φ f)) (R ι Φ (T f)) := fun ι => by
      rw [hT]
      exact (R ι Φ).hasSum (hsumJ f).hasSum
    have htsum : ∑' q : I × Chains ω, R q.1 Φ (chainProd R q.2.1 Φ f) = Rop (T f) := by
      rw [hsumG.tsum_prod' fun ι => (hfib ι).summable]
      rw [show (fun ι => ∑' j : Chains ω, R ι Φ (chainProd R j.1 Φ f)) = fun ι => R ι Φ (T f) from
        funext fun ι => (hfib ι).tsum_eq]
      exact (hexp (T f)).tsum_eq
    have h2 : HasSum (fun x : ConsIdx ω => R x.1.1 Φ (chainProd R x.1.2.1 Φ f)) (Rop (T f)) := by
      rw [← htsum]
      exact (Subtype.val_injective.hasSum_iff hout).mpr hsumG.hasSum
    have hsplit : HasSum (fun j : Chains ω => chainProd R j.1 Φ f) (Rop f + Rop (T f)) := by
      rw [← e.hasSum_iff, he]
      exact HasSum.sum h1 h2
    calc T f = ∑' j : Chains ω, chainProd R j.1 Φ f := hT f
      _ = Rop f + Rop (T f) := (hsumJ f).hasSum.unique hsplit
  have hright : (ContinuousLinearMap.id ℂ E - Rop).comp (ContinuousLinearMap.id ℂ E + T) =
      ContinuousLinearMap.id ℂ E := by
    ext f
    have hk := hkey f
    rw [ContinuousLinearMap.comp_apply]
    change f + T f - Rop (f + T f) = f
    rw [map_add]
    calc f + T f - (Rop f + Rop (T f)) = f + (T f - (Rop f + Rop (T f))) := by abel
      _ = f := by rw [← hk, sub_self, add_zero]
  -- in finite dimension a right inverse is a left inverse
  have hleft : (ContinuousLinearMap.id ℂ E + T).comp (ContinuousLinearMap.id ℂ E - Rop) =
      ContinuousLinearMap.id ℂ E := by
    have hl : ((ContinuousLinearMap.id ℂ E - Rop : E →L[ℂ] E) : E →ₗ[ℂ] E) *
        ((ContinuousLinearMap.id ℂ E + T : E →L[ℂ] E) : E →ₗ[ℂ] E) = 1 := by
      ext f
      exact congrArg (fun A : E →L[ℂ] E => A f) hright
    have hr := mul_eq_one_comm.mp hl
    ext f
    exact LinearMap.congr_fun hr f
  refine ⟨ContinuousLinearMap.id ℂ E + T, hright, hleft, fun f => ?_⟩
  have hf : (ContinuousLinearMap.id ℂ E + T - ContinuousLinearMap.id ℂ E) f =
      ∑' j : Chains ω, chainProd R j.1 Φ f := by
    rw [add_sub_cancel_left, hT]
  rw [hf]
  exact (hsumJ f).hasSum

end Series

/-- **`lem:walk-expansion-product`** (core l. 9780): (i) by `prod_unlinked`, `prod_family`, `prod_expansion`; (ii) by
`chain_family` and `chain_expansion`. -/
theorem walk_expansion_product (G : GaugeGroup N) : WalkExpansionProductStatement G hD RW := by
  intro _ hsep RM
  refine ⟨?_, ?_⟩
  · intro E₁ E₂ E₃ _ _ _ _ _ _ _ _ _ κ₁ κ₂ κ₃ hκ₁ hκ₂ hκ₃ 𝔔 B B' p p' δ I I' ω b K ω' b' K' hK hK' hδ hr1 hp' c
    exact ⟨fun ι ι' Φ hΦ hnl => prod_unlinked hK hK' hκ₃ ι ι' Φ hΦ hnl, fun q => RWalk.compose q.2,
      fun q => rfl, prod_family hsep hK hK' hκ₁ hκ₂ hδ hr1 hp', fun Φ Kop Kop' hΦ hexp hexp' =>
        prod_expansion hsep hK hK' hκ₁ hκ₂ hκ₃ hδ hr1 hp' Φ Kop Kop' hΦ hexp hexp'⟩
  · intro E _ _ _ κ hκ 𝔔 θ δ I ω b R hRf hδ hr1 c' hsmall J prod
    exact ⟨fun j => chainRW ω j.1 j.2.1 j.2.2, fun j => rfl, chain_family hRf hκ hδ hr1 hsep hsmall,
      fun Φ Rop hΦ hexp => chain_expansion hRf hκ hδ hr1 hsep hsmall Φ Rop hΦ hexp⟩

end WalkFamilies
end CoreLean

end
