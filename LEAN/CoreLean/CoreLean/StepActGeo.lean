/-
The geometry of `lem:activity-sum` of BALABAN_CORE.tex at the step (`eq:activity-sum-geometry`) and the sum over the
pairs `(𝐃, P)`.

* `size_le`: `d_{n+1}(Z; 𝐂') ≤ ½Σ_{Y ∈ 𝐃}d_n(Y) + 13#𝐃 + 26#P + 3#(Z ∖ Z'_0) + 3#𝐂` for a polymer `Z ⊇ Z'_0`, `Z_0` the
  union of the domains of `𝐃`, of the connected sets of `𝐂`, and of the cubes at the ends of the bonds of `P`. The core
  joins the components of `Z_0`; here the pieces `Y'_3`, `C'_3`, and the pieces of the ends are joined directly by
  `lem:contracted-geometry`(iv), which gives smaller constants than the core's `15`, `314`.
* `pair_sum_le`, `pair_sum_sub_le`: the sum over the pairs of the products of the weights.
-/
module

public import CoreLean.ContractedThree
public import CoreLean.ActivitySumArith
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite
public import CoreLean.StepActData

@[expose] public section

open Set Real MeasureTheory
open scoped Classical

noncomputable section

namespace CoreLean

namespace Contracted.Grid

lemma tilde_biUnion {g : Grid} {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → Finset g.Idx) :
    tilde (s.biUnion f) = s.biUnion fun i => tilde (f i) := by
  ext c
  simp only [tilde, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
  constructor
  · rintro ⟨d, ⟨i, hi, hd⟩, ht⟩; exact ⟨i, hi, d, hd, ht⟩
  · rintro ⟨i, hi, d, hd, ht⟩; exact ⟨d, ⟨i, hi, hd⟩, ht⟩

lemma prime_biUnion {g : Grid} {h n' : ℕ} (hn : g.n = (2 * h + 1) * n') {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (f : ι → Finset g.Idx) : prime hn (s.biUnion f) = s.biUnion fun i => prime hn (f i) := by
  unfold prime
  rw [tilde_biUnion, Finset.biUnion_image]

/-- `d(X; X) = 0` for a connected `X`. -/
lemma d_self {g : Grid} {X : Finset g.Idx} (hX : g.Conn X) : g.d X X = 0 := by
  obtain ⟨S, hS⟩ := exists_adm (g := g) hX (Finset.Subset.refl X)
  have h0 : g.cost X S = 0 := Finset.sum_eq_zero fun σ hσ => by
    unfold lenOut
    have e : {θ ∈ Icc (0 : ℝ) 1 | proj g.s g.N (σ.1 + θ • σ.2) ∉ g.cubes X} = ∅ := by
      refine eq_empty_iff_forall_notMem.2 fun θ hθ => hθ.2 (hS.1 σ hσ ⟨θ, hθ.1, rfl⟩)
    rw [e, measure_empty, ENNReal.toReal_zero, mul_zero]
  have h1 := a_mul_d_le hS
  rw [h0] at h1
  have h2 := d_nonneg (g := g) X X
  have h3 : g.d X X ≤ 0 := by
    by_contra hcon
    exact absurd h1 (not_le.2 (mul_pos g.ha (not_le.1 hcon)))
  exact le_antisymm h3 h2

end Contracted.Grid

namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkBridge WalkLocal PartitionUnity MultiscaleAverages
  RetainedGauge RetainedUnit SequenceOperators CompressedInverse ConcretePairing RetainedSmallField ComplexGauss
  ConjAlgebra ActStep Contracted Contracted.Grid

variable (S : SeqDom) {n : ℕ} (hj : n + 1 ≤ S.k)

/-- `point_piece` with any description of the period. -/
lemma point_piece' (g : Grid) {h n' : ℕ} (hn : g.n = (2 * h + 1) * n') (hh : 4 ≤ h) {p : ℝ} (hp : g.s * g.N = p)
    {x : Tor p} {E : Finset g.Idx}
    (hE : ∀ c ∈ E, x ∈ cell g.a (fun ν => ((g.a * ((c ν).val : ℝ) : ℝ) : AddCircle p))) (hne : E.Nonempty) :
    (coarse g h n' hn).Conn (prime hn (tilde (tilde E))) ∧
      ((2 * h + 1 : ℕ) : ℝ) * (coarse g h n' hn).d (prime hn (tilde (tilde E))) ∅ ≤ 486 := by
  subst hp
  exact point_piece hh hE hne

lemma coarseSet_biUnion {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → Finset (scaleGrid S n).Idx) :
    coarseSet S hj (s.biUnion f) = s.biUnion fun i => coarseSet S hj (f i) := by
  unfold coarseSet
  rw [tilde_biUnion, tilde_biUnion]
  exact prime_biUnion _ s _

/-- The linear size of `π_{n+1}` is that of the coarser grid of `π_n`. -/
lemma d_next (X D : Finset (scaleGrid S (n + 1)).Idx) : (scaleGrid S (n + 1)).d X D =
    (coarse (scaleGrid S n) (hS S) (scaleCells S (n + 1)) (scaleCells_succ S hj)).d X D :=
  d_congr _ _ _ _ _ _ _ _ _ _ _ _ _ (gridSide_succ S n) ((scale_period S hj).trans (scale_period S (by omega)).symm) X D

/-- The cubes of `π_n` which contain the point `x`. -/
def cubesAt (n : ℕ) (x : Tor (ellT S.L S.mT)) : Finset (scaleGrid S n).Idx :=
  Finset.univ.filter fun c => x ∈ cell (gridSide S (S.L ^ S.mM) n) (gctr S n c)

lemma cubesAt_nonempty {n : ℕ} (hn : n ≤ S.k) (x : Tor (ellT S.L S.mT)) : (cubesAt S n x).Nonempty := by
  obtain ⟨y, hy, hxy⟩ := cells_cover (gridSide_pos S S.mM n) x
  obtain ⟨C, rfl⟩ := exists_gctr S hn hy
  exact ⟨C, Finset.mem_filter.2 ⟨Finset.mem_univ _, hxy⟩⟩

variable {S}

lemma L_ge_49 (hL : 49 ≤ S.L) : (49 : ℝ) ≤ ((2 * hS S + 1 : ℕ) : ℝ) ∧ 4 ≤ hS S := by
  rw [← SequenceAverages.L_eq S] at *
  refine ⟨by exact_mod_cast hL, ?_⟩
  have := SequenceAverages.L_eq S
  omega

/-- The piece of a domain: `d_{n+1}(Y'_3) ≤ ½d_n(Y) + 10`. -/
theorem piece_dom (hL : 49 ≤ S.L) {Y : Finset (scaleGrid S n).Idx} (hY : (scaleGrid S n).Conn Y) :
    (scaleGrid S (n + 1)).Conn (coarseSet S hj Y) ∧
      (scaleGrid S (n + 1)).d (coarseSet S hj Y) ∅ ≤ 1 / 2 * dn Y + 10 := by
  obtain ⟨hL1, hh⟩ := L_ge_49 hL
  refine ⟨conn_prime (hn := scaleCells_succ S hj) (conn_tilde (conn_tilde hY)), ?_⟩
  rw [d_next S hj]
  have h1 := contracted_iii_three (hn := scaleCells_succ S hj) hh hY
  have h2 := d_nonneg (g := scaleGrid S n) Y ∅
  obtain ⟨L, hLd⟩ : ∃ L : ℝ, L = ((2 * hS S + 1 : ℕ) : ℝ) := ⟨_, rfl⟩
  rw [← hLd] at h1 hL1
  have hL0 : 0 < L := by linarith only [hL1]
  have h3 : 1 + 972 / L ≤ L * (1 / 2) := by
    have : 972 / L ≤ 20 := by rw [div_le_iff₀ hL0]; linarith only [hL1]
    linarith only [this, hL1]
  have h4 := mul_le_mul_of_nonneg_right h3 h2
  refine le_of_mul_le_mul_left (h1.trans ?_) hL0
  have h5 : L * (1 / 2 * dn Y + 10) = L * (1 / 2) * dn Y + 10 * L := by ring
  rw [h5]
  exact add_le_add h4 (by linarith only [hL1])

/-- The piece of a point: `d_{n+1} ≤ 10`. -/
theorem piece_pt (hL : 49 ≤ S.L) (x : Tor (ellT S.L S.mT)) :
    (scaleGrid S (n + 1)).Conn (coarseSet S hj (cubesAt S n x)) ∧
      (scaleGrid S (n + 1)).d (coarseSet S hj (cubesAt S n x)) ∅ ≤ 10 := by
  obtain ⟨hL1, hh⟩ := L_ge_49 hL
  have h1 := point_piece' (scaleGrid S n) (scaleCells_succ S hj) hh (scaleGrid_period S (by omega : n ≤ S.k))
    (x := x) (E := cubesAt S n x) (fun c hc => (Finset.mem_filter.1 hc).2) (cubesAt_nonempty S (by omega) x)
  refine ⟨h1.1, ?_⟩
  rw [d_next S hj]
  refine le_of_mul_le_mul_left (h1.2.trans ?_) (by linarith only [hL1] : (0 : ℝ) < ((2 * hS S + 1 : ℕ) : ℝ))
  linarith only [hL1]

/-- The cubes at the ends of the bonds of `P`. -/
def endCubes (P : Finset (Bd S n)) : Finset (scaleGrid S n).Idx :=
  Finset.univ.filter fun c => ∃ b ∈ P, levelPoint S n b.2 ∈ cell (gridSide S (S.L ^ S.mM) n) (gctr S n c) ∨
    levelPoint S n (b.2 + unit _ b.1) ∈ cell (gridSide S (S.L ^ S.mM) n) (gctr S n c)

lemma card_endCubes_le (hj : n + 1 ≤ S.k) (P : Finset (Bd S n)) : ((endCubes P).card : ℝ) ≤ 2 ^ 9 * P.card := by
  classical
  have h1 : endCubes P ⊆ P.biUnion fun b => cubesAt S n (levelPoint S n b.2) ∪
      cubesAt S n (levelPoint S n (b.2 + unit _ b.1)) := fun c hc => by
    obtain ⟨-, b, hb, h⟩ := Finset.mem_filter.1 hc
    refine Finset.mem_biUnion.2 ⟨b, hb, Finset.mem_union.2 ?_⟩
    exact h.imp (fun h => Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩) fun h => Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩
  have h2 : ∀ x, (cubesAt S n x).card ≤ 2 ^ 8 := fun x =>
    card_cells_at (gridSide_pos S S.mM n) (scale_period S (by omega)) x
  have h3 : (endCubes P).card ≤ P.card * 2 ^ 9 := by
    refine (Finset.card_le_card h1).trans (Finset.card_biUnion_le_card_mul _ _ _ fun b _ => ?_)
    refine (Finset.card_union_le _ _).trans ?_
    have := h2 (levelPoint S n b.2)
    have := h2 (levelPoint S n (b.2 + unit _ b.1))
    omega
  have h4 : ((endCubes P).card : ℝ) ≤ ((P.card * 2 ^ 9 : ℕ) : ℝ) := by exact_mod_cast h3
  refine h4.trans (le_of_eq ?_)
  push_cast; ring

/-- **`eq:activity-sum-geometry`**, relative to the set `𝐂'` of connected sets of cubes. -/
theorem size_le (hL : 49 ≤ S.L) {Z : Finset (scaleGrid S (n + 1)).Idx} (hZ : (scaleGrid S (n + 1)).Conn Z)
    (DD CC : Finset (Finset (scaleGrid S n).Idx)) (hDD : ∀ Y ∈ DD, (scaleGrid S n).Conn Y)
    (hCC : ∀ Y ∈ CC, (scaleGrid S n).Conn Y) (P : Finset (Bd S n)) {Z₀ : Finset (scaleGrid S n).Idx}
    (hZ₀ : Z₀ = (DD.biUnion id ∪ CC.biUnion id) ∪ endCubes P) (hsub : coarseSet S hj Z₀ ⊆ Z) :
    (scaleGrid S (n + 1)).d Z (coarseSet S hj (CC.biUnion id)) ≤ 1 / 2 * ∑ Y ∈ DD, dn Y + 13 * DD.card +
      26 * P.card + 3 * (Z \ coarseSet S hj Z₀).card + 3 * CC.card := by
  classical
  obtain ⟨X, hX⟩ : ∃ X : (DD ⊕ CC) ⊕ (P ⊕ P) → Finset (scaleGrid S n).Idx, X = Sum.elim (Sum.elim (fun Y => Y.1) fun Y => Y.1)
    (Sum.elim (fun b => cubesAt S n (levelPoint S n b.1.2)) fun b => cubesAt S n (levelPoint S n (b.1.2 + unit _ b.1.1))) :=
    ⟨_, rfl⟩
  obtain ⟨Di, hDi⟩ : ∃ Di : (DD ⊕ CC) ⊕ (P ⊕ P) → Finset (scaleGrid S (n + 1)).Idx,
    Di = Sum.elim (Sum.elim (fun _ => ∅) fun Y => coarseSet S hj Y.1) (fun _ => ∅) := ⟨_, rfl⟩
  have hU : Z₀ = Finset.univ.biUnion X := by
    rw [hZ₀, hX]
    ext c
    simp only [Finset.mem_union, Finset.mem_biUnion, id, Finset.mem_univ, true_and, Sum.exists, Sum.elim_inl, Sum.elim_inr,
      Subtype.exists, endCubes, cubesAt, Finset.mem_filter, exists_prop, ← exists_or, ← and_or_left]
  have hUD : coarseSet S hj (CC.biUnion id) = Finset.univ.biUnion Di := by
    rw [coarseSet_biUnion, hDi]
    ext c
    simp only [Finset.mem_biUnion, id, Finset.mem_univ, true_and, Sum.exists, Sum.elim_inl, Sum.elim_inr,
      Subtype.exists, exists_prop, Finset.notMem_empty, exists_false, or_false, false_or]
  have hU' : coarseSet S hj Z₀ = Finset.univ.biUnion fun i => coarseSet S hj (X i) := by
    rw [hU, coarseSet_biUnion]
  have hconn : ∀ i, (scaleGrid S (n + 1)).Conn (coarseSet S hj (X i)) := by
    rw [hX]
    rintro ((Y | Y) | (b | b))
    · exact (piece_dom hj hL (hDD _ Y.2)).1
    · exact (piece_dom hj hL (hCC _ Y.2)).1
    · exact (piece_pt hj hL _).1
    · exact (piece_pt hj hL _).1
  have hDX : ∀ i, Di i ⊆ coarseSet S hj (X i) := by
    rw [hX, hDi]
    rintro ((Y | Y) | (b | b))
    · exact Finset.empty_subset _
    · exact Finset.Subset.refl _
    · exact Finset.empty_subset _
    · exact Finset.empty_subset _
  have h1 := contracted_iv (g := scaleGrid S (n + 1)) hZ (fun i => coarseSet S hj (X i)) hconn
    (fun i => (Finset.subset_biUnion_of_mem (fun i => coarseSet S hj (X i)) (Finset.mem_univ i)).trans (hU' ▸ hsub)) Di hDX
  rw [← hU', ← hUD] at h1
  have h2 : ((Finset.univ.filter fun i => Di i = ∅).card : ℝ) + (Finset.univ.filter fun i => (Di i).Nonempty).card =
      DD.card + CC.card + (P.card + P.card) := by
    have e := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset ((DD ⊕ CC) ⊕ (P ⊕ P)))) (fun i => Di i = ∅)
    have e' : (Finset.univ.filter fun i => (Di i).Nonempty) = Finset.univ.filter fun i => ¬ Di i = ∅ :=
      Finset.filter_congr fun i _ => Finset.nonempty_iff_ne_empty
    rw [e']
    have e3 : Fintype.card ((DD ⊕ CC) ⊕ (P ⊕ P)) = DD.card + CC.card + (P.card + P.card) := by
      simp only [Fintype.card_sum, Fintype.card_coe]
    rw [Finset.card_univ, e3] at e
    exact_mod_cast e
  have h3 : ∑ i, (scaleGrid S (n + 1)).d (coarseSet S hj (X i)) (Di i) ≤
      (1 / 2 * ∑ Y ∈ DD, dn Y + 10 * DD.card) + (10 * P.card + 10 * P.card) := by
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type, hX, hDi]
    simp only [Sum.elim_inl, Sum.elim_inr]
    have s1 : ∑ Y : DD, (scaleGrid S (n + 1)).d (coarseSet S hj Y.1) ∅ ≤ 1 / 2 * ∑ Y ∈ DD, dn Y + 10 * DD.card := by
      refine (Finset.sum_le_sum fun Y _ => (piece_dom hj hL (hDD _ Y.2)).2).trans (le_of_eq ?_)
      rw [Finset.sum_coe_sort DD fun Y => 1 / 2 * dn Y + 10, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
        nsmul_eq_mul, mul_comm (DD.card : ℝ)]
    have s2 : ∑ Y : CC, (scaleGrid S (n + 1)).d (coarseSet S hj Y.1) (coarseSet S hj Y.1) = 0 :=
      Finset.sum_eq_zero fun Y _ => d_self (piece_dom hj hL (hCC _ Y.2)).1
    have s3 : ∀ f : P → Tor (ellT S.L S.mT), ∑ b : P, (scaleGrid S (n + 1)).d (coarseSet S hj (cubesAt S n (f b))) ∅ ≤
        10 * P.card := fun f => by
      refine (Finset.sum_le_sum fun b _ => (piece_pt hj hL (f b)).2).trans (le_of_eq ?_)
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul, mul_comm]
    have s4 := s3 fun b => levelPoint S n b.1.2
    have s5 := s3 fun b => levelPoint S n (b.1.2 + unit _ b.1.1)
    rw [s2]
    linarith only [s1, s4, s5]
  rw [h2] at h1
  linarith only [h1, h3]

/-! ### The sum over the pairs -/

/-- The cubes of `π_n` in the union `Z` of cubes of `π_{n+1}`. -/
def fineSet (Z : Finset (scaleGrid S (n + 1)).Idx) : Finset (scaleGrid S n).Idx :=
  Finset.univ.filter fun c => K (scaleCells_succ S hj) c ∈ Z

lemma card_fineSet_le (Z : Finset (scaleGrid S (n + 1)).Idx) : ((fineSet hj Z).card : ℝ) ≤ (S.L : ℝ) ^ (4 : ℕ) * Z.card := by
  classical
  have h := Finset.card_le_mul_card_image_of_maps_to (s := fineSet hj Z) (t := Z) (f := K (scaleCells_succ S hj))
    (fun c hc => (Finset.mem_filter.1 hc).2) ((2 * hS S + 1) ^ 4) fun C _ =>
      (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ _))).trans (card_K_fiber_le C)
  rw [← SequenceAverages.L_eq S] at h
  exact_mod_cast h

lemma subset_fineSet {Z₀ : Finset (scaleGrid S n).Idx} {Z : Finset (scaleGrid S (n + 1)).Idx} (h : coarseSet S hj Z₀ ⊆ Z) :
    Z₀ ⊆ fineSet hj Z := fun _ hc =>
  Finset.mem_filter.2 ⟨Finset.mem_univ _, h (K_mem_prime (subset_tilde _ (subset_tilde _ hc)))⟩

/-- `eq:domain-sum` over the domains in `Z`. -/
theorem dom_sum_fine {ρ : ℝ} (hρ : 2 ^ 9 * (6 * Real.log 2 + 1) ≤ ρ) (F : Finset (scaleGrid S n).Idx)
    (D : Finset (Finset (scaleGrid S n).Idx)) (hD : ∀ Y ∈ D, (scaleGrid S n).Conn Y ∧ Y ⊆ F) :
    ∑ Y ∈ D, Real.exp (-ρ * dn Y) ≤ F.card * PolymerGrid.D7 := by
  classical
  have hs : 0 < gridSide S (S.L ^ S.mM) n := gridSide_pos S S.mM n
  have h1 : ∀ Y ∈ D, Real.exp (-ρ * dn Y) ≤ ∑ c ∈ F, if c ∈ Y then Real.exp (-ρ * dn Y) else 0 := fun Y hY => by
    obtain ⟨c, hc⟩ := Conn.nonempty (hD Y hY).1
    refine le_trans (le_of_eq ?_) (Finset.single_le_sum (f := fun c => if c ∈ Y then Real.exp (-ρ * dn Y) else 0)
      (fun c _ => ?_) ((hD Y hY).2 hc))
    · exact (ite_eq_left hc).symm
    · show 0 ≤ if c ∈ Y then Real.exp (-ρ * dn Y) else 0
      split_ifs
      · exact (Real.exp_pos _).le
      · exact le_rfl
  refine (Finset.sum_le_sum h1).trans ?_
  rw [Finset.sum_comm]
  have h2 : ∀ c ∈ F, (∑ Y ∈ D, if c ∈ Y then Real.exp (-ρ * dn Y) else 0) ≤ PolymerGrid.D7 := fun c _ => by
    have h3 : ∀ 𝓕 : Finset (Finset (scaleGrid S n).Idx), (∀ Y ∈ 𝓕, c ∈ Y ∧ (scaleGrid S n).Conn Y) →
        ∑ Y ∈ 𝓕, Real.exp (-ρ * dn Y) ≤ PolymerGrid.D7 := fun 𝓕 h𝓕 => by
      rw [PolymerGrid.D7_eq]
      have h4 := finset_domain_sum (N := scaleCells S n) hs hρ c 𝓕 h𝓕
      have h5 : ∀ Y : Finset (scaleGrid S n).Idx, dn Y = size (gridSide S (S.L ^ S.mM) n) (scaleCells S n) Y :=
        fun Y => Contracted.Grid.d_empty_eq_size _ _ hs Y
      simp only [h5]
      exact h4
    rw [← Finset.sum_filter]
    exact h3 _ fun Y hY => ⟨(Finset.mem_filter.1 hY).2, (hD Y (Finset.mem_filter.1 hY).1).1⟩
  refine (Finset.sum_le_sum h2).trans (le_of_eq ?_)
  rw [Finset.sum_const, nsmul_eq_mul]

/-- `#(X) ≤ 2⁹(1 + d_j(X))`. -/
lemma card_le_dn {j : ℕ} {X : Finset (scaleGrid S j).Idx} (hX : (scaleGrid S j).Conn X) :
    (X.card : ℝ) ≤ 2 ^ 9 * (1 + (scaleGrid S j).d X ∅) := by
  have h1 := card_le_size (N := scaleCells S j) (gridSide_pos S S.mM j) hX
  have h2 : (scaleGrid S j).d X ∅ = size (gridSide S (S.L ^ S.mM) j) (scaleCells S j) X :=
    Contracted.Grid.d_empty_eq_size _ _ (gridSide_pos S S.mM j) X
  rw [← h2] at h1
  have h3 := d_nonneg (g := scaleGrid S j) X ∅
  refine h1.trans ?_
  linarith only [h3]

/-- The number `W` of the sum over the pairs in `Z`. -/
def pairW (S : SeqDom) (a wP nZ : ℝ) : ℝ :=
  (a * ((S.L : ℝ) ^ (4 : ℕ) * PolymerGrid.D7) + 8 * ((S.L : ℝ) * (S.L : ℝ) ^ S.mM) ^ (4 : ℕ) * wP) * nZ

/-- **The sum over the pairs `(𝐃, P)` of the products of the weights**, in `Z`: at most `e^W`, and at most `We^W` without
the pair `(∅, ∅)`. -/
theorem pair_sum_le (hM : 6 ≤ (S.L : ℝ) ^ S.mM) {Sb : Set (Bd S n)} {ρ a wP : ℝ} (hρ : 2 ^ 9 * (6 * Real.log 2 + 1) ≤ ρ)
    (ha : 0 ≤ a) (hwP : 0 ≤ wP) (Z : Finset (scaleGrid S (n + 1)).Idx)
    (Q : Finset (Finset (Finset (scaleGrid S n).Idx) × Finset (Bd S n)))
    (hQ : ∀ p ∈ Q, (∀ Y ∈ p.1, (scaleGrid S n).Conn Y ∧ Y ⊆ fineSet hj Z) ∧ ∀ b ∈ p.2, b ∈ S₀ S n Sb (fineSet hj Z)) :
    ∑ p ∈ Q, wP ^ p.2.card * ∏ Y ∈ p.1, (a * Real.exp (-ρ * dn Y)) ≤ Real.exp (pairW S a wP Z.card) ∧
    ((∅, ∅) ∉ Q → ∑ p ∈ Q, wP ^ p.2.card * ∏ Y ∈ p.1, (a * Real.exp (-ρ * dn Y)) ≤
      pairW S a wP Z.card * Real.exp (pairW S a wP Z.card)) := by
  classical
  obtain ⟨𝒴, h𝒴⟩ : ∃ 𝒴 : Finset (Finset (scaleGrid S n).Idx),
    𝒴 = Finset.univ.filter fun Y => (scaleGrid S n).Conn Y ∧ Y ⊆ fineSet hj Z := ⟨_, rfl⟩
  obtain ⟨ℬ, hℬ⟩ : ∃ ℬ : Finset (Bd S n), ℬ = Finset.univ.filter fun b => b ∈ S₀ S n Sb (fineSet hj Z) := ⟨_, rfl⟩
  obtain ⟨f, hf⟩ : ∃ f : Finset (Finset (scaleGrid S n).Idx) × Finset (Bd S n) → ℝ,
    f = fun p => wP ^ p.2.card * ∏ Y ∈ p.1, (a * Real.exp (-ρ * dn Y)) := ⟨_, rfl⟩
  have hf0 : ∀ p, 0 ≤ f p := fun p => by
    rw [hf]; exact mul_nonneg (pow_nonneg hwP _) (Finset.prod_nonneg fun Y _ => mul_nonneg ha (Real.exp_pos _).le)
  have hsub : Q ⊆ 𝒴.powerset ×ˢ ℬ.powerset := fun p hp => by
    refine Finset.mem_product.2 ⟨Finset.mem_powerset.2 fun Y hY => ?_, Finset.mem_powerset.2 fun b hb => ?_⟩
    · rw [h𝒴]; exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (hQ p hp).1 Y hY⟩
    · rw [hℬ]; exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (hQ p hp).2 b hb⟩
  have hF := card_fineSet_le hj Z
  have hM4 : 0 < ((S.L : ℝ) ^ S.mM) ^ (4 : ℕ) := by positivity
  -- the sum over all the pairs
  have hall : ∑ p ∈ 𝒴.powerset ×ˢ ℬ.powerset, f p ≤ Real.exp (pairW S a wP Z.card) := by
    have e1 : ∑ p ∈ 𝒴.powerset ×ˢ ℬ.powerset, f p =
        (∏ _b ∈ ℬ, (1 + wP)) * ∏ Y ∈ 𝒴, (1 + a * Real.exp (-ρ * dn Y)) := by
      rw [Finset.prod_one_add, Finset.prod_one_add, Finset.sum_product, Finset.sum_comm, Finset.sum_mul_sum, hf]
      refine Finset.sum_congr rfl fun P _ => Finset.sum_congr rfl fun D _ => ?_
      show wP ^ P.card * _ = (∏ _b ∈ P, wP) * _
      rw [Finset.prod_const]
    have hb : ∀ (ι : Type) (s : Finset ι) (w : ι → ℝ), (∀ i, 0 ≤ w i) → ∏ i ∈ s, (1 + w i) ≤ Real.exp (∑ i ∈ s, w i) :=
      fun ι s w hw => by
        rw [Real.exp_sum]
        refine Finset.prod_le_prod₀ (fun i _ => by linarith only [hw i]) fun i _ => ?_
        have := Real.add_one_le_exp (w i); linarith only [this]
    have e2 := hb _ ℬ (fun _ => wP) fun _ => hwP
    have e3 := hb _ 𝒴 (fun Y => a * Real.exp (-ρ * dn Y)) fun _ => mul_nonneg ha (Real.exp_pos _).le
    rw [e1]
    refine (mul_le_mul e2 e3 (Finset.prod_nonneg fun Y _ => by positivity) (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have e4 : ∑ _b ∈ ℬ, wP ≤ 8 * ((S.L : ℝ) * (S.L : ℝ) ^ S.mM) ^ (4 : ℕ) * wP * Z.card := by
      rw [Finset.sum_const, nsmul_eq_mul]
      have c1 := card_S₀_le S (by omega : n ≤ S.k) hM Sb (fineSet hj Z)
      rw [← hℬ] at c1
      have c2 := c1.trans (mul_le_mul_of_nonneg_left hF (by positivity))
      refine (mul_le_mul_of_nonneg_right c2 hwP).trans (le_of_eq ?_)
      rw [mul_pow]; ring
    have e5 : ∑ Y ∈ 𝒴, a * Real.exp (-ρ * dn Y) ≤ a * ((S.L : ℝ) ^ (4 : ℕ) * PolymerGrid.D7) * Z.card := by
      rw [← Finset.mul_sum]
      have c1 := dom_sum_fine hρ (fineSet hj Z) 𝒴 fun Y hY => by rw [h𝒴] at hY; exact (Finset.mem_filter.1 hY).2
      have c2 := c1.trans (mul_le_mul_of_nonneg_right hF PolymerGrid.D7_pos.le)
      refine (mul_le_mul_of_nonneg_left c2 ha).trans (le_of_eq ?_)
      ring
    unfold pairW
    rw [add_mul]
    linarith only [e4, e5]
  have hQf : ∑ p ∈ Q, wP ^ p.2.card * ∏ Y ∈ p.1, (a * Real.exp (-ρ * dn Y)) = ∑ p ∈ Q, f p := by rw [hf]
  rw [hQf]
  refine ⟨(Finset.sum_le_sum_of_subset_of_nonneg hsub fun p _ _ => hf0 p).trans hall, fun hne => ?_⟩
  have hmem : ((∅ : Finset (Finset (scaleGrid S n).Idx)), (∅ : Finset (Bd S n))) ∈ 𝒴.powerset ×ˢ ℬ.powerset :=
    Finset.mem_product.2 ⟨Finset.empty_mem_powerset _, Finset.empty_mem_powerset _⟩
  have h1 : ∑ p ∈ Q, f p ≤ ∑ p ∈ (𝒴.powerset ×ˢ ℬ.powerset).erase (∅, ∅), f p :=
    Finset.sum_le_sum_of_subset_of_nonneg (fun p hp => Finset.mem_erase.2 ⟨fun h => hne (h ▸ hp), hsub hp⟩) fun p _ _ => hf0 p
  have h2 := Finset.add_sum_erase _ f hmem
  have h3 : f (∅, ∅) = 1 := by rw [hf]; simp
  have hW0 : 0 ≤ pairW S a wP Z.card := by
    unfold pairW
    have := PolymerGrid.D7_pos
    positivity
  have h4 := (ActivitySumArith.prod_sub_one_le ({0} : Finset ℕ) (fun _ => pairW S a wP Z.card) fun _ => hW0).2
  rw [Finset.sum_singleton] at h4
  linarith only [h1, h2, h3, h4, hall]

end WalkFamilies
end CoreLean

end
