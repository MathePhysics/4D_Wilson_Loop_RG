/-
`lem:marked-activity` of BALABAN_CORE.tex at the step.

* `size_le_comps`: the linear size of a union `Z ⊇ Z'_0`, not necessarily connected, relative to `𝐂'`
  (`eq:marked-activity-geometry`), the sum over the components of `Z`, each piece lying in one of them.
* `epsM`: the number `ε_M`, with `e^{(1 + θ)#(Z_0)}` in the bound of the terms; the core's number is that with `θ = 1`.
* `markSum_le`: the bound `eq:marked-activity-bound` for the sum over the pairs of functions with the bound of
  `eq:activity-term-general`; `actHc_mark_le`: for the activities with a source, `actH_mark_le`: for `𝖧_{𝔊'}(M)`.
The marked polymer `M` enters through one property: every component of `M` contains a cube of `D'`.
-/
module

public import CoreLean.ContractedComps
public import CoreLean.MarkedActivityArith
public import CoreLean.StepActH

@[expose] public section

open Set MeasureTheory Filter
open scoped Classical Matrix Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkBridge WalkLocal PartitionUnity MultiscaleAverages
  RetainedGauge RetainedUnit SequenceOperators CompressedInverse ConcretePairing RetainedSmallField ComplexGauss
  ConjAlgebra ActStep Contracted Contracted.Grid

/-- **`eq:marked-activity-geometry`**, relative to the set `𝐂'` of connected sets of cubes. -/
theorem size_le_comps {S : SeqDom} {n : ℕ} (hj : n + 1 ≤ S.k) (hL : 49 ≤ S.L) (Z : Finset (scaleGrid S (n + 1)).Idx)
    (DD CC : Finset (Finset (scaleGrid S n).Idx)) (hDD : ∀ Y ∈ DD, (scaleGrid S n).Conn Y)
    (hCC : ∀ Y ∈ CC, (scaleGrid S n).Conn Y) (P : Finset (Bd S n)) {Z₀ : Finset (scaleGrid S n).Idx}
    (hZ₀ : Z₀ = (DD.biUnion id ∪ CC.biUnion id) ∪ endCubes P) (hsub : coarseSet S hj Z₀ ⊆ Z) :
    dRel Z (coarseSet S hj (CC.biUnion id)) ≤ 1 / 2 * ∑ Y ∈ DD, dn Y + 13 * DD.card +
      26 * P.card + 3 * (Z \ coarseSet S hj Z₀).card + 3 * CC.card := by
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
  have hXZ : ∀ i, coarseSet S hj (X i) ⊆ Z := fun i =>
    (Finset.subset_biUnion_of_mem (fun i => coarseSet S hj (X i)) (Finset.mem_univ i)).trans (hU' ▸ hsub)
  -- the component of each piece
  choose φ hφ using fun i => exists_comps (hconn i) (hXZ i)
  have hmem : ∀ C ∈ comps Z, ∀ i, ∀ c ∈ coarseSet S hj (X i), c ∈ C → φ i = C := fun C hC i c hc hcC => by
    by_contra h
    exact Finset.disjoint_left.1 (comps_disjoint (hφ i).1 hC h) ((hφ i).2 hc) hcC
  obtain ⟨f, hf⟩ : ∃ f : (DD ⊕ CC) ⊕ (P ⊕ P) → ℝ, f = fun i => (scaleGrid S (n + 1)).d (coarseSet S hj (X i)) (Di i) + 3 :=
    ⟨_, rfl⟩
  have hC : ∀ C ∈ comps Z, (scaleGrid S (n + 1)).d C (coarseSet S hj (CC.biUnion id) ∩ C) ≤
      ∑ i ∈ Finset.univ.filter (fun i => φ i = C), f i + 3 * ((Z \ coarseSet S hj Z₀) ∩ C).card := fun C hC => by
    have h1 := contracted_iv (g := scaleGrid S (n + 1)) (comps_conn hC)
      (fun i : {i // φ i = C} => coarseSet S hj (X i.1)) (fun i => hconn i.1) (fun i => by have h := (hφ i.1).2; rwa [i.2] at h)
      (fun i => Di i.1) fun i => hDX i.1
    have e1 : (Finset.univ.biUnion fun i : {i // φ i = C} => Di i.1) = coarseSet S hj (CC.biUnion id) ∩ C := by
      rw [hUD]
      ext c
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_inter]
      constructor
      · rintro ⟨i, hc⟩; exact ⟨⟨i.1, hc⟩, i.2 ▸ (hφ i.1).2 (hDX _ hc)⟩
      · rintro ⟨⟨i, hc⟩, hcC⟩; exact ⟨⟨i, hmem C hC i c (hDX _ hc) hcC⟩, hc⟩
    have e2 : (C \ Finset.univ.biUnion fun i : {i // φ i = C} => coarseSet S hj (X i.1)) = (Z \ coarseSet S hj Z₀) ∩ C := by
      rw [hU']
      ext c
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_inter, Finset.mem_sdiff, not_exists]
      constructor
      · rintro ⟨hcC, h⟩; exact ⟨⟨comps_sub hC hcC, fun i hc => h ⟨i, hmem C hC i c hc hcC⟩ hc⟩, hcC⟩
      · rintro ⟨⟨-, h⟩, hcC⟩; exact ⟨hcC, fun i => h i.1⟩
    have e3 : ((Finset.univ.filter fun i : {i // φ i = C} => Di i.1 = ∅).card : ℝ) +
        (Finset.univ.filter fun i : {i // φ i = C} => (Di i.1).Nonempty).card = ∑ _i : {i // φ i = C}, (1 : ℝ) := by
      have e := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset {i // φ i = C})) (fun i => Di i.1 = ∅)
      have e' : (Finset.univ.filter fun i : {i // φ i = C} => (Di i.1).Nonempty) = Finset.univ.filter fun i => ¬ Di i.1 = ∅ :=
        Finset.filter_congr fun i _ => Finset.nonempty_iff_ne_empty
      rw [e', Finset.sum_const, nsmul_eq_mul, mul_one]
      exact_mod_cast e
    rw [e1, e2, e3] at h1
    have e4 : ∑ i ∈ Finset.univ.filter (fun i => φ i = C), f i = ∑ i : {i // φ i = C}, f i.1 :=
      Finset.sum_subtype _ (fun i => by simp) f
    rw [e4, hf, Finset.sum_add_distrib]
    have e5 : ∑ _i : {i // φ i = C}, (3 : ℝ) = 3 * ∑ _i : {i // φ i = C}, (1 : ℝ) := by rw [Finset.mul_sum]; simp
    rw [e5]
    linarith only [h1]
  have h2 := Finset.sum_le_sum hC
  rw [Finset.sum_add_distrib, Finset.sum_fiberwise_of_maps_to (fun i _ => (hφ i).1), ← Finset.mul_sum,
    card_comps Z _ Finset.sdiff_subset] at h2
  have h3 : ∑ i, f i ≤ (1 / 2 * ∑ Y ∈ DD, dn Y + 13 * DD.card + 3 * CC.card) + (13 * P.card + 13 * P.card) := by
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type, hf, hX, hDi]
    simp only [Sum.elim_inl, Sum.elim_inr]
    have s1 : ∑ Y : DD, ((scaleGrid S (n + 1)).d (coarseSet S hj Y.1) ∅ + 3) ≤ 1 / 2 * ∑ Y ∈ DD, dn Y + 13 * DD.card := by
      refine (Finset.sum_le_sum fun Y _ => add_le_add_left (piece_dom hj hL (hDD _ Y.2)).2 3).trans (le_of_eq ?_)
      rw [Finset.sum_coe_sort DD fun Y => 1 / 2 * dn Y + 10 + 3, Finset.sum_add_distrib, Finset.sum_add_distrib,
        ← Finset.mul_sum, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
      ring
    have s2 : ∑ Y : CC, ((scaleGrid S (n + 1)).d (coarseSet S hj Y.1) (coarseSet S hj Y.1) + 3) = 3 * CC.card := by
      rw [Finset.sum_congr rfl fun Y _ => by rw [d_self (piece_dom hj hL (hCC _ Y.2)).1, zero_add], Finset.sum_const,
        Finset.card_univ, Fintype.card_coe, nsmul_eq_mul, mul_comm]
    have s3 : ∀ f : P → Tor (ellT S.L S.mT), ∑ b : P, ((scaleGrid S (n + 1)).d (coarseSet S hj (cubesAt S n (f b))) ∅ + 3) ≤
        13 * P.card := fun f => by
      refine (Finset.sum_le_sum fun b _ => add_le_add_left (piece_pt hj hL (f b)).2 3).trans (le_of_eq ?_)
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
      ring
    have s4 := s3 fun b => levelPoint S n b.1.2
    have s5 := s3 fun b => levelPoint S n (b.1.2 + unit _ b.1.1)
    rw [s2]
    linarith only [s1, s4, s5]
  unfold dRel
  linarith only [h2, h3]

/-- **`ε_M`** of `lem:marked-activity`, for terms with the factor `e^{(1 + θ)#(Z_0)}`. -/
def epsM (cA E₀ εV κ L M w θ : ℝ) : ℝ :=
  4 * L ^ (4 : ℕ) * PolymerGrid.D7 * Real.exp (15 * κ + 2 ^ 9 * (1 + θ) + alp4 cA E₀ M) * (M ^ (8 : ℕ) * εV / cA) +
    8 * (L * M) ^ (4 : ℕ) * Real.exp (390 * κ + 32 * (1 + θ)) * w

variable {N : ℕ} [NeZero N]

section Sum

variable {G : GaugeGroup N} {S : SeqDom} {n : ℕ} (hj : n + 1 ≤ S.k) {Λ : Finset (scaleGrid S (n + 1)).Idx}
  {Sb : Set (Bd S n)}
  {Pr : Type*} [NormedAddCommGroup Pr] [NormedSpace ℂ Pr] {𝓛 : Set Pr} {𝔸 : Type*} [NormedCommRing 𝔸] [NormedAlgebra ℂ 𝔸]
  {Gm : Type*} {κ E₀ εV t : ℝ} (d : FluctData G S n Λ Sb 𝓛 𝔸 Gm κ E₀ εV t)

/-- The union `D^#(𝔊')` of the sets of the marked factors. -/
def FluctData.DS (𝔊' : Finset Gm) : Finset (scaleGrid S n).Idx := 𝔊'.biUnion d.D

omit [NeZero N] in
/-- The number of the cubes of `Z_0`. -/
lemma card_Z0_mark (𝔊' : Finset Gm) {D : Finset (Finset (scaleGrid S n).Idx)} (hD : ∀ Y ∈ D, Meets Λ Y)
    (P : Finset (Bd S n)) : ((d.Z0 𝔊' D P).card : ℝ) ≤ ∑ Y ∈ D, 2 ^ 9 * (1 + dn Y) + 2 ^ 9 * P.card +
      (S.L : ℝ) ^ (4 : ℕ) * (coarseSet S hj (d.DS 𝔊')).card := by
  have h1 : (d.Z0 𝔊' D P).card ≤ (∑ Y ∈ D, Y.card + (d.DS 𝔊').card) + (endCubes P).card := by
    unfold FluctData.Z0 FluctData.Y0
    exact (Finset.card_union_le _ _).trans (Nat.add_le_add_right ((Finset.card_union_le _ _).trans
      (Nat.add_le_add_right Finset.card_biUnion_le _)) _)
  have h2 : ((d.Z0 𝔊' D P).card : ℝ) ≤ (∑ Y ∈ D, (Y.card : ℝ) + (d.DS 𝔊').card) + (endCubes P).card := by exact_mod_cast h1
  have h3 : ((d.DS 𝔊').card : ℝ) ≤ (fineSet hj (coarseSet S hj (d.DS 𝔊'))).card := by
    exact_mod_cast Finset.card_le_card (subset_fineSet hj (Finset.Subset.refl _))
  have h4 := card_fineSet_le hj (coarseSet S hj (d.DS 𝔊'))
  have h5 : ∑ Y ∈ D, (Y.card : ℝ) ≤ ∑ Y ∈ D, 2 ^ 9 * (1 + dn Y) := Finset.sum_le_sum fun Y hY => card_le_dn (hD Y hY).1
  have h6 := card_endCubes_le hj P
  linarith only [h2, h3, h4, h5, h6]

omit [NeZero N] in
/-- The domains of a pair lie in `Z`, and the bonds of `P` have both ends in `Z`. -/
lemma pairs_in {𝔊' : Finset Gm} {Z : Finset (scaleGrid S (n + 1)).Idx} : ∀ p ∈ d.pairs hj 𝔊' Z,
    (∀ Y ∈ p.1, (scaleGrid S n).Conn Y ∧ Y ⊆ fineSet hj Z) ∧ ∀ b ∈ p.2, b ∈ S₀ S n Sb (fineSet hj Z) := fun p hp => by
  obtain ⟨-, hD, hP, hne, hcov⟩ := Finset.mem_filter.1 hp
  have hsub := subset_fineSet hj hcov.1
  refine ⟨fun Y hY => ⟨(hD Y hY).1, Finset.Subset.trans ?_ hsub⟩, fun b hb => ⟨(hP b hb).1, ?_, ?_⟩⟩
  · exact fun c hc => Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_biUnion.2 ⟨Y, hY, hc⟩))
  · obtain ⟨c, hc⟩ := cubesAt_nonempty S (by omega : n ≤ S.k) (levelPoint S n b.2)
    have hc' := (Finset.mem_filter.1 hc).2
    exact mem_iUnion₂.2 ⟨c, hsub (Finset.mem_union_right _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, b, hb, Or.inl hc'⟩)), hc'⟩
  · obtain ⟨c, hc⟩ := cubesAt_nonempty S (by omega : n ≤ S.k) (levelPoint S n (b.2 + unit _ b.1))
    have hc' := (Finset.mem_filter.1 hc).2
    exact mem_iUnion₂.2 ⟨c, hsub (Finset.mem_union_right _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, b, hb, Or.inr hc'⟩)), hc'⟩

/-- **One term**, with `τ = 9κ/10 + 1` and the rate `ρ = 7κ/20 - ½ - 2⁹(1 + θ)` of the domains. -/
theorem mark_term_le {cA K w θ : ℝ} (hcA : 0 < cA) (hεV : 0 < εV) (hM : 0 < (S.L : ℝ) ^ S.mM)
    (hκ : 10 * (2 ^ 9 * (6 * Real.log 2 + 2)) ≤ κ) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 2) (hK : 0 ≤ K) (hw : 0 ≤ w)
    {D : Finset (Finset (scaleGrid S n).Idx)} {P : Finset (Bd S n)} {nZ nD mD dZ nσ : ℝ} (hmD : 0 ≤ mD)
    (hZ₀ : nZ ≤ ∑ Y ∈ D, 2 ^ 9 * (1 + dn Y) + 2 ^ 9 * P.card + (S.L : ℝ) ^ (4 : ℕ) * nD) (hnσ : 0 ≤ nσ)
    (hd : dZ ≤ 1 / 2 * ∑ Y ∈ D, dn Y + 13 * D.card + 26 * P.card + 3 * nσ + 3 * mD) :
    K * w ^ P.card * (∏ Y ∈ D, (4 * Real.exp (alp4 cA E₀ ((S.L : ℝ) ^ S.mM)) / RY cA εV κ ((S.L : ℝ) ^ S.mM) (dn Y))) *
        Real.exp ((1 + θ) * nZ) * Real.exp (-(4 * κ) * nσ) ≤
      K * Real.exp ((1 + θ) * (S.L : ℝ) ^ (4 : ℕ) * nD + 15 * κ * mD) * Real.exp (-((9 / 10 * κ + 1) * dZ)) *
        ((Real.exp (390 * κ + 32 * (1 + θ)) * w) ^ P.card * ∏ Y ∈ D,
          ((4 * Real.exp (alp4 cA E₀ ((S.L : ℝ) ^ S.mM))) * (((S.L : ℝ) ^ S.mM) ^ (8 : ℕ) * εV / cA) *
            Real.exp (15 * κ + 2 ^ 9 * (1 + θ)) * Real.exp (-(7 / 20 * κ - 1 / 2 - 2 ^ 9 * (1 + θ)) * dn Y))) := by
  have hκ1 := kap_ge hκ
  obtain ⟨M, hMd⟩ : ∃ M : ℝ, M = (S.L : ℝ) ^ S.mM := ⟨_, rfl⟩
  obtain ⟨α, hα⟩ : ∃ α : ℝ, α = 4 * Real.exp (alp4 cA E₀ M) := ⟨_, rfl⟩
  have hα0 : 0 < α := by rw [hα]; positivity
  rw [← hMd] at hM ⊢
  rw [← hα]
  obtain ⟨ε₁, hε₁⟩ : ∃ ε₁ : ℝ, ε₁ = M ^ (8 : ℕ) * εV / cA := ⟨_, rfl⟩
  have hε₁0 : 0 < ε₁ := by rw [hε₁]; positivity
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ : ℝ, ℓ = (S.L : ℝ) ^ (4 : ℕ) := ⟨_, rfl⟩
  rw [← hℓ] at hZ₀ ⊢
  rw [← hε₁]
  obtain ⟨g, hg⟩ : ∃ g : Finset (scaleGrid S n).Idx → ℝ,
    g = fun Y => (9 / 20 * κ + 1 / 2) * dn Y + 15 * κ + 2 ^ 9 * (1 + θ) * (1 + dn Y) := ⟨_, rfl⟩
  have hexp : (1 + θ) * nZ + -(4 * κ) * nσ ≤ ((1 + θ) * ℓ * nD + 15 * κ * mD) + -((9 / 10 * κ + 1) * dZ) + (∑ Y ∈ D, g Y +
      P.card * (390 * κ + 32 * (1 + θ))) := by
    have e1 : ∑ Y ∈ D, g Y = (9 / 20 * κ + 1 / 2) * ∑ Y ∈ D, dn Y + D.card * (15 * κ) +
        (1 + θ) * ∑ Y ∈ D, 2 ^ 9 * (1 + dn Y) := by
      have a1 : ∑ Y ∈ D, 2 ^ 9 * (1 + θ) * (1 + dn Y) = (1 + θ) * ∑ Y ∈ D, 2 ^ 9 * (1 + dn Y) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun Y _ => by ring
      rw [hg, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, a1]
    have e2 := mul_le_mul_of_nonneg_left hZ₀ (by linarith only [hθ0] : 0 ≤ 1 + θ)
    have e3 := mul_le_mul_of_nonneg_left hd (by linarith only [hκ1] : 0 ≤ 9 / 10 * κ + 1)
    have e4 : (D.card : ℝ) * ((9 / 10 * κ + 1) * 13) ≤ D.card * (15 * κ) :=
      mul_le_mul_of_nonneg_left (by linarith only [hκ1]) (Nat.cast_nonneg _)
    have e5 : (P.card : ℝ) * ((9 / 10 * κ + 1) * 26 + (1 + θ) * 2 ^ 9) ≤ P.card * (390 * κ + 32 * (1 + θ)) :=
      mul_le_mul_of_nonneg_left (by linarith only [hκ1, hθ0, hθ1]) (Nat.cast_nonneg _)
    have e6 : nσ * ((9 / 10 * κ + 1) * 3) ≤ nσ * (4 * κ) := mul_le_mul_of_nonneg_left (by linarith only [hκ1]) hnσ
    have e7 : mD * ((9 / 10 * κ + 1) * 3) ≤ mD * (15 * κ) := mul_le_mul_of_nonneg_left (by linarith only [hκ1]) hmD
    rw [e1]
    generalize ∑ Y ∈ D, 2 ^ 9 * (1 + dn Y) = s₁ at e2 ⊢
    generalize ∑ Y ∈ D, dn Y = s₂ at e3 ⊢
    generalize (D.card : ℝ) = x₁ at e3 e4 ⊢
    generalize (P.card : ℝ) = x₂ at e2 e3 e5 ⊢
    linarith only [e2, e3, e4, e5, e6, e7]
  have hP : Real.exp (P.card * (390 * κ + 32 * (1 + θ))) = Real.exp (390 * κ + 32 * (1 + θ)) ^ P.card := Real.exp_nat_mul _ _
  have hY : ∀ Y ∈ D, α * ε₁ * Real.exp (15 * κ + 2 ^ 9 * (1 + θ)) * Real.exp (-(7 / 20 * κ - 1 / 2 - 2 ^ 9 * (1 + θ)) * dn Y) =
      (α / RY cA εV κ M (dn Y)) * Real.exp (g Y) := fun Y _ => by
    have h2 : α / RY cA εV κ M (dn Y) = α * ε₁ * Real.exp (-(4 / 5 * κ * dn Y)) := by
      rw [hε₁, Real.exp_neg]
      unfold RY
      field_simp
    rw [h2, mul_assoc (α * ε₁), mul_assoc (α * ε₁), ← Real.exp_add, ← Real.exp_add, hg]
    congr 2
    ring
  rw [Finset.prod_congr rfl hY, Finset.prod_mul_distrib, ← Real.exp_sum]
  have hA0 : 0 ≤ ∏ Y ∈ D, (α / RY cA εV κ M (dn Y)) := Finset.prod_nonneg fun Y _ => by unfold RY; positivity
  have hE := Real.exp_le_exp.2 hexp
  rw [Real.exp_add, Real.exp_add, Real.exp_add, Real.exp_add, Real.exp_add, hP] at hE
  obtain ⟨A₂, hA₂⟩ : ∃ A₂ : ℝ, A₂ = ∏ Y ∈ D, (α / RY cA εV κ M (dn Y)) := ⟨_, rfl⟩
  rw [← hA₂] at hA0 ⊢
  have hKw : 0 ≤ K * w ^ P.card * A₂ := mul_nonneg (mul_nonneg hK (pow_nonneg hw _)) hA0
  have h := mul_le_mul_of_nonneg_left hE hKw
  rw [mul_pow, Real.exp_add ((1 + θ) * ℓ * nD)]
  linarith only [h]

/-- **`eq:marked-activity-bound`** for the sum over the pairs of functions of the parameters. -/
theorem markSum_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E] (hL : 49 ≤ S.L)
    (hM : 6 ≤ (S.L : ℝ) ^ S.mM) {cA K w θ : ℝ} (hcA : 0 < cA) (hεV : 0 < εV)
    (hκ : 10 * (2 ^ 9 * (6 * Real.log 2 + 2)) ≤ κ) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 2) (hK : 0 ≤ K) (hw : 0 ≤ w)
    (hsmall : 324 * epsM cA E₀ εV κ S.L ((S.L : ℝ) ^ S.mM) w θ ≤ 1)
    {Z : Finset (scaleGrid S (n + 1)).Idx} {𝔊' : Finset Gm} (hZ : ∀ C ∈ comps Z, (coarseSet S hj (d.DS 𝔊') ∩ C).Nonempty)
    (f : Finset (Finset (scaleGrid S n).Idx) → Finset (Bd S n) → ((scaleGrid S (n + 1)).Idx → ℂ) → E)
    (hfa : ∀ p ∈ d.pairs hj 𝔊' Z, ∀ s : (scaleGrid S (n + 1)).Idx → ℂ, (∀ C, ‖s C‖ < Real.exp (4 * κ + 1)) →
      AnalyticAt ℂ (f p.1 p.2) s)
    (hfb : ∀ p ∈ d.pairs hj 𝔊' Z, ∀ s : (scaleGrid S (n + 1)).Idx → ℂ, (∀ C, ‖s C‖ < Real.exp (4 * κ + 1)) →
      ‖f p.1 p.2 s‖ ≤ K * w ^ p.2.card *
        (∏ Y ∈ p.1, (4 * Real.exp (alp4 cA E₀ ((S.L : ℝ) ^ S.mM)) / RY cA εV κ ((S.L : ℝ) ^ S.mM) (dn Y))) *
          Real.exp ((1 + θ) * (d.Z0 𝔊' p.1 p.2).card)) :
    ‖d.actSum hj 𝔊' Z f‖ ≤ K * Real.exp (((1 + θ) * (S.L : ℝ) ^ (4 : ℕ) + 1) * (coarseSet S hj (d.DS 𝔊')).card) *
      Real.exp (15 * κ * (comps (d.DS 𝔊')).card) * Real.exp (-(9 / 10 * κ * dRel Z (coarseSet S hj (d.DS 𝔊')))) := by
  have hκ1 := kap_ge hκ
  have hM0 : 0 < (S.L : ℝ) ^ S.mM := by linarith only [hM]
  obtain ⟨dZ, hdZ⟩ : ∃ dZ : ℝ, dZ = dRel Z (coarseSet S hj (d.DS 𝔊')) := ⟨_, rfl⟩
  have hd0 : 0 ≤ dZ := by rw [hdZ]; exact dRel_nonneg _ _
  obtain ⟨nD, hnD⟩ : ∃ nD : ℝ, nD = (coarseSet S hj (d.DS 𝔊')).card := ⟨_, rfl⟩
  have hnD0 : 0 ≤ nD := by rw [hnD]; exact Nat.cast_nonneg _
  obtain ⟨mD, hmD⟩ : ∃ mD : ℝ, mD = (comps (d.DS 𝔊')).card := ⟨_, rfl⟩
  have hmD0 : 0 ≤ mD := by rw [hmD]; exact Nat.cast_nonneg _
  rw [← hdZ, ← hnD, ← hmD]
  rcases (d.pairs hj 𝔊' Z).eq_empty_or_nonempty with hpe | ⟨p₀, hp₀⟩
  · unfold FluctData.actSum
    rw [hpe, Finset.sum_empty, norm_zero]
    positivity
  have hDZ : coarseSet S hj (d.DS 𝔊') ⊆ Z := by
    refine Finset.Subset.trans ?_ (Finset.mem_filter.1 hp₀).2.2.2.2.1
    exact prime_mono (tilde_mono (tilde_mono fun c hc => Finset.mem_union_left _ (Finset.mem_union_right _ hc)))
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = (4 * Real.exp (alp4 cA E₀ ((S.L : ℝ) ^ S.mM))) * (((S.L : ℝ) ^ S.mM) ^ (8 : ℕ) * εV / cA) *
      Real.exp (15 * κ + 2 ^ 9 * (1 + θ)) := ⟨_, rfl⟩
  have ha0 : 0 ≤ a := by rw [ha]; positivity
  obtain ⟨wP, hwP⟩ : ∃ wP : ℝ, wP = Real.exp (390 * κ + 32 * (1 + θ)) * w := ⟨_, rfl⟩
  have hwP0 : 0 ≤ wP := by rw [hwP]; positivity
  obtain ⟨ρ, hρd⟩ : ∃ ρ : ℝ, ρ = 7 / 20 * κ - 1 / 2 - 2 ^ 9 * (1 + θ) := ⟨_, rfl⟩
  have hρ : 2 ^ 9 * (6 * Real.log 2 + 1) ≤ ρ := by
    have : 0 < Real.log 2 := Real.log_pos (by norm_num)
    rw [hρd]; linarith only [this, hκ, hθ1]
  have hterm : ∀ p ∈ d.pairs hj 𝔊' Z, ‖(-1 : ℂ) ^ p.2.card •
      ParamExp.term Finset.univ.toList (Z \ coarseSet S hj (d.Z0 𝔊' p.1 p.2)) (f p.1 p.2) 0‖ ≤
      K * Real.exp ((1 + θ) * (S.L : ℝ) ^ (4 : ℕ) * nD + 15 * κ * mD) * Real.exp (-((9 / 10 * κ + 1) * dZ)) *
        (wP ^ p.2.card * ∏ Y ∈ p.1, (a * Real.exp (-ρ * dn Y))) := fun p hp => by
    obtain ⟨-, hD, hP, hne, hcov⟩ := Finset.mem_filter.1 hp
    have h1 := (ParamExp.parameter_expansion_open (Finset.univ : Finset (scaleGrid S (n + 1)).Idx).toList
      (Finset.nodup_toList _) (fun i => Finset.mem_toList.2 (Finset.mem_univ i)) (by linarith only [hκ1] : 1 ≤ 4 * κ + 1)
      (f p.1 p.2) (hfa p hp) (hfb p hp)).2.1 (Z \ coarseSet S hj (d.Z0 𝔊' p.1 p.2))
    rw [show -(4 * κ + 1 - 1) = -(4 * κ) by ring] at h1
    rw [norm_smul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
    refine h1.trans ?_
    have hgeo := size_le_comps hj hL Z p.1 (comps (d.DS 𝔊')) (fun Y hY => (hD Y hY).1) (fun Y hY => comps_conn hY) p.2
      (Z₀ := d.Z0 𝔊' p.1 p.2) (by rw [biUnion_comps]; rfl) hcov.1
    rw [biUnion_comps, ← hdZ, ← hmD] at hgeo
    have hcard := card_Z0_mark hj d 𝔊' hD p.2
    rw [← hnD] at hcard
    rw [ha, hwP, hρd]
    exact mark_term_le hcA hεV hM0 hκ hθ0 hθ1 hK hw hmD0 hcard (Nat.cast_nonneg _) hgeo
  have hsum := (pair_sum_le hj hM (Sb := Sb) hρ ha0 hwP0 Z (d.pairs hj 𝔊' Z) (pairs_in hj d)).1
  have hD7 := PolymerGrid.D7_pos
  have hW : pairW S a wP Z.card ≤ epsM cA E₀ εV κ S.L ((S.L : ℝ) ^ S.mM) w θ * Z.card := by
    unfold pairW epsM
    refine mul_le_mul_of_nonneg_right (le_of_eq ?_) (Nat.cast_nonneg _)
    rw [ha, hwP, Real.exp_add _ (alp4 _ _ _)]
    ring
  have hεM0 : 0 ≤ epsM cA E₀ εV κ S.L ((S.L : ℝ) ^ S.mM) w θ := by unfold epsM; positivity
  have hW' := MarkedActivityArith.W_bound hεM0 hnD0 hd0 hW (by rw [hdZ, hnD]; exact card_le_dRel hDZ hZ) hsmall
  have hH : ‖d.actSum hj 𝔊' Z f‖ ≤ K * Real.exp ((1 + θ) * (S.L : ℝ) ^ (4 : ℕ) * nD + 15 * κ * mD) *
      Real.exp (-((9 / 10 * κ + 1) * dZ)) * Real.exp (nD + dZ) := by
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum hterm).trans ?_)
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (hsum.trans (Real.exp_le_exp.2 hW'))
      (mul_nonneg (mul_nonneg hK (Real.exp_pos _).le) (Real.exp_pos _).le)
  refine hH.trans (le_of_eq ?_)
  rw [mul_assoc K, mul_assoc K, mul_assoc K, mul_assoc K, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
  congr 2
  ring

end Sum

/-! ### The activities of the step -/

set_option hygiene false in
local notation "TT" => walkSeq S n mw hmw hC

variable {G : GaugeGroup N} {hG : G.LieInput} {rM : ℝ} {F : ActNums} {S : SeqDom} {n : ℕ} {hj : n + 1 ≤ S.k}
  {mw : ℕ} {hmw : mw ≤ (oldSeq S n).mM} {hC : RetainedBaseCells (oldSeq S n) mw} {γ CD : ℝ}
  {ΩD : Set (Tor (ellT S.L S.mT))} [Fact (S.IsWide ΩD)] (A : ActStep hG rM F hj hmw hC ΩD γ CD) {Λ : Finset (scaleGrid S (n + 1)).Idx} {Sb : Set (Bd S n)}
  {Pr : Type*} [NormedAddCommGroup Pr] [NormedSpace ℂ Pr] {𝓛 : Set Pr} {𝔸 : Type*} [NormedCommRing 𝔸] [NormedAlgebra ℂ 𝔸]
  {Gm : Type*} {κ E₀ εV t : ℝ} (d : FluctData G S n Λ Sb 𝓛 𝔸 Gm κ E₀ εV t)
  [NormOneClass 𝔸] [CompleteSpace 𝔸] [FiniteDimensional ℂ Pr]

include d in
lemma Xs_nonneg (ht : 0 < t) {l : Pr} (hl : l ∈ 𝓛) (g : Gm) : 0 ≤ d.Xs g := by
  have h3 : (0 : Fd N S n) ∈ SmallFd G (S₀ S n Sb (d.D g)) t :=
    ⟨fun _ _ => G.zero_mem_lie, fun _ _ _ => rfl, fun _ _ => by
      show ‖(0 : Matrix (Fin N) (Fin N) ℂ)‖ < t
      rw [norm_zero]; exact ht⟩
  exact (norm_nonneg _).trans (d.X_bd g l hl 0 h3)

/-- **`lem:marked-activity`** for the activities with factors `𝔠_{𝐃,P}` and a source `r`: the terms may carry the further
factor `e^{θ#(Z_0)}`, `θ ≤ 2`. -/
theorem actHc_mark_le {cA CA Cr : ℝ} (hc : ActConst F N (Module.finrank ℝ (HS hG)) cA CA Cr) (hcond : ActCond F S cA CA κ εV t)
    {U : Config N (SequenceAverages.N0 (TT))} (hU : ∀ μ x, U μ x ∈ G.carrier) (hSb : Sb ⊆ bStarO S n) (h𝓛 : IsOpen 𝓛)
    {Z : Finset (scaleGrid S (n + 1)).Idx} {𝔊' : Finset Gm} (hZ : ∀ C ∈ comps Z, (coarseSet S hj (d.DS 𝔊') ∩ C).Nonempty)
    {w : Pr → QuadCoord hG (S := TT)} (hw : AnalyticOnNhd ℂ w 𝓛)
    (hadm : ∀ l ∈ 𝓛, A.AdmT Z CA U (w l)) {𝔠 : Finset (Finset (scaleGrid S n).Idx) → Finset (Bd S n) → Fd N S n → ℂ}
    {r : ∀ Z₀ : Finset (scaleGrid S n).Idx, ((scaleGrid S (n + 1)).Idx → ℂ) → Pr → Cix hG (A.u₀ Sb Z₀) → ℂ}
    {K ω θ : ℝ} (hK : 0 ≤ K) (hω : 0 ≤ ω) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 2)
    (h𝔠 : ∀ p ∈ d.pairs hj 𝔊' Z, IsFactor d 𝔊' p.1 (gam2 cA ((S.L : ℝ) ^ S.mM)) (𝔠 p.1 p.2) (K * ω ^ p.2.card))
    (hr : ∀ Z₀, coarseSet S hj Z₀ ⊆ Z → ∃ ϱ, Cr * ϱ ≤ θ * Z₀.card ∧ ∀ p ∈ polyO hj κ 𝓛 Z₀ Z,
      nsq (reV (r Z₀ p.1 p.2)) + nsq (imV (r Z₀ p.1 p.2)) ≤ ϱ)
    (hra : ∀ Z₀, coarseSet S hj Z₀ ⊆ Z → ∀ i,
      AnalyticOnNhd ℂ (fun p : ((scaleGrid S (n + 1)).Idx → ℂ) × Pr => r Z₀ p.1 p.2 i) (polyO hj κ 𝓛 Z₀ Z))
    (hsmall : 324 * epsM cA E₀ εV κ S.L ((S.L : ℝ) ^ S.mM) ω θ ≤ 1) {l : Pr} (hl : l ∈ 𝓛) :
    ‖A.actHc d 𝔊' Z 𝔠 r (pt hG U (w l)) l‖ ≤ ((∏ g ∈ 𝔊', d.Xs g) * K) *
      Real.exp (((1 + θ) * (S.L : ℝ) ^ (4 : ℕ) + 1) * (coarseSet S hj (d.DS 𝔊')).card) *
        Real.exp (15 * κ * (comps (d.DS 𝔊')).card) * Real.exp (-(9 / 10 * κ * dRel Z (coarseSet S hj (d.DS 𝔊')))) := by
  have hterm := fun (p : Finset (Finset (scaleGrid S n).Idx) × Finset (Bd S n)) (hp : p ∈ d.pairs hj 𝔊' Z) =>
    actHc_term A d hc hcond hU hSb h𝓛 hw hadm (Finset.mem_filter.1 hp).2.1 (h𝔠 p hp) (Finset.mem_filter.1 hp).2.2.2.2.1
      (hr _ (Finset.mem_filter.1 hp).2.2.2.2.1).choose_spec.2 (hra _ (Finset.mem_filter.1 hp).2.2.2.2.1)
  have hin : ∀ p : Finset (Finset (scaleGrid S n).Idx) × Finset (Bd S n), ∀ s : (scaleGrid S (n + 1)).Idx → ℂ,
      (∀ C, ‖s C‖ < Real.exp (4 * κ + 1)) → (s, l) ∈ polyO hj κ 𝓛 (d.Z0 𝔊' p.1 p.2) Z := fun p s hs =>
    ⟨fun C _ _ => hs C, hl⟩
  have hX : 0 ≤ ∏ g ∈ 𝔊', d.Xs g := Finset.prod_nonneg fun g _ => Xs_nonneg d hcond.t0 hl g
  refine markSum_le hj d hcond.L49 A.side_ge hc.1 hcond.εV0 hcond.κ10 hθ0 hθ1 (mul_nonneg hX hK) hω hsmall hZ _
    (fun p hp s hs => ?_) fun p hp s hs => ?_
  · exact AnalyticAt.comp (f := fun s : (scaleGrid S (n + 1)).Idx → ℂ => (s, l))
      (g := fun p' : ((scaleGrid S (n + 1)).Idx → ℂ) × Pr => A.fPair d 𝔊' Z 𝔠 r (pt hG U (w p'.2)) p'.2 p.1 p.2 p'.1)
      ((hterm p hp).2 (s, l) (hin p s hs)) (analyticAt_id.prod analyticAt_const)
  · refine ((hterm p hp).1 (s, l) (hin p s hs)).trans ?_
    have h1 := (hr _ (Finset.mem_filter.1 hp).2.2.2.2.1).choose_spec.1
    rw [mul_assoc, ← Real.exp_add]
    unfold FluctData.termBd
    rw [add_mul, one_mul, mul_assoc (∏ g ∈ 𝔊', d.Xs g) K]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (add_le_add le_rfl h1))
      (mul_nonneg (mul_nonneg hX (mul_nonneg hK (pow_nonneg hω _))) ?_)
    refine Finset.prod_nonneg fun Y _ => ?_
    have h3 : 0 < cA := hc.1
    have h4 := hcond.εV0
    unfold RY; positivity

/-- **`lem:marked-activity`** (`eq:marked-activity-bound`): the holomorphy and the bound of `𝖧_{𝔊'}(M)`. -/
theorem actH_mark_le {cA CA Cr : ℝ} (hc : ActConst F N (Module.finrank ℝ (HS hG)) cA CA Cr) (hcond : ActCond F S cA CA κ εV t)
    {U : Config N (SequenceAverages.N0 (TT))} (hU : ∀ μ x, U μ x ∈ G.carrier) (hSb : Sb ⊆ bStarO S n) (h𝓛 : IsOpen 𝓛)
    {Z : Finset (scaleGrid S (n + 1)).Idx} {𝔊' : Finset Gm} (hZ : ∀ C ∈ comps Z, (coarseSet S hj (d.DS 𝔊') ∩ C).Nonempty)
    {w : Pr → QuadCoord hG (S := TT)} (hw : AnalyticOnNhd ℂ w 𝓛) (hadm : ∀ l ∈ 𝓛, A.AdmT Z CA U (w l))
    (hsmall : 324 * epsM cA E₀ εV κ S.L ((S.L : ℝ) ^ S.mM)
      (Real.exp (-(1 / 2) * gam2 cA ((S.L : ℝ) ^ S.mM) * (1 / 2 * t) ^ (2 : ℕ))) 1 ≤ 1) :
    AnalyticOnNhd ℂ (fun l => A.actH d 𝔊' Z (pt hG U (w l)) l) 𝓛 ∧ ∀ l ∈ 𝓛, ‖A.actH d 𝔊' Z (pt hG U (w l)) l‖ ≤
      (∏ g ∈ 𝔊', d.Xs g) * Real.exp ((2 * (S.L : ℝ) ^ (4 : ℕ) + 1) * (coarseSet S hj (d.DS 𝔊')).card) *
        Real.exp (15 * κ * (comps (d.DS 𝔊')).card) * Real.exp (-(9 / 10 * κ * dRel Z (coarseSet S hj (d.DS 𝔊')))) := by
  have hg₂ : 0 ≤ gam2 cA ((S.L : ℝ) ^ S.mM) := mul_nonneg hc.1.le (by positivity)
  have h0 : ∀ Z₀ : Finset (scaleGrid S n).Idx, nsq (reV (0 : Cix hG (A.u₀ Sb Z₀) → ℂ)) +
      nsq (imV (0 : Cix hG (A.u₀ Sb Z₀) → ℂ)) = 0 := fun Z₀ => by simp [nsq, reV, imV]
  refine ⟨actHc_analytic A d hc hcond hU hSb h𝓛 hw hadm (fun p _ => ⟨_, d.cutF_factor hcond.t0 hg₂ 𝔊' p.1 p.2⟩)
    (fun Z₀ _ => ⟨0, fun _ _ => (h0 Z₀).le⟩) fun _ _ _ => analyticOnNhd_const, fun l hl => ?_⟩
  have h := actHc_mark_le A d hc hcond hU hSb h𝓛 hZ hw hadm (𝔠 := d.cutF 𝔊') (r := fun _ _ _ => 0) (K := 1)
    (ω := Real.exp (-(1 / 2) * gam2 cA ((S.L : ℝ) ^ S.mM) * (1 / 2 * t) ^ (2 : ℕ))) (θ := 1) zero_le_one (Real.exp_pos _).le
    zero_le_one one_le_two (fun p _ => ?_)
    (fun Z₀ _ => ⟨0, by rw [mul_zero, one_mul]; exact Nat.cast_nonneg _, fun _ _ => (h0 Z₀).le⟩) (fun _ _ _ => analyticOnNhd_const) hsmall hl
  · rw [mul_one, one_add_one_eq_two] at h
    exact h
  · have h1 := d.cutF_factor hcond.t0 hg₂ 𝔊' p.1 p.2
    have h2 : Real.exp (-(1 / 2) * gam2 cA ((S.L : ℝ) ^ S.mM) * (1 / 2 * t) ^ (2 : ℕ) * p.2.card) =
        1 * Real.exp (-(1 / 2) * gam2 cA ((S.L : ℝ) ^ S.mM) * (1 / 2 * t) ^ (2 : ℕ)) ^ p.2.card := by
      rw [one_mul, mul_comm _ (p.2.card : ℝ), Real.exp_nat_mul]
    rw [← h2]
    exact h1

end WalkFamilies
end CoreLean

end
