/-
The factorisation of the activities over a union `Z = Z¹ ∪ Z²` of two sets of cubes which share neither a cube nor a wall
(`lem:fluctuation-identity`(iii) of BALABAN_CORE.tex, at the step).

* `conn_split`, `bond_split`: a connected set of cubes, and the cubes at the ends of a bond, belong to one of the parts;
* `Covers.left`, `Covers.union`; `pairs_union`, `pairs_left`, `pairs_eq`: the pairs of `Z` are the unions of the pairs of
  `Z¹` and of `Z²`, each in one way;
* `actH_mul`: `𝖧_{𝔊¹ ∪ 𝔊²}(Z¹ ∪ Z²) = 𝖧_{𝔊¹}(Z¹)𝖧_{𝔊²}(Z²)`; `actH_fam`: the product over the components.
-/
module

public import CoreLean.StepActProd

@[expose] public section

open Set MeasureTheory Filter
open scoped Classical Matrix Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkBridge WalkLocal PartitionUnity MultiscaleAverages
  RetainedGauge RetainedUnit SequenceOperators CompressedInverse ConcretePairing RetainedSmallField ComplexGauss
  ConjAlgebra ActStep Contracted Contracted.Grid

variable {N : ℕ} [NeZero N]

set_option hygiene false in
local notation "TT" => walkSeq S n mw hmw hC

section Pieces

variable {S : SeqDom} {n : ℕ} {hj : n + 1 ≤ S.k} {Z₁ Z₂ : Finset (scaleGrid S (n + 1)).Idx}

/-- **A connected set of cubes in `Z₁ ∪ Z₂`** lies in one of the two parts. -/
lemma conn_split {g : Grid} {X Z₁ Z₂ : Finset g.Idx} (hsep : ¬ PolymerGrid.NotSim Z₁ Z₂) (hX : g.Conn X) (hXZ : X ⊆ Z₁ ∪ Z₂) :
    X ⊆ Z₁ ∨ X ⊆ Z₂ := by
  obtain ⟨a, ha⟩ := Conn.nonempty hX
  have h1 := conn_sub_comp hX hXZ ha
  rcases Finset.mem_union.1 (hXZ ha) with h2 | h2
  · rw [comp_union_left hsep h2] at h1
    exact Or.inl (h1.trans (comp_subset _ _))
  · rw [Finset.union_comm, comp_union_left (fun h => hsep (PolymerGrid.notSim_symm h)) h2] at h1
    exact Or.inr (h1.trans (comp_subset _ _))

lemma coarse_nonempty {X : Finset (scaleGrid S n).Idx} (hX : X.Nonempty) : (coarseSet S hj X).Nonempty := by
  obtain ⟨c, hc⟩ := hX
  exact ⟨_, K_mem_prime (hn := scaleCells_succ S hj) (subset_tilde _ (subset_tilde _ hc))⟩

lemma coarse_mono {X X' : Finset (scaleGrid S n).Idx} (h : X ⊆ X') : coarseSet S hj X ⊆ coarseSet S hj X' :=
  prime_mono (tilde_mono (tilde_mono h))

lemma not_both (hsep : ¬ PolymerGrid.NotSim Z₁ Z₂) {X : Finset (scaleGrid S n).Idx} (hX : X.Nonempty)
    (h1 : coarseSet S hj X ⊆ Z₁) (h2 : coarseSet S hj X ⊆ Z₂) : False := by
  obtain ⟨C, hC⟩ := coarse_nonempty (hj := hj) hX
  exact disj_of_sep hsep C (h1 hC) (h2 hC)

/-- The cubes at the ends of a bond. -/
def endB (b : Bd S n) : Finset (scaleGrid S n).Idx :=
  cubesAt S n (levelPoint S n b.2) ∪ cubesAt S n (levelPoint S n (b.2 + unit _ b.1))

lemma endB_nonempty (hn : n ≤ S.k) (b : Bd S n) : (endB b).Nonempty :=
  (cubesAt_nonempty S hn _).mono Finset.subset_union_left

lemma endCubes_eq (P : Finset (Bd S n)) : endCubes P = P.biUnion endB := by
  ext c
  simp only [endCubes, endB, cubesAt, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, Finset.mem_union]

/-- **The cubes near the ends of a bond** lie in one of the two parts. -/
lemma bond_split (hL : 49 ≤ S.L) (hM : 6 ≤ (S.L : ℝ) ^ S.mM) (hsep : ¬ PolymerGrid.NotSim Z₁ Z₂) {b : Bd S n}
    (hb : coarseSet S hj (endB b) ⊆ Z₁ ∪ Z₂) : coarseSet S hj (endB b) ⊆ Z₁ ∨ coarseSet S hj (endB b) ⊆ Z₂ := by
  have hn : n ≤ S.k := Nat.le_of_succ_le hj
  have e : coarseSet S hj (endB b) = coarseSet S hj (cubesAt S n (levelPoint S n b.2)) ∪
      coarseSet S hj (cubesAt S n (levelPoint S n (b.2 + unit _ b.1))) := coarseSet_union _ _
  rw [e] at hb ⊢
  have hnear := bond_near hn hM b
  have hin : ∀ x, x ∈ gset S n (cubesAt S n x) := fun x => by
    obtain ⟨c, hc⟩ := cubesAt_nonempty S hn x
    exact mem_iUnion₂.2 ⟨c, hc, (Finset.mem_filter.1 hc).2⟩
  rcases conn_split hsep (piece_pt hj hL _).1 (Finset.union_subset_left hb) with h1 | h1 <;>
    rcases conn_split hsep (piece_pt hj hL _).1 (Finset.union_subset_right hb) with h2 | h2
  · exact Or.inl (Finset.union_subset h1 h2)
  · exact absurd ((⟨rfl, rfl, hsep, h1, h2⟩ : Sep hj _ _ _ Z₁ Z₂ _).far (hin _) (hin _)) (not_le.2 hnear)
  · rw [dist_comm] at hnear
    exact absurd ((⟨rfl, rfl, hsep, h2, h1⟩ : Sep hj _ _ _ Z₁ Z₂ _).far (hin _) (hin _)) (not_le.2 hnear)
  · exact Or.inr (Finset.union_subset h1 h2)

lemma Covers.union {Y₁ Y₂ : Finset (scaleGrid S n).Idx} (h₁ : Covers hj Y₁ Z₁) (h₂ : Covers hj Y₂ Z₂) :
    Covers hj (Y₁ ∪ Y₂) (Z₁ ∪ Z₂) := by
  refine ⟨by rw [coarseSet_union]; exact Finset.union_subset_union h₁.1 h₂.1, fun C hC => ?_⟩
  rw [coarseSet_union]
  rcases Finset.mem_union.1 hC with h | h
  · obtain ⟨C', hC', hr⟩ := h₁.2 C h
    exact ⟨C', Finset.mem_union_left _ hC', Reach.mono Finset.subset_union_left hr⟩
  · obtain ⟨C', hC', hr⟩ := h₂.2 C h
    exact ⟨C', Finset.mem_union_right _ hC', Reach.mono Finset.subset_union_right hr⟩

lemma Covers.left {Y₁ Y₂ : Finset (scaleGrid S n).Idx} (hsep : ¬ PolymerGrid.NotSim Z₁ Z₂) (h : Covers hj (Y₁ ∪ Y₂) (Z₁ ∪ Z₂))
    (h₁ : coarseSet S hj Y₁ ⊆ Z₁) (h₂ : coarseSet S hj Y₂ ⊆ Z₂) : Covers hj Y₁ Z₁ := by
  refine ⟨h₁, fun C hC => ?_⟩
  obtain ⟨C', hC', hr⟩ := h.2 C (Finset.mem_union_left _ hC)
  have h1 : C' ∈ Z₁ ∪ Z₂ := h.1 hC'
  have h2 : C' ∈ comp (Z₁ ∪ Z₂) C := Finset.mem_filter.2 ⟨h1, hr⟩
  rw [comp_union_left hsep hC] at h2
  obtain ⟨h3, h4⟩ := Finset.mem_filter.1 h2
  rw [coarseSet_union] at hC'
  exact ⟨C', (Finset.mem_union.1 hC').resolve_right fun h5 => disj_of_sep hsep C' h3 (h₂ h5), h4⟩

lemma Covers.nonempty {Y : Finset (scaleGrid S n).Idx} {Z : Finset (scaleGrid S (n + 1)).Idx} (h : Covers hj Y Z)
    (hZ : Z.Nonempty) : Y.Nonempty := by
  obtain ⟨C, hC⟩ := hZ
  obtain ⟨C', hC', -⟩ := h.2 C hC
  obtain ⟨c, hc, -⟩ := Finset.mem_image.1 hC'
  obtain ⟨-, c', hc', -⟩ := Finset.mem_filter.1 hc
  obtain ⟨-, c'', hc'', -⟩ := Finset.mem_filter.1 hc'
  obtain ⟨-, c₃, hc₃, -⟩ := Finset.mem_filter.1 hc''
  exact ⟨c₃, hc₃⟩

end Pieces

/-! ### The pairs -/

section Pairs

variable {G : GaugeGroup N} {S : SeqDom} {n : ℕ} {hj : n + 1 ≤ S.k} {Λ : Finset (scaleGrid S (n + 1)).Idx} {Sb : Set (Bd S n)}
  {Pr : Type*} [NormedAddCommGroup Pr] [NormedSpace ℂ Pr] {𝓛 : Set Pr} {𝔸 : Type*} [NormedCommRing 𝔸] [NormedAlgebra ℂ 𝔸]
  {Gm : Type*} {κ E₀ εV t : ℝ} (d : FluctData G S n Λ Sb 𝓛 𝔸 Gm κ E₀ εV t)
  {𝔊₁ 𝔊₂ : Finset Gm} {Z₁ Z₂ : Finset (scaleGrid S (n + 1)).Idx}

omit [NeZero N] in
lemma Z0_eq (𝔊' : Finset Gm) (D : Finset (Finset (scaleGrid S n).Idx)) (P : Finset (Bd S n)) :
    d.Z0 𝔊' D P = (D.biUnion id ∪ 𝔊'.biUnion d.D) ∪ P.biUnion endB := by
  rw [← endCubes_eq]; rfl

omit [NeZero N] in
lemma coarse_Z0 (𝔊' : Finset Gm) (D : Finset (Finset (scaleGrid S n).Idx)) (P : Finset (Bd S n))
    (Z : Finset (scaleGrid S (n + 1)).Idx) : coarseSet S hj (d.Z0 𝔊' D P) ⊆ Z ↔
      (∀ X ∈ D, coarseSet S hj X ⊆ Z) ∧ (∀ g ∈ 𝔊', coarseSet S hj (d.D g) ⊆ Z) ∧ ∀ b ∈ P, coarseSet S hj (endB b) ⊆ Z := by
  rw [Z0_eq, coarseSet_union, coarseSet_union, coarseSet_biUnion, coarseSet_biUnion, coarseSet_biUnion,
    Finset.union_subset_iff, Finset.union_subset_iff, Finset.biUnion_subset, Finset.biUnion_subset, Finset.biUnion_subset, and_assoc]
  rfl

/-- The part of a pair in `Z'`. -/
def prt (hj : n + 1 ≤ S.k) (Z' : Finset (scaleGrid S (n + 1)).Idx) (p : Finset (Finset (scaleGrid S n).Idx) × Finset (Bd S n)) :
    Finset (Finset (scaleGrid S n).Idx) × Finset (Bd S n) :=
  (p.1.filter fun X => coarseSet S hj X ⊆ Z', p.2.filter fun b => coarseSet S hj (endB b) ⊆ Z')

omit [NeZero N] in
lemma pairs_mem {𝔊' : Finset Gm} {Z : Finset (scaleGrid S (n + 1)).Idx} {p : Finset (Finset (scaleGrid S n).Idx) × Finset (Bd S n)} :
    p ∈ d.pairs hj 𝔊' Z ↔ (∀ Y ∈ p.1, Meets Λ Y) ∧ (∀ b ∈ p.2, b ∈ Sb ∧ b ∉ S₀ S n Sb (d.Y0 𝔊' p.1)) ∧
      (d.Z0 𝔊' p.1 p.2).Nonempty ∧ Covers hj (d.Z0 𝔊' p.1 p.2) Z :=
  Finset.mem_filter.trans ⟨fun h => h.2, fun h => ⟨Finset.mem_univ _, h⟩⟩

variable (hsep : ¬ PolymerGrid.NotSim Z₁ Z₂)

include hsep in
omit [NeZero N] in
/-- The parts of the union of two pairs. -/
lemma prt_union {p₁ p₂ : Finset (Finset (scaleGrid S n).Idx) × Finset (Bd S n)} (h₁ : p₁ ∈ d.pairs hj 𝔊₁ Z₁) (h₂ : p₂ ∈ d.pairs hj 𝔊₂ Z₂) :
    prt hj Z₁ (p₁.1 ∪ p₂.1, p₁.2 ∪ p₂.2) = p₁ := by
  obtain ⟨hD₁, -, -, hc₁⟩ := (pairs_mem d).1 h₁
  obtain ⟨hD₂, -, -, hc₂⟩ := (pairs_mem d).1 h₂
  obtain ⟨a₁, -, b₁⟩ := (coarse_Z0 d _ _ _ _).1 hc₁.1
  obtain ⟨a₂, -, b₂⟩ := (coarse_Z0 d _ _ _ _).1 hc₂.1
  refine Prod.ext ?_ ?_
  · show (p₁.1 ∪ p₂.1).filter _ = p₁.1
    rw [Finset.filter_union, Finset.filter_true_of_mem a₁, Finset.filter_false_of_mem fun X hX h' =>
      not_both hsep (Conn.nonempty (hD₂ X hX).1) h' (a₂ X hX), Finset.union_empty]
  · show (p₁.2 ∪ p₂.2).filter _ = p₁.2
    rw [Finset.filter_union, Finset.filter_true_of_mem b₁, Finset.filter_false_of_mem fun b hb h' =>
      not_both hsep (endB_nonempty (Nat.le_of_succ_le hj) b) h' (b₂ b hb), Finset.union_empty]

include hsep in
omit [NeZero N] in
/-- **The union of two pairs** is a pair of `Z₁ ∪ Z₂`. -/
lemma pairs_union (hM : 6 ≤ (S.L : ℝ) ^ S.mM) {p₁ p₂ : Finset (Finset (scaleGrid S n).Idx) × Finset (Bd S n)}
    (h₁ : p₁ ∈ d.pairs hj 𝔊₁ Z₁) (h₂ : p₂ ∈ d.pairs hj 𝔊₂ Z₂) :
    (p₁.1 ∪ p₂.1, p₁.2 ∪ p₂.2) ∈ d.pairs hj (𝔊₁ ∪ 𝔊₂) (Z₁ ∪ Z₂) := by
  obtain ⟨hD₁, hP₁, hn₁, hc₁⟩ := (pairs_mem d).1 h₁
  obtain ⟨hD₂, hP₂, hn₂, hc₂⟩ := (pairs_mem d).1 h₂
  have hs : Sep hj (d.Z0 𝔊₁ p₁.1 p₁.2) (d.Z0 𝔊₂ p₂.1 p₂.2) _ Z₁ Z₂ _ := ⟨rfl, rfl, hsep, hc₁.1, hc₂.1⟩
  have hn : n ≤ S.k := Nat.le_of_succ_le hj
  have hY := fun b : Bd S n => hs.S₀_iff (Sb := Sb) hM (d.Y0_union 𝔊₁ 𝔊₂ p₁.1 p₂.1) (d.Y0_sub _ _ _) (d.Y0_sub _ _ _) b
  refine (pairs_mem d).2 ⟨fun X hX => (Finset.mem_union.1 hX).elim (hD₁ X) (hD₂ X), fun b hb => ?_, ?_, ?_⟩
  · rcases Finset.mem_union.1 hb with h | h
    · refine ⟨(hP₁ b h).1, fun h' => ((hY b).1 h').elim (hP₁ b h).2 fun h'' => ?_⟩
      exact hs.S₀_disj (d.P_sub hn 𝔊₁ p₁.1 h (hP₁ b h).1) (S₀_mono (d.Y0_sub _ _ _) h'')
    · refine ⟨(hP₂ b h).1, fun h' => ((hY b).1 h').elim (fun h'' => ?_) (hP₂ b h).2⟩
      exact hs.S₀_disj (S₀_mono (d.Y0_sub _ _ _) h'') (d.P_sub hn 𝔊₂ p₂.1 h (hP₂ b h).1)
  · rw [d.Z0_union]; exact hn₁.mono Finset.subset_union_left
  · rw [d.Z0_union]; exact hc₁.union hc₂

omit [NeZero N] in
/-- **The two parts of a pair of `Z₁ ∪ Z₂`**. -/
lemma prt_split (hL : 49 ≤ S.L) (hM : 6 ≤ (S.L : ℝ) ^ S.mM) (hsep : ¬ PolymerGrid.NotSim Z₁ Z₂) {𝔊' : Finset Gm}
    {p : Finset (Finset (scaleGrid S n).Idx) × Finset (Bd S n)} (h : p ∈ d.pairs hj 𝔊' (Z₁ ∪ Z₂)) :
    ((prt hj Z₁ p).1 ∪ (prt hj Z₂ p).1, (prt hj Z₁ p).2 ∪ (prt hj Z₂ p).2) = p := by
  obtain ⟨hD, -, -, hc⟩ := (pairs_mem d).1 h
  obtain ⟨a, -, b⟩ := (coarse_Z0 d _ _ _ _).1 hc.1
  refine Prod.ext ?_ ?_
  · show p.1.filter _ ∪ p.1.filter _ = p.1
    rw [← Finset.filter_or]
    exact Finset.filter_true_of_mem fun X hX => conn_split hsep (piece_dom hj hL (hD X hX).1).1 (a X hX)
  · show p.2.filter _ ∪ p.2.filter _ = p.2
    rw [← Finset.filter_or]
    exact Finset.filter_true_of_mem fun b' hb => bond_split hL hM hsep (b b' hb)

omit [NeZero N] in
/-- **The first part of a pair of `Z₁ ∪ Z₂`** is a pair of `Z₁`. -/
lemma pairs_left (hL : 49 ≤ S.L) (hM : 6 ≤ (S.L : ℝ) ^ S.mM) (hsep : ¬ PolymerGrid.NotSim Z₁ Z₂) (hZ₁ : Z₁.Nonempty)
    (hg₁ : ∀ g ∈ 𝔊₁, coarseSet S hj (d.D g) ⊆ Z₁) (hg₂ : ∀ g ∈ 𝔊₂, coarseSet S hj (d.D g) ⊆ Z₂)
    {p : Finset (Finset (scaleGrid S n).Idx) × Finset (Bd S n)} (h : p ∈ d.pairs hj (𝔊₁ ∪ 𝔊₂) (Z₁ ∪ Z₂)) :
    prt hj Z₁ p ∈ d.pairs hj 𝔊₁ Z₁ := by
  have hsp := prt_split d hL hM hsep h
  obtain ⟨hD, hP, -, hc⟩ := (pairs_mem d).1 h
  have k₁ : coarseSet S hj (d.Z0 𝔊₁ (prt hj Z₁ p).1 (prt hj Z₁ p).2) ⊆ Z₁ :=
    (coarse_Z0 d _ _ _ _).2 ⟨fun X hX => (Finset.mem_filter.1 hX).2, hg₁, fun b hb => (Finset.mem_filter.1 hb).2⟩
  have k₂ : coarseSet S hj (d.Z0 𝔊₂ (prt hj Z₂ p).1 (prt hj Z₂ p).2) ⊆ Z₂ :=
    (coarse_Z0 d _ _ _ _).2 ⟨fun X hX => (Finset.mem_filter.1 hX).2, hg₂, fun b hb => (Finset.mem_filter.1 hb).2⟩
  have hcov : Covers hj (d.Z0 𝔊₁ (prt hj Z₁ p).1 (prt hj Z₁ p).2) Z₁ := by
    refine Covers.left hsep ?_ k₁ k₂
    have e1 : (prt hj Z₁ p).1 ∪ (prt hj Z₂ p).1 = p.1 := congrArg Prod.fst hsp
    have e2 : (prt hj Z₁ p).2 ∪ (prt hj Z₂ p).2 = p.2 := congrArg Prod.snd hsp
    rw [← d.Z0_union, e1, e2]
    exact hc
  refine (pairs_mem d).2 ⟨fun X hX => hD X (Finset.mem_filter.1 hX).1, fun b hb => ?_, hcov.nonempty hZ₁, hcov⟩
  obtain ⟨h1, h2⟩ := hP b (Finset.mem_filter.1 hb).1
  refine ⟨h1, fun h3 => h2 (S₀_mono ?_ h3)⟩
  exact Finset.union_subset_union (Finset.biUnion_subset_biUnion_of_subset_left _ (Finset.filter_subset _ _))
    (Finset.biUnion_subset_biUnion_of_subset_left _ Finset.subset_union_left)

end Pairs

/-! ### The activities -/

section Activity

variable {G : GaugeGroup N} {hG : G.LieInput} {rM : ℝ} {F : ActNums} {S : SeqDom} {n : ℕ} {hj : n + 1 ≤ S.k}
  {mw : ℕ} {hmw : mw ≤ (oldSeq S n).mM} {hC : RetainedBaseCells (oldSeq S n) mw} {γ CD : ℝ}
  {ΩD : Set (Tor (ellT S.L S.mT))} [Fact (S.IsWide ΩD)] (A : ActStep hG rM F hj hmw hC ΩD γ CD) {Λ : Finset (scaleGrid S (n + 1)).Idx} {Sb : Set (Bd S n)}
  {Pr : Type*} [NormedAddCommGroup Pr] [NormedSpace ℂ Pr] {𝓛 : Set Pr} {𝔸 : Type*} [NormedCommRing 𝔸] [NormedAlgebra ℂ 𝔸]
  [NormOneClass 𝔸] [CompleteSpace 𝔸] [FiniteDimensional ℂ Pr] {Gm : Type*} {κ E₀ εV t : ℝ}
  (d : FluctData G S n Λ Sb 𝓛 𝔸 Gm κ E₀ εV t)
  {cA CA Cr : ℝ} (hc : ActConst F N (Module.finrank ℝ (HS hG)) cA CA Cr) (hcond : ActCond F S cA CA κ εV t)
  {U : Config N (SequenceAverages.N0 (TT))} (hU : ∀ μ x, U μ x ∈ G.carrier) (hSb : Sb ⊆ bStarO S n) (h𝓛 : IsOpen 𝓛)
  {w : Pr → QuadCoord hG (S := TT)} (hw : AnalyticOnNhd ℂ w 𝓛)

include hc hcond hU hSb h𝓛 hw in
/-- **`𝖧_{𝔊¹ ∪ 𝔊²}(Z¹ ∪ Z²) = 𝖧_{𝔊¹}(Z¹)𝖧_{𝔊²}(Z²)`** (`lem:fluctuation-identity`(iii)). -/
theorem actH_mul {𝔊₁ 𝔊₂ : Finset Gm} {Z₁ Z₂ : Finset (scaleGrid S (n + 1)).Idx} (hsep : ¬ PolymerGrid.NotSim Z₁ Z₂)
    (hadm : ∀ l ∈ 𝓛, A.AdmT (Z₁ ∪ Z₂) CA U (w l)) (h𝔊 : Disjoint 𝔊₁ 𝔊₂) (hZ₁ : Z₁.Nonempty) (hZ₂ : Z₂.Nonempty)
    (hg₁ : ∀ g ∈ 𝔊₁, coarseSet S hj (d.D g) ⊆ Z₁) (hg₂ : ∀ g ∈ 𝔊₂, coarseSet S hj (d.D g) ⊆ Z₂) {l : Pr} (hl : l ∈ 𝓛) :
    A.actH d (𝔊₁ ∪ 𝔊₂) (Z₁ ∪ Z₂) (pt hG U (w l)) l = A.actH d 𝔊₁ Z₁ (pt hG U (w l)) l * A.actH d 𝔊₂ Z₂ (pt hG U (w l)) l := by
  have hL := hcond.L49
  have hM := A.side_ge
  have hsep' : ¬ PolymerGrid.NotSim Z₂ Z₁ := fun h => hsep (PolymerGrid.notSim_symm h)
  unfold ActStep.actH ActStep.actHc FluctData.actSum
  rw [Finset.sum_mul_sum, ← Finset.sum_product']
  symm
  refine Finset.sum_bij' (fun p _ => (p.1.1 ∪ p.2.1, p.1.2 ∪ p.2.2)) (fun p _ => (prt hj Z₁ p, prt hj Z₂ p)) (fun p hp => ?_)
    (fun p hp => ?_) (fun p hp => ?_) (fun p hp => ?_) fun p hp => ?_
  · obtain ⟨h1, h2⟩ := Finset.mem_product.1 hp
    exact pairs_union d hsep hM h1 h2
  · refine Finset.mem_product.2 ⟨pairs_left d hL hM hsep hZ₁ hg₁ hg₂ hp, pairs_left d hL hM hsep' hZ₂ hg₂ hg₁ ?_⟩
    rwa [Finset.union_comm 𝔊₂, Finset.union_comm Z₂]
  · obtain ⟨h1, h2⟩ := Finset.mem_product.1 hp
    refine Prod.ext (prt_union d hsep h1 h2) ?_
    show prt hj Z₂ (p.1.1 ∪ p.2.1, p.1.2 ∪ p.2.2) = p.2
    rw [Finset.union_comm p.1.1, Finset.union_comm p.1.2]
    exact prt_union d hsep' h2 h1
  · exact prt_split d hL hM hsep hp
  · obtain ⟨h1, h2⟩ := Finset.mem_product.1 hp
    obtain ⟨hD₁, hP₁, -, hc₁⟩ := (pairs_mem d).1 h1
    obtain ⟨hD₂, hP₂, -, hc₂⟩ := (pairs_mem d).1 h2
    have hs : Sep hj (d.Z0 𝔊₁ p.1.1 p.1.2) (d.Z0 𝔊₂ p.2.1 p.2.2) (d.Z0 (𝔊₁ ∪ 𝔊₂) (p.1.1 ∪ p.2.1) (p.1.2 ∪ p.2.2)) Z₁ Z₂ (Z₁ ∪ Z₂) :=
      ⟨d.Z0_union _ _ _ _ _ _, rfl, hsep, hc₁.1, hc₂.1⟩
    have hn : n ≤ S.k := Nat.le_of_succ_le hj
    have hPd : Disjoint p.1.2 p.2.2 := Finset.disjoint_left.2 fun b h3 h4 =>
      hs.S₀_disj (d.P_sub hn 𝔊₁ p.1.1 h3 (hP₁ b h3).1) (d.P_sub hn 𝔊₂ p.2.1 h4 (hP₂ b h4).1)
    have hm := fPair_term_mul A d hc hcond hU hSb hs h𝔊 hD₁ hD₂ (fun b hb => (hP₁ b hb).1) (fun b hb => (hP₂ b hb).1)
      h𝓛 hw hadm rfl hl
    show _ = (-1 : ℂ) ^ (p.1.2 ∪ p.2.2).card • ParamExp.term Finset.univ.toList _ _ 0
    rw [hm, Finset.card_union_of_disjoint hPd, pow_add, smul_mul_smul_comm]

end Activity

end WalkFamilies
end CoreLean

end
