/-
The linked classes of a union of cubes of `π_{n+1}` (`lem:fluctuation-identity` of BALABAN_CORE.tex, at the step).

* `FluctData.Lk`: two cubes of `X` are joined if they share a wall, or if both belong to the set `D'_G` of the cubes of
  `π_{n+1}` near the set `D_G` of one marked factor `G`; the classes of the equivalence relation are the linked classes of
  `X`. For `D'_G ⊆ X`, the only case in which the activity of `X` is not zero, `D'_G` lies in one component of `X` for every
  component of `D_G`, and the classes are those of the core;
* `Fam`: a family of pairwise compatible linked sets which contain the sets `D'_G`; `classes_fam`, `Fam.classes`: these are
  the families of the linked classes of their unions;
* `actH_fam`: `𝖧_𝔊(Z) = ∏_C𝖧_{𝔊(C)}(C)` over the linked classes of `Z` (`lem:fluctuation-identity`(iii));
* `actH_zero_cover`, `actH_zero_meet`: the sets whose activity vanishes.
-/
module

public import CoreLean.StepActPairs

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

/-! ### The linked classes -/

section Classes

variable {G : GaugeGroup N} {S : SeqDom} {n : ℕ} (hj : n + 1 ≤ S.k) {Λ : Finset (scaleGrid S (n + 1)).Idx} {Sb : Set (Bd S n)}
  {Pr : Type*} [NormedAddCommGroup Pr] [NormedSpace ℂ Pr] {𝓛 : Set Pr} {𝔸 : Type*} [NormedCommRing 𝔸] [NormedAlgebra ℂ 𝔸]
  {Gm : Type*} {κ E₀ εV t : ℝ} (d : FluctData G S n Λ Sb 𝓛 𝔸 Gm κ E₀ εV t) (𝔊 : Finset Gm)

/-- Two cubes of `X` which share a wall or belong to the cubes near one set `D_G`. -/
def FluctData.Lk (X : Finset (scaleGrid S (n + 1)).Idx) (u v : (scaleGrid S (n + 1)).Idx) : Prop :=
  ((wallGraph (ZMod (scaleGrid S (n + 1)).n)).Adj u v ∨ ∃ g ∈ 𝔊, u ∈ coarseSet S hj (d.D g) ∧ v ∈ coarseSet S hj (d.D g)) ∧
    u ∈ X ∧ v ∈ X

/-- Two cubes of one linked class of `X`. -/
def FluctData.LR (X : Finset (scaleGrid S (n + 1)).Idx) : (scaleGrid S (n + 1)).Idx → (scaleGrid S (n + 1)).Idx → Prop :=
  Relation.ReflTransGen (d.Lk hj 𝔊 X)

/-- The linked class of a cube. -/
def FluctData.lcls (X : Finset (scaleGrid S (n + 1)).Idx) (a : (scaleGrid S (n + 1)).Idx) : Finset (scaleGrid S (n + 1)).Idx :=
  X.filter (d.LR hj 𝔊 X a)

/-- **The linked classes of `X`.** -/
def FluctData.classes (X : Finset (scaleGrid S (n + 1)).Idx) : Finset (Finset (scaleGrid S (n + 1)).Idx) :=
  X.image (d.lcls hj 𝔊 X)

/-- `𝔊(X)`: the marked factors whose sets lie in `X`. -/
def FluctData.inn (X : Finset (scaleGrid S (n + 1)).Idx) : Finset Gm := 𝔊.filter fun g => coarseSet S hj (d.D g) ⊆ X

/-- `X` is a single linked class. -/
def FluctData.LConn (X : Finset (scaleGrid S (n + 1)).Idx) : Prop := X.Nonempty ∧ ∀ a ∈ X, ∀ b ∈ X, d.LR hj 𝔊 X a b

/-- **A family of pairwise compatible linked sets** which contain the sets of the marked factors. -/
structure FluctData.Fam (𝒞 : Finset (Finset (scaleGrid S (n + 1)).Idx)) : Prop where
  conn : ∀ C ∈ 𝒞, d.LConn hj 𝔊 C
  sep : ∀ C ∈ 𝒞, ∀ C' ∈ 𝒞, C ≠ C' → ¬ PolymerGrid.NotSim C C'
  cov : ∀ g ∈ 𝔊, ∃ C ∈ 𝒞, coarseSet S hj (d.D g) ⊆ C

variable {hj d 𝔊}

omit [NeZero N] in
lemma LR_symm {X : Finset (scaleGrid S (n + 1)).Idx} {a b} (h : d.LR hj 𝔊 X a b) : d.LR hj 𝔊 X b a := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hs ih =>
    refine Relation.ReflTransGen.trans (Relation.ReflTransGen.single ⟨?_, hs.2.2, hs.2.1⟩) ih
    exact hs.1.imp (fun h => h.symm) fun ⟨g, hg, h1, h2⟩ => ⟨g, hg, h2, h1⟩

omit [NeZero N] in
lemma LR_mono {X Y : Finset (scaleGrid S (n + 1)).Idx} (hXY : X ⊆ Y) {a b} (h : d.LR hj 𝔊 X a b) : d.LR hj 𝔊 Y a b := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hs ih => exact Relation.ReflTransGen.tail ih ⟨hs.1, hXY hs.2.1, hXY hs.2.2⟩

omit [NeZero N] in
lemma mem_lcls {X : Finset (scaleGrid S (n + 1)).Idx} {a b} : b ∈ d.lcls hj 𝔊 X a ↔ b ∈ X ∧ d.LR hj 𝔊 X a b := Finset.mem_filter

omit [NeZero N] in
lemma lcls_eq {X : Finset (scaleGrid S (n + 1)).Idx} {a b} (h : d.LR hj 𝔊 X a b) : d.lcls hj 𝔊 X b = d.lcls hj 𝔊 X a :=
  Finset.filter_congr fun _ _ => ⟨fun h' => Relation.ReflTransGen.trans h h', fun h' => Relation.ReflTransGen.trans (LR_symm h) h'⟩

omit [NeZero N] in
lemma lcls_conn {X : Finset (scaleGrid S (n + 1)).Idx} {a} (ha : a ∈ X) : d.LConn hj 𝔊 (d.lcls hj 𝔊 X a) := by
  have key : ∀ b, d.LR hj 𝔊 X a b → d.LR hj 𝔊 (d.lcls hj 𝔊 X a) a b := fun b hb => by
    induction hb with
    | refl => exact Relation.ReflTransGen.refl
    | tail h hs ih => exact Relation.ReflTransGen.tail ih ⟨hs.1, mem_lcls.2 ⟨hs.2.1, h⟩, mem_lcls.2 ⟨hs.2.2, h.tail hs⟩⟩
  exact ⟨⟨a, mem_lcls.2 ⟨ha, Relation.ReflTransGen.refl⟩⟩, fun b hb c hc =>
    Relation.ReflTransGen.trans (LR_symm (key b (mem_lcls.1 hb).2)) (key c (mem_lcls.1 hc).2)⟩

omit [NeZero N] in
lemma classes_biUnion (X : Finset (scaleGrid S (n + 1)).Idx) : (d.classes hj 𝔊 X).biUnion id = X := by
  ext b
  rw [Finset.mem_biUnion]
  constructor
  · rintro ⟨C, hC, hb⟩
    obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hC
    exact (mem_lcls.1 hb).1
  · exact fun hb => ⟨_, Finset.mem_image_of_mem _ hb, mem_lcls.2 ⟨hb, Relation.ReflTransGen.refl⟩⟩

omit [NeZero N] in
/-- **The linked classes of `X`** are a family. -/
theorem classes_fam {X : Finset (scaleGrid S (n + 1)).Idx} (hX : ∀ g ∈ 𝔊, coarseSet S hj (d.D g) ⊆ X) :
    d.Fam hj 𝔊 (d.classes hj 𝔊 X) where
  conn C hC := by
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hC
    exact lcls_conn ha
  sep C hC C' hC' hne h := by
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hC
    obtain ⟨a', ha', rfl⟩ := Finset.mem_image.1 hC'
    obtain ⟨c, hc, c', hc', h⟩ := h
    have h1 := mem_lcls.1 hc
    have h2 := mem_lcls.1 hc'
    refine hne ?_
    rw [← lcls_eq h1.2, ← lcls_eq h2.2]
    rcases h with rfl | h
    · rfl
    · exact (lcls_eq (Relation.ReflTransGen.single ⟨Or.inl h, h1.1, h2.1⟩)).symm
  cov g hg := by
    obtain ⟨c, hc⟩ := coarse_nonempty (hj := hj) (d.D_ne g)
    exact ⟨_, Finset.mem_image_of_mem _ (hX g hg hc), fun c' hc' =>
      mem_lcls.2 ⟨hX g hg hc', Relation.ReflTransGen.single ⟨Or.inr ⟨g, hg, hc, hc'⟩, hX g hg hc, hX g hg hc'⟩⟩⟩

omit [NeZero N] in
lemma Fam_eq {𝒞 : Finset (Finset (scaleGrid S (n + 1)).Idx)} (h : d.Fam hj 𝔊 𝒞) {C C'} (hC : C ∈ 𝒞) (hC' : C' ∈ 𝒞) {a}
    (ha : a ∈ C) (ha' : a ∈ C') : C = C' := by
  by_contra hne
  exact h.sep C hC C' hC' hne ⟨a, ha, a, ha', Or.inl rfl⟩

omit [NeZero N] in
/-- **A family** consists of the linked classes of its union. -/
theorem Fam_classes {𝒞 : Finset (Finset (scaleGrid S (n + 1)).Idx)} (h : d.Fam hj 𝔊 𝒞) :
    d.classes hj 𝔊 (𝒞.biUnion id) = 𝒞 := by
  have hsub : ∀ C ∈ 𝒞, C ⊆ 𝒞.biUnion id := fun C hC c hc => Finset.mem_biUnion.2 ⟨C, hC, hc⟩
  have key : ∀ C ∈ 𝒞, ∀ a ∈ C, d.lcls hj 𝔊 (𝒞.biUnion id) a = C := fun C hC a ha => by
    refine Finset.Subset.antisymm (fun b hb => ?_) fun b hb =>
      mem_lcls.2 ⟨hsub C hC hb, LR_mono (hsub C hC) ((h.conn C hC).2 a ha b hb)⟩
    have h1 := (mem_lcls.1 hb).2
    clear hb
    induction h1 with
    | refl => exact ha
    | @tail u v _ hs ih =>
      obtain ⟨C', hC', hv⟩ := Finset.mem_biUnion.1 hs.2.2
      rcases hs.1 with h2 | ⟨g, hg, h2, h3⟩
      · have : C = C' := by
          by_contra hne
          exact h.sep C hC C' hC' hne ⟨u, ih, v, hv, Or.inr h2⟩
        rw [this]; exact hv
      · obtain ⟨C₁, hC₁, h4⟩ := h.cov g hg
        rw [Fam_eq h hC hC₁ ih (h4 h2)]; exact h4 h3
  ext C
  constructor
  · intro hC
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hC
    obtain ⟨C, hC, haC⟩ := Finset.mem_biUnion.1 ha
    rw [key C hC a haC]; exact hC
  · intro hC
    obtain ⟨a, ha⟩ := (h.conn C hC).1
    rw [← key C hC a ha]; exact Finset.mem_image_of_mem _ (hsub C hC ha)

omit [NeZero N] in
/-- A member of a family without marked factors is a polymer. -/
theorem Fam_conn {𝒞 : Finset (Finset (scaleGrid S (n + 1)).Idx)} (h : d.Fam hj 𝔊 𝒞) {C} (hC : C ∈ 𝒞) (h0 : d.inn hj 𝔊 C = ∅) :
    (scaleGrid S (n + 1)).Conn C := by
  refine conn_iff.2 ⟨(h.conn C hC).1, fun a ha b hb => ?_⟩
  have h1 := (h.conn C hC).2 a ha b hb
  clear hb
  induction h1 with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hs ih =>
    refine ih.tail ⟨hs.1.resolve_right ?_, hs.2⟩
    rintro ⟨g, hg, h2, -⟩
    obtain ⟨C₁, hC₁, h4⟩ := h.cov g hg
    rw [← Fam_eq h hC hC₁ hs.2.1 (h4 h2)] at h4
    exact absurd (h0 ▸ (Finset.mem_filter.2 ⟨hg, h4⟩ : g ∈ d.inn hj 𝔊 C)) (Finset.notMem_empty g)

omit [NeZero N] in
/-- A polymer is a single linked class. -/
lemma LConn_of_conn {C : Finset (scaleGrid S (n + 1)).Idx} (h : (scaleGrid S (n + 1)).Conn C) : d.LConn hj 𝔊 C := by
  obtain ⟨h1, h2⟩ := conn_iff.1 h
  refine ⟨h1, fun a ha b hb => ?_⟩
  have h3 := h2 a ha b hb
  clear hb
  induction h3 with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hs ih => exact Relation.ReflTransGen.tail ih ⟨Or.inl hs.1, hs.2⟩

end Classes

/-! ### The activities -/

set_option hygiene false in
local notation "TT" => walkSeq S n mw hmw hC

variable {G : GaugeGroup N} {hG : G.LieInput} {rM : ℝ} {F : ActNums} {S : SeqDom} {n : ℕ} {hj : n + 1 ≤ S.k}
  {mw : ℕ} {hmw : mw ≤ (oldSeq S n).mM} {hC : RetainedBaseCells (oldSeq S n) mw} {γ CD : ℝ}
  {ΩD : Set (Tor (ellT S.L S.mT))} [Fact (S.IsWide ΩD)] (A : ActStep hG rM F hj hmw hC ΩD γ CD) {Λ : Finset (scaleGrid S (n + 1)).Idx} {Sb : Set (Bd S n)}
  {Pr : Type*} [NormedAddCommGroup Pr] [NormedSpace ℂ Pr] {𝓛 : Set Pr} {𝔸 : Type*} [NormedCommRing 𝔸] [NormedAlgebra ℂ 𝔸]
  {Gm : Type*} {κ E₀ εV t : ℝ} (d : FluctData G S n Λ Sb 𝓛 𝔸 Gm κ E₀ εV t)

/-- The union of cubes `C` of `π_{n+1}` meets `Λ`. -/
def MeetsC (Λ C : Finset (scaleGrid S (n + 1)).Idx) : Prop := (gset S (n + 1) C ∩ gset S (n + 1) Λ).Nonempty

/-- The activity of `Z` vanishes unless `Z` contains the sets of the marked factors. -/
lemma actH_zero_cover {𝔊' : Finset Gm} {Z : Finset (scaleGrid S (n + 1)).Idx} (h : ∃ g ∈ 𝔊', ¬ coarseSet S hj (d.D g) ⊆ Z)
    (q : Quad (TT) N) (l : Pr) : A.actH d 𝔊' Z q l = 0 := by
  obtain ⟨g, hg, h⟩ := h
  exact Finset.sum_eq_zero fun p hp => absurd (((coarse_Z0 d 𝔊' p.1 p.2 Z).1 ((pairs_mem d).1 hp).2.2.2.1).2.1 g hg) h

/-- The activity of the empty set vanishes. -/
lemma actH_empty (𝔊' : Finset Gm) (q : Quad (TT) N) (l : Pr) : A.actH d 𝔊' ∅ q l = 0 :=
  Finset.sum_eq_zero fun p hp => by
    obtain ⟨-, -, h1, h2⟩ := (pairs_mem d).1 hp
    obtain ⟨c, hc⟩ := coarse_nonempty (hj := hj) h1
    exact absurd (h2.1 hc) (Finset.notMem_empty c)

/-- **The activity without marked factors vanishes** unless `Z` meets `Λ`. -/
lemma actH_zero_meet (hSΛ : ∀ b ∈ Sb, levelPoint S n b.2 ∈ gset S (n + 1) Λ) {Z : Finset (scaleGrid S (n + 1)).Idx}
    (h : ¬ MeetsC Λ Z) (q : Quad (TT) N) (l : Pr) : A.actH d ∅ Z q l = 0 := by
  have hn : n ≤ S.k := Nat.le_of_succ_le hj
  have hpt : ∀ {Y : Finset (scaleGrid S n).Idx} {x : Tor (ellT S.L S.mT)}, x ∈ gset S n Y → coarseSet S hj Y ⊆ Z →
      x ∈ gset S (n + 1) Λ → False := fun {Y x} h1 h2 h3 => by
    obtain ⟨C, hC'⟩ := cubesAt_nonempty (S := S) hj x
    have h4 := (Finset.mem_filter.1 hC').2
    exact h ⟨x, mem_iUnion₂.2 ⟨C, h2 (coarse_of_mem h1 h4), h4⟩, h3⟩
  refine Finset.sum_eq_zero fun p hp => ?_
  obtain ⟨h1, h2, ⟨c, hc⟩, h3⟩ := (pairs_mem d).1 hp
  obtain ⟨k1, -, k3⟩ := (coarse_Z0 d ∅ p.1 p.2 Z).1 h3.1
  rw [Z0_eq] at hc
  rcases Finset.mem_union.1 hc with hc | hc
  · rcases Finset.mem_union.1 hc with hc | hc
    · obtain ⟨Y, hY, -⟩ := Finset.mem_biUnion.1 hc
      obtain ⟨x, hx1, hx2⟩ := (h1 Y hY).2
      exact (hpt hx1 (k1 Y hY) hx2).elim
    · obtain ⟨g, hg, -⟩ := Finset.mem_biUnion.1 hc
      exact absurd hg (Finset.notMem_empty g)
  · obtain ⟨b, hb, -⟩ := Finset.mem_biUnion.1 hc
    obtain ⟨c', hc'⟩ := cubesAt_nonempty S hn (levelPoint S n b.2)
    exact (hpt (Y := endB b) (mem_iUnion₂.2 ⟨c', Finset.mem_union_left _ hc', (Finset.mem_filter.1 hc').2⟩) (k3 b hb)
      (hSΛ b (h2 b hb).1)).elim

variable [NormOneClass 𝔸] [CompleteSpace 𝔸] [FiniteDimensional ℂ Pr] {cA CA Cr : ℝ}
  (hc : ActConst F N (Module.finrank ℝ (HS hG)) cA CA Cr)
  (hcond : ActCond F S cA CA κ εV t) {U : Config N (SequenceAverages.N0 (TT))} (hU : ∀ μ x, U μ x ∈ G.carrier)
  (hSb : Sb ⊆ bStarO S n) (h𝓛 : IsOpen 𝓛) {w : Pr → QuadCoord hG (S := TT)} (hw : AnalyticOnNhd ℂ w 𝓛)
  (hadm : ∀ l ∈ 𝓛, A.AdmT Finset.univ CA U (w l)) {l : Pr} (hl : l ∈ 𝓛)

include hc hcond hU hSb h𝓛 hw hadm hl in
/-- **`lem:fluctuation-identity`(iii)**: the activity of a union of pairwise compatible sets is the product of the
activities. -/
theorem actH_fam {𝒞 : Finset (Finset (scaleGrid S (n + 1)).Idx)} (hne : 𝒞.Nonempty) : ∀ {𝔊' : Finset Gm},
    (∀ C ∈ 𝒞, C.Nonempty) → (∀ C ∈ 𝒞, ∀ C' ∈ 𝒞, C ≠ C' → ¬ PolymerGrid.NotSim C C') →
    (∀ g ∈ 𝔊', ∃ C ∈ 𝒞, coarseSet S hj (d.D g) ⊆ C) →
    A.actH d 𝔊' (𝒞.biUnion id) (pt hG U (w l)) l = ∏ C ∈ 𝒞, A.actH d (d.inn hj 𝔊' C) C (pt hG U (w l)) l := by
  induction hne using Finset.Nonempty.cons_induction with
  | singleton C =>
    intro 𝔊' _ _ hcov
    rw [Finset.singleton_biUnion, Finset.prod_singleton]
    have e : d.inn hj 𝔊' C = 𝔊' := Finset.filter_true_of_mem fun g hg => by
      obtain ⟨C', hC', h⟩ := hcov g hg
      rwa [Finset.mem_singleton.1 hC'] at h
    rw [e]; rfl
  | cons C 𝒞 hC h𝒞 ih =>
    intro 𝔊' hN hsep hcov
    have hC1 : C ∈ Finset.cons C 𝒞 hC := Finset.mem_cons_self _ _
    have hC2 : ∀ {C'}, C' ∈ 𝒞 → C' ∈ Finset.cons C 𝒞 hC := fun h => Finset.mem_cons_of_mem h
    have hs : ∀ C' ∈ 𝒞, ¬ PolymerGrid.NotSim C C' := fun C' hC' => hsep C hC1 C' (hC2 hC') fun h => hC (h ▸ hC')
    have hsU : ¬ PolymerGrid.NotSim C (𝒞.biUnion id) := by
      rintro ⟨c, hc1, c', hc2, h⟩
      obtain ⟨C', hC', hc3⟩ := Finset.mem_biUnion.1 hc2
      exact hs C' hC' ⟨c, hc1, c', hc3, h⟩
    obtain ⟨𝔊₂, h𝔊₂⟩ : ∃ 𝔊₂ : Finset Gm, 𝔊₂ = 𝔊'.filter fun g => ¬ coarseSet S hj (d.D g) ⊆ C := ⟨_, rfl⟩
    have hcov2 : ∀ g ∈ 𝔊₂, ∃ C' ∈ 𝒞, coarseSet S hj (d.D g) ⊆ C' := fun g hg => by
      rw [h𝔊₂] at hg
      obtain ⟨C', hC', h⟩ := hcov g (Finset.mem_filter.1 hg).1
      rcases Finset.mem_cons.1 hC' with rfl | h'
      · exact absurd h (Finset.mem_filter.1 hg).2
      · exact ⟨C', h', h⟩
    have e1 : d.inn hj 𝔊' C ∪ 𝔊₂ = 𝔊' := by rw [h𝔊₂]; exact Finset.filter_union_filter_not_eq _ _
    have hd : Disjoint (d.inn hj 𝔊' C) 𝔊₂ := by rw [h𝔊₂]; exact Finset.disjoint_filter_filter_not _ _ _
    have h1 := actH_mul A d hc hcond hU hSb h𝓛 hw hsU (fun l hl => (hadm l hl).mono (Finset.subset_univ _)) hd (hN C hC1)
      (h𝒞.elim fun C' hC' => (hN C' (hC2 hC')).mono fun c hc => Finset.mem_biUnion.2 ⟨C', hC', hc⟩)
      (fun g hg => (Finset.mem_filter.1 hg).2) (fun g hg => (hcov2 g hg).elim fun C' h => h.2.trans fun c hc =>
        Finset.mem_biUnion.2 ⟨C', h.1, hc⟩) hl
    rw [e1] at h1
    rw [Finset.cons_eq_insert, Finset.biUnion_insert, Finset.prod_insert hC]
    refine h1.trans (congrArg _ ((ih (fun C' hC' => hN C' (hC2 hC')) (fun C₁ h₁ C₂ h₂ => hsep C₁ (hC2 h₁) C₂ (hC2 h₂)) hcov2).trans ?_))
    refine Finset.prod_congr rfl fun C' hC' => ?_
    have e2 : d.inn hj 𝔊₂ C' = d.inn hj 𝔊' C' := by
      ext g
      unfold FluctData.inn
      rw [h𝔊₂, Finset.mem_filter, Finset.mem_filter, Finset.mem_filter]
      exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, fun h3 => not_both (hs C' hC') (d.D_ne g) h3 h.2⟩, h.2⟩⟩
    rw [e2]

end WalkFamilies
end CoreLean

end
