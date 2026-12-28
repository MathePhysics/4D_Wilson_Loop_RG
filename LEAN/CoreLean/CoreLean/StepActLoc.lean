/-
The operators with parameters of an activity on a set `Z = Z¹ ∪ Z²` whose parts share neither a cube nor a wall (the proof
of `lem:fluctuation-identity`(iii) of BALABAN_CORE.tex, at the step).

* `ActStep.cls ω`: the cubes of `π_{n+1}` which meet `X⁺(ω)`; `cls_reach`: any two are joined through walls inside this set;
  `cf_eq`: `s_ω` is the product of `s` over `cls ω ∖ Z'_0`;
* `cls_sub`, `cls_one`: if `s_ω ≠ 0` then `cls ω ⊆ Z`, and if a cube of `Z¹` belongs to it, `cls ω ⊆ Z¹`; `cf_part`: then
  `s_ω` for the centre `Z_0¹ ∪ Z_0²` is `s_ω` for the centre `Z_0¹`;
* `gen_zero`, `gen_eq`: the consequences for the operators with parameters of a family of walk terms;
* `KΓ_sub`: the family of `Γ_{S'}` for `S' ⊆ S` is the restriction of the family of `Γ_S`, term by term.
-/
module

public import CoreLean.ContractedComps
public import CoreLean.StepActData
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite

@[expose] public section

open Set MeasureTheory Filter
open scoped Classical Matrix Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkBridge WalkLocal PartitionUnity MultiscaleAverages
  RetainedGauge RetainedUnit SequenceOperators CompressedInverse ConcretePairing RetainedSmallField ComplexGauss
  ConjAlgebra ActStep Contracted Contracted.Grid

/-! ### The centres of the cubes -/

lemma gctr_wallNbr (S : SeqDom) {j : ℕ} (hj : j ≤ S.k) (C : (scaleGrid S j).Idx) (μ : Fin 4) :
    gctr S j (wallNbr (ZMod (scaleGrid S j).n) C (μ, true)) =
      gctr S j C + Pi.single μ ((gridSide S (S.L ^ S.mM) j : ℝ) : AddCircle (ellT S.L S.mT)) := by
  have key : ∀ (p : ℝ) (_ : gridSide S (S.L ^ S.mM) j * (scaleCells S j : ℝ) = p),
      (fun ν => ((gridSide S (S.L ^ S.mM) j * ((wallNbr (ZMod (scaleCells S j)) C (μ, true) ν).val : ℝ) : ℝ) : AddCircle p)) =
        (fun ν => ((gridSide S (S.L ^ S.mM) j * ((C ν).val : ℝ) : ℝ) : AddCircle p)) +
          Pi.single μ ((gridSide S (S.L ^ S.mM) j : ℝ) : AddCircle p) := by
    rintro p rfl
    exact DomainGrid.centre_wallNbr (s := gridSide S (S.L ^ S.mM) j) (N := scaleCells S j) C μ
  exact key _ (scale_period S hj)

lemma gctr_lat (S : SeqDom) {j : ℕ} (hj : j ≤ S.k) (C : (scaleGrid S j).Idx) :
    gctr S j C ∈ Lat (ellT S.L S.mT) (gridSide S (S.L ^ S.mM) j) := by
  have key : ∀ (p : ℝ) (_ : gridSide S (S.L ^ S.mM) j * (scaleCells S j : ℝ) = p),
      (fun ν => ((gridSide S (S.L ^ S.mM) j * ((C ν).val : ℝ) : ℝ) : AddCircle p)) ∈ Lat p (gridSide S (S.L ^ S.mM) j) := by
    rintro p rfl
    exact DomainGrid.centre_mem_lat (s := gridSide S (S.L ^ S.mM) j) (N := scaleCells S j) C
  exact key _ (scale_period S hj)

/-- The centre of a cube lies in no other cube. -/
lemma centre_cell {s : ℝ} (hs : 0 < s) {K : ℕ} [NeZero K] {k k' : Fin 4 → ZMod K}
    (h : CoreLean.centre s K k ∈ cell s (CoreLean.centre s K k')) : k = k' := by
  refine DomainGrid.centre_injective hs ?_
  by_contra hne
  have h1 := (cells_inter hs (Nat.pos_of_ne_zero (NeZero.ne K)) (mul_comm _ _) (DomainGrid.centre_mem_lat k)
    (DomainGrid.centre_mem_lat k') hne (Metric.mem_closedBall_self (by linarith only [hs])) h).1
  rw [sub_self, norm_zero] at h1
  linarith only [h1, hs]

lemma gctr_cell (S : SeqDom) {j : ℕ} (hj : j ≤ S.k) {C C' : (scaleGrid S j).Idx}
    (h : gctr S j C ∈ cell (gridSide S (S.L ^ S.mM) j) (gctr S j C')) : C = C' := by
  have key : ∀ (p : ℝ) (_ : gridSide S (S.L ^ S.mM) j * (scaleCells S j : ℝ) = p),
      (fun ν => ((gridSide S (S.L ^ S.mM) j * ((C ν).val : ℝ) : ℝ) : AddCircle p)) ∈
        cell (gridSide S (S.L ^ S.mM) j) (fun ν => ((gridSide S (S.L ^ S.mM) j * ((C' ν).val : ℝ) : ℝ) : AddCircle p)) →
      C = C' := by
    rintro p rfl h
    exact centre_cell (K := scaleCells S j) (gridSide_pos S S.mM j) h
  exact key _ (scale_period S hj) h

lemma cell_not_sub (S : SeqDom) {j : ℕ} (hj : j ≤ S.k) {C : (scaleGrid S j).Idx} {Z : Finset (scaleGrid S j).Idx} (h : C ∉ Z) :
    ¬ cell (gridSide S (S.L ^ S.mM) j) (gctr S j C) ⊆ gset S j Z := fun hsub => by
  have h1 : gctr S j C ∈ cell (gridSide S (S.L ^ S.mM) j) (gctr S j C) :=
    Metric.mem_closedBall_self (by linarith only [gridSide_pos S S.mM j])
  obtain ⟨C', hC', h2⟩ := mem_iUnion₂.1 (hsub h1)
  exact h (gctr_cell S hj h2 ▸ hC')

variable {N : ℕ} [NeZero N]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

set_option hygiene false in
local notation "TT" => walkSeq S n mw hmw hC

namespace ActStep

variable {G : GaugeGroup N} {hG : G.LieInput} {rM : ℝ} {F : ActNums} {S : SeqDom} {n : ℕ} {hj : n + 1 ≤ S.k}
  {mw : ℕ} {hmw : mw ≤ (oldSeq S n).mM} {hC : RetainedBaseCells (oldSeq S n) mw} {γ CD : ℝ}
  {ΩD : Set (Tor (ellT S.L S.mT))} [Fact (S.IsWide ΩD)] (A : ActStep hG rM F hj hmw hC ΩD γ CD)

omit [NeZero N] in
lemma coarseSet_union (Y₁ Y₂ : Finset (scaleGrid S n).Idx) :
    coarseSet S hj (Y₁ ∪ Y₂) = coarseSet S hj Y₁ ∪ coarseSet S hj Y₂ := by
  have h : ∀ X Y : Finset (scaleGrid S n).Idx, tilde (X ∪ Y) = tilde X ∪ tilde Y := fun X Y => by
    ext c
    simp only [Contracted.Grid.tilde, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, or_and_right, exists_or]
  unfold coarseSet prime
  rw [h, h, h]
  exact Finset.image_union _ _

/-! ### The cubes of a walk -/

/-- The cubes of `π_{n+1}` which meet `X⁺(ω)`. -/
def cls (ω : RWalk A.hD F.RW) : Finset (scaleGrid S (n + 1)).Idx :=
  Finset.univ.filter fun C => (cell (gridSide S (S.L ^ S.mM) (n + 1)) (gctr S (n + 1) C) ∩ Xplus (S := TT) n ω).Nonempty

variable {A}

lemma mem_cls {ω : RWalk A.hD F.RW} {C : (scaleGrid S (n + 1)).Idx} :
    C ∈ A.cls ω ↔ (cell (gridSide S (S.L ^ S.mM) (n + 1)) (gctr S (n + 1) C) ∩ Xplus (S := TT) n ω).Nonempty :=
  Finset.mem_filter.trans ⟨fun h => h.2, fun h => ⟨Finset.mem_univ _, h⟩⟩

/-- **The cubes which meet `X⁺(ω)` are joined through walls.** -/
theorem cls_reach {ω : RWalk A.hD F.RW} {C C' : (scaleGrid S (n + 1)).Idx} (h : C ∈ A.cls ω) (h' : C' ∈ A.cls ω) :
    Reach (A.cls ω) C C' := by
  have hs := gridSide_pos S S.mM (n + 1)
  have hw : ∀ D : (scaleGrid S (n + 1)).Idx, D ∈ A.cls ω ↔
      gctr S (n + 1) D ∈ walkCells (S := TT) (gridSide S (S.L ^ S.mM) (n + 1)) n ω := fun D =>
    mem_cls.trans ⟨fun h => ⟨gctr_lat S hj D, h⟩, fun h => h.2⟩
  have hp : ellT (TT).L (TT).mT = scaleCells S (n + 1) * gridSide S (S.L ^ S.mM) (n + 1) := by
    rw [mul_comm]; exact (scale_period S hj).symm
  have h1 := walk_cells_reach (S := TT) hs hp n ω ((hw C).1 h) ((hw C').1 h')
  have key : ∀ v, Relation.ReflTransGen (StepIn (ellT (TT).L (TT).mT) (gridSide S (S.L ^ S.mM) (n + 1))
      (walkCells (S := TT) (gridSide S (S.L ^ S.mM) (n + 1)) n ω)) (gctr S (n + 1) C) v →
      ∃ D, gctr S (n + 1) D = v ∧ D ∈ A.cls ω ∧ Reach (A.cls ω) C D := fun v hv => by
    induction hv with
    | refl => exact ⟨C, rfl, h, Relation.ReflTransGen.refl⟩
    | tail _ hab ih =>
      obtain ⟨D, rfl, hD, hCD⟩ := ih
      obtain ⟨-, hw', μ, hμ⟩ := hab
      obtain ⟨D', rfl⟩ := exists_gctr S hj hw'.1
      have hD' := (hw D').2 hw'
      by_cases hne : D = D'
      · subst hne; exact ⟨D, rfl, hD, hCD⟩
      · refine ⟨D', rfl, hD', hCD.tail ⟨?_, hD, hD'⟩⟩
        rcases hμ with hμ | hμ
        · exact ⟨hne, (μ, true), gctr_injective S hj (hμ.trans (gctr_wallNbr S hj D μ).symm)⟩
        · exact SimpleGraph.Adj.symm (show (wallGraph (ZMod (scaleGrid S (n + 1)).n)).Adj D' D from
            ⟨Ne.symm hne, (μ, true), gctr_injective S hj (hμ.trans (gctr_wallNbr S hj D' μ).symm)⟩)
  obtain ⟨D, hD, -, hr⟩ := key _ h1
  rwa [gctr_injective S hj hD] at hr

/-- **`s_ω`** as a product over cubes. -/
theorem cf_eq (Z : Finset (scaleGrid S n).Idx) (s : (scaleGrid S (n + 1)).Idx → ℂ) (ω : RWalk A.hD F.RW) :
    A.cf Z s ω = ∏ C ∈ A.cls ω \ coarseSet S hj Z, s C := by
  have e : cellsP (S := TT) A.hmn (gset S (n + 1) (coarseSet S hj Z)) ω =
      (A.cls ω \ coarseSet S hj Z).image (gctr S (n + 1)) := by
    ext c
    refine mem_cellsP.trans (Iff.trans ?_ Finset.mem_image.symm)
    have e1 : piSide (S := TT) (S.mM + 1) n = gridSide S (S.L ^ S.mM) (n + 1) := piSide_step S n
    constructor
    · rintro ⟨hc, y, hy, hyc⟩
      obtain ⟨C, hCZ, rfl⟩ := exists_of_paramCubes S hj _ hc
      rw [e1] at hyc
      exact ⟨C, Finset.mem_sdiff.2 ⟨mem_cls.2 ⟨y, hyc, hy⟩, hCZ⟩, rfl⟩
    · rintro ⟨C, hC', rfl⟩
      obtain ⟨h1, h2⟩ := Finset.mem_sdiff.1 hC'
      obtain ⟨y, hyc, hy⟩ := mem_cls.1 h1
      refine ⟨⟨?_, ?_⟩, y, hy, ?_⟩
      · rw [e1]; exact gctr_lat S hj C
      · rw [e1]; exact cell_not_sub S hj h2
      · rw [e1]; exact hyc
  unfold cf cellParam
  rw [e]
  exact (Finset.prod_image fun C _ C' _ h => gctr_injective S hj h).trans
    (Finset.prod_congr rfl fun C _ => sTor_gctr S hj s C)

lemma cls_sub {Z : Finset (scaleGrid S n).Idx} {W : Finset (scaleGrid S (n + 1)).Idx} (hW : coarseSet S hj Z ⊆ W)
    {s : (scaleGrid S (n + 1)).Idx → ℂ} (hs0 : ∀ C, C ∉ W → s C = 0) {ω : RWalk A.hD F.RW} (h : A.cf Z s ω ≠ 0) :
    A.cls ω ⊆ W := fun C hC' => by
  by_contra hCW
  rw [cf_eq] at h
  exact h (Finset.prod_eq_zero (Finset.mem_sdiff.2 ⟨hC', fun h' => hCW (hW h')⟩) (hs0 C hCW))

/-- **A walk which meets a cube of `Z¹` stays in `Z¹`.** -/
lemma cls_one {Z₁ Z₂ : Finset (scaleGrid S (n + 1)).Idx} (hsep : ¬ PolymerGrid.NotSim Z₁ Z₂) {ω : RWalk A.hD F.RW}
    (hω : A.cls ω ⊆ Z₁ ∪ Z₂) {C : (scaleGrid S (n + 1)).Idx} (hC1 : C ∈ Z₁) (hCω : C ∈ A.cls ω) : A.cls ω ⊆ Z₁ := fun C' hC' => by
  have h1 : C' ∈ comp (Z₁ ∪ Z₂) C := Finset.mem_filter.2 ⟨hω hC', (cls_reach hCω hC').mono hω⟩
  rw [comp_union_left hsep hC1] at h1
  exact comp_subset _ _ h1

omit [NeZero N] in
lemma disj_of_sep {g : Grid} {X Y : Finset g.Idx} (h : ¬ PolymerGrid.NotSim X Y) : ∀ C ∈ X, C ∉ Y := fun C h1 h2 =>
  h ⟨C, h1, C, h2, Or.inl rfl⟩

/-- **The parameter of a walk which meets a cube of `Z¹`.** -/
theorem cf_part {Y₁ Y₂ : Finset (scaleGrid S n).Idx} {Z₁ Z₂ : Finset (scaleGrid S (n + 1)).Idx}
    (hsep : ¬ PolymerGrid.NotSim Z₁ Z₂) (h₁ : coarseSet S hj Y₁ ⊆ Z₁) (h₂ : coarseSet S hj Y₂ ⊆ Z₂)
    (s : (scaleGrid S (n + 1)).Idx → ℂ) {ω : RWalk A.hD F.RW} {C : (scaleGrid S (n + 1)).Idx} (hC1 : C ∈ Z₁)
    (hCω : C ∈ A.cls ω) :
    A.cf (Y₁ ∪ Y₂) (A.ext0 (Y₁ ∪ Y₂) (Z₁ ∪ Z₂) s) ω = A.cf Y₁ (A.ext0 Y₁ Z₁ s) ω := by
  have hun : coarseSet S hj (Y₁ ∪ Y₂) = coarseSet S hj Y₁ ∪ coarseSet S hj Y₂ := coarseSet_union Y₁ Y₂
  by_cases hω : A.cls ω ⊆ Z₁ ∪ Z₂
  · have h := cls_one hsep hω hC1 hCω
    have hnot : ∀ C' ∈ A.cls ω, (C' ∉ coarseSet S hj (Y₁ ∪ Y₂) ↔ C' ∉ coarseSet S hj Y₁) := fun C' hC' => by
      rw [hun, Finset.mem_union, not_or]
      exact ⟨fun h' => h'.1, fun h' => ⟨h', fun h'' => disj_of_sep hsep C' (h hC') (h₂ h'')⟩⟩
    rw [cf_eq, cf_eq]
    have e : A.cls ω \ coarseSet S hj (Y₁ ∪ Y₂) = A.cls ω \ coarseSet S hj Y₁ := by
      ext C'
      rw [Finset.mem_sdiff, Finset.mem_sdiff]
      exact and_congr_right fun hC' => hnot C' hC'
    rw [e]
    refine Finset.prod_congr rfl fun C' hC' => ?_
    obtain ⟨h3, h4⟩ := Finset.mem_sdiff.1 hC'
    unfold ext0
    rw [ite_eq_left (show C' ∈ Z₁ ∪ Z₂ ∧ C' ∉ coarseSet S hj (Y₁ ∪ Y₂) from
      ⟨hω h3, (hnot C' h3).2 h4⟩), ite_eq_left (show C' ∈ Z₁ ∧ C' ∉ coarseSet S hj Y₁ from ⟨h h3, h4⟩)]
  · obtain ⟨C', hC', hCn⟩ := Finset.not_subset.1 hω
    have e1 : A.cf (Y₁ ∪ Y₂) (A.ext0 (Y₁ ∪ Y₂) (Z₁ ∪ Z₂) s) ω = 0 := by
      by_contra h0
      exact hCn (cls_sub (by rw [hun]; exact Finset.union_subset_union h₁ h₂) (A.ext0_zero s) h0 hC')
    have e2 : A.cf Y₁ (A.ext0 Y₁ Z₁ s) ω = 0 := by
      by_contra h0
      exact hCn (Finset.mem_union_left _ (cls_sub h₁ (A.ext0_zero s) h0 hC'))
    rw [e1, e2]

/-! ### The operators with parameters of a family -/

variable {I : Type} {ω : I → RWalk A.hD F.RW} {b : I → ℝ} {K : I → Quad (TT) N → (LBond (TT) → Matrix (Fin N) (Fin N) ℂ) →L[ℂ] (LBond (TT) → Matrix (Fin N) (Fin N) ℂ)}
  {B δ : ℝ} {p : ℤ} {Φ : Quad (TT) N}

/-- A term which does not vanish at the bond `c` has a walk which meets every cube containing the first end of `c`, and all
the cubes containing the first end of a bond at which the function does not vanish. -/
theorem fam_sees (hK : IsWalkFamily G (dataKind (TT)) (dataKind (TT)) (F.dom G γ (T := TT) n (hM := A.hM) (hR := A.hR))
      B p δ ω b K) {ι : I}
    (hadm : Admissible A.hD F.RW (F.dom G γ (T := TT) n (hM := A.hM) (hR := A.hR)) (ω ι).X Φ) {f : LBond (TT) → Mat}
    {c : LBond (TT)} (hne : K ι Φ f c ≠ 0) :
    (∀ C, (TT).ef (cm c) ∈ cell (gridSide S (S.L ^ S.mM) (n + 1)) (gctr S (n + 1) C) → C ∈ A.cls (ω ι)) ∧
      ∃ c', f c' ≠ 0 ∧ ∀ C, (TT).ef (cm c') ∈ cell (gridSide S (S.L ^ S.mM) (n + 1)) (gctr S (n + 1) C) → C ∈ A.cls (ω ι) := by
  constructor
  · have hyin : (layerInitialCenter c).1 ∈ enl (ω ι).first.1 ((ω ι).first.2 + 4) := by
      by_contra hy
      have h1 := hK.vanishes_first ι Φ hadm f (layerInitialCenter c) hy
      have h2 := le_dataKind_blk (N := N) (TT) Φ.U (K ι Φ f) (c := c) rfl
      rw [h1] at h2
      exact hne (norm_le_zero_iff.1 h2)
    rw [layerInitialCenter_val (TT) A.hRM] at hyin
    intro C hC'
    exact mem_cls.2 ⟨_, hC', X_sub_Xplus n (ω ι) (enl4_sub_X (ω ι) (ω ι).first_mem hyin)⟩
  · by_contra hcon
    have h0 : (dataKind (TT)).rest (enl (ω ι).last.1 ((ω ι).last.2 + 4)) f = 0 := by
      funext c'
      show (if BlockFormDirichlet.LayerBump.initialFine (TT) c' ∈ enl (ω ι).last.1 ((ω ι).last.2 + 4) then f c' else 0) = 0
      split_ifs with h
      · by_contra hf
        exact hcon ⟨c', hf, fun C hC' =>
          mem_cls.2 ⟨_, hC', X_sub_Xplus n (ω ι) (enl4_sub_X (ω ι) (ω ι).last_mem h)⟩⟩
      · rfl
    rw [hK.reads_last ι Φ hadm f, h0, map_zero] at hne
    exact hne rfl

omit [NeZero N] in
/-- The value at a bond of the operator with parameters. -/
lemma tsum_at {cf : I → ℂ} (hsum : Summable fun ι => cf ι • K ι Φ) (f : LBond (TT) → Mat) (c : LBond (TT)) :
    (∑' ι, cf ι • K ι Φ) f c = ∑' ι, cf ι • K ι Φ f c := by
  have h := ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : LBond (TT) => Mat) c).comp
    (ContinuousLinearMap.apply ℂ (LBond (TT) → Mat) f)).map_tsum hsum
  exact h

/-- **The operator with parameters does not join `Z¹` to its complement.** -/
theorem gen_zero (hK : IsWalkFamily G (dataKind (TT)) (dataKind (TT)) (F.dom G γ (T := TT) n (hM := A.hM) (hR := A.hR))
      B p δ ω b K) {Z : Finset (scaleGrid S n).Idx} {W : Finset (scaleGrid S (n + 1)).Idx} (hW : coarseSet S hj Z ⊆ W)
    {s : (scaleGrid S (n + 1)).Idx → ℂ} (hs0 : ∀ C, C ∉ W → s C = 0) (hsum : Summable fun ι => A.cf Z s (ω ι) • K ι Φ)
    (hΦ : Admissible A.hD F.RW (F.dom G γ (T := TT) n (hM := A.hM) (hR := A.hR)) (A.Zm W) Φ)
    {Z₁ : Finset (scaleGrid S (n + 1)).Idx} (h1 : ∀ ω : RWalk A.hD F.RW, A.cls ω ⊆ W → ∀ C ∈ Z₁, C ∈ A.cls ω → A.cls ω ⊆ Z₁)
    {c : LBond (TT)} (hc : (TT).ef (cm c) ∈ gset S (n + 1) Z₁) {f : LBond (TT) → Mat}
    (hf : ∀ c', f c' ≠ 0 → ∃ C, C ∉ Z₁ ∧ (TT).ef (cm c') ∈ cell (gridSide S (S.L ^ S.mM) (n + 1)) (gctr S (n + 1) C)) :
    (∑' ι, A.cf Z s (ω ι) • K ι Φ) f c = 0 := by
  rw [tsum_at hsum]
  refine (tsum_congr fun ι => ?_).trans tsum_zero
  by_cases h0 : A.cf Z s (ω ι) = 0
  · rw [h0, zero_smul]
  · by_cases hne : K ι Φ f c = 0
    · rw [hne, smul_zero]
    · obtain ⟨h2, c', hc', h3⟩ := fam_sees hK (hΦ.mono (A.cf_sub Z hW hs0 _ h0)) hne
      obtain ⟨C, hC', hcC⟩ := mem_iUnion₂.1 hc
      obtain ⟨C', hC1, hC2⟩ := hf c' hc'
      exact absurd (h1 _ (cls_sub hW hs0 h0) C hC' (h2 C hcC) (h3 C' hC2)) hC1

/-- **The operators with parameters for two centres** agree where the parameters of the walks and the terms do. -/
theorem gen_eq {K' : I → Quad (TT) N → (LBond (TT) → Mat) →L[ℂ] (LBond (TT) → Mat)}
    (hK : IsWalkFamily G (dataKind (TT)) (dataKind (TT)) (F.dom G γ (T := TT) n (hM := A.hM) (hR := A.hR)) B p δ ω b K)
    {Z Z' : Finset (scaleGrid S n).Idx} {W W' : Finset (scaleGrid S (n + 1)).Idx} (hW : coarseSet S hj Z ⊆ W)
    (hW' : coarseSet S hj Z' ⊆ W') (hWW : W' ⊆ W) {s s' : (scaleGrid S (n + 1)).Idx → ℂ} (hs0 : ∀ C, C ∉ W → s C = 0)
    (hs0' : ∀ C, C ∉ W' → s' C = 0) (hsum : Summable fun ι => A.cf Z s (ω ι) • K ι Φ)
    (hsum' : Summable fun ι => A.cf Z' s' (ω ι) • K' ι Φ)
    (hΦ : Admissible A.hD F.RW (F.dom G γ (T := TT) n (hM := A.hM) (hR := A.hR)) (A.Zm W) Φ)
    {Z₁ : Finset (scaleGrid S (n + 1)).Idx}
    (h1 : ∀ ω : RWalk A.hD F.RW, ∀ C ∈ Z₁, C ∈ A.cls ω → A.cf Z s ω = A.cf Z' s' ω)
    {c : LBond (TT)} (hc : (TT).ef (cm c) ∈ gset S (n + 1) Z₁) {f : LBond (TT) → Mat} (hf : ∀ ι, K' ι Φ f c = K ι Φ f c) :
    (∑' ι, A.cf Z s (ω ι) • K ι Φ) f c = (∑' ι, A.cf Z' s' (ω ι) • K' ι Φ) f c := by
  rw [tsum_at hsum, tsum_at hsum']
  refine tsum_congr fun ι => ?_
  rw [hf ι]
  by_cases hne : K ι Φ f c = 0
  · rw [hne, smul_zero, smul_zero]
  · by_cases h00 : A.cf Z s (ω ι) = 0 ∧ A.cf Z' s' (ω ι) = 0
    · rw [h00.1, h00.2]
    · have hadm : Admissible A.hD F.RW (F.dom G γ (T := TT) n (hM := A.hM) (hR := A.hR)) (ω ι).X Φ := by
        by_cases h0 : A.cf Z s (ω ι) = 0
        · refine hΦ.mono (A.cf_sub Z' (hW'.trans hWW) (fun C hC' => hs0' C fun h => hC' (hWW h)) _ fun h => h00 ⟨h0, h⟩)
        · exact hΦ.mono (A.cf_sub Z hW hs0 _ h0)
      obtain ⟨C, hC', hcC⟩ := mem_iUnion₂.1 hc
      rw [h1 _ C hC' ((fam_sees hK hadm hne).1 C hcC)]

/-! ### The bond set of the family of `Γ_S` -/

/-- A term of the second family of `Γ_S` is `1_SπM1_S` with `M` independent of `S`. -/
lemma useFams_sub {S : SeqDom} {n mw : ℕ} {hmw : mw ≤ (oldSeq S n).mM} {hC : RetainedBaseCells (oldSeq S n) mw}
    {G : GaugeGroup N} (hG : G.LieInput) {hM : 12 ≤ (TT).L ^ (TT).mM} {hR : 12 * (TT).L ≤ (TT).R}
    {ΩD : Set (Tor (ellT (TT).L (TT).mT))} {hD : GridDirichlet (TT) hM hR ΩD} [Fact (S.IsWide ΩD)] {RW RX : ℕ}
    (P : USEIn (N := N) mw hmw hC hD RW RX) (Sb : Set (Bd S n)) (ι : (useFams mw hmw hC hG Sb P).I) (Φ : Quad (TT) N) :
    ∃ M : (LBond (TT) → Mat) →L[ℂ] (LBond (TT) → Mat), ∀ S' : Set (Bd S n),
      (useFams mw hmw hC hG S' P).K ι Φ = ((restrS S n S').comp (projD hG (TT))).comp (M.comp (restrS S n S')) :=
  ⟨_, fun _ => rfl⟩

/-- A term of the family of `Γ_S` is `1_SπM1_S` with `M` independent of `S`. -/
lemma KΓ₀_sub (Sb : Set (Bd S n)) (ι : A.IΓ Sb) (Φ : Quad (TT) N) :
    ∃ M : (LBond (TT) → Mat) →L[ℂ] (LBond (TT) → Mat), ∀ S' : Set (Bd S n),
      A.KΓ₀ S' ι Φ = ((restrS S n S').comp (projD hG (TT))).comp (M.comp (restrS S n S')) := by
  rcases ι with ι | ι
  · exact ⟨_, fun _ => rfl⟩
  · obtain ⟨M, hM⟩ := useFams_sub hG _ Sb ι Φ
    exact ⟨M, fun S' => hM S'⟩

/-- **The family of `Γ_{S'}`, `S' ⊆ S`**, has the walks of the family of `Γ_S`, and its terms are the restrictions. -/
theorem KΓ_sub {Sb Sb' : Set (Bd S n)} (h : Sb' ⊆ Sb) :
    A.ωΓ Sb' = A.ωΓ Sb ∧ ∀ (ι : A.IΓ Sb) (Φ : Quad (TT) N) (f : LBond (TT) → Mat),
      (∀ c, c ∉ ulpS S mw hmw hC Sb' → f c = 0) → ∀ c ∈ ulpS S mw hmw hC Sb',
        A.KΓ Sb' ι Φ f c = A.KΓ Sb ι Φ f c := by
  refine ⟨rfl, fun ι Φ f hf c hc => ?_⟩
  have hr : ∀ (S' : Set (Bd S n)) (g : LBond (TT) → Mat) (c' : LBond (TT)), restrS S n S' g c' =
      if c' ∈ ulpS S mw hmw hC S' then g c' else 0 := fun S' g c' => by
    have h1 := @WalkFamilies.restrS_apply N S n S' g c'
    exact h1.trans (if_congr Iff.rfl rfl rfl)
  have key : ∀ (Φ' : Quad (TT) N) (g : LBond (TT) → Mat), (∀ c, c ∉ ulpS S mw hmw hC Sb' → g c = 0) →
      A.KΓ₀ Sb' ι Φ' g c = A.KΓ₀ Sb ι Φ' g c := fun Φ' g hg => by
    obtain ⟨M, hM⟩ := A.KΓ₀_sub Sb ι Φ'
    have hY : ∀ S' : Set (Bd S n), A.KΓ₀ S' ι Φ' g = restrS S n S' (projD hG (TT) (M (restrS S n S' g))) := fun S' => by
      rw [hM S']; rfl
    have e1 : ∀ S' : Set (Bd S n), Sb' ⊆ S' → restrS S n S' g = g := fun S' hS' => by
      funext c'
      refine (hr S' g c').trans ?_
      split_ifs with h'
      · rfl
      · exact (hg c' fun ⟨b, hb, h2⟩ => h' ⟨b, hS' hb, h2⟩).symm
    have e2 : ∀ S' : Set (Bd S n), Sb' ⊆ S' → A.KΓ₀ S' ι Φ' g c = projD hG (TT) (M g) c := fun S' hS' => by
      have hc' : c ∈ ulpS S mw hmw hC S' := by
        obtain ⟨b, hb, h2⟩ := hc
        exact ⟨b, hS' hb, h2⟩
      refine (congrFun (hY S') c).trans ((hr S' _ c).trans ((ite_eq_left hc').trans ?_))
      exact congrArg (fun x => projD hG (TT) (M x) c) (e1 S' hS')
    exact (e2 Sb' subset_rfl).trans (e2 Sb h).symm
  unfold KΓ
  refine (realD_apply (A.KΓ₀ Sb') hG ι Φ f c).trans (Eq.trans ?_ (realD_apply (A.KΓ₀ Sb) hG ι Φ f c).symm)
  have k1 := key Φ f hf
  have k2 := key Φ.conj (fun c' => (f c')ᴴ) fun c' hc' => by
    show (f c')ᴴ = 0
    rw [hf c' hc', Matrix.conjTranspose_zero]
  exact congrArg₂ (fun x y : Mat => (1 / 2 : ℂ) • (x + yᴴ)) k1 k2

end ActStep

end WalkFamilies
end CoreLean

end
