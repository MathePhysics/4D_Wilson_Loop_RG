/-
The factorisation of one term of the activities over a union `Z = Z¹ ∪ Z²` of two sets of cubes which share neither a cube
nor a wall (the proof of `lem:fluctuation-identity`(iii) of BALABAN_CORE.tex, at the step).

* `Sep`: the centres `Y = Y¹ ∪ Y²` and the sets `Z = Z¹ ∪ Z²`; `sep_far`: the distance of `Y¹` and `Y²` is at least `Ma_n`;
* `opΓ_part`, `opT_part`, `opΓ_congr`, `opT_congr`: the operators with parameters at the bonds of the first part;
* `Qs_part`, `Qs_cross`, `Bs_part`, `Bs_zero`: the matrices of the form and of the source;
* `actTerm_mul`: the integrand; `fDP_mul`: the integral of a pair `(𝐃¹ ∪ 𝐃², P¹ ∪ P²)`.
-/
module

public import CoreLean.GaussFact
public import CoreLean.StepActInt
public import CoreLean.StepActGeo
public import CoreLean.StepActLoc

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

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

set_option hygiene false in
local notation "TT" => walkSeq S n mw hmw hC

/-- The two parts of a set of cubes of `π_{n+1}` and of a centre. -/
structure Sep {S : SeqDom} {n : ℕ} (hj : n + 1 ≤ S.k) (Y₁ Y₂ Y : Finset (scaleGrid S n).Idx)
    (Z₁ Z₂ Z : Finset (scaleGrid S (n + 1)).Idx) : Prop where
  hY : Y = Y₁ ∪ Y₂
  hZ : Z = Z₁ ∪ Z₂
  sep : ¬ PolymerGrid.NotSim Z₁ Z₂
  h₁ : coarseSet S hj Y₁ ⊆ Z₁
  h₂ : coarseSet S hj Y₂ ⊆ Z₂

section Geometry

variable {S : SeqDom} {n : ℕ} {hj : n + 1 ≤ S.k} {Y₁ Y₂ Y : Finset (scaleGrid S n).Idx}
  {Z₁ Z₂ Z : Finset (scaleGrid S (n + 1)).Idx}

lemma Sep.symm (h : Sep hj Y₁ Y₂ Y Z₁ Z₂ Z) : Sep hj Y₂ Y₁ Y Z₂ Z₁ Z :=
  ⟨h.hY.trans (Finset.union_comm _ _), h.hZ.trans (Finset.union_comm _ _), fun h' => h.sep (PolymerGrid.notSim_symm h'), h.h₂, h.h₁⟩

lemma Sep.hW (h : Sep hj Y₁ Y₂ Y Z₁ Z₂ Z) : coarseSet S hj Y ⊆ Z := by
  rw [h.hY, h.hZ, coarseSet_union]; exact Finset.union_subset_union h.h₁ h.h₂

lemma coarse_of_mem {x : Tor (ellT S.L S.mT)} (hx : x ∈ gset S n Y) {C : (scaleGrid S (n + 1)).Idx}
    (hxC : x ∈ cell (gridSide S (S.L ^ S.mM) (n + 1)) (gctr S (n + 1) C)) : C ∈ coarseSet S hj Y := by
  by_contra hC'
  have h1 := gset_far S hj hC' hxC hx
  rw [dist_self] at h1
  linarith only [h1, gridSide_pos S S.mM n]

/-- **The distance of the two parts of the centre.** -/
theorem Sep.far (h : Sep hj Y₁ Y₂ Y Z₁ Z₂ Z) {x x' : Tor (ellT S.L S.mT)} (hx : x ∈ gset S n Y₁) (hx' : x' ∈ gset S n Y₂) :
    gridSide S (S.L ^ S.mM) n ≤ dist x x' := by
  obtain ⟨C, hC'⟩ := cubesAt_nonempty (S := S) hj x'
  have h1 := (Finset.mem_filter.1 hC').2
  have h2 : C ∉ coarseSet S hj Y₁ := fun h3 =>
    disj_of_sep h.sep C (h.h₁ h3) (h.h₂ (coarse_of_mem hx' h1))
  rw [dist_comm]
  exact gset_far S hj h2 h1 hx

lemma bond_near (hn : n ≤ S.k) (hM : 6 ≤ (S.L : ℝ) ^ S.mM) (b : Bd S n) :
    dist (levelPoint S n b.2) (levelPoint S n (b.2 + unit _ b.1)) < gridSide S (S.L ^ S.mM) n := by
  have h1 : dist (levelPoint S n b.2) (levelPoint S n (b.2 + unit _ b.1)) ≤ sp S.L S.k n := CoreLean.RetainedUnit.dist_levelPoint_succ S hn b.2 b.1
  have h2 : gridSide S (S.L ^ S.mM) n = (S.L : ℝ) ^ S.mM * sp S.L S.k n := by
    show ((S.L ^ S.mM : ℕ) : ℝ) * sp S.L S.k n = _
    push_cast; rfl
  have ha : 0 < sp S.L S.k n := Lattices.sp_pos (k := S.k) S.Lpos n
  have h3 := mul_le_mul_of_nonneg_right hM ha.le
  rw [h2]; linarith only [h1, h3, ha]

variable {Sb : Set (Bd S n)}

/-- **The bonds with both ends in the centre** lie in one of its parts. -/
theorem Sep.S₀_iff (h : Sep hj Y₁ Y₂ Y Z₁ Z₂ Z) (hM : 6 ≤ (S.L : ℝ) ^ S.mM) {X X₁ X₂ : Finset (scaleGrid S n).Idx}
    (hX : X = X₁ ∪ X₂) (hX₁ : X₁ ⊆ Y₁) (hX₂ : X₂ ⊆ Y₂) (b : Bd S n) :
    b ∈ S₀ S n Sb X ↔ b ∈ S₀ S n Sb X₁ ∨ b ∈ S₀ S n Sb X₂ := by
  have hu : ∀ x, x ∈ gset S n X ↔ x ∈ gset S n X₁ ∨ x ∈ gset S n X₂ := fun x => by
    simp only [gset, hX, mem_iUnion₂, Finset.mem_union, exists_prop, or_and_right, exists_or]
  have m₁ : ∀ x, x ∈ gset S n X₁ → x ∈ gset S n Y₁ := fun x hx => by
    obtain ⟨c, hc, hxc⟩ := mem_iUnion₂.1 hx; exact mem_iUnion₂.2 ⟨c, hX₁ hc, hxc⟩
  have m₂ : ∀ x, x ∈ gset S n X₂ → x ∈ gset S n Y₂ := fun x hx => by
    obtain ⟨c, hc, hxc⟩ := mem_iUnion₂.1 hx; exact mem_iUnion₂.2 ⟨c, hX₂ hc, hxc⟩
  have hb := bond_near (Nat.le_of_succ_le hj) hM b
  constructor
  · rintro ⟨h0, h1, h2⟩
    rcases (hu _).1 h1 with h1 | h1 <;> rcases (hu _).1 h2 with h2 | h2
    · exact Or.inl ⟨h0, h1, h2⟩
    · exact absurd (h.far (m₁ _ h1) (m₂ _ h2)) (not_le.2 hb)
    · rw [dist_comm] at hb
      exact absurd (h.far (m₁ _ h2) (m₂ _ h1)) (not_le.2 hb)
    · exact Or.inr ⟨h0, h1, h2⟩
  · rintro (⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩)
    · exact ⟨h0, (hu _).2 (Or.inl h1), (hu _).2 (Or.inl h2)⟩
    · exact ⟨h0, (hu _).2 (Or.inr h1), (hu _).2 (Or.inr h2)⟩

lemma Sep.S₀_disj (h : Sep hj Y₁ Y₂ Y Z₁ Z₂ Z) {b : Bd S n} (h1 : b ∈ S₀ S n Sb Y₁) (h2 : b ∈ S₀ S n Sb Y₂) : False := by
  have h3 := h.far h1.2.1 h2.2.1
  rw [dist_self] at h3
  linarith only [h3, gridSide_pos S S.mM n]

lemma Sep.disj (h : Sep hj Y₁ Y₂ Y Z₁ Z₂ Z) : Disjoint Y₁ Y₂ := Finset.disjoint_left.2 fun c h1 h2 => by
  have hs := gridSide_pos S S.mM n
  have h0 : gctr S n c ∈ cell (gridSide S (S.L ^ S.mM) n) (gctr S n c) := Metric.mem_closedBall_self (by linarith only [hs])
  have h3 := h.far (mem_iUnion₂.2 ⟨c, h1, h0⟩) (mem_iUnion₂.2 ⟨c, h2, h0⟩)
  rw [dist_self] at h3
  linarith only [h3, hs]

end Geometry

/-! ### The operators -/

namespace ActStep

variable {G : GaugeGroup N} {hG : G.LieInput} {rM : ℝ} {F : ActNums} {S : SeqDom} {n : ℕ} {hj : n + 1 ≤ S.k}
  {mw : ℕ} {hmw : mw ≤ (oldSeq S n).mM} {hC : RetainedBaseCells (oldSeq S n) mw} {γ CD : ℝ}
  {ΩD : Set (Tor (ellT S.L S.mT))} [Fact (S.IsWide ΩD)] (A : ActStep hG rM F hj hmw hC ΩD γ CD)

/-- All the cubes of `π_{n+1}` which contain the first end of the bond belong to `Z₁`. -/
def Ins (_ : ActStep hG rM F hj hmw hC ΩD γ CD) (Z₁ : Finset (scaleGrid S (n + 1)).Idx) (c : LBond (TT)) : Prop :=
  ∀ C, (TT).ef (cm c) ∈ cell (gridSide S (S.L ^ S.mM) (n + 1)) (gctr S (n + 1) C) → C ∈ Z₁

/-- The hypotheses on the parameters and the quadruple of an operator with parameters. -/
structure Par (Y' : Finset (scaleGrid S n).Idx) (Z' : Finset (scaleGrid S (n + 1)).Idx) (s' : (scaleGrid S (n + 1)).Idx → ℂ)
    (Φ : Quad (TT) N) (κ : ℝ) : Prop where
  hW : coarseSet S hj Y' ⊆ Z'
  hs0 : ∀ C, C ∉ Z' → s' C = 0
  hκ : 0 ≤ κ
  hκM : 2 ^ 17 * κ ≤ F.δI * (S.L : ℝ) ^ S.mM
  hs : ∀ C, C ∉ coarseSet S hj Y' → ‖s' C‖ ≤ Real.exp κ
  hΦ : Admissible A.hD F.RW (F.dom G γ (T := TT) n (hM := A.hM) (hR := A.hR)) (A.Zm Z') Φ

variable {A} {Sb : Set (Bd S n)} {Y₁ Y₂ Y Y' : Finset (scaleGrid S n).Idx} {Z₁ Z₂ Z Z' : Finset (scaleGrid S (n + 1)).Idx}
  {s s' : (scaleGrid S (n + 1)).Idx → ℂ} {Φ : Quad (TT) N} {κ : ℝ}

lemma ins_gset {c : LBond (TT)} (h : A.Ins Z₁ c) : (TT).ef (cm c) ∈ gset S (n + 1) Z₁ := by
  obtain ⟨C, hC'⟩ := cubesAt_nonempty (S := S) hj ((TT).ef (cm c))
  have h1 := (Finset.mem_filter.1 hC').2
  exact mem_iUnion₂.2 ⟨C, h C h1, h1⟩

lemma ins_disj (hsep : ¬ PolymerGrid.NotSim Z₁ Z₂) {c : LBond (TT)} (h : A.Ins Z₁ c) (h' : A.Ins Z₂ c) : False := by
  obtain ⟨C, -, h1⟩ := mem_iUnion₂.1 (ins_gset h)
  exact disj_of_sep hsep C (h C h1) (h' C h1)

lemma ins_u₀ (h : coarseSet S hj Y₁ ⊆ Z₁) {c : LBond (TT)} (hc : c ∈ A.u₀ Sb Y₁) : A.Ins Z₁ c := fun _ hC' =>
  h (coarse_of_mem (ef_ulpS (P := gset S n Y₁) (Sb := S₀ S n Sb Y₁) (fun _ hb => hb.2.1) hc) hC')

lemma Zm_mono (A : ActStep hG rM F hj hmw hC ΩD γ CD) (h : Z₁ ⊆ Z) : A.Zm Z₁ ⊆ A.Zm Z :=
  fun _ hx => ⟨biUnion_subset_biUnion_left h hx.1, fun y hy => hx.2 y fun hy' => hy (biUnion_subset_biUnion_left h hy')⟩

/-- The parameters `s` on `Z ∖ Y'_0`, zero elsewhere. -/
lemma par_ext (hW : coarseSet S hj Y ⊆ Z) (hκ : 0 ≤ κ) (hκM : 2 ^ 17 * κ ≤ F.δI * (S.L : ℝ) ^ S.mM)
    (hs : ∀ C, ‖s C‖ ≤ Real.exp κ)
    (hΦ : Admissible A.hD F.RW (F.dom G γ (T := TT) n (hM := A.hM) (hR := A.hR)) (A.Zm Z) Φ) :
    A.Par Y Z (A.ext0 Y Z s) Φ κ :=
  ⟨hW, A.ext0_zero s, hκ, hκM, fun C _ => by
    unfold ext0
    split_ifs
    · exact hs C
    · rw [norm_zero]; exact (Real.exp_pos _).le, hΦ⟩

section Gen

variable {I : Type} {ω : I → RWalk A.hD F.RW} {b : I → ℝ} {K : I → Quad (TT) N → (LBond (TT) → Matrix (Fin N) (Fin N) ℂ) →L[ℂ] (LBond (TT) → Matrix (Fin N) (Fin N) ℂ)}
  {B δ : ℝ} {p : ℤ}

/-- **The operator at a bond of `Z₁` depends on the function at the bonds of `Z₁` only.** -/
theorem gen_congr (hK : IsWalkFamily G (dataKind (TT)) (dataKind (TT)) (F.dom G γ (T := TT) n (hM := A.hM) (hR := A.hR))
      B p δ ω b K) (hP : A.Par Y' Z' s' Φ κ) (hsum : Summable fun ι => A.cf Y' s' (ω ι) • K ι Φ)
    (h1 : ∀ ω : RWalk A.hD F.RW, A.cls ω ⊆ Z' → ∀ C ∈ Z₁, C ∈ A.cls ω → A.cls ω ⊆ Z₁)
    {c : LBond (TT)} (hc : A.Ins Z₁ c) {f f' : LBond (TT) → Mat} (hf : ∀ c', A.Ins Z₁ c' → f c' = f' c') :
    (∑' ι, A.cf Y' s' (ω ι) • K ι Φ) f c = (∑' ι, A.cf Y' s' (ω ι) • K ι Φ) f' c := by
  have h := gen_zero hK hP.hW hP.hs0 hsum hP.hΦ h1 (ins_gset hc) (f := f - f') fun c' hc' => by
    by_contra hcon
    refine hc' (sub_eq_zero.2 (hf c' fun C hC' => ?_))
    by_contra hC1
    exact hcon ⟨C, hC1, hC'⟩
  rw [map_sub] at h
  exact sub_eq_zero.1 h

end Gen

theorem opΓ_congr (hSb : Sb ⊆ bStarO S n) (hP : A.Par Y' Z' s' Φ κ)
    (h1 : ∀ ω : RWalk A.hD F.RW, A.cls ω ⊆ Z' → ∀ C ∈ Z₁, C ∈ A.cls ω → A.cls ω ⊆ Z₁)
    {c : LBond (TT)} (hc : A.Ins Z₁ c) {f f' : LBond (TT) → Mat} (hf : ∀ c', A.Ins Z₁ c' → f c' = f' c') :
    A.opΓ Sb Y' s' Φ f c = A.opΓ Sb Y' s' Φ f' c := by
  obtain ⟨b, hb⟩ := A.famΓ hSb
  exact gen_congr hb hP (A.summableΓ hP.hW hP.hs0 hP.hκ hP.hκM hP.hs hP.hΦ hSb) h1 hc hf

theorem opT_congr (hSb : Sb ⊆ bStarO S n) (hP : A.Par Y' Z' s' Φ κ)
    (h1 : ∀ ω : RWalk A.hD F.RW, A.cls ω ⊆ Z' → ∀ C ∈ Z₁, C ∈ A.cls ω → A.cls ω ⊆ Z₁)
    {c : LBond (TT)} (hc : A.Ins Z₁ c) {f f' : LBond (TT) → Mat} (hf : ∀ c', A.Ins Z₁ c' → f c' = f' c') :
    A.opT Sb Y' s' Φ f c = A.opT Sb Y' s' Φ f' c := by
  obtain ⟨b, hb⟩ := A.famT hSb
  exact gen_congr hb hP (A.summableT hP.hW hP.hs0 hP.hκ hP.hκM hP.hs hP.hΦ hSb) h1 hc hf

lemma one_whole (h : Sep hj Y₁ Y₂ Y Z₁ Z₂ Z) : ∀ ω : RWalk A.hD F.RW, A.cls ω ⊆ Z → ∀ C ∈ Z₁, C ∈ A.cls ω → A.cls ω ⊆ Z₁ :=
  fun _ hω _ hC1 hCω => cls_one h.sep (h.hZ ▸ hω) hC1 hCω

lemma one_self : ∀ ω : RWalk A.hD F.RW, A.cls ω ⊆ Z₁ → ∀ C ∈ Z₁, C ∈ A.cls ω → A.cls ω ⊆ Z₁ := fun _ h _ _ _ => h

/-- The operator `Γ(s)` of `S'` as a sum over the walks of the family of `Γ_S`. -/
lemma opΓ_sub (A : ActStep hG rM F hj hmw hC ΩD γ CD) {Sb Sb' : Set (Bd S n)} (hS' : Sb' ⊆ Sb) :
    ∃ K' : A.IΓ Sb → Quad (TT) N → (LBond (TT) → Mat) →L[ℂ] (LBond (TT) → Mat),
      (∀ Y s Φ, (Summable fun ι => A.cf Y s (A.ωΓ Sb' ι) • A.KΓ Sb' ι Φ) → Summable fun ι => A.cf Y s (A.ωΓ Sb ι) • K' ι Φ) ∧
      (∀ Y s Φ, A.opΓ Sb' Y s Φ = ∑' ι, A.cf Y s (A.ωΓ Sb ι) • K' ι Φ) ∧
      ∀ (ι : A.IΓ Sb) (Φ : Quad (TT) N) (f : LBond (TT) → Mat), (∀ c, c ∉ ulpS S mw hmw hC Sb' → f c = 0) →
        ∀ c ∈ ulpS S mw hmw hC Sb', K' ι Φ f c = A.KΓ Sb ι Φ f c :=
  ⟨A.KΓ Sb', fun _ _ _ h => h, fun _ _ _ => rfl, (A.KΓ_sub hS').2⟩

/-- **`Γ(s)` of `S''` for the centre `Y`, at the bonds of the first part**, is `Γ(s)` of `S' ⊆ S''` for the centre `Y₁`. -/
theorem opΓ_part (h : Sep hj Y₁ Y₂ Y Z₁ Z₂ Z) {Sb' : Set (Bd S n)} (hSb : Sb ⊆ bStarO S n) (hS' : Sb' ⊆ Sb)
    (hP : A.Par Y Z (A.ext0 Y Z s) Φ κ) (hP₁ : A.Par Y₁ Z₁ (A.ext0 Y₁ Z₁ s) Φ κ)
    {c : LBond (TT)} (hc : A.Ins Z₁ c) (hcS : c ∈ ulpS S mw hmw hC Sb') {f : LBond (TT) → Mat}
    (hf : ∀ c', c' ∉ ulpS S mw hmw hC Sb' → f c' = 0) :
    A.opΓ Sb Y (A.ext0 Y Z s) Φ f c = A.opΓ Sb' Y₁ (A.ext0 Y₁ Z₁ s) Φ f c := by
  obtain ⟨b, hb⟩ := A.famΓ hSb
  have hsum := A.summableΓ hP.hW hP.hs0 hP.hκ hP.hκM hP.hs hP.hΦ hSb
  obtain ⟨K', k1, k2, k3⟩ := A.opΓ_sub hS'
  have hsum' := k1 _ _ _ (A.summableΓ hP₁.hW hP₁.hs0 hP₁.hκ hP₁.hκM hP₁.hs hP₁.hΦ (hS'.trans hSb))
  rw [k2]
  have h1 : ∀ ω : RWalk A.hD F.RW, ∀ C ∈ Z₁, C ∈ A.cls ω → A.cf Y (A.ext0 Y Z s) ω = A.cf Y₁ (A.ext0 Y₁ Z₁ s) ω :=
    fun ω C hC1 hCω => by rw [h.hY, h.hZ]; exact cf_part h.sep h.h₁ h.h₂ s hC1 hCω
  have hZ' : Z₁ ⊆ Z := by rw [h.hZ]; exact Finset.subset_union_left
  exact gen_eq hb hP.hW hP₁.hW hZ' hP.hs0 hP₁.hs0 hsum hsum' hP.hΦ h1 (ins_gset hc) fun ι => k3 ι Φ f hf c hcS

/-- **`T(s)` for the centre `Y`, at the bonds of the first part**, is `T(s)` for the centre `Y₁`. -/
theorem opT_part (h : Sep hj Y₁ Y₂ Y Z₁ Z₂ Z) (hSb : Sb ⊆ bStarO S n)
    (hP : A.Par Y Z (A.ext0 Y Z s) Φ κ) (hP₁ : A.Par Y₁ Z₁ (A.ext0 Y₁ Z₁ s) Φ κ)
    {c : LBond (TT)} (hc : A.Ins Z₁ c) (f : LBond (TT) → Mat) :
    A.opT Sb Y (A.ext0 Y Z s) Φ f c = A.opT Sb Y₁ (A.ext0 Y₁ Z₁ s) Φ f c := by
  obtain ⟨b, hb⟩ := A.famT hSb
  refine gen_eq hb hP.hW hP₁.hW (h.hZ ▸ Finset.subset_union_left) hP.hs0 hP₁.hs0
    (A.summableT hP.hW hP.hs0 hP.hκ hP.hκM hP.hs hP.hΦ hSb)
    (A.summableT hP₁.hW hP₁.hs0 hP₁.hκ hP₁.hκM hP₁.hs hP₁.hΦ hSb) hP.hΦ (fun ω C hC1 hCω => ?_) (ins_gset hc) fun _ => rfl
  rw [h.hY, h.hZ]
  exact cf_part h.sep h.h₁ h.h₂ s hC1 hCω

/-! ### The matrices -/

/-- The function `e_{c,a}`. -/
def dl (hG : G.LieInput) {T : SeqDom} (c₀ : LBond T) (a : Fin (Module.finrank ℝ (HS hG))) : LBond T → Mat :=
  fun c => if c = c₀ then eb hG a else 0

lemma cvec_single {T : SeqDom} {R : Set (LBond T)} (k : Cix hG R) : cvec hG R (Pi.single k 1) = dl hG k.1.1 k.2 := by
  funext c
  unfold cvec dl
  by_cases hck : c = k.1.1
  · subst hck
    rw [dite_eq_left k.1.2, ite_eq_left rfl, Finset.sum_eq_single k.2]
    · rw [show ((⟨k.1.1, k.1.2⟩, k.2) : Cix hG R) = k from rfl, Pi.single_eq_same, one_smul]
    · intro a _ ha
      rw [Pi.single_eq_of_ne (fun h => ha (congrArg Prod.snd h)), zero_smul]
    · exact fun h => absurd (Finset.mem_univ _) h
  · rw [ite_eq_right hck]
    split_ifs with h
    · exact Finset.sum_eq_zero fun a _ => by
        rw [Pi.single_eq_of_ne (fun h' => hck (congrArg (fun z : Cix hG R => z.1.1) h')), zero_smul]
    · rfl

/-- The values of a function at the bonds of `R`, projected on `𝔤^c`. -/
def prj (hG : G.LieInput) {T : SeqDom} (R : Set (LBond T)) (g : LBond T → Mat) : LBond T → Mat :=
  fun c => if c ∈ R then ∑ a, ntr (eb hG a * g c) • eb hG a else 0

lemma mop_mul_entry {T : SeqDom} (R' R'' R : Set (LBond T)) (B B' : (LBond T → Mat) →L[ℂ] (LBond T → Mat)) (i : Cix hG R')
    (k : Cix hG R) : (mop hG R' R'' B * mop hG R'' R B') i k =
      ntr (eb hG i.2 * B (prj hG R'' (B' (dl hG k.1.1 k.2))) i.1.1) := by
  have h1 : (fun c => mop hG R'' R B' c k) = cco hG R'' (B' (dl hG k.1.1 k.2)) := by
    rw [← cvec_single, ← mop_mulVec, Matrix.mulVec_single_one]; rfl
  have h2 : (mop hG R' R'' B * mop hG R'' R B') i k = (mop hG R' R'' B *ᵥ fun c => mop hG R'' R B' c k) i := rfl
  rw [h2, h1, mop_mulVec]
  have h3 : cvec hG R'' (cco hG R'' (B' (dl hG k.1.1 k.2))) = prj hG R'' (B' (dl hG k.1.1 k.2)) := by
    funext c
    unfold cvec prj cco
    split_ifs <;> rfl
  rw [h3]; rfl

lemma Qs_entry (Sb : Set (Bd S n)) (Y : Finset (scaleGrid S n).Idx) (s : (scaleGrid S (n + 1)).Idx → ℂ) (Φ : Quad (TT) N)
    (i j : Cix hG (A.u₀ Sb Y)) : A.Qs Sb Y s Φ i j =
      (1 / 2 : ℂ) * (ntr (eb hG i.2 * A.opΓ (S₀ S n Sb Y) Y s Φ (dl hG j.1.1 j.2) i.1.1) +
        ntr (eb hG j.2 * A.opΓ (S₀ S n Sb Y) Y s Φ (dl hG i.1.1 i.2) j.1.1)) := by
  rw [← cvec_single j, ← cvec_single i, ← mop_entry, ← mop_entry]
  rfl

lemma S₀_sub (Sb : Set (Bd S n)) (X : Finset (scaleGrid S n).Idx) : S₀ S n Sb X ⊆ Sb := fun _ hb => hb.1

/-- **The form of the first part.** -/
theorem Qs_part (h : Sep hj Y₁ Y₂ Y Z₁ Z₂ Z) (hSb : Sb ⊆ bStarO S n)
    (hP : A.Par Y Z (A.ext0 Y Z s) Φ κ) (hP₁ : A.Par Y₁ Z₁ (A.ext0 Y₁ Z₁ s) Φ κ)
    {i j : Cix hG (A.u₀ Sb Y₁)} {i' j' : Cix hG (A.u₀ Sb Y)} (hi : i'.1.1 = i.1.1 ∧ i'.2 = i.2) (hj' : j'.1.1 = j.1.1 ∧ j'.2 = j.2) :
    A.Qs Sb Y (A.ext0 Y Z s) Φ i' j' = A.Qs Sb Y₁ (A.ext0 Y₁ Z₁ s) Φ i j := by
  have hsub : S₀ S n Sb Y₁ ⊆ S₀ S n Sb Y := fun b hb =>
    (h.S₀_iff A.side_ge h.hY subset_rfl subset_rfl b).2 (Or.inl hb)
  have key : ∀ i j : Cix hG (A.u₀ Sb Y₁), A.opΓ (S₀ S n Sb Y) Y (A.ext0 Y Z s) Φ (dl hG j.1.1 j.2) i.1.1 =
      A.opΓ (S₀ S n Sb Y₁) Y₁ (A.ext0 Y₁ Z₁ s) Φ (dl hG j.1.1 j.2) i.1.1 := fun i j =>
    opΓ_part h ((S₀_sub Sb Y).trans hSb) hsub hP hP₁ (ins_u₀ h.h₁ i.1.2) i.1.2 fun c' hc' =>
      ite_eq_right fun h' : c' = j.1.1 => hc' (h' ▸ j.1.2)
  rw [Qs_entry, Qs_entry, hi.1, hi.2, hj'.1, hj'.2, key i j, key j i]

/-- **The form does not join the two parts.** -/
theorem Qs_cross (h : Sep hj Y₁ Y₂ Y Z₁ Z₂ Z) (hSb : Sb ⊆ bStarO S n) (hP : A.Par Y Z (A.ext0 Y Z s) Φ κ)
    {i j : Cix hG (A.u₀ Sb Y)} (hi : i.1.1 ∈ A.u₀ Sb Y₁) (hj' : j.1.1 ∈ A.u₀ Sb Y₂) :
    A.Qs Sb Y (A.ext0 Y Z s) Φ i j = 0 ∧ A.Qs Sb Y (A.ext0 Y Z s) Φ j i = 0 := by
  have key : ∀ {Y₁ Y₂ : Finset (scaleGrid S n).Idx} {Z₁ Z₂ : Finset (scaleGrid S (n + 1)).Idx} (_ : Sep hj Y₁ Y₂ Y Z₁ Z₂ Z)
      {i j : Cix hG (A.u₀ Sb Y)} (_ : i.1.1 ∈ A.u₀ Sb Y₁) (_ : j.1.1 ∈ A.u₀ Sb Y₂),
      A.opΓ (S₀ S n Sb Y) Y (A.ext0 Y Z s) Φ (dl hG j.1.1 j.2) i.1.1 = 0 := fun h i j hi hj' => by
    refine (opΓ_congr ((S₀_sub Sb Y).trans hSb) hP (one_whole h) (ins_u₀ h.h₁ hi) (f' := 0) fun c' hc' => ?_).trans
      (by rw [map_zero]; rfl)
    refine ite_eq_right fun h' : c' = j.1.1 => ins_disj h.sep hc' (h' ▸ ins_u₀ h.h₂ hj')
  have k1 := key h hi hj'
  have k2 := key h.symm hj' hi
  rw [Qs_entry, Qs_entry, k1, k2]
  simp [ntr]

lemma Bs_entry (Sb : Set (Bd S n)) (Y : Finset (scaleGrid S n).Idx) (s : (scaleGrid S (n + 1)).Idx → ℂ) (Φ : Quad (TT) N)
    (i : Cix hG (A.u₀ Sb Y)) (j : Cix hG (A.uS Sb)) : A.Bs Sb Y s Φ i j =
      ntr (eb hG i.2 * A.opΓ Sb Y s Φ (prj hG (A.u₁ Sb Y) (A.opT Sb Y s Φ (dl hG j.1.1 j.2))) i.1.1) :=
  mop_mul_entry _ _ _ _ _ i j

/-- **The source of the first part.** -/
theorem Bs_part (h : Sep hj Y₁ Y₂ Y Z₁ Z₂ Z) (hSb : Sb ⊆ bStarO S n)
    (hP : A.Par Y Z (A.ext0 Y Z s) Φ κ) (hP₁ : A.Par Y₁ Z₁ (A.ext0 Y₁ Z₁ s) Φ κ)
    {i : Cix hG (A.u₀ Sb Y₁)} {i' : Cix hG (A.u₀ Sb Y)} (hi : i'.1.1 = i.1.1 ∧ i'.2 = i.2) (j : Cix hG (A.uS Sb)) :
    A.Bs Sb Y (A.ext0 Y Z s) Φ i' j = A.Bs Sb Y₁ (A.ext0 Y₁ Z₁ s) Φ i j := by
  have hc := ins_u₀ (A := A) h.h₁ i.1.2
  rw [Bs_entry, Bs_entry, hi.1, hi.2]
  refine congrArg (fun X => ntr (eb hG i.2 * X)) ?_
  have hcS : i.1.1 ∈ ulpS S mw hmw hC Sb := by
    obtain ⟨b, hb, h2⟩ := i.1.2
    exact ⟨b, hb.1, h2⟩
  have hz : ∀ (R : Finset (scaleGrid S n).Idx) (g : LBond (TT) → Mat) (c' : LBond (TT)), c' ∉ ulpS S mw hmw hC Sb →
      prj hG (A.u₁ Sb R) g c' = 0 := fun R g c' hc' => ite_eq_right fun h' => by
    obtain ⟨b, hb, h2⟩ := h'
    exact hc' ⟨b, hb.1, h2⟩
  rw [opΓ_part h hSb subset_rfl hP hP₁ hc hcS (hz Y _)]
  refine opΓ_congr hSb hP₁ one_self hc fun c' hc' => ?_
  unfold prj
  rw [opT_part h hSb hP hP₁ hc']
  refine if_congr ?_ rfl rfl
  constructor
  · rintro ⟨b, hb, h2⟩
    exact ⟨b, ⟨hb.1, fun h3 => hb.2 ((h.S₀_iff A.side_ge h.hY subset_rfl subset_rfl b).2 (Or.inl h3))⟩, h2⟩
  · rintro ⟨b, hb, h2⟩
    refine ⟨b, ⟨hb.1, fun h3 => ?_⟩, h2⟩
    rcases (h.S₀_iff A.side_ge h.hY subset_rfl subset_rfl b).1 h3 with h4 | h4
    · exact hb.2 h4
    · exact ins_disj h.sep hc' (ins_u₀ h.h₂ ⟨b, h4, h2⟩)

/-- **The source of the first part reads the variables of the first part only.** -/
theorem Bs_zero (hSb : Sb ⊆ bStarO S n) (hP₁ : A.Par Y₁ Z₁ s' Φ κ) (i : Cix hG (A.u₀ Sb Y₁)) {j : Cix hG (A.uS Sb)}
    (hj' : ¬ A.Ins Z₁ j.1.1) : A.Bs Sb Y₁ s' Φ i j = 0 := by
  rw [Bs_entry]
  have h1 : A.opΓ Sb Y₁ s' Φ (prj hG (A.u₁ Sb Y₁) (A.opT Sb Y₁ s' Φ (dl hG j.1.1 j.2))) i.1.1 = 0 := by
    refine (opΓ_congr hSb hP₁ one_self (ins_u₀ hP₁.hW i.1.2) (f' := 0) fun c' hc' => ?_).trans (by rw [map_zero]; rfl)
    have h2 : A.opT Sb Y₁ s' Φ (dl hG j.1.1 j.2) c' = 0 :=
      (opT_congr hSb hP₁ one_self hc' (f' := 0) fun c'' hc'' => ite_eq_right fun h' : c'' = j.1.1 => hj' (h' ▸ hc'')).trans
        (by rw [map_zero]; rfl)
    unfold prj
    rw [h2]
    simp [ntr]
  rw [h1]
  simp [ntr]

/-! ### The coordinates and the fields -/

/-- The coordinates of the functions on `R = R₁ ⊔ R₂`. -/
def cixE (hG : G.LieInput) {T : SeqDom} {R₁ R₂ R : Set (LBond T)} (hR : ∀ c, c ∈ R ↔ c ∈ R₁ ∨ c ∈ R₂) (hd : ∀ c ∈ R₁, c ∉ R₂) :
    Cix hG R₁ ⊕ Cix hG R₂ ≃ Cix hG R :=
  Equiv.ofBijective (Sum.elim (fun i => (⟨i.1.1, (hR _).2 (Or.inl i.1.2)⟩, i.2)) fun i => (⟨i.1.1, (hR _).2 (Or.inr i.1.2)⟩, i.2)) (by
    constructor
    · rintro (⟨⟨c, hc⟩, a⟩ | ⟨⟨c, hc⟩, a⟩) (⟨⟨c', hc'⟩, a'⟩ | ⟨⟨c', hc'⟩, a'⟩) h
      · have h1 := congrArg (fun z : Cix hG R => z.1.1) h
        have h2 := congrArg Prod.snd h
        simp only [Sum.elim_inl] at h1 h2
        subst h1; subst h2; rfl
      · have h1 := congrArg (fun z : Cix hG R => z.1.1) h
        simp only [Sum.elim_inl, Sum.elim_inr] at h1
        subst h1; exact absurd hc' (hd _ hc)
      · have h1 := congrArg (fun z : Cix hG R => z.1.1) h
        simp only [Sum.elim_inl, Sum.elim_inr] at h1
        subst h1; exact absurd hc (hd _ hc')
      · have h1 := congrArg (fun z : Cix hG R => z.1.1) h
        have h2 := congrArg Prod.snd h
        simp only [Sum.elim_inr] at h1 h2
        subst h1; subst h2; rfl
    · rintro ⟨⟨c, hc⟩, a⟩
      rcases (hR c).1 hc with h | h
      · exact ⟨Sum.inl (⟨c, h⟩, a), rfl⟩
      · exact ⟨Sum.inr (⟨c, h⟩, a), rfl⟩)

/-- The field on the bonds of a part `Y₁` of the centre. -/
lemma fld_part {X : Finset (scaleGrid S n).Idx} (x : Cix hG (A.u₀ Sb Y) → ℝ) (x₁ : Cix hG (A.u₀ Sb X) → ℝ)
    (hx : ∀ (i : Cix hG (A.u₀ Sb X)) (i' : Cix hG (A.u₀ Sb Y)), i'.1.1 = i.1.1 → i'.2 = i.2 → x₁ i = x i')
    (hsub : S₀ S n Sb X ⊆ S₀ S n Sb Y) {b : Bd S n} (hb : b ∈ S₀ S n Sb X) :
    A.fld Sb Y x b.1 b.2 = A.fld Sb X x₁ b.1 b.2 := by
  by_cases h : ∃ c : LBond (TT), key S n b = c.1
  · obtain ⟨c, hc⟩ := h
    have h1 : c ∈ A.u₀ Sb X := ⟨b, hb, hc⟩
    have h2 : c ∈ A.u₀ Sb Y := ⟨b, hsub hb, hc⟩
    rw [A.fld_of_eq x hc, A.fld_of_eq x₁ hc, cvec_of_mem hG _ ⟨c, h2⟩, cvec_of_mem hG _ ⟨c, h1⟩]
    refine Finset.sum_congr rfl fun a _ => ?_
    unfold cV
    rw [hx (⟨c, h1⟩, a) (⟨c, h2⟩, a) rfl rfl]
  · rw [A.fld_of_ne x fun c hc => h ⟨c, hc⟩, A.fld_of_ne x₁ fun c hc => h ⟨c, hc⟩]

end ActStep

end WalkFamilies
end CoreLean

end
