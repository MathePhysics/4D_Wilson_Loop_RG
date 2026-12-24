module

public import CoreLean.SBW51

@[expose] public section

/-! # `lem:scalar-block-inverse-walks`: the restrictions `χ_□` and the values at the points of `𝐁`

BALABAN_CORE.tex, proof of `lem:scalar-block-inverse-walks` (l. 9929–9947): "We write `χ_□` for the restriction to the
points of `𝐁` in `□̃¹`"; the first sum of `R_C` is expanded with "the restrictions `1_{Y_0} = 1 - χ_□` and `1_{Y_3}` to
the points of `𝐁` in `□`, which does not change the terms". In the formalisation `χ_□` is the multiplication by the
indicator `chiC` of the sites within `2M_wa_j` of the centre, and the products are formed with the restrictions to the
blocks of the points of `𝐁` in a set. The two agree on functions vanishing off `𝐁` (`optR_chi0`, `optR_chi1`), as the
values of `Q'` are (`Qd_vanish`); and `𝒬_□` reads its argument at the points of `𝐁` where `h_□ ≠ 0` only
(`Q1op_rest`).
* `chiC_cases`, `mem_blocks_iff`, `optR_chi0`, `optR_chi1`, `Q1op_rest`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SFBounds WalkBridge WalkLocal PartitionUnity SmallFieldBlocks
open scoped Classical

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} (hG : G.LieInput)
variable {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}
variable {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)
variable (hD : GridDirichlet S hM hR (Set.univ : Set (Tor (ellT S.L S.mT))))

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Op" => Module.End ℂ (Fine → Mat)
local notation "DD" => S.ef ⁻¹' (Set.univ : Set (Tor (ellT S.L S.mT)))

omit [NeZero N] in
lemma chiC_cases (q : Cube S hM hR) (x : Fine) :
    (WalkLocal.chiC hM hR (q := q) x = 0 ∧ ¬ dist (S.ef x) (cubeC hM hR (q := q)) ≤ 2 * sM S q.1) ∨
      (WalkLocal.chiC hM hR (q := q) x = 1 ∧ dist (S.ef x) (cubeC hM hR (q := q)) ≤ 2 * sM S q.1) := by
  unfold WalkLocal.chiC
  by_cases h : dist (S.ef x) (cubeC hM hR (q := q)) ≤ 2 * sM S q.1
  · exact Or.inr ⟨if_pos h, h⟩
  · exact Or.inl ⟨if_neg h, h⟩

/-- A point of `𝐁` lies in the union of the blocks of the points of `Y` iff it is in `Y`. -/
lemma mem_blocks_iff {Y : Set (Bp S)} {x : Fine} (hx : x ∈ detB S.toDomSeq) :
    x ∈ ⋃ y ∈ Y, (blockOf y : Set Fine) ↔ (⟨x, hx⟩ : Bp S) ∈ Y := by
  constructor
  · intro h
    obtain ⟨y, hy, hxy⟩ := Set.mem_iUnion₂.mp h
    have : x = y.1 := detB_mem_blockOf hxy hx
    have hyx : y = ⟨x, hx⟩ := Subtype.ext this.symm
    rwa [hyx] at hy
  · intro h
    exact Set.mem_biUnion h (self_mem_blockOf (S := S) ⟨x, hx⟩)

/-- **`1 - χ_□` is the restriction to the blocks of the points of `𝐁` outside `χ_□`**, on functions vanishing off `𝐁`. -/
lemma optR_chi0 (q : Cube S hM hR) {g : Fine → Mat} (hg : ∀ x, x ∉ detB S.toDomSeq → g x = 0) :
    optR S N (some {y : Bp S | WalkLocal.chiC hM hR (q := q) y.1 = 0}) g = g - chiq hM hR q g := by
  funext x
  show restCLM S N _ g x = g x - (((WalkLocal.chiC hM hR (q := q) x : ℝ) : ℂ) • g x)
  rw [restCLM_apply]
  by_cases hx : x ∈ detB S.toDomSeq
  · rw [mem_blocks_iff hx]
    rcases chiC_cases q x with ⟨h0, -⟩ | ⟨h1, -⟩
    · simp only [Set.mem_setOf_eq, h0, if_true, Complex.ofReal_zero, zero_smul, sub_zero]
    · simp only [Set.mem_setOf_eq, h1, one_ne_zero, if_false, Complex.ofReal_one, one_smul, sub_self]
  · rw [hg x hx]
    simp

/-- **`χ_□` is the restriction to the blocks of the points of `𝐁` in its support**, on functions vanishing off `𝐁`. -/
lemma optR_chi1 (q : Cube S hM hR) {g : Fine → Mat} (hg : ∀ x, x ∉ detB S.toDomSeq → g x = 0) :
    optR S N (some {y : Bp S | WalkLocal.chiC hM hR (q := q) y.1 ≠ 0}) g = chiq hM hR q g := by
  funext x
  show restCLM S N _ g x = (((WalkLocal.chiC hM hR (q := q) x : ℝ) : ℂ) • g x)
  rw [restCLM_apply]
  by_cases hx : x ∈ detB S.toDomSeq
  · rw [mem_blocks_iff hx]
    rcases chiC_cases q x with ⟨h0, -⟩ | ⟨h1, -⟩
    · simp only [Set.mem_setOf_eq, h0, ne_eq, not_true_eq_false, if_false, Complex.ofReal_zero, zero_smul]
    · simp only [Set.mem_setOf_eq, h1, ne_eq, one_ne_zero, not_false_eq_true, if_true, Complex.ofReal_one,
        one_smul]
  · rw [hg x hx]
    simp

include hme heM in
/-- **`𝒬_□` reads its argument at the points of `𝐁` where `h_□ ≠ 0` only.** -/
lemma Q1op_rest (q : Cube S hM hR) (U : Config N (SequenceAverages.N0 S)) (f : Fine → Mat) :
    Q1op hG hM hR hme heM hD q U
        (restCLM S N (⋃ y ∈ {y : Bp S | hWDir S hM hR hD q y.1 ≠ 0}, (blockOf y : Set Fine)) f) =
      Q1op hG hM hR hme heM hD q U f := by
  have hE : (hCDir S hM hR hD q * blockSiteCorner hG S DD : Op)
      (restCLM S N (⋃ y ∈ {y : Bp S | hWDir S hM hR hD q y.1 ≠ 0}, (blockOf y : Set Fine)) f) =
      (hCDir S hM hR hD q * blockSiteCorner hG S DD : Op) f := by
    funext x
    show ((hWDir S hM hR hD q x : ℝ) : ℂ) • blockSiteCorner hG S DD _ x =
      ((hWDir S hM hR hD q x : ℝ) : ℂ) • blockSiteCorner hG S DD f x
    rw [blockSiteCorner_apply, blockSiteCorner_apply]
    by_cases hB : x ∈ BD S DD
    · by_cases hh : hWDir S hM hR hD q x = 0
      · simp [hh]
      · have hx : x ∈ detB S.toDomSeq := BD_sub S DD hB
        have hmem : x ∈ ⋃ y ∈ {y : Bp S | hWDir S hM hR hD q y.1 ≠ 0}, (blockOf y : Set Fine) :=
          (mem_blocks_iff hx).2 hh
        rw [if_pos hB, if_pos hB, restCLM_apply, if_pos hmem]
    · rw [if_neg hB, if_neg hB]
  have e : ∀ g, Q1op hG hM hR hme heM hD q U g = (Qsd S U * blockSiteCorner hG S DD * hCDir S hM hR hD q *
      blockDirichletLocalInv hM hR hme heM hD hG U q : Op) ((hCDir S hM hR hD q * blockSiteCorner hG S DD : Op) g) :=
    fun g => rfl
  rw [e, e, hE]

end WalkFamilies
end CoreLean

end
