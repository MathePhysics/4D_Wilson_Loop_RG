module

public import CoreLean.SBW23

@[expose] public section

/-! # `lem:scalar-block-inverse-walks`: `𝒬_□` on single data

The decomposition of data into single data used for the block bounds of `𝒵_□` and `𝒵'_□` (BALABAN_CORE.tex, proof of
`lem:scalar-block-inverse-walks`, "terms of one cube", l. 9933: "let `ν` be data at a point `y₁ ∈ □`"):
* `corner_single_sum`: `Eν = E(Σ_{y'}ν(y')δ_{y'})`, `E` reading the data at the points of `𝐁` only;
* `Q1op_single_sum`: `𝒬_□ν = Σ_{y'}𝒬_□(ν(y')δ_{y'})`;
* `Q1op_single_zero`: `𝒬_□(Zδ_{y'}) = 0` when `h_□(y') = 0`;
* `A_supp`: the values of `Eh_□C_□h_□Eν` vanish where `h_□` does. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SmallFieldBlocks SmallFieldDecay SFBounds SequenceOperators SFBox WalkBridge PartitionUnity
  WalkLocal

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} (hG : G.LieInput)
variable {S : SeqDom} (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R)
variable {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)
variable {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD) [Fact (SFBounds.WideDom S (S.ef ⁻¹' ΩD))]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Op" => Module.End ℂ (Fine → Mat)
local notation "DD" => S.ef ⁻¹' ΩD

open scoped Classical in
/-- `E` reads the data at the points of `𝐁` only: `Eν = E(Σ_{y'}ν(y')δ_{y'})`. -/
lemma corner_single_sum (D : Set Fine) (ν : Fine → Mat) :
    blockSiteCorner hG S D ν = blockSiteCorner hG S D (∑ y' : Bp S, Pi.single y'.1 (ν y'.1)) := by
  funext x
  rw [blockSiteCorner_apply, blockSiteCorner_apply]
  split_ifs with hx
  · congr 1
    have hxB : x ∈ detB S.toDomSeq := BD_sub S D hx
    rw [Finset.sum_apply, Finset.sum_eq_single ⟨x, hxB⟩]
    · simp
    · intro y' _ hne
      have : x ≠ y'.1 := fun h => hne (Subtype.ext h.symm)
      simp [Pi.single_eq_of_ne this]
    · intro h; exact absurd (Finset.mem_univ _) h
  · rfl

open scoped Classical in
/-- **`𝒬_□ν = Σ_{y'}𝒬_□(ν(y')δ_{y'})`.** -/
lemma Q1op_single_sum (q : Cube S hM hR) (U : Config N (SequenceAverages.N0 S)) (ν : Fine → Mat) :
    Q1op hG hM hR hme heM hD q U ν = ∑ y' : Bp S, Q1op hG hM hR hme heM hD q U (Pi.single y'.1 (ν y'.1)) := by
  have h : Q1op hG hM hR hme heM hD q U ν =
      Q1op hG hM hR hme heM hD q U (∑ y' : Bp S, Pi.single y'.1 (ν y'.1)) := by
    rw [Q1op_apply, Q1op_apply, ← corner_single_sum hG DD ν]
  rw [h, map_sum]

open scoped Classical in
/-- `h_□Eν` vanishes for single data at a point where `h_□` vanishes. -/
lemma hE_single_zero (q : Cube S hM hR) (y' : Fine) (Z : Mat) (hy' : hWDir S hM hR hD q y' = 0) :
    hCDir S hM hR hD q (blockSiteCorner hG S DD (Pi.single y' Z)) = 0 := by
  funext x
  change ((hWDir S hM hR hD q x : ℝ) : ℂ) • blockSiteCorner hG S DD (Pi.single y' Z) x = 0
  by_cases hx : x = y'
  · subst hx; simp [hy']
  · rw [blockSiteCorner_apply]
    split_ifs
    · simp [Pi.single_eq_of_ne hx, piProj]
    · simp

/-- **`𝒬_□(Zδ_{y'}) = 0` when `h_□(y') = 0`.** -/
lemma Q1op_single_zero (q : Cube S hM hR) (U : Config N (SequenceAverages.N0 S)) (y' : Fine) (Z : Mat)
    (hy' : hWDir S hM hR hD q y' = 0) : Q1op hG hM hR hme heM hD q U (Pi.single y' Z) = 0 := by
  rw [Q1op_apply, hE_single_zero hG hM hR hD q y' Z hy']
  simp

/-- **The values of `Eh_□C_□h_□Eν` vanish where `h_□` does.** -/
lemma A_supp (q : Cube S hM hR) (U : Config N (SequenceAverages.N0 S)) (ν : Fine → Mat) (y : Fine)
    (h0 : (hCDir S hM hR hD q * blockDirichletLocalInv hM hR hme heM hD hG U q * hCDir S hM hR hD q *
      blockSiteCorner hG S DD : Op) ν y ≠ 0 ∨
      blockSiteCorner hG S DD ((hCDir S hM hR hD q * blockDirichletLocalInv hM hR hme heM hD hG U q *
        hCDir S hM hR hD q * blockSiteCorner hG S DD : Op) ν) y ≠ 0) :
    hWDir S hM hR hD q y ≠ 0 := by
  classical
  intro hy
  set g := blockDirichletLocalInv hM hR hme heM hD hG U q (hCDir S hM hR hD q (blockSiteCorner hG S DD ν))
  have e1 : (hCDir S hM hR hD q * blockDirichletLocalInv hM hR hme heM hD hG U q * hCDir S hM hR hD q *
      blockSiteCorner hG S DD : Op) ν y = ((hWDir S hM hR hD q y : ℝ) : ℂ) • g y := rfl
  have h1 : (hCDir S hM hR hD q * blockDirichletLocalInv hM hR hme heM hD hG U q * hCDir S hM hR hD q *
      blockSiteCorner hG S DD : Op) ν y = 0 := by rw [e1, hy]; simp
  rcases h0 with h0 | h0
  · exact h0 h1
  · apply h0
    rw [blockSiteCorner_apply, h1]
    split_ifs
    · simp [piProj]
    · rfl

end WalkFamilies
end CoreLean

end
