/-
The operators of the walk expansion of the block inverse (BALABAN_CORE.tex, the proof of the statements of `thm:walks` on
the block inverse) on the fine model, as endomorphisms of the site functions (the data being the site functions
supported in `𝐁`, the corner `E = 1_𝐁`): the multiplications `h_□` and `χ_□`, and their algebraic facts.

* `hW_zero_of_not_InD`: `h_□` vanishes for the indices which are not cubes of `𝒟`;
* `hq`, `chiq`: `h_□`, `χ_□` as linear maps; `chiq_hq`: `χ_□h_□ = h_□`; `hpart_End`: `Σ_□h_□² = 1`.
-/
module

public import CoreLean.WalkLocalC
public import CoreLean.WalkBlockIdentity

@[expose] public section

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkLocal

open Lattices SeqDom SmallFieldBlocks SmallFieldDecay SFBounds SequenceOperators SFBox WalkBridge PartitionUnity

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

variable {S : SeqDom} (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R)

/-- **`h_□` vanishes for the indices which are not cubes of `𝒟`.** -/
lemma hW_zero_of_not_InD {q : (WalkBridge.toScales S hM hR).Idx} (hq : ¬ (WalkBridge.toDomains S hM hR).InD q)
    (x : Site (SequenceAverages.N0 S)) : hW S hM hR q x = 0 := by
  classical
  by_contra h0
  refine hq (InD_of_ptsQ hM hR (y := bc S.toDomSeq x) ?_)
  unfold ptsQ
  rw [Finset.mem_filter]
  exact ⟨bc_mem_detB S x, x, rfl, x, by rw [dinf_self'' S x]; omega, h0⟩

/-- `h_□` as a linear map. -/
def hq (q : (WalkBridge.toScales S hM hR).Idx) : Module.End ℂ (Site (SequenceAverages.N0 S) → Mat) :=
  hmulL (hW S hM hR q)

/-- `χ_□` as a linear map. -/
def chiq (q : (WalkBridge.toScales S hM hR).Idx) : Module.End ℂ (Site (SequenceAverages.N0 S) → Mat) :=
  hmulL (chiC hM hR (q := q))

/-- **`χ_□h_□ = h_□`.** -/
lemma chiq_hq (q : (WalkBridge.toScales S hM hR).Idx) : chiq (N := N) hM hR q * hq hM hR q = hq hM hR q := by
  refine LinearMap.ext fun f => funext fun x => ?_
  show ((chiC hM hR (q := q) x : ℝ) : ℂ) • (((hW S hM hR q x : ℝ) : ℂ) • f x) = ((hW S hM hR q x : ℝ) : ℂ) • f x
  rw [smul_smul, ← Complex.ofReal_mul, chiC_hW hM hR x]

/-- **`Σ_□h_□² = 1`.** -/
lemma hpart_End : ∑ q, hq (N := N) hM hR q * hq hM hR q = 1 := by
  refine LinearMap.ext fun f => funext fun x => ?_
  rw [LinearMap.sum_apply, Finset.sum_apply, Module.End.one_apply]
  have e : ∀ q, ((hq (N := N) hM hR q * hq hM hR q : Module.End ℂ (Site (SequenceAverages.N0 S) → Mat)) f) x =
      (((hW S hM hR q x ^ 2 : ℝ)) : ℂ) • f x := fun q => by
    show ((hW S hM hR q x : ℝ) : ℂ) • (((hW S hM hR q x : ℝ) : ℂ) • f x) = _
    rw [smul_smul]; push_cast; ring_nf
  simp only [e]
  rw [← Finset.sum_smul, ← Complex.ofReal_sum, hW_sum S hM hR x, Complex.ofReal_one, one_smul]

end WalkLocal
end CoreLean

end
