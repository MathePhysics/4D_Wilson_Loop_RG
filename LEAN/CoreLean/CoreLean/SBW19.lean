module

public import CoreLean.SBW18
public import CoreLean.SBW12

@[expose] public section

/-! # `lem:scalar-block-inverse-walks`: `ℰ_□` as a block bound in `□̃⁴`

BALABAN_CORE.tex, proof of `lem:scalar-block-inverse-walks`, "terms of one cube" (l. 9933): `ℰ_□ = [χ_□X_□, h_□]C_□h_□E`
has a block bound in `□̃¹` with the exponent `0`. From the bound `Ecomm_BB` on the cutoff data:
* `Ecomm_eq`: `ℰ_□f = V(C_□(h_□Ef))` with `V = χ_□X_□h_□ − h_□χ_□X_□`;
* `hE_reads`: `h_□E` reads its argument on `□̃⁴`;
* `Ecomm_vanish`: `(ℰ_□f)(y) = 0` where `χ_□(y) = 0`, in particular outside `□̃⁴`;
* `Ecomm_HB_of_BB`: the bound as `HasBlockBound` from data to data in `□̃⁴`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages WalkBridge WalkLocal PartitionUnity SequenceOperators SmallFieldBlocks
  SmallFieldDecay SFBounds SFBox CompressedInverse BlockCalc

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} (hG : G.LieInput)
variable {S : SeqDom} (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R)
variable {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)
variable {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD) [Fact (SFBounds.WideDom S (S.ef ⁻¹' ΩD))]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Op" => Module.End ℂ (Fine → Mat)
local notation "DD" => S.ef ⁻¹' ΩD

/-- `ℰ_□f = V(C_□(h_□Ef))`. -/
lemma Ecomm_eq (q : Cube S hM hR) (U : Config N (SequenceAverages.N0 S)) (f : Fine → Mat) :
    Ecomm hG hM hR hme heM hD q U f =
      (chiq hM hR q * blockDirichletLocalOp hM hR hme heM hD hG U q * hCDir S hM hR hD q -
        hCDir S hM hR hD q * (chiq hM hR q * blockDirichletLocalOp hM hR hme heM hD hG U q) : Op)
        (blockDirichletLocalInv hM hR hme heM hD hG U q (hCDir S hM hR hD q (blockSiteCorner hG S DD f))) := rfl

/-- `h_□E` reads its argument on `□̃⁴`. -/
lemma hE_reads (q : Cube S hM hR) (f : Fine → Mat) :
    hCDir S hM hR hD q (blockSiteCorner hG S DD f) =
      hCDir S hM hR hD q (blockSiteCorner hG S DD (pointDataKind.rest (enl q 4) f)) := by
  classical
  funext x
  change ((hWDir S hM hR hD q x : ℝ) : ℂ) • blockSiteCorner hG S DD f x =
    ((hWDir S hM hR hD q x : ℝ) : ℂ) • blockSiteCorner hG S DD (pointDataKind.rest (enl q 4) f) x
  by_cases h0 : hWDir S hM hR hD q x = 0
  · simp [h0]
  · have hx := mem_enl4_of_hW hM hR hD q h0
    rw [(corner_pt (S := S) hG DD).1 f (pointDataKind.rest (enl q 4) f) x (by
      change f x = if x ∈ enl q 4 then f x else 0
      rw [if_pos hx])]

/-- `(ℰ_□f)(y) = 0` where `χ_□(y) = 0`. -/
lemma Ecomm_vanish (q : Cube S hM hR) (U : Config N (SequenceAverages.N0 S)) (f : Fine → Mat) (y : Fine)
    (hy : chiC hM hR (q := q) y = 0) : Ecomm hG hM hR hme heM hD q U f y = 0 := by
  rw [Ecomm_eq]
  set g := blockDirichletLocalInv hM hR hme heM hD hG U q (hCDir S hM hR hD q (blockSiteCorner hG S DD f))
  change (chiC hM hR (q := q) y : ℂ) • (blockDirichletLocalOp hM hR hme heM hD hG U q (hCDir S hM hR hD q g) y) -
    (hWDir S hM hR hD q y : ℂ) • ((chiC hM hR (q := q) y : ℂ) • blockDirichletLocalOp hM hR hme heM hD hG U q g y) = 0
  simp [hy]

open scoped Classical in
/-- **The bound of `ℰ_□` as a block bound in `□̃⁴`** from its bound on the cutoff data. -/
theorem Ecomm_HB_of_BB (q : Cube S hM hR) (U : Config N (SequenceAverages.N0 S)) {b θ : ℝ} (hb : 0 ≤ b)
    (hBB : BB (aB S) (dB S) (Ecomm hG hM hR hme heM hD q U) (nrmD S) (nrmD S) Finset.univ
      (blockDirichletCutoffData hM hR hD q) b 0 θ) :
    HasBlockBound (pointDataKind (N := N) (S := S)) pointDataKind U (Ecomm hG hM hR hme heM hD q U)
      (enl q 4) b 0 θ := by
  classical
  have hI : ∀ z ∈ blockDirichletCutoffData hM hR hD q, z.1 ∈ enl q 4 := fun z hz =>
    mem_enl4_of_hW hM hR hD q (Finset.mem_filter.mp hz).2.2
  refine ⟨fun f => ?_, fun f y hy => ?_, fun f y hy => ?_⟩
  · rw [Ecomm_eq, Ecomm_eq, hE_reads hG hM hR hD q f]
  · change ‖Ecomm hG hM hR hme heM hD q U f y.1‖ = 0
    have h0 : WalkLocal.chiC hM hR (q := q) y.1 = 0 := by
      unfold WalkLocal.chiC
      rw [if_neg]
      intro hd
      apply hy
      have hs := sM_pos (S := S) q.1
      show dist (S.ef y.1) (cubeC hM hR (q := q)) ≤ (((4 : ℕ) : ℝ) + 1) * sM S q.1
      push_cast
      linarith
    rw [Ecomm_vanish hG hM hR hme heM hD q U f y.1 h0, norm_zero]
  · have h1 := (hBB f y).2 (Finset.mem_univ y)
    change ‖Ecomm hG hM hR hme heM hD q U f y.1‖ ≤ b * aB S y ^ (0 : ℤ) *
      ∑ z ∈ blockDirichletCutoffData hM hR hD q, Real.exp (-(θ * dB S y z)) * ‖f z.1‖ at h1
    change ‖Ecomm hG hM hR hme heM hD q U f y.1‖ ≤ b * WalkLocal.vectorBlockSpacing S y.1 ^ (0 : ℤ) *
      ∑ y' ∈ Finset.univ.filter (fun y' : Bp S => y'.1 ∈ enl q 4), Real.exp (-(θ * S.dF y.1 y'.1)) * ‖f y'.1‖
    rw [zpow_zero, mul_one] at h1 ⊢
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ hb)
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun z hz => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hI z hz⟩)
      fun z _ _ => mul_nonneg (Real.exp_pos _).le (norm_nonneg _)

end WalkFamilies
end CoreLean

end
