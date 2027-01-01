module

public import CoreLean.ParamFieldA
public import CoreLean.WilsonLoop.GaugeGroup.LieSubspace

/-!
# The operators with parameters are real at real parameters

Core, `def:parameter-operators` with `prop:parameter-field`(i) and `lem:real-walk-families`(ii): if the terms of a family map an object to a form with values in `𝔤` and the parameters are real, the operator with these parameters does so too, since `𝔤` is a closed real subspace.

* `WalkFamilies.opParam_mem_lie`: **one operator with parameters**.
* `WalkFamilies.AreTripleOpsReal`: the three operators of a triple map the data and the forms with values in `𝔤` to forms with values in `𝔤`.
* `WalkFamilies.areTripleOpsReal_paramTripleOps`: **the triple with real parameters has this property**.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkBridge WalkLocal PartitionUnity SequenceOperators Filter Topology

variable {N : ℕ} {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R} {ΩD : Set (Tor (ellT S.L S.mT))} {hD : GridDirichlet S hM hR ΩD} {RW : ℕ} {G : GaugeGroup N}

/-- The parameter of a walk is real if the parameters of the cubes are. -/
theorem walkParam_im (m n : ℕ) (Yc : Set (Tor (ellT S.L S.mT))) {s : Tor (ellT S.L S.mT) → ℂ} (hs : ∀ c, (s c).im = 0) (ω : RWalk hD RW) :
    (walkParam m n Yc s ω).im = 0 :=
  finprod_mem_induction (p := fun z : ℂ ↦ z.im = 0) Complex.one_im
    (fun z w (hz : z.im = 0) (hw : w.im = 0) ↦ by rw [Complex.mul_im, hz, hw, mul_zero, zero_mul, add_zero]) (fun c _ ↦ hs c)

/-- **An operator with real parameters maps an object to a form with values in `𝔤`** if the terms of the family do. -/
theorem opParam_mem_lie (hG : G.LieInput) {E₁ I : Type*} [NormedAddCommGroup E₁] [NormedSpace ℂ E₁] (m n : ℕ) (Yc : Set (Tor (ellT S.L S.mT))) (ω : I → RWalk hD RW)
    (K : I → Quad S N → E₁ →L[ℂ] Form1 N (SequenceAverages.N0 S)) {s : Tor (ellT S.L S.mT) → ℂ} (hs : ∀ c, (s c).im = 0) {Φ : Quad S N} {f : E₁} (hK : ∀ ι μ x, K ι Φ f μ x ∈ G.lie)
    (μ : Fin 4) (x : Site (SequenceAverages.N0 S)) : opParam m n Yc ω K s Φ f μ x ∈ G.lie := by
  have hterm : ∀ ι, (walkParam m n Yc s (ω ι) • K ι Φ f) μ x ∈ G.lie := fun ι ↦ by
    have hre : ((walkParam m n Yc s (ω ι)).re : ℂ) = walkParam m n Yc s (ω ι) := Complex.ext rfl (walkParam_im m n Yc hs (ω ι)).symm
    have h : ((walkParam m n Yc s (ω ι)).re : ℂ) • K ι Φ f μ x ∈ G.lie := G.smul_mem_lie (hK ι μ x) _
    rw [hre] at h
    exact h
  by_cases hsum : Summable (fun ι ↦ walkParam m n Yc s (ω ι) • K ι Φ f)
  · have hev : Continuous fun A : Form1 N (SequenceAverages.N0 S) ↦ A μ x := (continuous_apply x).comp (continuous_apply μ)
    refine hG.isClosed_lie.mem_of_tendsto ((hev.tendsto _).comp hsum.hasSum) (Eventually.of_forall fun F ↦ ?_)
    change (∑ ι ∈ F, walkParam m n Yc s (ω ι) • K ι Φ f) μ x ∈ G.lie
    rw [Finset.sum_apply, Finset.sum_apply]
    exact (GaugeGroup.lieSubmodule hG).sum_mem fun ι _ ↦ hterm ι
  · unfold opParam
    rw [tsum_eq_zero_of_not_summable hsum]
    exact G.zero_mem_lie

/-- The three operators of a triple map the data and the forms with values in `𝔤` to forms with values in `𝔤`. -/
structure AreTripleOpsReal (hG : G.LieInput) {Z : Set (Tor (ellT S.L S.mT))} (op : RetainedTripleSetOperators (S := S) hG Z) : Prop where
  H : ∀ ν : retainedTripleSetRows (S := S) Z → Matrix (Fin N) (Fin N) ℂ, (∀ c, ν c ∈ G.lie) → ∀ μ x, (op.H ν).val μ x ∈ G.lie
  H₀ : ∀ ν : retainedTripleSetRows (S := S) Z → Matrix (Fin N) (Fin N) ℂ, (∀ c, ν c ∈ G.lie) → ∀ μ x, (op.H₀ ν).val μ x ∈ G.lie
  green : ∀ g : retainedTripleFineSpace (S := S) hG Z, (∀ μ x, g.val μ x ∈ G.lie) → ∀ μ x, (op.green g).val μ x ∈ G.lie

/-- **The triple with real parameters** has this property if the terms of the three families map the objects with values in `𝔤` to forms with values in `𝔤`. -/
theorem areTripleOpsReal_paramTripleOps (hG : G.LieInput) (Zs : Set (Tor (ellT S.L S.mT))) (m n : ℕ) (Yc : Set (Tor (ellT S.L S.mT))) {IH I0 IT : Type}
    (ωH : IH → RWalk hD RW) (KH : IH → Quad S N → (LBond S → Matrix (Fin N) (Fin N) ℂ) →L[ℂ] Form1 N (SequenceAverages.N0 S))
    (ω0 : I0 → RWalk hD RW) (K0 : I0 → Quad S N → (LBond S → Matrix (Fin N) (Fin N) ℂ) →L[ℂ] Form1 N (SequenceAverages.N0 S))
    (ωT : IT → RWalk hD RW)
    (KT : IT → Quad S N → (Form2 N (SequenceAverages.N0 S) × Form0 N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S)) →L[ℂ] Form1 N (SequenceAverages.N0 S))
    {s : Tor (ellT S.L S.mT) → ℂ} (hs : ∀ c, (s c).im = 0) {Φ : Quad S N}
    (hKH : ∀ ι (ν : LBond S → Matrix (Fin N) (Fin N) ℂ), (∀ c, ν c ∈ G.lie) → ∀ μ x, KH ι Φ ν μ x ∈ G.lie)
    (hK0 : ∀ ι (ν : LBond S → Matrix (Fin N) (Fin N) ℂ), (∀ c, ν c ∈ G.lie) → ∀ μ x, K0 ι Φ ν μ x ∈ G.lie)
    (hKT : ∀ ι (g : Form1 N (SequenceAverages.N0 S)), (∀ μ x, g μ x ∈ G.lie) → ∀ μ x, KT ι Φ (0, 0, g) μ x ∈ G.lie) :
    AreTripleOpsReal (S := S) hG (paramTripleOps hG Zs m n Yc ωH KH ω0 K0 ωT KT s Φ) := by
  classical
  have hext : ∀ ν : retainedTripleSetRows (S := S) Zs → Matrix (Fin N) (Fin N) ℂ, (∀ c, ν c ∈ G.lie) → ∀ c, extRows (S := S) Zs ν c ∈ G.lie := fun ν hν c ↦ by
    unfold extRows
    split_ifs with h
    · exact hν ⟨c, h⟩
    · exact G.zero_mem_lie
  unfold paramTripleOps
  split_ifs with h
  · obtain ⟨h₁, h₂, h₃⟩ := h.choose_spec
    refine ⟨fun ν hν μ x ↦ ?_, fun ν hν μ x ↦ ?_, fun g hg μ x ↦ ?_⟩
    · rw [h₁ ν]
      exact opParam_mem_lie (hG := hG) m n Yc ωH KH hs (fun ι ↦ hKH ι (extRows (S := S) Zs ν) (hext ν hν)) μ x
    · rw [h₂ ν]
      exact opParam_mem_lie (hG := hG) m n Yc ω0 K0 hs (fun ι ↦ hK0 ι (extRows (S := S) Zs ν) (hext ν hν)) μ x
    · rw [h₃ g]
      exact opParam_mem_lie (hG := hG) m n Yc ωT KT hs (fun ι ↦ hKT ι g.val hg) μ x
  · exact ⟨fun _ _ _ _ ↦ G.zero_mem_lie, fun _ _ _ _ ↦ G.zero_mem_lie, fun _ _ _ _ ↦ G.zero_mem_lie⟩

end CoreLean.WalkFamilies

end

end
