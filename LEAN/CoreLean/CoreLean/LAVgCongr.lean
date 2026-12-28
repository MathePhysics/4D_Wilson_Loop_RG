module

public import CoreLean.RemVQuadDef

@[expose] public section

/-! # The gauge-fixing part of the potential reads the cube functions at the parameters inside `Y`

`VgQ(Y; Φ, A)` is formed from the terms `t_□(Y ∖ Y_c(□))` of the cubes `□` of the step whose centres lie in `Y`, which are
formed from the cube function `cubeFQ` at the lift of `Y ∖ Y_c(□)` (the parameters of the cells of `Y`), and from the
gauge-fixing terms, formed from the configuration. `VgQ_congr`: at two quadruples with the same configuration whose
cube functions agree at the lifts of the sets inside `Y`, `VgQ` agrees.
* `VgQ_congr`. -/

open scoped Matrix.Norms.L2Operator
open Filter Topology Metric

noncomputable section

namespace CoreLean
namespace RetainedUnit

open Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge RetainedVariational MultiscaleAverages
  LatticePaths RelativeAverage AxialReference WalkLocal BlockFormDirichlet PairConcrete RemainderLocal BlockPaths
  AverageHolo ParamExp WalkFamilies WalkBridge

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

section Quad

variable (S : SeqDom) (n mw : ℕ) (hmw' : mw ≤ (oldSeq S n).mM) (hC : RetainedBaseCells (oldSeq S n) mw)

local notation "TT" => WalkFamilies.walkSeq S n mw hmw' hC


/-- **`𝐕_g(Y)` reads the terms of the cubes with centres in `Y` at `Y ∖ Y_c` only.** -/
theorem Vg_congr_t {κ α ι π F : Type*} [DecidableEq α] [NormedAddCommGroup F] [NormedSpace ℂ F]
    (g : ℂ) (K : Finset κ) (Yc : κ → Finset α) (t t' : κ → Finset α → (ι → F) → ℂ) (Py : Finset π)
    (Yy : π → Finset α) (Gy : π → (ι → F) → ℂ) (Y : Finset α) (A : ι → F)
    (h : ∀ k ∈ K.filter (fun k => Yc k ⊆ Y), t' k (Y \ Yc k) = t k (Y \ Yc k)) :
    Vg g K Yc t' Py Yy Gy Y A = Vg g K Yc t Py Yy Gy Y A := by
  unfold Vg
  rw [Finset.sum_congr rfl fun k hk => by rw [h k hk]]

open Classical in
/-- **`VgQ` at two quadruples with the same configuration and the same cube functions inside `Y`** (see the module
documentation). -/
theorem VgQ_congr {hM : 12 ≤ (TT).L ^ (TT).mM} {hR : 12 * (TT).L ≤ (TT).R}
    {ΩD : Set (Tor (ellT (TT).L (TT).mT))} (hD : GridDirichlet (TT) hM hR ΩD) [Fact (S.IsWide ΩD)] {RW : ℕ}
    {IH I0 IT : Type} (ωH : IH → RWalk hD RW)
    (KH : IH → Quad (TT) N → (LBond (TT) → Mat) →L[ℂ] Form1 N (SequenceAverages.N0 (TT)))
    (ω0 : I0 → RWalk hD RW)
    (K0 : I0 → Quad (TT) N → (LBond (TT) → Mat) →L[ℂ] Form1 N (SequenceAverages.N0 (TT)))
    (ωT : IT → RWalk hD RW)
    (KT : IT → Quad (TT) N → (Form2 N (SequenceAverages.N0 (TT)) × Form0 N (SequenceAverages.N0 (TT)) ×
      Form1 N (SequenceAverages.N0 (TT))) →L[ℂ] Form1 N (SequenceAverages.N0 (TT)))
    (a₃ a₅ : ℝ) (hG : G.LieInput) (hmn : S.mM + n ≤ (TT).mT + (TT).k)
    (cset : Finset (Fin 4 × CoarseL (hS S) S.mT S.k n)) (bset : Finset (Fin 4 × FineL (hS S) S.mT S.k n))
    (rM g : ℝ) (Yy : Site (nn (hS S) S.mT S.k (n + 1)) → Finset (Tor (ellT (TT).L (TT).mT)))
    {Φ Φ' : Quad (TT) N} (hU : Φ'.U = Φ.U) (Y : Finset (Tor (ellT (TT).L (TT).mT)))
    (hcube : ∀ k, stepCellsW S n mw hmw' hC k ⊆ Y →
      ∀ σ' : Finset (stepSigma0 S n mw hmw' hC hmn k), finT σ' ⊆ Y → ∀ A s,
        cubeFQ S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn k σ' cset bset rM g Φ' A s =
          cubeFQ S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn k σ' cset bset rM g Φ A s)
    (A : Form1 N (nn (hS S) S.mT S.k n)) :
    VgQ S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn cset bset rM g Yy Φ' Y A =
      VgQ S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn cset bset rM g Yy Φ Y A := by
  have ht : ∀ k ∈ (Finset.univ : Finset (Fin 4 → Fin (StepCubes.stepQ (oldSeq S n) n))).filter
      (fun k => stepCellsW S n mw hmw' hC k ⊆ Y),
      (fun A => cubeTQ (stepSigma0 S n mw hmw' hC hmn k)
        (fun τ => ∀ c ∈ τ, c.val ∈ reachCells (S := TT) S.mM n
          (stepCellsW S n mw hmw' hC k : Set (Tor (ellT (TT).L (TT).mT)))
          (finT τ : Set (Tor (ellT (TT).L (TT).mT))))
        (Finset.univ : Finset (stepSigma0 S n mw hmw' hC hmn k)).toList
        (fun σ' A => cubeFQ S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn k σ' cset bset rM g Φ' A)
        (Y \ stepCellsW S n mw hmw' hC k) A) =
      (fun A => cubeTQ (stepSigma0 S n mw hmw' hC hmn k)
        (fun τ => ∀ c ∈ τ, c.val ∈ reachCells (S := TT) S.mM n
          (stepCellsW S n mw hmw' hC k : Set (Tor (ellT (TT).L (TT).mT)))
          (finT τ : Set (Tor (ellT (TT).L (TT).mT))))
        (Finset.univ : Finset (stepSigma0 S n mw hmw' hC hmn k)).toList
        (fun σ' A => cubeFQ S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn k σ' cset bset rM g Φ A)
        (Y \ stepCellsW S n mw hmw' hC k) A) := fun k hk => by
    have hkY := (Finset.mem_filter.1 hk).2
    funext A
    unfold cubeTQ liftT
    split_ifs with hσ
    · have hsub : finT (liftF (stepSigma0 S n mw hmw' hC hmn k) (Y \ stepCellsW S n mw hmw' hC k)) ⊆ Y := by
        unfold finT
        rw [map_liftF hσ.1]
        exact Finset.sdiff_subset
      have e : cubeFQ S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn k
          (liftF (stepSigma0 S n mw hmw' hC hmn k) (Y \ stepCellsW S n mw hmw' hC k)) cset bset rM g Φ' A =
          cubeFQ S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn k
          (liftF (stepSigma0 S n mw hmw' hC hmn k) (Y \ stepCellsW S n mw hmw' hC k)) cset bset rM g Φ A :=
        funext fun s => hcube k hkY _ hsub A s
      simp only [e]
    · rfl
  unfold VgQ
  rw [hU]
  exact Vg_congr_t _ _ _ _ _ _ _ _ _ _ ht

end Quad

end RetainedUnit
end CoreLean
