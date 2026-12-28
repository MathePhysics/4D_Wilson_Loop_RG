module

public import CoreLean.RemVQuadDef
public import Mathlib.MeasureTheory.Measure.Tilted

@[expose] public section

/-! # The local terms vanish at `A = 0`

`lem:remainder-local`(ii), the support statement: "a term which does not [depend on `A`] is a constant, which `T₂`
removes, and `J_c`, `J_b` vanish at `B = 0`". `T₂f(0) = f(0)` (`T2_at_zero`), so `𝐕_g(Y; 0) = 0` (`Vg_zero`,
`VgQ_zero`); `𝐕_J(Y; 0) = 0` is the bound of `VJQ_Y` at `A₀ = 0`. With the locality (`VgQ_local`, `VJQ_local`) the
functions vanish at every `A` which vanishes at the bonds whose points lie in the cubes of `Y`.
* `T2_at_zero`, `Vg_zero`, `VJ_eq_zero_of_card`, `VgQ_zero`. -/

open scoped Matrix.Norms.L2Operator
open Filter Topology

noncomputable section

namespace CoreLean
namespace RemainderLocal

variable {ι F : Type*} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- **`T₂f(0) = f(0)`.** -/
theorem T2_at_zero (f : (ι → F) → ℂ) : T2 f 0 = f 0 := by
  simp [T2]

variable {α κ π : Type*} [DecidableEq α]

/-- **`𝐕_g(Y; 0) = 0`.** -/
theorem Vg_zero (g : ℂ) (K : Finset κ) (Yc : κ → Finset α) (t : κ → Finset α → (ι → F) → ℂ) (Py : Finset π)
    (Yy : π → Finset α) (Gy : π → (ι → F) → ℂ) (Y : Finset α) : Vg g K Yc t Py Yy Gy Y 0 = 0 := by
  simp only [Vg, T2_at_zero, sub_self, Finset.sum_const_zero, add_zero, mul_zero]


/-- **`𝐕_J(Y) = 0` unless `#(Y) ≤ 2⁴`**, if every union of a term has at most `2⁴` cells. -/
theorem VJ_eq_zero_of_card {ι F : Type*} [Fintype ι] [NormedAddCommGroup F] {α ρ : Type*} [DecidableEq α]
    (R : Finset ρ) (Yr : ρ → Finset α) (Jr : ρ → (ι → F) → ℂ) (Y : Finset α) (A : ι → F)
    (hYr : ∀ r ∈ R, (Yr r).card ≤ 16) (hY : 16 < Y.card) : VJ R Yr Jr Y A = 0 := by
  unfold VJ
  refine Finset.sum_eq_zero fun r hr => ?_
  obtain ⟨hrR, hrY⟩ := Finset.mem_filter.1 hr
  exact absurd (hrY ▸ hYr r hrR) (not_le.2 hY)

end RemainderLocal

namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkLocal SFBounds BlockFormDirichlet WalkBridge PartitionUnity
  SequenceOperators CompressedInverse RetainedUnit ConcretePairing MultiscaleAverages RetainedGauge
  RelativeAverage AxialReference LatticePaths RegularAverages RemainderLocal

/-- **`𝐕_g(Y; Φ, 0) = 0`** at every quadruple. -/
theorem VgQ_zero {N : ℕ} [NeZero N] {G : GaugeGroup N} (S : SeqDom) (n mw : ℕ) (hmw : mw ≤ (oldSeq S n).mM)
    (hC : RetainedBaseCells (oldSeq S n) mw)
    {hM : 12 ≤ (walkSeq S n mw hmw hC).L ^ (walkSeq S n mw hmw hC).mM}
    {hR : 12 * (walkSeq S n mw hmw hC).L ≤ (walkSeq S n mw hmw hC).R}
    {ΩD : Set (Tor (ellT (walkSeq S n mw hmw hC).L (walkSeq S n mw hmw hC).mT))} (hD : GridDirichlet (walkSeq S n mw hmw hC) hM hR ΩD) [Fact (S.IsWide ΩD)] {RW : ℕ}
    {IH I0 IT : Type} (ωH : IH → RWalk hD RW)
    (KH : IH → Quad (walkSeq S n mw hmw hC) N → (LBond (walkSeq S n mw hmw hC) → Matrix (Fin N) (Fin N) ℂ) →L[ℂ]
      Form1 N (SequenceAverages.N0 (walkSeq S n mw hmw hC)))
    (ω0 : I0 → RWalk hD RW)
    (K0 : I0 → Quad (walkSeq S n mw hmw hC) N → (LBond (walkSeq S n mw hmw hC) → Matrix (Fin N) (Fin N) ℂ) →L[ℂ]
      Form1 N (SequenceAverages.N0 (walkSeq S n mw hmw hC)))
    (ωT : IT → RWalk hD RW)
    (KT : IT → Quad (walkSeq S n mw hmw hC) N → (Form2 N (SequenceAverages.N0 (walkSeq S n mw hmw hC)) ×
      Form0 N (SequenceAverages.N0 (walkSeq S n mw hmw hC)) × Form1 N (SequenceAverages.N0 (walkSeq S n mw hmw hC)))
        →L[ℂ] Form1 N (SequenceAverages.N0 (walkSeq S n mw hmw hC)))
    (a₃ a₅ : ℝ) (hG : G.LieInput) (hmn : S.mM + n ≤ (walkSeq S n mw hmw hC).mT + (walkSeq S n mw hmw hC).k)
    (cset : Finset (Fin 4 × CoarseL (hS S) S.mT S.k n)) (bset : Finset (Fin 4 × FineL (hS S) S.mT S.k n))
    (rM g : ℝ) (Yy : Site (nn (hS S) S.mT S.k (n + 1)) →
      Finset (Tor (ellT (walkSeq S n mw hmw hC).L (walkSeq S n mw hmw hC).mT)))
    (Φ : Quad (walkSeq S n mw hmw hC) N) (Y : Finset (Tor (ellT (walkSeq S n mw hmw hC).L (walkSeq S n mw hmw hC).mT))) :
    VgQ S n mw hmw hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn cset bset rM g Yy Φ Y 0 = 0 := by
  unfold VgQ
  exact Vg_zero _ _ _ _ _ _ _ _

end WalkFamilies
end CoreLean
