module

public import CoreLean.WilsonLoop.Core.BackgroundFieldFirstOrder
public import CoreLean.WilsonLoop.Core.PlaquetteActionOnWeight
public import CoreLean.WilsonLoop.Core.WeightedActionGradient

/-!
# The first order of the action in the fluctuation field — `prop:wilson-terms`

Core, `Continuum Limit Drafts/BALABAN_CORE.tex`, the proof of `prop:wilson-terms`, steps (3)--(5),
and of `prop:wilson-local-complex`, Step B, (B1)(ii).  The background field of a sequence of domains
at the data `e^{iB}V₀` is `e^{ia₀𝓗(B)}U₀`, and `𝓗 = K + 𝓗₂` with the part `K` of the first order in
the rows `B` (`DomainSeq.supportBackgroundDeriv`).  The first order of the action in `B` is the
derivative of the action at `U₀` in the direction `K`.

## Main definitions

* `CoreLean.WilsonLoop.DomainSeq.actionFirstOrder`: the first order of the action with a weight.

## Main statements

* `CoreLean.WilsonLoop.DomainSeq.supportBackgroundDeriv_smul`,
  `CoreLean.WilsonLoop.DomainSeq.actionFirstOrder_smul`: both are homogeneous in the rows.
* `CoreLean.WilsonLoop.DomainSeq.actionFirstOrder_eq_sum`: the first order as a sum over the
  plaquettes.

## References

* Core, `prop:wilson-terms`, `thm:background-field`(iii), `prop:wilson-local-complex`.
-/

@[expose] public section

noncomputable section

open scoped Matrix.Norms.L2Operator

namespace CoreLean.WilsonLoop

open _root_.CoreLean.GaugeGroup SequenceIndex

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ}
  [NeZero R]

/-- **The first order of the action in the fluctuation field** (Core, `prop:wilson-terms`, steps
(3)--(5)): `d/dt A_W(w, e^{ia₀tK}U₀)|_{t=0}`, where `K` is the part of the first order in the rows
`B` of the background field at the base `(V₀, U₀)`, with the radius `r` and the bound `B₆`. -/
def DomainSeq.actionFirstOrder (D : DomainSeq S e he R) (hG : G.LieInput) (W : Finset (Site S.size))
    (V₀ : Data G S) (U₀ : GField G S.size) (r B₆ : ℝ) (w : Site S.size × Fin 4 × Fin 4 → ℝ)
    (B : LBond D.toSeqDom → Matrix (Fin N) (Fin N) ℂ) : ℂ :=
  fderiv ℂ (fun A ↦ plaquetteActionOn W w (expMul ((S.spacing 0 : ℝ) : ℂ) A U₀.toConfig)) 0
    (D.supportBackgroundDeriv hG W V₀ U₀ r B₆ B)

variable {D : DomainSeq S e he R} {hG : G.LieInput} {W : Finset (Site S.size)} {V₀ : Data G S}
  {U₀ : GField G S.size} {r B₆ : ℝ}

/-- The part `K` of the first order is homogeneous in the rows. -/
theorem DomainSeq.supportBackgroundDeriv_smul (c : ℂ)
    (B : LBond D.toSeqDom → Matrix (Fin N) (Fin N) ℂ) :
    D.supportBackgroundDeriv hG W V₀ U₀ r B₆ (c • B) =
      c • D.supportBackgroundDeriv hG W V₀ U₀ r B₆ B := by
  rw [supportBackgroundDeriv, map_smul]
  exact (Form1.castₗ (N := N) D.size_eq_N0.symm).map_smul c _

/-- The first order is homogeneous in the rows. -/
theorem DomainSeq.actionFirstOrder_smul (w : Site S.size × Fin 4 × Fin 4 → ℝ) (c : ℂ)
    (B : LBond D.toSeqDom → Matrix (Fin N) (Fin N) ℂ) :
    D.actionFirstOrder hG W V₀ U₀ r B₆ w (c • B) =
      c * D.actionFirstOrder hG W V₀ U₀ r B₆ w B := by
  rw [actionFirstOrder, supportBackgroundDeriv_smul, map_smul, smul_eq_mul, actionFirstOrder]

/-- The first order is the sum of those of the plaquettes. -/
theorem DomainSeq.actionFirstOrder_eq_sum (w : Site S.size × Fin 4 × Fin 4 → ℝ)
    (B : LBond D.toSeqDom → Matrix (Fin N) (Fin N) ℂ) :
    D.actionFirstOrder hG W V₀ U₀ r B₆ w B = ∑ p ∈ plaquettesIn W,
      (w p : ℂ) * D.actionFirstOrder hG W V₀ U₀ r B₆ (Pi.single p 1) B := by
  rw [actionFirstOrder, fderiv_plaquetteActionOn_expMul]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  rw [actionFirstOrder, smul_eq_mul]
  simp only [plaquetteActionOn_single hp]

end CoreLean.WilsonLoop
