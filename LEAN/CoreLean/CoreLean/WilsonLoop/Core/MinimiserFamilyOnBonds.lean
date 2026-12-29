module

public import CoreLean.SS7a
public import CoreLean.WilsonLoop.Core.DataActionPlaquettes
public import CoreLean.WilsonLoop.Core.DataActionRows
public import CoreLean.WilsonLoop.Core.SupportFieldCast
public import CoreLean.WilsonLoop.Core.SupportedMinimiserFamily
public import CoreLean.WilsonLoop.Lattice.ConfigCastMove

/-!
# The family of the minimisers for a field on the bonds of one lattice

A holomorphic family `φ` of minimisers (`IsSupportedMinimiserFamily`) takes rows on all the bonds
of the layers.  Core `prop:free-data` and `prop:box-denominator` move one field on `T^{(n)}`, whose
rows are `DomainSeq.straightRows`, and read the fluctuation on the lattice of the fine sites.  This
file gives the family as a function of the field `B` on the bonds of `T^{(n)}`, on which the actions
with a weight are holomorphic and the bound of `lem:data-action`(ii) is one for each bond.

## Main definitions

* `CoreLean.WilsonLoop.DomainSeq.fieldFamily`: the forms `B ↦ φ(B̂)`, `B` on the bonds of `T^{(n)}`.

## Main statements

* `CoreLean.WilsonLoop.DomainSeq.analyticOnNhd_plaquetteActionOn_fieldFamily`: the weighted actions
  of `e^{ia₀φ(B̂)} U` are holomorphic on the polydisc `‖B‖_∞ ≤ r` of the fields with values in
  `𝔤^c`.
* `CoreLean.WilsonLoop.DomainSeq.derivativeBounds_fieldFamily`: the decay of the derivative of the
  fluctuation in the direction of one bond of the layer `n`, away from the bond.

## References

* Core, `prop:box-denominator` ("The exponent"), `prop:free-data` ("The function"),
  `lem:data-action`(i)–(ii), `eq:data-action`, `eq:background-derivative`.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SequenceIndex PairConcrete RetainedVariational _root_.CoreLean.GaugeGroup

/-- The weighted action of a transported configuration on the transported support. -/
theorem plaquetteActionOn_cast {N n n' : ℕ} [NeZero n] [NeZero n'] (e : n = n')
    (W : Finset (Site n)) (ζ : Site n × Fin 4 × Fin 4 → ℝ) (U : Config N n) :
    plaquetteActionOn (W.map (Site.castEquiv e).toEmbedding) (fun p ↦ ζ (p.1.cast e.symm, p.2))
      (U.cast e) = plaquetteActionOn W ζ U := by
  subst e
  rw [show (Site.castEquiv (rfl : n = n)).toEmbedding = Function.Embedding.refl _ from rfl,
    Finset.map_refl]
  rfl

namespace DomainSeq

variable {N : ℕ} {G : GaugeGroup N} {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R]
  (D : DomainSeq S e he R) (n : ℕ) (hn : n ≤ S.k)

/-- **A family of fluctuations as a function of a field on `T^{(n)}`** (Core `prop:free-data`, "The
function"): `B ↦ φ(B̂)`, with the rows `B̂` of `B` on the layers and the form read on the fine
lattice of the scales. -/
def fieldFamily
    (φ : (LBond D.toSeqDom → Matrix (Fin N) (Fin N) ℂ) →
      Form1 N (SequenceAverages.N0 D.toSeqDom))
    (B : Fin 4 × Site (S.cellNum n) → Matrix (Fin N) (Fin N) ℂ) : Form1 N S.size :=
  Form1.cast D.size_eq_N0.symm (φ (D.straightRows n hn B))

variable {D n hn}
  {φ : (LBond D.toSeqDom → Matrix (Fin N) (Fin N) ℂ) → Form1 N (SequenceAverages.N0 D.toSeqDom)}
  {r : ℝ} {B : Fin 4 × Site (S.cellNum n) → Matrix (Fin N) (Fin N) ℂ}

/-- The family vanishes at the field `0` if `φ(0) = 0` (`IsSupportedMinimiserFamily.zero`). -/
theorem fieldFamily_zero (h : φ 0 = 0) : D.fieldFamily n hn φ 0 = 0 := by
  rw [fieldFamily, map_zero, h]
  exact map_zero (Form1.castₗ _)

section Analytic

variable (hG : G.LieInput) (h : AnalyticOnNhd ℂ φ (rowPolydiscC G (LBond D.toSeqDom) r))
include hG h

/-- The fluctuation is holomorphic on the closed polydisc of the fields with values in `𝔤^c`,
if `φ` is on that of the rows (`IsSupportedMinimiserFamily.analytic`). -/
theorem analyticOnNhd_fieldFamily :
    AnalyticOnNhd ℂ (D.fieldFamily n hn φ) (rowPolydiscC G _ r) := fun B hB ↦
  ((Form1.castL D.size_eq_N0.symm).analyticAt _).comp <|
    (h _ (straightRows_mem_rowPolydiscC hG hB)).comp ((D.straightRows n hn).analyticAt B)

/-- **The weighted actions are holomorphic in the field** (Core `prop:box-denominator`, "The
exponent"): `Φ_{1-ζ}` is of this form. -/
theorem analyticOnNhd_plaquetteActionOn_fieldFamily (Z : Finset (Site S.size))
    (ζ : Site S.size × Fin 4 × Fin 4 → ℝ) (b : ℂ) (U : Config N S.size) :
    AnalyticOnNhd ℂ (fun B ↦ plaquetteActionOn Z ζ (expMul b (D.fieldFamily n hn φ B) U))
      (rowPolydiscC G _ r) :=
  analyticOnNhd_plaquetteActionOn Z ζ fun μ x _ B hB ↦
    RetainedSmallField.expMul_family_analyticAt b (fun _ ↦ U) _ (fun _ _ ↦ analyticAt_const)
      (fun μ x ↦ analyticAt_pi_iff.1
        (analyticAt_pi_iff.1 (analyticOnNhd_fieldFamily hG h B hB) μ) x) μ x

end Analytic

section Family

variable {hG : G.LieInput} {W : Set (Site (SequenceAverages.N0 D.toSeqDom))} {a C C' δ₂ β : ℝ}
  {V₀ : LBond D.toSeqDom → (Matrix (Fin N) (Fin N) ℂ)ˣ}
  {U₀ : Config N (SequenceAverages.N0 D.toSeqDom)}
  (h : IsSupportedMinimiserFamily D.toSeqDom hG W a V₀ U₀ r C C' δ₂ β φ)
include h

/-- **The derivative in the direction of one bond of the layer `n` decays away from the bond** (Core
`eq:background-derivative`), for a sequence which ends at the order `n > 0`. -/
theorem derivativeBounds_fieldFamily (hn₀ : 0 < n) (hΩ : D.Ω (n + 1) = ∅)
    (hB : B ∈ rowPolydiscC G _ r) {b : Fin 4 × Site (S.cellNum n)} (hb : b ∈ D.layerBonds n hn)
    {X : Fin 4 × Site (S.cellNum n) → Matrix (Fin N) (Fin N) ℂ} (hX : ∀ b', X b' ∈ G.lieC)
    (hXb : ∀ b' ≠ b, X b' = 0) :
    RetainedBackgroundDerivativeBounds U₀ (D.toLBond hn b hb) δ₂ β C C' ‖X b‖
      (fderiv ℂ φ (D.straightRows n hn B) (D.straightRows n hn X)) := by
  have := (h.derivative (D.straightRows n hn B) (straightRows_mem_rowPolydiscC hG hB)
    (D.toLBond hn b hb) hn₀
    (D.straightRows n hn X) (straightRows_mem (Submodule.zero_mem (G.lieCSubmodule hG)) hX)
    fun _ hc ↦ straightRows_eq_zero_of_ne hΩ hb hXb hc).2
  rwa [norm_straightRows_of_forall_ne hb hXb] at this

end Family

variable (φ B) in
/-- The configuration moved by the family, read on the two fine lattices. -/
theorem expMul_straightRows (U : Config N S.size) :
    expMul (aC D.toSeqDom) (φ (D.straightRows n hn B)) (U.cast D.size_eq_N0) =
      (expMul (S.spacing 0) (D.fieldFamily n hn φ B) U).cast D.size_eq_N0 := by
  have ha : aC D.toSeqDom = (S.spacing 0 : ℂ) := congrArg _ (a0_toSeqDom D)
  rw [expMul_cast, fieldFamily, Form1.cast_cast, ha]
  rfl

end DomainSeq

end CoreLean.WilsonLoop
