module

public import CoreLean.WilsonLoop.Core.CurvaturePairing
public import CoreLean.WilsonLoop.Core.FineMinimiser
public import CoreLean.WilsonLoop.Core.LandauGaugeComponents
public import CoreLean.WilsonLoop.Core.LinearAverageOne
public import CoreLean.WilsonLoop.Core.MinimiserLatticeSymm
public import CoreLean.WilsonLoop.Core.SequenceOperatorsAtOne
public import CoreLean.WilsonLoop.Core.SeqDomBridge
public import CoreLean.WilsonLoop.Core.SequenceTruncate

/-!
# The linearised Landau gauge fixes the critical fields of the average at the trivial configuration

On the torus sequence `𝕋 = Ω_1 = ⋯ = Ω_p` (`DomainSeq.torus`), a field `X` of the fine lattice with
values in `𝔤` which the average `Q_p` annihilates, which is critical for `⟨∂A, ∂A⟩` under the
constraint `Q_p A = 0` (`⟨∂X, ∂δ⟩ = 0` for every `δ` with `Q_p δ = 0`), and which is in the
linearised Landau gauge `R(1) D^*(1) X = 0` (`RetainedGauge.InLandauGauge` at `U₀ = 1`), vanishes
(`DomainSeq.eq_zero_of_inLandauGauge_oneC`).  So the linearisation `H = D𝓗(0)` of the Landau-gauge
field at the trivial base is the only solution of the three conditions it satisfies (the
constraint, the Landau gauge, the criticality), which act on the components alike; this is how
Supplement `S-lem:level-lift`(ii) reads `H_k` as `A ⊗ id_𝔤` without the simplicity of `G`.

The criticality with `δ = X` makes the curvature of `X` vanish, and `Q_p X = 0` its sums, so `X` is
a gradient `dω` (the discrete Poincaré lemma, `exists_eq_bondGradient_of_bondCurvature_eq_zero`).
The Landau gauge leaves no gradient with `Q_p dω = 0` but `0`
(`DomainSeq.bondGradient_eq_zero_of_inLandauGauge_oneC`): `dω` is closed, `Q(1)` annihilates it
(`Q(1)` is `Q_p` on the single layer `T^{(p)}` of the torus sequence), and `R(1)D^*(1)` too, and
these three conditions have no common solution but `0` once `G'(1)` exists
(`SequenceOperators.eq_zero_of_D1_Qseq_Rs_eq_zero`, `SequenceOperators.isUnit_ckern_deltaP_one`).

## Main statements

* `curvaturePairing_comp_left`: `⟨∂(φ ∘ A), ∂A'⟩ = ⟨∂A, ∂(φ^* ∘ A')⟩` for a linear map `φ` of the
  values and its adjoint.
* `DomainSeq.bondGradient_eq_zero_of_inLandauGauge_oneC`: the gradients `dω` with `Q_p dω = 0`
  in the Landau gauge of `1` vanish.
* `DomainSeq.eq_zero_of_inLandauGauge_oneC`: the uniqueness above.

## References

* Supplement `S-lem:level-lift`(ii), `S-lem:alias-summability`(i).
* Core `thm:background-field`(ii), `def:operators`(ii)–(iv), `prop:relative-average-order`(v).
-/

@[expose] public section

open Finset LinearMap
open scoped InnerProductSpace

noncomputable section

namespace CoreLean.WilsonLoop

variable {d n : ℕ} [NeZero n] {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- **A linear map of the values moves across `⟨∂A, ∂A'⟩` as its adjoint**:
`⟨∂(φ ∘ A), ∂A'⟩ = ⟨∂A, ∂(φ^* ∘ A')⟩` (`bondCurvature_comp`, `LinearMap.adjoint_inner_right`). -/
theorem curvaturePairing_comp_left (φ : E →ₗ[ℝ] E) (A A' : Fin d × (Fin d → ZMod n) → E) :
    curvaturePairing E (fun b ↦ φ (A b)) A' =
      curvaturePairing E A (fun b ↦ LinearMap.adjoint φ (A' b)) := by
  simp only [curvaturePairing_apply, bondCurvature_comp, LinearMap.adjoint_inner_right]

namespace DomainSeq

open RetainedGauge GaugeGroup

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {hG : G.LieInput} {S : Scales} {e : ℕ}
  {he : e ≤ S.mT} {R : ℕ} [NeZero R] {p : ℕ}

/-- **The Landau gauge at `1` fixes the gradients of the average `0`** (Core `def:operators`(iii),
`prop:relative-average-order`(v); the uniqueness of Supplement `S-lem:level-lift`(ii)): on the
torus sequence of the scale `p`, a gradient `dω` of a function `ω` of the sites of the fine lattice
with values in `𝔤`, which `Q_p` annihilates and which is in the Landau gauge of `1`,
`R(1) D^*(1) dω = 0`, vanishes.

The form `A = dω` read on the fine lattice of the torus sequence is closed, `D(1)A = 0`
(`D1_one_D0_one`); the linear average `Q(1)` of the sequence is `Q_p` on its single layer
`T^{(p)}` (`DomainSeq.Qseq_oneC_eq_zero_of_levelAverage_eq_zero`), so `Q(1)A = 0`; and
`R(1)D^*(1)A = 0`.  The terms of `Δ_𝖺(1)` have no common kernel on the forms with values in `𝔤^c`
when `G'(1) = Δ'_𝖺(1)⁻¹` exists (`SequenceOperators.eq_zero_of_D1_Qseq_Rs_eq_zero`: there
`Q(1)D = DQ'(1)` of Core `prop:relative-average-order`(v) makes `Q'(1)ω` constant, so that `R(1)`
fixes `D^*(1)A`), and it does at `𝖺 = 1` (`SequenceOperators.isUnit_ckern_deltaP_one`). -/
theorem bondGradient_eq_zero_of_inLandauGauge_oneC (hp : p ≤ S.k)
    (ω : Site S.size → LieSpace hG)
    (hQ : S.levelAverage (LieSpace hG) p (hp.trans (Nat.le_add_left _ _))
      (bondGradient (LieSpace hG) ω) = 0)
    (hL : InLandauGauge (torus S e he R p hp).toSeqDom hG Set.univ RelativeAverage.oneC
      fun μ x ↦ LieSpace.val
        (bondGradient (LieSpace hG) ω (μ, x.cast (torus S e he R p hp).size_eq_N0.symm))) :
    bondGradient (LieSpace hG) ω = 0 := by
  set T := (torus S e he R p hp).toSeqDom
  have h := (torus S e he R p hp).size_eq_N0
  set A : Form1 N (SequenceAverages.N0 T) := fun μ x ↦
    LieSpace.val (bondGradient (LieSpace hG) ω (μ, x.cast h.symm)) with hAdef
  have hlog : (fun W : (Matrix (Fin N) (Fin N) ℂ)ˣ ↦ LogM (W : Matrix (Fin N) (Fin N) ℂ)) 1 = 0 :=
    by simpa using CoreLean.LogM_one
  have hA : SequenceOperators.piF1 hG Set.univ A = A := by
    funext μ x
    simp [SequenceOperators.piF1, SequenceOperators.bondsOf, A,
      RelativeAverage.piProj_self hG (lie_subset_lieC (LieSpace.val_mem _))]
  have hD : D1 (PairConcrete.aC T) 1 A = 0 := by
    have hDA : A = D0 (PairConcrete.aC T) 1
        fun x ↦ PairConcrete.aC T • LieSpace.val (ω (x.cast h.symm)) := by
      funext μ x
      rw [hAdef, D0, Dfw, Pi.one_apply, Pi.one_apply, Ad_one, Site.cast_add_unit, ← smul_sub,
        smul_smul, inv_mul_cancel₀ (PairConcrete.aC_ne T), one_smul]
      exact map_sub LieSpace.val _ _
    rw [hDA]
    exact D1_one_D0_one _ _ _
  have hQ' : SequenceAverages.Qseq T (fun _ ↦ True)
      (fun W : (Matrix (Fin N) (Fin N) ℂ)ˣ ↦ LogM (W : Matrix (Fin N) (Fin N) ℂ)) 1 A = 0 := by
    refine (torus S e he R p hp).Qseq_oneC_eq_zero_of_levelAverage_eq_zero
      (A := fun b ↦ LieSpace.val (bondGradient (LieSpace hG) ω b)) fun j hj b hb ↦ ?_
    obtain rfl : j = p := mem_torus_layerBonds.1 hb
    have hc := congrFun (Scales.comp_levelAverage (LieSpace.val (hG := hG))
      (hj.trans (Nat.le_add_left _ _)) (bondGradient (LieSpace hG) ω)) b
    rw [Function.comp_apply, hQ, Pi.zero_apply, map_zero] at hc
    exact hc.symm
  have hR : SequenceOperators.Rs T hG (fun _ ↦ True)
      (fun W : (Matrix (Fin N) (Fin N) ℂ)ˣ ↦ LogM (W : Matrix (Fin N) (Fin N) ℂ)) 1 1 Set.univ
      (SequenceOperators.Ds1L (PairConcrete.aC T) 1 A) = 0 := by
    have e := hL
    rwa [InLandauGauge, Set.preimage_univ, SFBounds.RsD_univ] at e
  have hA0 := SequenceOperators.eq_zero_of_D1_Qseq_Rs_eq_zero T hG hlog
    (SequenceOperators.isUnit_ckern_deltaP_one T hG hlog one_pos) hA hD hQ' hR
  funext b
  have e := congrFun (congrFun hA0 b.1) (Site.cast h b.2)
  simp only [A, Site.cast_cast, Site.cast_rfl] at e
  exact LieSpace.val_injective e

/-- **The critical fields of the average `0` in the Landau gauge of `1` vanish** (the uniqueness
of Supplement `S-lem:level-lift`(ii), with Core `thm:background-field`(ii)): on the torus sequence
of the scale `p`, a field `X` of the fine lattice with values in `𝔤` with

* `Q_p X = 0`,
* `⟨∂X, ∂δ⟩ = 0` for every `δ` with `Q_p δ = 0`,
* `R(1) D^*(1) X = 0` (`RetainedGauge.InLandauGauge` at `U₀ = 1`),

vanishes.  The criticality at `δ = X` makes the curvature of `X` vanish
(`curvatureEnergy_eq_zero_iff`), and `Q_p X = 0` its sums
(`Scales.sum_eq_zero_of_levelAverage_eq_zero`), so `X = dω`
(`exists_eq_bondGradient_of_bondCurvature_eq_zero`), and the Landau gauge leaves `dω = 0`
(`bondGradient_eq_zero_of_inLandauGauge_oneC`). -/
theorem eq_zero_of_inLandauGauge_oneC (hp : p ≤ S.k) {X : Fin 4 × Site S.size → LieSpace hG}
    (hQ : S.levelAverage (LieSpace hG) p (hp.trans (Nat.le_add_left _ _)) X = 0)
    (hcrit : ∀ δ, S.levelAverage (LieSpace hG) p (hp.trans (Nat.le_add_left _ _)) δ = 0 →
      curvaturePairing (LieSpace hG) X δ = 0)
    (hL : InLandauGauge (torus S e he R p hp).toSeqDom hG Set.univ RelativeAverage.oneC
      fun μ x ↦ LieSpace.val (X (μ, x.cast (torus S e he R p hp).size_eq_N0.symm))) :
    X = 0 := by
  have hc : bondCurvature X = 0 := by
    rw [← curvatureEnergy_eq_zero_iff, ← curvaturePairing_self]
    exact hcrit X hQ
  obtain ⟨ω, rfl⟩ := exists_eq_bondGradient_of_bondCurvature_eq_zero hc
    (S.sum_eq_zero_of_levelAverage_eq_zero _ hQ)
  exact bondGradient_eq_zero_of_inLandauGauge_oneC hp ω hQ hL

end DomainSeq

end CoreLean.WilsonLoop
