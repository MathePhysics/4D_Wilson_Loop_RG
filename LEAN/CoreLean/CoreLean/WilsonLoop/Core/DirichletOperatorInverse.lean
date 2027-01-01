module

public import CoreLean.SFDirichletOps

/-!
# The one-form propagator of a Dirichlet domain as a compressed inverse

Core `def:operators` takes the inverses on the forms which vanish outside the
Dirichlet domain. At a proper domain the operators are `SFBounds.PsD`, `RsD`,
`DeltaAD`, `GsD`. The operators `Ps`, `Rs`, `DeltaA`, `Gs` of `SequenceOperators`
invert `Q'G'²Q'*` on all of `𝐁`. That operator is singular once a block of `𝐁`
lies outside the domain, so they are the operators of the source on the torus only.

## Main statements

* `SFBounds.GsD_inverse` is `SequenceOperators.Gs_inverse` at any Dirichlet domain.

## References

Core `def:operators`(iii), (iv), `def:dirichlet-domain`.
-/

@[expose] public section

noncomputable section

open scoped Matrix.Norms.L2Operator

namespace CoreLean.SFBounds

open Lattices SequenceOperators CompressedInverse

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} (S : SeqDom) (hG : G.LieInput)
  (U : Config N (SequenceAverages.N0 S)) (aa : ℝ) (ΩD : Set (Site (SequenceAverages.N0 S)))
  (inN : (Matrix (Fin N) (Fin N) ℂ)ˣ → Prop)
  (log : (Matrix (Fin N) (Fin N) ℂ)ˣ → Matrix (Fin N) (Fin N) ℂ)

/-- Core `def:operators`(iv) with a Dirichlet domain. On the compressed one-forms
`GsD` is a two-sided inverse of `DeltaAD` whenever the compressed kernel is invertible. -/
theorem GsD_inverse (ha : ((SequenceAverages.a0 S : ℝ) : ℂ) ≠ 0)
    (hK : IsUnit (ckern (piF1 hG ΩD) (DeltaAD S hG inN log U aa ΩD ha)))
    (A : Form1 N (SequenceAverages.N0 S)) :
    piF1 hG ΩD (DeltaAD S hG inN log U aa ΩD ha (GsD S hG inN log U aa ΩD ha A)) = piF1 hG ΩD A ∧
      GsD S hG inN log U aa ΩD ha (DeltaAD S hG inN log U aa ΩD ha (piF1 hG ΩD A)) =
        piF1 hG ΩD A :=
  ⟨P_T_cinv (piF1_idem hG ΩD) hK A, cinv_T_P (piF1_idem hG ΩD) hK A⟩

end CoreLean.SFBounds
