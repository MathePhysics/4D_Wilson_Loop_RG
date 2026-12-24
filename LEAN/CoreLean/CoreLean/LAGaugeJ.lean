module

public import CoreLean.LAJLocal
public import CoreLean.LAPairRepInst

@[expose] public section

/-! # The second entry of the transformed quadruple

BALABAN_CORE.tex, proof of `prop:localised-action`(ii), the invariance: the first three terms of `eq:potential-pair` at
the transformed pair are compared with those at the quadruple `Φ* = (q₁'.U, Ad_kK, Ad_kψ, Ad_kp″)`, which must have the
second entry of `q₁'` at the interior bonds of a set `W`. The second entry of a gauge transform is the transform of the
second entry (`J_gauge`, from `Ds2_gauge` and `D0_gauge`); at an interior bond of `W` it reads the configuration
on the bonds of `W` only (`quadJ_congr_interior`), where the configuration of `q'` is that of `q` transformed by `k`; the
second entry of the quadruple of a representative is that of its pair at the interior bonds of the domain
(`q1_current_interior`); and the second entry of `q'` is `Ad_k` of that of `q` (`hJJ`). So the second entries agree
(`repQuad_gauge_J`).
* `J_gauge`, `repQuad_gauge_J`. -/

open scoped Classical Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedUnit

open Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge RetainedVariational MultiscaleAverages
  LatticePaths RelativeAverage AxialReference WalkLocal BlockFormDirichlet PairConcrete RemainderLocal BlockPaths
  AverageHolo ParamExp WalkFamilies WalkBridge

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

variable (S : SeqDom) (n mw : ℕ) (hmw' : mw ≤ (oldSeq S n).mM) (hC : RetainedBaseCells (oldSeq S n) mw)

local notation "TT" => WalkFamilies.walkSeq S n mw hmw' hC

/-- **The second entry of the transformed quadruple** (see the module documentation). -/
theorem repQuad_gauge_J (hG : G.LieInput) {Z Z' : Set (Tor (ellT S.L S.mT))} (q : RetainedSmallField.PairOn (N := N) S Z)
    (q' : RetainedSmallField.PairOn (N := N) S Z') {βd βd' γ₀ γ₀' : ℝ} {j j' : ℕ}
    (U : SupportedConfig S (RetainedSmallField.fineSet S Z) N) (K : Form2 N (SequenceAverages.N0 S))
    (ψ : Form0 N (SequenceAverages.N0 S)) (p : Form1 N (SequenceAverages.N0 S))
    (hdiv : RetainedSmallField.DivergenceFormsOn S hG βd Z (supportedConfigValue S (RetainedSmallField.fineSet S Z) U)
      j γ₀ (RetainedSmallField.formValue S Z q.2) K ψ p)
    (U' : SupportedConfig S (RetainedSmallField.fineSet S Z') N) (K' : Form2 N (SequenceAverages.N0 S))
    (ψ' : Form0 N (SequenceAverages.N0 S)) (p' : Form1 N (SequenceAverages.N0 S))
    (hdiv' : RetainedSmallField.DivergenceFormsOn S hG βd' Z' (supportedConfigValue S (RetainedSmallField.fineSet S Z') U')
      j' γ₀' (RetainedSmallField.formValue S Z' q'.2) K' ψ' p')
    (k : Site (SequenceAverages.N0 (TT)) → (Matrix (Fin N) (Fin N) ℂ)ˣ) {W : Set (Site (SequenceAverages.N0 (TT)))}
    (hWZ : ∀ μ x, RetainedSmallField.IsInteriorBond (TT) W μ x →
      RetainedSmallField.IsInteriorBond S (RetainedSmallField.fineSet S Z) μ x)
    (hWZ' : ∀ μ x, RetainedSmallField.IsInteriorBond (TT) W μ x →
      RetainedSmallField.IsInteriorBond S (RetainedSmallField.fineSet S Z') μ x)
    (hUW : ∀ ν y, y ∈ W → y + unit _ ν ∈ W →
      RetainedSmallField.pairConfig S q' ν y = ((RetainedSmallField.pairConfig S q).gauge k) ν y)
    (hJJ : ∀ μ x, RetainedSmallField.IsInteriorBond (TT) W μ x →
      RetainedSmallField.formValue S Z' q'.2 μ x = Ad (k x) (RetainedSmallField.formValue S Z q.2 μ x)) :
    ∀ μ x, RetainedSmallField.IsInteriorBond (TT) W μ x →
      (repQuad S n mw hmw' hC q' U' K' ψ' p').J μ x =
        (⟨(repQuad S n mw hmw' hC q' U' K' ψ' p').U, ((repQuad S n mw hmw' hC q U K ψ p).gauge k).K,
          ((repQuad S n mw hmw' hC q U K ψ p).gauge k).ψ, ((repQuad S n mw hmw' hC q U K ψ p).gauge k).p⟩ :
            Quad (TT) N).J μ x := by
  intro μ x hx
  have h1 : (repQuad S n mw hmw' hC q' U' K' ψ' p').J μ x = RetainedSmallField.formValue S Z' q'.2 μ x :=
    WalkFamilies.q1_current_interior hG S q' U' K' ψ' p' hdiv' μ x (hWZ' μ x hx)
  have h2 : (repQuad S n mw hmw' hC q U K ψ p).J μ x = RetainedSmallField.formValue S Z q.2 μ x :=
    WalkFamilies.q1_current_interior hG S q U K ψ p hdiv μ x (hWZ μ x hx)
  have h3 := WalkFamilies.quadJ_congr_interior (Φ := (repQuad S n mw hmw' hC q U K ψ p).gauge k)
    (Φ' := (⟨(repQuad S n mw hmw' hC q' U' K' ψ' p').U, ((repQuad S n mw hmw' hC q U K ψ p).gauge k).K,
      ((repQuad S n mw hmw' hC q U K ψ p).gauge k).ψ, ((repQuad S n mw hmw' hC q U K ψ p).gauge k).p⟩ : Quad (TT) N))
    hx (fun ν y hy hy' => hUW ν y hy hy') rfl rfl rfl
  rw [h3, CoreLean.WalkFamilies.J_gauge, h1, hJJ μ x hx, ← h2]
  rfl

end RetainedUnit
end CoreLean
