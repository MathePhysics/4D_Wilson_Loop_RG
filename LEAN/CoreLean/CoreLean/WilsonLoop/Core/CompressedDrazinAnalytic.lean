module

public import CoreLean.WilsonLoop.Core.CompressedDrazin
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Analytic.InvariantSubspace

/-!
# Compressed Drazin inverses of analytic families on invariant blocks

Supplement `S-sec:symbols`, "Cosets": the operators of a step are formed from the configuration
by sums, composites and inverses taken block by block, and on a block where the inverted operators
are injective at `U = 1` they are analytic in the configuration ("the operators are real-analytic
functions of the link variables"), while on the block of the coset `ℤp` they need not be.  The
inverses of `Core/StepOperators.lean` are compressed Drazin inverses
(`CompressedInverse.cdrazin`, `CompressedInverse.hdrazin`): this file shows that they are analytic
on every invariant block on which the compressed operator is injective at the base point, in the
calculus of `AnalyticAtMapsTo` (`ForMathlib/Analysis/Analytic/InvariantSubspace.lean`).

## Main statements

* `AnalyticAtMapsTo.ckern`: `ΠTΠ + 1 - Π` is analytic on a block where `T` is.
* `AnalyticAtMapsTo.cdrazin`: **the compressed Drazin inverses `Π (ΠTΠ + 1 - Π)ᴰ` of an analytic
  family are analytic on an invariant block on which `ΠT(t₀)Π` is injective.**
* `AnalyticAtMapsTo.hdrazin`: so is `H = G Q^* (Q G Q^*)ᴰ`, where `Q G(t₀) Q^*` is injective on the
  compressed block.

## References

* Supplement `S-sec:symbols` ("Symbols", "Cosets"), `S-prop:current-terms`(c).
-/

@[expose] public section

open LinearMap

namespace CoreLean.CompressedInverse

variable {𝕜 E V F : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] [Algebra 𝕜 ℂ]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup V] [NormedSpace 𝕜 V] [Module ℂ V] [IsScalarTower 𝕜 ℂ V]
  [FiniteDimensional 𝕜 V] [FiniteDimensional ℂ V]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [Module ℂ F] [IsScalarTower 𝕜 ℂ F]
  [FiniteDimensional 𝕜 F] [FiniteDimensional ℂ F]
  {t₀ : E} {P : Module.End ℂ V} {T : E → Module.End ℂ V} {p : Submodule ℂ V}

omit [FiniteDimensional ℂ V] in
/-- **`ΠTΠ + 1 - Π` is analytic on a block on which `T` is**, the block being invariant under
`Π`. -/
theorem _root_.AnalyticAtMapsTo.ckern (hT : AnalyticAtMapsTo 𝕜 T p p t₀)
    (hPp : ∀ x ∈ p, P x ∈ p) : AnalyticAtMapsTo 𝕜 (fun t ↦ ckern P (T t)) p p t₀ :=
  (((AnalyticAtMapsTo.const hPp).mul hT).mul (.const hPp)).add
    (AnalyticAtMapsTo.one.sub (.const hPp))

/-- **The compressed Drazin inverses of an analytic family are analytic on an invariant block on
which the compressed operator is injective at `t₀`** (Supplement `S-sec:symbols`: the inverses are
taken fibrewise): for an idempotent `Π` preserving `p`, if `T` is analytic on `p` at `t₀`, maps it
into itself near `t₀`, and `ΠT(t₀)Π` is injective on `p ∩ ran Π`, then `t ↦ cdrazin Π (T t)` is
analytic on `p` at `t₀`.  `ΠTΠ + 1 - Π` is then injective on `p` (`disjoint_ker_ckern`), and its
Drazin inverse is analytic there (`AnalyticAtMapsTo.drazinInverse`). -/
theorem _root_.AnalyticAtMapsTo.cdrazin (hP : ∀ x, P (P x) = P x) (hPp : ∀ x ∈ p, P x ∈ p)
    (hT : AnalyticAtMapsTo 𝕜 T p p t₀) (hinj : ∀ x ∈ p, P x = x → P (T t₀ x) = 0 → x = 0) :
    AnalyticAtMapsTo 𝕜 (fun t ↦ cdrazin P (T t)) p p t₀ :=
  (AnalyticAtMapsTo.const hPp).mul ((hT.ckern hPp).drazinInverse (disjoint_ker_ckern hP hinj))

omit [FiniteDimensional ℂ V] in
/-- **`H = G Q^* (Q G Q^*)ᴰ` is analytic on the blocks** (the block form of upstream's `Hop`, with
the compressed Drazin inverse): for families `G` analytic on an invariant block `p`, `Q` analytic on
`p` with values in a block `q` and `Q^*` analytic on `q` with values in `p`, `Π_F` an idempotent
preserving `q`, and `Π_F Q G(t₀) Q^* Π_F` injective on `q ∩ ran Π_F`, the family `t ↦ H(t)` is
analytic on `q` with values in `p` (`AnalyticAtMapsTo.cdrazin`). -/
theorem _root_.AnalyticAtMapsTo.hdrazin {q : Submodule ℂ F} {PF : Module.End ℂ F}
    (hPF : ∀ y, PF (PF y) = PF y) (hPFq : ∀ y ∈ q, PF y ∈ q) {G : E → Module.End ℂ V}
    {Q : E → V →ₗ[ℂ] F} {Qs : E → F →ₗ[ℂ] V} (hG : AnalyticAtMapsTo 𝕜 G p p t₀)
    (hQ : AnalyticAtMapsTo 𝕜 Q p q t₀) (hQs : AnalyticAtMapsTo 𝕜 Qs q p t₀)
    (hinj : ∀ y ∈ q, PF y = y → PF (Q t₀ (G t₀ (Qs t₀ y))) = 0 → y = 0) :
    AnalyticAtMapsTo 𝕜 (fun t ↦ hdrazin PF (G t) (Q t) (Qs t)) q p t₀ :=
  hG.comp (hQs.comp (AnalyticAtMapsTo.cdrazin (T := fun t ↦ Q t ∘ₗ G t ∘ₗ Qs t) hPF hPFq
    (hQ.comp (hG.comp hQs)) hinj))

end CoreLean.CompressedInverse
