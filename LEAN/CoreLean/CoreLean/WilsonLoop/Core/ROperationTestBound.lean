module

public import CoreLean.WilsonLoop.Core.IntegrandTestBound
public import CoreLean.WilsonLoop.Core.RComponent

/-!
# The new test function is at least the tests of a fresh density — `lem:box-tests`

Core `lem:box-tests` (`Continuum Limit Drafts/BALABAN_CORE.tex`) says that the test function
`χ_n(Ω'_n)` of the new label of an operation consists of factors of `χ_n(Ω_n)`, of the tests of the
cubes of `𝗌_n` in `X \ W_{n-1}^{∼4}` which a term of a fresh density carries, and of
`χ_n(X^{∼-6})` for the components of the first class.  This file proves the quantitative form.  With
it the new terms of an operation on a term dominated by the tests of a fresh density
(`CoreTerm.freshTest`) are dominated by their test functions
(`DensityTerm.ComponentForm.ROperationData.isBigO_integrand_rCoreTerm`,
`Core/RIntegratedBound.lean`), which keeps "`Φ` is bounded" along the construction
(`def:density`(iv) at the next order).

## Main statements

* `HistoryTests.le_labelTest_rLabel` (`lem:box-tests`): the new test function is at least the
  product of `χ_n(Ω_n)`, of the tests of a fresh density outside it and of `χ_n(X^{∼-6})` for the
  components of the first class, the first two at a field which agrees with the new one off the
  boxes.

## References

* Core `def:r-operation`(ii), (iii), `eq:r-component`, `lem:box-tests`, `def:density`(iv).
-/

@[expose] public section

open Finset

noncomputable section

namespace CoreLean

namespace WilsonLoop

open CubeGrid

variable {N : ℕ}

namespace HistoryTests

variable {C : CubeSystem} {G : GaugeGroup N} [CompactSpace G.carrier]
  (H : HistoryTests C G) {n : ℕ} {ℓ : Label C n} {P : OperationParams} {ρ : ℓ.RChoice}

/-- **The test function of the new label is at least the product of the tests which a part of `𝐑`
on a term of a fresh density carries** (Core, `lem:box-tests`, quantitative form), for a choice
which treats small and old components, at a gauge field `V_n` of `T^{(n)}` and a field `V'_n` which
agrees with it off the bonds with an end in the boxes:
`χ_n(Ω_n)(V'_n) · χ_n(freshTestRegion)(V'_n) · ∏_{X ∈ 𝒳₁} χ_n(X^{∼-6})(V_n) ≤ χ_n(Ω'_n)(V_n)`.
Every cube of the new test function is a cube of `χ_n(Ω_n)`, a cube of `X \ W_{n-1}^{∼4}` for a
treated component `X` (a cube of `χ_n(Ω_n)` or of `Label.freshTestCubes`), or a cube of `X^{∼-6}`
for a component of the first class (`Label.inner_densityTestRegion_rLabel_subset`); the first two
kinds read the field off the boxes (`Label.RChoice.TreatsSmallOld.disjoint_cubeSupport_treatedBox`,
`Label.RChoice.TreatsSmallOld.disjoint_cubeSupport_treatedBox_of_mem_sdiff`), and all the tests take
their values in `[0, 1]` (`prod_regionTest_le_of_forall`).  The qualitative form is
`labelTest_rLabel_ne_zero`. -/
theorem le_labelTest_rLabel (hρ : ρ.TreatsSmallOld P) (hLR : 27 < C.L * C.R n)
    {V V' : GField G (C.cellNum n)}
    (hVV' : ∀ b ∉ C.bondsMeeting n ℓ.ord_le (ρ.treated.biUnion (ℓ.treatedBox P)),
      V b.1 b.2 = V' b.1 b.2) :
    H.labelTest ℓ V' * H.regionTest n ℓ.ord_le (ℓ.freshTestRegion P) V' *
      ∏ X ∈ ρ.first, ℓ.componentTest X H V ≤ H.labelTest (ℓ.rLabel ρ hLR) V := by
  have hV' : ∀ b ∉ C.bondsMeeting n ℓ.ord_le (ρ.treated.biUnion (ℓ.treatedBox P)),
      V' b.1 b.2 = V b.1 b.2 := fun b hb ↦ (hVV' b hb).symm
  -- The factors are indexed by `Bool ⊕ ρ.first`: `inl true` is the test region
  -- `densityTestRegion` of the old label and `inl false` the region `freshTestRegion P` of the
  -- fresh tests, both read at `V'`; `inr X` is the core of the component `X` of the first class,
  -- read at `V`.
  have key := H.prod_regionTest_le_of_forall (X := (ℓ.rLabel ρ hLR).densityTestRegion) (V := V)
    (s := (univ : Finset Bool).disjSum ρ.first)
    (X' := Sum.elim (fun b ↦ bif b then ℓ.densityTestRegion else ℓ.freshTestRegion P)
      ℓ.componentCore)
    (V' := Sum.elim (fun _ ↦ V') fun _ ↦ V) fun c hc ↦ by
      rcases mem_union.1 (Label.inner_densityTestRegion_rLabel_subset hρ hLR hc) with hc | hc
      · rcases mem_union.1 hc with hc | hc
        · exact ⟨.inl true, by simp, hc, Label.RChoice.eqOnBondsIn_cubeSupport hV'
            (hρ.disjoint_cubeSupport_treatedBox hc)⟩
        obtain ⟨X, hX, hcX⟩ := mem_biUnion.1 hc
        by_cases hcA : c ∈ (C.s n ℓ.ord_le).inner ℓ.densityTestRegion
        · exact ⟨.inl true, by simp, hcA, Label.RChoice.eqOnBondsIn_cubeSupport hV'
            (hρ.disjoint_cubeSupport_treatedBox hcA)⟩
        refine ⟨.inl false, by simp, ?_, Label.RChoice.eqOnBondsIn_cubeSupport hV'
          (hρ.disjoint_cubeSupport_treatedBox_of_mem_sdiff (hρ X hX) hcX)⟩
        simpa only [Sum.elim_inl, Bool.cond_false, Label.inner_freshTestRegion] using
          Label.mem_freshTestCubes.2
            ⟨⟨X, Label.mem_smallOldComponents.2 (hρ X hX), hcX⟩, hcA⟩
      · obtain ⟨X, hX, hcX⟩ := mem_biUnion.1 hc
        exact ⟨.inr X, by simp [hX], hcX, fun _ _ ↦ rfl⟩
  rwa [prod_disjSum, Fintype.prod_bool] at key

end HistoryTests

end WilsonLoop

end CoreLean
