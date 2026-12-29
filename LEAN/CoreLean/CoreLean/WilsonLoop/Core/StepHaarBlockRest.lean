module

public import CoreLean.WilsonLoop.Core.ComponentHaarBlocks
public import CoreLean.WilsonLoop.Core.HaarBlockRest
public import CoreLean.WilsonLoop.GaugeGroup.LieSpaceOpNorm

/-!
# The rests of the blocks of a step on the support of the integrand

The block which a step builds for a component `X` of `Z_{n+1}` (`CoreTerm.stepHaarBlock`, Core,
`def:step-operation`; the product form read in the proof of `lem:step-term`) has for its rest the
rests of the blocks of the components `Y ⊆ X` of `Z_n`, a point for each bond of `V^{out}_n` which
meets `X`, and the outer variables `A'^{out}(b)` at the bonds which meet `X`, with the Lebesgue
measure.  So its rests lie in a set of finite measure on a set of fields of the new term if the
rests of the old blocks do on the fibres `φ` of these fields and the outer variables lie in a
bounded set (`CoreTerm.isRestFiniteOn_stepHaarBlock`).

For the new term of a step (`CoreTerm.newStepTerm`), both hold on the support of the integrand:

* the integrand at `(φ, V^{out}_n, W, A'^{out})` reads the old integrand at the fields of the
  fibre of `φ` only, so where it does not vanish the old integrand does not vanish at a field with
  the fields `φ` of the components
  (`StepIdentitySetting.exists_ne_zero_of_stepTermIntegrand_ne_zero`);
* it vanishes unless `A'^{out}` lies in `𝒜'_out`, where `g_n ‖A'^{out}(b)‖ < 1/64`
  (`StepIdentitySetting.mul_norm_val_lt_of_stepTermIntegrand_ne_zero`), a bounded set for
  `g_n > 0`.

## Main statements

* `CoreTerm.isRestFiniteOn_stepHaarBlock`, `CoreTerm.isRestFiniteOn_stepComponentHaarBlock`: the
  blocks of a step, for any integrand.
* `CoreTerm.isRestFiniteOn_newStepComponentHaarBlock`: the blocks of the new term of a step have
  rests of finite measure on the support of its integrand if the old blocks have them on the
  support of the old integrand, for `g_n > 0`.

## References

* Core, `def:step-operation`, `lem:step-term`, `prop:boundary-change`, `thm:r-operation`(v).
-/

@[expose] public section

open Finset MeasureTheory Function

open scoped ENNReal NNReal Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

namespace WilsonLoop

open GaugeGroup GaugeGroup.LieSpace

variable {N : ℕ} {C : CubeSystem} {G : GaugeGroup N} [CompactSpace G.carrier]

/-! ### The support of the integrand of a new term at a fibre -/

namespace HistoryTests.BoundaryChangeStep

variable {H : HistoryTests C G} {eM₁ R₂ n : ℕ} {ℓ : Label C n} {hk : n < C.k}
  {σ : ℓ.StepChoice hk} {S : H.BoundaryChangeStep eM₁ R₂ σ} {Λ : Finset (C.r (n + 1) hk).Idx}
  {Aout : σ.outerBonds Λ → LieSpace S.P.hG}

/-- **On `𝒜'_out` the outer variable lies in the balls `g ‖A'^{out}(b)‖ < 1/64`** (Core,
`prop:boundary-change`, the set `𝒜'`): its extension by zero lies in `𝒜'`. -/
theorem mul_norm_val_lt_of_mem_outerPreDomain (h : Aout ∈ S.outerPreDomain Λ)
    (b : σ.outerBonds Λ) : S.g * ‖val (Aout b)‖ < 1 / 64 := by
  simpa [(injective_bondInclusion _).extend_apply] using
    h.1 (bondInclusion (σ.outerBonds_subset_stepUnitBonds Λ) b)

end HistoryTests.BoundaryChangeStep

namespace HistoryTests.StepIdentitySetting

variable {H : HistoryTests C G} [NeZero N] {r : ℝ} {L : ℕ} {O : OldTestsConstants}
  {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput} {eMc n : ℕ}
  {ℓ : Label C n} {hk : n < C.k} {T : H.StepIdentitySetting O K hr hG eMc ℓ hk}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {Ω : ℓ.newRegions hk} {R : Finset (C.s (n + 1) hk).Idx} {t' : ℝ≥0∞}
  {Λ : Finset (C.r (n + 1) hk).Idx} {Φ : GField G (C.cellNum n) → E}
  {w : (ℓ.stepCoordinateSets T.hLR Ω).coarse → G.carrier} {Vout : ℓ.stepOutBonds Ω → G.carrier}
  {Aout : (Label.StepChoice.ofCascade Ω R Λ).outerBonds Λ → LieSpace H.cubeTest.hG}

/-- **Where the function under the operation of a new term does not vanish, so does the old
function at some field** (Core, `lem:step-term`): it is an integral of multiples of the values
of `Φ`. -/
theorem exists_ne_zero_of_stepTermIntegrand_ne_zero
    (h : T.stepTermIntegrand Ω R t' Λ Φ w Vout Aout ≠ 0) : ∃ V, Φ V ≠ 0 := by
  by_contra! hΦ
  refine h ?_
  simp [stepTermIntegrand, fluctFactor, stepFluctFactor,
    BoundaryChangeStep.regionInnerIntegral, hΦ]

/-- **Where the function under the operation of a new term does not vanish, the outer variable
lies in the balls `g_n ‖A'^{out}(b)‖ < 1/64`** (Core, `prop:boundary-change`, the set `𝒜'`):
off `𝒜'_out` the function vanishes (`stepTermIntegrand_of_notMem_outerPreDomain`). -/
theorem mul_norm_val_lt_of_stepTermIntegrand_ne_zero
    (h : T.stepTermIntegrand Ω R t' Λ Φ w Vout Aout ≠ 0) (b) :
    T.g * ‖val (Aout b)‖ < 1 / 64 :=
  BoundaryChangeStep.mul_norm_val_lt_of_mem_outerPreDomain
    (not_imp_comm.1 stepTermIntegrand_of_notMem_outerPreDomain h) b

end HistoryTests.StepIdentitySetting

/-! ### The rests of the blocks of a step -/

namespace CoreTerm

open DensityTerm.ComponentForm HistoryTests

variable [NeZero N] {n : ℕ} {t : CoreTerm C G n} {c : DensityConstants C G}
  {f : t.ComponentForm} {r : ℝ} {L : ℕ} {O : OldTestsConstants}
  {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput} {eMc : ℕ}
  {hk : n < C.k} {T : c.historyTests.StepIdentitySetting O K hr hG eMc t.label hk}
  {Ω : t.label.newRegions hk} {R : Finset (C.s (n + 1) hk).Idx}
  {Λ : Finset (C.r (n + 1) hk).Idx}
  (hΛ : (Label.StepChoice.ofCascade Ω R Λ).newΛ ⊆ Λ)
  (hT : T.HasReferenceFamilies) (F : t.stepTermField c f T Ω R Λ → ℂ) (hF : Measurable F)
  (w : t.stepTermField c f T Ω R Λ → NNReal) (hw : Measurable w)

/-- **The rests of the block which a step builds lie in a set of finite measure on a set `s` of
fields of the new term** (Core, `def:step-operation`; the product form read in the proof of
`lem:step-term`) if the rests of the blocks `b Y` of the components of `Z_n` do on the fields `φ_Y`
of the fields of `s`, and the outer variables `A'^{out}(b)` of the fields of `s` lie in a ball
`‖A'^{out}(b)‖ ≤ ρ`: the rest is the family of the rests of the blocks of the components `Y ⊆ X`,
of points, and of the outer variables at the bonds which meet `X`, with the Lebesgue measure. -/
theorem isRestFiniteOn_stepHaarBlock {κ : t.label.largeComponents → Type} [∀ Y, Fintype (κ Y)]
    {bond : ∀ Y, κ Y → C.toScales.Bond} (b : ∀ Y, f.HaarBlock Y (κ Y) (bond Y))
    (hb : ∀ Y k, (bond Y k).1 < n) {s : Set (t.stepTermField c f T Ω R Λ)}
    (hs : ∀ Y, (b Y).factor.IsRestFiniteOn ((fun y ↦ stepTermFibre y Y) '' s)) {ρ : ℝ}
    (hA : ∀ y ∈ s, ∀ u, ‖val (stepTermAout y u)‖ ≤ ρ)
    (X : (t.label.step (.ofCascade Ω R Λ) T.hLR).largeComponents) :
    (t.stepHaarBlock hΛ hT F hF w hw b hb X).IsRestFiniteOn s := by
  refine Measure.PiFactor.IsRestFiniteOn.mono (Measure.PiFactor.IsRestFiniteOn.pi
    (S := fun i ↦ (fun y ↦ (t.stepTermSplit c f T hΛ y).2 X i) '' s) fun i ↦ ?_) ?_
  · rcases i with ⟨Y | u | u, hi⟩
    · exact hs Y
    · exact Measure.PiFactor.isRestFiniteOn_unit _
    · have : IsEmpty (t.stepVarHaarIndex Ω R Λ κ (.inr (.inr u))) :=
        inferInstanceAs (IsEmpty PEmpty)
      refine Measure.PiFactor.isRestFiniteOn_empty_iff.2
        ((measure_mono ?_).trans_lt (volume_opClosedBall_lt_top ρ))
      rintro _ ⟨y, hy, rfl⟩
      exact hA y hy u
  · rintro _ ⟨y, hy, rfl⟩ i -
    exact ⟨y, hy, rfl⟩

/-- **The rests of the block of a component which a step builds lie in a set of finite measure**
under the hypotheses of `isRestFiniteOn_stepHaarBlock` (`stepComponentHaarBlock`). -/
theorem isRestFiniteOn_stepComponentHaarBlock
    (b : ∀ Y, f.HaarBlock Y (t.label.componentHaarBonds Y.1) fun k ↦ k.1)
    {s : Set (t.stepTermField c f T Ω R Λ)}
    (hs : ∀ Y, (b Y).factor.IsRestFiniteOn ((fun y ↦ stepTermFibre y Y) '' s)) {ρ : ℝ}
    (hA : ∀ y ∈ s, ∀ u, ‖val (stepTermAout y u)‖ ≤ ρ)
    (X : (t.label.step (.ofCascade Ω R Λ) T.hLR).largeComponents) :
    (t.stepComponentHaarBlock hΛ hT F hF w hw b X).IsRestFiniteOn s :=
  (t.isRestFiniteOn_stepHaarBlock hΛ hT F hF w hw b _ hs hA X).comap _ _ _

variable {hT} {t' : ℝ≥0∞} {y : t.stepTermField c f T Ω R Λ}

/-- **Where the integrand of the new term of a step does not vanish, the old integrand does not
vanish at a field with the same fields of the components** (Core, `lem:step-term`): the new
integrand reads the old one at the fields of the fibre of `φ` only
(`StepIdentitySetting.exists_ne_zero_of_stepTermIntegrand_ne_zero`). -/
theorem exists_integrand_ne_zero_of_integrand_newStepTerm_ne_zero
    (h : (t.newStepTerm c f T hT Ω R t' Λ).integrand y ≠ 0) :
    ∃ x, t.integrand x ≠ 0 ∧ (f.split x).2 = stepTermFibre y := by
  replace h := (integrand_newStepTerm (y := y)).symm.trans_ne h
  split_ifs at h
  · obtain ⟨V, hV⟩ := StepIdentitySetting.exists_ne_zero_of_stepTermIntegrand_ne_zero h
    rw [fibreReducedIntegrand] at hV
    exact ⟨_, (div_ne_zero_iff.1 (right_ne_zero_of_smul hV)).1, by rw [split_fibrePoint]⟩
  · exact absurd rfl h

/-- **Where the integrand of the new term of a step does not vanish, the outer variable lies in
the balls `g_n ‖A'^{out}(b)‖ < 1/64`** (Core, `prop:boundary-change`;
`StepIdentitySetting.mul_norm_val_lt_of_stepTermIntegrand_ne_zero`). -/
theorem mul_norm_val_lt_of_integrand_newStepTerm_ne_zero
    (h : (t.newStepTerm c f T hT Ω R t' Λ).integrand y ≠ 0) (u) :
    T.g * ‖val (stepTermAout y u)‖ < 1 / 64 := by
  replace h := (integrand_newStepTerm (y := y)).symm.trans_ne h
  split_ifs at h
  · exact StepIdentitySetting.mul_norm_val_lt_of_stepTermIntegrand_ne_zero h u
  · exact absurd rfl h

variable (hT t')

/-- **The rests of the blocks of the new term of a step lie in a set of finite measure on the
support of its integrand** (Core, `def:step-operation`, `thm:r-operation`(v)) if those of the
blocks `b` of the old term do on the support of the old integrand, for a positive coupling
`g_n`: on the support the fields of the components are those of a field of the support of the
old integrand (`exists_integrand_ne_zero_of_integrand_newStepTerm_ne_zero`), and the outer
variables lie in the balls `‖A'^{out}(b)‖ ≤ 1/(64 g_n)`
(`mul_norm_val_lt_of_integrand_newStepTerm_ne_zero`). -/
theorem isRestFiniteOn_newStepComponentHaarBlock (hg : 0 < T.g)
    (b : ∀ Y, f.HaarBlock Y (t.label.componentHaarBonds Y.1) fun k ↦ k.1)
    (hb : ∀ Y, (b Y).IsRestFiniteOn (support t.integrand))
    (X : (t.label.step (.ofCascade Ω R Λ) T.hLR).largeComponents) :
    (t.stepComponentHaarBlock hΛ hT _ _ _ _ b X :
      (t.newStepTermComponentForm c f T hΛ hT t').HaarBlock X
        ((t.label.step (.ofCascade Ω R Λ) T.hLR).componentHaarBonds X.1)
        fun k ↦ k.1).IsRestFiniteOn
        (support (t.newStepTerm c f T hT Ω R t' Λ).integrand) := by
  refine t.isRestFiniteOn_stepComponentHaarBlock hΛ hT _ _ _ _ b
    (fun Y ↦ Measure.PiFactor.IsRestFiniteOn.mono (hb Y) ?_) (ρ := 1 / 64 / T.g) (fun y hy u ↦ ?_) X
  · rintro _ ⟨y, hy, rfl⟩
    obtain ⟨x, hx, hxy⟩ := exists_integrand_ne_zero_of_integrand_newStepTerm_ne_zero hy
    exact ⟨x, hx, congrFun hxy Y⟩
  · exact (le_div_iff₀' hg).2 (mul_norm_val_lt_of_integrand_newStepTerm_ne_zero hy u).le

end CoreTerm

end WilsonLoop

end CoreLean
