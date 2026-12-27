module

public import CoreLean.WilsonLoop.Core.RegularDataFrontier
public import CoreLean.WilsonLoop.Core.TrivialStepContinuity

/-!
# The block fields off the frontier of `𝒲` at `Ω_{n+1} = 𝕋`

The step of a term without large fields (Core, `Continuum Limit Drafts/BALABAN_CORE.tex`,
`thm:step-identity`, `lem:step-term`) carries the continuity of the term on the region
`HistoryTests.StepIdentitySetting.fibreReach`: the block fields off the closure of the set `𝒲` of
the step, or in its interior with almost every fluctuation landing in a given region.  This file
reads the frontier of `𝒲` off the plaquettes.  The set `𝒲` is that of the fields `W` for which the
data of the step are regular (`HistoryTests.stepRegularSet`), and only the layer `n + 1` of these
data moves with `W`: the layers below `n + 1` are those of the label and the field `V^{out}_n`, and
the layers above have no plaquettes.  So the frontier of `𝒲` lies in the level sets
`|V(∂p) - 1| = ε'` of the plaquettes of the layer `n + 1`
(`frontier_setOf_isRegularData_subset`), and at `Ω_{n+1} = 𝕋` in those of the plaquettes of the
block field itself.  A block field with no plaquette at the level `ε'` lies in `fibreReach` once
the fibres of the fields of `𝒲` land in the region almost surely.

That the fibres meet such a level set in a null set is the open statement
`HistoryTests.StepIdentitySetting.ae_plaqDev_stepField_ne`.

## Main statements

* `HistoryTests.frontier_stepRegularSet_subset`: the frontier of `𝒲` lies in the level sets of the
  plaquettes of the layer `n + 1`.
* `HistoryTests.StepIdentitySetting.restrict_notMem_frontier_regularSet_univ`: at `Ω_{n+1} = 𝕋`, a
  block field with no plaquette at the level `ε'` is off the frontier of `𝒲`.
* `HistoryTests.StepIdentitySetting.mem_fibreReach_of_plaqDev_ne`: such a block field lies in
  `fibreReach` once the fibres of the fields of `𝒲` land in the region almost surely.
* `HistoryTests.StepIdentitySetting.ae_plaqDev_stepField_ne`: a level set of a plaquette
  of the field `V_n(A; W)` is a null set of fluctuations, for a connected group (`sorry`).

## References

* Core `thm:step-identity`, `lem:step-term`, `def:regular-data`, `thm:fluctuation-coordinates`;
  [WL] `sec:reference-gas`.
-/

@[expose] public section

open Finset MeasureTheory Filter Topology

noncomputable section

namespace CoreLean

namespace WilsonLoop

variable {N : ℕ} {C : CubeSystem} {G : GaugeGroup N} [CompactSpace G.carrier]

namespace HistoryTests

variable {H : HistoryTests C G} {n : ℕ} {ℓ : Label C n} {hk : n < C.k}
  {hLR : 27 < 8 * C.L * C.R (n + 1)} {Ω : ℓ.newRegions hk}

variable (H ℓ hLR Ω) in
/-- **The frontier of the set `𝒲` of a step lies in the level sets of the plaquettes of the new
layer** (Core, the proof of `thm:step-identity`, `def:regular-data`): a field `W` on `𝖼(Ω_{n+1})`
on the frontier of `𝒲` (`stepRegularSet`) has a plaquette of the data of the layer `n + 1`, with its
corners in the support `W_s`, whose deviation equals `ε' = 2 L² (1 + κ_s) ε̂` (`newDataConstant`).
The data on the plaquettes of the layer `n + 1` are continuous in `W`: they read `W` and the
averages of the fixed field `V^{out}_n`.  Those of the layers below do not depend on `W`, and the
layers above `n + 1` have no plaquettes (`Label.stepSeq_Ω_add_two`). -/
theorem frontier_stepRegularSet_subset (Ws : Finset (Site C.size)) (V : Data G C.toScales)
    (ε : ℝ) (Vo : GField G (C.cellNum n)) :
    frontier (H.stepRegularSet ℓ hLR Ω Ws V ε Vo) ⊆
      regularDataLevelSet H.cubeTest.hr (ℓ.stepSeq hLR Ω) Ws
        (fun w ↦ H.stepNewData ℓ hLR Ω V w Vo) {n + 1} (H.newDataConstant ε) := by
  refine frontier_setOf_isRegularData_subset ?_ ?_ _
  · rintro j rfl hj -
    refine continuous_pi fun μ ↦ continuous_pi fun y ↦ ?_
    simp only [dataPlaqField]
    split_ifs
    · exact (continuous_apply y).comp ((continuous_apply μ).comp
        ((continuous_apply (n + 1)).comp (continuous_stepNewData H ℓ hLR Ω V Vo)))
    · simp only [stepNewData, Data.withStep_self]
      exact continuous_const
  · rintro j hj hjk ⟨p, hp⟩ w w'
    rcases lt_or_gt_of_ne (show j ≠ n + 1 from hj) with hjn | hjn
    · funext μ y
      exact dataPlaqField_apply_congr (b := (μ, y)) hjk
        (fun i hi ↦ by simp only [stepNewData, Data.withStep_of_ne_succ (show i ≠ n + 1 by omega)])
        (by simp only [stepNewData, Data.withStep_of_ne_succ (show j ≠ n + 1 by omega)])
    · obtain ⟨x, -, hx⟩ := ((ℓ.stepSeq hLR Ω).mem_layerPlaquettes.1 hp).2.1
      exact absurd ((ℓ.stepSeq hLR Ω).Ω_anti hjn hx)
        (by rw [Label.stepSeq_Ω_add_two]; exact Finset.notMem_empty x)

end HistoryTests

namespace HistoryTests.StepIdentitySetting

variable [NeZero N] {H : HistoryTests C G} {r : ℝ} {L : ℕ} {O : OldTestsConstants}
  {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput} {eMc : ℕ} {n : ℕ}
  {ℓ : Label C n} {hk : n < C.k}

variable (T : H.StepIdentitySetting O K hr hG eMc ℓ hk)

/-- **`ε' > 0`** (Core, `lem:old-tests`: `ε̂ ≥ ε_n > 0`): the constant
`ε' = 2 L² (1 + κ_s) ε̂` of the regularity of the new data of a step is positive, given a region of
the step: the setting has the hypotheses of `lem:old-tests` at every choice of the step
(`oldTestsParams`), and the region gives one. -/
theorem newDataConstant_pos (Ω : ℓ.newRegions hk) : 0 < H.newDataConstant T.ε :=
  H.newDataConstant_pos (by linarith [T.hyp.numbers.κs_pos])
    ((T.oldTestsParams (.ofCascade Ω ∅ univ)).pos T.hyp.numbers)

/-- **At `Ω_{n+1} = 𝕋` a block field with no plaquette at the level `ε'` is off the frontier of
`𝒲`** (Core, the proof of `thm:step-identity`, `def:regular-data`): the plaquettes of the data of
the layer `n + 1` are those of the block field (`dataPlaqField_stepNewData_univ`), so that the
level sets of `frontier_stepRegularSet_subset` are those of the plaquettes of the block field. -/
theorem restrict_notMem_frontier_regularSet_univ {Ω : ℓ.newRegions hk}
    (hΩ : (Ω : Finset (C.r (n + 1) hk).Idx) = univ) {V : GField G (C.cellNum (n + 1))}
    (hV : ∀ p : Site (C.cellNum (n + 1)) × Fin 4 × Fin 4, p.2.1 < p.2.2 →
      (plaqDev V p : ℝ) ≠ H.newDataConstant T.ε)
    (Vout : ℓ.stepOutBonds Ω → G.carrier) :
    GField.restrict (ℓ.stepCoordinateSets T.hLR Ω).coarse V ∉ frontier (T.regularSet Ω Vout) := by
  intro h
  obtain ⟨j, hj, hjk, p, hp, -, heq⟩ := H.frontier_stepRegularSet_subset ℓ T.hLR Ω _ _ _ _ h
  obtain rfl : j = n + 1 := hj
  rw [dataPlaqField_stepNewData_univ hΩ] at heq
  exact hV p ((DomainSeq.mem_layerPlaquettes _).1 hp).1 heq

/-- **At `Ω_{n+1} = 𝕋` a block field with no plaquette at the level `ε'` lies in the region which
the fluctuations reach** (Core, `thm:step-identity`, `lem:step-term`; [WL] `sec:reference-gas`;
`fibreReach`), once the fibres of the fields of `𝒲` land in the region `U` for almost every
fluctuation: the block field is off the frontier of `𝒲`
(`restrict_notMem_frontier_regularSet_univ`), so either off its closure or in its interior. -/
theorem mem_fibreReach_of_plaqDev_ne {Ω : ℓ.newRegions hk}
    (hΩ : (Ω : Finset (C.r (n + 1) hk).Idx) = univ) {U : Set (GField G (C.cellNum n))}
    {V : GField G (C.cellNum (n + 1))}
    (hV : ∀ p : Site (C.cellNum (n + 1)) × Fin 4 × Fin 4, p.2.1 < p.2.2 →
      (plaqDev V p : ℝ) ≠ H.newDataConstant T.ε)
    (hU : ∀ (Vout : ℓ.stepOutBonds Ω → G.carrier), ∀ w ∈ T.regularSet Ω Vout,
      ∀ᵐ A ∂(volume.restrict (fluctDomain H.cubeTest.hG T.g (H.stepRadius O n))),
        H.stepField ℓ T.hLR Ω (T.W Ω).sites T.V T.g A w (T.outField Ω Vout) ∈ U) :
    V ∈ T.fibreReach Ω U := by
  refine (T.mem_fibreReach_univ_iff hΩ).2 fun Vout ↦ ?_
  by_cases hc : GField.restrict (ℓ.stepCoordinateSets T.hLR Ω).coarse V ∈
    closure (T.regularSet Ω Vout)
  · have hi : GField.restrict (ℓ.stepCoordinateSets T.hLR Ω).coarse V ∈
        interior (T.regularSet Ω Vout) := by
      by_contra hi
      exact T.restrict_notMem_frontier_regularSet_univ hΩ hV Vout ⟨hc, hi⟩
    exact .inr ⟨hi, hU Vout _ (interior_subset hi)⟩
  · exact .inl hc

/-- **A level set of a plaquette of the field `V_n(A; W)` is a null set of fluctuations** (Core,
`thm:step-identity`, `thm:fluctuation-coordinates`; [WL] `sec:reference-gas`): at
`Ω_{n+1} = 𝕋`, for every field `V^{out}_n`, every field `W` of `𝒲`, every positive plaquette `p` of
`T^{(n)}` and every level `c > 0`, almost every fluctuation `A` of the domain
`g_n ‖A‖_∞ ≤ (π/2) C₁₂ ε_n` has `|V_n(A; W)(∂p) - 1| ≠ c`.

`sorry`.  This is a requirement of the Lean form of the value at the trivial field, not a statement
of the sources: [WL] `sec:reference-gas` asserts that the trivial field lies "in the support of all
its test functions, so that the identities of Section `sec:inductive-class` hold there", and the
Lean carries the continuity of the term of the trivial term on the region of the block fields whose
fibres meet the frontiers of the sets `𝒲` of the earlier steps in null sets
(`ParameterConstants.TubeSetting.topReach`); this statement is what the source's assertion needs
there.

The group is asked to be connected, as in the source ([WL]: `G` compact, connected and simple).
For a finite group the Lie algebra is `0`, the fluctuations form a point and `V_n(A; W)` does not
depend on `A`, so that the statement would say that the plaquettes of the fixed field are flat; a
connected group with Lie algebra `0` is trivial, and there the statement holds.

The expected route is analytic.  At `Ω_{n+1} = 𝕋` every bond of `T^{(n)}` is a bond of the
coordinates (`stepField`, `fluctCoord`), where the field is `e^{i B'_W(g_n A)(b)} V^{ref}_W(b)` with
the reference field `V^{ref}_W` fixed and `B'_W(B̃) = C_W B̃ - h_W D̃_W(C_W B̃)`
(`linearisedField`, `unitLinearising`).  On the star bonds `B'_W(B̃)(b) = B̃(b) = g_n A(b)`; on
the central bonds it is not linear in `A`, since `D̃_W` is a fixed point (`unitD`).  `unitD` is the
unique fixed point in a ball where it exists and `0` elsewhere, so the field is real-analytic only
near the domain of the fluctuations: there `g_n ‖A‖ ≤ (π/2) C₁₂ ε_n ≤ a₈` and
`(2 + 4 L³ C_ul) a₈ ≤ a₇` keep the fixed point unique with a margin
(`existsUnique_unitFixedPoint`), and an analytic implicit function theorem makes it analytic in `A`.
Then `|V_n(A; W)(∂p) - 1|² = 2 - 2 Re tr V_n(A; W)(∂p)` (with the normalised trace of `hs`) is
real-analytic on a neighbourhood of the domain.  The domain is a product of balls, convex, with a
nonempty connected interior and a null frontier (`Convex.addHaar_frontier`), so the set where the
square equals `c²` is null as soon as the function is not constant on the interior (the zero set of
a real-analytic function on a connected open set which does not vanish identically is a null set).
It is not constant: every plaquette of `T^{(n)}` has at least two star bonds (two parallel bonds of
a plaquette are not both central, `L ≥ 3`), whose free coordinates `g_n A(b)` enter by left
multiplication, and the dependence of the central bonds on them through `h_W D̃_W` is contracting.
For a connected group with nonzero Lie algebra, `h ↦ Re tr (h M)` is not constant on `G`. -/
theorem ae_plaqDev_stepField_ne [ConnectedSpace G.carrier] {Ω : ℓ.newRegions hk}
    (hΩ : (Ω : Finset (C.r (n + 1) hk).Idx) = univ) (Vout : ℓ.stepOutBonds Ω → G.carrier)
    {w : (ℓ.stepCoordinateSets T.hLR Ω).coarse → G.carrier} (hw : w ∈ T.regularSet Ω Vout)
    {p : Site (C.cellNum n) × Fin 4 × Fin 4} (hp : p.2.1 < p.2.2) {c : ℝ} (hc : 0 < c) :
    ∀ᵐ A ∂(volume.restrict (fluctDomain H.cubeTest.hG T.g (H.stepRadius O n))),
      (plaqDev (H.stepField ℓ T.hLR Ω (T.W Ω).sites T.V T.g A w (T.outField Ω Vout)) p : ℝ) ≠
        c := by
  sorry

end HistoryTests.StepIdentitySetting

end WilsonLoop

end CoreLean
