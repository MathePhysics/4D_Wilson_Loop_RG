module

public import CoreLean.RetainedConstraintRemainderLocal
public import CoreLean.RetainedNestedDirichlet
public import CoreLean.WilsonLoop.Core.FixedPointPair

/-!
# The solution with a source for two nested Dirichlet domains

Let `Ω ⊆ Ω'` be two wide Dirichlet domains and let the operators of both exist at a pair `(U, J)`.
Then the operators `G̃` of the two domains agree, and for a constraint field which vanishes off the
bonds of the layers of `Ω` and a source `f` of `Ω` the functions `𝓗(μ; f)` of the two domains agree
(Core, `lem:nested-dirichlet`(ii), (iv)).  The third field of the chain is formed with the domain
`D ⊆ W`, and the identity of `lem:cut-source` with the support `W` of the label; this is the
passage from the one to the other.

`retained_nested_dirichlet` states this for linearising maps with all the bounds of
`prop:linearising`.  Here the linearising maps are given by `IsFixedPointPair`, that is on a ball
which contains the sums of two forms of the ball of the fixed point.

## Main statements

* `CoreLean.RetainedVariational.retainedSecondProjectedGreen_eq_of_subset`: `G̃' = G̃`.
* `CoreLean.RetainedVariational.IsFixedPointPair.solution_eq_of_subset`: the functions `𝓗(μ; f)`
  agree.

## References

* Core, `lem:nested-dirichlet`, `def:operator-triple`, `def:chain-fields`, `lem:cut-source`.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.RetainedVariational

open Lattices SeqDom SequenceIndex SequenceAverages SequenceOperators BlockFormDirichlet WalkLocal
  PairConcrete SFBounds

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {hG : G.LieInput} {S : SeqDom}
  {Ω Ω' : Set (Tor (ellT S.L S.mT))} {U : Config N (SequenceAverages.N0 S)}
  {J : Form1 N (SequenceAverages.N0 S)}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "logM" => fun W : Matˣ ↦ LogM (W : Mat)
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Rows[" Ω "]" => (retainedLayerBonds S Ω → Mat)
local notation "Lie" => lieForms (n := SequenceAverages.N0 S) hG

/-- **The operators `G̃` of two nested domains agree** (Core, `lem:nested-dirichlet`(ii)). -/
theorem retainedSecondProjectedGreen_eq_of_subset (hΩ : Ω ⊆ Ω') (hWide : S.IsWide Ω)
    (hRM : 2 * S.L ≤ S.R * S.L ^ S.mM) (hPair : RetainedNestedDirichletPairData hG Ω U J)
    (hPair' : RetainedNestedDirichletPairData hG Ω' U J) :
    retainedSecondProjectedGreen hG Ω' U J = retainedSecondProjectedGreen hG Ω U J := by
  refine LinearMap.ext fun f ↦ ?_
  have hcut : piF1 hG (S.ef ⁻¹' Ω) (retainedDirichletBondCut Ω f) = piF1 hG (S.ef ⁻¹' Ω) f := by
    funext i x
    change (bondsOf (S.ef ⁻¹' Ω) i).indicator
        (fun y ↦ piProj hG ((bondsOf (S.ef ⁻¹' Ω) i).indicator (f i) y)) x =
      (bondsOf (S.ef ⁻¹' Ω) i).indicator (fun y ↦ piProj hG (f i y)) x
    by_cases hx : x ∈ bondsOf (S.ef ⁻¹' Ω) i
    · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, Set.indicator_of_mem hx]
    · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx]
  have hops : RetainedNestedDirichletOperatorsAt hG Ω Ω' U J :=
    retained_nested_dirichlet_operators hG hΩ hWide hRM U J hPair hPair'
  rw [hops.2.2.1 f, ← retained_nested_projected_green_compress hG Ω U J (retainedDirichletBondCut Ω f),
    hcut, retained_nested_projected_green_compress hG Ω U J f]

/-- The linearising maps of two nested domains agree, and so do the potentials formed with them
(Core, `lem:nested-dirichlet`(iii)). -/
private theorem linearisingAt_of_isLinearisingOn (hΩ : Ω ⊆ Ω') (hWide : S.IsWide Ω)
    (hWide' : S.IsWide Ω') (hRM : 2 * S.L ≤ S.R * S.L ^ S.mM)
    (hOps : RetainedNestedDirichletOperatorsAt hG Ω Ω' U J) {r r' : ℝ} (hr : 0 < r)
    (hr' : 0 < r') {C : Forms → Rows[Ω]} {C' : Forms → Rows[Ω']}
    (hC : IsLinearisingOn hG Ω U J r C) (hC' : IsLinearisingOn hG Ω' U J r' C') :
    RetainedNestedDirichletLinearisingAt hG Ω Ω' U J (min r r') C C' := by
  have hLift (μ : LBond S → Mat) (hμ : RetainedDirichletLayerSupport Ω μ) :
      dirichletHpi hG Ω' U J μ = dirichletHpi hG Ω U J μ := (hOps.1 μ hμ).1
  -- two rows with the same extension have the same lift
  have hCompare (u : Rows[Ω]) (u' : Rows[Ω']) (he : extendLayerData S u' = extendLayerData S u) :
      retainedLinearisingHpi hG Ω' U J u' = retainedLinearisingHpi hG Ω U J u := by
    simp only [retainedLinearisingHpi, LinearMap.comp_apply, retainedLayerExtendL_eq]
    rw [he]
    exact hLift _ fun c hc ↦ extendLayerData_zero S _ hc
  -- the remainder vanishes at the bonds of `Ω'` which are not bonds of `Ω`
  have hzero (c : retainedLayerBonds S Ω') (hc : c.val ∉ retainedLayerBonds S Ω) (A : Forms) :
      retainedConstraintRemainder Ω' U A c = 0 := by
    have hj : c.val.scale = 0 := Nat.eq_zero_of_not_pos fun h ↦
      hc (retained_of_scale_pos S Ω hRM (retained_nested_wide_margin Ω hWide) c.val h)
    change (c.val.ac : ℂ)⁻¹ • RemainderLink.Cseq S (fun _ ↦ True) logM U c.val A = 0
    rw [constraintRemainder_row_zero_scale U c.val A hj, smul_zero]
  -- the linearising maps
  have hData (A : Forms) (hA : landauValueNorm (fun _ ↦ 1) (-1) A ≤ min r r') :
      extendLayerData S (C' A) = extendLayerData S (C A) := by
    obtain ⟨hAr, hAr'⟩ := le_min_iff.1 hA
    rcases le_total r' r with hrr | hrr
    · obtain ⟨hNorm, hFix⟩ := hC'.solves A hAr'
      let ν : Rows[Ω] := fun c ↦ C' A ⟨c.val, retained_nested_layer_subset hΩ c.property⟩
      have hExt : extendLayerData S (C' A) = extendLayerData S ν := by
        funext c
        by_cases hc : c ∈ retainedLayerBonds S Ω
        · have hc' := retained_nested_layer_subset hΩ hc
          simp only [extendLayerData, dite_eq_left hc, dite_eq_left hc', ν]
        · rw [extendLayerData_zero S _ hc]
          by_cases hc' : c ∈ retainedLayerBonds S Ω'
          · simp only [extendLayerData, dite_eq_left hc']
            exact (congrFun hFix ⟨c, hc'⟩).trans (hzero ⟨c, hc'⟩ hc _)
          · exact extendLayerData_zero S _ hc'
      have hν : ν = C A := by
        refine hC.unique A hAr ν ((retainedLinearisingLayerNorm_le Ω _ ν hr.le).2 fun c ↦
          ((retainedLinearisingLayerNorm_le Ω' _ (C' A) hr'.le).1 hNorm
            ⟨c.val, retained_nested_layer_subset hΩ c.property⟩).trans hrr) (funext fun c ↦ ?_)
        have he := congrFun hFix ⟨c.val, retained_nested_layer_subset hΩ c.property⟩
        rw [hCompare ν (C' A) hExt] at he
        exact he
      exact hExt.trans (congrArg (extendLayerData S) hν)
    · obtain ⟨hNorm, hFix⟩ := hC.solves A hAr
      let ν : Rows[Ω'] := fun c ↦ extendLayerData S (C A) c.val
      have hνin (c : retainedLayerBonds S Ω') (hc : c.val ∈ retainedLayerBonds S Ω) :
          ν c = C A ⟨c.val, hc⟩ := by
        simp only [ν, extendLayerData, dite_eq_left hc]
      have hνout (c : retainedLayerBonds S Ω') (hc : c.val ∉ retainedLayerBonds S Ω) : ν c = 0 :=
        extendLayerData_zero S _ hc
      have hExt : extendLayerData S ν = extendLayerData S (C A) := by
        funext c
        by_cases hc' : c ∈ retainedLayerBonds S Ω'
        · simp only [extendLayerData, dite_eq_left hc', ν]
        · rw [extendLayerData_zero S _ hc',
            extendLayerData_zero S _ fun hc ↦ hc' (retained_nested_layer_subset hΩ hc)]
      have hν : ν = C' A := by
        refine hC'.unique A hAr' ν ((retainedLinearisingLayerNorm_le Ω' _ ν hr'.le).2 fun c ↦ ?_)
          (funext fun c ↦ ?_)
        · by_cases hc : c.val ∈ retainedLayerBonds S Ω
          · rw [hνin c hc]
            exact ((retainedLinearisingLayerNorm_le Ω _ (C A) hr.le).1 hNorm ⟨c.val, hc⟩).trans hrr
          · rw [hνout c hc, norm_zero, mul_zero]
            exact hr'.le
        · rw [hCompare (C A) ν hExt]
          by_cases hc : c.val ∈ retainedLayerBonds S Ω
          · rw [hνin c hc]
            exact congrFun hFix ⟨c.val, hc⟩
          · rw [hνout c hc, hzero c hc]
      exact (congrArg (extendLayerData S) hν).symm.trans hExt
  -- the transforms and the potentials
  have hValues (A : Forms) (hA : landauValueNorm (fun _ ↦ 1) (-1) A ≤ min r r') :
      retainedNestedDirichletTransform hG Ω' U J C' A = retainedNestedDirichletTransform hG Ω U J C A ∧
        retainedPotential hG Ω' U J C' A = retainedPotential hG Ω U J C A := by
    have hLin : retainedLinearisingHpi hG Ω' U J (C' A) = retainedLinearisingHpi hG Ω U J (C A) :=
      hCompare (C A) (C' A) (hData A hA)
    have hq {Ω₁ : Set (Tor (ellT S.L S.mT))} (h₁ : S.IsWide Ω₁) :
        extendLayerData S (retainedConstraintQuadratic Ω₁ U A A) =
          C2 S (fun _ ↦ True) logM U A A := by
      funext c
      by_cases hc : c ∈ retainedLayerBonds S Ω₁
      · simp only [extendLayerData, dite_eq_left hc, retainedConstraintQuadratic]
      · rw [extendLayerData_zero S _ hc]
        exact (retained_nested_quadratic_layer_support Ω₁ h₁ hRM U A A c hc).symm
    have hQuad : retainedLinearisingHpi hG Ω' U J (retainedConstraintQuadratic Ω' U A A) =
        retainedLinearisingHpi hG Ω U J (retainedConstraintQuadratic Ω U A A) :=
      hCompare _ _ ((hq hWide').trans (hq hWide).symm)
    have hThird : retainedLinearisingHpi hG Ω' U J (C' A - retainedConstraintQuadratic Ω' U A A) =
        retainedLinearisingHpi hG Ω U J (C A - retainedConstraintQuadratic Ω U A A) := by
      rw [map_sub, map_sub, hLin, hQuad]
    constructor
    · unfold retainedNestedDirichletTransform
      rw [hLin]
    · unfold retainedPotential Vpot
      dsimp only
      rw [hLin, hThird]
  intro A hA hsmall
  refine ⟨hData A hsmall, hData A hsmall ▸ fun c hc ↦ extendLayerData_zero S _ hc, (hValues A hsmall).1, (hValues A hsmall).2, ?_⟩
  -- the gradients
  have hLie : A ∈ Lie := hA ▸ QLieC.piF1_mem hG (S.ef ⁻¹' Ω) A
  let a : Lie := ⟨A, hLie⟩
  have hProj : retainedLieProjection hG A = a := retainedLieProjection_self hG a
  have hgrad : retainedPotentialGradient hG (fun x ↦ retainedPotential hG Ω' U J C' x.val) a =
      retainedPotentialGradient hG (fun x ↦ retainedPotential hG Ω U J C x.val) a := by
    let s : Set Lie := {x : Lie | landauValueNorm (fun _ ↦ 1) (-1) x.val ≤ min r r'}
    have hf : AnalyticAt ℂ (fun x : Lie ↦ retainedPotential hG Ω U J C x.val) a :=
      retainedPotential_Vpot_analytic hG Ω U J (retainedLinearisingHpi hG Ω U J) C
        (hessLin (aC S) hG (aC_ne S) U)
        ((hC.analytic a.val (hsmall.trans (min_le_left r r'))).comp ((lieForms hG).subtypeL.analyticAt a))
    have hf' : AnalyticAt ℂ (fun x : Lie ↦ retainedPotential hG Ω' U J C' x.val) a :=
      retainedPotential_Vpot_analytic hG Ω' U J (retainedLinearisingHpi hG Ω' U J) C'
        (hessLin (aC S) hG (aC_ne S) U)
        ((hC'.analytic a.val (hsmall.trans (min_le_right r r'))).comp ((lieForms hG).subtypeL.analyticAt a))
    have he : Set.EqOn (fun x : Lie ↦ retainedPotential hG Ω U J C x.val)
        (fun x : Lie ↦ retainedPotential hG Ω' U J C' x.val) s := fun x hx ↦ (hValues x.val hx).2.symm
    have hDeriv : fderiv ℂ (fun x : Lie ↦ retainedPotential hG Ω' U J C' x.val) a =
        fderiv ℂ (fun x : Lie ↦ retainedPotential hG Ω U J C x.val) a :=
      (retained_linearising_ball_unique_diff (lieForms hG) (lt_min hr hr')).eq (show a ∈ s from hsmall)
        (hf'.differentiableAt.hasFDerivAt.hasFDerivWithinAt.congr' he hsmall)
        hf.differentiableAt.hasFDerivAt.hasFDerivWithinAt
    rw [← retainedPotentialGradientL_apply, ← retainedPotentialGradientL_apply, hDeriv]
  unfold retainedNestedDirichletGradient
  rw [hProj, hgrad]
  funext i x
  change (bondsOf (S.ef ⁻¹' Ω) i).indicator
      ((bondsOf (S.ef ⁻¹' Ω') i).indicator (fun y ↦ piProj hG (retainedPotentialGradient hG
        (fun x ↦ retainedPotential hG Ω U J C x.val) a i y))) x =
    (bondsOf (S.ef ⁻¹' Ω) i).indicator (fun y ↦ piProj hG (retainedPotentialGradient hG
        (fun x ↦ retainedPotential hG Ω U J C x.val) a i y)) x
  by_cases hx : x ∈ bondsOf (S.ef ⁻¹' Ω) i
  · have h : x ∈ bondsOf (S.ef ⁻¹' Ω') i := ⟨hΩ hx.1, hΩ hx.2⟩
    rw [Set.indicator_of_mem hx, Set.indicator_of_mem h, Set.indicator_of_mem hx]
  · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx]

/-- **The functions `𝓗(μ; f)` of two nested domains agree** (Core, `lem:nested-dirichlet`(iv)), for
a constraint field `μ` which vanishes off the bonds of the layers of the smaller domain `Ω`, a source
`f` of `Ω`, `‖H₀μ‖_{∞,*} ≤ a`, and `‖f‖_{∞,*} ≤ a / 4`. -/
theorem IsFixedPointPair.solution_eq_of_subset (hΩ : Ω ⊆ Ω') (hWide : S.IsWide Ω)
    (hWide' : S.IsWide Ω') (hRM : 2 * S.L ≤ S.R * S.L ^ S.mM)
    (hPair : RetainedNestedDirichletPairData hG Ω U J)
    (hPair' : RetainedNestedDirichletPairData hG Ω' U J) {a : ℝ} (ha : 0 < a)
    {C : Forms → Rows[Ω]} {C' : Forms → Rows[Ω']} {F F' : Forms → Forms → Forms}
    (h : IsFixedPointPair hG Ω U J a C F) (h' : IsFixedPointPair hG Ω' U J a C' F')
    {μ : LBond S → Mat} (hμ : RetainedDirichletLayerSupport Ω μ) {f : Forms}
    (hf : piF1 hG (S.ef ⁻¹' Ω) f = f)
    (hμa : landauFieldNorm U (fun _ ↦ 1) (dirichletH0 hG Ω U μ) ≤ a)
    (hfa : landauFieldNorm U (fun _ ↦ 1) f ≤ a / 4) :
    retainedNestedDirichletSolution hG Ω' U J C' F' μ f =
      retainedNestedDirichletSolution hG Ω U J C F μ f := by
  obtain ⟨⟨r, hr, hC⟩, hF⟩ := h
  obtain ⟨⟨r', hr', hC'⟩, hF'⟩ := h'
  have hops : RetainedNestedDirichletOperatorsAt hG Ω Ω' U J :=
    retained_nested_dirichlet_operators hG hΩ hWide hRM U J hPair hPair'
  have hquad : dirichletDelta2 hG Ω U J = dirichletDelta2 hG Ω' U J :=
    retained_nested_second_precision hG hWide hRM U J fun μ hμ ↦ (hops.1 μ hμ).1
  have hlin : RetainedNestedDirichletLinearisingAt hG Ω Ω' U J (min r r') C C' :=
    linearisingAt_of_isLinearisingOn hΩ hWide hWide' hRM hops (by linarith) (by linarith) hC hC'
  exact (retained_nested_dirichlet_solutions hG hΩ U J (le_min hr.le hr'.le) C C' F F' hops hquad hlin
    hF hF').2.1 μ f hμ hf hμa hfa

end CoreLean.RetainedVariational

end
