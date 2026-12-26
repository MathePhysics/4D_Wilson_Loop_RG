module

public import CoreLean.WilsonLoop.Core.LocalBlockMap
public import CoreLean.WilsonLoop.Core.UnitAverageBridge
public import CoreLean.WilsonLoop.Core.UnitGaugeFixingMap
public import CoreLean.WilsonLoop.Core.UnitSecondOrderOne

/-!
# The operators of the unit lattice through local maps

The projection `C(V) = 1 - h L Q̃` of the variables of a step (Core `def:unit-average`(iii)) and the
gauge-fixing form `𝐆^{(2)}` (Core `eq:unit-gauge-fixing`) on the `𝔤`-valued forms, at a
configuration `V`, through the local maps of the unit lattice (`LocalBlockMap`): `C(V)` is the
identity minus the map `(L q_c)⁻¹ (L Q̃ B)(c)` put at the central bonds, and the operator of
`𝐆^{(2)}` is the sum over the points of a block of the Gram operators of the maps `B̃(y, x)` where
the transports preserve `𝔤`.  Near `V = 1` they do, and the first map does not depend on the radius
of the logarithms.

## Main statements

* `inner_compressForm1L2_unitProj`: the map `C(V)` in the pairings.
* `LocalBlockMap.starAverage_eq_of_avgLoopsLtAt`: the map does not depend on the radius.
* `inner_reFormL2Operator_unitGaugeForm`: the form `𝐆^{(2)}` in the pairings.
* `eventually_unitTransportsPreserveLie`: the transports preserve `𝔤` near `V = 1`.

## References

* Core (`BALABAN_CORE.tex`) `def:unit-average`(ii), (iii), `def:unit-form`(i),
  `eq:unit-gauge-fixing`.
-/

@[expose] public section

open Filter
open scoped Matrix.Norms.L2Operator RealInnerProductSpace Topology

noncomputable section

namespace CoreLean.WilsonLoop

open GaugeGroup RelativeAverage

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) {L m : ℕ} [NeZero (L * m)]
  {r r' : ℝ}

/-! ### The map `C` -/

/-- **The map `C(V)` in the pairings** (Core `def:unit-average`(iii)): the identity minus the local
map `(L q_c)⁻¹ (L Q̃ B)(c)` (`LocalBlockMap.starAverage`) put at the central bonds. -/
theorem inner_compressForm1L2_unitProj [NeZero m] (hr : 0 < r) (hr₁ : r ≤ 1) (hL : Odd L)
    (V : Config N (L * m)) (f X : LieSpace.L2 hG (Fin 4 × Site (L * m))) :
    ⟪LieSpace.compressForm1L2 hG ((unitProj r L V Finset.univ).toLinearMap.restrictScalars ℝ) f,
        X⟫ = ⟪f, X⟫ - ∑ c : Fin 4 × Site m,
      ⟪((LocalBlockMap.starAverage N hr hr₁ hL).bondMap hG V f).ofLp c,
        X.ofLp (unitCentralBond L c)⟫ := by
  have h : LieSpace.compressForm1L2 hG
      ((unitProj r L V Finset.univ).toLinearMap.restrictScalars ℝ) f = f -
        LieSpace.projForm1L2 hG (L * m) (unitH r L V Finset.univ
          ((L : ℂ) • unitQ r L V (LieSpace.valForm1L2 hG _ f))) :=
    (map_sub (LieSpace.projForm1L2 hG (L * m)) _ _).trans
      (congrArg (· - _) (LieSpace.projForm1L2_valForm1L2 f))
  rw [h, inner_sub_left, inner_projForm1L2_unitH]
  rfl

omit [NeZero N] in
/-- The map `q_c` does not depend on the radius of the logarithms where the loops of the bond lie in
both balls (`unitQc_apply_eq_Qpl`). -/
theorem unitQc_eq_of_avgLoopsLtAt (hL : Odd L) {V : Config N (L * m)} {c : Fin 4 × Site m}
    (hV : V.AvgLoopsLtAt r L c.1 c.2) (hV' : V.AvgLoopsLtAt r' L c.1 c.2) :
    unitQc r L V c = unitQc r' L V c := ContinuousLinearMap.ext fun Z ↦ by
  rw [unitQc_apply_eq_Qpl hL hV, unitQc_apply_eq_Qpl hL hV']

/-- **The map `(L q_c)⁻¹ (L Q̃ B)(c)` does not depend on the radius of the logarithms** where the
loops of the bond lie in both balls: there `Q̃` is upstream's `Q^{pl}` (`unitQ_apply_eq_Qpl`). -/
theorem LocalBlockMap.starAverage_eq_of_avgLoopsLtAt (hr : 0 < r) (hr₁ : r ≤ 1) (hr' : 0 < r')
    (hr₁' : r' ≤ 1) (hL : Odd L) {V : Config N (L * m)} {c : Fin 4 × Site m}
    (hV : V.AvgLoopsLtAt r L c.1 c.2) (hV' : V.AvgLoopsLtAt r' L c.1 c.2) :
    (starAverage N hr hr₁ hL).toFun V c = (starAverage N hr' hr₁' hL).toFun V c := by
  refine LinearMap.ext fun B ↦ ?_
  rw [starAverage_apply, starAverage_apply, unitQc_eq_of_avgLoopsLtAt hL hV hV']
  simp only [Pi.smul_apply, unitQ_apply_eq_Qpl hL hV, unitQ_apply_eq_Qpl hL hV']

/-! ### The gauge-fixing form -/

/-- **The gauge-fixing form in the pairings** (Core `eq:unit-gauge-fixing`), where the transports
preserve `𝔤`: the sum over the points of a block other than its centre of the products of the local
maps `B̃(y, x)` (`LocalBlockMap.transport`). -/
theorem inner_reFormL2Operator_unitGaugeForm [NeZero m] (hL : Odd L) {V : Config N (L * m)}
    (hV : UnitTransportsPreserveLie G L V Finset.univ)
    (f g : LieSpace.L2 hG (Fin 4 × Site (L * m))) :
    ⟪reFormL2Operator hG (unitGaugeForm L V Finset.univ) f, g⟫ = ∑ x : ↥(blockPtsNonCentre L),
      ⟪(LocalBlockMap.transport N hL (x : blockPts L)).bondMap hG V f,
        (LocalBlockMap.transport N hL (x : blockPts L)).bondMap hG V g⟫ := by
  have h (f : LieSpace.L2 hG (Fin 4 × Site (L * m))) (x : ↥(blockPtsNonCentre L)) (y : Site m)
      (μ : Fin 4) : ((LocalBlockMap.transport N hL (x : blockPts L)).bondMap hG V f).ofLp (μ, y) =
        if μ = 0 then (unitGaugeFixingMap hG L V Finset.univ f).ofLp
          (⟨y, Finset.mem_univ y⟩, x) else 0 := by
    rw [LocalBlockMap.bondMap_apply, LocalBlockMap.transport_apply,
      apply_ite (LieSpace.proj hG), map_zero]
    rfl
  rw [reFormL2Operator_unitGaugeForm hG hV, LinearMap.comp_apply, LinearMap.adjoint_inner_left,
    PiLp.inner_apply, Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [PiLp.inner_apply, Fintype.sum_prod_type]
  refine Eq.trans ?_ (Finset.sum_eq_single 0 (fun μ _ hμ ↦ ?_) (by simp)).symm
  · simp only [h, ite_true]
    exact Finset.sum_coe_sort Finset.univ fun y ↦
      ⟪(unitGaugeFixingMap hG L V Finset.univ f).ofLp (⟨y, Finset.mem_univ y⟩, x),
        (unitGaugeFixingMap hG L V Finset.univ g).ofLp (⟨y, Finset.mem_univ y⟩, x)⟫
  · simp only [h, hμ, ite_false, inner_zero_left, Finset.sum_const_zero]

/-- **The transports preserve `𝔤` near `V = 1`** (Core `def:unit-form`(i)): along a family of
configurations with values in `G` which are continuous at a point where the configuration is `1`
(`exists_unitTransportsPreserveLie`: the quotients of the paths of the blocks are near `1`). -/
theorem eventually_unitTransportsPreserveLie (hGc : IsClosed G.mats) {X : Type*}
    [TopologicalSpace X] {V : X → Config N (L * m)} {p₀ : X}
    (hV : ∀ σ w, ContinuousAt (fun p ↦ ((V p σ w : (Matrix (Fin N) (Fin N) ℂ)ˣ) :
      Matrix (Fin N) (Fin N) ℂ)) p₀) (h1 : V p₀ = 1)
    (hVG : ∀ᶠ p in 𝓝 p₀, LatticeKappa.IsGField G (V p)) (ys : Finset (Site m)) :
    ∀ᶠ p in 𝓝 p₀, UnitTransportsPreserveLie G L (V p) ys := by
  obtain ⟨r, hr, H⟩ := exists_unitTransportsPreserveLie hGc
  have hq (y : Site m) (x : blockPts L) (i) : ∀ᶠ p in 𝓝 p₀,
      ‖((quotG (V p) (scaleSite L y) (L / 2) x i : (Matrix (Fin N) (Fin N) ℂ)ˣ) :
        Matrix (Fin N) (Fin N) ℂ) - 1‖ < r := by
    have hh (γ) := Config.continuousAt_hol hV γ
    have hi (γ) : ContinuousAt (fun p ↦ ((((V p).hol γ)⁻¹ : (Matrix (Fin N) (Fin N) ℂ)ˣ) :
        Matrix (Fin N) (Fin N) ℂ)) p₀ := by
      simp only [← Ring.inverse_unit]
      exact ContinuousAt.comp (g := Ring.inverse)
        (NormedRing.inverse_continuousAt ((V p₀).hol γ)) (hh γ)
    refine (((hh _).mul (hi _)).sub continuousAt_const).norm.eventually_lt continuousAt_const ?_
    simpa [h1, Config.hol_one] using hr
  filter_upwards [hVG, (Finset.eventually_all ys).2 fun y _ ↦ eventually_all.2 fun x ↦
    eventually_all.2 fun i ↦ hq y x i] with p hp hpq
  exact H (V p) ys hp fun y hy x _ i ↦ hpq y hy x i

end CoreLean.WilsonLoop
