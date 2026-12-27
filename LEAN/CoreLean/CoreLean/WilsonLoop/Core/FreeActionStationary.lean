module

public import CoreLean.WilsonLoop.Core.BoxPairReal
public import CoreLean.WilsonLoop.Core.BoxWeightLocality
public import CoreLean.WilsonLoop.Core.ExpFieldCritical
public import CoreLean.WilsonLoop.Core.FieldAverageCurve
public import CoreLean.WilsonLoop.GaugeGroup.LieSpaceOpNorm

/-!
# The action is stationary along the curves with fixed averages off the box

Let `V` be a critical point of the least action `V ↦ A_Z(U_{n,Z}(V))` of `prop:free-data` in the
Core (`Continuum Limit Drafts/BALABAN_CORE.tex`) for the variations on the bonds with an end in the
box `Λ`, and `F(t)` a curve of gauge fields through its minimiser `U_{n,Z}(V)` whose averages on
the bonds of the layers with no end in `Λ` do not depend on `t`.  Then the action `A_Z(F(t))` has
the derivative `0` at `t = 0`: `F(t)` has the data of its averages `V(t)` of the order `n`, so that
`A_Z(F(t)) - A_Z(U_{n,Z}(V(t))) ≥ 0`, with equality at `t = 0`, and the second term is stationary
along `V(t)` as `V` is critical.  This is the argument of Claim A in the proof of
`prop:wilson-terms`, for any such curve; for `F(t) = e^{ia₀tδA}U_{n,Z}(V)` to the first order it is
`prop:box-background`(iii).

## Main definitions

* `CoreLean.WilsonLoop.CubeTestParams.IsFreeActionDifferentiableAt`: the least action has a
  derivative at `V`, in the exponential chart.

## Main statements

* `CoreLean.WilsonLoop.SupportField.tendsto_restrict_of_isBigO`: a curve of gauge fields which moves
  the bonds of a support by `O(t)` tends there to its value at `0`.

In the namespace `CoreLean.WilsonLoop.CubeTestParams.IsFreeActionDifferentiableAt`:

* `hasDerivAt_freeAction_of_isCriticalOn`: the least action is stationary at a critical point along
  every curve which moves the field on the bonds of the variations only, by `O(t)`.
* `hasDerivAt_action_eq_zero`: the action is stationary at `U_{n,Z}(V)` along the curves with fixed
  averages off the box, whose averages in the box move by `O(t)`.

And at the regions of `prop:free-data`:

* `CoreLean.WilsonLoop.CubeTestParams.exists_hasDerivAt_action_eq_zero`: the same for every curve
  which moves the bonds of `Z` by `O(t)`, at the regions of `prop:free-data`.

## References

* Core, `prop:wilson-terms` (step (5b), Claim A), `prop:box-background`(iii), `prop:free-data`,
  `thm:minimiser`(i).
-/

@[expose] public section

open Finset Filter Asymptotics

open scoped Topology Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open GaugeGroup GaugeGroup.LieSpace RetainedVariational SupportField

variable {N : ℕ} {G : GaugeGroup N} [CompactSpace G.carrier] {C : CubeSystem}
  {P : CubeTestParams C G} {𝔱 : TransportRule G C.toScales} {n : ℕ} {hn : n ≤ C.k}
  {Z Λ : Finset (Site C.size)} {V : GField G (C.cellNum n)}
  {T : Finset (Fin 4 × Site (C.cellNum n))}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

omit [CompactSpace G.carrier] in
/-- **A curve of gauge fields which moves the bonds of `W` by `O(t)` is continuous there** at
`t = 0` (Core, the proof of `prop:wilson-terms`, Claim A). -/
theorem SupportField.tendsto_restrict_of_isBigO {m : ℕ} [NeZero m] {W : Finset (Site m)}
    {F : ℝ → GField G m}
    (hF : ∀ b ∈ bondsIn W, (fun t ↦ ((F t b.1 b.2 * (F 0 b.1 b.2)⁻¹ : G.carrier) : GLN) -
      (1 : Mat)) =O[𝓝 0] fun t ↦ t) :
    Tendsto (fun t ↦ restrict W (F t)) (𝓝 0) (𝓝 (restrict W (F 0))) := by
  refine tendsto_pi_nhds.2 fun b ↦ tendsto_subtype_rng.2
    (Matrix.isEmbedding_units_val.tendsto_nhds_iff.2 ?_)
  have := (((hF b.1 b.2).trans_tendsto tendsto_id).add_const (1 : Mat)).mul_const
    ((F 0 b.1.1 b.1.2 : GLN) : Mat)
  refine (this.congr fun t ↦ ?_).trans_eq ?_
  · simp only [Subgroup.coe_mul, Subgroup.coe_inv, Units.val_mul, sub_add_cancel,
      Units.inv_mul_cancel_right]
    rfl
  · rw [zero_add, one_mul]
    rfl

namespace CubeTestParams

variable (P 𝔱 n hn Z V) in
/-- **The least action has a derivative at `V`** (Core, `prop:free-data`(i), from
`thm:background-field`(ii), (iii)): in the exponential chart `B ↦ e^{iB}V`, `B` with values in
`𝔤`, the minimiser `U_{n,Z}(e^{iB}V)` is defined near `B = 0`, and `B ↦ A_Z(U_{n,Z}(e^{iB}V))` is
differentiable at `0`.  This is weaker than `IsFreeDataAction`, and holds at every base of the
background field (`CubeSystem.IsFreeDataRegion.isFreeActionDifferentiableAt`). -/
structure IsFreeActionDifferentiableAt : Prop where
  /-- The minimiser is defined near `V`. -/
  eventually_isFreeDefined : ∀ᶠ B : Fin 4 × Site (C.cellNum n) → LieSpace P.hG in 𝓝 0,
    P.IsFreeDefined 𝔱 n hn Z (expField P.hG V B)
  /-- The least action is differentiable in the exponential chart. -/
  differentiableAt : DifferentiableAt ℝ (fun B : Fin 4 × Site (C.cellNum n) → LieSpace P.hG ↦
    P.freeAction 𝔱 n hn Z (expField P.hG V B)) 0

namespace IsFreeActionDifferentiableAt

/-- The minimiser is defined at `V`. -/
theorem isFreeDefined (h : P.IsFreeActionDifferentiableAt 𝔱 n hn Z V) :
    P.IsFreeDefined 𝔱 n hn Z V := by
  simpa only [expField_zero] using h.eventually_isFreeDefined.self_of_nhds

/-- **The least action is stationary at a critical point along a curve** (Core, `prop:free-data`(i),
the proof of `prop:wilson-terms`, Claim A): if `V` is critical for the variations on the bonds `T`,
and `V(t)` is `V` off `T` and `V(t)V⁻¹ - 1 = O(t)` on `T`, then `U_{n,Z}(V(t))` is defined for small
`t` and `t ↦ A_Z(U_{n,Z}(V(t)))` has the derivative `0` at `0`. -/
theorem hasDerivAt_freeAction_of_isCriticalOn (h : P.IsFreeActionDifferentiableAt 𝔱 n hn Z V)
    (hV : GField.IsCriticalOn T (P.freeAction 𝔱 n hn Z) V) {F : ℝ → GField G (C.cellNum n)}
    (hoff : ∀ t, ∀ b ∉ T, F t b.1 b.2 = V b.1 b.2)
    (hF : ∀ b ∈ T, (fun t ↦ ((F t b.1 b.2 * (V b.1 b.2)⁻¹ : G.carrier) : GLN) - (1 : Mat))
      =O[𝓝 0] fun t ↦ t) :
    (∀ᶠ t in 𝓝 0, P.IsFreeDefined 𝔱 n hn Z (F t)) ∧
      HasDerivAt (fun t ↦ P.freeAction 𝔱 n hn Z (F t)) 0 0 := by
  have hF' (b : Fin 4 × Site (C.cellNum n)) :
      (fun t ↦ ((F t b.1 b.2 * (V b.1 b.2)⁻¹ : G.carrier) : GLN) - (1 : Mat)) =O[𝓝 0]
        fun t ↦ t := by
    by_cases hb : b ∈ T
    · exact hF b hb
    · simp only [hoff _ b hb, mul_inv_cancel, OneMemClass.coe_one, Units.val_one, sub_self]
      exact isBigO_zero _ _
  have hto (b : Fin 4 × Site (C.cellNum n)) : ∀ᶠ t in 𝓝 0,
      ‖((F t b.1 b.2 * (V b.1 b.2)⁻¹ : G.carrier) : GLN) - (1 : Mat)‖ ≤ P.r :=
    ((hF' b).trans_tendsto tendsto_id).norm.eventually_le_const (by simpa using P.hr.pos)
  -- the exponent `B(t)` of `V(t)`
  have hB : (fun t ↦ logField P.hG V (F t)) =O[𝓝 0] fun t ↦ t := isBigO_pi.2 fun b ↦ by
    refine IsBigO.trans (IsBigO.of_bound (Real.pi / 2) ?_) (hF' b)
    filter_upwards [hto b] with t ht
    exact (norm_le_norm_val _).trans (norm_val_logChart_le P.hG P.hr ht)
  have hB₀ : Tendsto (fun t ↦ logField P.hG V (F t)) (𝓝 0) (𝓝 0) := hB.trans_tendsto tendsto_id
  have hexp : ∀ᶠ t in 𝓝 0, expField P.hG V (logField P.hG V (F t)) = F t := by
    filter_upwards [eventually_all.2 hto] with t ht
    exact expField_logField P.hG P.hr fun μ x ↦ ht (μ, x)
  refine ⟨?_, ?_⟩
  · filter_upwards [hB₀.eventually h.eventually_isFreeDefined, hexp] with t ht he
    rwa [he] at ht
  -- the derivative vanishes on the fields on `T`
  have hd := h.differentiableAt.hasFDerivAt
  set f' := fderiv ℝ (fun B : Fin 4 × Site (C.cellNum n) → LieSpace P.hG ↦
    P.freeAction 𝔱 n hn Z (expField P.hG V B)) 0
  have hcrit t : f' (logField P.hG V (F t)) = 0 := by
    have h₁ := (GField.isCriticalOn_iff_expField P.hG).1 hV (logField P.hG V (F t)) fun b hb ↦ by
      rw [logField_apply, hoff t b hb, mul_inv_cancel, logChart_one]
    have h₂ : HasDerivAt (fun s : ℝ ↦ s • logField P.hG V (F t)) (logField P.hG V (F t)) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const (logField P.hG V (F t))
    have h₃ : HasFDerivAt (fun B : Fin 4 × Site (C.cellNum n) → LieSpace P.hG ↦
        P.freeAction 𝔱 n hn Z (expField P.hG V B)) f' ((0 : ℝ) • logField P.hG V (F t)) := by
      rwa [zero_smul]
    have h₄ := h₃.comp_hasDerivAt (0 : ℝ) h₂
    exact h₄.unique h₁
  have hF₀ : F 0 = V := by
    funext μ x
    have := (hF' (μ, x)).eq_zero_imp.self_of_nhds rfl
    have h₁ : (F 0 μ x * (V μ x)⁻¹ : G.carrier) = 1 :=
      Subtype.ext (Units.ext (sub_eq_zero.1 this))
    exact mul_inv_eq_one.1 h₁
  rw [hasDerivAt_iff_isLittleO]
  refine (((hasFDerivAt_iff_isLittleO.1 hd).comp_tendsto hB₀).trans_isBigO
    (by simpa only [Function.comp_def, sub_zero] using hB)).congr'
      (hexp.mono fun t ht ↦ ?_) (.of_forall fun t ↦ (sub_zero t).symm)
  simp only [Function.comp_apply, ht, hF₀, expField_zero, sub_zero, hcrit, smul_zero]

/-- **The action is stationary at `U_{n,Z}(V)` along the curves with fixed averages off the box**
(Core, the proof of `prop:wilson-terms`, step (5b), Claim A): let `V` be critical for the variations
on the bonds with an end in `Λ`, with the minimiser `U_{n,Z}(V)` in `𝔘_Z(α')`, `α' < a^v_0`, and
`F(t)` a curve of gauge fields which is `U_{n,Z}(V)` on `Z` at `t = 0`, whose averages on the bonds
of the layers in `Z` with no end in `Λ` do not depend on `t`, and whose averages of the order `n` on
the bonds with an end in `Λ` move by `O(t)`.  If the action `A_Z(F(t))` has a derivative at `t = 0`,
it is `0`. -/
theorem hasDerivAt_action_eq_zero (h : P.IsFreeActionDifferentiableAt 𝔱 n hn Z V)
    (hV : GField.IsCriticalOn (C.bondsMeeting n hn Λ) (P.freeAction 𝔱 n hn Z) V)
    {α' : ℝ} (hα' : α' < P.a₀v)
    (hreg : P.freeMinimiser 𝔱 n hn Z V ∈ regularFields (P.freeSeq n hn Z) Z P.hG α')
    (hZ : (C.cells n hn).IsUnion Z) (hΛ : (C.cells n hn).IsUnion Λ)
    (hΛZ : C.bondsMeeting n hn Λ ⊆ C.bondsWithin n hn Z) (hΛΩ : Λ ⊆ (P.freeSeq n hn Z).Ω n)
    {F : ℝ → GField G C.size} (hF₀ : restrict Z (F 0) = P.freeMinimiser 𝔱 n hn Z V)
    (hFc : ContinuousAt (fun t ↦ restrict Z (F t)) 0)
    (hfix : ∀ᶠ t in 𝓝 0, ∀ i (hi : i ≤ C.k), ∀ b ∈ (P.freeSeq n hn Z).layerBonds i hi,
      b ∈ C.bondsWithin i hi Z → b ∉ C.bondsMeeting i hi Λ →
        fieldAverage C.toScales P.hr i hi (F t) b.1 b.2 =
          fieldAverage C.toScales P.hr i hi (F 0) b.1 b.2)
    (havg : ∀ b ∈ C.bondsMeeting n hn Λ,
      (fun t ↦ ((fieldAverage C.toScales P.hr n hn (F t) b.1 b.2 *
        (fieldAverage C.toScales P.hr n hn (F 0) b.1 b.2)⁻¹ : G.carrier) : GLN) - (1 : Mat))
          =O[𝓝 0] fun t ↦ t) {a : ℝ}
    (ha : HasDerivAt (fun t ↦ (restrict Z (F t)).action) a 0) : a = 0 := by
  have hd := h.isFreeDefined
  set D := P.freeSeq n hn Z with hD
  have hΩs : D.Ω (n + 1) = ∅ := P.freeSeq_Ω_succ n hn Z
  -- the averages of a field on the bonds in `Z` read the field on `Z` only
  have hloc (U U' : GField G C.size) (hU : restrict Z U = restrict Z U') {i : ℕ} (hi : i ≤ C.k)
      (hin : i ≤ n) {b : Fin 4 × Site (C.cellNum i)} (hb : b ∈ C.bondsWithin i hi Z) :
      fieldAverage C.toScales P.hr i hi U b.1 b.2 =
        fieldAverage C.toScales P.hr i hi U' b.1 b.2 := by
    obtain ⟨h₁, h₂⟩ := Scales.mem_bondsWithin.1 hb
    exact fieldAverage_apply_congr C.toScales P.hr hn hZ
      (fun μ x hx hx' ↦ congrFun hU ⟨(μ, x), mem_bondsIn.2 ⟨hx, hx'⟩⟩) hin b.1 b.2 h₁ h₂
  -- the averages of `F(0)` are the data of `V`
  have h₀ {i : ℕ} (hi : i ≤ C.k) {b : Fin 4 × Site (C.cellNum i)} (hb : b ∈ D.layerBonds i hi)
      (hbZ : b ∈ C.bondsWithin i hi Z) :
      fieldAverage C.toScales P.hr i hi (F 0) b.1 b.2 = cubeData C P.hr n hn V i b.1 b.2 := by
    obtain ⟨h₁, h₂⟩ := Scales.mem_bondsWithin.1 hbZ
    rw [← (CubeTestParams.freeMinimiser_spec hd).1.1.2 i hi b hb h₁ h₂]
    exact hloc _ _ (hF₀.trans (restrict_extend _ _).symm) hi (le_of_mem_layerBonds_freeSeq hb)
      hbZ
  -- a bond of a layer with an end in `Λ` is a bond of the layer `n`
  have hlayer {i : ℕ} (hi : i ≤ C.k) {b : Fin 4 × Site (C.cellNum i)} (hb : b ∈ D.layerBonds i hi)
      (hbΛ : b ∈ C.bondsMeeting i hi Λ) : i = n := by
    refine (le_of_mem_layerBonds_freeSeq hb).antisymm (not_lt.1 fun hin ↦ ?_)
    obtain ⟨-, h₁, h₂⟩ := D.mem_layerBonds.1 hb
    have := hΛΩ.trans (D.Ω_anti (Nat.succ_le_of_lt hin))
    exact (Scales.mem_bondsMeeting.1 hbΛ).elim (fun h ↦ h₁ (this h)) fun h ↦ h₂ (this h)
  have hmeet {b : Fin 4 × Site (C.cellNum n)} (hb : b ∈ C.bondsMeeting n hn Λ) :
      b ∈ D.layerBonds n hn := by
    refine D.mem_layerBonds.2 ⟨(Scales.mem_bondsMeeting.1 hb).imp (hΛΩ ·) (hΛΩ ·), ?_, ?_⟩ <;>
    · rw [hΩs]
      exact notMem_empty _
  -- the field `V(t)` of the averages
  let V' : ℝ → GField G (C.cellNum n) := fun t ↦ GField.glue (C.bondsMeeting n hn Λ)
    (fun b ↦ fieldAverage C.toScales P.hr n hn (F t) b.1.1 b.1.2) V
  have hV'on t {b} (hb : b ∈ C.bondsMeeting n hn Λ) : V' t b.1 b.2 =
      fieldAverage C.toScales P.hr n hn (F t) b.1 b.2 := GField.glue_of_mem hb
  have hV'off t b (hb : b ∉ C.bondsMeeting n hn Λ) : V' t b.1 b.2 = V b.1 b.2 :=
    GField.glue_of_notMem hb
  have hFV {b : Fin 4 × Site (C.cellNum n)} (hb : b ∈ C.bondsMeeting n hn Λ) :
      fieldAverage C.toScales P.hr n hn (F 0) b.1 b.2 = V b.1 b.2 := by
    rw [h₀ hn (hmeet hb) (hΛZ hb), cubeData_self]
  have hV'₀ : V' 0 = V := by
    funext μ x
    by_cases hb : (μ, x) ∈ C.bondsMeeting n hn Λ
    · exact (hV'on 0 hb).trans (hFV hb)
    · exact hV'off 0 _ hb
  obtain ⟨hdef, hder⟩ := h.hasDerivAt_freeAction_of_isCriticalOn hV hV'off fun b hb ↦ by
    simpa only [hV'on _ hb, ← hFV hb] using havg b hb
  -- `F(t)` satisfies the constraints of the problem for `V(t)`
  have hle : ∀ᶠ t in 𝓝 0, P.freeAction 𝔱 n hn Z (V' t) ≤ (restrict Z (F t)).action := by
    have hreg₀ : restrict Z (F 0) ∈ regularFields D Z P.hG α' := by rwa [hF₀]
    have hregt : ∀ᶠ t in 𝓝 0, restrict Z (F t) ∈ regularFields D Z P.hG P.a₀v :=
      hFc.eventually (eventually_mem_regularFields_of_lt hreg₀ hα')
    filter_upwards [hdef, hregt, hfix] with t htd htr htf
    refine (CubeTestParams.freeMinimiser_spec htd).1.2 ⟨htr, fun i hi b hb h₁ h₂ ↦ ?_⟩
    have hin := le_of_mem_layerBonds_freeSeq hb
    have hbZ : b ∈ C.bondsWithin i hi Z := Scales.mem_bondsWithin.2 ⟨h₁, h₂⟩
    rw [hloc _ (F t) (restrict_extend _ _) hi hin hbZ]
    by_cases hbΛ : b ∈ C.bondsMeeting i hi Λ
    · obtain rfl := hlayer hi hb hbΛ
      rw [cubeData_self, hV'on t hbΛ]
    · rw [htf i hi b hb hbZ hbΛ, h₀ hi hb hbZ]
      have hbΛ' : (C.cells i hi).centre b.2 ∈ Λᶜ ∧
          (C.cells i hi).centre (b.2 + unit _ b.1) ∈ Λᶜ := by
        rwa [mem_compl, mem_compl, ← not_or, ← Scales.mem_bondsMeeting]
      have hVV : EqOnBondsIn (n := C.cellNum n) ((C.cells n hn).pointsIn Λᶜ) V (V' t) := by
        refine fun c hc ↦ (hV'off t c ?_).symm
        obtain ⟨h₁, h₂⟩ := mem_bondsIn.1 hc
        rw [Scales.mem_bondsMeeting, not_or]
        exact ⟨mem_compl.1 (CubeGrid.mem_pointsIn.1 h₁), mem_compl.1 (CubeGrid.mem_pointsIn.1 h₂)⟩
      exact Data.eqOnBondsUpTo_iff.1 (hVV.eqOnBondsUpTo_cubeData P.hr hΛ.compl) i hi hin b
        (mem_bondsIn.2 ⟨CubeGrid.mem_pointsIn.2 hbΛ'.1, CubeGrid.mem_pointsIn.2 hbΛ'.2⟩)
  -- the difference of the two actions has a minimum at `0`
  have hmin : IsLocalMin (fun t ↦ (restrict Z (F t)).action - P.freeAction 𝔱 n hn Z (V' t)) 0 := by
    filter_upwards [hle] with t ht
    have : (restrict Z (F 0)).action = P.freeAction 𝔱 n hn Z (V' 0) := by
      rw [hF₀, hV'₀, CubeTestParams.freeAction]
    simpa only [this, sub_self, sub_nonneg] using ht
  simpa using hmin.hasDerivAt_eq_zero (ha.sub hder)

end IsFreeActionDifferentiableAt

/-- **The action is stationary at `U_{n,Z}(V)` along the curves with fixed averages off the box**
(Core, the proof of `prop:wilson-terms`, step (5b), Claim A), at the regions `Z ⊃ Λ` of
`prop:free-data`: there is `c > 0`, depending on `G`, `r` and `L` only, such that at a critical
point `V` with `U_{n,Z}(V)` in `𝔘_Z(α')`, `α' ≤ c`, `α' < a^v_0`, for every curve `F(t)` of gauge
fields which is `U_{n,Z}(V)` on `Z` at `t = 0`, with `F(t)F(0)⁻¹ - 1 = O(t)` on the bonds in `Z`,
and whose averages on the bonds of the layers in `Z` with no end in `Λ` do not depend on `t`, the
derivative of the action `A_Z(F(t))` at `t = 0`, if it exists, is `0`.  The bound `c` is that of
`exists_isBigO_fieldAverage_mul_inv_sub_one`: the averages of the order `n` move by `O(t)`. -/
theorem exists_hasDerivAt_action_eq_zero [NeZero N] {r : ℝ} (hr : G.IsLogRadius r) (L : ℕ) :
    ∃ c > (0 : ℝ), ∀ {C : CubeSystem}, C.L = L → ∀ {P : CubeTestParams C G}, P.r = r →
      28 ≤ C.L → P.eMc ≤ C.eM₂ → P.M₁ ≤ C.L ^ P.eMc → ∀ {𝔱 : TransportRule G C.toScales} {n : ℕ}
      {hn : n ≤ C.k} {Z Λ : Finset (Site C.size)}, C.IsFreeDataRegion n hn Z Λ →
      ∀ {V : GField G (C.cellNum n)}, P.IsFreeActionDifferentiableAt 𝔱 n hn Z V →
      GField.IsCriticalOn (C.bondsMeeting n hn Λ) (P.freeAction 𝔱 n hn Z) V →
      ∀ {α' : ℝ}, α' ≤ c → α' < P.a₀v →
      P.freeMinimiser 𝔱 n hn Z V ∈ regularFields (P.freeSeq n hn Z) Z P.hG α' →
      ∀ {F : ℝ → GField G C.size}, restrict Z (F 0) = P.freeMinimiser 𝔱 n hn Z V →
      (∀ b ∈ bondsIn Z, (fun t ↦ ((F t b.1 b.2 * (F 0 b.1 b.2)⁻¹ : G.carrier) : GLN) - (1 : Mat))
        =O[𝓝 0] fun t ↦ t) →
      (∀ᶠ t in 𝓝 0, ∀ i (hi : i ≤ C.k), ∀ b ∈ (P.freeSeq n hn Z).layerBonds i hi,
        b ∈ C.bondsWithin i hi Z → b ∉ C.bondsMeeting i hi Λ →
          fieldAverage C.toScales P.hr i hi (F t) b.1 b.2 =
            fieldAverage C.toScales P.hr i hi (F 0) b.1 b.2) →
      ∀ {a : ℝ}, HasDerivAt (fun t ↦ (restrict Z (F t)).action) a 0 → a = 0 := by
  obtain ⟨c, hc, havg⟩ := exists_isBigO_fieldAverage_mul_inv_sub_one hr L
  refine ⟨c, hc, fun {C} hCL {P} hPr hL hMc hM₁ {𝔱 n hn Z Λ} hR {V} h hV
    {α'} hα'c hα' hreg {F} hF₀ hF hfix {a} ha ↦ ?_⟩
  subst hPr
  have hZ := hR.isUnion.of_dvd (C.cells_side_dvd_r hn)
  have hΛΩ : Λ ⊆ (P.freeSeq n hn Z).Ω n :=
    (subset_siteNbhd _ _).trans (hR.siteNbhd_subset_freeSeq_Ω P hL hMc hM₁)
  refine h.hasDerivAt_action_eq_zero hV hα' hreg hZ
    (hR.isUnion_box.of_dvd (C.cells_side_dvd_pi hn)) hR.bondsMeeting_subset_bondsWithin hΛΩ hF₀ ?_
    hfix (fun b hb ↦ ?_) ha
  · exact tendsto_restrict_of_isBigO hF
  · obtain ⟨h₁, h₂⟩ := Scales.mem_bondsWithin.1
      (hR.bondsMeeting_subset_inter_freeSeq_Ω P hL hMc hM₁ hb)
    have hΩ : (C.cells n hn).IsUnion (Z ∩ (P.freeSeq n hn Z).Ω n) :=
      hZ.inter ((P.freeSeq n hn Z).isUnion_cells hn)
    have hcells := C.bondCells_subset hn hΩ h₁ h₂
    refine havg hCL hn b hα'c (fun p hp ↦ ?_) tendsto_id fun b' hb' ↦
      hF b' (bondsIn_mono (hcells.trans inter_subset_left) hb')
    have := hreg.1 n hn p (plaquettesIn_mono hcells hp)
    rwa [← hF₀, plaqDev_extend_congr 1 (F 0) _
      (plaquettesIn_mono (hcells.trans inter_subset_left) hp), extend_restrict] at this

end CubeTestParams

end CoreLean.WilsonLoop
