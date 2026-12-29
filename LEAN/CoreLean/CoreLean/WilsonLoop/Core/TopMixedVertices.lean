module

public import CoreLean.WilsonLoop.Core.CovariantDerivativeDeriv
public import CoreLean.WilsonLoop.Core.TopMixedDerivative
public import CoreLean.WilsonLoop.Core.TopQuadraticVertices
public import CoreLean.WilsonLoop.Core.VertexNormBounds

/-!
# The vertices of the mixed term

The mixed term of `S-eq:top-expansion` on the transverse fields is `-(S(B) - S(0))(J(U(B)))`, `S(B)`
the symmetrised product of two factors (`Core/TopMixedForm.lean`), and the current `J(U(B))`
vanishes at `B = 0`.  Hence its first vertices vanish, and the second is the sum over the two orders
of the derivative of `S` at the first Taylor coefficient of the current: one factor of the bracket
with the current, one derivative of a factor.  With the bounds of `Core/TopMixedDerivative.lean` it
satisfies `S-eq:top-vertices`, with the weight `d(q' ± q)⁻²` of the internal lines.

## Main statements

* `ZeroCouplingSetting.complexVertex_cosetLevelMixedTerm`,
  `ZeroCouplingSetting.complexVertex₂_cosetLevelMixedTerm`: the vertices.
* `ZeroCouplingSetting.hasTopFibreVertexBoundsAlong_cosetLevelMixedTerm`: **their bounds**.

## References

* Supplement `S-prop:top-level` (c), "First order in `J` and in `U`"; `S-eq:top-vertices`,
  `S-eq:top-expansion`, `S-lem:top-taylor`.
-/

@[expose] public section

open LinearMap Representation Filter
open scoped Matrix.Norms.L2Operator RealInnerProductSpace Topology

noncomputable section

namespace CoreLean.WilsonLoop

open _root_.CoreLean.GaugeGroup

/-- **Half the bracket with a complex current is bounded** by `2 √N a` times the supremum of the
current, `a` the comparison of the norms on `𝔤^c`. -/
theorem LieSpace.norm_toWithInner_extendLinear_halfLieL2_le {N : ℕ} [NeZero N] {G : GaugeGroup N}
    (hG : G.LieInput) {ι : Type*} [Fintype ι] {a : ℝ}
    (ha : ∀ v : G.lieCSubmodule hG, ‖(LieSpace.realForm hG).toWithInner v‖ ≤ a * ‖v‖) (ha₀ : 0 ≤ a)
    (j u : ι → G.lieCSubmodule hG) :
    ‖(RealForm.piLp (fun _ : ι ↦ LieSpace.realForm hG) 2).toWithInner
      ((RealForm.piLp (fun _ : ι ↦ LieSpace.realForm hG) 2).extendLinear
        ((RealForm.piLp (fun _ : ι ↦ LieSpace.realForm hG) 2).extendHom
          (RealForm.piLp (fun _ : ι ↦ LieSpace.realForm hG) 2) ∘ₗ ContinuousLinearMap.coeLM ℝ ∘ₗ
            (LieSpace.halfLieL2 hG ι).toLinearMap) j u)‖ ≤
      2 * (√N * (a * ‖j‖)) *
        ‖(RealForm.piLp (fun _ : ι ↦ LieSpace.realForm hG) 2).toWithInner u‖ := by
  have key {k : LieSpace.L2 hG ι} (hk : ∀ i, ‖k.ofLp i‖ ≤ a * ‖j‖) (x : LieSpace.L2 hG ι) :
      ‖LieSpace.halfLieL2 hG ι k x‖ ≤ √N * (a * ‖j‖) * ‖x‖ := by
    have h := LieSpace.norm_lieL2_le (hG := hG) (by positivity) hk x
    rw [LieSpace.halfLieL2_apply, LinearMap.coe_toContinuousLinearMap', LinearMap.smul_apply,
      norm_smul, Real.norm_of_nonneg (by norm_num)]
    linarith
  have hj (i : ι) : ‖(LieSpace.realForm hG).toWithInner (j i)‖ ≤ a * ‖j‖ :=
    (ha _).trans (mul_le_mul_of_nonneg_left (norm_le_pi_norm j i) ha₀)
  refine RealForm.norm_toWithInner_extendLinear_extendHom_le _ _ _ _ (by positivity)
    (key fun i ↦ (abs_le_of_sq_le_sq' ?_ (norm_nonneg _)).2.trans (hj i))
    (key fun i ↦ (abs_le_of_sq_le_sq' ?_ (norm_nonneg _)).2.trans (hj i)) u
  · rw [RealForm.norm_toWithInner_sq]
    exact le_add_of_nonneg_right (sq_nonneg _)
  · rw [RealForm.norm_toWithInner_sq]
    exact le_add_of_nonneg_left (sq_nonneg _)

namespace ZeroCouplingSetting

open scoped LieSpace TowerAction

attribute [local instance] AddAction.prodSnd

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {L : ℕ}

local notation "lie" => G.lieInput_of_compactSpace

local notation "cellForm " D => RealForm.piLp (fun _ : D ↦ LieSpace.realForm lie) 2

local notation "𝔤ᶜ" => G.lieCSubmodule lie

variable (P : ZeroCouplingSetting G L) {n m : ℕ}

set_option quotPrecheck false in
/-- The complex fields on the top lattice. -/
local notation "eZ" => RealForm.pi fun _ : Fin 4 × Site ((P.chainScales n m).cellNum (n + 1)) ↦
  LieSpace.realForm lie

set_option quotPrecheck false in
/-- The `1`-forms on the top lattice. -/
local notation "eT" => cellForm (Fin 4 × Site (P.levelSize n m (n + 1)))

set_option quotPrecheck false in
/-- The `1`-forms on the fine lattice. -/
local notation "eB" => cellForm (Fin 4 × Site (P.levelSize n m 0))

/-! ### The vertices -/

/-- **The first vertices of the mixed term vanish** (Supplement `S-prop:top-level` (c)). -/
theorem complexVertex_cosetLevelMixedTerm (q : Site ((P.chainScales n m).cellNum (n + 1)))
    (X : LieSpace lie) (w : Fin 4 × Site ((P.chainScales n m).cellNum (n + 1)) → ℂ) :
    complexVertex (eT) (eT) (P.levelTransverseTermFamily n m q (n + 1)
      (P.cosetLevelMixedTerm n m (AddMonoidHom.id _) (planeWave q) · (n + 1))) X w = 0 := by
  rw [complexVertex_congr _ _
    (P.levelTransverseTermFamily_cosetLevelMixedTerm_eventuallyEq q), complexVertex_neg,
    neg_eq_zero]
  have h₀ := P.levelUnitCurrent_chainLandauConfig_zero (n := n) m
  have hS := (P.contDiffAt_mixedProductFamily q).differentiableAt two_ne_zero
  have hj := (P.contDiffAt_levelUnitCurrent_chainLandauConfig (n := n) m).differentiableAt
    two_ne_zero
  have h := complexVertex_sub_apply_of_eq_zero (eT) (eT) (S := P.mixedProductFamily q)
    (j := fun B ↦ P.levelUnitCurrent n m (P.chainLandauConfig n m B) (n + 1)) h₀ hS hj X w
  convert h using 1

/-- **The second vertices of the mixed term** (Supplement `S-prop:top-level` (c)): the derivative of
`S` at one field and at the first Taylor coefficient of the current at the other, in both orders. -/
theorem complexVertex₂_cosetLevelMixedTerm (q : Site ((P.chainScales n m).cellNum (n + 1)))
    (X : LieSpace lie) (w w' : Fin 4 × Site ((P.chainScales n m).cellNum (n + 1)) → ℂ) :
    complexVertex₂ (eT) (eT) (P.levelTransverseTermFamily n m q (n + 1)
        (P.cosetLevelMixedTerm n m (AddMonoidHom.id _) (planeWave q) · (n + 1))) X w w' =
      -(complexDerivFamily (eZ) (eB) (eT) (eT) (P.mixedProductFamily q)
            (fun b ↦ w b • (LieSpace.realForm lie).incl X)
            (complexFieldDeriv (eB)
              (fun B ↦ P.levelUnitCurrent n m (P.chainLandauConfig n m B) (n + 1)) X w') +
          complexDerivFamily (eZ) (eB) (eT) (eT) (P.mixedProductFamily q)
            (fun b ↦ w' b • (LieSpace.realForm lie).incl X)
            (complexFieldDeriv (eB)
              (fun B ↦ P.levelUnitCurrent n m (P.chainLandauConfig n m B) (n + 1)) X w)) := by
  rw [complexVertex₂_congr _ _
    (P.levelTransverseTermFamily_cosetLevelMixedTerm_eventuallyEq q), complexVertex₂_neg]
  have h₀ := P.levelUnitCurrent_chainLandauConfig_zero (n := n) m
  have hS := P.contDiffAt_mixedProductFamily q
  have hj := P.contDiffAt_levelUnitCurrent_chainLandauConfig (n := n) m
  have h := complexVertex₂_sub_apply_of_eq_zero (eB) (eT) (eT) (LieSpace.realForm lie)
    (S := P.mixedProductFamily q)
    (j := fun B ↦ P.levelUnitCurrent n m (P.chainLandauConfig n m B) (n + 1)) h₀ hS hj X w w'
  convert congrArg Neg.neg h using 1

/-! ### The bounds -/

variable {a b c C D₁ H₁ J₁ : ℝ}

/-- The derivative of `H P_T` in the background is bounded by that of `H`. -/
theorem norm_fderiv_transverseMinimiserFamily_apply_le
    (q : Site ((P.chainScales n m).cellNum (n + 1)))
    (hH : ‖fderiv ℝ (configFamily (P.chainLandauConfig n m) fun U ↦
      P.levelLandauMinimiser n m U (n + 1)) 0‖ ≤ H₁)
    (B : Fin 4 × Site ((P.chainScales n m).cellNum (n + 1)) → LieSpace lie) :
    ‖fderiv ℝ (P.transverseMinimiserFamily q) 0 B‖ ≤ H₁ * ‖B‖ := by
  have hd := (P.analyticAt_configFamily_levelLandauMinimiser (n := n) (m := m)).differentiableAt
  set T := LinearMap.toContinuousLinearMap
    (1 - P.cosetLevelRangeProj n m (AddMonoidHom.id _) (planeWave q) 1 (n + 1)) with hT
  have hT₁ : ‖T‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    fun x ↦ (P.norm_one_sub_cosetLevelRangeProj_one_le (planeWave q) le_rfl x).trans_eq
      (one_mul _).symm
  have e : fderiv ℝ (P.transverseMinimiserFamily q) 0 B =
      (fderiv ℝ (configFamily (P.chainLandauConfig n m) fun U ↦
        P.levelLandauMinimiser n m U (n + 1)) 0 B).comp T := by
    have h := (hd.hasFDerivAt.clm_comp (hasFDerivAt_const T _)).fderiv
    refine (congrArg (fun F ↦ F B) h).trans ?_
    simp
  rw [e]
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  exact (mul_le_of_le_one_right (norm_nonneg _) hT₁).trans
    (ContinuousLinearMap.le_of_opNorm_le _ hH B)

variable {q₀ p q : Site ((P.chainScales n m).cellNum (n + 1))}

/-- **The bounds of the derivatives at the complex fields `w ⊗ X`**, `w` a Bloch wave with
`|w| ≤ 1`: the data `IsMixedBlochBound` with `δ = 2 (D₁ + H₁) ‖X‖`, `D₁`, `H₁` bounds of the
derivatives of `D` and of `H`, and `s` a constant times `|H|^{1/2} ‖x‖_∞`. -/
theorem isMixedBlochBound_smul_incl (ha₀ : 0 ≤ a) (hb₀ : 0 ≤ b)
    (ha : ∀ v : 𝔤ᶜ, ‖(LieSpace.realForm lie).toWithInner v‖ ≤ a * ‖v‖)
    (hb : ∀ v : 𝔤ᶜ, ‖v‖ ≤ b * ‖(LieSpace.realForm lie).toWithInner v‖) (hC₁ : 1 ≤ C)
    (hC : ∀ x : LieSpace.L2 lie (Fin 4 × Site (P.levelSize n m (n + 1))),
      ‖P.levelLandauMinimiser n m 1 (n + 1) x‖ ≤ C * ‖x‖)
    (hD : ‖fderiv ℝ (configFamily (P.chainLandauConfig n m) fun U ↦
      P.levelUnitGaugeAction n m U (n + 1)) 0‖ ≤ D₁)
    (hH : ‖fderiv ℝ (configFamily (P.chainLandauConfig n m) fun U ↦
      P.levelLandauMinimiser n m U (n + 1)) 0‖ ≤ H₁)
    (hp : p ∈ AddSubgroup.zmultiples q₀) (hq : q ∉ AddSubgroup.zmultiples q₀) (X : LieSpace lie)
    {w : Fin 4 × Site ((P.chainScales n m).cellNum (n + 1)) → ℂ}
    (hwp : w ∈ (translation ℂ ℂ (Site ((P.chainScales n m).cellNum (n + 1)))
      (Fin 4 × Site ((P.chainScales n m).cellNum (n + 1)))).isotypic (planeWave p))
    (hw : ∀ i, ‖w i‖ ≤ 1) {x : Fin 4 × Site (P.levelSize n m (n + 1)) → 𝔤ᶜ}
    (hx : x ∈ (translation ℂ 𝔤ᶜ (Site ((P.chainScales n m).cellNum (n + 1)))
      (Fin 4 × Site (P.levelSize n m (n + 1)))).isotypic (planeWave q)) :
    P.IsMixedBlochBound q₀ p q (fun i ↦ w i • (LieSpace.realForm lie).incl X) x
      (2 * (D₁ + H₁) * ‖X‖) (2 * a * (C + Scales.gaugeParameterBound * (4 * b * a)) *
        (√(Fintype.card (Site ((P.chainScales n m).cellNum (n + 1)))) * ‖x‖)) := by
  have hC₀ : 0 ≤ C := zero_le_one.trans hC₁
  have hD₀ : 0 ≤ D₁ := (norm_nonneg _).trans hD
  have hH₀ : 0 ≤ H₁ := (norm_nonneg _).trans hH
  have hgb := Scales.gaugeParameterBound_nonneg
  obtain ⟨h₁, h₂, h₃⟩ := P.norm_toWithInner_topTransverseMinimiser_le ha₀ hb₀ ha hb hC₀ hC hq hx
  have hx₂ := RealForm.norm_toWithInner_piLp_le (LieSpace.realForm lie)
    (P.towerBondChart n m (n + 1) le_rfl) ha₀ ha x
  rw [sqrt_card_topBondCell] at hx₂
  have key {w : Fin 4 × Site ((P.chainScales n m).cellNum (n + 1)) → ℂ} (hw : ∀ i, ‖w i‖ ≤ 1)
      (v : Site (P.levelSize n m 0) → 𝔤ᶜ) :
      ‖(eB).toWithInner (complexDerivMap (eZ) (cellForm (Site (P.levelSize n m 0))) (eB)
        (configFamily (P.chainLandauConfig n m) fun U ↦ P.levelUnitGaugeAction n m U (n + 1))
          (fun i ↦ w i • (LieSpace.realForm lie).incl X) v)‖ ≤
        2 * (D₁ + H₁) * ‖X‖ * ‖(cellForm (Site (P.levelSize n m 0))).toWithInner v‖ := by
    rw [← complexVertex_eq_complexDerivMap]
    refine (norm_toWithInner_complexVertex_le _ _ hD₀
      (ContinuousLinearMap.le_of_opNorm_le _ hD) X hw v).trans ?_
    gcongr
    exact le_add_of_nonneg_right hH₀
  refine ⟨hp, hq, smul_const_mem_isotypic_translation hwp _, hx, by positivity, key hw, fun v ↦ ?_,
    h₁, h₂, h₃, ?_⟩
  · rw [conjₛₗ_pi_smul_incl]
    exact key (fun i ↦ by rw [Pi.star_apply, norm_star]; exact hw i) v
  · rw [← complexVertex_eq_complexDerivMap]
    refine (norm_toWithInner_complexVertex_le _ _ hH₀
      (P.norm_fderiv_transverseMinimiserFamily_apply_le q₀ hH) X hw x).trans ?_
    refine mul_le_mul (by gcongr; exact le_add_of_nonneg_left hD₀) (hx₂.trans ?_)
      (norm_nonneg _) (by positivity)
    calc √(Fintype.card (Site ((P.chainScales n m).cellNum (n + 1)))) * (2 * (a * ‖x‖))
        = 2 * a * 1 * (√(Fintype.card (Site ((P.chainScales n m).cellNum (n + 1)))) * ‖x‖) := by
          ring
      _ ≤ _ := by
          gcongr
          exact le_add_of_le_of_nonneg hC₁ (by positivity)

variable [ConnectedSpace G.carrier]

private theorem product_bound {μ δ s s' t t' A₀ A₁ C₀ C₁ A₀' A₁' C₀' C₁' : ℝ} (hμ : 0 ≤ μ)
    (hδ : 0 ≤ δ) (hs : 0 ≤ s) (ht : 0 ≤ t) (hA₀' : 0 ≤ A₀') (hC₀' : 0 ≤ C₀') (hA₁' : 0 ≤ A₁')
    (hC₁' : 0 ≤ C₁')
    (kA₀ : A₀ ≤ 2 * s) (kC₀ : C₀ ≤ 5 * s) (kA₁ : A₁ ≤ 5 * (δ * s) * t)
    (kC₁ : C₁ ≤ 25 * (δ * s) * t) (kA₀' : A₀' ≤ 2 * s') (kC₀' : C₀' ≤ 5 * s')
    (kA₁' : A₁' ≤ 5 * (δ * s') * t') (kC₁' : C₁' ≤ 25 * (δ * s') * t') :
    μ * (C₀ * A₁' + C₁ * A₀' + A₁ * C₀' + A₀ * C₁') ≤ 75 * (μ * δ * (s * s')) * (t + t') := by
  calc μ * (C₀ * A₁' + C₁ * A₀' + A₁ * C₀' + A₀ * C₁')
      ≤ μ * (5 * s * (5 * (δ * s') * t') + 25 * (δ * s) * t * (2 * s') +
          5 * (δ * s) * t * (5 * s') + 2 * s * (25 * (δ * s') * t')) := by gcongr
    _ = 75 * (μ * δ * (s * s')) * (t + t') := by ring

variable
  (hτ : ∀ g : Multiplicative (Site ((P.chainScales n m).cellNum (n + 1))), ∀ᶠ B in 𝓝 0,
    P.chainLandauConfig n m (translation ℝ (LieSpace G.lieInput_of_compactSpace) _
        (Fin 4 × Site ((P.chainScales n m).cellNum (n + 1))) g B) =
      StraightExtension.translate (P.chainLandauConfig n m B) (-P.fineTranslationHom n m g.toAdd))

include hτ in
/-- **The derivative of `S` on the Bloch fields**: at a field `z` of the momentum `p ∈ ℤq₀` and a
complex current `j`, between two Bloch fields of the momentum `q ∉ ℤq₀`, it is bounded with the
factors `(1 + d(±p + q)⁻¹)²` of the two internal lines. -/
theorem norm_sesqExtend_mixedProductFamily_le (ha₀ : 0 ≤ a)
    (ha : ∀ v : 𝔤ᶜ, ‖(LieSpace.realForm lie).toWithInner v‖ ≤ a * ‖v‖)
    {z : Fin 4 × Site ((P.chainScales n m).cellNum (n + 1)) → 𝔤ᶜ}
    (j : Fin 4 × Site (P.levelSize n m 0) → 𝔤ᶜ)
    {x y : Fin 4 × Site (P.levelSize n m (n + 1)) → 𝔤ᶜ} {δ s s' : ℝ}
    (hx : P.IsMixedBlochBound q₀ p q z x δ s)
    (hy : P.IsMixedBlochBound q₀ (-p) q ((eZ).conjₛₗ z) y δ s') :
    ‖(eT).sesqExtend (innerₗ _) (complexDerivFamily (eZ) (eB) (eT) (eT)
        (P.mixedProductFamily q₀) z j x) y‖ ≤
      75 * (2 * (√N * (a * ‖j‖)) * δ * (s * s')) *
        ((1 + (momentumDist (torusMomentum (p + q)))⁻¹) ^ 2 +
          (1 + (momentumDist (torusMomentum (-p + q)))⁻¹) ^ 2) := by
  have hj := LieSpace.norm_toWithInner_extendLinear_halfLieL2_le lie ha ha₀ j
  have hj' := LieSpace.norm_toWithInner_extendLinear_halfLieL2_le lie ha ha₀ ((eB).conjₛₗ j)
  rw [LieSpace.norm_piLp_realForm_conjₛₗ] at hj'
  have h := norm_sesqExtend_complexDerivFamily_symmSandwich_le (eZ) (eB) (eT) (eB)
    (P.analyticAt_mixedLeftFamily q₀).differentiableAt
    (P.analyticAt_mixedRightFamily q₀).differentiableAt z j hj hj' x y
  have hA := hx.norm_mixedLeftFamily_zero_le
  have hC := hx.norm_mixedRightFamily_zero_le
  have hA₁ := hx.norm_complexDerivMap_mixedLeftFamily_le hτ
  have hC₁ := hx.norm_complexDerivMap_mixedRightFamily_le hτ
  have hA' := hy.norm_mixedLeftFamily_zero_le
  have hC' := hy.norm_mixedRightFamily_zero_le
  have hA₁' := hy.norm_complexDerivMap_mixedLeftFamily_le hτ
  have hC₁' := hy.norm_complexDerivMap_mixedRightFamily_le hτ
  have h' := product_bound (μ := 2 * (√N * (a * ‖j‖))) (by positivity) hx.nonneg hx.zero_le
    (sq_nonneg _) (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) hA hC hA₁ hC₁
    hA' hC' hA₁' hC₁'
  refine h.trans ?_
  convert h' using 1

private theorem fibre_bound {T W κ x y r a d e X h j : ℝ} (hT : T ≤ 4 * W) (hT₀ : 0 ≤ T)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hr : 0 ≤ r) (ha : 0 ≤ a) (hd : 0 ≤ d) (hX : 0 ≤ X) (hh : 0 < h)
    (he : 0 ≤ e) (hj : j ≤ 2 * e * X) :
    h⁻¹ * (75 * (2 * (r * (a * j)) * (2 * d * X) * (κ * (√h * x) * (κ * (√h * y)))) * T) ≤
      2400 * (r * a * e * d * κ ^ 2) * W * X ^ 2 * x * y := by
  have hs : √h * √h = h := Real.mul_self_sqrt hh.le
  calc h⁻¹ * (75 * (2 * (r * (a * j)) * (2 * d * X) * (κ * (√h * x) * (κ * (√h * y)))) * T)
      = h⁻¹ * (√h * √h) * (300 * (r * a * d * κ ^ 2 * X * x * y)) * (j * T) := by ring
    _ = 300 * (r * a * d * κ ^ 2 * X * x * y) * (j * T) := by
        rw [hs, inv_mul_cancel₀ hh.ne', one_mul]
    _ ≤ 300 * (r * a * d * κ ^ 2 * X * x * y) * (2 * e * X * (4 * W)) := by
        have : j * T ≤ 2 * e * X * (4 * W) :=
          (mul_le_mul_of_nonneg_right hj hT₀).trans
            (mul_le_mul_of_nonneg_left hT (by positivity))
        exact mul_le_mul_of_nonneg_left this (by positivity)
    _ = _ := by ring

include hτ in
/-- **One of the two orders of the second vertex of the mixed term**: the derivative of `S` at the
field `w ⊗ X`, `w` a Bloch wave of the momentum `p ∈ ℤq₀`, and at the first Taylor coefficient of
the current at `v ⊗ X`, between two Bloch fields of the momentum `q ∉ ℤq₀` and per cell. -/
theorem norm_sesqExtend_mixedProductFamily_complexFieldDeriv_le {W : ℝ} (ha₀ : 0 ≤ a) (hb₀ : 0 ≤ b)
    (hc₀ : 0 ≤ c) (hC₁ : 1 ≤ C) (hJ₁ : 0 ≤ J₁)
    (ha : ∀ v : 𝔤ᶜ, ‖(LieSpace.realForm lie).toWithInner v‖ ≤ a * ‖v‖)
    (hb : ∀ v : 𝔤ᶜ, ‖v‖ ≤ b * ‖(LieSpace.realForm lie).toWithInner v‖)
    (hc : ∀ Z, ‖(LieSpace.realForm lie).incl Z‖ ≤ c * ‖Z‖)
    (hC : ∀ x : LieSpace.L2 lie (Fin 4 × Site (P.levelSize n m (n + 1))),
      ‖P.levelLandauMinimiser n m 1 (n + 1) x‖ ≤ C * ‖x‖)
    (hD : ‖fderiv ℝ (configFamily (P.chainLandauConfig n m) fun U ↦
      P.levelUnitGaugeAction n m U (n + 1)) 0‖ ≤ D₁)
    (hH : ‖fderiv ℝ (configFamily (P.chainLandauConfig n m) fun U ↦
      P.levelLandauMinimiser n m U (n + 1)) 0‖ ≤ H₁)
    (h₁ : ∀ (B : Fin 4 × Site ((P.chainScales n m).cellNum (n + 1)) → LieSpace lie)
      (b : Fin 4 × Site (P.levelSize n m 0)),
      ‖(fderiv ℝ (fun B : Fin 4 × Site ((P.chainScales n m).cellNum (n + 1)) → LieSpace lie ↦
        P.levelUnitCurrent n m (P.chainLandauConfig n m B) (n + 1)) 0 B).ofLp b‖ ≤ J₁ * ‖B‖)
    (hp : p ∈ AddSubgroup.zmultiples q₀) (hq : q ∉ AddSubgroup.zmultiples q₀)
    (hW : (1 + (momentumDist (torusMomentum (p + q)))⁻¹) ^ 2 +
      (1 + (momentumDist (torusMomentum (-p + q)))⁻¹) ^ 2 ≤ 4 * W) (X : LieSpace lie)
    {w v : Fin 4 × Site ((P.chainScales n m).cellNum (n + 1)) → ℂ}
    (hwp : w ∈ (translation ℂ ℂ (Site ((P.chainScales n m).cellNum (n + 1)))
      (Fin 4 × Site ((P.chainScales n m).cellNum (n + 1)))).isotypic (planeWave p))
    (hwp' : star w ∈ (translation ℂ ℂ (Site ((P.chainScales n m).cellNum (n + 1)))
      (Fin 4 × Site ((P.chainScales n m).cellNum (n + 1)))).isotypic (planeWave (-p)))
    (hw : ∀ i, ‖w i‖ ≤ 1) (hv : ∀ i, ‖v i‖ ≤ 1)
    {x y : Fin 4 × Site (P.levelSize n m (n + 1)) → 𝔤ᶜ}
    (hx : x ∈ (translation ℂ 𝔤ᶜ (Site ((P.chainScales n m).cellNum (n + 1)))
      (Fin 4 × Site (P.levelSize n m (n + 1)))).isotypic (planeWave q))
    (hy : y ∈ (translation ℂ 𝔤ᶜ (Site ((P.chainScales n m).cellNum (n + 1)))
      (Fin 4 × Site (P.levelSize n m (n + 1)))).isotypic (planeWave q)) :
    (Fintype.card (Site ((P.chainScales n m).cellNum (n + 1))) : ℝ)⁻¹ *
      ‖(eT).sesqExtend (innerₗ _) (complexDerivFamily (eZ) (eB) (eT) (eT)
        (P.mixedProductFamily q₀) (fun i ↦ w i • (LieSpace.realForm lie).incl X)
          (complexFieldDeriv (eB)
            (fun B ↦ P.levelUnitCurrent n m (P.chainLandauConfig n m B) (n + 1)) X v) x) y‖ ≤
      2400 * (√N * a * (c * J₁) * (D₁ + H₁) *
        (2 * a * (C + Scales.gaugeParameterBound * (4 * b * a))) ^ 2) * W * ‖X‖ ^ 2 *
          ‖x‖ * ‖y‖ := by
  have hcard : 0 < (Fintype.card (Site ((P.chainScales n m).cellNum (n + 1))) : ℝ) := by
    exact_mod_cast Fintype.card_pos
  have hx' := P.isMixedBlochBound_smul_incl ha₀ hb₀ ha hb hC₁ hC hD hH hp hq X hwp hw hx
  have hy' := P.isMixedBlochBound_smul_incl ha₀ hb₀ ha hb hC₁ hC hD hH (neg_mem hp) hq X hwp'
    (fun i ↦ by rw [Pi.star_apply, norm_star]; exact hw i) hy
  rw [← conjₛₗ_pi_smul_incl] at hy'
  have hj := P.norm_complexFieldDeriv_levelUnitCurrent_le hc₀ hJ₁ hc h₁ X hv
  have h := P.norm_sesqExtend_mixedProductFamily_le hτ ha₀ ha (complexFieldDeriv (eB)
    (fun B ↦ P.levelUnitCurrent n m (P.chainLandauConfig n m B) (n + 1)) X v) hx' hy'
  exact (mul_le_mul_of_nonneg_left h (inv_nonneg.2 hcard.le)).trans (fibre_bound hW (by positivity)
    (norm_nonneg _) (norm_nonneg _) (Real.sqrt_nonneg _) ha₀ (add_nonneg ((norm_nonneg _).trans hD)
      ((norm_nonneg _).trans hH)) (norm_nonneg _) hcard (mul_nonneg hc₀ hJ₁) hj)

variable (n) in
omit hτ in
/-- **The vertices of the mixed term** (Supplement `S-prop:top-level` (c), "First order in `J` and
in `U`"), for one setting and one level: the first vertices vanish and the second satisfies
`S-eq:top-vertices`, with a constant which depends only on the bounds of `H₁`, of the derivatives of
`H`, of `D` and of the current in the background, and on the comparison of the norms on `𝔤` and
`𝔤^c`. -/
theorem hasTopFibreVertexBoundsAlong_cosetLevelMixedTerm (ha₀ : 0 ≤ a) (hb₀ : 0 ≤ b)
    (hc₀ : 0 ≤ c) (hC₁ : 1 ≤ C) (hJ₁ : 0 ≤ J₁)
    (ha : ∀ v : 𝔤ᶜ, ‖(LieSpace.realForm lie).toWithInner v‖ ≤ a * ‖v‖)
    (hb : ∀ v : 𝔤ᶜ, ‖v‖ ≤ b * ‖(LieSpace.realForm lie).toWithInner v‖)
    (hc : ∀ Z, ‖(LieSpace.realForm lie).incl Z‖ ≤ c * ‖Z‖)
    (hC : ∀ (m : ℕ) (x : LieSpace.L2 lie (Fin 4 × Site (P.levelSize n m (n + 1)))),
      ‖P.levelLandauMinimiser n m 1 (n + 1) x‖ ≤ C * ‖x‖)
    (hD : ∀ m : ℕ, ‖fderiv ℝ (configFamily (P.chainLandauConfig n m) fun U ↦
      P.levelUnitGaugeAction n m U (n + 1)) 0‖ ≤ D₁)
    (hH : ∀ m : ℕ, ‖fderiv ℝ (configFamily (P.chainLandauConfig n m) fun U ↦
      P.levelLandauMinimiser n m U (n + 1)) 0‖ ≤ H₁)
    (h₁ : ∀ (m : ℕ) (B : Fin 4 × Site ((P.chainScales n m).cellNum (n + 1)) → LieSpace lie)
      (b : Fin 4 × Site (P.levelSize n m 0)),
      ‖(fderiv ℝ (fun B : Fin 4 × Site ((P.chainScales n m).cellNum (n + 1)) → LieSpace lie ↦
        P.levelUnitCurrent n m (P.chainLandauConfig n m B) (n + 1)) 0 B).ofLp b‖ ≤ J₁ * ‖B‖)
    (hτ : ∀ (m : ℕ) (g : Multiplicative (Site ((P.chainScales n m).cellNum (n + 1)))),
      ∀ᶠ B in 𝓝 0, P.chainLandauConfig n m (translation ℝ (LieSpace lie) _
          (Fin 4 × Site ((P.chainScales n m).cellNum (n + 1))) g B) =
        StraightExtension.translate (P.chainLandauConfig n m B)
          (-P.fineTranslationHom n m g.toAdd))
    (hJ : ∀ m : ℕ, (translation ℝ (LieSpace lie) (Site ((P.chainScales n m).cellNum (n + 1)))
      (Fin 4 × Site ((P.chainScales n m).cellNum (n + 1)))).IsEquivariantNear
        (bondTranslationRep (P.towerTranslationHom n m 0) lie)
        (fun B ↦ P.levelUnitCurrent n m (P.chainLandauConfig n m B) (n + 1)) 0) :
    HasTopFibreVertexBoundsAlong atTop (fun m ↦ P.towerBondChart n m (n + 1) le_rfl)
      (fun m ↦ cellForm (Fin 4 × Site (P.levelSize n m (n + 1))))
      (fun m q ↦ P.levelTransverseTermFamily n m q (n + 1)
        (P.cosetLevelMixedTerm n m (AddMonoidHom.id _) (planeWave q) · (n + 1)))
      (b ^ 2 * (4800 * (√N * a * (c * J₁) * (D₁ + H₁) *
        (2 * a * (C + Scales.gaugeParameterBound * (4 * b * a))) ^ 2))) := by
  have hgb := Scales.gaugeParameterBound_nonneg
  have hD₀ : 0 ≤ D₁ := (norm_nonneg _).trans (hD 0)
  have hH₀ : 0 ≤ H₁ := (norm_nonneg _).trans (hH 0)
  set κ := 2 * a * (C + Scales.gaugeParameterBound * (4 * b * a)) with hκ
  refine ⟨fun ν X ↦ .of_forall fun m q _ q' _ ↦ ?_, fun μ X ↦ .of_forall fun m q _ q' _ ↦ ?_,
    fun μ ν X ↦ .of_forall fun m q _ q' hq' ↦ ?_⟩
  · rw [P.complexVertex_cosetLevelMixedTerm q, blochFibre_zero, map_zero, norm_zero]
    positivity
  · rw [P.complexVertex_cosetLevelMixedTerm q, blochFibre_zero, map_zero, norm_zero]
    positivity
  have hw' (μ : Fin 4) := planeWaveField_mem_isotypic q (Pi.single μ 1)
  have hw (μ : Fin 4) := star_planeWaveField_mem_isotypic q (Pi.single μ 1)
  have hwn := norm_star_planeWaveField_single_le q μ
  have hwn' := norm_planeWaveField_single_le q ν
  have hT := sq_one_add_inv_momentumDist_add_le_topVertexWeight q q'
  have hW : 0 ≤ topVertexWeight (torusMomentum q') (torusMomentum q) :=
    nonneg_of_mul_nonneg_right (le_trans (by positivity) hT) (by norm_num : (0 : ℝ) < 4)
  have hq : q ∈ AddSubgroup.zmultiples q := AddSubgroup.mem_zmultiples q
  have key {p : Site ((P.chainScales n m).cellNum (n + 1))} (hp : p ∈ AddSubgroup.zmultiples q) :=
    P.norm_sesqExtend_mixedProductFamily_complexFieldDeriv_le (hτ m) ha₀ hb₀ hc₀ hC₁ hJ₁ ha hb hc
      (hC m) (hD m) (hH m) (h₁ m) (W := topVertexWeight (torusMomentum q') (torusMomentum q)) hp hq'
  have hK : 0 ≤ 4800 * (√N * a * (c * J₁) * (D₁ + H₁) * κ ^ 2) *
      topVertexWeight (torusMomentum q') (torusMomentum q) * ‖X‖ ^ 2 := by positivity
  refine (RealForm.norm_toContinuousLinearMap_blochFibre_le_of_sesqExtend (LieSpace.realForm lie)
    (P.towerBondChart n m (n + 1) le_rfl) hK hb (χ' := planeWave q') (fun x hx ↦ ?_)
      fun x hx y hy ↦ ?_).trans_eq (by ring)
  · have h := (isTwistedIntertwiningMap_complexVertex₂
      (P.isComplexification_levelBondRep n m (AddMonoidHom.id _) (n + 1))
      (P.isComplexification_levelBondRep n m (AddMonoidHom.id _) (n + 1))
      (P.isCovariantNear_levelTransverseTermFamily_cosetLevelMixedTerm q (hτ m) (hJ m)) X (hw μ)
        (hw' ν)).mapsTo_isotypic _ hx
    rwa [neg_add_cancel, zero_add] at h
  · simp only [← planeWave_neg] at hw
    have k₁ := key (neg_mem hq) (by rwa [neg_neg, add_comm]) X (hw μ)
      (by rw [star_star, neg_neg]; exact hw' μ) hwn hwn' hx hy
    have k₂ := key hq hT X (hw' ν) (hw ν) hwn' hwn hx hy
    rw [P.complexVertex₂_cosetLevelMixedTerm q, LinearMap.neg_apply, LinearMap.add_apply, map_neg,
      LinearMap.neg_apply, mul_neg, norm_neg, map_add, LinearMap.add_apply, norm_mul, norm_inv,
      Complex.norm_natCast]
    refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) (inv_nonneg.2 (Nat.cast_nonneg _))).trans ?_
    rw [mul_add]
    linarith

end ZeroCouplingSetting

end CoreLean.WilsonLoop
