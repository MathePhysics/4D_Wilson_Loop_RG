module

public import CoreLean.LADiffFamily
public import CoreLean.WilsonLoop.Core.FlowHolomorphicInputs
public import CoreLean.WilsonLoop.Core.FlowStepDatumLift

/-!
# A step of the flow is holomorphic in the parameters

Core, `lem:collar-flow`, "holomorphic in the parameters on which `W₀`, `𝒜`, `E` depend holomorphically": if the
arguments of the flow and the transformation `g_s` are holomorphic in a parameter, then the configuration
`W_s` and the transformation after one step are.  The step uses the minimiser at the data `𝖣_s`, the derivative
of the axial gauge, the datum as a derivative of the constraint field, the lift `H₁`, and the function `κ`, each of
which is holomorphic along a family.

## Main statements

* `CoreLean.WilsonLoop.LocalisedSetting.exists_analyticAt_stepGauge`.

## References

* Core `lem:collar-flow`, `eq:flow-gauge-equation`, `eq:flow-datum`.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean.WilsonLoop.LocalisedSetting

open Finset Blocks SmallFieldBlocks SequenceAverages SequenceIndex RetainedVariational WalkLocal
  BlockFormDirichlet Filter

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

omit [NeZero N] in
/-- The data transformed at the points of the blocks are holomorphic in the data and in the
transformation at the sites of the support. -/
theorem analyticAt_toLayer_gauge {S : Scales} {e e' : ℕ} {he : e ≤ S.mT} {he' : e' ≤ S.mT} {R R' : ℕ}
    [NeZero R'] (𝔖 : LocalisedSetting he R he' R') (hcol : 𝔖.D'.HasCollar 𝔖.Y) {e₁ : ℕ} (he₁ : e₁ ≤ e')
    {𝓔 : Type*} [NormedAddCommGroup 𝓔] [NormedSpace ℂ 𝓔] {q₀ : 𝓔} {V : 𝓔 → ComplexData N S}
    {w : 𝓔 → Site S.size → (Mat)ˣ} {c : LBond (𝔖.D'.reblock e₁ he₁).toSeqDom}
    (hc : c ∈ retainedLayerBonds (𝔖.D'.reblock e₁ he₁).toSeqDom (S.toTorus 𝔖.Y))
    (hV : AnalyticAt ℂ (fun q ↦ ((V q).toLayer (𝔖.D'.reblock e₁ he₁) c : Mat)) q₀)
    (hw : ∀ x ∈ 𝔖.Y, AnalyticAt ℂ (fun q ↦ (w q x : Mat)) q₀) :
    AnalyticAt ℂ (fun q ↦ (((V q).gauge (𝔖.D'.cellGauge (w q))).toLayer (𝔖.D'.reblock e₁ he₁) c : Mat))
      q₀ := by
  obtain ⟨h₁, h₂⟩ := Scales.mem_bondsWithin.1 (DomainSeq.mem_retainedLayerBonds_toTorus_iff.1 hc)
  refine (((hw _ (hcol.bc_mem h₁)).fun_mul hV).fun_mul (hw _ (hcol.bc_mem h₂)).val_units_inv).congr
    (.of_forall fun q ↦ ?_)
  have h₃ : ((V q).gauge (𝔖.D'.cellGauge (w q))) c.scale =
      (V q c.scale).gauge fun y ↦ 𝔖.D'.cellGauge (w q) ((S.cells c.scale c.2.1).centre y) :=
    ComplexData.gauge_apply_of_le (i := c.scale) (V q) (𝔖.D'.cellGauge (w q)) c.2.1
  have h₄ : ((V q).gauge (𝔖.D'.cellGauge (w q))).toLayer (𝔖.D'.reblock e₁ he₁) c =
      ((V q).gauge (𝔖.D'.cellGauge (w q))) c.scale c.1.2.2 ((𝔖.D'.reblock e₁ he₁).lbondSite c) := rfl
  beta_reduce
  rw [h₄, h₃]
  rfl

omit [NeZero N] in
/-- **The derivative of the constraint field of a family of data is holomorphic in the parameters** (Core,
`eq:flow-datum`): the data `D_q(σ)`, transformed at the points of the blocks by `e^{-iσn_q}` and then by `g_q`, against
the data `D_q(0)` transformed by `g_q`. -/
theorem analyticAt_deriv_dataConstraint {S : Scales} {e e' : ℕ} {he : e ≤ S.mT} {he' : e' ≤ S.mT}
    {R R' : ℕ} [NeZero R'] (𝔖 : LocalisedSetting he R he' R') (hcol : 𝔖.D'.HasCollar 𝔖.Y) {e₁ : ℕ}
    (he₁ : e₁ ≤ e') (hRM : 2 * S.L ≤ (𝔖.D'.reblock e₁ he₁).toSeqDom.R *
      S.L ^ (𝔖.D'.reblock e₁ he₁).toSeqDom.mM)
    (hwide : (𝔖.D'.reblock e₁ he₁).toSeqDom.IsWide (S.toTorus 𝔖.Y))
    {V : LBond (𝔖.D'.reblock e₁ he₁).toSeqDom → (Mat)ˣ}
    (hpair : AnalyticAt ℂ (constraintPair V) (0, 0)) {𝓔 : Type*} [NormedAddCommGroup 𝓔]
    [NormedSpace ℂ 𝓔] {q₀ : 𝓔} {D : 𝓔 → ℂ → ComplexData N S} {D₀ : 𝓔 → ComplexData N S}
    {g : 𝓔 → Site S.size → (Mat)ˣ} {n : 𝓔 → Site S.size → Mat} (hD₀ : D q₀ 0 = D₀ q₀)
    (hV : ∀ c ∈ retainedLayerBonds (𝔖.D'.reblock e₁ he₁).toSeqDom (S.toTorus 𝔖.Y),
      ((D₀ q₀).gauge (𝔖.D'.cellGauge (g q₀))).toLayer (𝔖.D'.reblock e₁ he₁) c = V c)
    (hD : ∀ c ∈ retainedLayerBonds (𝔖.D'.reblock e₁ he₁).toSeqDom (S.toTorus 𝔖.Y),
      AnalyticAt ℂ (fun p : 𝓔 × ℂ ↦ ((D p.1 p.2).toLayer (𝔖.D'.reblock e₁ he₁) c : Mat)) (q₀, 0))
    (hD' : ∀ c ∈ retainedLayerBonds (𝔖.D'.reblock e₁ he₁).toSeqDom (S.toTorus 𝔖.Y),
      AnalyticAt ℂ (fun p : 𝓔 × ℂ ↦ ((D₀ p.1).toLayer (𝔖.D'.reblock e₁ he₁) c : Mat)) (q₀, 0))
    (hg : ∀ x ∈ 𝔖.Y, AnalyticAt ℂ (fun q ↦ (g q x : Mat)) q₀)
    (hn : ∀ x ∈ 𝔖.Y, AnalyticAt ℂ (fun q ↦ n q x) q₀)
    {c : LBond (𝔖.D'.reblock e₁ he₁).toSeqDom}
    (hc : c ∈ retainedLayerBonds (𝔖.D'.reblock e₁ he₁).toSeqDom (S.toTorus 𝔖.Y)) :
    AnalyticAt ℂ (fun q ↦ deriv (fun σ : ℂ ↦ 𝔖.dataConstraint he₁
      (((D q σ).gauge (𝔖.D'.cellGauge fun x ↦ expU (σ • (-Complex.I) • n q x))).gauge
        (𝔖.D'.cellGauge (g q))) ((D₀ q).gauge (𝔖.D'.cellGauge (g q))) c) 0) q₀ := by
  have hgp : ∀ x ∈ 𝔖.Y, AnalyticAt ℂ (fun p : 𝓔 × ℂ ↦ (g p.1 x : Mat)) (q₀, 0) := fun x hx ↦
    (hg x hx).comp_of_eq (f := fun p : 𝓔 × ℂ ↦ p.1) analyticAt_fst rfl
  obtain ⟨υ, hυ⟩ : ∃ υ : 𝓔 × ℂ → Site S.size → (Mat)ˣ,
    υ = fun p x ↦ expU (p.2 • (-Complex.I) • n p.1 x) := ⟨_, rfl⟩
  have hυp : ∀ x ∈ 𝔖.Y, AnalyticAt ℂ (fun p : 𝓔 × ℂ ↦ (υ p x : Mat)) (q₀, 0) := fun x hx ↦ by
    have h₁ : AnalyticAt ℂ (fun p : 𝓔 × ℂ ↦ n p.1 x) (q₀, 0) :=
      (hn x hx).comp_of_eq (f := fun p : 𝓔 × ℂ ↦ p.1) analyticAt_fst rfl
    have h₂ : AnalyticAt ℂ (fun p : 𝓔 × ℂ ↦ p.2 • ((-Complex.I) • n p.1 x)) (q₀, 0) :=
      analyticAt_snd.fun_smul h₁.fun_const_smul
    rw [hυ]
    exact analyticAt_expU_family h₂
  have hυ₀ (x : Site S.size) : υ (q₀, 0) x = 1 := by rw [hυ]; simp only [zero_smul, expU_zero]
  have hzero (c : LBond (𝔖.D'.reblock e₁ he₁).toSeqDom) :
      (((D q₀ 0).gauge (𝔖.D'.cellGauge (υ (q₀, 0)))).gauge (𝔖.D'.cellGauge (g q₀))).toLayer
        (𝔖.D'.reblock e₁ he₁) c =
      ((D₀ q₀).gauge (𝔖.D'.cellGauge (g q₀))).toLayer (𝔖.D'.reblock e₁ he₁) c := by
    have h₁ : υ (q₀, 0) = fun _ ↦ 1 := funext hυ₀
    have h₂ : (D q₀ 0).gauge (𝔖.D'.cellGauge (υ (q₀, 0))) = D₀ q₀ := by
      rw [h₁, hD₀]
      funext i
      by_cases hi : i ≤ S.k
      · funext μ y
        rw [ComplexData.gauge_apply_of_le _ _ hi]
        change (1 : (Mat)ˣ) * _ * (1 : (Mat)ˣ)⁻¹ = _
        rw [one_mul, inv_one, mul_one]
      · exact dite_eq_right hi
    rw [h₂]
  have hF : AnalyticAt ℂ (fun p : 𝓔 × ℂ ↦ 𝔖.dataConstraint he₁
      (((D p.1 p.2).gauge (𝔖.D'.cellGauge (υ p))).gauge (𝔖.D'.cellGauge (g p.1)))
      ((D₀ p.1).gauge (𝔖.D'.cellGauge (g p.1))) c) (q₀, 0) :=
    𝔖.analyticAt_dataConstraint he₁ hRM hwide hpair
      (D₁ := fun p : 𝓔 × ℂ ↦ ((D p.1 p.2).gauge (𝔖.D'.cellGauge (υ p))).gauge (𝔖.D'.cellGauge (g p.1)))
      (D₀ := fun p : 𝓔 × ℂ ↦ (D₀ p.1).gauge (𝔖.D'.cellGauge (g p.1)))
      (fun c hc ↦ (hzero c).trans (hV c hc)) hV
      (fun c hc ↦ 𝔖.analyticAt_toLayer_gauge hcol he₁ hc
        (V := fun p : 𝓔 × ℂ ↦ (D p.1 p.2).gauge (𝔖.D'.cellGauge (υ p))) (w := fun p : 𝓔 × ℂ ↦ g p.1)
        (𝔖.analyticAt_toLayer_gauge hcol he₁ hc (V := fun p : 𝓔 × ℂ ↦ D p.1 p.2) (w := υ) (hD c hc) hυp)
        hgp)
      (fun c hc ↦ 𝔖.analyticAt_toLayer_gauge hcol he₁ hc (V := fun p : 𝓔 × ℂ ↦ D₀ p.1)
        (w := fun p : 𝓔 × ℂ ↦ g p.1) (hD' c hc) hgp) hc
  rw [hυ] at hF
  exact (SFAnalytic.analyticAt_partial_fderiv _ hF).clm_apply (analyticAt_const (v := (1 : ℂ)))

/-- **A step of the flow is holomorphic in the parameters** (Core, `lem:collar-flow`): there is `ϑ > 0`, which
depends on the numbers of the centre and on the bound `ϑ_k` of the gauge function, with the following property.
Let the arguments `I_q` and the transformations `g_q` depend holomorphically on `q` at `q₀`, and let
`W_{s,q}` be a base with a constant `τ ≤ ϑ` for `q` near `q₀`.  Then `W_{s,q}` is holomorphic at `q₀` on the bonds of
`X`, and the transformation after a step is on `Y'`. -/
theorem exists_analyticAt_stepGauge [CompactSpace G.carrier] {r : ℝ} (hr : G.IsLogRadius r)
    (hG : G.LieInput) {L : ℕ} (hL : 3 ≤ L) (C : BaseConstants N L)
    {K : MinimiserConstants G r L} (hK : K.IsMinimalOrbit hr hG) {ν : FlowNumbers}
    (hν₀ : ν.a₀v = K.a₀v) (hν₁ : ν.a₁v = K.a₁v) (hνr : 0 < ν.radius) (hνb : 0 ≤ ν.bound) {ϑk : ℝ}
    (hϑk : 0 < ϑk) :
    ∃ ϑ : ℝ, 0 < ϑ ∧
      ∀ {S : Scales} {e e' : ℕ} {he : e ≤ S.mT} {he' : e' ≤ S.mT} {R R' : ℕ} [NeZero R'],
      ∀ (𝔖 : LocalisedSetting he R he' R'), S.L = L → 27 ≤ R' → L * K.R₂ * K.M₁ ≤ S.L ^ e' →
      ∀ (he₁ : C.P.size.m₁ ≤ e') {heM₁ : K.eM₁ ≤ S.mT + S.k}, 𝔖.IsSupport K.eM₁ heM₁ K.R₂ →
      ∀ {t : ℝ}, 0 ≤ t → t ≤ ϑ → ∀ {U : SupportField G 𝔖.X}, IsReferenceField 𝔖 hG t U →
      ∀ {Z : MinimiserCentre G S}, 𝔖.IsReferenceCentre hr hG ν U Z →
      ∀ {Cm : ℝ} {𝔨 : ComplexData N S → (Site S.size → (Mat)ˣ) → Form1 N S.size → Site S.size → Mat},
        𝔖.IsGaugeFunction hG C ν he₁ ϑk Cm U Z 𝔨 →
      ∀ {𝓔 : Type} [NormedAddCommGroup 𝓔] [NormedSpace ℂ 𝓔] {q₀ : 𝓔} {I : 𝓔 → FlowArgument N S}
        {g : 𝓔 → Site S.size → (Mat)ˣ} {s h : ℂ} {τ δ m α₁ β γ : ℝ}, ‖s‖ * m ≤ ϑ → τ ≤ ϑ →
        𝔖.IsHolomorphicAt I q₀ →
        (∀ x ∈ 𝔖.Y, AnalyticAt ℂ (fun q ↦ (g q x : Mat)) q₀) →
        (∀ᶠ q in 𝓝 q₀, (∃ τ₀ ≤ ϑ, IsBaseRep 𝔖 hG ν.βd τ₀ (U.extend 1).toConfig (I q).form (I q).config) ∧
          𝔖.IsFlowSource δ m U (I q).move (I q).exponent ∧
          IsBaseRep 𝔖 hG ν.βd τ (U.extend 1).toConfig
            (logForm (U.extend 1).toConfig (𝔖.flowConfig hG Z (I q) s (g q)))
            (𝔖.flowConfig hG Z (I q) s (g q))) →
        HasBaseOperators hG C (𝔖.D'.reblock C.P.size.m₁ he₁).toSeqDom (S.toTorus 𝔖.Y)
          ((U.extend 1).toConfig.cast (𝔖.D'.reblock C.P.size.m₁ he₁).size_eq_N0)
          ((𝔖.cutForm (logForm (U.extend 1).toConfig (𝔖.flowConfig hG Z (I q₀) s (g q₀)))).cast
            (𝔖.D'.reblock C.P.size.m₁ he₁).size_eq_N0)
          ((𝔖.cutCurrent hG (𝔖.flowConfig hG Z (I q₀) s (g q₀))).cast
            (𝔖.D'.reblock C.P.size.m₁ he₁).size_eq_N0) α₁ β γ →
      (∀ b ∈ bondsIn 𝔖.X,
        AnalyticAt ℂ (fun q ↦ (𝔖.flowConfig hG Z (I q) s (g q) b.1 b.2 : Mat)) q₀) ∧
      ∀ x ∈ 𝔖.Y, AnalyticAt ℂ
        (fun q ↦ (𝔖.stepGauge hG he₁ (U.extend 1).toConfig Z 𝔨 (I q) h s (g q) x : Mat)) q₀ := by
  obtain ⟨ϑ₁, hϑ₁, hstep⟩ :=
    exists_stepForm_eq_lift (N := N) hr hG hL hK hν₀ hν₁ hνr hνb (ϑk := ϑk) hϑk
  obtain ⟨c₀, hc₀, hΛ⟩ := exists_analyticAt_moveGaugeDeriv (N := N) G hL
  refine ⟨min ϑ₁ (min c₀ (1 / 8)), by positivity, ?_⟩
  intro S e e' he he' R R' _ 𝔖 hSL hR' hsize he₁ heM₁ hsupp t ht htϑ U hU Z hZ Cm 𝔨 h𝔨 𝓔 _ _ q₀ I g s h
    τ δ m α₁ β γ hs hτ hhol hg hev hops
  obtain rfl := hSL
  simp only [le_min_iff] at htϑ hs hτ
  -- the sizes
  have hMc : K.R₂ * K.M₁ ≤ S.L ^ e' :=
    (Nat.mul_le_mul_right K.M₁ (Nat.le_mul_of_pos_left K.R₂ S.L_pos)).trans hsize
  have hfit : K.Fits 𝔖.D' :=
    { L_eq := rfl
      eM₁_le := K.eM₁_le_of_mul_le hMc
      R₂_mul_le := hMc.trans (Nat.le_mul_of_pos_left _ (by omega))
      ten_mul_lt := K.ten_mul_lt_of_mul_le hMc he' }
  have hR₂ : 5 < K.R₂ := by have := K.twentyOne_mul_le_R₂; have := K.M₁_pos; omega
  have H := hK.minimiserHyp hfit hsupp.toSupport
  have hcol : 𝔖.D'.HasCollar 𝔖.Y := H.hasCollar
  have hRM := H.two_mul_L_le
  have hwide₀ : 𝔖.D'.toSeqDom.IsWide (S.toTorus 𝔖.Y) := hsupp.toSupport.isWide hR₂
  have hwide : (𝔖.D'.reblock C.P.size.m₁ he₁).toSeqDom.IsWide (S.toTorus 𝔖.Y) := hwide₀
  have hRM₁ : 2 * S.L ≤ (𝔖.D'.reblock C.P.size.m₁ he₁).toSeqDom.R *
      S.L ^ (𝔖.D'.reblock C.P.size.m₁ he₁).toSeqDom.mM :=
    hRM.trans_eq (DomainSeq.reblock_mul_pow S he₁ R').symm
  have hYX : bondsIn 𝔖.Y ⊆ bondsIn 𝔖.X := bondsIn_mono 𝔖.Y_subset_X
  have hcells (i : ℕ) (hi : i ≤ S.k) (b : Fin 4 × Site (S.cellNum i)) (hb : b ∈ 𝔖.D'.layerBonds i hi)
      (hbY : b ∈ S.bondsWithin i hi 𝔖.Y) : bondsIn (S.bondCells hi b) ⊆ bondsIn 𝔖.X :=
    (bondsIn_mono (H.containsLayerBlocks i hi b hb (Scales.mem_bondsWithin.1 hbY).1
      (Scales.mem_bondsWithin.1 hbY).2)).trans hYX
  -- the facts at the states near `q₀`
  have hfacts : ∀ᶠ q in 𝓝 q₀, _ := hev.mono fun q ⟨⟨τ₀, hτ₀, hI⟩, hsrc, hW⟩ ↦
    hstep 𝔖 rfl hR' hsize he₁ hsupp ht htϑ.1 hU hZ hI (hτ₀.trans (min_le_left _ _)) hsrc hs.1 hτ.1 hW
  obtain ⟨hdef₀, hmove₀, hdefM, hpair, hVeq, -, -⟩ := hfacts.self_of_nhds
  obtain ⟨-, -, hW₀⟩ := hev.self_of_nhds
  -- the data at `s`
  have hdata (i : ℕ) (hi : i ≤ S.k) (b : Fin 4 × Site (S.cellNum i)) (hb : b ∈ 𝔖.D'.layerBonds i hi)
      (hbY : b ∈ S.bondsWithin i hi 𝔖.Y) :
      AnalyticAt ℂ (fun p : 𝓔 × ℂ ↦ ((I p.1).dataAt (s + p.2) i b.1 b.2 : Mat)) (q₀, 0) := by
    refine FlowArgument.analyticAt_dataAt (I := fun p : 𝓔 × ℂ ↦ I p.1) (s := fun p : 𝓔 × ℂ ↦ s + p.2)
      hi ((hhol.exponent i hi b hb hbY).comp_of_eq (f := fun p : 𝓔 × ℂ ↦ p.1) analyticAt_fst rfl)
      (analyticAt_const.fun_add analyticAt_snd) ?_ (fun b' hb' ↦ ?_) fun b' hb' ↦ ?_
    · rw [add_zero]
      exact hdef₀ i hi b hb hbY
    · exact (hhol.move b' (hcells i hi b hb hbY hb')).comp_of_eq (f := fun p : 𝓔 × ℂ ↦ p.1)
        analyticAt_fst rfl
    · exact (hhol.config b' (hcells i hi b hb hbY hb')).comp_of_eq (f := fun p : 𝓔 × ℂ ↦ p.1)
        analyticAt_fst rfl
  have hdata₀ (i : ℕ) (hi : i ≤ S.k) (b : Fin 4 × Site (S.cellNum i)) (hb : b ∈ 𝔖.D'.layerBonds i hi)
      (hbY : b ∈ S.bondsWithin i hi 𝔖.Y) :
      AnalyticAt ℂ (fun q ↦ ((I q).dataAt s i b.1 b.2 : Mat)) q₀ := by
    have h₁ := (hdata i hi b hb hbY).comp_of_eq (f := fun q : 𝓔 ↦ (q, (0 : ℂ)))
      (analyticAt_id.prod analyticAt_const) rfl
    refine h₁.congr (.of_forall fun q ↦ ?_)
    simp only [Function.comp_apply, add_zero]
  -- the configuration
  have hWan : ∀ b ∈ bondsIn 𝔖.X,
      AnalyticAt ℂ (fun q ↦ (𝔖.flowConfig hG Z (I q) s (g q) b.1 b.2 : Mat)) q₀ := by
    intro b hb
    by_cases hbY : b ∈ bondsIn 𝔖.Y
    · obtain ⟨h₁, h₂⟩ := mem_bondsIn.1 hbY
      have h₃ := DomainSeq.analyticAt_minimiserAt (V := fun q ↦ (I q).dataAt s) hcol hdefM hdata₀ hbY
      refine (((hg b.2 h₁).fun_mul h₃).fun_mul (hg (b.2 + unit S.size b.1) h₂).val_units_inv).congr
        (.of_forall fun q ↦ ?_)
      have h₄ : 𝔖.flowConfig hG Z (I q) s (g q) b.1 b.2 =
          g q b.2 * 𝔖.D'.minimiserAt hG 𝔖.Y Z ((I q).dataAt s) b.1 b.2 *
            (g q (b.2 + unit S.size b.1))⁻¹ := ite_eq_left hbY
      beta_reduce
      rw [h₄, Units.val_mul, Units.val_mul]
    · have h₂ : AnalyticAt ℂ
          (fun q ↦ (Complex.I * (S.spacing 0 : ℂ)) • (s • (I q).move b.1 b.2)) q₀ :=
        (hhol.move b hb).fun_const_smul.fun_const_smul
      refine ((analyticAt_expU_family h₂).fun_mul (hhol.config b hb)).congr (.of_forall fun q ↦ ?_)
      have h₄ : 𝔖.flowConfig hG Z (I q) s (g q) b.1 b.2 =
          expU ((Complex.I * (S.spacing 0 : ℂ)) • (s • (I q).move b.1 b.2)) * (I q).config b.1 b.2 :=
        ite_eq_right hbY
      beta_reduce
      rw [h₄, Units.val_mul]
  refine ⟨hWan, ?_⟩
  -- the form of the configuration over the reference field
  have ha : 0 < S.spacing 0 := S.spacing_pos 0
  have hAs {q : 𝓔} (hW : IsBaseRep 𝔖 hG ν.βd τ (U.extend 1).toConfig
      (logForm (U.extend 1).toConfig (𝔖.flowConfig hG Z (I q) s (g q)))
      (𝔖.flowConfig hG Z (I q) s (g q))) (x : Site S.size) (hx : x ∈ 𝔖.Y) (μ : Fin 4) :
      𝔖.D'.spacingAt x *
        ‖logForm (U.extend 1).toConfig (𝔖.flowConfig hG Z (I q) s (g q)) μ x‖ ≤ τ :=
    (mul_le_mul_of_nonneg_right (𝔖.spacingAt_le x) (norm_nonneg _)).trans
      ((mul_norm_le_unitNorm (𝔖.D.spacingAt_pos x).le μ).trans (hW.unitNorm_le x hx))
  have hAan : ∀ b ∈ bondsIn 𝔖.Y, AnalyticAt ℂ
      (fun q ↦ logForm (U.extend 1).toConfig (𝔖.flowConfig hG Z (I q) s (g q)) b.1 b.2) q₀ := by
    intro b hb
    refine analyticAt_logForm (U := fun _ ↦ (U.extend 1).toConfig) analyticAt_const (hWan b (hYX hb)) ?_
    have h₁ := hW₀.eq b (hYX hb)
    obtain ⟨B, hB⟩ : ∃ B : Mat,
      B = logForm (U.extend 1).toConfig (𝔖.flowConfig hG Z (I q₀) s (g q₀)) b.1 b.2 := ⟨_, rfl⟩
    have h₂ : 𝔖.flowConfig hG Z (I q₀) s (g q₀) b.1 b.2 * ((U.extend 1).toConfig b.1 b.2)⁻¹ =
        expU (Complex.I • ((S.spacing 0 : ℂ) • B)) := by
      rw [h₁, hB]
      change expU ((Complex.I * (S.spacing 0 : ℂ)) • _) * (U.extend 1).toConfig b.1 b.2 * _ = _
      rw [mul_inv_cancel_right, smul_smul]
    have h₃ : ‖(S.spacing 0 : ℂ) • B‖ ≤ τ := by
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg ha.le, hB]
      exact (mul_le_mul_of_nonneg_right (S.spacing_monotone (Nat.zero_le _)) (norm_nonneg _)).trans
        (hAs hW₀ b.2 (mem_bondsIn.1 hb).1 b.1)
    rw [h₂]
    exact (norm_expU_I_smul_sub_one_le_two_mul (h₃.trans (hτ.2.2.trans (by norm_num)))).trans_lt
      (by linarith only [h₃, hτ.2.2])
  -- the transformation at the points of the blocks
  have hpoint : ∀ x ∈ 𝔖.Y, AnalyticAt ℂ
      (fun q ↦ 𝔖.stepPoint hG he₁ (U.extend 1).toConfig Z (I q) s (g q) x) q₀ := by
    intro x hx
    have h₁ := hΛ 𝔖 rfl hRM hcol he₁ ht htϑ.2.1 (hG := hG) hU (q₀ := q₀)
      (A := fun q ↦ logForm (U.extend 1).toConfig (𝔖.flowConfig hG Z (I q) s (g q)))
      (K := fun q ↦ (I q).move)
      (hev.mono fun q hq x hx μ ↦ (hAs hq.2.2 x hx μ).trans hτ.2.1) hAan
      (fun b hb ↦ hhol.move b (hYX hb)) x hx
    have h₂ : AnalyticAt ℂ (fun q ↦ (((g q x)⁻¹)⁻¹ : (Mat)ˣ).val) q₀ := by
      simp only [inv_inv]; exact hg x hx
    exact Ad_family_analyticAt (W := fun q ↦ (g q x)⁻¹) (hg x hx).val_units_inv h₂ h₁.fun_neg
  -- the datum
  have hdatum : ∀ c ∈ retainedLayerBonds (𝔖.D'.reblock C.P.size.m₁ he₁).toSeqDom (S.toTorus 𝔖.Y),
      AnalyticAt ℂ (fun q ↦ 𝔖.stepDatum hG he₁ (U.extend 1).toConfig Z (I q) s (g q) c) q₀ := by
    intro c hc
    have hlayer (c : LBond (𝔖.D'.reblock C.P.size.m₁ he₁).toSeqDom)
        (hc : c ∈ retainedLayerBonds (𝔖.D'.reblock C.P.size.m₁ he₁).toSeqDom (S.toTorus 𝔖.Y)) :
        AnalyticAt ℂ (fun p : 𝓔 × ℂ ↦ (((I p.1).dataAt (s + p.2)).toLayer
          (𝔖.D'.reblock C.P.size.m₁ he₁) c : Mat)) (q₀, 0) :=
      hdata c.scale c.2.1 (c.1.2.2, (𝔖.D'.reblock C.P.size.m₁ he₁).lbondSite c)
        ((𝔖.D'.reblock C.P.size.m₁ he₁).mem_layerBonds_lbondSite c)
        (DomainSeq.mem_retainedLayerBonds_toTorus_iff.1 hc)
    have hlayer₀ (c : LBond (𝔖.D'.reblock C.P.size.m₁ he₁).toSeqDom)
        (hc : c ∈ retainedLayerBonds (𝔖.D'.reblock C.P.size.m₁ he₁).toSeqDom (S.toTorus 𝔖.Y)) :
        AnalyticAt ℂ (fun p : 𝓔 × ℂ ↦ (((I p.1).dataAt s).toLayer
          (𝔖.D'.reblock C.P.size.m₁ he₁) c : Mat)) (q₀, 0) :=
      (hdata₀ c.scale c.2.1 (c.1.2.2, (𝔖.D'.reblock C.P.size.m₁ he₁).lbondSite c)
        ((𝔖.D'.reblock C.P.size.m₁ he₁).mem_layerBonds_lbondSite c)
        (DomainSeq.mem_retainedLayerBonds_toTorus_iff.1 hc)).comp_of_eq
          (f := fun p : 𝓔 × ℂ ↦ p.1) analyticAt_fst rfl
    refine (𝔖.analyticAt_deriv_dataConstraint hcol he₁ hRM₁ hwide hpair
      (D := fun q σ ↦ (I q).dataAt (s + σ)) (D₀ := fun q ↦ (I q).dataAt s) (g := g)
      (n := fun q x ↦ 𝔖.stepPoint hG he₁ (U.extend 1).toConfig Z (I q) s (g q) x)
      (congrArg (I q₀).dataAt (add_zero s)) hVeq hlayer hlayer₀ hg hpoint hc).congr (.of_forall fun q ↦ ?_)
    rfl
  -- the form of the step
  have hform (μ : Fin 4) (x : Site S.size) : AnalyticAt ℂ (fun q ↦ Form1.restrictOn (· ∈ 𝔖.Y)
      (𝔖.stepForm hG he₁ (U.extend 1).toConfig Z (I q) s (g q)) μ x) q₀ := by
    have h₁ := 𝔖.analyticAt_lift (hG := hG) he₁ (U := (U.extend 1).toConfig)
      (A := fun q ↦ logForm (U.extend 1).toConfig (𝔖.flowConfig hG Z (I q) s (g q)))
      (W := fun q ↦ 𝔖.flowConfig hG Z (I q) s (g q))
      (d := fun q ↦ 𝔖.stepDatum hG he₁ (U.extend 1).toConfig Z (I q) s (g q)) hops hAan hWan hdatum μ x
    refine h₁.congr ?_
    filter_upwards [hfacts] with q hq
    exact (congrFun (congrFun hq.2.2.2.2.2.2 μ) x).symm
  -- the function `κ`
  have hκ := h𝔨.analyticAt (V := fun q ↦ (I q).dataAt s) (g := g)
    (K := fun q ↦ Form1.restrictOn (· ∈ 𝔖.Y)
      (𝔖.stepForm hG he₁ (U.extend 1).toConfig Z (I q) s (g q))) (q₀ := q₀) hmove₀
    (fun i hi b hb ↦ hdata₀ i hi b (Finset.mem_inter.1 hb).1 (Finset.mem_inter.1 hb).2) hg
    (fun b _ ↦ hform b.1 b.2)
  intro x hx
  have h₁ : AnalyticAt ℂ (fun q ↦ h • ((-Complex.I) • 𝔨 ((I q).dataAt s) (g q)
      (Form1.restrictOn (· ∈ 𝔖.Y) (𝔖.stepForm hG he₁ (U.extend 1).toConfig Z (I q) s (g q))) x)) q₀ :=
    (hκ x).fun_const_smul.fun_const_smul
  have h₂ : AnalyticAt ℂ (fun q ↦ h • ((-Complex.I) • 𝔖.stepPoint hG he₁ (U.extend 1).toConfig Z (I q) s
      (g q) (bc 𝔖.D'.toDomSeq x))) q₀ :=
    (hpoint _ (hcol.bc_mem hx)).fun_const_smul.fun_const_smul
  refine (((analyticAt_expU_family h₁).fun_mul (hg x hx)).fun_mul (analyticAt_expU_family h₂)).congr
    (.of_forall fun q ↦ ?_)
  beta_reduce
  rw [stepGauge, Units.val_mul, Units.val_mul]

end CoreLean.WilsonLoop.LocalisedSetting
