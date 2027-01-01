module

public import CoreLean.WilsonLoop.Core.BaseOperatorsPairData
public import CoreLean.WilsonLoop.Core.CentredMinimiserGauge
public import CoreLean.WilsonLoop.Core.CollarFlow
public import CoreLean.WilsonLoop.Core.ConstraintFieldDerivative
public import CoreLean.WilsonLoop.Core.FrameChartsSetting
public import CoreLean.WilsonLoop.Core.LocalisedOperators
public import CoreLean.WilsonLoop.Core.MinimiserAtReferenceCentre
public import CoreLean.WilsonLoop.Core.MinimiserDataCurve
public import CoreLean.WilsonLoop.Core.MinimiserDerivativeInputs
public import CoreLean.WilsonLoop.Core.MinimiserFrameDerivative
public import CoreLean.WilsonLoop.Core.RealRowReblock
public import CoreLean.WilsonLoop.Core.ReferenceCentreRegular

/-!
# The derivative of a minimiser along its data

Core, `eq:flow-derivative`: let `W = U_{Y'}(𝖣₀)^g` be a base, with a complex gauge transformation
`g`.  Along a curve `𝖣_σ` of data the derivative of `U_{Y'}(𝖣_σ)^g` at `σ = 0`, multiplied by
`W⁻¹`, is `ia₀(H₁𝔡 - D_Wκ)`.  Here `𝔡` is the derivative of the constraint field of the data
`𝖣_σ^g` relative to those of `W`, and `H₁` is the lift at the pair `(W, J(W))`.

## Main definitions

* `CoreLean.WilsonLoop.LocalisedSetting.dataConstraint`: the constraint field of two maps of data on
  the layers of the localised sequence.
* `CoreLean.WilsonLoop.LocalisedSetting.lift`: the lift `H₁` at a pair, on the fine lattice of the
  scales.
* `CoreLean.WilsonLoop.LocalisedSetting.IsGaugeFunction`: the function `κ` of the data, the gauge
  transformation and the lift, with the formula for the derivative.

## Main statements

* `CoreLean.WilsonLoop.LocalisedSetting.exists_isGaugeFunction`.

## References

* Core `lem:complex-minimisers`, `eq:flow-derivative`.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean.WilsonLoop

open SequenceAverages SequenceIndex SequenceOperators SmallFieldBlocks WalkLocal BlockFormDirichlet
  PairConcrete RetainedVariational Blocks Filter

variable {N : ℕ} {G : GaugeGroup N} {S : Scales} {e e' : ℕ} {he : e ≤ S.mT} {he' : e' ≤ S.mT}
  {R R' : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

namespace LocalisedSetting

/-- **The constraint field `𝖻(𝖣, 𝖵)`** (Core, `eq:constraint-field`) of two maps of data on the
bonds of the layers of the localised sequence, with the mean transports. -/
def dataConstraint [NeZero R'] (𝔖 : LocalisedSetting he R he' R') {e₁ : ℕ} (he₁ : e₁ ≤ e')
    (V V₀ : ComplexData N S) : LBond (𝔖.D'.reblock e₁ he₁).toSeqDom → Mat :=
  RetainedGauge.constraintField (𝔖.D'.reblock e₁ he₁).toSeqDom .mean
    (V.toLayer (𝔖.D'.reblock e₁ he₁)) (V₀.toLayer (𝔖.D'.reblock e₁ he₁))

/-- **The lift `H₁μ` at a pair** (Core, `def:landau-operators`(iv)), in a localised setting whose
sequence has been given the block size `L^{e₁}`, on the fine lattice of the scales.  The pair is
that of the gauge field `U`, the form `A` of the base and the current of the configuration `W`. -/
def lift [NeZero N] [NeZero R'] (𝔖 : LocalisedSetting he R he' R') (hG : G.LieInput) {e₁ : ℕ}
    (he₁ : e₁ ≤ e') (U : Config N S.size) (A : Form1 N S.size) (W : Config N S.size)
    (μ : LBond (𝔖.D'.reblock e₁ he₁).toSeqDom → Mat) : Form1 N S.size :=
  (dirichletH1 (S := (𝔖.D'.reblock e₁ he₁).toSeqDom) hG (S.toTorus 𝔖.Y)
    (AverageHolo.moveC (U.cast (𝔖.D'.reblock e₁ he₁).size_eq_N0)
      ((𝔖.cutForm A).cast (𝔖.D'.reblock e₁ he₁).size_eq_N0))
    ((𝔖.cutCurrent hG W).cast (𝔖.D'.reblock e₁ he₁).size_eq_N0) μ).cast
      (𝔖.D'.reblock e₁ he₁).size_eq_N0.symm

/-- **The gauge function of the derivative of a minimiser** (Core, `eq:flow-derivative`), at the
centre `Z` of the reference field `U`, with the constants `C` of the operators and the numbers `ϑ`
and `Cm`: a function `𝔨` of the data, of a gauge transformation, and of a form, with the following
properties.

Let `𝖣₀` be data within `ϑ` of those of the centre, `g` a complex gauge transformation with
`‖Ad_{g(x)}^{±1}‖ ≤ 3` on `Y'`, and `W = U_{Y'}(𝖣₀)^g` a base with a constant `τ ≤ ϑ` at which the
operators exist.  Let `𝖣_σ` be a curve of data which passes through `𝖣₀`, has values in `G^c` near
`σ = 0`, and is differentiable at `σ = 0`, and let `𝔡` be the derivative of the constraint field of
`𝖣_σ^g` relative to `𝖣₀^g`.  Then on the bonds of `Y'` the derivative of `U_{Y'}(𝖣_σ)^g` at `σ = 0`
is `ia₀(H₁𝔡 - D_Wκ)W` with `κ = 𝔨(𝖣₀, g, H₁𝔡)`.  The function `κ` has values in `𝔤^c`, vanishes at
the sites outside `Ω'₁`, and is at most `Cm b(y)‖H₁𝔡‖_{∞,Δ'(y)}` on a block `Δ'(y)`.  If `𝖣₀`, `g`
and `𝔡` are real, then `H₁𝔡` has values in `𝔤`.

The function `𝔨` is holomorphic in the parameters on which its arguments depend holomorphically, and
it has values in `𝔤` at real arguments. -/
structure IsGaugeFunction [NeZero N] [CompactSpace G.carrier] [NeZero R'] {L : ℕ}
    (𝔖 : LocalisedSetting he R he' R') (hG : G.LieInput) (C : BaseConstants N L) (ν : FlowNumbers)
    (he₁ : C.P.size.m₁ ≤ e') (ϑ Cm : ℝ) (U : SupportField G 𝔖.X) (Z : MinimiserCentre G S)
    (𝔨 : ComplexData N S → (Site S.size → (Matrix (Fin N) (Fin N) ℂ)ˣ) → Form1 N S.size →
      Site S.size → Matrix (Fin N) (Fin N) ℂ) : Prop where
  derivative : ∀ {τ : ℝ}, 0 ≤ τ → τ ≤ ϑ → ∀ {V₀ : ComplexData N S},
    (∀ i (hi : i ≤ S.k), G.IsMoveOn (𝔖.D'.layerBonds i hi ∩ S.bondsWithin i hi 𝔖.Y)
      (Z.data.toComplex i) ϑ (V₀ i)) →
    ∀ {g : Site S.size → (Matrix (Fin N) (Fin N) ℂ)ˣ}, (∀ x ∈ 𝔖.Y, g x ∈ G.complexified) →
    (∀ x ∈ 𝔖.Y, ∀ X : Matrix (Fin N) (Fin N) ℂ,
      ‖Ad (g x) X‖ ≤ 3 * ‖X‖ ∧ ‖Ad (g x)⁻¹ X‖ ≤ 3 * ‖X‖) →
    ∀ {A : Form1 N S.size} {W : Config N S.size},
    IsBaseRep 𝔖 hG ν.βd τ (U.extend 1).toConfig A W →
    EqOnBondsIn 𝔖.Y W ((𝔖.D'.minimiserAt hG 𝔖.Y Z V₀).gauge g) →
    HasBaseOperators hG C (𝔖.D'.reblock C.P.size.m₁ he₁).toSeqDom (S.toTorus 𝔖.Y)
      ((U.extend 1).toConfig.cast (𝔖.D'.reblock C.P.size.m₁ he₁).size_eq_N0)
      ((𝔖.cutForm A).cast (𝔖.D'.reblock C.P.size.m₁ he₁).size_eq_N0)
      ((𝔖.cutCurrent hG W).cast (𝔖.D'.reblock C.P.size.m₁ he₁).size_eq_N0)
      (3 * τ) ((1 + ν.βd) / 2) τ →
    ∀ {V : ℂ → ComplexData N S}, V 0 = V₀ →
    (∀ i (hi : i ≤ S.k), ∀ b ∈ 𝔖.D'.layerBonds i hi ∩ S.bondsWithin i hi 𝔖.Y,
      DifferentiableAt ℂ (fun σ ↦ (V σ i b.1 b.2 : Matrix (Fin N) (Fin N) ℂ)) 0) →
    (∀ᶠ σ in 𝓝 (0 : ℂ), ∀ i (hi : i ≤ S.k),
      ∀ b ∈ 𝔖.D'.layerBonds i hi ∩ S.bondsWithin i hi 𝔖.Y, V σ i b.1 b.2 ∈ G.complexified) →
    ∀ {d : LBond (𝔖.D'.reblock C.P.size.m₁ he₁).toSeqDom → Matrix (Fin N) (Fin N) ℂ},
    (∀ c ∈ retainedLayerBonds (𝔖.D'.reblock C.P.size.m₁ he₁).toSeqDom (S.toTorus 𝔖.Y),
      HasDerivAt (fun σ ↦ 𝔖.dataConstraint he₁ ((V σ).gauge (𝔖.D'.cellGauge g))
        (V₀.gauge (𝔖.D'.cellGauge g)) c) (d c) 0) →
    ∀ {κ : Site S.size → Matrix (Fin N) (Fin N) ℂ},
    κ = 𝔨 V₀ g (𝔖.lift hG he₁ (U.extend 1).toConfig A W d) →
    (∀ x, κ x ∈ G.lieC) ∧ (∀ x, x ∉ 𝔖.D'.Ω 1 → κ x = 0) ∧
    (∀ x ∈ 𝔖.Y, ∀ m : ℝ, 0 ≤ m →
      (∀ b ∈ bondsIn 𝔖.Y, bc 𝔖.D'.toDomSeq b.2 = bc 𝔖.D'.toDomSeq x →
        ‖𝔖.lift hG he₁ (U.extend 1).toConfig A W d b.1 b.2‖ ≤ m) →
      ‖κ x‖ ≤ Cm * 𝔖.D'.spacingAt x * m) ∧
    ((∀ i (hi : i ≤ S.k), ∀ b ∈ 𝔖.D'.layerBonds i hi ∩ S.bondsWithin i hi 𝔖.Y,
        V₀ i b.1 b.2 ∈ G.carrier) → (∀ x ∈ 𝔖.Y, g x ∈ G.carrier) →
      (∀ c ∈ retainedLayerBonds (𝔖.D'.reblock C.P.size.m₁ he₁).toSeqDom (S.toTorus 𝔖.Y),
        d c ∈ G.lie) →
      ∀ μ x, 𝔖.lift hG he₁ (U.extend 1).toConfig A W d μ x ∈ G.lie) ∧
    ∀ b ∈ bondsIn 𝔖.Y,
      HasDerivAt (fun σ ↦ (((𝔖.D'.minimiserAt hG 𝔖.Y Z (V σ)).gauge g) b.1 b.2 :
          Matrix (Fin N) (Fin N) ℂ))
        ((Complex.I * (S.spacing 0 : ℂ)) •
          (𝔖.lift hG he₁ (U.extend 1).toConfig A W d b.1 b.2 -
            D0 (S.spacing 0 : ℂ) W κ b.1 b.2) *
          (W b.1 b.2 : Matrix (Fin N) (Fin N) ℂ)) 0
  analyticAt : ∀ {𝓔 : Type} [NormedAddCommGroup 𝓔] [NormedSpace ℂ 𝓔] {V : 𝓔 → ComplexData N S}
    {g : 𝓔 → Site S.size → (Matrix (Fin N) (Fin N) ℂ)ˣ} {K : 𝓔 → Form1 N S.size} {q₀ : 𝓔},
    (∀ i (hi : i ≤ S.k), G.IsMoveOn (𝔖.D'.layerBonds i hi ∩ S.bondsWithin i hi 𝔖.Y)
      (Z.data.toComplex i) ϑ (V q₀ i)) →
    (∀ i (hi : i ≤ S.k), ∀ b ∈ 𝔖.D'.layerBonds i hi ∩ S.bondsWithin i hi 𝔖.Y,
      AnalyticAt ℂ (fun q ↦ (V q i b.1 b.2 : Matrix (Fin N) (Fin N) ℂ)) q₀) →
    (∀ x ∈ 𝔖.Y, AnalyticAt ℂ (fun q ↦ (g q x : Matrix (Fin N) (Fin N) ℂ)) q₀) →
    (∀ b ∈ bondsIn 𝔖.Y, AnalyticAt ℂ (fun q ↦ K q b.1 b.2) q₀) →
    ∀ x, AnalyticAt ℂ (fun q ↦ 𝔨 (V q) (g q) (K q) x) q₀
  mem_lie : ∀ {V₀ : ComplexData N S} {g : Site S.size → (Matrix (Fin N) (Fin N) ℂ)ˣ}
    {K : Form1 N S.size},
    (∀ i (hi : i ≤ S.k), G.IsMoveOn (𝔖.D'.layerBonds i hi ∩ S.bondsWithin i hi 𝔖.Y)
      (Z.data.toComplex i) ϑ (V₀ i)) →
    (∀ i (hi : i ≤ S.k), ∀ b ∈ 𝔖.D'.layerBonds i hi ∩ S.bondsWithin i hi 𝔖.Y,
      V₀ i b.1 b.2 ∈ G.carrier) →
    (∀ x ∈ 𝔖.Y, g x ∈ G.carrier) → (∀ b ∈ bondsIn 𝔖.Y, K b.1 b.2 ∈ G.lie) →
    ∀ x, 𝔨 V₀ g K x ∈ G.lie

/-- **The derivative of a minimiser along its data** (Core, `eq:flow-derivative`).  For the
constants `C` of the operators and numbers `K` of the minimiser with a large block size, for which
the moved minimiser has the background field of `thm:background-field` with the numbers `Kd`, there
are a threshold `ϑ > 0` and a constant `Cm` with the following property.  Let a localised setting
have a support of `K` and contain the sites within `M_c a_i` of `Y' ∩ Ω_i` (the condition (G2)), and
let `U` be a reference field with a constant `t ≤ ϑ` and `Z` its centre.  Then there is a gauge
function `𝔨` of the derivative at this centre. -/
theorem exists_isGaugeFunction [NeZero N] [CompactSpace G.carrier]
    [ConnectedSpace G.carrier] {r : ℝ} (hr : G.IsLogRadius r) (hG : G.LieInput) {L : ℕ}
    (hL : 3 ≤ L) (hodd : Odd L) (C : BaseConstants N L) :
    ∃ n₁ : ℕ, ∀ {K : MinimiserConstants G r L}, K.IsMinimalOrbit hr hG →
      ∀ {Kd : BackgroundFieldNumbers}, HasSupportMovedMinimiser K hr hG Kd → n₁ ≤ K.eM₁ →
      ∀ {ν : FlowNumbers}, ν.a₀v = K.a₀v → ν.a₁v = K.a₁v → 0 < ν.radius → 0 ≤ ν.bound →
    ∃ ϑ Cm : ℝ, 0 < ϑ ∧ 0 ≤ Cm ∧
      ∀ {S : Scales} {e e' : ℕ} {he : e ≤ S.mT} {he' : e' ≤ S.mT} {R R' : ℕ} [NeZero R'],
      ∀ (𝔖 : LocalisedSetting he R he' R'), S.L = L → 27 ≤ R' → L * K.R₂ * K.M₁ ≤ S.L ^ e' →
      ∀ (he₁ : C.P.size.m₁ ≤ e'),
      ∀ {heM₁ : K.eM₁ ≤ S.mT + S.k}, 𝔖.IsSupport K.eM₁ heM₁ K.R₂ →
        (∀ i, ∀ x ∈ 𝔖.Y, x ∈ 𝔖.D.Ω i → ∀ y, dinf y x ≤ S.L ^ e' * S.L ^ i → y ∈ 𝔖.X) →
      ∀ {t : ℝ}, 0 ≤ t → t ≤ ϑ → ∀ {U : SupportField G 𝔖.X}, IsReferenceField 𝔖 hG t U →
      ∀ {Z : MinimiserCentre G S}, 𝔖.IsReferenceCentre hr hG ν U Z →
      ∃ 𝔨, 𝔖.IsGaugeFunction hG C ν he₁ ϑ Cm U Z 𝔨 := by
  obtain ⟨m₁, n₁, C₁, hmM, hm₂, hmn, hC₁, hcentre⟩ :=
    exists_isContinuedAt_centre (G := G) hr hG hL hodd C.P.size.m₁
  obtain ⟨cG, hcG, hframe⟩ := exists_frameCharts G hG hL
  obtain ⟨ε₁, r₁, hε₁, hr₁, hdata⟩ := exists_eq_Ad_dataDeriv G hL
  obtain ⟨c₂, hc₂, hc₂', hcurve⟩ := DomainSeq.exists_hasDerivAt_centredRows G hG
  have hL₀ : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  refine ⟨n₁, ?_⟩
  intro K hK Kd hS hKn ν hν₀ hν₁ hνr hνb
  obtain ⟨a, ϑ₁, r', ha, haK, hϑ₁, hr', hr'C, hmain⟩ := hcentre hK hS hKn
  have hB₆ := Kd.B₆_nonneg
  obtain ⟨ε₀, hε₀⟩ : ∃ ε₀ : ℝ, ε₀ = min ε₁ (cG / (L : ℝ) ^ 2) := ⟨_, rfl⟩
  have hε₀p : 0 < ε₀ := by rw [hε₀]; positivity
  have hε₀₁ : ε₀ ≤ ε₁ := hε₀ ▸ min_le_left _ _
  have hε₀G : (L : ℝ) ^ 2 * ε₀ ≤ cG := (le_div_iff₀' (by positivity)).1 (hε₀ ▸ min_le_right _ _)
  obtain ⟨ϑ₂, s, hϑ₂, hs, hs₄, hsρ, hreg⟩ := exists_regular_and_minimiser_eq (G := G) hr hG hL hK
    (ε₀ := ε₀) (M := max ν.bound Kd.B₆) (ρm := min ν.radius r') hε₀p (hνb.trans (le_max_left _ _))
    (lt_min hνr hr')
  obtain ⟨ϑ, hϑ⟩ : ∃ ϑ : ℝ, ϑ = min (min (min ϑ₁ ϑ₂) (min (min c₂ (r / 4)) (s / 2)))
    (min (min (r₁ / 2) ε₀) (cG / (L * (Kd.B₆ + 3)))) := ⟨_, rfl⟩
  have hrp : 0 < r := hr.pos
  have hϑp : 0 < ϑ := by rw [hϑ]; positivity
  have hϑl := hϑ ▸ min_le_left (min (min ϑ₁ ϑ₂) (min (min c₂ (r / 4)) (s / 2)))
    (min (min (r₁ / 2) ε₀) (cG / (L * (Kd.B₆ + 3))))
  have hϑr := hϑ ▸ min_le_right (min (min ϑ₁ ϑ₂) (min (min c₂ (r / 4)) (s / 2)))
    (min (min (r₁ / 2) ε₀) (cG / (L * (Kd.B₆ + 3))))
  simp only [le_min_iff] at hϑl hϑr
  obtain ⟨⟨h₁, h₂⟩, ⟨h₃, h₃r⟩, h₄⟩ := hϑl
  obtain ⟨⟨h₅, h₆⟩, h₇⟩ := hϑr
  have h₇' : (L : ℝ) * ((Kd.B₆ + 3) * ϑ) ≤ cG := by
    rw [← mul_assoc]; exact (le_div_iff₀' (by positivity)).1 h₇
  refine ⟨ϑ, 36 * C₁, hϑp, by positivity, ?_⟩
  intro S e e' he he' R R' _ 𝔖 hSL hR' hsize he₁ heM₁ hsupp hG2 t ht htϑ U hU Z hZ
  obtain rfl := hSL
  -- the sizes
  have hL₁ : 1 < S.L := by omega
  have hMc : K.R₂ * K.M₁ ≤ S.L ^ e' :=
    (Nat.mul_le_mul_right K.M₁ (Nat.le_mul_of_pos_left K.R₂ S.L_pos)).trans hsize
  have hfit : K.Fits 𝔖.D' :=
    { L_eq := rfl
      eM₁_le := K.eM₁_le_of_mul_le hMc
      R₂_mul_le := hMc.trans (Nat.le_mul_of_pos_left _ (by omega))
      ten_mul_lt := K.ten_mul_lt_of_mul_le hMc he' }
  have hm₁K : m₁ ≤ K.eM₁ := hmn.trans hKn
  have he₁' : m₁ ≤ e' := hm₁K.trans hfit.eM₁_le
  have hmT : 2 ≤ S.mT := hm₂.trans (he₁'.trans he')
  have hR₂ : 5 < K.R₂ := by have := K.twentyOne_mul_le_R₂; omega
  have H := hK.minimiserHyp hfit hsupp.toSupport
  have hcolY : 𝔖.D'.HasCollar 𝔖.Y := H.hasCollar
  have hwide₀ : 𝔖.D'.toSeqDom.IsWide (S.toTorus 𝔖.Y) := hsupp.toSupport.isWide hR₂
  obtain ⟨hwide, hcol, -⟩ :=
    (hsupp.toSupport.mono (heM₁ := hm₁K.trans heM₁) hm₁K le_rfl).toSeqDom_reblock_conditions
      (he'' := hm₁K.trans heM₁) he₁' hR₂
  have hRM₀ := H.two_mul_L_le
  have hRM : 2 * S.L ≤
      (𝔖.D'.reblock m₁ he₁').toSeqDom.R * S.L ^ (𝔖.D'.reblock m₁ he₁').toSeqDom.mM :=
    hRM₀.trans_eq (DomainSeq.reblock_mul_pow S he₁' R').symm
  have hsz := (𝔖.D'.reblock m₁ he₁').size_eq_N0
  have hcells : RetainedBaseCells 𝔖.D'.toSeqDom m₁ := retained_base_cells he₁'
  have hcellsC : RetainedBaseCells 𝔖.D'.toSeqDom C.P.size.m₁ := retained_base_cells he₁
  -- the centre, with the continued field
  obtain ⟨F, hF⟩ : ∃ F : GField G S.size, F = 𝔖.continuedField U
    (axialMinimiser hr 𝔖.D' 𝔖.Y hG (TransportRule.mean S hr hG) K.a₀v K.a₁v Z.data) := ⟨_, rfl⟩
  have hFY : SupportField.restrict 𝔖.Y F =
      axialMinimiser hr 𝔖.D' 𝔖.Y hG (TransportRule.mean S hr hG) K.a₀v K.a₁v Z.data := by
    rw [hF]; exact SupportField.restrict_extend _ _
  have hZY : SupportField.restrict 𝔖.Y Z.field =
      axialMinimiser hr 𝔖.D' 𝔖.Y hG (TransportRule.mean S hr hG) K.a₀v K.a₁v Z.data := by
    rw [← hν₀, ← hν₁]; exact hZ.restrict_field
  have hZbase : 𝔖.D'.IsSupportBackgroundBase hG 𝔖.Y K.a₀v Z.data Z.field Z.radius Z.bound := by
    rw [← hν₀]; exact hZ.isBase
  have hUt := hU.mem_regularFields
  obtain ⟨-, hbase, hcont⟩ := hmain 𝔖 rfl hR' hsize he₁' hsupp hG2
    (regularFields_mono (htϑ.trans h₁) hUt) hZ.data_eq hF
  obtain ⟨-, hminreg, hdatareg, hmineq⟩ := hreg 𝔖 hfit hsupp
    (regularFields_mono (htϑ.trans h₂) hUt) hZ.data_eq
  have hsr' : s ≤ r' := hsρ.trans (min_le_right _ _)
  have hlog : (1 / 4 : ℝ) < Real.log 2 := by linarith only [Real.log_two_gt_d9]
  have hϑ₄ : ϑ ≤ 1 / 4 := h₃.trans hc₂'
  have hbody := DomainSeq.isLandauFamilyOn_cutBackgroundField hbase
  have hlevel := RetainedSmallField.level_size_all (𝔖.D'.reblock m₁ he₁').toSeqDom hmT
  -- the rows of data near the centre
  have hrowsC {V₀ : ComplexData N S} (hmove : ∀ i (hi : i ≤ S.k), G.IsMoveOn
      (𝔖.D'.layerBonds i hi ∩ S.bondsWithin i hi 𝔖.Y) (Z.data.toComplex i) ϑ (V₀ i)) :
      𝔖.D'.centredRows 𝔖.Y Z V₀ ∈ rowPolydiscC G (LBond 𝔖.D'.toSeqDom) ϑ :=
    DomainSeq.centredRows_mem_rowPolydiscC hG hϑp.le (hϑ₄.trans_lt hlog) hmove
  have hϑs : ϑ ≤ s := by linarith only [h₄, hs]
  have hrealMove {V₀ : ComplexData N S} (hmove : ∀ i (hi : i ≤ S.k), G.IsMoveOn
      (𝔖.D'.layerBonds i hi ∩ S.bondsWithin i hi 𝔖.Y) (Z.data.toComplex i) ϑ (V₀ i))
      (hV₀r : ∀ i (hi : i ≤ S.k), ∀ b ∈ 𝔖.D'.layerBonds i hi ∩ S.bondsWithin i hi 𝔖.Y,
        V₀ i b.1 b.2 ∈ G.carrier) :
      IsRealMove (S := (𝔖.D'.reblock m₁ he₁').toSeqDom) hG (S.toTorus 𝔖.Y) (F.toConfig.cast hsz)
        (𝔖.D'.cutBackgroundField hG 𝔖.Y Z.data F (Kd.Cd * a) Kd.B₆
          (𝔖.D'.centredRows 𝔖.Y Z V₀)) := by
    have hr₁ : 𝔖.D'.centredRows 𝔖.Y Z V₀ ∈ rowPolydisc G (LBond 𝔖.D'.toSeqDom) s := by
      have h := DomainSeq.eventually_centredRows_mem_rowPolydisc (D := 𝔖.D') (W := 𝔖.Y) (Z := Z)
        (t := ϑ) (s := s) hG hr hϑp.le hϑ₄ (by linarith only [h₃r, hrp]) (by linarith only [h₄, hs])
        (V := fun _ ↦ V₀) hmove (fun _ _ _ _ ↦ analyticAt_const) (.of_forall fun _ ↦ hV₀r)
      exact h.self_of_nhds
    exact (hcont _ ⟨(hrowsC hmove).1, ((hrowsC hmove).2.trans hϑs).trans hsr'⟩).2.2.2.1
      ⟨hr₁.1, hr₁.2.trans hsr'⟩
  -- the gauge function
  classical
  obtain ⟨gN', hgN'd⟩ : ∃ gN' : (Site S.size → (Matrix (Fin N) (Fin N) ℂ)ˣ) →
      Site (SequenceAverages.N0 (𝔖.D'.reblock m₁ he₁').toSeqDom) → (Matrix (Fin N) (Fin N) ℂ)ˣ,
    gN' = fun g x ↦ if x.cast hsz.symm ∈ 𝔖.Y then g (x.cast hsz.symm) else 1 := ⟨_, rfl⟩
  obtain ⟨KN, hKN⟩ : ∃ KN : Form1 N S.size →
      Form1 N (SequenceAverages.N0 (𝔖.D'.reblock m₁ he₁').toSeqDom),
    KN = fun K μ x ↦ if (μ, x.cast hsz.symm) ∈ bondsIn 𝔖.Y then K μ (x.cast hsz.symm) else 0 :=
    ⟨_, rfl⟩
  refine ⟨fun V₀ g K x ↦ moveGaugeFunction (𝔖.D'.reblock m₁ he₁').toSeqDom (F.toConfig.cast hsz)
    (𝔖.D'.cutBackgroundField hG 𝔖.Y Z.data F (Kd.Cd * a) Kd.B₆ (𝔖.D'.centredRows 𝔖.Y Z V₀))
    (gN' g) (KN K) (x.cast hsz), ?_, ?_, ?_⟩
  rotate_left
  · -- the function is holomorphic
    intro 𝓔 _ _ V g K q₀ hmove hV hg hK x
    have hq := hrowsC hmove
    have hcharts := (hcont (𝔖.D'.centredRows 𝔖.Y Z (V q₀))
      ⟨hq.1, (hq.2.trans hϑs).trans hsr'⟩).2.1
    have hA := (hbody.analyticOnNhd (𝔖.D'.centredRows 𝔖.Y Z (V q₀)) ⟨hq.1, ((hq.2.trans hϑs).trans hsr').trans hr'C⟩).comp_of_eq
      (DomainSeq.analyticAt_centredRows (D := 𝔖.D') (W := 𝔖.Y) (Z := Z) (V := V) (z₀ := q₀) hG hϑp.le hϑ₄ hmove hV) rfl
    refine analyticAt_moveGaugeFunction (S := (𝔖.D'.reblock m₁ he₁').toSeqDom)
      (U := F.toConfig.cast hsz) (A := fun q ↦ 𝔖.D'.cutBackgroundField hG 𝔖.Y Z.data F (Kd.Cd * a)
        Kd.B₆ (𝔖.D'.centredRows 𝔖.Y Z (V q))) (K := fun q ↦ KN (K q)) (g := fun q ↦ gN' (g q))
      (e₀ := q₀) (C := C₁)
      (fun j _ ↦ (Nat.add_le_add_left (by decide) _).trans (hlevel j)) hcharts hA
      (fun y ↦ ?_) (fun μ y ↦ ?_) (x.cast hsz)
    · rw [hgN'd]
      by_cases hy : y.cast hsz.symm ∈ 𝔖.Y
      · simp only [ite_eq_left hy]; exact hg _ hy
      · simp only [ite_eq_right hy]; exact analyticAt_const
    · rw [hKN]
      by_cases hy : (μ, y.cast hsz.symm) ∈ bondsIn 𝔖.Y
      · simp only [ite_eq_left hy]; exact hK _ hy
      · simp only [ite_eq_right hy]; exact analyticAt_const
  · -- the function is real
    intro V₀ g K hmove hV₀r hg hK x
    have hq := hrowsC hmove
    have hcharts := (hcont (𝔖.D'.centredRows 𝔖.Y Z V₀) ⟨hq.1, (hq.2.trans hϑs).trans hsr'⟩).2.1
    have hmv := hrealMove (V₀ := V₀) hmove hV₀r
    refine moveGaugeFunction_mem_lie (S := (𝔖.D'.reblock m₁ he₁').toSeqDom) (hG := hG)
      (Ω := S.toTorus 𝔖.Y) (U := F.toConfig.cast hsz)
      (A := 𝔖.D'.cutBackgroundField hG 𝔖.Y Z.data F (Kd.Cd * a) Kd.B₆ (𝔖.D'.centredRows 𝔖.Y Z V₀))
      (K := KN K) (g := gN' g) (C := C₁) hcharts hmv (fun y ↦ ?_) (fun μ y ↦ ?_) (x.cast hsz)
    · rw [hgN'd]
      by_cases hy : y.cast hsz.symm ∈ 𝔖.Y
      · simp only [ite_eq_left hy]; exact hg _ hy
      · simp only [ite_eq_right hy]; exact G.carrier.one_mem
    · rw [hKN]
      by_cases hy : (μ, y.cast hsz.symm) ∈ bondsIn 𝔖.Y
      · simp only [ite_eq_left hy]; exact hK _ hy
      · simp only [ite_eq_right hy]; exact G.zero_mem_lie
  intro τ hτ hτϑ V₀ hmove g hg hg₃ A W hW hWg hops V hV₀ hdiff hmem d hd κ₁ hκ₁
  subst hV₀
  -- the curve of the rows
  obtain ⟨hb₀, δ, hδ, hbd, hbnear⟩ := hcurve 𝔖.D' 𝔖.Y Z hϑp.le h₃ V hmove hdiff hmem
  obtain ⟨b, hb⟩ : ∃ b : ℂ → LBond 𝔖.D'.toSeqDom → Matrix (Fin N) (Fin N) ℂ,
    b = fun σ ↦ 𝔖.D'.centredRows 𝔖.Y Z (V σ) := ⟨_, rfl⟩
  have hbσ (σ : ℂ) : 𝔖.D'.centredRows 𝔖.Y Z (V σ) = b σ := by rw [hb]
  simp only [hbσ] at hb₀ hbd hbnear
  have hb₀s : ‖b 0‖ < s := hb₀.2.trans_lt (by linarith only [h₄, hs])
  have hbs : ∀ᶠ σ in 𝓝 (0 : ℂ), ‖b σ‖ < s := hbd.continuousAt.norm.eventually_lt_const hb₀s
  obtain ⟨-, hcharts, hmops, -, hder⟩ := hcont (b 0) ⟨hb₀.1, hb₀s.le.trans hsr'⟩
  have hder' := hder b δ rfl hbd hδ
  -- the minimiser near `0` on the lattice of the operators
  have hmin : ∀ᶠ σ in 𝓝 (0 : ℂ), ∀ c ∈ bondsIn 𝔖.Y,
      𝔖.D'.minimiserAt hG 𝔖.Y Z (V σ) c.1 c.2 =
        gaugedConfig (𝔖.D'.reblock m₁ he₁').toSeqDom (F.toConfig.cast hsz)
          (aC (𝔖.D'.reblock m₁ he₁').toSeqDom •
            𝔖.D'.cutBackgroundField hG 𝔖.Y Z.data F (Kd.Cd * a) Kd.B₆ (b σ)) c.1
          (c.2.cast hsz) := by
    filter_upwards [hbs, hbnear] with σ hσ hσ' c hc
    have hσC : b σ ∈ rowPolydiscC G (LBond 𝔖.D'.toSeqDom) s := ⟨hσ'.1, hσ.le⟩
    have hrow : WilsonLoop.layerRows (retainedBackgroundMovedData (Z.data.toLayer 𝔖.D') (b σ))
        (Z.data.toLayer 𝔖.D') = b σ :=
      DomainSeq.layerRows_retainedBackgroundMovedData ((hσ.le.trans hs₄).trans_lt hlog)
    have e₁ : 𝔖.D'.minimiserAt hG 𝔖.Y Z (V σ) =
        𝔖.D'.complexAxialMinimiser hG 𝔖.Y Z.data Z.field Z.radius Z.bound
          (retainedBackgroundMovedData (Z.data.toLayer 𝔖.D') (b σ)) :=
      congrArg (𝔖.D'.complexAxialMinimiser hG 𝔖.Y Z.data Z.field Z.radius Z.bound) hσ'.2
    have e₂ := hmineq hZY hFY (hsρ.trans ((min_le_left _ _).trans hZ.radius_le))
      (hsr'.trans hr'C) (hZ.bound_eq ▸ hνb) (hZ.bound_eq ▸ le_max_left _ _) hB₆ (le_max_right _ _)
      hZbase hbase (b σ) hσC c hc
    have e₃ := DomainSeq.complexAxialMinimiser_eq_gaugedConfig hbase
      (V := retainedBackgroundMovedData (Z.data.toLayer 𝔖.D') (b σ))
      (hrow.symm ▸ ⟨hσC.1, hσC.2.trans (hsr'.trans hr'C)⟩) c.1 c.2
    rw [hrow] at e₃
    rw [e₁, e₂, e₃]
    exact (congrFun (congrFun (gaugedConfig_reblock (S := 𝔖.D'.toSeqDom) he₁' hcells
      (F.toConfig.cast 𝔖.D'.size_eq_N0) (aC 𝔖.D'.toSeqDom •
        𝔖.D'.cutBackgroundField hG 𝔖.Y Z.data F (Kd.Cd * a) Kd.B₆ (b σ))) c.1)
      (c.2.cast 𝔖.D'.size_eq_N0)).symm
  -- the gauge transformation, continued by `1`
  obtain ⟨g', hg'⟩ : ∃ g' : Site S.size → (Matrix (Fin N) (Fin N) ℂ)ˣ,
    g' = fun x ↦ if x ∈ 𝔖.Y then g x else 1 := ⟨_, rfl⟩
  have hg'Y (x : Site S.size) (hx : x ∈ 𝔖.Y) : g' x = g x := by rw [hg']; exact ite_eq_left hx
  have hg'mem (x : Site S.size) : g' x ∈ G.complexified := by
    by_cases hx : x ∈ 𝔖.Y
    · rw [hg'Y x hx]; exact hg x hx
    · rw [hg']; simp only [ite_eq_right hx]; exact G.complexified.one_mem
  have hg'₃ (x : Site S.size) (X : Matrix (Fin N) (Fin N) ℂ) :
      ‖Ad (g' x) X‖ ≤ 3 * ‖X‖ ∧ ‖Ad (g' x)⁻¹ X‖ ≤ 3 * ‖X‖ := by
    by_cases hx : x ∈ 𝔖.Y
    · rw [hg'Y x hx]; exact hg₃ x hx X
    · rw [hg']
      simp only [ite_eq_right hx, inv_one, Ad_one]
      have h := norm_nonneg X
      constructor <;> linarith only [h]
  obtain ⟨gN, hgN⟩ : ∃ gN : Site (SequenceAverages.N0 (𝔖.D'.reblock m₁ he₁').toSeqDom) →
    (Matrix (Fin N) (Fin N) ℂ)ˣ, gN = fun x ↦ g' (x.cast hsz.symm) := ⟨_, rfl⟩
  have hgN' (x : Site S.size) : gN (x.cast hsz) = g' x := by
    rw [hgN]; simp only [Site.cast_cast, Site.cast_rfl]
  -- the bonds of `Y` on the two lattices
  have hbond {μ : Fin 4} {x : Site (SequenceAverages.N0 (𝔖.D'.reblock m₁ he₁').toSeqDom)}
      (hx : x ∈ bondsOf ((𝔖.D'.reblock m₁ he₁').toSeqDom.ef ⁻¹' S.toTorus 𝔖.Y) μ) :
      ∃ y : Site S.size, y.cast hsz = x ∧ (μ, y) ∈ bondsIn 𝔖.Y := by
    rw [DomainSeq.ef_preimage_toTorus] at hx
    exact ⟨x.cast hsz.symm, Site.cast_cast_symm hsz x,
      (mem_supportBondSet_iff _ hsz 𝔖.Y (b := (μ, x))).1 hx⟩
  have hbond' {c : Fin 4 × Site S.size} (hc : c ∈ bondsIn 𝔖.Y) :
      c.2.cast hsz ∈ bondsOf ((𝔖.D'.reblock m₁ he₁').toSeqDom.ef ⁻¹' S.toTorus 𝔖.Y) c.1 := by
    obtain ⟨h, h'⟩ := mem_bondsIn.1 hc
    rw [DomainSeq.ef_preimage_toTorus]
    exact ⟨⟨c.2, h, rfl⟩, ⟨_, h', Site.cast_add_unit hsz c.2 c.1⟩⟩
  -- the base on the lattice of the operators
  obtain ⟨V₁, hV₁⟩ : ∃ V₁ : Config N (SequenceAverages.N0 (𝔖.D'.reblock m₁ he₁').toSeqDom),
    V₁ = AverageHolo.moveC ((U.extend 1).toConfig.cast hsz) ((𝔖.cutForm A).cast hsz) := ⟨_, rfl⟩
  have hV₁W (c : Fin 4 × Site S.size) (hc : c ∈ bondsIn 𝔖.Y) :
      V₁ c.1 (c.2.cast hsz) = W c.1 c.2 := by
    rw [hV₁, hW.eq c (bondsIn_mono 𝔖.Y_subset_X hc)]
    simp only [AverageHolo.moveC, CoreLean.expMul, Config.cast_apply_cast, Form1.cast_apply_cast,
      LocalisedSetting.cutForm]
    rw [ite_eq_left (mem_bondsIn.1 hc), smul_smul]
  have hV₁g (i : Fin 4) (x : Site (SequenceAverages.N0 (𝔖.D'.reblock m₁ he₁').toSeqDom))
      (hx : x ∈ bondsOf ((𝔖.D'.reblock m₁ he₁').toSeqDom.ef ⁻¹' S.toTorus 𝔖.Y) i) :
      V₁ i x = ((gaugedConfig (𝔖.D'.reblock m₁ he₁').toSeqDom (F.toConfig.cast hsz)
        (aC (𝔖.D'.reblock m₁ he₁').toSeqDom •
          𝔖.D'.cutBackgroundField hG 𝔖.Y Z.data F (Kd.Cd * a) Kd.B₆ (b 0))).gauge gN) i x := by
    obtain ⟨y, rfl, hy⟩ := hbond hx
    obtain ⟨hy₁, hy₂⟩ := mem_bondsIn.1 hy
    rw [hV₁W (i, y) hy, hWg (i, y) hy]
    simp only [Config.gauge]
    rw [← Site.cast_add_unit, hgN', hgN', hg'Y y hy₁, hg'Y _ hy₂,
      ← hmin.self_of_nhds (i, y) hy]
  -- the pair data of the base
  have hpairC := hops.continuationPairData
  rw [𝔖.truncD_cutForm he₁ A] at hpairC
  have hpair₁ : RetainedContinuationPairData (S := (𝔖.D'.reblock m₁ he₁').toSeqDom) hG
      (S.toTorus 𝔖.Y) V₁ ((𝔖.cutCurrent hG W).cast hsz) := by
    rw [hV₁]
    exact (continuationPairData_retainedBaseReblock_iff (S := 𝔖.D'.toSeqDom) he₁' hcells).2
      ((continuationPairData_retainedBaseReblock_iff (S := 𝔖.D'.toSeqDom) he₁ hcellsC).1 hpairC)
  have ha₀ : aC (𝔖.D'.reblock m₁ he₁').toSeqDom = (S.spacing 0 : ℂ) := by
    rw [aC, DomainSeq.a0_toSeqDom]
  have hJ₁ (i : Fin 4) (x : Site (SequenceAverages.N0 (𝔖.D'.reblock m₁ he₁').toSeqDom))
      (hx : x ∈ bondsOf ((𝔖.D'.reblock m₁ he₁').toSeqDom.ef ⁻¹' S.toTorus 𝔖.Y) i)
      (hxb : (i, x) ∉ retainedContinuationBoundary (S := (𝔖.D'.reblock m₁ he₁').toSeqDom)
        (S.toTorus 𝔖.Y)) :
      (𝔖.cutCurrent hG W).cast hsz i x =
        current (aC (𝔖.D'.reblock m₁ he₁').toSeqDom) hG V₁ i x := by
    have hVW : ∀ ν, ∀ z ∈ bondsOf ((𝔖.D'.reblock m₁ he₁').toSeqDom.ef ⁻¹' S.toTorus 𝔖.Y) ν,
        V₁ ν z = W.cast hsz ν z := fun ν z hz ↦ by
      obtain ⟨y, hyz, hy⟩ := hbond hz
      rw [← hyz]
      exact (hV₁W (ν, y) hy).trans (Config.cast_apply_cast hsz W ν y).symm
    have hint : RetainedSmallField.IsInteriorBond (𝔖.D'.reblock m₁ he₁').toSeqDom
        ((𝔖.D'.reblock m₁ he₁').toSeqDom.ef ⁻¹' S.toTorus 𝔖.Y) i x :=
      isInteriorBond_of_notMem (S := (𝔖.D'.reblock m₁ he₁').toSeqDom) (Ω := S.toTorus 𝔖.Y) hx hxb
    have h : current (aC (𝔖.D'.reblock m₁ he₁').toSeqDom) hG V₁ i x =
        current (aC (𝔖.D'.reblock m₁ he₁').toSeqDom) hG (W.cast hsz) i x :=
      current_congr_interior (S := (𝔖.D'.reblock m₁ he₁').toSeqDom) hG
        (W := (𝔖.D'.reblock m₁ he₁').toSeqDom.ef ⁻¹' S.toTorus 𝔖.Y) (U := V₁) (U' := W.cast hsz)
        hVW hint
    obtain ⟨y, hyx, hy⟩ := hbond hx
    have h' : current (S.spacing 0 : ℂ) hG (W.cast hsz) i (y.cast hsz) =
        current (S.spacing 0 : ℂ) hG W i y :=
      current_cast (h := hsz) (S.spacing 0 : ℂ) hG W i y
    have h'' : 𝔖.cutCurrent hG W i y = current (S.spacing 0 : ℂ) hG W i y :=
      ite_eq_left (mem_bondsIn.1 hy)
    rw [h, ha₀, ← hyx, h', Form1.cast_apply_cast, h'']
  -- the form of the minimiser
  have h𝒜 (μ : Fin 4) (x : Site (SequenceAverages.N0 (𝔖.D'.reblock m₁ he₁').toSeqDom)) :
      𝔖.D'.cutBackgroundField hG 𝔖.Y Z.data F (Kd.Cd * a) Kd.B₆ (b 0) μ x ∈ G.lieC :=
    QLieC.piF1_mem hG _ _ μ x
  have hb₀C : b 0 ∈ rowPolydiscC G (LBond 𝔖.D'.toSeqDom) (Kd.Cd * a) :=
    ⟨hb₀.1, hb₀s.le.trans (hsr'.trans hr'C)⟩
  have h𝒜n : backgroundFieldNorm (S := (𝔖.D'.reblock m₁ he₁').toSeqDom) (F.toConfig.cast hsz)
      (𝔖.D'.cutBackgroundField hG 𝔖.Y Z.data F (Kd.Cd * a) Kd.B₆ (b 0)) ≤ (Kd.B₆ + 3) * ϑ := by
    have h := ((DomainSeq.isLandauFamilyOn_cutBackgroundField hbase).complex
      (b 0) hb₀C).backgroundFieldNorm_le
    refine le_trans h ((mul_le_mul_of_nonneg_left hb₀.2 hB₆).trans ?_)
    linarith only [hϑp]
  have hwmem := hcharts.mem h𝒜
  have hgNmem (x : Site (SequenceAverages.N0 (𝔖.D'.reblock m₁ he₁').toSeqDom)) :
      gN x ∈ G.complexified := by rw [hgN]; exact hg'mem _
  obtain ⟨hcov, hchart⟩ := hframe 𝔖 rfl hmT hcolY he₁' hcol hRM hε₀p.le
    (by positivity : 0 < (Kd.B₆ + 3) * ϑ) hε₀G h₇' (F := F) (hFY ▸ hminreg)
    (regularFields_mono (htϑ.trans h₆) hUt) h𝒜 h𝒜n hτ
    (by
      have h := mul_nonneg hB₆ hϑp.le
      linarith only [hτϑ, h]) hW
    (u := fun x ↦ gN x * gaugedTransform (𝔖.D'.reblock m₁ he₁').toSeqDom (F.toConfig.cast hsz)
      (aC (𝔖.D'.reblock m₁ he₁').toSeqDom •
        𝔖.D'.cutBackgroundField hG 𝔖.Y Z.data F (Kd.Cd * a) Kd.B₆ (b 0)) x)
    (fun x ↦ G.complexified.mul_mem (hgNmem x) (hwmem x)) (fun μ x hx ↦ by
      rw [← hV₁, hV₁g μ x hx]
      simp only [gaugedConfig, Config.gauge, mul_inv_rev, mul_assoc]
      rfl)
  -- the derivative of the data
  have hdD : ∀ c ∈ retainedLayerBonds (𝔖.D'.reblock m₁ he₁').toSeqDom (S.toTorus 𝔖.Y),
      d c = Ad (SFCov.uC (𝔖.D'.reblock m₁ he₁').toSeqDom gN c)
        (dataDeriv (S := (𝔖.D'.reblock m₁ he₁').toSeqDom)
          (Z.data.toLayer (𝔖.D'.reblock m₁ he₁')) δ (b 0) c) := by
    have h := hdata 𝔖.D'.toSeqDom rfl hRM₀ (S.toTorus 𝔖.Y) hwide₀ (Z.data.toLayer 𝔖.D') ε₀ hε₀p.le
      hε₀₁ hdatareg (Z.data.toLayer_mem 𝔖.D') gN (fun x X ↦ by rw [hgN]; exact (hg'₃ _ X).1) b δ hbd
      (hb₀.2.trans_lt (by linarith only [h₅, hr₁]))
      (fun σ ↦ ((V σ).gauge (𝔖.D'.cellGauge g)).toLayer 𝔖.D') (by
        filter_upwards [hbnear] with σ hσ c hc
        rw [DomainSeq.toLayer_gauge_cellGauge_apply 𝔖.D' 𝔖.Y (V σ) Z.data.toComplex hg'Y hc, hσ.2,
          hgN]
        rfl)
    exact fun c hc ↦ h c hc (d c) (hd c hc)
  -- the lift of the statement
  have hlift (μ : Fin 4) (x : Site S.size) :
      dirichletH1 (S := (𝔖.D'.reblock m₁ he₁').toSeqDom) hG (S.toTorus 𝔖.Y) V₁
          ((𝔖.cutCurrent hG W).cast hsz) d μ (x.cast hsz) =
        𝔖.lift hG he₁ (U.extend 1).toConfig A W d μ x := by
    have e₁ := congrFun (congrFun (congrFun (dirichletH1_retainedBaseReblock (N := N)
      𝔖.D'.toSeqDom he₁' hcells hG) (S.toTorus 𝔖.Y)) V₁) ((𝔖.cutCurrent hG W).cast hsz)
    have e₂ := congrFun (congrFun (congrFun (dirichletH1_retainedBaseReblock (N := N)
      𝔖.D'.toSeqDom he₁ hcellsC hG) (S.toTorus 𝔖.Y)) V₁) ((𝔖.cutCurrent hG W).cast hsz)
    have e₃ := congrFun (congrFun (LinearMap.congr_fun (e₁.trans e₂.symm) d) μ) (x.cast hsz)
    refine Eq.trans e₃ ?_
    unfold LocalisedSetting.lift
    rw [hV₁]
    exact (Form1.cast_apply_eq hsz.symm _ μ x).symm
  obtain ⟨κ, hκe⟩ : ∃ κ, κ = moveGaugeFunction (𝔖.D'.reblock m₁ he₁').toSeqDom (F.toConfig.cast hsz)
    (𝔖.D'.cutBackgroundField hG 𝔖.Y Z.data F (Kd.Cd * a) Kd.B₆ (b 0)) gN
    (dirichletH1 (S := (𝔖.D'.reblock m₁ he₁').toSeqDom) hG (S.toTorus 𝔖.Y) V₁
      ((𝔖.cutCurrent hG W).cast hsz) d) := ⟨_, rfl⟩
  obtain ⟨hκ, hκ₀, hκb, hκr, hκd⟩ := hasDerivAt_frame (S := (𝔖.D'.reblock m₁ he₁').toSeqDom)
    (hG := hG) (Ω := S.toTorus 𝔖.Y) (F := F.toConfig.cast hsz) (V₁ := V₁)
    (A := 𝔖.D'.cutBackgroundField hG 𝔖.Y Z.data F (Kd.Cd * a) Kd.B₆ (b 0))
    (J₁ := (𝔖.cutCurrent hG W).cast hsz) (g := gN) hwide hm₂ hRM hC₁.le h𝒜 hcharts hmops hgNmem
    (fun x X ↦ by rw [hgN]; exact hg'₃ _ X) hcov hchart hpair₁ hV₁g hJ₁ hdD
    (c := fun σ ↦ gaugedConfig (𝔖.D'.reblock m₁ he₁').toSeqDom (F.toConfig.cast hsz)
      (aC (𝔖.D'.reblock m₁ he₁').toSeqDom •
        𝔖.D'.cutBackgroundField hG 𝔖.Y Z.data F (Kd.Cd * a) Kd.B₆ (b σ))) hder' hκe
  -- the function of the statement
  have hKd : KN (𝔖.lift hG he₁ (U.extend 1).toConfig A W d) =
      dirichletH1 (S := (𝔖.D'.reblock m₁ he₁').toSeqDom) hG (S.toTorus 𝔖.Y) V₁
        ((𝔖.cutCurrent hG W).cast hsz) d := by
    funext μ x
    obtain ⟨y, rfl⟩ := Site.cast_surjective hsz x
    rw [hKN, hlift]
    simp only [Site.cast_cast, Site.cast_rfl]
    by_cases hy : (μ, y) ∈ bondsIn 𝔖.Y
    · exact ite_eq_left hy
    rw [ite_eq_right hy, ← hlift]
    refine (eq_zero_of_piF1_eq_of_not_bondOf (S := (𝔖.D'.reblock m₁ he₁').toSeqDom) (hG := hG)
      (ΩD := S.toTorus 𝔖.Y) (CompressedInverse.P_cinv
        (P := piF1 hG ((𝔖.D'.reblock m₁ he₁').toSeqDom.ef ⁻¹' S.toTorus 𝔖.Y))
        (T := dirichletG1Operator hG (S.toTorus 𝔖.Y) V₁ ((𝔖.cutCurrent hG W).cast hsz))
        (piF1_idem hG _) _) fun h ↦ hy ?_).symm
    obtain ⟨z, hz, hz'⟩ := hbond h
    exact Site.cast_injective hsz hz ▸ hz'
  have hκκ (x : Site S.size) : κ₁ x = κ (x.cast hsz) := by
    have hgg : gN' g = gN := by rw [hgN'd, hgN, hg']
    simp only [hκ₁, hκe, hKd, hgg, hbσ]
  have hblock (x : Site S.size) : ∃ p : BPt (𝔖.D'.reblock m₁ he₁').toSeqDom,
      (𝔖.D'.reblock m₁ he₁').toSeqDom.ef (x.cast hsz) ∈
        (𝔖.D'.reblock m₁ he₁').toSeqDom.Δy p.val ∧ p.val.1 = 𝔖.D'.toDomSeq.sc x :=
    ⟨RetainedGauge.determiningBlockOfFine _ (x.cast hsz),
      RetainedGauge.mem_determiningBlockOfFine _ _,
      (𝔖.D'.reblock m₁ he₁').determiningBlockOfFine_scale x⟩
  obtain rfl : κ₁ = fun x ↦ κ (x.cast hsz) := funext hκκ
  refine ⟨fun x ↦ hκ _, fun x hx ↦ ?_, fun x hx m hm hH ↦ ?_, fun hV₀r hgr hdr μ x ↦ ?_,
    fun c hc ↦ ?_⟩
  · obtain ⟨p, hp, hpx⟩ := hblock x
    refine hκ₀ p ?_ _ hp
    rw [hpx]
    exact Nat.le_zero.1 (DomainSeq.sc_le_of_notMem hx)
  · obtain ⟨p, hp, hpx⟩ := hblock x
    rcases Nat.eq_zero_or_pos (𝔖.D'.toDomSeq.sc x) with h0 | hpos
    · change ‖κ (x.cast hsz)‖ ≤ _
      rw [hκ₀ p (hpx.trans h0) _ hp, norm_zero]
      have := (𝔖.D'.spacingAt_pos x).le
      positivity
    have hin {y : Site S.size} (hy : (𝔖.D'.reblock m₁ he₁').toSeqDom.ef (y.cast hsz) ∈
        (𝔖.D'.reblock m₁ he₁').toSeqDom.Δy p.val) : y ∈ 𝔖.Y := by
      have hsc := ((𝔖.D'.reblock m₁ he₁').sc_eq_and_mem_sites_of_ef_mem_Δy p hy).1
      refine hcolY.Ω_one_subset (𝔖.D'.mem_toDomSeq_Ω.1 ((𝔖.D'.toDomSeq.mem_iff y 1).2 ?_))
      have hsc' : 𝔖.D'.toDomSeq.sc y = p.val.1 := hsc
      omega
    have h := hκb p m hm (fun μ y hy hy' ↦ ?_) _ hp
    · refine h.trans_eq ?_
      have hsp : Lattices.sp (𝔖.D'.reblock m₁ he₁').toSeqDom.L (𝔖.D'.reblock m₁ he₁').toSeqDom.k
          p.val.1 = 𝔖.D'.spacingAt x := by
        rw [hpx]
        exact (𝔖.D'.reblock m₁ he₁').sp_toSeqDom (𝔖.D'.toDomSeq.sc x)
      rw [hsp]; ring
    · obtain ⟨y, rfl⟩ := Site.cast_surjective hsz y
      rw [← Site.cast_add_unit] at hy'
      rw [hlift]
      exact hH (μ, y) (mem_bondsIn.2 ⟨hin hy, hin hy'⟩)
        ((𝔖.D'.reblock m₁ he₁').bc_eq_of_mem_Δy p hp hy)
  · -- the lift at real arguments
    rw [← hlift]
    refine hκr (by rw [← hbσ]; exact hrealMove hmove hV₀r) (fun y ↦ ?_) hdr μ _
    rw [hgN, hg']
    by_cases hy : y.cast hsz.symm ∈ 𝔖.Y
    · simp only [ite_eq_left hy]; exact hgr _ hy
    · simp only [ite_eq_right hy]; exact G.carrier.one_mem
  · -- the derivative
    obtain ⟨hc₁, hc₂⟩ := mem_bondsIn.1 hc
    have h := hκd c.1 (c.2.cast hsz) (hbond' hc)
    have hval : (Complex.I * aC (𝔖.D'.reblock m₁ he₁').toSeqDom) •
        (dirichletH1 (S := (𝔖.D'.reblock m₁ he₁').toSeqDom) hG (S.toTorus 𝔖.Y) V₁
            ((𝔖.cutCurrent hG W).cast hsz) d c.1 (c.2.cast hsz) -
          D0 (aC (𝔖.D'.reblock m₁ he₁').toSeqDom) V₁ κ c.1 (c.2.cast hsz)) *
          (V₁ c.1 (c.2.cast hsz) : Matrix (Fin N) (Fin N) ℂ) =
        (Complex.I * (S.spacing 0 : ℂ)) •
          (𝔖.lift hG he₁ (U.extend 1).toConfig A W d c.1 c.2 -
            D0 (S.spacing 0 : ℂ) W (fun x ↦ κ (x.cast hsz)) c.1 c.2) *
          (W c.1 c.2 : Matrix (Fin N) (Fin N) ℂ) := by
      have hD : D0 (aC (𝔖.D'.reblock m₁ he₁').toSeqDom) V₁ κ c.1 (c.2.cast hsz) =
          D0 (S.spacing 0 : ℂ) W (fun x ↦ κ (x.cast hsz)) c.1 c.2 := by
        simp only [D0, Dfw]
        rw [hV₁W c hc, ← Site.cast_add_unit, ha₀]
      rw [hD, hlift, hV₁W c hc, ha₀]
    rw [hval] at h
    refine h.congr_of_eventuallyEq ?_
    filter_upwards [hmin] with σ hσ
    simp only [Config.gauge]
    rw [hσ c hc, ← Site.cast_add_unit, hgN', hgN', hg'Y _ hc₁, hg'Y _ hc₂]

end LocalisedSetting

end CoreLean.WilsonLoop
