module

public import CoreLean.WilsonLoop.Core.ChainFirstHolomorphic
public import CoreLean.WilsonLoop.Core.ChainSecondDefined
public import CoreLean.WilsonLoop.Core.ChainSecondSource

/-!
# The second configuration is holomorphic in the data, and real at real data

Core (`Continuum Limit Drafts/BALABAN_CORE.tex`), the last sentence of `prop:second-configuration`:
"All these objects are holomorphic functions of the parameters on which `W₀`, `𝔄`, `𝐇₃`, and `𝐇'₂`
depend holomorphically, and at a real argument and real fields `k₂` has its values in `G` and `𝔶₂`
in `𝔤`."

The objects are the form `𝔞` of the boxes, the form `𝒜°`, the function `E°` and the transformation
`h` of the second link, and the field `𝔶₂` and the transformation `k₂` of the second configuration.
They are formed from the
field `𝔶₃` and the transformation `k₃` of the first configuration
(`Label.AreSmallOld.IsFirstConfigMap`), the objects of the boxes at the averages of the pair
(`CubeTestParams.IsBoxPairDefined`), and the maps of `lem:chain-link` and `lem:collar-flow`.

## Main definitions

* `Label.AreSmallOld.IsSecondDefined`: the objects of the second link at a pair are defined.
* `Label.AreSmallOld.IsSecondConfigMap`: the holomorphy and the real values of the objects of the
  second configuration.
* `Label.AreSmallOld.IsSecondAdmissible`: the data of the pairs with the hypotheses of the
  proposition.

## Main statements

* `Label.AreSmallOld.isSecondConfigMap`: the objects have these properties.
* `Label.AreSmallOld.exists_isSecondDefined`: the objects of the second link are defined at small
  data.

## References

* Core, `prop:second-configuration`, `prop:first-configuration`, `lem:collar-flow`,
  `lem:chain-link`, `prop:box-pair`.
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator

namespace CoreLean.WilsonLoop

open AverageHolo Blocks SequenceIndex SmallFieldBlocks

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

namespace Label.AreSmallOld

variable {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : ROperationParams}
  {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)}

variable (h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳) (hL : 28 ≤ C.L) (𝔫 : StageNumbers C G)
  (R : Finset (C.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)) (s : ℝ)
  (Y Y₂ : Finset (C.pi n ℓ.ord_le).Idx) (z : Finset (C.pi n ℓ.ord_le).Idx → BoxPairCentre C n G)
  (v : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ) (A₀ : Form1 N C.size) (θ : Site C.size → ℝ)

/-- The setting of the first link. -/
local notation "𝔖₃" =>
  firstSetting h𝒳 (StageNumbers.toBoundaryParams 𝔫) hL (CubeGrid.unionSites (C.pi n ℓ.ord_le) Y)

/-- The setting of the second link. -/
local notation "𝔖₂" =>
  secondSetting h𝒳 (StageNumbers.toBoundaryParams 𝔫) hL (CubeGrid.unionSites (C.pi n ℓ.ord_le) Y₂)

/-- **The objects of the second link at a pair are defined** (Core, `prop:second-configuration`),
for the field `𝔶₃` and the transformation `k₃` of the first configuration, the gauges `v`, `A₀` of
the reference field in the boxes and the cut-off `θ_∂`: `𝐔 = e^{ia₀𝔄}W₀`; the averages of `𝐔` in the
components and the objects of the boxes are defined, and the reference data are those of the boxes;
`W₃^v = e^{ia₀𝔞}` in the boxes with `a₀‖𝔞‖ < log 2`; and the function `E°` is defined. -/
structure IsSecondDefined (B : FlowBase N C.toScales) (𝔄 : Form1 N C.size)
    (A : ℓ.ChainArguments N) (y₃ : Form1 N C.size) (k₃ : Site C.size → GLN) : Prop where
  config_eq : A.config = expMul (C.spacing 0 : ℂ) 𝔄 B.config
  areBoxFieldsDefined : ℓ.AreBoxFieldsDefined P 𝒳 𝔫 R s Y z A.config
  isBoxPairDefined : ∀ X ∈ 𝒳, X ⊆ Y₂ → 𝔫.cubeTest.IsBoxPairDefined 𝔫.𝔱 n ℓ.ord_le
    ((C.pi n ℓ.ord_le).unionSites X) (ℓ.treatedBox P.toOperationParams X) s
      (LatticeSymm.ofSignedPerm (R X)) (z X) (C.complexAverages A.config n)
  cutReference_eq : ∀ X ∈ 𝒳, X ⊆ Y₂ → ∀ b ∈ ℓ.treatedBoxBonds P X, A.cutReference n b.1 b.2 =
    ℓ.boxPairReferenceAt P X 𝔫 (R X) s (z X) (C.complexAverages A.config n) n b.1 b.2
  form : ∀ X ∈ 𝒳, X ⊆ Y₂ → ∀ d ∈ bondsIn (ℓ.treatedBox P.toOperationParams X),
    (expMul (C.spacing 0 : ℂ) y₃ B.config).gauge v d.1 d.2 =
        moveC 1 (((C.spacing 0 : ℝ) : ℂ) • ℓ.secondForm P 𝒳 Y₂ v y₃ B.form A₀) d.1 d.2 ∧
      C.spacing 0 * ‖ℓ.secondForm P 𝒳 Y₂ v y₃ B.form A₀ d.1 d.2‖ < Real.log 2 ∧
        ℓ.secondForm P 𝒳 Y₂ v y₃ B.form A₀ d.1 d.2 ∈ G.lieC
  isExponentDefined : h𝒳.IsSecondExponentDefined Y₂ 𝔫.toBoundaryParams hL
    (ℓ.secondPairTransform P 𝒳 𝔫 R s z v A k₃) A.cutReference A.config
      (expMul (C.spacing 0 : ℂ) (innerForm θ v (ℓ.secondForm P 𝒳 Y₂ v y₃ B.form A₀))
        (expMul (C.spacing 0 : ℂ) y₃ B.config))

variable (Zr Zr₂ : MinimiserCentre G C.toScales) (Z : ℓ.ChainCentre G) (ν : FlowNumbers) in
/-- The data of the pairs with the hypotheses of `prop:second-configuration` at the constants of the
reference field and of the boxes, for the transformation `k₃` of the first configuration as a
function of `W₀`, `𝔄` and `𝐇₃`, and with `Mς ≤ c` for the number `ς` of `eq:second-smallness`. -/
def IsSecondAdmissible {r : ℝ} (hr : G.IsLogRadius r)
    (c₉ B₈ ρ B₆ C₃ t tΛ ε ϑ₁ ϑ e₃ c : ℝ)
    (k₃ : FlowBase N C.toScales → Form1 N C.size → Form1 N C.size → Site C.size → GLN)
    (B : FlowBase N C.toScales) (g₂ : Site C.size → GLN) (𝔄 : Form1 N C.size)
    (A : ℓ.ChainArguments N) : Prop :=
  ∃ (τ₀ ς : ℝ) (A' : Form1 N C.size),
    h𝒳.IsFirstArgument hL 𝔫 R s ν Y z Zr Z hr c₉ B₈ ρ B₆ C₃ t τ₀ ε ϑ₁ B 𝔄 A' A ∧
      h𝒳.IsSecondArgument hL 𝔫 R s ν Y Y₂ z Zr₂ Z t τ₀ tΛ ϑ e₃ ς B g₂ 𝔄 A (k₃ B 𝔄 A.form₃) ∧
        C.M * ς ≤ c

/-- **The objects of the second configuration as functions of the data** (Core, the last sentence of
`prop:second-configuration`), for the pairs with the property `p`, where `𝔶₃`, `k₃` are the field
and the transformation of the first configuration as functions of `W₀`, `𝔄` and `𝐇₃`, and `y`, `k`
are those of the second one as functions of the data `J` and the transformation `h` of the second
link:

* the form `𝔞` on the bonds of the boxes, the form `𝒜°`, the function `E°`, the transformation `h`,
  the field `𝔶₂` and the transformation `k₂` are holomorphic in the parameters on which `W₀`, `𝔄`,
  `𝐇₃` and `𝐇'₂ = Ad_{k₃}⁻¹𝐇₂` depend holomorphically.  The other data of a pair (the form
  and the transformations of the base, the configuration `𝐔` and the reference data of the boxes)
  are determined by these where the objects use them, so that nothing is asked of them;
* for a gauge field `W₀`, transformations of the base with values in `G`, and `𝔄`, `𝐇₃`, `𝐇₂` with
  values in `𝔤`, the values of `𝔞`, `𝒜°`, `E°` and `𝔶₂` are in `𝔤` and those of `h` and `k₂` in
  `G`.

The factor `e` of `h = eh₀` has these properties with `h`, since `h₀` has its values in `G` and does
not depend on the data; and so has `c₂ = (e^{ia₀𝔶₂}W₀)^{k₂}`.  The gauge `v` and the function `θ_∂`
do not depend on the data. -/
structure IsSecondConfigMap
    (p : FlowBase N C.toScales → (Site C.size → GLN) → Form1 N C.size → ℓ.ChainArguments N → Prop)
    (y₃ : FlowBase N C.toScales → Form1 N C.size → Form1 N C.size → Form1 N C.size)
    (k₃ : FlowBase N C.toScales → Form1 N C.size → Form1 N C.size → Site C.size → GLN)
    (y : LinkArgument N C.toScales → Form1 N C.size)
    (k : LinkArgument N C.toScales → (Site C.size → GLN) → Site C.size → GLN) : Prop where
  holomorphic : ∀ (𝓔 : Type) [NormedAddCommGroup 𝓔] [NormedSpace ℂ 𝓔]
    (B : 𝓔 → FlowBase N C.toScales) (g₂ : 𝓔 → Site C.size → GLN) (𝔄 : 𝓔 → Form1 N C.size)
    (A : 𝓔 → ℓ.ChainArguments N) (e₀ : 𝓔), (∀ᶠ e in nhds e₀, p (B e) (g₂ e) (𝔄 e) (A e)) →
    (∀ b ∈ bondsIn (𝔖₃).X, AnalyticAt ℂ (fun e ↦ ((B e).config b.1 b.2 : Mat)) e₀) →
    (∀ b ∈ bondsIn (𝔖₃).X, AnalyticAt ℂ (fun e ↦ 𝔄 e b.1 b.2) e₀) →
    (∀ b ∈ bondsIn (𝔖₃).X, AnalyticAt ℂ (fun e ↦ (A e).form₃ b.1 b.2) e₀) →
    (∀ b ∈ bondsIn (𝔖₂).X, AnalyticAt ℂ (fun e ↦
      AdF1 (fun x ↦ (k₃ (B e) (𝔄 e) (A e).form₃ x)⁻¹) (A e).form₂ b.1 b.2) e₀) →
    ∀ (J : 𝓔 → LinkArgument N C.toScales) (h : 𝓔 → Site C.size → GLN),
    (∀ e, J e = ℓ.secondPairArgument P 𝒳 𝔫 R s z Y₂ v A₀ θ (B e) (g₂ e) (A e)
      (y₃ (B e) (𝔄 e) (A e).form₃) (k₃ (B e) (𝔄 e) (A e).form₃)) →
    (∀ e, h e = ℓ.secondPairTransform P 𝒳 𝔫 R s z v (A e) (k₃ (B e) (𝔄 e) (A e).form₃)) →
    (∀ b ∈ bondsIn (𝔖₂).X, AnalyticAt ℂ (fun e ↦ (J e).inner b.1 b.2) e₀) ∧
      (∀ i hi, ∀ b ∈ (𝔖₂).D'.layerBonds i hi, b ∈ C.bondsWithin i hi (𝔖₂).Y →
        AnalyticAt ℂ (fun e ↦ (J e).exponent i b.1 b.2) e₀) ∧
      (∀ X ∈ 𝒳, X ⊆ Y₂ → ∀ d ∈ bondsIn (ℓ.treatedBox P.toOperationParams X), AnalyticAt ℂ
        (fun e ↦ ℓ.secondForm P 𝒳 Y₂ v (y₃ (B e) (𝔄 e) (A e).form₃) (B e).form A₀ d.1 d.2) e₀) ∧
      (∀ x ∈ (C.pi n ℓ.ord_le).unionSites Y₂, AnalyticAt ℂ (fun e ↦ (h e x : Mat)) e₀) ∧
      (∀ b ∈ bondsIn (𝔖₂).X, AnalyticAt ℂ (fun e ↦ y (J e) b.1 b.2) e₀) ∧
      ∀ x ∈ (𝔖₂).Y, AnalyticAt ℂ (fun e ↦ (k (J e) (h e) x : Mat)) e₀
  real : ∀ B g₂ 𝔄 A, p B g₂ 𝔄 A → (∀ b ∈ bondsIn (𝔖₃).X, B.config b.1 b.2 ∈ G.carrier) →
    (∀ x ∈ (𝔖₃).Y, B.gauge x ∈ G.carrier) → (∀ x ∈ (𝔖₂).Y, g₂ x ∈ G.carrier) →
    (∀ b ∈ bondsIn (𝔖₃).X, 𝔄 b.1 b.2 ∈ G.lie ∧ A.form₃ b.1 b.2 ∈ G.lie) →
    (∀ b ∈ bondsIn (𝔖₂).X, A.form₂ b.1 b.2 ∈ G.lie) →
    ∀ (J : LinkArgument N C.toScales) (h : Site C.size → GLN),
    J = ℓ.secondPairArgument P 𝒳 𝔫 R s z Y₂ v A₀ θ B g₂ A (y₃ B 𝔄 A.form₃) (k₃ B 𝔄 A.form₃) →
    h = ℓ.secondPairTransform P 𝒳 𝔫 R s z v A (k₃ B 𝔄 A.form₃) →
    (∀ b ∈ bondsIn (𝔖₂).X, J.inner b.1 b.2 ∈ G.lie) ∧
      (∀ i hi, ∀ b ∈ (𝔖₂).D'.layerBonds i hi, b ∈ C.bondsWithin i hi (𝔖₂).Y →
        J.exponent i b.1 b.2 ∈ G.lie) ∧
      (∀ X ∈ 𝒳, X ⊆ Y₂ → ∀ d ∈ bondsIn (ℓ.treatedBox P.toOperationParams X),
        ℓ.secondForm P 𝒳 Y₂ v (y₃ B 𝔄 A.form₃) B.form A₀ d.1 d.2 ∈ G.lie) ∧
      (∀ x ∈ (C.pi n ℓ.ord_le).unionSites Y₂, h x ∈ G.carrier) ∧
      (∀ b ∈ bondsIn (𝔖₂).X, y J b.1 b.2 ∈ G.lie) ∧ ∀ x ∈ (𝔖₂).Y, k J h x ∈ G.carrier

variable {h𝒳 hL 𝔫 R s Y Y₂ z v A₀ θ} {ν : FlowNumbers} {Zr : MinimiserCentre G C.toScales}

omit [NeZero N] [CompactSpace G.carrier] in
/-- The points of the determining set of the second link at a site of `Y₂` lie in `Y₂`. -/
theorem bc_secondSetting_mem {𝔟 : BoundaryParams C G} {x : Site C.size}
    (hx : x ∈ (C.pi n ℓ.ord_le).unionSites Y₂) :
    bc (h𝒳.secondSetting 𝔟 hL ((C.pi n ℓ.ord_le).unionSites Y₂)).D'.toDomSeq x ∈
      (C.pi n ℓ.ord_le).unionSites Y₂ := by
  refine (DomainSeq.bc_toDomSeq_mem_iff ℓ.ord_le (isUnion_cells_unionSites ℓ Y₂) <|
    DomainSeq.sc_le_of_notMem ?_).2 hx
  rw [secondSetting_D', outerSeqOn, DomainSeq.localisedSeq_Ω_of_lt n.lt_succ_self]
  exact notMem_empty _

/-- **The objects of the second configuration are holomorphic, and real at real data** (Core, the
last sentence of `prop:second-configuration`), in one setting: for the maps `𝔶₃`, `k₃` of the first
configuration, the maps `𝔶`, `g` of `lem:collar-flow` and `𝒜`, `E`, `υ` of `lem:chain-link` for the
second link, and the pairs at which the first configuration is one of `IsFirstConfigMap`, the data
of the second link satisfy the hypotheses of `lem:chain-link` and its objects are defined. -/
theorem isSecondConfigMap (h1 : 1 ≤ P.oldOrder n) (hn : P.oldOrder n < n) (hYc : Cubes.IsConn Y₂)
    (hY₂ : ∀ X ∈ 𝒳, (X ∩ Y₂).Nonempty → X ⊆ Y₂)
    (hYY : (C.pi n ℓ.ord_le).enlargeSites 1 ((C.pi n ℓ.ord_le).unionSites Y₂) ⊆
      (C.pi n ℓ.ord_le).unionSites Y)
    (hθ : IsHoleCutoff C.toScales 𝔫.toBoundaryParams.eMc (P.oldOrder n)
      (ℓ.chainNbhd P.toOperationParams 𝒳 2) θ) (hv : ∀ x, v x ∈ G.carrier)
    {U : SupportField G (𝔖₂).X} {ϑcol ϑf ϑ Cl Cfl cg t : ℝ} {Cβ : ℝ → ℝ} {χ : Site C.size → ℝ}
    {y : FlowArgument N C.toScales → Form1 N C.size}
    {g : FlowArgument N C.toScales → Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ}
    {𝒜 : LinkArgument N C.toScales → Form1 N C.size}
    {E : LinkArgument N C.toScales → LayerValues (Matrix (Fin N) (Fin N) ℂ) C.toScales}
    {υ : LinkArgument N C.toScales → Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ}
    (hfl : (𝔖₂).IsCollarFlowMap 𝔫.cubeTest.hG ν ϑcol Cfl cg Cβ U Zr t y g)
    (hl : (𝔖₂).IsChainLinkMap n ((C.pi n ℓ.ord_le).unionSites Y₂) 𝔫.cubeTest.hr 𝔫.cubeTest.hG ν
      ϑcol ϑf ϑ Cl U Zr χ 𝒜 E υ)
    {p₁ : FlowBase N C.toScales → Form1 N C.size → Form1 N C.size → Prop}
    {y₃ : FlowBase N C.toScales → Form1 N C.size → Form1 N C.size → Form1 N C.size}
    {k₃ : FlowBase N C.toScales → Form1 N C.size → Form1 N C.size → Site C.size →
      (Matrix (Fin N) (Fin N) ℂ)ˣ}
    (hF : h𝒳.IsFirstConfigMap hL 𝔫 Y p₁ y₃ k₃)
    {p : FlowBase N C.toScales → (Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ) → Form1 N C.size →
      ℓ.ChainArguments N → Prop}
    (hp : ∀ B g₂ 𝔄 A, p B g₂ 𝔄 A → p₁ B 𝔄 A.form₃ ∧
      (∃ τ₀ ≤ ϑ, (𝔖₂).IsLinkArgument n ((C.pi n ℓ.ord_le).unionSites Y₂) 𝔫.cubeTest.hG ν U Zr τ₀ ϑ
        (ℓ.secondPairArgument P 𝒳 𝔫 R s z Y₂ v A₀ θ B g₂ A (y₃ B 𝔄 A.form₃) (k₃ B 𝔄 A.form₃))) ∧
      h𝒳.IsSecondDefined hL 𝔫 R s Y Y₂ z v A₀ θ B 𝔄 A (y₃ B 𝔄 A.form₃) (k₃ B 𝔄 A.form₃)) :
    h𝒳.IsSecondConfigMap hL 𝔫 R s Y Y₂ z v A₀ θ p y₃ k₃
      (fun J ↦ y ⟨J.toFlowBase, 𝒜 J, E J⟩) (h𝒳.secondGauge hL 𝔫 Y₂ 𝒜 E υ g) := by
  have hYX₂ : (C.pi n ℓ.ord_le).unionSites Y₂ ⊆ (𝔖₂).X := (C.pi n ℓ.ord_le).subset_enlargeSites 1 _
  have hXY : (𝔖₂).X ⊆ (𝔖₃).Y := hYY
  have hYX : (𝔖₃).Y ⊆ (𝔖₃).X := (𝔖₃).Y_subset_X
  have hY₂Y : Y₂ ⊆ Y := CubeGrid.unionSites_subset_unionSites.1 (hYX₂.trans hXY)
  have hbc {x : Site C.size} (hx : x ∈ (𝔖₂).Y) :
      bc (𝔖₂).D'.toDomSeq x ∈ (C.pi n ℓ.ord_le).unionSites Y₂ :=
    bc_secondSetting_mem (mem_sdiff.1 hx).1
  have h𝔞₀ (B : FlowBase N C.toScales) (y₃ : Form1 N C.size) (x)
      (hx : ∀ X ∈ 𝒳, X ⊆ Y₂ → x ∉ ℓ.treatedBox P.toOperationParams X) (μ) :
      ℓ.secondForm P 𝒳 Y₂ v y₃ B.form A₀ μ x = 0 := secondForm_eq_zero hx μ
  constructor
  · intro 𝓔 _ _ B g₂ 𝔄 A e₀ hB hW h𝔄 hH₃ hH₂ J h hJ hh
    obtain rfl := funext hJ
    obtain rfl := funext hh
    obtain ⟨-, -, hD⟩ := hp _ _ _ _ hB.self_of_nhds
    obtain ⟨hy₃, hk₃⟩ := hF.holomorphic 𝓔 B 𝔄 (fun e ↦ (A e).form₃) e₀
      (hB.mono fun e he ↦ (hp _ _ _ _ he).1) hW h𝔄 hH₃
    -- the configuration of the pair and its averages in the components
    have hU (b) (hb : b ∈ bondsIn ((C.pi n ℓ.ord_le).unionSites Y)) :
        AnalyticAt ℂ (fun e ↦ ((A e).config b.1 b.2 : Mat)) e₀ :=
      (analyticAt_expMul (h𝔄 b (bondsIn_mono hYX hb)) (hW b (bondsIn_mono hYX hb))).congr
        (hB.mono fun e he ↦ by beta_reduce; rw [(hp _ _ _ _ he).2.2.config_eq])
    have hav (X) (hX : X ∈ 𝒳) (hX₂ : X ⊆ Y₂) (b)
        (hb : b ∈ C.bondsWithin n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X)) :
        AnalyticAt ℂ (fun e ↦ (C.complexAverages (A e).config n b.1 b.2 : Mat)) e₀ :=
      hD.areBoxFieldsDefined.analyticAt_complexAverages (U := fun e ↦ (A e).config) hU hX
        (hX₂.trans hY₂Y) hb
    -- the objects of the second link
    have hW₃ (d) (hd : d ∈ bondsIn ((C.pi n ℓ.ord_le).unionSites Y₂)) : AnalyticAt ℂ (fun e ↦
        (expMul (C.spacing 0 : ℂ) (y₃ (B e) (𝔄 e) (A e).form₃) (B e).config d.1 d.2 : Mat)) e₀ :=
      have hd := bondsIn_mono (hYX₂.trans (hXY.trans hYX)) hd
      analyticAt_expMul (hy₃ d hd) (hW d hd)
    have hinner := analyticAt_innerForm (v := v) h𝒳 hL 𝔫.toBoundaryParams.eMc_add_two_le hθ
      (fun e ↦ h𝔞₀ (B e) (y₃ (B e) (𝔄 e) (A e).form₃)) hW₃
        (hB.mono fun e he X hX hX₂ d hd ↦
          ((hp _ _ _ _ he).2.2.form X hX hX₂ d hd).imp_right And.left)
    have hT (x) (hx : x ∈ (C.pi n ℓ.ord_le).unionSites Y₂) :
        AnalyticAt ℂ (fun e ↦ (ℓ.secondPairTransform P 𝒳 𝔫 R s z v (A e)
          (k₃ (B e) (𝔄 e) (A e).form₃) x : Mat)) e₀ := by
      by_cases hxZ : x ∈ ℓ.chainReducedRegion P.toOperationParams 𝒳
      · simp only [secondPairTransform, secondTransform_of_mem hxZ]
        exact analyticAt_const
      · simp only [secondPairTransform, secondTransform, ite_eq_right hxZ, Units.val_mul]
        exact (analyticAt_referenceTransform (U := fun e ↦ (A e).config) h𝒳 hY₂ hD.isBoxPairDefined
          hav hx).fun_mul (hk₃ x (hXY (hYX₂ hx)))
    have hV (X) (hX : X ∈ 𝒳) (hX₂ : X ⊆ Y₂) (c) (hc : c ∈ ℓ.treatedBoxBonds P X) :
        AnalyticAt ℂ (fun e ↦ ((A e).cutReference n c.1 c.2 : Mat)) e₀ :=
      ((hD.isBoxPairDefined X hX hX₂).analyticAt_boxPairReference
        (W := fun e ↦ C.complexAverages (A e).config n) (hav X hX hX₂) ℓ.ord_le le_rfl
          ((h𝒳 X hX).treatedBoxBonds_subset_bondsWithin hc) fun h ↦ absurd h (lt_irrefl _)).congr
        (hB.mono fun e he ↦ by
          beta_reduce
          rw [(hp _ _ _ _ he).2.2.cutReference_eq X hX hX₂ c hc])
    have hexp (i) (hi) (b) (hb : b ∈ (𝔖₂).D'.layerBonds i hi)
        (hbY : b ∈ C.bondsWithin i hi (𝔖₂).Y) :=
      hD.isExponentDefined.analyticAt_secondExponent (e₀ := e₀) (U := fun e ↦ (A e).config)
        (h := fun e ↦ ℓ.secondPairTransform P 𝒳 𝔫 R s z v (A e) (k₃ (B e) (𝔄 e) (A e).form₃))
        (V₀ := fun e ↦ (A e).cutReference) (W := fun e ↦ expMul (C.spacing 0 : ℂ)
          (innerForm θ v (ℓ.secondForm P 𝒳 Y₂ v (y₃ (B e) (𝔄 e) (A e).form₃) (B e).form A₀))
            (expMul (C.spacing 0 : ℂ) (y₃ (B e) (𝔄 e) (A e).form₃) (B e).config))
        h1 hn hYc hY₂ hT hV (fun d hd ↦ analyticAt_expMul (hinner d) (hW₃ d hd)) hb hbY
    -- the maps of the two lemmata
    have hW₂ (b) (hb : b ∈ bondsIn (𝔖₂).X) := hW b (bondsIn_mono (hXY.trans hYX) hb)
    obtain ⟨h𝒜, hE, hυ⟩ := hl.holomorphic 𝓔 _ e₀ (hB.mono fun e he ↦ (hp _ _ _ _ he).2.1)
      ⟨hW₂, fun b hb ↦ hy₃ b (bondsIn_mono (hXY.trans hYX) hb), fun b _ ↦ hinner b, hH₂, hexp⟩
    obtain ⟨hy, hg⟩ := hfl.holomorphic 𝓔 (fun e ↦ ⟨LinkArgument.toFlowBase _, 𝒜 _, E _⟩) e₀
      (hB.mono fun e he ↦ (hp _ _ _ _ he).2.1.imp fun τ₀ h ↦
        (hl.isChainLink τ₀ h.1 ϑ le_rfl _ h.2).isFlowArgument) ⟨hW₂, h𝒜, hE⟩
    refine ⟨fun b _ ↦ hinner b, hexp, fun X hX hX₂ d hd ↦ analyticAt_boxForm h𝒳 hX hX₂ hW₃ hd
      (hB.mono fun e he ↦ ((hp _ _ _ _ he).2.2.form X hX hX₂ d hd).imp_right And.left), hT, hy,
        fun x hx ↦ ?_⟩
    simp only [secondGauge, Units.val_mul]
    exact ((hT _ (hbc hx)).fun_mul (hυ x hx)).fun_mul (RelativeAverage.inv_analyticAt (hg x hx))
  · rintro B g₂ 𝔄 A hB hW hg₀ hg₂ hF₃ hF₂ J h rfl rfl
    obtain ⟨h₁, ⟨τ₀, hτ₀, hJ⟩, hD⟩ := hp _ _ _ _ hB
    obtain ⟨hy₃, hk₃⟩ := hF.real B 𝔄 A.form₃ h₁ hW hg₀ hF₃
    have hG := 𝔫.cubeTest.hG
    have hU (b) (hb : b ∈ bondsIn ((C.pi n ℓ.ord_le).unionSites Y)) :
        A.config b.1 b.2 ∈ G.carrier := by
      rw [hD.config_eq]
      exact mul_mem ((hF₃ b (bondsIn_mono hYX hb)).1.2 _) (hW b (bondsIn_mono hYX hb))
    have hav (X) (hX : X ∈ 𝒳) (hX₂ : X ⊆ Y₂) (b)
        (hb : b ∈ C.bondsWithin n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X)) :=
      hD.areBoxFieldsDefined.complexAverages_mem hU hX (hX₂.trans hY₂Y) hb
    have hW₃ (d) (hd : d ∈ bondsIn ((C.pi n ℓ.ord_le).unionSites Y₂)) :
        expMul (C.spacing 0 : ℂ) (y₃ B 𝔄 A.form₃) B.config d.1 d.2 ∈ G.carrier :=
      have hd := bondsIn_mono (hYX₂.trans (hXY.trans hYX)) hd
      mul_mem ((hy₃ d hd).2 _) (hW d hd)
    have hinner := innerForm_mem_lie hG h𝒳 hL 𝔫.toBoundaryParams.eMc_add_two_le hθ hv
      (h𝔞₀ B (y₃ B 𝔄 A.form₃)) hW₃ hD.form
    have hT (x) (hx : x ∈ (C.pi n ℓ.ord_le).unionSites Y₂) :
        ℓ.secondPairTransform P 𝒳 𝔫 R s z v A (k₃ B 𝔄 A.form₃) x ∈ G.carrier := by
      rw [secondPairTransform, secondTransform]
      split_ifs
      · exact hv x
      · exact mul_mem (referenceTransform_mem h𝒳 hY₂ hD.isBoxPairDefined hav hx)
          (hk₃ x (hXY (hYX₂ hx)))
    have hV (X) (hX : X ∈ 𝒳) (hX₂ : X ⊆ Y₂) (c) (hc : c ∈ ℓ.treatedBoxBonds P X) :
        A.cutReference n c.1 c.2 ∈ G.carrier := by
      rw [hD.cutReference_eq X hX hX₂ c hc]
      exact (hD.isBoxPairDefined X hX hX₂).boxPairReference_self_mem (hav X hX hX₂)
        ((h𝒳 X hX).treatedBoxBonds_subset_bondsWithin hc)
    have hexp (i) (hi) (b) (hb : b ∈ (𝔖₂).D'.layerBonds i hi)
        (hbY : b ∈ C.bondsWithin i hi (𝔖₂).Y) :=
      hD.isExponentDefined.secondExponent_mem_lie h1 hn hYc hY₂ hT hV
        (fun d hd ↦ mul_mem ((hinner d).2 _) (hW₃ d hd)) hb hbY (hJ.exponent_mem i hi b hb hbY)
    have hW₂ (b) (hb : b ∈ bondsIn (𝔖₂).X) := hW b (bondsIn_mono (hXY.trans hYX) hb)
    obtain ⟨h𝒜, hE, hυ⟩ := hl.real τ₀ hτ₀ ϑ le_rfl _ hJ hW₂
      (fun b hb ↦ ⟨hy₃ b (bondsIn_mono (hXY.trans hYX) hb), hinner b,
        GaugeGroup.Ad_mem_lie (inv_mem (hk₃ _ (hXY (mem_bondsIn.1 hb).1))) (hF₂ b hb)⟩) hexp
    obtain ⟨hg, hy⟩ := hfl.real τ₀ _ (hl.isChainLink τ₀ hτ₀ ϑ le_rfl _ hJ).isFlowArgument hW₂ hg₂ h𝒜
      hE
    exact ⟨fun b _ ↦ hinner b, hexp, fun X hX hX₂ d hd ↦
      boxForm_mem_lie hG h𝒳 hX hX₂ hv hW₃ hd (hD.form X hX hX₂ d hd), hT, hy,
        fun x hx ↦ mul_mem (mul_mem (hT _ (hbc hx)) (hυ x hx)) (inv_mem (hg x hx))⟩

/-- **The objects of the second link are defined at small data** (Core, the proof of
`prop:second-configuration`), in terms of the number `ς`: there is `a > 0`, depending on `G`, `r`
and `L` only, and for `K₁ ≥ 1` there is `c > 0`, depending on `K₁` too, such that, if `a^v_0` and
the polydisc of the first link are small in terms of `a`, the reference field is regular near `Y₃`
with a constant `t ≤ c`, the first link has the properties `IsFirstOutput` with the constant `K₁`,
the bound `ϑ` of `prop:box-pair` and the constants `τ₀` and `t_Λ` are at most `ς`, and `Mς ≤ c`,
then the objects are defined at the pair. -/
theorem exists_isSecondDefined {r : ℝ} (hr : G.IsLogRadius r) (hG : G.LieInput) (L : ℕ) :
    ∃ a > (0 : ℝ), ∀ {K₁ : ℝ}, 1 ≤ K₁ → ∃ c > (0 : ℝ), ∀ {C : CubeSystem}, C.L = L → 2 ≤ C.mT →
      ∀ {n : ℕ} {ℓ : Label C n} {P : ROperationParams} {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)}
        {h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳} {hL : 28 ≤ C.L} {𝔫 : StageNumbers C G}
        {R : Finset (C.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)} {s : ℝ} {ν : FlowNumbers}
        {Y Y₂ : Finset (C.pi n ℓ.ord_le).Idx}
        {z : Finset (C.pi n ℓ.ord_le).Idx → BoxPairCentre C n G}
        {Zr : MinimiserCentre G C.toScales} {Z : ℓ.ChainCentre G} {Wp : Finset (Site C.size)},
      1 ≤ P.oldOrder n → P.oldOrder n < n → Cubes.IsConn Y₂ →
      (C.pi n ℓ.ord_le).unionSites Y ⊆ Wp ∪ ℓ.treatedRegion 𝒳 →
      (C.pi n ℓ.ord_le).enlargeSites 1 ((C.pi n ℓ.ord_le).unionSites Y₂) ⊆
        (C.pi n ℓ.ord_le).unionSites Y →
      (∀ X ∈ 𝒳, (X ∩ Y₂).Nonempty → X ⊆ Y₂) →
      (h𝒳.newSeqOn 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y)).HasCollar
        ((C.pi n ℓ.ord_le).unionSites Y) →
      0 ≤ ν.a₀v → ν.a₀v ≤ a → 0 ≤ Z.bound → Z.radius ≤ a → Z.bound * Z.radius ≤ a →
      ∀ {Cfl Cl e ϑ τ₀ t β tΛ ς : ℝ} {B : FlowBase N C.toScales} {𝔄 y₃ A₀ : Form1 N C.size}
        {A : ℓ.ChainArguments N} {k₃ v : Site C.size → GLN} {θ : Site C.size → ℝ}
        {h₀ : Finset (C.pi n ℓ.ord_le).Idx → GaugeTransform G.carrier (C.cellNum n)},
      IsReferenceField (h𝒳.firstSetting 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y))
        𝔫.cubeTest.hG t (SupportField.restrict _ Z.base) →
      h𝒳.IsFirstOutput hL 𝔫 R s ν Y Y₂ z Zr Z Wp Cfl Cl e K₁ ϑ τ₀ ς B 𝔄 A h₀ y₃ k₃ →
      ℓ.IsSecondBoxes P 𝒳 Y₂ β tΛ Z.base.toConfig h₀ v A₀ →
      IsHoleCutoff C.toScales 𝔫.toBoundaryParams.eMc (P.oldOrder n)
        (ℓ.chainNbhd P.toOperationParams 𝒳 2) θ →
      A.config = expMul (C.spacing 0 : ℂ) 𝔄 B.config → 0 ≤ ϑ → 0 ≤ t → 0 ≤ τ₀ → 0 ≤ tΛ →
      ϑ ≤ ς → t ≤ c → τ₀ ≤ ς → tΛ ≤ ς → C.M * ς ≤ c →
      h𝒳.IsSecondDefined hL 𝔫 R s Y Y₂ z v A₀ θ B 𝔄 A y₃ k₃ := by
  obtain ⟨a, ha, H₁⟩ := exists_isSecondFrame_of_isFirstOutput (G := G) hr hG L
  obtain ⟨c₂, hc₂, H₂⟩ := exists_isSecondExponentDefined (G := G) hr hG L
  refine ⟨a, ha, fun {K₁} hK₁ ↦ ?_⟩
  obtain ⟨c₁, hc₁, K, hK, H₁⟩ := H₁ hK₁
  refine ⟨min c₁ (min c₂ (min (c₂ / (2 * K₁ + 2 * K)) (1 / (2 * K)))), by positivity, ?_⟩
  intro C hCL hmT n ℓ P 𝒳 h𝒳 hL 𝔫 R s ν Y Y₂ z Zr Z Wp h1 hn hYc hYp hY₂ hY hcol ha₀ ha' hBd hZρ
    hBρ Cfl Cl e ϑ τ₀ t β tΛ ς B 𝔄 y₃ A₀ A k₃ v θ h₀ hU hF hv hθ hA hϑ ht hτ₀ htΛ hϑς htc hτς htΛς
    hς
  simp only [le_min_iff] at hς htc
  have hς₃ := (le_div_iff₀ (by positivity)).1 hς.2.2.1
  have hς₄ := (le_div_iff₀ (by positivity)).1 hς.2.2.2
  have hM : (1 : ℝ) ≤ C.M := by exact_mod_cast (Nat.one_le_iff_ne_zero.2 (pow_pos C.L_pos _).ne')
  have hς₀ : 0 ≤ ς := hτ₀.trans hτς
  have hςM : ς ≤ C.M * ς := le_mul_of_one_le_left hς₀ hM
  have hKς : K * ς ≤ K * (C.M * ς) := by gcongr
  obtain ⟨F, -⟩ := H₁ hCL hmT hYp hY₂ hY hcol ha₀ ha' hBd hZρ hBρ hF hv hθ hϑ hτ₀ htΛ hϑς hτς htΛς
    hς.1
  have hYY := ((C.pi n ℓ.ord_le).subset_enlargeSites 1 ((C.pi n ℓ.ord_le).unionSites Y₂)).trans hY₂
  obtain ⟨A', hAe, hA'⟩ := hF.isFirstFrame.exists_form_base hYY
  have hsum : K₁ * (τ₀ + ς) + K * ς + K * (C.M * ς) ≤ (2 * K₁ + 2 * K) * (C.M * ς) := by
    have : K₁ * (τ₀ + ς) ≤ K₁ * (C.M * ς + C.M * ς) := by gcongr; linarith
    linarith
  exact
    { config_eq := hA
      areBoxFieldsDefined := hF.areBoxFieldsDefined
      isBoxPairDefined := fun X hX hXY ↦ (hF.boxPair X hX hXY).isBoxPairDefined
      cutReference_eq := hF.cutReference_eq
      form := fun X hX hXY d hd ↦ by
        obtain ⟨h₁, h₂⟩ := F.form_le X hX hXY d hd
        refine ⟨F.gauge_eq X hX hXY d hd, ?_, h₁⟩
        have := mul_le_mul_of_nonneg_right (C.spacing_monotone n.zero_le)
          (norm_nonneg (ℓ.secondForm P 𝒳 Y₂ v y₃ B.form A₀ d.1 d.2))
        linarith [Real.log_two_gt_d9]
      isExponentDefined := H₂ hCL hmT 𝔫.one_le_eMc h1 hn hYc hY hY₂ F
        (fun x hx μ ↦ secondForm_eq_zero hx μ)
        (hYY.trans ((C.pi n ℓ.ord_le).subset_enlargeSites 1 _)) ht htc.2.1 hU.mem_regularFields hAe
          hA' (by positivity) (by positivity) (by positivity) (hsum.trans (by linarith)) }

end Label.AreSmallOld

end CoreLean.WilsonLoop
