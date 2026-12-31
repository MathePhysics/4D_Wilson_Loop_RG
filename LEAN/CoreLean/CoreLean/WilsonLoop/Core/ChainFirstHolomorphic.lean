module

public import CoreLean.WilsonLoop.Core.ChainFirstBoxes
public import CoreLean.WilsonLoop.Core.FinerSecondOrder

/-!
# The first configuration is holomorphic in the data, and real at real data

Core (`Continuum Limit Drafts/BALABAN_CORE.tex`), the last sentence of `prop:second-configuration`,
for the first configuration `c₃ = (e^{ia₀𝔶₃}W₀)^{k₃}`: "All these objects are holomorphic functions
of the parameters on which `W₀`, `𝔄`, `𝐇₃`, and `𝐇'₂` depend holomorphically, and at a real argument
and real fields […] has its values in `G` and […] in `𝔤`."

The field `𝔶₃` and the transformation `k₃` are the compositions of the maps of `lem:chain-link` and
`lem:collar-flow`, which have these properties (`LocalisedSetting.IsChainLinkMap`,
`LocalisedSetting.IsCollarFlowMap`), with the data `Label.firstLinkArgument` of the link and the
transformation `hd⁻¹` of the boxes, which are functions of `W₀`, `𝔄` and `𝐇₃`
(`Label.AreBoxFieldsDefined`).

## Main definitions

* `Label.firstFlowArgument`: the data of `lem:collar-flow` for the first configuration.
* `Label.AreSmallOld.firstTransform`: the transformation `k₃ = hd⁻¹ υ g⁻¹`.
* `Label.AreSmallOld.IsFirstConfigMap`: the holomorphy and the real values of the field `𝔶₃` and
  the transformation `k₃` as functions of the base, `𝔄` and `𝐇₃`.

## Main statements

* `Label.AreSmallOld.isFirstConfigMap`: the maps of the first configuration have these properties.

## References

* Core, `prop:second-configuration`, `prop:first-configuration`, `lem:collar-flow`,
  `lem:chain-link`, `def:box-pair`(i).
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open AverageHolo Blocks SequenceIndex SmallFieldBlocks

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

omit [CompactSpace G.carrier] in
/-- The hypotheses of `lem:chain-link` on its data with a larger bound `s`. -/
theorem LocalisedSetting.IsLinkArgument.mono {S : Scales} {e e' : ℕ} {he : e ≤ S.mT}
    {he' : e' ≤ S.mT} {R R' : ℕ} [NeZero R] [NeZero R'] {𝔖 : LocalisedSetting he R he' R'}
    {n : ℕ} {Y₀ : Finset (Site S.size)} {hG : G.LieInput} {ν : FlowNumbers}
    {U : SupportField G 𝔖.X} {Z : MinimiserCentre G S} {τ₀ s s' : ℝ} {J : LinkArgument N S}
    (h : 𝔖.IsLinkArgument n Y₀ hG ν U Z τ₀ s J) (hs : s ≤ s') :
    𝔖.IsLinkArgument n Y₀ hG ν U Z τ₀ s' J :=
  { h with
    exists_le := h.exists_le.imp fun _ ↦ .imp fun _ ↦ .imp_left (·.trans hs)
    norm_le := fun b hb ↦ (h.norm_le b hb).trans hs }

namespace Label.AreSmallOld

variable {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : ROperationParams}
  {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)}

variable (ℓ P 𝒳) in
/-- **The data of `lem:collar-flow` for the first configuration** (Core, `prop:first-configuration`
with `lem:chain-link`): the base, and the form `𝒜` and the function `E` of `lem:chain-link` at the
data `Label.firstLinkArgument`, for the maps `𝒜` and `E` of that lemma. -/
def _root_.CoreLean.WilsonLoop.Label.firstFlowArgument (𝔫 : StageNumbers C G)
    (R : Finset (C.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)) (s : ℝ)
    (z : Finset (C.pi n ℓ.ord_le).Idx → BoxPairCentre C n G)
    (𝒜 : LinkArgument N C.toScales → Form1 N C.size)
    (E : LinkArgument N C.toScales → LayerValues (Matrix (Fin N) (Fin N) ℂ) C.toScales)
    (B : FlowBase N C.toScales) (𝔄 H₃ : Form1 N C.size) : FlowArgument N C.toScales :=
  ⟨B, 𝒜 (ℓ.firstLinkArgument P 𝒳 𝔫 R s z B 𝔄 H₃), E (ℓ.firstLinkArgument P 𝒳 𝔫 R s z B 𝔄 H₃)⟩

/-- **The transformation `k₃ = hd⁻¹ υ g⁻¹`** (Core, `prop:first-configuration`, `eq:link`): the
transformation `hd⁻¹` of the boxes, continued by `1`, and the function `υ` of `lem:chain-link`, both
at the points of the determining set of the localised sequence, and the transformation `g` of
`lem:collar-flow`, for the maps `𝒜`, `E`, `υ` and `g` of the two lemmata; on the support of the
link, and continued by `1`: the second link reads `k₃` also at the sites next to the support. -/
def firstTransform (h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳) (hL : 28 ≤ C.L)
    (𝔫 : StageNumbers C G) (R : Finset (C.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)) (s : ℝ)
    (Y : Finset (C.pi n ℓ.ord_le).Idx) (z : Finset (C.pi n ℓ.ord_le).Idx → BoxPairCentre C n G)
    (𝒜 : LinkArgument N C.toScales → Form1 N C.size)
    (E : LinkArgument N C.toScales → LayerValues (Matrix (Fin N) (Fin N) ℂ) C.toScales)
    (υ : LinkArgument N C.toScales → Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ)
    (g : FlowArgument N C.toScales → Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ)
    (B : FlowBase N C.toScales) (𝔄 H₃ : Form1 N C.size) (x : Site C.size) :
    (Matrix (Fin N) (Fin N) ℂ)ˣ :=
  if x ∈ (h𝒳.firstSetting 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y)).Y then
  ℓ.boxTransform P 𝒳 𝔫 R s z (expMul (C.spacing 0 : ℂ) 𝔄 B.config) (bc (h𝒳.firstSetting
    𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y)).D'.toDomSeq x) *
      υ (ℓ.firstLinkArgument P 𝒳 𝔫 R s z B 𝔄 H₃) (bc (h𝒳.firstSetting 𝔫.toBoundaryParams hL
        ((C.pi n ℓ.ord_le).unionSites Y)).D'.toDomSeq x) *
      (g (ℓ.firstFlowArgument P 𝒳 𝔫 R s z 𝒜 E B 𝔄 H₃) x)⁻¹
  else 1

/-- `k₃` on the support of the first link. -/
theorem firstTransform_of_mem {h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳} {hL : 28 ≤ C.L}
    {𝔫 : StageNumbers C G} {R : Finset (C.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)} {s : ℝ}
    {Y : Finset (C.pi n ℓ.ord_le).Idx} {z : Finset (C.pi n ℓ.ord_le).Idx → BoxPairCentre C n G}
    {𝒜 : LinkArgument N C.toScales → Form1 N C.size}
    {E : LinkArgument N C.toScales → LayerValues (Matrix (Fin N) (Fin N) ℂ) C.toScales}
    {υ : LinkArgument N C.toScales → Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ}
    {g : FlowArgument N C.toScales → Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ}
    {B : FlowBase N C.toScales} {𝔄 H₃ : Form1 N C.size} {x : Site C.size}
    (hx : x ∈ (h𝒳.firstSetting 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y)).Y) :
    h𝒳.firstTransform hL 𝔫 R s Y z 𝒜 E υ g B 𝔄 H₃ x =
      ℓ.boxTransform P 𝒳 𝔫 R s z (expMul (C.spacing 0 : ℂ) 𝔄 B.config) (bc (h𝒳.firstSetting
    𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y)).D'.toDomSeq x) *
      υ (ℓ.firstLinkArgument P 𝒳 𝔫 R s z B 𝔄 H₃) (bc (h𝒳.firstSetting 𝔫.toBoundaryParams hL
        ((C.pi n ℓ.ord_le).unionSites Y)).D'.toDomSeq x) *
      (g (ℓ.firstFlowArgument P 𝒳 𝔫 R s z 𝒜 E B 𝔄 H₃) x)⁻¹
  := ite_eq_left hx

/-- `k₃ = 1` off the support of the first link. -/
theorem firstTransform_of_notMem {h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳} {hL : 28 ≤ C.L}
    {𝔫 : StageNumbers C G} {R : Finset (C.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)} {s : ℝ}
    {Y : Finset (C.pi n ℓ.ord_le).Idx} {z : Finset (C.pi n ℓ.ord_le).Idx → BoxPairCentre C n G}
    {𝒜 : LinkArgument N C.toScales → Form1 N C.size}
    {E : LinkArgument N C.toScales → LayerValues (Matrix (Fin N) (Fin N) ℂ) C.toScales}
    {υ : LinkArgument N C.toScales → Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ}
    {g : FlowArgument N C.toScales → Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ}
    {B : FlowBase N C.toScales} {𝔄 H₃ : Form1 N C.size} {x : Site C.size}
    (hx : x ∉ (h𝒳.firstSetting 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y)).Y) :
    h𝒳.firstTransform hL 𝔫 R s Y z 𝒜 E υ g B 𝔄 H₃ x = 1 := ite_eq_right hx

omit [NeZero N] [CompactSpace G.carrier] in
/-- The blocks of the determining set of the localised sequence of the first link lie in the cells
of `T^{(n)}`: a union of cells contains the point of a block iff it contains one of its sites. -/
theorem bc_firstSetting_mem_iff {h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳}
    {hL : 28 ≤ C.L} {𝔟 : BoundaryParams C G} {Y₃ T : Finset (Site C.size)}
    (hT : (C.cells n ℓ.ord_le).IsUnion T) {x : Site C.size} :
    bc (h𝒳.firstSetting 𝔟 hL Y₃).D'.toDomSeq x ∈ T ↔ x ∈ T :=
  DomainSeq.bc_toDomSeq_mem_iff ℓ.ord_le hT <| DomainSeq.sc_le_of_notMem <| by
    rw [firstSetting_D', newSeqOn, DomainSeq.localisedSeq_Ω_of_lt n.lt_succ_self]
    exact notMem_empty _

variable (h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳) (hL : 28 ≤ C.L) (𝔫 : StageNumbers C G)
  (Y : Finset (C.pi n ℓ.ord_le).Idx)

/-- The setting of the new sequence and the domain `Y₃`. -/
local notation "𝔖₃" =>
  firstSetting h𝒳 (StageNumbers.toBoundaryParams 𝔫) hL (CubeGrid.unionSites (C.pi n ℓ.ord_le) Y)

/-- **The field `𝔶₃` and the transformation `k₃` of the first configuration as functions of the
data** (Core, the last sentence of `prop:second-configuration`), for the triples `(W₀, 𝔄, 𝐇₃)` with
the property `p`:

* they are holomorphic in the parameters on which `W₀`, `𝔄` and `𝐇₃` depend holomorphically.  The
  form `𝐒₀` and the transformation `g₀` of the base are determined by `W₀`, so that nothing is asked
  of them;
* for a gauge field `W₀`, `g₀` with values in `G`, and `𝔄`, `𝐇₃` with values in `𝔤`, the values of
  `𝔶₃` are in `𝔤` and those of `k₃` in `G`. -/
structure IsFirstConfigMap (p : FlowBase N C.toScales → Form1 N C.size → Form1 N C.size → Prop)
    (y : FlowBase N C.toScales → Form1 N C.size → Form1 N C.size → Form1 N C.size)
    (k : FlowBase N C.toScales → Form1 N C.size → Form1 N C.size → Site C.size → GLN) : Prop where
  holomorphic : ∀ (𝓔 : Type) [NormedAddCommGroup 𝓔] [NormedSpace ℂ 𝓔]
    (B : 𝓔 → FlowBase N C.toScales) (𝔄 H₃ : 𝓔 → Form1 N C.size) (e₀ : 𝓔),
    (∀ᶠ e in nhds e₀, p (B e) (𝔄 e) (H₃ e)) →
    (∀ b ∈ bondsIn (𝔖₃).X, AnalyticAt ℂ (fun e ↦ ((B e).config b.1 b.2 : Mat)) e₀) →
    (∀ b ∈ bondsIn (𝔖₃).X, AnalyticAt ℂ (fun e ↦ 𝔄 e b.1 b.2) e₀) →
    (∀ b ∈ bondsIn (𝔖₃).X, AnalyticAt ℂ (fun e ↦ H₃ e b.1 b.2) e₀) →
    (∀ b ∈ bondsIn (𝔖₃).X, AnalyticAt ℂ (fun e ↦ y (B e) (𝔄 e) (H₃ e) b.1 b.2) e₀) ∧
      ∀ x, AnalyticAt ℂ (fun e ↦ (k (B e) (𝔄 e) (H₃ e) x : Mat)) e₀
  real : ∀ B 𝔄 H₃, p B 𝔄 H₃ → (∀ b ∈ bondsIn (𝔖₃).X, B.config b.1 b.2 ∈ G.carrier) →
    (∀ x ∈ (𝔖₃).Y, B.gauge x ∈ G.carrier) →
    (∀ b ∈ bondsIn (𝔖₃).X, 𝔄 b.1 b.2 ∈ G.lie ∧ H₃ b.1 b.2 ∈ G.lie) →
    (∀ b ∈ bondsIn (𝔖₃).X, y B 𝔄 H₃ b.1 b.2 ∈ G.lie) ∧ ∀ x, k B 𝔄 H₃ x ∈ G.carrier

variable {h𝒳 hL 𝔫 Y}

omit [NeZero N] [CompactSpace G.carrier] in
/-- The properties for fewer data. -/
theorem IsFirstConfigMap.mono
    {p p' : FlowBase N C.toScales → Form1 N C.size → Form1 N C.size → Prop}
    {y : FlowBase N C.toScales → Form1 N C.size → Form1 N C.size → Form1 N C.size}
    {k : FlowBase N C.toScales → Form1 N C.size → Form1 N C.size → Site C.size →
      (Matrix (Fin N) (Fin N) ℂ)ˣ}
    (h : h𝒳.IsFirstConfigMap hL 𝔫 Y p y k) (hp : ∀ B 𝔄 H₃, p' B 𝔄 H₃ → p B 𝔄 H₃) :
    h𝒳.IsFirstConfigMap hL 𝔫 Y p' y k where
  holomorphic 𝓔 _ _ B 𝔄 H₃ e₀ hq := h.holomorphic 𝓔 B 𝔄 H₃ e₀ (hq.mono fun _ ↦ hp _ _ _)
  real B 𝔄 H₃ hq := h.real B 𝔄 H₃ (hp _ _ _ hq)

variable {R : Finset (C.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)} {s : ℝ} {ν : FlowNumbers}
  {z : Finset (C.pi n ℓ.ord_le).Idx → BoxPairCentre C n G} {Zr : MinimiserCentre G C.toScales}

/-- **The maps of the first configuration are holomorphic, and real at real data** (Core, the last
sentence of `prop:second-configuration`), in one setting: for the maps `𝔶`, `g` of
`lem:collar-flow` and `𝒜`, `E`, `υ` of `lem:chain-link`, and the triples `(W₀, 𝔄, 𝐇₃)` at which the
data `Label.firstLinkArgument` satisfy the hypotheses of `lem:chain-link` and the averages of
`e^{ia₀𝔄}W₀` and the fields of the boxes are defined. -/
theorem isFirstConfigMap (hY : Cubes.IsUnionOfComponents 𝒳 Y) {U : SupportField G (𝔖₃).X}
    {ϑcol ϑf ϑ Cl Cfl cg t : ℝ} {Cβ : ℝ → ℝ} {χ : Site C.size → ℝ}
    {y : FlowArgument N C.toScales → Form1 N C.size}
    {g : FlowArgument N C.toScales → Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ}
    {𝒜 : LinkArgument N C.toScales → Form1 N C.size}
    {E : LinkArgument N C.toScales → LayerValues (Matrix (Fin N) (Fin N) ℂ) C.toScales}
    {υ : LinkArgument N C.toScales → Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ}
    (hfl : (𝔖₃).IsCollarFlowMap 𝔫.cubeTest.hG ν ϑcol Cfl cg Cβ U Zr t y g)
    (hl : (𝔖₃).IsChainLinkMap n ((C.pi n ℓ.ord_le).unionSites Y) 𝔫.cubeTest.hr 𝔫.cubeTest.hG ν ϑcol ϑf ϑ Cl U Zr χ 𝒜 E υ)
    {p : FlowBase N C.toScales → Form1 N C.size → Form1 N C.size → Prop}
    (hp : ∀ B 𝔄 H₃, p B 𝔄 H₃ →
      (∃ τ₀ ≤ ϑ, (𝔖₃).IsLinkArgument n ((C.pi n ℓ.ord_le).unionSites Y) 𝔫.cubeTest.hG ν U Zr τ₀ ϑ
        (ℓ.firstLinkArgument P 𝒳 𝔫 R s z B 𝔄 H₃)) ∧
      ℓ.AreBoxFieldsDefined P 𝒳 𝔫 R s Y z (expMul (C.spacing 0 : ℂ) 𝔄 B.config)) :
    h𝒳.IsFirstConfigMap hL 𝔫 Y p (fun B 𝔄 H₃ ↦ y (ℓ.firstFlowArgument P 𝒳 𝔫 R s z 𝒜 E B 𝔄 H₃))
      (h𝒳.firstTransform hL 𝔫 R s Y z 𝒜 E υ g) := by
  have hYX := (𝔖₃).Y_subset_X
  have hbc {x : Site C.size} (hx : x ∈ (𝔖₃).Y) :
      bc (𝔖₃).D'.toDomSeq x ∈ (C.pi n ℓ.ord_le).unionSites Y :=
    (bc_firstSetting_mem_iff (h𝒳 := h𝒳) (hL := hL) (𝔟 := 𝔫.toBoundaryParams)
      (Y₃ := (C.pi n ℓ.ord_le).unionSites Y) (isUnion_cells_unionSites ℓ Y)).2
        (mem_inter.1 hx).1
  constructor
  · intro 𝓔 _ _ B 𝔄 H₃ e₀ hB hW h𝔄 hH
    obtain ⟨-, hD⟩ := hp _ _ _ hB.self_of_nhds
    have hU (b) (hb : b ∈ bondsIn (𝔖₃).Y) :
        AnalyticAt ℂ (fun e ↦ (expMul (C.spacing 0 : ℂ) (𝔄 e) (B e).config b.1 b.2 : Mat)) e₀ :=
      analyticAt_expMul (h𝔄 b (bondsIn_mono hYX hb)) (hW b (bondsIn_mono hYX hb))
    obtain ⟨hA, hE, hυ⟩ := hl.holomorphic 𝓔
      (fun e ↦ ℓ.firstLinkArgument P 𝒳 𝔫 R s z (B e) (𝔄 e) (H₃ e)) e₀
      (hB.mono fun e he ↦ (hp _ _ _ he).1) ⟨hW, h𝔄, fun _ _ ↦ analyticAt_const, hH,
        fun i hi b hb hbY ↦ hD.analyticAt_firstExponent
          (U := fun e ↦ expMul (C.spacing 0 : ℂ) (𝔄 e) (B e).config) hU h𝒳 hY hb
            (Scales.bondsWithin_mono (h𝒳.firstSetting_Y_subset 𝔫.toBoundaryParams hL _) hbY)⟩
    obtain ⟨hy, hg⟩ := hfl.holomorphic 𝓔
      (fun e ↦ ℓ.firstFlowArgument P 𝒳 𝔫 R s z 𝒜 E (B e) (𝔄 e) (H₃ e)) e₀
      (hB.mono fun e he ↦ (hp _ _ _ he).1.imp fun τ₀ h ↦
        (hl.isChainLink τ₀ h.1 ϑ le_rfl _ h.2).isFlowArgument) ⟨hW, hA, hE⟩
    refine ⟨hy, fun x ↦ ?_⟩
    by_cases hx : x ∈ (𝔖₃).Y
    swap
    · simp only [firstTransform_of_notMem hx]
      exact analyticAt_const
    simp only [firstTransform_of_mem hx, Units.val_mul]
    exact ((hD.analyticAt_boxTransform
      (U := fun e ↦ expMul (C.spacing 0 : ℂ) (𝔄 e) (B e).config) hU h𝒳 hY (hbc hx)).fun_mul
        (hυ x hx)).fun_mul (RelativeAverage.inv_analyticAt (hg x hx))
  · intro B 𝔄 H₃ hB hW hg₀ hF
    obtain ⟨⟨τ₀, hτ₀, hJ⟩, hD⟩ := hp _ _ _ hB
    have hU (b) (hb : b ∈ bondsIn (𝔖₃).Y) :
        expMul (C.spacing 0 : ℂ) 𝔄 B.config b.1 b.2 ∈ G.carrier :=
      mul_mem ((hF b (bondsIn_mono hYX hb)).1.2 _) (hW b (bondsIn_mono hYX hb))
    obtain ⟨hA, hE, hυ⟩ := hl.real τ₀ hτ₀ ϑ le_rfl _ hJ hW
      (fun b hb ↦ ⟨(hF b hb).1, G.zero_mem_lie, (hF b hb).2⟩)
      fun i hi b hb hbY ↦ hD.firstExponent_mem_lie hU h𝒳 hY hb
        (Scales.bondsWithin_mono (h𝒳.firstSetting_Y_subset 𝔫.toBoundaryParams hL _) hbY)
          (hJ.exponent_mem i hi b hb hbY)
    obtain ⟨hg, hy⟩ := hfl.real τ₀ _ (hl.isChainLink τ₀ hτ₀ ϑ le_rfl _ hJ).isFlowArgument hW hg₀ hA
      hE
    refine ⟨hy, fun x ↦ ?_⟩
    by_cases hx : x ∈ (𝔖₃).Y
    · rw [firstTransform_of_mem hx]
      exact mul_mem (mul_mem (hD.boxTransform_mem hU h𝒳 hY (hbc hx)) (hυ x hx)) (inv_mem (hg x hx))
    · rw [firstTransform_of_notMem hx]
      exact one_mem _

end Label.AreSmallOld

end CoreLean.WilsonLoop
