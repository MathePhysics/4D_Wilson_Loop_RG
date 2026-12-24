module

public import CoreLean.LayerPairStatement
public import CoreLean.RetainedChainTransport

@[expose] public section

/-! # `def:layer-pair`(ii) and the statement of `lem:layer-pair`(i)–(v)

BALABAN_CORE.tex, l. 9440–9465 (with `def:cube-gauge`, l. 8232–8240, `def:covariant-gauge`, l. 8290, and
`def:scale-cubes`, l. 9127–9131).

* `blockChainTransport`: the matrix `W(y, x)` of `lem:block-average-transports` for a configuration `𝐕` of a sequence
  `T`, scales `0` and `j`, at a fine site `x` of the block `Δ(y)` of the point `y` of the layer `j` of the determining
  set of `T`: the product `𝐕^{(j−1)}(y_j, y_{j−1}) ⋯ 𝐕^{(0)}(y_1, y_0)` of the mean transports of the averages along the
  chain of `x` (`chainTransport`), `id` for `j = 0`.
* `SupportChart.fieldAt`, `criticalAt`, `wBAt`, `transportAt`: `𝓗(𝔟_B)`, `𝐔^Y`, the transformation `w_B` of
  `thm:background-field`(iii) (the admissible transformation of `e^{ia₀𝓗}U₀` at the base `U₀`, so that
  `(𝐔^Y)^{w_B}` is the moved configuration `U(B)` of `lem:support-moved-minimiser`), and the transports
  `T(x) = w_B(x)⁻¹W(y, x)` of `def:layer-pair`(ii), formed with the data of a chart at the configuration `𝐕` (the
  chart's own `𝐔 = V` gives `field`, `critical`, `wB`, `transport`); `transportForm` is `A ↦ A^T`.
* `IsScaleCube`: the cubes at scale `m` of `def:scale-cubes`(i), of side `2Ma_m`, unions of `2⁴` cubes of `π_m`.
* `CubePairRep`: the conditions on a representative of `𝔘^c_j(□₀; α'₀, α'₁)` of `def:cube-gauge` (conditions
  (i)–(iii) of `def:pair-space` with `X = □₀`, (i) the bound of the plaquettes of the real part alone, and (iv) for the
  order `j` and `Z = □₀` only, for the derived minimiser `U_{j,□₀}(𝐔; U)`).
* `LayerPairStatement`: `lem:layer-pair`(i)–(v).

In (iv) the last assertion is stated for every pair `(w, 𝔥)` with `U_{l,□₀}(𝐔^Y; U₀)^w = e^{ia₀𝔥}` on the bonds of
`□₀` (`def:cube-gauge`(i) at the representative), which includes the gauge of `prop:cube-gauge`; the proof of
`lem:covariant-gauge`(iii) gives it for every such pair, since the transformation of the second assertion and the
transports `T_𝐔` satisfy the same recursion. -/

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators LatticePaths PairConcrete
  RetainedVariational RetainedGauge MultiscaleAverages Logarithm BlockFormDirichlet BlockPaths WalkLocal

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Fine[" T "]" => Site (SequenceAverages.N0 T)
local notation "Cfg[" T "]" => Config N (SequenceAverages.N0 T)
local notation "Forms[" T "]" => Form1 N (SequenceAverages.N0 T)
local notation "Torus[" T "]" => Tor (ellT (SeqDom.L T) (SeqDom.mT T))

/-! ### Transports, moves, and gauge transformations of configurations on a support -/

/-- **`W(y, x)`** (`lem:block-average-transports`) for a configuration `𝐕` of `T`, scales `0` and `j`, at a fine site
`x` of the block `Δ(y)` of the point `y` of the layer `j` of the determining set of `T` (`determiningBlockOfFine`):
the product of the mean transports of the averages of `𝐕` along the chain of `x`, `id` for `j = 0`. -/
def blockChainTransport (T : SeqDom) (V : Cfg[T]) (x : Fine[T]) : Matˣ :=
  RetainedChainTransport.chainTransport T .mean V 0 x (determiningBlockOfFine T x).val.1
    (by rw [Nat.zero_add]; exact (determiningBlockOfFine T x).property.1)

/-- `A^T(b) = Ad_{T(b₋)}A(b)` for transports `T` of the fine sites. -/
def transportForm {T : SeqDom} (Tr : Fine[T] → Matˣ) (A : Forms[T]) : Forms[T] :=
  fun μ x => Ad (Tr x) (A μ x)

/-- The configuration `e^{ia₀A'}U` on the bonds of a support. -/
def supportMove {T : SeqDom} {W : Set Fine[T]} (U : SupportedConfig T W N) (A' : supportBondSet T W → Mat) :
    SupportedConfig T W N :=
  fun b => expU ((Complex.I * aC T) • A' b) * U b

/-- The transform `U^k(b) = k(b₋)U(b)k(b₊)⁻¹` of a configuration on the bonds of a support. -/
def supportGauge {T : SeqDom} {W : Set Fine[T]} (U : SupportedConfig T W N) (k : Fine[T] → Matˣ) :
    SupportedConfig T W N :=
  restrictSupport T W ((supportedConfigValue T W U).gauge k)

/-- `k̄`: the gauge transformation which on the block `Δ(y)` of each point `y` of the determining set of `T` equals
`k(y)`. -/
def blockConst (T : SeqDom) (k : Fine[T] → Matˣ) (x : Fine[T]) : Matˣ :=
  k (crd T 0 (determiningBlockOfFine T x).val.2)

/-- The unit of the lowest layer of `S` which contains a corner of the plaquette `p_{μν}(x)`. -/
def plaqUnit (S : SeqDom) (μ ν : Fin 4) (x : Fine[S]) : ℝ :=
  min (min (vectorBlockSpacing S x) (vectorBlockSpacing S (x + unit _ μ)))
    (min (vectorBlockSpacing S (x + unit _ ν)) (vectorBlockSpacing S (x + unit _ μ + unit _ ν)))

/-- The unit of the lowest layer of `S` which contains an end of the bond `(μ, x)`. -/
def bondUnit (S : SeqDom) (μ : Fin 4) (x : Fine[S]) : ℝ :=
  min (vectorBlockSpacing S x) (vectorBlockSpacing S (x + unit _ μ))

/-! ### `def:layer-pair` at a configuration, through a chart -/

section Chart

variable (hG : G.LieInput) (Q : SeqDom) (P : DerivedConstants hG Q.L) (hm : P.m₁ ≤ Q.mM) (Y : Set (Torus[Q]))

local notation "T" => retainedBaseReblock Q P.m₁ hm (retained_base_cells hm)
local notation "Yf" => SeqDom.ef T ⁻¹' Y
local notation "Ωi" => retainedSupportInner Q P.m₁ P.R₁ Y

variable {hG Q P hm Y}

/-- **`𝓗(𝔟_B)` at a configuration `𝐕`**, formed with the data of the chart (`U₀`, the inner charts `D`, `F₀`) and the
deviation `B` of `𝐕` from the data of `U`; `SupportChart.field` is the case `𝐕 = V`. -/
def SupportChart.fieldAt {U V : SupportedConfig T Yf N} (d : SupportChart hG Q P hm Y U V)
    (V' : SupportedConfig T Yf N) : Forms[T] :=
  retainedSupportMovedForm hG Yf Ωi d.hΩ (supportedConfigValue T Yf d.U₀) (supportData hG Q P hm Y U) d.D d.F₀
    (supportDeviation hG Q P hm Y U V')

/-- **`𝐔^Y = e^{ia₀𝓗(𝔟_B)}U₀` at a configuration `𝐕`**. -/
def SupportChart.criticalAt {U V : SupportedConfig T Yf N} (d : SupportChart hG Q P hm Y U V)
    (V' : SupportedConfig T Yf N) : Cfg[T] :=
  AverageHolo.moveC (supportedConfigValue T Yf d.U₀) (aC T • d.fieldAt V')

/-- **`w_B`** (`thm:background-field`(iii)) at a configuration `𝐕`: the admissible transformation of `𝐔^Y` at the base
`U₀` (`(𝐔^Y)^{w_B}` is `U(B)` of `lem:support-moved-minimiser`, `supportMovedConfig`). -/
def SupportChart.wBAt {U V : SupportedConfig T Yf N} (d : SupportChart hG Q P hm Y U V)
    (V' : SupportedConfig T Yf N) : Fine[T] → Matˣ :=
  principalAdmissibleTransformation T .mean (supportedConfigValue T Yf d.U₀) (d.criticalAt V')

/-- **The transports `T(x) = w_B(x)⁻¹W(y, x)`** (`def:layer-pair`(ii)) at a configuration `𝐕`, with `W(y, x)` for `𝐕`. -/
def SupportChart.transportAt {U V : SupportedConfig T Yf N} (d : SupportChart hG Q P hm Y U V)
    (V' : SupportedConfig T Yf N) (x : Fine[T]) : Matˣ :=
  (d.wBAt V' x)⁻¹ * blockChainTransport T (supportedConfigValue T Yf V') x

/-- `w_B` of the chart's configuration `𝐔 = V`. -/
abbrev SupportChart.wB {U V : SupportedConfig T Yf N} (d : SupportChart hG Q P hm Y U V) : Fine[T] → Matˣ :=
  d.wBAt V

/-- **The transports `T(x)` of `def:layer-pair`(ii)** for the chart's configuration `𝐔 = V`. -/
abbrev SupportChart.transport {U V : SupportedConfig T Yf N} (d : SupportChart hG Q P hm Y U V) :
    Fine[T] → Matˣ :=
  d.transportAt V

lemma SupportChart.criticalAt_self {U V : SupportedConfig T Yf N} (d : SupportChart hG Q P hm Y U V) :
    d.criticalAt V = d.critical := rfl

end Chart

/-! ### The cubes of the scales and the representatives of `def:cube-gauge` -/

variable (S : SeqDom)
local notation "Torus" => Tor (ellT S.L S.mT)

/-- **A cube at scale `m`** (`def:scale-cubes`(i)): a cube of side `2Ma_m` which is a union of `2⁴` cubes of `π_m`, that
is, the closed cube of half-side `Ma_m` about a corner of the grid `π_m`. -/
def IsScaleCube (m : ℕ) (Qc : Set Torus) : Prop :=
  ∃ y : Torus, (y + fun _ => (((gridSide S (S.L ^ S.mM) m) / 2 : ℝ) : AddCircle (ellT S.L S.mT))) ∈
      Lat (ellT S.L S.mT) (gridSide S (S.L ^ S.mM) m) ∧
    Qc = cell (2 * gridSide S (S.L ^ S.mM) m) y

variable {S} {hG : G.LieInput}

/-- **A representative of `𝔘^c_j(X; α'₀, α'₁)` of `def:cube-gauge`** (for `X = □₀`, `j = n + 1`): the conditions
(i)–(iii) of `def:pair-space` with `X`, the condition (i) being the bound of the plaquettes of the real part alone,
and the condition (iv) for the order `j` and `Z = X`: the derived minimiser `U_{j,X}(𝐔; U)` is defined, and its
plaquettes and current at the plaquettes and bonds of `X^{∼−2}` (operation `∼` of `π_{j−1}`) are at most
`α'₀(a₀/a_j)²` and `α'₀a_j^{−3}`. -/
structure CubePairRep (Q : PairSetting hG S) (j : ℕ) (hjk : j ≤ S.k) (X : Set Torus) (α₀ α₁ : ℝ)
    (q : PairOn (N := N) S X) (U : SupportedConfig S (fineSet S X) N) (A' : XBonds S X → Mat) : Prop where
  second_mem : ∀ b, q.2 b ∈ G.lieC
  rep : ∀ b, q.1 b = expU ((Complex.I * aC S) • A' b) * U b
  real_mem : ∀ b, U b ∈ G.carrier
  real_plaq : ∀ μ ν x, μ ≠ ν → PlaqIn (fineSet S X) μ ν x →
    hs ((plaq (supportedConfigValue S (fineSet S X) U) μ ν x : Mat) - 1) ≤ α₀ * (a0 S / sp S.L S.k j) ^ 2
  form_mem : ∀ b, A' b ∈ G.lieC
  form_sup : sp S.L S.k j * sup1On S X (formValue S X A') ≤ α₁
  form_grad : sp S.L S.k j ^ 2 * supGradOn S X (supportedConfigValue S (fineSet S X) U) (formValue S X A') ≤ α₁
  plaq_bound : ∀ μ ν x, μ ≠ ν → PlaqIn (fineSet S X) μ ν x →
    hs ((plaq (pairConfig S q) μ ν x : Mat) - 1) ≤ α₀ * (a0 S / sp S.L S.k j) ^ 2
  second_size : IsOfSize S hG Q.βd X (supportedConfigValue S (fineSet S X) U) j α₀ (formValue S X q.2)
  derived_def : DerivedHypotheses S hG Q.P Q.mc j hjk Q.mc_le Q.m₁_le X
    (supportedConfigValue S (fineSet S X) U) (pairConfig S q)
  derived_plaq : ∀ μ ν x, μ ≠ ν → PlaqIn (fineSet S (tildeNeg S (gridSide S (S.L ^ S.mM) (j - 1)) 2 X)) μ ν x →
    hs ((plaq (derivedMinimiser S hG Q.P Q.mc j hjk Q.mc_le Q.m₁_le X
      (supportedConfigValue S (fineSet S X) U) (pairConfig S q)) μ ν x : Mat) - 1) ≤ α₀ * (a0 S / sp S.L S.k j) ^ 2
  derived_current : ∀ μ x, x ∈ bondsOf (fineSet S (tildeNeg S (gridSide S (S.L ^ S.mM) (j - 1)) 2 X)) μ →
    sp S.L S.k j ^ 3 * ‖current (aC S) hG (derivedMinimiser S hG Q.P Q.mc j hjk Q.mc_le Q.m₁_le X
      (supportedConfigValue S (fineSet S X) U) (pairConfig S q)) μ x‖ ≤ α₀

/-! ### The statement of `lem:layer-pair`(i)–(v) -/

open Classical in
/-- **`lem:layer-pair`(i)–(v)** (core l. 9448–9465). There are `c_dl, C_dl > 0` (`L`, `G`) with the following
properties. Let `{Ω_i}_{i ≤ n+1}` (`S`, `Ω_{n+2} = ∅`, `n < k`) have the block size `M = L^{m_M}` of `def:block-size`
(the setting `Q` of Section 10, `M_c = L^{m_c}`), the separation `27`, and `M ≥ 2(27 + L)M_c`; let `Y` be a union of
cubes of `π_n`, `𝖲_Y` the sequence localised to `Y` (order `n + 1`, reblocked to `M₁` as in `def:derived-minimiser`),
`Y^{∼−1}`, `Y^{∼−2}` with the operation of `π_n`. Let `α₀, α₁ > 0` with `M(α₀ + α₁) ≤ c_dl`, and `𝐔 = e^{ia₀A'}U` on the
bonds of `Y`, `U` a gauge field, `A'` with values in `𝔤^c`, `|U(∂p) − id| ≤ α₀(a₀/a_i)²` at the plaquettes of `Y` in
`Ω_i` and `a_i‖A'(b)‖ ≤ α₁` at its bonds in `Ω_i`, `i ≤ n + 1`. Write `a(x)` for the unit of the layer of `S` at `x`.
* (i) a chart of the configurations of `def:derived-minimiser` for `𝖲_Y` exists; for every chart, `𝐔^Y` and `T` are
  holomorphic in `A'` at the fixed `U` (formed with the chart's data at `e^{ia₀A''}U`), `𝐔^Y` is a gauge field and
  `T(x) ∈ G` if `A'` has values in `𝔤`, `‖w_B − id‖_∞ ≤ C_dlα₁ ≤ 1/8`, `‖Ad_{T(x)}^{±1}Z‖ ≤ 3‖Z‖`,
  `eq:layer-pair-field` at the sites of `Y^{∼−1}`, and `eq:layer-pair-bounds` at its plaquettes and bonds with the unit
  of the lowest layer which contains a corner, resp. an end;
* (ii) under a gauge transformation `k` with values in `G` on the sites of `Y`, the critical pair of the transformed
  pair is `((𝐔^Y)^{k̄}, Ad_{k̄}J(𝐔^Y))` and its transports are `k̄Tk⁻¹`, so that `(Ad_kA)^T = Ad_{k̄}A^T`;
* (iii) if `U` is the restriction to `Y` of a gauge field in `𝔘(a^v₀)` of `S`, critical and in the axial gauge, and
  `A' = 0`, then `𝐔^Y = U` on the bonds of `Y^{∼−2}` and `T = id` at its sites;
* (iv) for `1 ≤ l ≤ n + 1` and a cube `□` of scale `l − 1` with `□^{∼8} ⊂ Ω_l` and `□₀ = □^{∼5} ⊂ Y^{∼−2}` (operations
  of `π_{l−1}`), the restriction of `q^Y` to `□₀` with the real part `U₀` and the form `𝓗` is a representative of
  `𝔘^c_l(□₀; 2C_dl(α₀ + α₁), C_dlα₁)`, its derived minimiser `U_{l,□₀}(𝐔^Y; U₀)` is the transform of `𝐔^Y` by a gauge
  transformation which is `id` at the points of the determining set of the minimal sequence of `□₀` of the order `l`,
  and for every `(w, 𝔥)` with `U_{l,□₀}(𝐔^Y; U₀)^w = e^{ia₀𝔥}` on the bonds of `□₀`, `(𝐔^Y)^Θ = e^{ia₀𝔥}` there, with
  `Θ = wT_{𝐔^Y}` of `def:covariant-gauge`;
* (v) for a second gauge field `U'` with `𝐔 = e^{ia₀A''}U'` satisfying the hypotheses with `A''`, and charts of both,
  `v = w'⁻¹w_B` satisfies `eq:domain-pair-real-part` (`𝐔'^Y = (𝐔^Y)^v`, `J(𝐔'^Y) = Ad_vJ(𝐔^Y)`, `T' = vT`),
  `A^{T'} = Ad_vA^T`, `‖v − id‖_∞ ≤ 3C_dlα₁`, `v = e^{iμ}` with `μ` in `𝔤^c`, `‖μ‖_∞ ≤ 6C_dlα₁`, and `v` takes values
  in `G` if `𝐔` is a gauge field. -/
def LayerPairItoVStatement (hG : G.LieInput) : Prop :=
  ∀ R₀ : SeqDom, 28 ≤ R₀.L → ∃ (cdl Cdl : ℝ), 0 < cdl ∧ 0 < Cdl ∧
  ∀ (S : SeqDom) (n : ℕ) (Q : PairSetting hG S), S.L = R₀.L → (hn : n < S.k) → S.Ω (n + 2) = ∅ →
    (h27 : 27 ≤ S.R) → (hmc : Q.mc ≤ S.mM) → 2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM →
  ∀ Y : Set (Tor (ellT S.L S.mT)), IsCubeUnion S (gridSide S (S.L ^ S.mM) n) Y →
  let SY := localisedSeq S Q.P.m₁ Q.mc (n + 1) Y hn hmc h27
  let TY := retainedBaseReblock SY Q.P.m₁ Q.m₁_le (retained_base_cells (S := SY) Q.m₁_le)
  let Yf := SeqDom.ef TY ⁻¹' Y
  let Ym1 := SeqDom.ef TY ⁻¹' tildeNeg S (gridSide S (S.L ^ S.mM) n) 1 Y
  let Ym2 := SeqDom.ef TY ⁻¹' tildeNeg S (gridSide S (S.L ^ S.mM) n) 2 Y
  ∀ α₀ α₁ : ℝ, 0 < α₀ → 0 < α₁ → (S.L : ℝ) ^ S.mM * (α₀ + α₁) ≤ cdl →
  ∀ (U V : SupportedConfig TY Yf N) (A' : supportBondSet TY Yf → Mat),
    (∀ b, U b ∈ G.carrier) → (∀ b, A' b ∈ G.lieC) → V = supportMove U A' →
    (∀ i ≤ n + 1, ∀ μ ν x, μ ≠ ν → PlaqIn (SeqDom.ef TY ⁻¹' (Y ∩ S.Ω i)) μ ν x →
      hs ((plaq (supportedConfigValue TY Yf U) μ ν x : Mat) - 1) ≤ α₀ * (a0 S / sp S.L S.k i) ^ 2) →
    (∀ i ≤ n + 1, ∀ b : supportBondSet TY Yf, b.val ∈ supportBondSet TY (SeqDom.ef TY ⁻¹' (Y ∩ S.Ω i)) →
      sp S.L S.k i * ‖A' b‖ ≤ α₁) →
    -- (i)
    (Nonempty (SupportChart hG SY Q.P Q.m₁_le Y U V) ∧
      ∀ d : SupportChart hG SY Q.P Q.m₁_le Y U V,
        let U₀ : Config N (SequenceAverages.N0 TY) := supportedConfigValue TY Yf d.U₀
        (∀ μ x, AnalyticAt ℂ (fun A'' : supportBondSet TY Yf → Mat =>
          ((d.criticalAt (supportMove U A'') μ x : Matˣ) : Mat)) A') ∧
        (∀ x, AnalyticAt ℂ (fun A'' : supportBondSet TY Yf → Mat =>
          ((d.transportAt (supportMove U A'') x : Matˣ) : Mat)) A') ∧
        ((∀ b, A' b ∈ G.lie) →
          (∀ b : supportBondSet TY Yf, d.critical b.val.1 b.val.2 ∈ G.carrier) ∧ ∀ x, d.transport x ∈ G.carrier) ∧
        (∀ x, ‖((d.wB x : Matˣ) : Mat) - 1‖ ≤ Cdl * α₁) ∧ Cdl * α₁ ≤ 1 / 8 ∧
        (∀ x (Z : Mat), ‖Ad (d.transport x) Z‖ ≤ 3 * ‖Z‖ ∧ ‖Ad (d.transport x)⁻¹ Z‖ ≤ 3 * ‖Z‖) ∧
        (∀ x ∈ Ym1, ∀ μ ν, vectorBlockSpacing S x * ‖d.field μ x‖ + vectorBlockSpacing S x ^ 2 *
          ‖(((SequenceAverages.a0 S : ℝ) : ℂ))⁻¹ • (Ad (U₀ ν x) (d.field μ (x + unit _ ν)) - d.field μ x)‖ ≤
            Cdl * α₁) ∧
        (∀ μ ν x, μ ≠ ν → PlaqIn Ym1 μ ν x →
          hs ((plaq U₀ μ ν x : Mat) - 1) ≤ Cdl * (α₀ + α₁) * (a0 S / plaqUnit S μ ν x) ^ 2 ∧
          hs ((plaq d.critical μ ν x : Mat) - 1) ≤ Cdl * (α₀ + α₁) * (a0 S / plaqUnit S μ ν x) ^ 2) ∧
        (∀ μ x, x ∈ bondsOf Ym1 μ →
          bondUnit S μ x ^ 3 * ‖current (aC TY) hG U₀ μ x‖ ≤ Cdl * (α₀ + α₁) ∧
          bondUnit S μ x ^ 3 * ‖current (aC TY) hG d.critical μ x‖ ≤ Cdl * (α₀ + α₁))) ∧
    -- (ii)
    (∀ k : Site (SequenceAverages.N0 TY) → Matˣ, (∀ x ∈ Yf, k x ∈ G.carrier) →
      ∀ (d : SupportChart hG SY Q.P Q.m₁_le Y U V)
        (dk : SupportChart hG SY Q.P Q.m₁_le Y (supportGauge U k) (supportGauge V k)),
        (∀ b : supportBondSet TY Yf,
          dk.critical b.val.1 b.val.2 = (d.critical.gauge (blockConst TY k)) b.val.1 b.val.2) ∧
        (∀ μ x, IsInteriorBond TY Yf μ x →
          current (aC TY) hG dk.critical μ x = Ad (blockConst TY k x) (current (aC TY) hG d.critical μ x)) ∧
        (∀ x, dk.transport x = blockConst TY k x * d.transport x * (k x)⁻¹) ∧
        ∀ A : Form1 N (SequenceAverages.N0 TY), transportForm dk.transport (fun μ x => Ad (k x) (A μ x)) =
          fun μ x => Ad (blockConst TY k x) (transportForm d.transport A μ x)) ∧
    -- (iii)
    (∀ U' : Config N (SequenceAverages.N0 S), RetainedGauge.RegularField S hG U' Q.P.aV0 →
      CriticalField S hG U' → IsAxialGauge S U' → U = restrictSupport TY Yf U' → (∀ b, A' b = 0) →
      ∀ d : SupportChart hG SY Q.P Q.m₁_le Y U V,
        (∀ μ x, x ∈ bondsOf Ym2 μ → d.critical μ x = U' μ x) ∧ ∀ x ∈ Ym2, d.transport x = 1) ∧
    -- (iv)
    (∀ l : ℕ, 1 ≤ l → l ≤ n + 1 → ∀ (hl : l ≤ S.k) (Qc : Set (Tor (ellT S.L S.mT))), IsScaleCube S (l - 1) Qc →
      tildeIter S (gridSide S (S.L ^ S.mM) (l - 1)) 8 Qc ⊆ S.Ω l →
      tildeIter S (gridSide S (S.L ^ S.mM) (l - 1)) 5 Qc ⊆ tildeNeg S (gridSide S (S.L ^ S.mM) n) 2 Y →
      let Q0 := tildeIter S (gridSide S (S.L ^ S.mM) (l - 1)) 5 Qc
      ∀ d : SupportChart hG SY Q.P Q.m₁_le Y U V,
        let U₀ : Config N (SequenceAverages.N0 S) := supportedConfigValue TY Yf d.U₀
        let UY : Config N (SequenceAverages.N0 S) := d.critical
        let W₀ := derivedMinimiser S hG Q.P Q.mc l hl Q.mc_le Q.m₁_le Q0 U₀ UY
        CubePairRep Q l hl Q0 (2 * Cdl * (α₀ + α₁)) (Cdl * α₁)
          (restrictPair S Q0 UY (current (aC S) hG UY)) (restrictSupport S (fineSet S Q0) U₀)
          (restrictForm S Q0 d.field) ∧
        (∃ g : Site (SequenceAverages.N0 S) → Matˣ,
          (∀ y : BPt (derivedSeq S hG Q.P Q.mc l hl Q.mc_le Q0), g (crd S 0 y.val.2) = 1) ∧
          ∀ μ x, x ∈ bondsOf (fineSet S Q0) μ → W₀ μ x = (UY.gauge g) μ x) ∧
        ∀ (w : Site (SequenceAverages.N0 S) → Matˣ) (𝔥 : Form1 N (SequenceAverages.N0 S)),
          (∀ μ x, x ∈ bondsOf (fineSet S Q0) μ →
            (W₀.gauge w) μ x = expU (Complex.I • (((a0 S : ℝ) : ℂ) • 𝔥 μ x))) →
          ∀ μ x, x ∈ bondsOf (fineSet S Q0) μ →
            (UY.gauge fun z => w z * blockChainTransport (derivedSeq S hG Q.P Q.mc l hl Q.mc_le Q0) UY z) μ x =
              expU (Complex.I • (((a0 S : ℝ) : ℂ) • 𝔥 μ x))) ∧
    -- (v)
    (∀ (U' : SupportedConfig TY Yf N) (A'' : supportBondSet TY Yf → Mat),
      (∀ b, U' b ∈ G.carrier) → (∀ b, A'' b ∈ G.lieC) → V = supportMove U' A'' →
      (∀ i ≤ n + 1, ∀ μ ν x, μ ≠ ν → PlaqIn (SeqDom.ef TY ⁻¹' (Y ∩ S.Ω i)) μ ν x →
        hs ((plaq (supportedConfigValue TY Yf U') μ ν x : Mat) - 1) ≤ α₀ * (a0 S / sp S.L S.k i) ^ 2) →
      (∀ i ≤ n + 1, ∀ b : supportBondSet TY Yf, b.val ∈ supportBondSet TY (SeqDom.ef TY ⁻¹' (Y ∩ S.Ω i)) →
        sp S.L S.k i * ‖A'' b‖ ≤ α₁) →
      ∀ (d : SupportChart hG SY Q.P Q.m₁_le Y U V) (d' : SupportChart hG SY Q.P Q.m₁_le Y U' V),
        let v : Site (SequenceAverages.N0 TY) → Matˣ := fun x => (d'.wB x)⁻¹ * d.wB x
        (∀ b : supportBondSet TY Yf, d'.critical b.val.1 b.val.2 = (d.critical.gauge v) b.val.1 b.val.2) ∧
        (∀ μ x, IsInteriorBond TY Yf μ x →
          current (aC TY) hG d'.critical μ x = Ad (v x) (current (aC TY) hG d.critical μ x)) ∧
        (∀ x, d'.transport x = v x * d.transport x) ∧
        (∀ A : Form1 N (SequenceAverages.N0 TY),
          transportForm d'.transport A = fun μ x => Ad (v x) (transportForm d.transport A μ x)) ∧
        (∀ x, ‖((v x : Matˣ) : Mat) - 1‖ ≤ 3 * Cdl * α₁) ∧
        (∃ μv : Site (SequenceAverages.N0 TY) → Mat,
          ∀ x, μv x ∈ G.lieC ∧ ‖μv x‖ ≤ 6 * Cdl * α₁ ∧ v x = expU (Complex.I • μv x)) ∧
        ((∀ b, V b ∈ G.carrier) → ∀ x, v x ∈ G.carrier))

end RetainedSmallField
end CoreLean

end
