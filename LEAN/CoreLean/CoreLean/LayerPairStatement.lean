module

public import CoreLean.RetainedPairSpaceLayers
public import CoreLean.UnitWalksStatement

@[expose] public section

/-! # `def:layer-pair`(i) and the statement of `lem:layer-pair`(vi)

BALABAN_CORE.tex (`2c432bb53cdf`, l. 9440–9475, 11126, 20598–20612).

* `supportData`, `supportDeviation`, `SupportChart`: the configurations of `def:derived-minimiser` for a sequence of
  domains `Q` with a support `Y`, reblocked to the block size `M₁`: the data `V₀` of `U` on the layers of `Y`, the
  deviation `B` of the data of `𝐔` (`eq:data-deviation`), and a chart of `lem:support-moved-minimiser`, namely the
  minimal configuration `U₀` for `V₀` in the axial gauge with the inner charts of the lemma. These are the
  definitions of `RetainedDerivedMinimiser.lean` with an arbitrary sequence in the place of the minimal sequence;
  `def:layer-pair` uses them for the localised sequence `𝖲_Y`.
* `SupportChart.field` `= 𝓗(𝔟_B)`, the function of `thm:background-field` on the support `Y` in the form of
  `lem:support-moved-minimiser` (its form `𝒜_B`, `retainedSupportMovedForm`), at the base `U₀`;
  `SupportChart.critical` `= 𝐔^Y = e^{ia₀𝓗(𝔟_B)}U₀`, the configuration of the critical pair `q^Y` of
  `def:layer-pair`(i), whose second entry is its current.
* `WalkFamilies.Quad.mix`: the quadruple `q_t` of `lem:space-admissible`, with the Hermitean parts
  `X_R = ½(X + X^*)`, `X_I = (1/2i)(X - X^*)` taken at every point.
* `LayerPairVIStatement`: `lem:layer-pair`(vi).

The pair `(𝐔, 𝐉)` of `def:layer-pair` enters `q^Y` through `U`, `𝐔`, and the chart only. The definition presupposes
that the configurations of `def:derived-minimiser` are defined; `lem:layer-pair`(i) proves it under the hypotheses of
the lemma. The statement of (vi) is made for every chart of the pair. -/

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

namespace WalkFamilies

variable {N : ℕ} {S : Lattices.SeqDom}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- The matrix `X_R + itX_I` with `X_R = ½(X + X^*)` and `X_I = (1/2i)(X - X^*)` (`lem:space-admissible`). -/
def mixMat (t : ℂ) (X : Mat) : Mat :=
  (1 / 2 : ℂ) • (X + X.conjTranspose) + (Complex.I * t) • ((1 / (2 * Complex.I)) • (X - X.conjTranspose))

/-- **The quadruple `q_t`** of `lem:space-admissible`, formed from `U`, `A'`, `K`, `ψ`, `p''`:
`(e^{ia₀(A'_R + itA'_I)}U, K_R + itK_I, ψ_R + itψ_I, p''_R + itp''_I)`. -/
def Quad.mix (U : Config N (SequenceAverages.N0 S)) (A : Form1 N (SequenceAverages.N0 S))
    (K : Form2 N (SequenceAverages.N0 S)) (ψ : Form0 N (SequenceAverages.N0 S)) (p : Form1 N (SequenceAverages.N0 S))
    (t : ℂ) : Quad S N :=
  Quad.move U (fun μ x => mixMat t (A μ x), fun μ ν x => mixMat t (K μ ν x), fun x => mixMat t (ψ x),
    fun μ x => mixMat t (p μ x))

end WalkFamilies

namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators LatticePaths PairConcrete
  RetainedVariational RetainedGauge MultiscaleAverages Logarithm BlockFormDirichlet BlockPaths WalkLocal

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Fine[" T "]" => Site (SequenceAverages.N0 T)
local notation "Cfg[" T "]" => Config N (SequenceAverages.N0 T)
local notation "Forms[" T "]" => Form1 N (SequenceAverages.N0 T)
local notation "Torus[" T "]" => Tor (ellT (SeqDom.L T) (SeqDom.mT T))
local notation "Rows[" T "]" => (LBond T → Mat)
local notation "Layer[" T "," Ω "]" => (retainedLayerBonds T Ω → Mat)
local notation "Lie[" T "," hG "]" => lieForms (n := SequenceAverages.N0 T) hG

/-! ### The configurations of `def:derived-minimiser` for a sequence with a support -/

section Chart

variable (hG : G.LieInput) (Q : SeqDom) (P : DerivedConstants hG Q.L) (hm : P.m₁ ≤ Q.mM) (Y : Set (Torus[Q]))

local notation "T" => retainedBaseReblock Q P.m₁ hm (retained_base_cells hm)
local notation "Yf" => SeqDom.ef T ⁻¹' Y
local notation "Ωi" => retainedSupportInner Q P.m₁ P.R₁ Y

/-- The data `V₀(c) = M^i(U)(c)` of a gauge field `U` on the bonds of `Y`, on the layers of `Q` (reblocked to
`M₁`). -/
def supportData (U : SupportedConfig T Yf N) : LBond T → Matˣ :=
  layerData T (supportedConfigValue T Yf U)

/-- The matrix `M^i(𝐔)(c) V₀(c)^{-1}` whose logarithm is the deviation. -/
def supportDeviationMatrix (U V : SupportedConfig T Yf N) (c : LBond T) : Mat :=
  (layerData T (supportedConfigValue T Yf V) c : Mat) * ((supportData hG Q P hm Y U c)⁻¹ : Matˣ)

/-- The deviation `B(c) = (1/i) log(M^i(𝐔)(c) V₀(c)^{-1})` (`eq:data-deviation`) on the layer bonds of `Y`, `0` on
the other layer bonds. -/
def supportDeviation (U V : SupportedConfig T Yf N) : Rows[T] := by
  classical
  exact fun c => if c ∈ retainedLayerBonds T (SeqDom.ef T '' Yf) then
    (-Complex.I) • Logarithm.principalLog (supportDeviationMatrix hG Q P hm Y U V c) else 0

/-- `B(c)` is defined: the matrix has no eigenvalue in `(-∞, 0]` (`def:logarithm`). -/
def SupportDeviationDefined (U V : SupportedConfig T Yf N) : Prop :=
  ∀ c ∈ retainedLayerBonds T (SeqDom.ef T '' Yf),
    spectrum ℂ (supportDeviationMatrix hG Q P hm Y U V c) ⊆ Complex.slitPlane

/-- **A chart of the configurations of `def:derived-minimiser`** for `Q` with the support `Y`, at the gauge field
`U` and the configuration `𝐔 = V` on the bonds of `Y`: an admissible `ε₁` with the data of `U` regular, the deviation
defined with `‖B‖_∞ < C_dε₁`, the minimal configuration `U₀` for the data in the axial gauge, and the inner charts of
`lem:support-moved-minimiser` at the base `U₀` (as `DerivedChart`, with `Q` in the place of the minimal sequence). -/
structure SupportChart (U V : SupportedConfig T Yf N) where
  ε₁ : ℝ
  U₀ : SupportedConfig T Yf N
  hΩ : SeqDom.IsWide T Ωi
  D : Forms[T] → Layer[T, Ωi]
  F₀ : Lie[T,hG] → Forms[T]
  nonneg : 0 ≤ ε₁
  admissible : P.C_d' * ε₁ ≤ P.aV1'
  data_mem : ∀ c, supportData hG Q P hm Y U c ∈ G.carrier
  data : SupportedRegularData T Yf (supportData hG Q P hm Y U) ε₁
  defined : SupportDeviationDefined hG Q P hm Y U V
  small : ‖supportDeviation hG Q P hm Y U V‖ < P.C_d * ε₁
  minimal : SupportedMinimalField T hG Yf P.aV0 (supportData hG Q P hm Y U) U₀
  axial : IsAxialGauge T (supportedConfigValue T Yf U₀)
  move : RetainedSupportMovedMinimiserAt (S := T) hG Yf Ωi hΩ (supportedConfigValue T Yf U₀)
    (supportData hG Q P hm Y U) D F₀ (P.C_d * ε₁) P.aV0 P.Cmm
  continuation : RetainedSupportMovedBackgroundContinuationAt (S := T) hG Yf Ωi hΩ (supportedConfigValue T Yf U₀)
    (supportData hG Q P hm Y U) D F₀ ε₁ P.aV0 P.C_d P.C_d'

variable {hG Q P hm Y}

/-- **`𝓗(𝔟_B)`**: the function of `thm:background-field` on the support `Y` in the form of
`lem:support-moved-minimiser` (the form `𝒜_B`), at the base `U₀` of the chart and the deviation `B` of `𝐔 = V`. -/
def SupportChart.field {U V : SupportedConfig T Yf N} (d : SupportChart hG Q P hm Y U V) : Forms[T] :=
  retainedSupportMovedForm hG Yf Ωi d.hΩ (supportedConfigValue T Yf d.U₀) (supportData hG Q P hm Y U) d.D d.F₀
    (supportDeviation hG Q P hm Y U V)

/-- **`𝐔^Y = e^{ia₀𝓗(𝔟_B)}U₀`** (`def:layer-pair`(i)), the configuration of the critical pair
`q^Y = (𝐔^Y, J(𝐔^Y))`; its real part is `U₀`. -/
def SupportChart.critical {U V : SupportedConfig T Yf N} (d : SupportChart hG Q P hm Y U V) : Cfg[T] :=
  AverageHolo.moveC (supportedConfigValue T Yf d.U₀) (aC T • d.field)

end Chart

/-! ### The statement of `lem:layer-pair`(vi) -/

open WalkFamilies WalkBridge WalkLocal PartitionUnity RetainedUnit in
/-- **`lem:layer-pair`(vi)** (core l. 9466). There are `c_dl, C_dl > 0` (`L`, `G`) and the numbers `c'₅`, `B'₂` of
`prop:landau-variants` and `ϱ_s` of `lem:local-units` with the following property. Let `{Ω_i}_{i ≤ n+1}` (`S`, with
`Ω_{n+2} = ∅`, `n < k`) have the block size `M = L^{m_M}` of `def:block-size` (the setting `Q` of Section 10, with
`M_c = L^{m_c}`, the walks of the block size `M_w = L^{m_w} ≥ ϱ_s` and the radius `R_W`), the separation `27`, and
`M ≥ 2(27 + L)M_c`; let `Y` be a union of cubes of `π_n` and `𝖲_Y` the sequence localised to `Y` (order `n + 1`). Let
the old sequence (`S` without its last domain, with the walks of the block size `M_w`) carry the local domains
`𝔔_{ΓX}` of `lem:unit-second-entry` with numbers `0 < c'_Γ ≤ c_Γ ≤ c_E ≤ c_cube ≤ 1/48` and `γ > 0` (the relations
of `def:unit-walks`, `lem:block-extension`, `lem:cube-setting`). Let `α₀, α₁ > 0` with `M(α₀ + α₁) ≤ c_dl`, and let
`𝐔 = e^{ia₀A'}U` on the bonds of `Y` (`A'` with values in `𝔤^c`, the forms of a pair, `def:regular-pairs`(iii))
with `|U(∂p) - id| ≤ α₀(a₀/a_i)²` for the plaquettes of `Y` in `Ω_i` and
`a_i‖A'(b)‖ ≤ α₁` for its bonds in `Ω_i`, `i ≤ n + 1`; let a chart of the configurations of `def:derived-minimiser`
for `𝖲_Y` be given, with `𝐔^Y` and `𝓗`. Let `z ∈ ℂ` with, for `M_⋆^Γ = (2R_W + 20)LM_w + 2M₁`,
`M_⋆^ΓC_dl(α₀ + α₁) ≤ c'₅`, `16L³(1 + |z|)C_dl(α₀ + α₁) < γ`,
`2L²B'₂M_⋆^ΓC_dl(α₀ + α₁) + L²(1 + |z|)C_dlα₁ < c'_Γ`, and let `p''` equal `J(𝐔^Y)` at the interior bonds of
`Y^{∼-2}` (operation `∼` of `π_n`) and `0` at its other bonds. Then `(𝐔^Y, 0, 0, p'')` and the quadruple `q_z` formed
from it as in `lem:argument-admissible`(ii) (from `U₀`, `A' = 𝓗`, `K = 0`, `ψ = 0`, `p''`) are admissible for
`𝔔_{ΓX}` on `Y^{∼-2}`, for every Dirichlet domain of the walks. -/
def LayerPairVIStatement (hG : G.LieInput) : Prop :=
  ∀ R₀ : SeqDom, 28 ≤ R₀.L → ∃ (cdl Cdl c5' B2' ϱs : ℝ), 0 < cdl ∧ 0 < Cdl ∧ 0 < c5' ∧ 0 < B2' ∧
  ∀ (S : SeqDom) (n : ℕ) (Q : PairSetting hG S), S.L = R₀.L → (hn : n < S.k) → S.Ω (n + 2) = ∅ →
    (h27 : 27 ≤ S.R) → (hmc : Q.mc ≤ S.mM) → 2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM →
  ∀ (mw RW : ℕ) (hmw : mw ≤ S.mM), Q.layer.Mw = (S.L : ℝ) ^ mw → Q.layer.RW = RW → ϱs ≤ (S.L : ℝ) ^ mw →
  ∀ hC : RetainedBaseCells (oldSeq S n) mw,
  let T' := retainedBaseReblock (oldSeq S n) mw hmw hC
  ∀ (hM : 12 ≤ T'.L ^ T'.mM) (hR : 12 * T'.L ≤ T'.R) {ΩD : Set (Tor (ellT T'.L T'.mT))}
    (hD : GridDirichlet T' hM hR ΩD),
  ∀ (ccube cE cGam cGam' γ β : ℝ) (RX : ℕ), 0 < cGam' → cGam' ≤ cGam → cGam ≤ cE → cE ≤ ccube →
    ccube ≤ 1 / 48 → 0 < γ → 0 < β → β < 1 →
  ∀ Y : Set (Tor (ellT S.L S.mT)), IsCubeUnion S (gridSide S (S.L ^ S.mM) n) Y →
  let SY := localisedSeq S Q.P.m₁ Q.mc (n + 1) Y hn hmc h27
  let TY := retainedBaseReblock SY Q.P.m₁ Q.m₁_le (retained_base_cells (S := SY) Q.m₁_le)
  let Yf := SeqDom.ef TY ⁻¹' Y
  ∀ α₀ α₁ : ℝ, 0 < α₀ → 0 < α₁ → (S.L : ℝ) ^ S.mM * (α₀ + α₁) ≤ cdl →
  ∀ (U V : SupportedConfig TY Yf N) (A' : supportBondSet TY Yf → Mat),
    (∀ b, U b ∈ G.carrier) → (∀ b, V b = expU ((Complex.I * aC TY) • A' b) * U b) → (∀ b, A' b ∈ G.lieC) →
    (∀ i ≤ n + 1, ∀ μ ν x, μ ≠ ν → PlaqIn (SeqDom.ef TY ⁻¹' (Y ∩ S.Ω i)) μ ν x →
      hs ((plaq (supportedConfigValue TY Yf U) μ ν x : Mat) - 1) ≤ α₀ * (a0 S / sp S.L S.k i) ^ 2) →
    (∀ i ≤ n + 1, ∀ b : supportBondSet TY Yf, b.val ∈ supportBondSet TY (SeqDom.ef TY ⁻¹' (Y ∩ S.Ω i)) →
      sp S.L S.k i * ‖A' b‖ ≤ α₁) →
  ∀ d : SupportChart hG SY Q.P Q.m₁_le Y U V,
  let Ym := SeqDom.ef T' ⁻¹' tildeNeg S (gridSide S (S.L ^ S.mM) n) 2 Y
  let UY : Config N (SequenceAverages.N0 T') := d.critical
  let p'' : Form1 N (SequenceAverages.N0 T') := by
    classical
    exact fun μ x => if IsInteriorBond T' Ym μ x then current (aC T') hG UY μ x else 0
  let Mstar : ℝ := (2 * RW + 20) * S.L * (S.L : ℝ) ^ mw + 2 * (S.L : ℝ) ^ Q.P.m₁
  let 𝔔 := QGamX (hM := hM) (hR := hR) (N := N) G ccube cE RX cGam RW n cGam' γ β
  ∀ z : ℂ, Mstar * Cdl * (α₀ + α₁) ≤ c5' → 16 * (S.L : ℝ) ^ 3 * (1 + ‖z‖) * Cdl * (α₀ + α₁) < γ →
    2 * (S.L : ℝ) ^ 2 * B2' * Mstar * Cdl * (α₀ + α₁) + (S.L : ℝ) ^ 2 * (1 + ‖z‖) * Cdl * α₁ < cGam' →
    WalkFamilies.Admissible hD RW 𝔔 Ym ⟨UY, 0, 0, p''⟩ ∧
    WalkFamilies.Admissible hD RW 𝔔 Ym
      (Quad.mix (supportedConfigValue TY Yf d.U₀ : Config N (SequenceAverages.N0 T')) d.field 0 0 p'' z)

end RetainedSmallField
end CoreLean

end
