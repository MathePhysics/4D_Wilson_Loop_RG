module

public import CoreLean.RetainedMinimalSequence
public import CoreLean.RetainedSupportMovedMinimiserTheorem

@[expose] public section

/-!
# The minimiser of the averages (`def:derived-minimiser`)

`def:derived-minimiser` of BALABAN_CORE.tex (`caba3218c234`, line 7369): the configurations `U_{n,X}(𝐔; U)` and
`J_{n,X}(𝐔; U) = J(U_{n,X}(𝐔; U))`. They are built from the configuration `eq:support-moved-minimiser` of
`lem:support-moved-minimiser`, whose retained form is `RetainedSupportMovedMinimiserAt`. That configuration is
taken on the minimal sequence of `X` of order `n` (`minimalSeq`, block size `M_c`, separation `27`), with the
support `X`, reblocked to the block size `M₁` as in `RetainedSupportMovedMinimiserUniformTheoremWith`.

* `DerivedConstants`: the constants of `lem:support-moved-minimiser` and `thm:background-field` (`M₁ = L^{m₁}`,
  `R₁`, `R₂`, `a^v_0`, `a^v_1`, `B₃`, `C_d`, `C'_d`, `C_mm`, …, and the exponent `β_b` of the background field, which
  the core takes to be `½(1 + β_d)`). It carries the uniform theorem for these
  constants (`uniform`), with the covariance data of the inner chart (`RetainedSupportInnerCovariance`). `derivedConstants_exist`: such constants exist (`retained_support_moved_minimiser`),
  for every `C_d ≥ 1` and `C'_d > 0`.
* `derivedData`: the data `V₀(c) = M^i(U)(c)` on the bonds of the layers of `𝐁_n(X)` with both ends in `X`.
  `derivedDeviation`: the function `B(c) = (1/i) log(M^i(𝐔)(c) V₀(c)^{-1})` (`eq:data-deviation`), with the
  logarithm `principalLog` of `def:logarithm`. It is set to `0` on the layer bonds not in `X`, which are not
  bonds of the support. `DeviationDefined`: the logarithm is defined, that is the matrix has no eigenvalue in
  `(-∞, 0]`.
* `DerivedHypotheses`: the hypotheses of the definition. There is a constant `ε₁` for which the theorem holds,
  that is `0 ≤ ε₁` and `C'_dε₁ ≤ a^v_1` with the threshold of the uniform theorem. The data `V₀` is regular with
  `ε₁`, `B` is defined, and `‖B‖_∞ < C_dε₁`.
* `DerivedChart`: a minimal configuration `U₀` for `V₀` on `X` in the axial gauge, together with the inner charts
  of `lem:support-moved-minimiser` at the base `U₀`. These are the configuration
  `eq:support-moved-minimiser` with all its properties and the continuation identity with `eq:moved-minimiser`.
* **`derivedMinimiser`** `= U_{n,X}(𝐔; U) = U(B)`, at a chosen chart. **`derivedCurrent`** `= J_{n,X}(𝐔; U)`, the
  current `eq:current` of this configuration.

Deviations, all forced by the retained statements:
* `lem:support-moved-minimiser` provides `U(B)` for `‖B‖_∞ < C_dε₁`. The definition asks for `‖B(c)‖ ≤ C_dε₁`.
  The hypotheses use the strict bound, with some admissible `ε₁`. They differ only when `‖B‖_∞ = C_dε₁` and
  `C'_dε₁` equals the threshold, where the lemma gives no configuration.
* `U` and `𝐔` are given as configurations of the torus. Only their values on the bonds of `X` are read, through
  `restrictSupport` and `supportedConfigValue`.
* The configuration depends on the chart only through the base `U₀`. The moved configurations are holomorphic in
  `B` on the convex ball and equal the unique axial minimiser at real `B` (`RetainedSupportMovedMinimiserAt`), so
  any two charts at one base agree. Independence of the base is `lem:derived-real-part`. Without a chart
  (`¬ Nonempty (DerivedChart …)`) the value is the trivial configuration. Under `DerivedHypotheses` and the
  standing conditions on `M_c` a chart exists by `uniform`.
-/

open Set

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex RetainedVariational RetainedGauge MultiscaleAverages
  PairConcrete Logarithm BlockFormDirichlet BlockPaths WalkLocal
open scoped Matrix.Norms.L2Operator

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Fine[" T "]" => Site (SequenceAverages.N0 T)
local notation "Cfg[" T "]" => Config N (SequenceAverages.N0 T)
local notation "Forms[" T "]" => Form1 N (SequenceAverages.N0 T)
local notation "Torus[" T "]" => Tor (ellT (SeqDom.L T) (SeqDom.mT T))
local notation "Rows[" T "]" => (LBond T → Mat)
local notation "Layer[" T "," Ω "]" => (retainedLayerBonds T Ω → Mat)
local notation "Lie[" T "," hG "]" => lieForms (n := SequenceAverages.N0 T) hG

/-! ### The constants -/

/-- The constants of `lem:support-moved-minimiser` for which the uniform theorem holds, the existential
constants of `RetainedSupportMovedMinimiserUniformTheorem` unpacked. -/
structure DerivedConstants (hG : G.LieInput) (L : ℕ) where
  m₁ : ℕ
  R₁ : ℕ
  R₂ : ℕ
  aV0 : ℝ
  aV1 : ℝ
  B₃ : ℝ
  C_d : ℝ
  C_d' : ℝ
  δMax : ℝ
  aV1' : ℝ
  Cmm : ℝ
  B₆ : ℝ
  B₆' : ℝ
  δ : ℝ
  ϱ : ℝ
  βb : ℝ
  one_le_C_d : 1 ≤ C_d
  C_d'_pos : 0 < C_d'
  aV1'_pos : 0 < aV1'
  aV1'_le : aV1' ≤ aV1
  B₆_nonneg : 0 ≤ B₆
  B₆'_nonneg : 0 ≤ B₆'
  B₆_le : B₆ ≤ Cmm
  δ_pos : 0 < δ
  δ_le : δ ≤ δMax
  βb_pos : 0 < βb
  βb_lt_one : βb < 1
  uniform : ∀ S : SeqDom, S.L = L → ∀ hm : m₁ ≤ S.mM,
      S.L * R₂ * S.L ^ m₁ ≤ S.L ^ S.mM → 27 ≤ S.R →
      ϱ ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) → 10 * S.L ^ S.mM < S.L ^ S.mT →
    ∀ W : Set (Torus[S]), RetainedSupportWideCollar S m₁ R₂ W →
    let T := retainedBaseReblock S m₁ hm (retained_base_cells hm)
    let Ω := retainedSupportInner S m₁ R₁ W
    let Wf := S.ef ⁻¹' W
    ∀ (ε : ℝ), 0 ≤ ε → C_d' * ε ≤ aV1' →
    ∀ (V₀ : LBond T → Matˣ) (U₀ : SupportedConfig T Wf N),
      (∀ c, V₀ c ∈ G.carrier) → SupportedRegularData T Wf V₀ ε →
      SupportedMinimalField T hG Wf aV0 V₀ U₀ →
      let U := supportedConfigValue T Wf U₀
      ∃ (hΩ : T.IsWide Ω) (D : Forms[T] → Layer[T,Ω]) (F₀ : Lie[T,hG] → Forms[T]),
        RetainedSupportMovedMinimiserAt (S := T) hG Wf Ω hΩ U V₀ D F₀ (C_d * ε) aV0 Cmm ∧
        RetainedSupportedInnerBackgroundAt (S := T) hG Ω U V₀ D F₀ (C_d * ε) δ βb B₆ B₆' ∧
        RetainedSupportMovedBackgroundContinuationAt (S := T) hG Wf Ω hΩ U V₀ D F₀ ε aV0 C_d C_d' ∧
        RetainedSupportInnerCovariance hG T Ω U V₀ D F₀ (C_d * ε)

/-- **The constants exist** (`retained_support_moved_minimiser`), for every `C_d ≥ 1`, `C'_d > 0`, and exponent
`β_b ∈ (0, 1)` of the background field. -/
theorem derivedConstants_exist (R : SeqDom) (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set Matˣ)) (mMin : ℕ) {C_d C_d' : ℝ} (hC_d : 1 ≤ C_d)
    (hC_d' : 0 < C_d') {βb : ℝ} (hβb : 0 < βb) (hβb' : βb < 1) :
    ∃ P : DerivedConstants hG R.L, P.C_d = C_d ∧ P.C_d' = C_d' ∧ P.βb = βb ∧ mMin ≤ P.m₁ ∧ 2 ≤ P.m₁ ∧
      21 * R.L ≤ P.R₁ ∧ R.L * (20 + 5 * P.R₁) + 6 ≤ P.R₂ ∧ 0 < P.aV0 ∧ 0 < P.aV1 ∧ 1 ≤ P.B₃ := by
  obtain ⟨m₁, R₁, R₂, aV0, aV1, B₃, δMax, hm, hm₂, hR₁, hR₂, haV0, haV1, hB₃, -, -, -, hU⟩ :=
    retained_support_moved_minimiser R hG hGc hconn mMin hC_d hC_d' hβb hβb'
  obtain ⟨aV1', Cmm, B₆, B₆', δ, ϱ, haV1', haV1'', hB₆, hB₆', hCmm, hδ, hδ', hUniform⟩ := hU
  exact ⟨⟨m₁, R₁, R₂, aV0, aV1, B₃, C_d, C_d', δMax, aV1', Cmm, B₆, B₆', δ, ϱ, βb, hC_d, hC_d', haV1', haV1'',
    hB₆, hB₆', hCmm, hδ, hδ', hβb, hβb', hUniform⟩, rfl, rfl, rfl, hm, hm₂, hR₁, hR₂, haV0, haV1, hB₃⟩

/-! ### Axial gauge and the moved configuration -/

/-- `U` is *in the axial gauge* (`def:axial-gauge`, mean transports): `eq:axial-gauge` with the right side `id`. -/
def IsAxialGauge (T : SeqDom) (U : Cfg[T]) : Prop :=
  ∀ (y : BPt T) (j : ℕ), j < y.val.1 →
    ∀ z : Site (nn (hS T) T.mT T.k (j + 1)),
      levelPoint T (j + 1) z ∈ T.Δy y.val →
    ∀ x : Pts (hS T),
      blockTransport .mean (averaged T U j) (up (hS T) T.mT T.k j z) (hS T) x = 1

/-- The configuration `U(B) = (e^{ia₀𝒜_B}U₀)^{u_B}` of `eq:support-moved-minimiser`, read off the retained chart
`RetainedSupportMovedMinimiserAt` (its configuration `C B`). -/
def supportMovedConfig {T : SeqDom} (hG : G.LieInput) (W : Set Fine[T]) (Ω : Set (Torus[T]))
    (hΩ : T.IsWide Ω) (U : Cfg[T]) (V₀ : LBond T → Matˣ) (D : Forms[T] → Layer[T,Ω])
    (F₀ : Lie[T,hG] → Forms[T]) (B : Rows[T]) : Cfg[T] :=
  let Z := AverageHolo.moveC U (aC T • retainedSupportMovedForm hG W Ω hΩ U V₀ D F₀ B)
  Z.gauge (principalAdmissibleTransformation T .mean U Z)

/-! ### The setting of a domain -/

variable (S : SeqDom) (hG : G.LieInput) (P : DerivedConstants hG S.L)

/-- The minimal sequence of `X` of order `n` (block size `M_c = L^{m_c}`, separation `27`). -/
abbrev derivedSeq (mc n : ℕ) (hn : n ≤ S.k) (hmc : mc ≤ S.mT) (X : Set (Torus[S])) : SeqDom :=
  minimalSeq S P.m₁ mc X n hn hmc

/-- The minimal sequence reblocked to the block size `M₁`, the sequence of the support theorem of §9. -/
abbrev derivedReblock (mc n : ℕ) (hn : n ≤ S.k) (hmc : mc ≤ S.mT) (hm : P.m₁ ≤ mc) (X : Set (Torus[S])) :
    SeqDom :=
  retainedBaseReblock (derivedSeq S hG P mc n hn hmc X) P.m₁ hm (retained_base_cells hm)

variable {S hG P} {mc n : ℕ} {hn : n ≤ S.k} {hmc : mc ≤ S.mT} {hm : P.m₁ ≤ mc} {X : Set (Torus[S])}

local notation "T" => derivedReblock S hG P mc n hn hmc hm X
local notation "Xf" => SeqDom.ef T ⁻¹' X

variable (S hG P mc n hn hmc hm X)

/-- The data `V₀(c) = M^i(U)(c)` of a gauge field `U` on the bonds of `X`, on the layers of `𝐁_n(X)`. -/
def derivedData (U : SupportedConfig T Xf N) : LBond T → Matˣ :=
  layerData T (supportedConfigValue T Xf U)

/-- The matrix `M^i(𝐔)(c) V₀(c)^{-1}` whose logarithm is the deviation. -/
def deviationMatrix (U V : SupportedConfig T Xf N) (c : LBond T) : Mat :=
  (layerData T (supportedConfigValue T Xf V) c : Mat) *
    ((derivedData S hG P mc n hn hmc hm X U c)⁻¹ : Matˣ)

/-- The deviation `B(c) = (1/i) log(M^i(𝐔)(c) V₀(c)^{-1})` (`eq:data-deviation`) on the layer bonds of `X`, and
`0` on the other layer bonds. -/
def derivedDeviation (U V : SupportedConfig T Xf N) : Rows[T] := by
  classical
  exact fun c => if c ∈ retainedLayerBonds T (SeqDom.ef T '' Xf) then
    (-Complex.I) • principalLog (deviationMatrix S hG P mc n hn hmc hm X U V c) else 0

/-- `B(c)` is defined: the matrix has no eigenvalue in `(-∞, 0]` (`def:logarithm`). -/
def DeviationDefined (U V : SupportedConfig T Xf N) : Prop :=
  ∀ c ∈ retainedLayerBonds T (SeqDom.ef T '' Xf),
    spectrum ℂ (deviationMatrix S hG P mc n hn hmc hm X U V c) ⊆ Complex.slitPlane

/-- **The hypotheses of `def:derived-minimiser`** for the order `n`, the domain `X`, the gauge field `U` and the
configuration `𝐔 = V` on the bonds of `X`: a constant `ε₁` for which the theorem holds, the data of `U` regular
with `ε₁`, and the deviation defined with `‖B‖_∞ < C_dε₁`. -/
def DerivedHypothesesOn (U V : SupportedConfig T Xf N) : Prop :=
  ∃ ε₁ : ℝ, 0 ≤ ε₁ ∧ P.C_d' * ε₁ ≤ P.aV1' ∧
    (∀ c, derivedData S hG P mc n hn hmc hm X U c ∈ G.carrier) ∧
    SupportedRegularData T Xf (derivedData S hG P mc n hn hmc hm X U) ε₁ ∧
    DeviationDefined S hG P mc n hn hmc hm X U V ∧
    ‖derivedDeviation S hG P mc n hn hmc hm X U V‖ < P.C_d * ε₁

/-- A chart of `lem:support-moved-minimiser` for the derived configuration. It consists of the minimal
configuration `U₀` for `V₀` on `X` in the axial gauge, at an admissible `ε₁` for which the hypotheses hold, and
the inner Dirichlet data with the properties of the lemma and the continuation identity. -/
structure DerivedChart (U V : SupportedConfig T Xf N) where
  ε₁ : ℝ
  U₀ : SupportedConfig T Xf N
  hΩ : SeqDom.IsWide T (retainedSupportInner (derivedSeq S hG P mc n hn hmc X) P.m₁ P.R₁ X)
  D : Forms[T] → Layer[T, retainedSupportInner (derivedSeq S hG P mc n hn hmc X) P.m₁ P.R₁ X]
  F₀ : Lie[T,hG] → Forms[T]
  nonneg : 0 ≤ ε₁
  admissible : P.C_d' * ε₁ ≤ P.aV1'
  data_mem : ∀ c, derivedData S hG P mc n hn hmc hm X U c ∈ G.carrier
  data : SupportedRegularData T Xf (derivedData S hG P mc n hn hmc hm X U) ε₁
  defined : DeviationDefined S hG P mc n hn hmc hm X U V
  small : ‖derivedDeviation S hG P mc n hn hmc hm X U V‖ < P.C_d * ε₁
  minimal : SupportedMinimalField T hG Xf P.aV0 (derivedData S hG P mc n hn hmc hm X U) U₀
  axial : IsAxialGauge T (supportedConfigValue T Xf U₀)
  move : RetainedSupportMovedMinimiserAt (S := T) hG Xf
    (retainedSupportInner (derivedSeq S hG P mc n hn hmc X) P.m₁ P.R₁ X) hΩ
    (supportedConfigValue T Xf U₀) (derivedData S hG P mc n hn hmc hm X U) D F₀ (P.C_d * ε₁) P.aV0 P.Cmm
  continuation : RetainedSupportMovedBackgroundContinuationAt (S := T) hG Xf
    (retainedSupportInner (derivedSeq S hG P mc n hn hmc X) P.m₁ P.R₁ X) hΩ
    (supportedConfigValue T Xf U₀) (derivedData S hG P mc n hn hmc hm X U) D F₀ ε₁ P.aV0 P.C_d P.C_d'

theorem DerivedChart.hypotheses {U V : SupportedConfig T Xf N}
    (d : DerivedChart S hG P mc n hn hmc hm X U V) : DerivedHypothesesOn S hG P mc n hn hmc hm X U V :=
  ⟨d.ε₁, d.nonneg, d.admissible, d.data_mem, d.data, d.defined, d.small⟩

/-- The configuration `U(B)` of a chart, at the deviation `B` of `𝐔 = V`. -/
def DerivedChart.config {U V : SupportedConfig T Xf N} (d : DerivedChart S hG P mc n hn hmc hm X U V) :
    Cfg[S] :=
  (show Cfg[T] from supportMovedConfig hG Xf
    (retainedSupportInner (derivedSeq S hG P mc n hn hmc X) P.m₁ P.R₁ X) d.hΩ
    (supportedConfigValue T Xf d.U₀) (derivedData S hG P mc n hn hmc hm X U) d.D d.F₀
    (derivedDeviation S hG P mc n hn hmc hm X U V))

/-- `U_{n,X}(𝐔; U)` for `U` and `𝐔 = V` given on the bonds of `X`. -/
def derivedMinimiserOn (U V : SupportedConfig T Xf N) : Cfg[S] := by
  classical
  exact if h : Nonempty (DerivedChart S hG P mc n hn hmc hm X U V) then (Classical.choice h).config else 1

/-- **The hypotheses of `def:derived-minimiser`** for configurations `U`, `𝐔 = V` of the torus, read on the bonds
of `X`. -/
def DerivedHypotheses (U V : Cfg[S]) : Prop :=
  DerivedHypothesesOn S hG P mc n hn hmc hm X (restrictSupport T Xf U) (restrictSupport T Xf V)

/-- **`U_{n,X}(𝐔; U)`** (`eq:derived-minimiser`): the configuration `U(B)` of `lem:support-moved-minimiser` on the
support `X` of the minimal sequence of order `n`, at the base `U₀`, for `𝐔 = V`, read from the values of `U` and
`V` on the bonds of `X`. The trivial configuration if there is no chart. -/
def derivedMinimiser (U V : Cfg[S]) : Cfg[S] :=
  derivedMinimiserOn S hG P mc n hn hmc hm X (restrictSupport T Xf U) (restrictSupport T Xf V)

/-- **`J_{n,X}(𝐔; U) = J(U_{n,X}(𝐔; U))`** (`eq:derived-minimiser`), with the current `eq:current`. -/
def derivedCurrent (U V : Cfg[S]) : Form1 N (SequenceAverages.N0 S) :=
  current (aC S) hG (derivedMinimiser S hG P mc n hn hmc hm X U V)

theorem derivedMinimiserOn_of_chart {U V : SupportedConfig T Xf N}
    (d : DerivedChart S hG P mc n hn hmc hm X U V) :
    ∃ d' : DerivedChart S hG P mc n hn hmc hm X U V,
      derivedMinimiserOn S hG P mc n hn hmc hm X U V = d'.config := by
  classical
  refine ⟨Classical.choice ⟨d⟩, ?_⟩
  simp [derivedMinimiserOn, show Nonempty (DerivedChart S hG P mc n hn hmc hm X U V) from ⟨d⟩]

/-- The derived configuration reads `U` and `𝐔` on the bonds of `X` only. -/
theorem derivedMinimiser_congr {U U' V V' : Cfg[S]} (hU : restrictSupport T Xf U = restrictSupport T Xf U')
    (hV : restrictSupport T Xf V = restrictSupport T Xf V') :
    derivedMinimiser S hG P mc n hn hmc hm X U V = derivedMinimiser S hG P mc n hn hmc hm X U' V' := by
  unfold derivedMinimiser
  rw [hU, hV]

end RetainedSmallField
end CoreLean
