module

public import CoreLean.AgreeOnSupport
public import CoreLean.WalkIsWideStep
public import CoreLean.OldFamilyFull
public import CoreLean.LABlockSize
public import CoreLean.GridReal
public import CoreLean.LABoxTermBg
public import CoreLean.PairTerms7
public import CoreLean.RemEfReal
public import CoreLean.StepFieldsExist
public import CoreLean.AA3c
public import Mathlib.Topology.UniformSpace.Ascoli

@[expose] public section

/-! # `prop:localised-action`: the statement

BALABAN_CORE.tex, `prop:localised-action` ("The Local Terms of the Fluctuation Action"), (i)–(vi) and the last
paragraph. The walk families, the charts of the boxes, and the gauges of the cubes are chosen in the proof and do not
appear here.

* `SettingNumbers`: the numbers fixed before `κ`: `β_d`, those of `def:layer-condition` and of `def:block-size`, and the
  exponents of `M_c` and `M_w`. `PairSetting.HasNumbers`: a pair setting is formed with them and with
  `κ₁ = 2^{10}κ`. `PairSetting.withBr`: the same setting with another number `B_r`.
* `StepGeometry`: a setting of `def:step-setting` and `def:scale-cubes` with the numbers `L`, `k`, `n`, `M`, the
  background, the region `Λ`, and the set `bs` of the bonds of the fluctuation field. Either `Λ` satisfies the condition
  of the proposition on the points near `Λ` and `bs = 𝖻^*(Λ) = 𝖻^*(𝒪) ∩ Λ_b` (`def:unit-form`(iii)), or `Λ = 𝒪` and
  `bs = 𝖻^*(𝒪)`, the setting of (v). The clauses (i)–(iv) are stated for both.
* `StepCouplings`: `g`, the families `𝐄^{(j)}`, and their coefficients `β_j`; they vary in (iv).
* `IsField`: `A` is a function on `bs` (zero on the other bonds) with values in `𝔤^c` and `g‖A‖_∞ < ε^f`.
* `ZCond`: the sets `Z` of (ii) and of (v).
* `LocRadii`, `StepRep`, `LayerRep`: the radii of (ii), the representatives of (ii), and the pairs (a)–(c) of (vi), with their forms.
* `MapsOnto`, `PairCorr`, `FieldCorr`, `TermsCorr`: the data of the second setting of (ii) under a grid map.
* `LocalisedActionStatement`. -/

open Set
open scoped Classical Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedUnit

open Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge RetainedVariational MultiscaleAverages
  LatticePaths AxialReference WalkLocal BlockFormDirichlet PairConcrete RemainderLocal BlockPaths AverageHolo
  SequenceOperators RetainedSmallField RelativeAverage

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => Matˣ

/-! ### The numbers -/

/-- **The numbers which are fixed before `κ`** (see the module documentation). -/
structure SettingNumbers where
  βd : ℝ
  layer : LayerConditionData
  block : BlockSizeData
  mc : ℕ
  mw : ℕ
  RW : ℕ
  block_Mw : block.Mw = (block.L : ℝ) ^ mw
  block_RW : block.RW = RW

/-- The pair setting `Q` is formed with the numbers `ν` and `P₀`, and with the parameter `κ₁ = 2^{10}κ` of
`def:block-size`. -/
structure _root_.CoreLean.RetainedSmallField.PairSetting.HasNumbers {hG : G.LieInput} {S : SeqDom}
    (Q : PairSetting hG S) {L₀ : ℕ} (P₀ : DerivedConstants hG L₀) (ν : SettingNumbers) (κ : ℝ) : Prop where
  P_eq : Q.P.SameNumbers P₀
  βd_eq : Q.βd = ν.βd
  layer_eq : Q.layer = ν.layer
  block_eq : Q.block = ν.block
  mc_eq : Q.mc = ν.mc
  κ₁_eq : Q.κ₁ = 2 ^ (10 : ℕ) * κ

/-- The pair setting with the number `B_r` replaced. -/
def _root_.CoreLean.RetainedSmallField.PairSetting.withBr {hG : G.LieInput} {S : SeqDom} (Q : PairSetting hG S)
    (Br : ℝ) (h : 1 ≤ Br) : PairSetting hG S :=
  { Q with Br := Br, one_le_Br := h }

/-! ### The setting -/

/-- `Λ` is a union of cubes of `π_{n+1}` in `𝒪` such that every point within the distance `2Ma_n` of `Λ` has a distance
of at least `10Ma_n` from the complement of `𝒪`. -/
structure IsInner (S : SeqDom) (n : ℕ) (Λ : Set (Tor (ellT S.L S.mT))) : Prop where
  sub : Λ ⊆ stepO S n
  cubes : IsCubeUnion S (gridSide S (S.L ^ S.mM) (n + 1)) Λ
  margin : ∀ x ∈ Λ, ∀ y, ‖y - x‖ ≤ 2 * gridSide S (S.L ^ S.mM) n → ∀ w ∉ stepO S n,
    10 * gridSide S (S.L ^ S.mM) n ≤ ‖y - w‖

/-- **`𝖻^*(Λ) = 𝖻^*(𝒪) ∩ Λ_b^{(n)}`** (`def:unit-form`(iii)): the bonds of `𝖻^*(𝒪)` with both ends in `Λ`. -/
def bStarΛ (S : SeqDom) (n : ℕ) (Λ : Set (Tor (ellT S.L S.mT))) : Set (Fin 4 × Site (nn (hS S) S.mT S.k n)) :=
  {b | b ∈ bStarO S n ∧ levelPoint S n b.2 ∈ Λ ∧ levelPoint S n (b.2 + unit _ b.1) ∈ Λ}

/-- **A setting of the proposition** (see the module documentation), with `M = L^{m_M}`. -/
structure StepGeometry (hG : G.LieInput) (R₀ : SeqDom) (P₀ : DerivedConstants hG R₀.L) (ν : SettingNumbers)
    (κ mm aV0 aV1 B₃ εBF cloc : ℝ) (k n mM : ℕ) where
  S : SeqDom
  L_eq : S.L = R₀.L
  k_eq : S.k = k
  mM_eq : S.mM = mM
  step : IsStepSequence S n (S.L ^ ν.mc)
  torus : 32 * gridSide S (S.L ^ S.mM) n ≤ ellT S.L S.mT
  /-- `20Ma_k < ℓ_𝕋`, the standing assumption of the walk expansions (the remark before `thm:walks`) -/
  wide : 10 * S.L ^ S.mM < S.L ^ S.mT
  Q : PairSetting hG S
  numbers : Q.HasNumbers P₀ ν κ
  /-- the Dirichlet domain of the operators of the old sequence: the torus, or a wide union of cubes of side `M_wa₀` -/
  ΩD : Set (Tor (ellT S.L S.mT))
  isWide : S.IsWide ΩD
  grid : ∀ (hmw : ν.mw ≤ (oldSeq S n).mM) (hC : RetainedBaseCells (oldSeq S n) ν.mw) hM hR,
    WalkBridge.GridDirichlet (WalkFamilies.walkSeq S n ν.mw hmw hC) hM hR ΩD
  /-- the support of the minimisers and of the action -/
  W : Set (Site (SequenceAverages.N0 S))
  /-- the support of the pairs of (vi), a part of `W`: it contains the neighbourhoods of the walk cubes and the points
  within `Ma₁` of `Ω₁`. The core forms the minimisers on a support `W_s ⊇ W` and reads the pairs on `W` -/
  Wp : Set (Site (SequenceAverages.N0 S))
  Wp_sub : Wp ⊆ W
  support : WalkFamilies.IsWalkSupport S n ν.mw ν.RW ΩD Wp
  near_one : ∀ x, ∀ v ∈ S.Ω 1, dist (S.ef x) v ≤ gridSide S (S.L ^ S.mM) 1 → x ∈ Wp
  /-- the background -/
  D : StepData hG S aV0 aV1 B₃ εBF W
  small : B₃ * D.ε₁ ≤ cloc
  /-- the data of the old terms, `N_t` the least integer with `L^{−N_t} ≤ 𝗆` -/
  OD : OldTermData S n
  Nt_least : IsLeast {m : ℕ | ((S.L : ℝ) ^ m)⁻¹ ≤ mm} OD.Nt
  Λ : Set (Tor (ellT S.L S.mT))
  /-- the bonds of the fluctuation field -/
  bs : Set (Fin 4 × Site (nn (hS S) S.mT S.k n))
  region : (IsInner S n Λ ∧ bs = bStarΛ S n Λ) ∨ (Λ = stepO S n ∧ bs = bStarO S n)

/-- **The setting with another background** on the same sequence and support. -/
def StepGeometry.withBg {hG : G.LieInput} {R₀ : SeqDom} {P₀ : DerivedConstants hG R₀.L} {ν : SettingNumbers} {κ mm aV0 aV1 B₃ εBF cloc : ℝ} {k n mM : ℕ}
    (𝒢 : StepGeometry hG R₀ P₀ ν κ mm aV0 aV1 B₃ εBF cloc k n mM) (D : StepData hG 𝒢.S aV0 aV1 B₃ εBF 𝒢.W) (hD : B₃ * D.ε₁ ≤ cloc) :
    StepGeometry hG R₀ P₀ ν κ mm aV0 aV1 B₃ εBF cloc k n mM := { 𝒢 with D := D, small := hD }

/-- **The conditions `eq:localised-space-radii`** on the radii `α'₀`, `α'₁` of (ii), at `L` and `M`. -/
structure LocRadii (L M Br α₀ α₁ csp C₁₈ α₀' α₁' : ℝ) : Prop where
  pos₀ : 0 < α₀'
  pos₁ : 0 < α₁'
  sum : Br * α₀' + α₁' ≤ csp
  six : 6 * α₀' ≤ L * α₀
  two : 2 * α₁' ≤ L * α₁
  four : 4 * C₁₈ * M * α₀' ≤ α₁

/-- The numbers of the coefficients of `def:reference-coefficient`. -/
structure RefNumbers where
  a₆ : ℝ
  C₂₀ : ℝ
  δ₆ : ℝ
  Ct : ℝ
  Cs : ℝ

section

variable {hG : G.LieInput} {R₀ : SeqDom} {P₀ : DerivedConstants hG R₀.L} {ν : SettingNumbers}
  {κ mm aV0 aV1 B₃ εBF cloc : ℝ} {k n mM : ℕ}

/-- **The couplings and the old terms of a setting**: `g > 0`, the families of regular terms with the constants
`(α₀, α₁, E₀, κ)`, and their coefficients `β_j` with a reference length `ℓ_r`, `32Ma_n ≤ ℓ_r ≤ ℓ_𝕋`. The core reads the
polarisation with the normalised trace `tr = N^{−1}Tr`, and `IsRefCoefficient` with `Tr`, so the core's coefficient is `N`
times the one of `IsRefCoefficient` (F588): the condition is on `β_j/N`. -/
structure StepCouplings (ρ : RefNumbers) (𝒢 : StepGeometry hG R₀ P₀ ν κ mm aV0 aV1 B₃ εBF cloc k n mM)
    (α₀ α₁ E₀ : ℝ) where
  g : ℝ
  g_pos : 0 < g
  T : ∀ j : ℕ, OldFamily 𝒢.Q j α₀ α₁ E₀ κ
  β : ℕ → ℝ
  ℓr : ℝ
  ℓr_ge : 32 * gridSide 𝒢.S (𝒢.S.L ^ 𝒢.S.mM) n ≤ ℓr
  ref : ∀ j, 1 ≤ j → j ≤ n → ∀ hj : j ≤ 𝒢.S.k, ∃ c : ZoneChart 𝒢.S 𝒢.Q univ j hj,
    Cover.IsRefCoefficient ρ.a₆ ρ.C₂₀ ρ.δ₆ ρ.Ct ρ.Cs 𝒢.S 𝒢.Q hj c (T j) (β j / N) ℓr

/-- The couplings and the old terms of a setting, in the setting with another background. -/
def StepCouplings.withBg {ρ : RefNumbers} {𝒢 : StepGeometry hG R₀ P₀ ν κ mm aV0 aV1 B₃ εBF cloc k n mM} {α₀ α₁ E₀ : ℝ} (𝒞 : StepCouplings ρ 𝒢 α₀ α₁ E₀)
    (D : StepData hG 𝒢.S aV0 aV1 B₃ εBF 𝒢.W) (hD : B₃ * D.ε₁ ≤ cloc) : StepCouplings ρ (𝒢.withBg D hD) α₀ α₁ E₀ :=
  ⟨𝒞.g, 𝒞.g_pos, 𝒞.T, 𝒞.β, 𝒞.ℓr, 𝒞.ℓr_ge, 𝒞.ref⟩

namespace StepGeometry

/-- The Dirichlet domain of a setting is wide. -/
instance (𝒢 : StepGeometry hG R₀ P₀ ν κ mm aV0 aV1 B₃ εBF cloc k n mM) : Fact (𝒢.S.IsWide 𝒢.ΩD) := ⟨𝒢.isWide⟩

variable (𝒢 : StepGeometry hG R₀ P₀ ν κ mm aV0 aV1 B₃ εBF cloc k n mM)

/-- The support contains the points within `3a₁` of `Ω₁`, when `3 ≤ M`. -/
theorem near_three (hM : 3 ≤ 𝒢.S.L ^ 𝒢.S.mM) (x : Site (SequenceAverages.N0 𝒢.S)) (y : Tor (ellT 𝒢.S.L 𝒢.S.mT))
    (hy : y ∈ 𝒢.S.Ω 1) (h : dist (𝒢.S.ef x) y ≤ 3 * sp 𝒢.S.L 𝒢.S.k 1) : x ∈ 𝒢.W :=
  𝒢.Wp_sub (𝒢.near_one x y hy (h.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hM) (Lattices.sp_pos 𝒢.S.Lpos 1).le)))

/-- The support is a collar of `Ω₁`, when `3 ≤ M`. -/
theorem collar (hM : 3 ≤ 𝒢.S.L ^ 𝒢.S.mM) : SupportCollar 𝒢.S 𝒢.W := supportCollar_of_three (𝒢.near_three hM)

/-- The bounds of the background on the support, with the constant `c_loc`. -/
theorem field_bounds : WalkLocal.RetainedBaseFieldBounds (S := 𝒢.S) hG 𝒢.W 𝒢.D.U cloc := fun j hj => by
  obtain ⟨h1, h2⟩ := 𝒢.D.field_bounds j hj
  refine ⟨fun μ ν x hP => (h1 μ ν x hP).trans (mul_le_mul_of_nonneg_right 𝒢.small (sq_nonneg _)),
    fun μ x hx hx' h6 => (h2 μ x hx hx' h6).trans ?_⟩
  exact div_le_div_of_nonneg_right 𝒢.small (pow_nonneg (Lattices.sp_pos 𝒢.S.Lpos j).le 3)

/-- The background is regular on the support with the constant `c_loc`. -/
theorem regularOn : RegularOn 𝒢.S hG 𝒢.W 𝒢.D.U cloc := ⟨𝒢.D.U_G, 𝒢.field_bounds⟩

/-- The support of a setting contains the points within `Ma₁` of `Ω₁`. -/
theorem near : SupportNear 𝒢.S 𝒢.W := fun x v hv h => 𝒢.Wp_sub (𝒢.near_one x v hv h)

/-- The support of the pairs of a setting contains the points within `Ma₁` of `Ω₁`. -/
theorem nearP : SupportNear 𝒢.S 𝒢.Wp := 𝒢.near_one

/-- The support of the minimisers contains the neighbourhoods of the walk cubes. -/
theorem supportW : WalkFamilies.IsWalkSupport 𝒢.S n ν.mw ν.RW 𝒢.ΩD 𝒢.W :=
  ⟨fun x v hv h => 𝒢.Wp_sub (𝒢.support.near_domain x v hv h), fun j h1 h2 x v hv h => 𝒢.Wp_sub (𝒢.support.near_layer j h1 h2 x v hv h)⟩

/-- The background is critical, as a configuration of the torus. -/
theorem critical (hM : 3 ≤ 𝒢.S.L ^ 𝒢.S.mM) (hRM : 2 * 𝒢.S.L ≤ 𝒢.S.R * 𝒢.S.L ^ 𝒢.S.mM) :
    CriticalField 𝒢.S hG 𝒢.D.U := 𝒢.D.critical_of_collar (𝒢.collar hM) hRM

/-- The torus of the setting. -/
abbrev Tr : Type := Tor (ellT 𝒢.S.L 𝒢.S.mT)

/-- The fluctuation fields, functions on the bonds of `T^{(n)}`. -/
abbrev Fld : Type := Form1 N (nn (hS 𝒢.S) 𝒢.S.mT 𝒢.S.k n)

/-- The side `Ma_n` of the cubes of `π_n`. -/
abbrev side : ℝ := gridSide 𝒢.S (𝒢.S.L ^ 𝒢.S.mM) n

/-- **The functions `A`**: they vanish off `bs`, have their values in `𝔤^c`, and `g‖A‖_∞ < ε^f`. -/
structure IsField (g εf : ℝ) (A : 𝒢.Fld) : Prop where
  supp : ∀ μ x, (μ, x) ∉ 𝒢.bs → A μ x = 0
  lieC : ∀ μ x, A μ x ∈ G.lieC
  small : g * ‖A‖ < εf

/-- The real functions `A`. -/
def IsRealField (g εf : ℝ) (A : 𝒢.Fld) : Prop := 𝒢.IsField g εf A ∧ ∀ μ x, A μ x ∈ G.lie

/-- `A` and `A'` agree on the bonds of `T^{(n)}` in `Y`. -/
def AgreeOn (Y : Set 𝒢.Tr) (A A' : 𝒢.Fld) : Prop :=
  ∀ μ x, levelPoint 𝒢.S n x ∈ Y → levelPoint 𝒢.S n (x + unit _ μ) ∈ Y → A μ x = A' μ x

/-- **The sets `Z` of (ii) and (v)**: connected unions of cubes of `π_{n+1}` in `Λ` with the condition on the points
within the distance `2Ma_n` (which holds for every `Z ⊆ Λ` if it holds for `Λ`). -/
def ZCond (Z : Set 𝒢.Tr) : Prop := Z ⊆ 𝒢.Λ ∧ IsLocDomain 𝒢.S (n + 1) Z ∧ IsInner 𝒢.S n Z

/-- `Y ∈ 𝐃_n` with `Y^∼ ⊂ Z`. -/
def YIn (Y Z : Set 𝒢.Tr) : Prop := IsLocDomain 𝒢.S n Y ∧ tilde 𝒢.S 𝒢.side Y ⊆ Z

/-- `Y ∈ 𝐃_n` meets `Λ`. -/
def YMeets (Y : Set 𝒢.Tr) : Prop := IsLocDomain 𝒢.S n Y ∧ (Y ∩ 𝒢.Λ).Nonempty

/-- The background `(U_{n+1}, J(U_{n+1}))` restricted to `X`. -/
def bg (X : Set 𝒢.Tr) : PairOn (N := N) 𝒢.S X := currentPair 𝒢.S hG X 𝒢.D.U

/-- **A representative of `𝔘^c_{n+1}(Z; α'₀, α'₁)` formed with `B_r`, with the forms of its second entry.** The gauges
of the boxes are in the form `BoxGaugeG`, and `K` is a `2`-form. -/
structure StepRep (Br : ℝ) (hBr : 1 ≤ Br) (Z : Set 𝒢.Tr) (α₀' α₁' : ℝ) (q : PairOn (N := N) 𝒢.S Z)
    (U : SupportedConfig 𝒢.S (fineSet 𝒢.S Z) N) (A' : XBonds 𝒢.S Z → Mat) (K : Form2 N (SequenceAverages.N0 𝒢.S))
    (ψ : Form0 N (SequenceAverages.N0 𝒢.S)) (p : Form1 N (SequenceAverages.N0 𝒢.S)) : Prop where
  rep : PairSpaceRep (𝒢.Q.withBr Br hBr) (n + 1) Z α₀' α₁' α₀' q U A'
  boxes : ∀ B : CoverGridBox, PairBox 𝒢.S Z (n + 1) B →
    WalkFamilies.BoxGaugeG G 𝒢.S (supportedConfigValue 𝒢.S (fineSet 𝒢.S Z) U) (n + 1) B
      (boxSide 𝒢.S (n + 1) B / sp 𝒢.S.L 𝒢.S.k (n + 1) * Br * α₀')
  div : DivergenceFormsOn 𝒢.S hG 𝒢.Q.βd Z (supportedConfigValue 𝒢.S (fineSet 𝒢.S Z) U) (n + 1) α₀'
    (formValue 𝒢.S Z q.2) K ψ p
  skew : ∀ μ ν x, K ν μ x = -K μ ν x

/-- **The pairs of (vi)**: a pair `𝐔 = e^{ia₀A'}U` on the bonds of `Y^∼` with (a)–(c), where the bounds and the equation
of the second entry are required on `Y^∼ ∩ W` and on `Y ∩ W`, for the support `W` of the pairs of the setting; in (b) the
gradient of `A'` is bounded at the plaquettes of `Y ∩ W` only. -/
structure LayerRep (Y : Set 𝒢.Tr) (t n' γ₀' : ℝ) (q : PairOn (N := N) 𝒢.S (tilde 𝒢.S 𝒢.side Y))
    (U : SupportedConfig 𝒢.S (fineSet 𝒢.S (tilde 𝒢.S 𝒢.side Y)) N) (A' : Form1 N (SequenceAverages.N0 𝒢.S))
    (K : Form2 N (SequenceAverages.N0 𝒢.S)) (ψ : Form0 N (SequenceAverages.N0 𝒢.S))
    (p : Form1 N (SequenceAverages.N0 𝒢.S)) : Prop where
  real_mem : ∀ b, U b ∈ G.carrier
  form_mem : ∀ b : XBonds 𝒢.S (tilde 𝒢.S 𝒢.side Y), A' b.val.1 b.val.2 ∈ G.lieC
  second_mem : ∀ b, q.2 b ∈ G.lieC
  rep : ∀ b, q.1 b = expU ((Complex.I * aC 𝒢.S) • A' b.val.1 b.val.2) * U b
  /-- (a) -/
  a : RetainedBaseFieldBounds (S := 𝒢.S) hG (fineSet 𝒢.S (tilde 𝒢.S 𝒢.side Y ∩ WalkFamilies.latSupport 𝒢.S 𝒢.Wp))
    (supportedConfigValue 𝒢.S (fineSet 𝒢.S (tilde 𝒢.S 𝒢.side Y)) U) t
  /-- (b) -/
  b : WalkFamilies.FormBoundOn 𝒢.S (fineSet 𝒢.S (Y ∩ WalkFamilies.latSupport 𝒢.S 𝒢.Wp))
    (supportedConfigValue 𝒢.S (fineSet 𝒢.S (tilde 𝒢.S 𝒢.side Y)) U) A' n'
  /-- (c) -/
  K_mem : ∀ μ ν x, K μ ν x ∈ G.lieC
  ψ_mem : ∀ x, ψ x ∈ G.lieC
  p_mem : ∀ μ x, p μ x ∈ G.lieC
  skew : ∀ μ ν x, K ν μ x = -K μ ν x
  c_eq : ∀ b : XBonds 𝒢.S (tilde 𝒢.S 𝒢.side Y), IsInteriorBond 𝒢.S (fineSet 𝒢.S (Y ∩ WalkFamilies.latSupport 𝒢.S 𝒢.Wp)) b.val.1 b.val.2 →
    q.2 b = Ds2 (aC 𝒢.S) (supportedConfigValue 𝒢.S (fineSet 𝒢.S (tilde 𝒢.S 𝒢.side Y)) U) K
        b.val.1 b.val.2 +
      D0 (aC 𝒢.S) (supportedConfigValue 𝒢.S (fineSet 𝒢.S (tilde 𝒢.S 𝒢.side Y)) U) ψ
        b.val.1 b.val.2 + p b.val.1 b.val.2
  c_size : WalkFamilies.LocalSizeAt (tilde 𝒢.S 𝒢.side Y ∩ WalkFamilies.latSupport 𝒢.S 𝒢.Wp)
    (supportedConfigValue 𝒢.S (fineSet 𝒢.S (tilde 𝒢.S 𝒢.side Y)) U) 𝒢.Q.βd γ₀' K ψ p

/-- `Ad_wA` for a gauge transformation `w` of the fine sites: `(Ad_wA)(b) = Ad_{w(b_−)}A(b)`. -/
def adField (w : Site (SequenceAverages.N0 𝒢.S) → GLN) (A : 𝒢.Fld) : 𝒢.Fld :=
  AdF (w ∘ SFCov.ups (hS 𝒢.S) 𝒢.S.mT 𝒢.S.k n) A

/-- The number `#(Y)` of the cubes of `Y`. -/
def card (Y : Set 𝒢.Tr) : ℕ := (gridCentres 𝒢.S 𝒢.side Y).ncard

end StepGeometry

/-! ### Transports under a grid map -/

section Grid

variable (𝒢 𝒢' : StepGeometry hG R₀ P₀ ν κ mm aV0 aV1 B₃ εBF cloc k n mM) {X₀ : Set (Site (SequenceAverages.N0 𝒢.S))}

/-- `X' = τ(X)` for unions of cubes, read on the fine sites. -/
def MapsOnto (τ : GridMaps.GridMap 𝒢.S 𝒢'.S n X₀) (X : Set 𝒢.Tr) (X' : Set 𝒢'.Tr) : Prop :=
  τ.map '' fineSet 𝒢.S X = fineSet 𝒢'.S X'

/-- `q' = τ_*q`. -/
def PairCorr (τ : GridMaps.GridMap 𝒢.S 𝒢'.S n X₀) {X : Set 𝒢.Tr} {X' : Set 𝒢'.Tr} (q : PairOn (N := N) 𝒢.S X)
    (q' : PairOn (N := N) 𝒢'.S X') : Prop :=
  ∀ μ x (h : (μ, x) ∈ supportBondSet 𝒢.S (fineSet 𝒢.S X))
    (h' : (τ.σ μ, τ.map x) ∈ supportBondSet 𝒢'.S (fineSet 𝒢'.S X')),
    q'.1 ⟨(τ.σ μ, τ.map x), h'⟩ = q.1 ⟨(μ, x), h⟩ ∧ q'.2 ⟨(τ.σ μ, τ.map x), h'⟩ = q.2 ⟨(μ, x), h⟩

/-- `U' = τ_*U` for the gauge fields. -/
def RealCorr (τ : GridMaps.GridMap 𝒢.S 𝒢'.S n X₀) {X : Set 𝒢.Tr} {X' : Set 𝒢'.Tr} (U : SupportedConfig 𝒢.S (fineSet 𝒢.S X) N)
    (U' : SupportedConfig 𝒢'.S (fineSet 𝒢'.S X') N) : Prop :=
  ∀ μ x (h : (μ, x) ∈ supportBondSet 𝒢.S (fineSet 𝒢.S X))
    (h' : (τ.σ μ, τ.map x) ∈ supportBondSet 𝒢'.S (fineSet 𝒢'.S X')), U' ⟨(τ.σ μ, τ.map x), h'⟩ = U ⟨(μ, x), h⟩

/-- The pairs `(U, J)` with real entries: `U_b ∈ G`, `J_b ∈ 𝔤`. -/
def StepGeometry.PairReal {X : Set 𝒢.Tr} (q : PairOn (N := N) 𝒢.S X) : Prop := (∀ b, q.1 b ∈ G.carrier) ∧ ∀ b, q.2 b ∈ G.lie

/-- `A' = τ_*A` on the bonds of `Y`. -/
def FieldCorr (τ : GridMaps.GridMap 𝒢.S 𝒢'.S n X₀) (Y : Set 𝒢.Tr) (A : 𝒢.Fld) (A' : 𝒢'.Fld) : Prop :=
  ∀ μ y y', levelPoint 𝒢.S n y ∈ Y → levelPoint 𝒢.S n (y + unit _ μ) ∈ Y →
    τ.map (SFCov.ups (hS 𝒢.S) 𝒢.S.mT 𝒢.S.k n y) = SFCov.ups (hS 𝒢'.S) 𝒢'.S.mT 𝒢'.S.k n y' → A' (τ.σ μ) y' = A μ y

/-- `𝐄'^{(j)}(τ(X'), τ_*·, τ(z)) = 𝐄^{(j)}(X', ·, z)` at the pairs of the classes for the domains `X' ⊂ Y` at the scales `j ≤ n`; for a grid map with permuted
directions at the real pairs only (`def:regular-terms`(vi)). -/
def TermsCorr {ρ : RefNumbers} {α₀ α₁ E₀ : ℝ} (𝒞 : StepCouplings ρ 𝒢 α₀ α₁ E₀) (𝒞' : StepCouplings ρ 𝒢' α₀ α₁ E₀)
    (τ : GridMaps.GridMap 𝒢.S 𝒢'.S n X₀) (Y : Set 𝒢.Tr) : Prop :=
  ∀ j, 1 ≤ j → j ≤ n → ∀ X ⊆ Y, IsLocDomain 𝒢.S j X → ∀ X', IsLocDomain 𝒢'.S j X' → MapsOnto 𝒢 𝒢' τ X X' →
    ∀ x ∈ fineSet 𝒢.S X, 𝒢.S.ef x ∈ 𝒢.S.TL j →
    ∀ q ∈ (𝒞.T j).dom.set X, ∀ q' : PairOn (N := N) 𝒢'.S X', PairCorr 𝒢 𝒢' τ q q' → τ.σ = 1 ∨ 𝒢.PairReal q →
      (𝒞'.T j).E X' q' (𝒢'.S.ef (τ.map x)) = (𝒞.T j).E X q (𝒢.S.ef x)

end Grid

/-! ### The functions -/

/-- **A potential with its decomposition** `𝐕 = ½⟨A, 𝒬(A)A⟩ + 𝐕''`: the function, the operator (through its form
`⟨a, 𝒬(b, b')a'⟩`, a bilinear form in the values at two bonds), and `𝐕''`. -/
structure Potential (𝒢 : StepGeometry hG R₀ P₀ ν κ mm aV0 aV1 B₃ εBF cloc k n mM) where
  V : 𝒢.Fld → ℂ
  Qf : 𝒢.Fld → (Fin 4 × Site (nn (hS 𝒢.S) 𝒢.S.mT 𝒢.S.k n)) → (Fin 4 × Site (nn (hS 𝒢.S) 𝒢.S.mT 𝒢.S.k n)) →
    Mat →L[ℂ] Mat →L[ℂ] ℂ
  V'' : 𝒢.Fld → ℂ

namespace Potential

variable {𝒢 : StepGeometry hG R₀ P₀ ν κ mm aV0 aV1 B₃ εBF cloc k n mM}

/-- `½⟨A, 𝒬(A)A⟩`. -/
def quad (W : Potential 𝒢) (A : 𝒢.Fld) : ℂ := 1 / 2 * ∑ b, ∑ b', W.Qf A b b' (A b.1 b.2) (A b'.1 b'.2)

/-- **(iii)** at one field `A`: the decomposition, the symmetry, and the bounds `eq:localised-action-bounds`. -/
structure Bounds (W : Potential 𝒢) (Y : Set 𝒢.Tr) (C₁₀ E₀ εf : ℝ) (q : ℕ) (A : 𝒢.Fld) : Prop where
  eq : W.V A = W.quad A + W.V'' A
  symm : ∀ b b' X X', W.Qf A b b' X X' = W.Qf A b' b X' X
  form : ∀ b b', ‖W.Qf A b b'‖ ≤ C₁₀ * εf * ((R₀.L : ℝ) ^ mM) ^ q *
    Real.exp (-2 * κ * (linearSize 𝒢.S n Y + 𝒢.card Y))
  rest : ‖W.V'' A‖ ≤ C₁₀ * E₀ * εf * ((R₀.L : ℝ) ^ mM) ^ q * Real.exp (-(4 / 5) * κ * linearSize 𝒢.S n Y)

/-- The three functions of a potential have a property of functions of `A`. -/
def Each (W : Potential 𝒢) (P : (𝒢.Fld → ℂ) → Prop) : Prop := P W.V ∧ P W.quad ∧ P W.V''

end Potential

end

/-! ### The statement -/

/-- **The identity (i)**, at a chart `d` of `prop:action-fluctuation` for the background: for the real `A`,
`𝐏^{(n)}(g; A) + Σ_τ(𝐄_τ(U_n) − 𝐄_τ(U_{n+1})) = Σ_Y𝐕(Y; A)` over the `Y ∈ 𝐃_n` which meet `Λ`, for every minimal
configuration `U_n` of the old sequence on the support of the setting for the data with the field `e^{iB'}V^{(n)}`. -/
def IdentityAt {hG : G.LieInput} {R₀ : SeqDom} {P₀ : DerivedConstants hG R₀.L} {ν : SettingNumbers}
    {κ mm aV0 aV1 B₃ εBF cloc : ℝ} {k n mM : ℕ} {ρ : RefNumbers} {α₀ α₁ E₀ : ℝ}
    (𝒢 : StepGeometry hG R₀ P₀ ν κ mm aV0 aV1 B₃ εBF cloc k n mM) (𝒞 : StepCouplings ρ 𝒢 α₀ α₁ E₀)
    (rM a₈ εf : ℝ) (W : Set 𝒢.Tr → Potential 𝒢) : Prop :=
  ∃ (m₁ : ℕ) (hm : m₁ ≤ 𝒢.S.mM) (σ : CoordSetting G (r0 (hS 𝒢.S) rM) (hS 𝒢.S) 𝒢.S.mT 𝒢.S.k n) (α a₄ B_H C₆ : ℝ)
    (d : RetainedCriticalSolutionData (S := oldSeq (reblockOf 𝒢.S m₁ hm) n) hG 𝒢.D.U α a₄ B_H C₆ 𝒢.ΩD),
    σ.Vref = 𝒢.D.Vn n ∧ (∀ c, c ∈ σ.cset ↔ c ∈ cO 𝒢.S n) ∧ (∀ b, b ∈ σ.bset ↔ b ∈ bO 𝒢.S n) ∧ σ.IsReal ∧
    -- `d` is a chart of `prop:action-fluctuation`
    (∀ B' : 𝒢.Fld, (∀ μ x, B' μ x ∈ G.lie) → (∀ μ x, ‖B' μ x‖ ≤ a₈) → (∀ μ x, (μ, x) ∉ bO 𝒢.S n → B' μ x = 0) →
      ∀ Un, SupportedMinimalField (oldSeq (reblockOf 𝒢.S m₁ hm) n) hG 𝒢.W aV0 (movedData (reblockOf 𝒢.S m₁ hm) n 𝒢.D.U B')
          (restrictSupport (oldSeq (reblockOf 𝒢.S m₁ hm) n) 𝒢.W Un) →
        ActionFluctuationConclusion hG d 𝒢.W Un (constraintRowL (reblockOf 𝒢.S m₁ hm) n B')) ∧
    -- `eq:fluctuation-weight`: `𝐏^{(n)}` is the remainder of the density over the Gaussian weight
    (∀ A, 𝒢.IsRealField 𝒞.g εf A →
      ∀ Un, SupportedMinimalField (oldSeq (reblockOf 𝒢.S m₁ hm) n) hG 𝒢.W aV0
          (movedData (reblockOf 𝒢.S m₁ hm) n 𝒢.D.U (Bprime σ ((𝒞.g : ℂ) • A)))
          (restrictSupport (oldSeq (reblockOf 𝒢.S m₁ hm) n) 𝒢.W Un) →
        -((𝒞.g : ℂ) ^ 2)⁻¹ * (actionOn (oldSeq 𝒢.S n) 𝒢.W Un - actionOn (oldSeq 𝒢.S n) 𝒢.W 𝒢.D.U + gaugeFix 𝒢.S n σ.Vref (Bprime σ ((𝒞.g : ℂ) • A))) +
            ((∑ c ∈ σ.cset, Jc σ hG (σ.Cmap ((𝒞.g : ℂ) • A)) c) +
              ∑ b ∈ σ.bset, Complex.log (detC hG (Bprime σ ((𝒞.g : ℂ) • A) b.1 b.2))) =
          -(1 / 2) * ((𝒞.g : ℂ) ^ 2)⁻¹ * unitForm hG 𝒢.S n 𝒢.ΩD 𝒢.D.U (current (aC (oldSeq 𝒢.S n)) hG 𝒢.D.U) σ
              (σ.Cmap ((𝒞.g : ℂ) • A)) +
            fluctRemainder hG 𝒢.S n m₁ hm σ 𝒢.D.U d 𝒞.g A) ∧
    ∀ A, 𝒢.IsRealField 𝒞.g εf A →
      ∀ Un, SupportedMinimalField (oldSeq (reblockOf 𝒢.S m₁ hm) n) hG 𝒢.W aV0
          (movedData (reblockOf 𝒢.S m₁ hm) n 𝒢.D.U (Bprime σ ((𝒞.g : ℂ) • A)))
          (restrictSupport (oldSeq (reblockOf 𝒢.S m₁ hm) n) 𝒢.W Un) →
        fluctRemainder hG 𝒢.S n m₁ hm σ 𝒢.D.U d 𝒞.g A +
            ∑ᶠ (τ : OldTerm 𝒢.S) (_ : τ.Mem 𝒢.OD),
              (τ.value hG 𝒢.OD (fun j => (𝒞.T j).E) 𝒞.β Un - τ.value hG 𝒢.OD (fun j => (𝒞.T j).E) 𝒞.β 𝒢.D.U) =
          ∑ᶠ (Y : Set 𝒢.Tr) (_ : 𝒢.YMeets Y), (W Y).V A

/-- **The hypotheses of (iv) on the couplings**: `g` and the `β_j` are continuous in the parameter, and so are the
old terms at every real pair of their classes; the classes do not depend on the parameter. -/
def Couplings.Cont {hG : G.LieInput} {R₀ : SeqDom} {P₀ : DerivedConstants hG R₀.L} {ν : SettingNumbers}
    {κ mm aV0 aV1 B₃ εBF cloc : ℝ} {k n mM : ℕ} {ρ : RefNumbers} {α₀ α₁ E₀ : ℝ}
    (𝒢 : StepGeometry hG R₀ P₀ ν κ mm aV0 aV1 B₃ εBF cloc k n mM) {Pm : Type} [TopologicalSpace Pm]
    (𝒞 : Pm → StepCouplings ρ 𝒢 α₀ α₁ E₀) : Prop :=
  (Continuous fun h => (𝒞 h).g) ∧ (∀ j, 1 ≤ j → j ≤ n → Continuous fun h => (𝒞 h).β j) ∧
    (∀ j, 1 ≤ j → j ≤ n → ∀ X, IsLocDomain 𝒢.S j X → ∀ z ∈ 𝒢.S.TL j ∩ X, ∀ q', (∀ h, q' ∈ ((𝒞 h).T j).dom.set X) →
      (∀ b, q'.1 b ∈ G.carrier) → (∀ b, q'.2 b ∈ G.lie) → Continuous fun h => ((𝒞 h).T j).E X q' z) ∧
    ∀ h h' j, ((𝒞 h).T j).dom = ((𝒞 h').T j).dom

/-- **The clauses of `prop:localised-action` for the potentials** `Vb` of the background, `Vp` of the pairs of (ii), and `Vl` of
the pairs of (vi), in all settings with the given numbers. The old terms are those of an `OldFamily`: the background and the
representatives are arguments of its class (`BgArgs`, `PairArgs`), the terms are invariant at the complex pairs of the class, and the
transport under a grid map is stated for pairs whose image has with the image of the gauge field arguments of the classes of the second setting; a family
of regular terms has these properties. -/
def LAClauses {G : GaugeGroup N} {hG : G.LieInput} {R₀ : SeqDom} {P₀ : DerivedConstants hG R₀.L} {ν : SettingNumbers}
    {κ mm aV0 aV1 B₃ εBF cloc : ℝ} {k n mM : ℕ} {ρ : RefNumbers} {α₀ α₁ E₀ : ℝ} (rM a₈ εf C₁₀ csp cly C₁₈ : ℝ) (q : ℕ)
    (Vb : ∀ (𝒢 : StepGeometry hG R₀ P₀ ν κ mm aV0 aV1 B₃ εBF cloc k n mM) (_ : StepCouplings ρ 𝒢 α₀ α₁ E₀),
        Set 𝒢.Tr → Potential 𝒢)
    (Vp : ∀ (𝒢 : StepGeometry hG R₀ P₀ ν κ mm aV0 aV1 B₃ εBF cloc k n mM) (_ : StepCouplings ρ 𝒢 α₀ α₁ E₀)
        (Y : Set 𝒢.Tr), PairOn (N := N) 𝒢.S Y → Potential 𝒢)
    (Vl : ∀ (𝒢 : StepGeometry hG R₀ P₀ ν κ mm aV0 aV1 B₃ εBF cloc k n mM) (_ : StepCouplings ρ 𝒢 α₀ α₁ E₀)
        (Y : Set 𝒢.Tr), PairOn (N := N) 𝒢.S Y → Potential 𝒢) : Prop :=
  ∀ (𝒢 : StepGeometry hG R₀ P₀ ν κ mm aV0 aV1 B₃ εBF cloc k n mM),
  -- (i), (iii), (iv) at the background, the continuity in `A`, and the dependence on `A` in `Y` only
  (∀ 𝒞 : StepCouplings ρ 𝒢 α₀ α₁ E₀, BgArgs 𝒢.OD 𝒞.T 𝒢.D.U → IdentityAt 𝒢 𝒞 rM a₈ εf (Vb 𝒢 𝒞) ∧
    (∀ Y, 𝒢.YMeets Y → ContinuousOn (fun A => (Vb 𝒢 𝒞 Y).V A) {A | 𝒢.IsRealField 𝒞.g εf A}) ∧
    ∀ Y, 𝒢.YMeets Y → ∀ A, 𝒢.IsRealField 𝒞.g εf A →
      (Vb 𝒢 𝒞 Y).Bounds Y C₁₀ E₀ εf q A ∧
      ∀ A', 𝒢.IsRealField 𝒞.g εf A' → 𝒢.AgreeOn Y A A' → (Vb 𝒢 𝒞 Y).Each fun f => f A = f A') ∧
  (∀ {Pm : Type} [MetricSpace Pm] (𝒞 : Pm → StepCouplings ρ 𝒢 α₀ α₁ E₀), Couplings.Cont 𝒢 𝒞 →
    ∀ h₀ : Pm, ∀ A, 𝒢.IsRealField (𝒞 h₀).g εf A →
      ((∀ h, BgArgs 𝒢.OD (𝒞 h).T 𝒢.D.U) → ∀ Y, 𝒢.YMeets Y → ContinuousAt (fun h => (Vb 𝒢 (𝒞 h) Y).V A) h₀) ∧
      -- (iv) at the real representatives of (ii)
      (∀ (Br : ℝ) (hBr : 1 ≤ Br), Br ≤ 𝒢.Q.Br → ∀ α₀' α₁', LocRadii R₀.L ((R₀.L : ℝ) ^ mM) Br α₀ α₁ csp C₁₈ α₀' α₁' →
        ∀ Z, 𝒢.ZCond Z → ∀ Y, 𝒢.YIn Y Z → ∀ q' U A' K ψ p, 𝒢.StepRep Br hBr Z α₀' α₁' q' U A' K ψ p →
          (∀ h, PairArgs 𝒢.OD (𝒞 h).T Y q' U) → (∀ b, q'.1 b ∈ G.carrier) → (∀ b, q'.2 b ∈ G.lie) →
          ContinuousAt (fun h => (Vp 𝒢 (𝒞 h) Y (restrictPairTo 𝒢.S Z Y q')).V A) h₀) ∧
      -- (iv) at the real pairs of (vi)
      (𝒢.bs = bStarO 𝒢.S n → ∀ t n' γ₀', 0 < t → 0 < n' → 0 < γ₀' → t + n' + γ₀' ≤ cly → ∀ Y, 𝒢.YMeets Y →
        ∀ q' U A' K ψ p, 𝒢.LayerRep Y t n' γ₀' q' U A' K ψ p →
          (∀ h, PairArgs 𝒢.OD (𝒞 h).T Y q' U) → (∀ b, q'.1 b ∈ G.carrier) → (∀ b, q'.2 b ∈ G.lie) →
          ContinuousAt (fun h => (Vl 𝒢 (𝒞 h) Y (restrictPairTo 𝒢.S (tilde 𝒢.S 𝒢.side Y) Y q')).V A) h₀)) ∧
  -- (ii), with (iii), at the representatives of the space
  (∀ 𝒞 : StepCouplings ρ 𝒢 α₀ α₁ E₀, ∀ (Br : ℝ) (hBr : 1 ≤ Br), Br ≤ 𝒢.Q.Br →
    ∀ α₀' α₁', LocRadii R₀.L ((R₀.L : ℝ) ^ mM) Br α₀ α₁ csp C₁₈ α₀' α₁' → ∀ Z, 𝒢.ZCond Z → ∀ Y, 𝒢.YIn Y Z →
    (∀ q' U A' K ψ p, 𝒢.StepRep Br hBr Z α₀' α₁' q' U A' K ψ p → PairArgs 𝒢.OD 𝒞.T Y q' U → ∀ A, 𝒢.IsField 𝒞.g εf A →
      (Vp 𝒢 𝒞 Y (restrictPairTo 𝒢.S Z Y q')).Bounds Y C₁₀ E₀ εf q A ∧
      (∀ A₁, 𝒢.IsField 𝒞.g εf A₁ → 𝒢.AgreeOn Y A A₁ →
        (Vp 𝒢 𝒞 Y (restrictPairTo 𝒢.S Z Y q')).Each fun f => f A = f A₁) ∧
      ((∀ j, (𝒞.T j).IsInvariant) ∨ 𝒢.PairReal q' → ∀ w : Site (SequenceAverages.N0 𝒢.S) → GLN, (∀ x, w x ∈ G.carrier) →
        𝒢.IsField 𝒞.g εf (𝒢.adField w A) →
        (Vp 𝒢 𝒞 Y (restrictPairTo 𝒢.S Z Y (gaugePair 𝒢.S w q'))).V (𝒢.adField w A) =
            (Vp 𝒢 𝒞 Y (restrictPairTo 𝒢.S Z Y q')).V A ∧
          (Vp 𝒢 𝒞 Y (restrictPairTo 𝒢.S Z Y (gaugePair 𝒢.S w q'))).V'' (𝒢.adField w A) =
            (Vp 𝒢 𝒞 Y (restrictPairTo 𝒢.S Z Y q')).V'' A) ∧
      -- the transport under a grid map, for permuted directions at the real pairs
      (∀ (𝒢' : StepGeometry hG R₀ P₀ ν κ mm aV0 aV1 B₃ εBF cloc k n mM) (𝒞' : StepCouplings ρ 𝒢' α₀ α₁ E₀),
        𝒞'.g = 𝒞.g → (∀ j, 1 ≤ j → j ≤ n → 𝒞'.β j = 𝒞.β j) → 𝒢'.Q.Br = 𝒢.Q.Br →
        ∀ (τ : GridMaps.GridMap 𝒢.S 𝒢'.S n (fineSet 𝒢.S Z)) (Z' Y' : Set 𝒢'.Tr), τ.σ = 1 ∨ 𝒢.PairReal q' → 𝒢'.ZCond Z' → 𝒢'.YIn Y' Z' →
          MapsOnto 𝒢 𝒢' τ Z Z' → MapsOnto 𝒢 𝒢' τ Y Y' → TermsCorr 𝒢 𝒢' 𝒞 𝒞' τ Y →
          ∀ (q'' : PairOn (N := N) 𝒢'.S Z'), PairCorr 𝒢 𝒢' τ q' q'' → (∀ U'', RealCorr 𝒢 𝒢' τ U U'' → PairArgs 𝒢'.OD 𝒞'.T Y' q'' U'') →
          ∀ A'', 𝒢'.IsField 𝒞'.g εf A'' → FieldCorr 𝒢 𝒢' τ Y A A'' →
            (Vp 𝒢' 𝒞' Y' (restrictPairTo 𝒢'.S Z' Y' q'')).V A'' = (Vp 𝒢 𝒞 Y (restrictPairTo 𝒢.S Z Y q')).V A)) ∧
    -- the holomorphy in a parameter and in `A`, for representatives with one real part
    (∀ (m : ℕ) (O : Set (Fin m → ℂ)), IsOpen O → ∀ (U : SupportedConfig 𝒢.S (fineSet 𝒢.S Z) N)
      (q' : (Fin m → ℂ) → PairOn (N := N) 𝒢.S Z) (A' : (Fin m → ℂ) → XBonds 𝒢.S Z → Mat)
      (K : (Fin m → ℂ) → Form2 N (SequenceAverages.N0 𝒢.S)) (ψ : (Fin m → ℂ) → Form0 N (SequenceAverages.N0 𝒢.S))
      (p : (Fin m → ℂ) → Form1 N (SequenceAverages.N0 𝒢.S)) (A : (Fin m → ℂ) → 𝒢.Fld),
      AnalyticOnNhd ℂ A' O → AnalyticOnNhd ℂ K O → AnalyticOnNhd ℂ ψ O → AnalyticOnNhd ℂ p O → AnalyticOnNhd ℂ A O →
      (∀ z ∈ O, PairArgs 𝒢.OD 𝒞.T Y (q' z) U) →
      (∀ z ∈ O, 𝒢.StepRep Br hBr Z α₀' α₁' (q' z) U (A' z) (K z) (ψ z) (p z) ∧ 𝒢.IsField 𝒞.g εf (A z)) →
      AnalyticOnNhd ℂ (fun z => (Vp 𝒢 𝒞 Y (restrictPairTo 𝒢.S Z Y (q' z))).V (A z)) O ∧
      AnalyticOnNhd ℂ (fun z => (Vp 𝒢 𝒞 Y (restrictPairTo 𝒢.S Z Y (q' z))).V'' (A z)) O) ∧
    -- the value at the background
    (∀ U K ψ p, 𝒢.StepRep Br hBr Z α₀' α₁' (𝒢.bg Z) U 0 K ψ p → PairArgs 𝒢.OD 𝒞.T Y (𝒢.bg Z) U → ∀ A, 𝒢.IsRealField 𝒞.g εf A →
      (Vp 𝒢 𝒞 Y (𝒢.bg Y)).V A = (Vb 𝒢 𝒞 Y).V A)) ∧
  -- (vi), the pairs in the layers, in the setting of (v)
  (𝒢.bs = bStarO 𝒢.S n → ∀ 𝒞 : StepCouplings ρ 𝒢 α₀ α₁ E₀, ∀ t n' γ₀', 0 < t → 0 < n' → 0 < γ₀' →
    t + n' + γ₀' ≤ cly → ∀ Y, 𝒢.YMeets Y →
    (∀ q' U A' K ψ p, 𝒢.LayerRep Y t n' γ₀' q' U A' K ψ p → PairArgs 𝒢.OD 𝒞.T Y q' U → ∀ A, 𝒢.IsField 𝒞.g εf A →
      (Vl 𝒢 𝒞 Y (restrictPairTo 𝒢.S (tilde 𝒢.S 𝒢.side Y) Y q')).Bounds Y C₁₀ E₀ εf q A ∧
      ((∀ j, (𝒞.T j).IsInvariant) ∨ 𝒢.PairReal q' → ∀ w : Site (SequenceAverages.N0 𝒢.S) → GLN, (∀ x, w x ∈ G.carrier) →
        𝒢.IsField 𝒞.g εf (𝒢.adField w A) →
        (Vl 𝒢 𝒞 Y (restrictPairTo 𝒢.S (tilde 𝒢.S 𝒢.side Y) Y (gaugePair 𝒢.S w q'))).V (𝒢.adField w A) =
          (Vl 𝒢 𝒞 Y (restrictPairTo 𝒢.S (tilde 𝒢.S 𝒢.side Y) Y q')).V A) ∧
      -- the potential reads the pair on `Y` in the support only: the value is the same at each pair of (vi) which agrees there
      -- with the transformed pair
      ∀ w : Site (SequenceAverages.N0 𝒢.S) → GLN, (∀ x, w x ∈ G.carrier) →
        (∀ j, (𝒞.T j).IsInvariant) ∨ RealOnSupport G 𝒢.S 𝒢.Wp Y q' ∨ (∀ x, w x = 1) →
        ∀ q'' U₂ A₂ K₂ ψ₂ p₂, 𝒢.LayerRep Y t n' γ₀' q'' U₂ A₂ K₂ ψ₂ p₂ → AgreeOnSupport 𝒢.S 𝒢.Wp Y (gaugePair 𝒢.S w q') q'' →
        (Vl 𝒢 𝒞 Y (restrictPairTo 𝒢.S (tilde 𝒢.S 𝒢.side Y) Y q'')).V (𝒢.adField w A) =
          (Vl 𝒢 𝒞 Y (restrictPairTo 𝒢.S (tilde 𝒢.S 𝒢.side Y) Y q')).V A) ∧
    (∀ (m : ℕ) (O : Set (Fin m → ℂ)), IsOpen O →
      ∀ (U : SupportedConfig 𝒢.S (fineSet 𝒢.S (tilde 𝒢.S 𝒢.side Y)) N)
      (q' : (Fin m → ℂ) → PairOn (N := N) 𝒢.S (tilde 𝒢.S 𝒢.side Y))
      (A' : (Fin m → ℂ) → Form1 N (SequenceAverages.N0 𝒢.S))
      (K : (Fin m → ℂ) → Form2 N (SequenceAverages.N0 𝒢.S)) (ψ : (Fin m → ℂ) → Form0 N (SequenceAverages.N0 𝒢.S))
      (p : (Fin m → ℂ) → Form1 N (SequenceAverages.N0 𝒢.S)) (A : (Fin m → ℂ) → 𝒢.Fld),
      AnalyticOnNhd ℂ A' O → AnalyticOnNhd ℂ K O → AnalyticOnNhd ℂ ψ O → AnalyticOnNhd ℂ p O → AnalyticOnNhd ℂ A O →
      (∀ z ∈ O, PairArgs 𝒢.OD 𝒞.T Y (q' z) U) →
      (∀ z ∈ O, 𝒢.LayerRep Y t n' γ₀' (q' z) U (A' z) (K z) (ψ z) (p z) ∧ 𝒢.IsField 𝒞.g εf (A z)) →
      AnalyticOnNhd ℂ (fun z => (Vl 𝒢 𝒞 Y (restrictPairTo 𝒢.S (tilde 𝒢.S 𝒢.side Y) Y (q' z))).V (A z)) O)) ∧
  -- (vi), the background: (c) with `γ'₀ = L³B₃ε₁`, the unit of the first site of a bond being at most `L` times that of
  -- the layer of the bond (FINDINGS F608)
  (𝒢.bs = bStarO 𝒢.S n → ∀ Y, 𝒢.YMeets Y →
    (0 < 𝒢.D.ε₁ → ∀ n', 0 < n' → 𝒢.LayerRep Y (B₃ * 𝒢.D.ε₁) n' ((𝒢.S.L : ℝ) ^ (3 : ℕ) * (B₃ * 𝒢.D.ε₁)) (𝒢.bg (tilde 𝒢.S 𝒢.side Y))
      (restrictSupport 𝒢.S (fineSet 𝒢.S (tilde 𝒢.S 𝒢.side Y)) 𝒢.D.U) 0 0 0 (current (aC 𝒢.S) hG 𝒢.D.U)) ∧
    (∀ 𝒞 : StepCouplings ρ 𝒢 α₀ α₁ E₀, ∀ A, 𝒢.IsRealField 𝒞.g εf A →
      (Vl 𝒢 𝒞 Y (𝒢.bg Y)).V A = (Vb 𝒢 𝒞 Y).V A)) ∧
  -- the last paragraph: the background is a representative on the domains of the layers
  (∀ j, 1 ≤ j → j ≤ n + 1 → ∀ X, IsLocDomain 𝒢.S j X → X ⊆ 𝒢.S.Ω j → ∀ (Br : ℝ) (hBr : 1 ≤ Br) (α₀' α₁' : ℝ),
    mm / 2 ≤ α₀' → 0 < α₁' →
    PairSpaceRep (𝒢.Q.withBr Br hBr) j X α₀' α₁' α₀' (𝒢.bg X) (restrictSupport 𝒢.S (fineSet 𝒢.S X) 𝒢.D.U) 0) ∧
  -- the quadratic forms of the potentials at the background and at the pairs of (vi) are those of the action: they do not depend on the
  -- old terms, at the pairs of (vi) for terms on the same classes
  (∀ 𝒞 𝒞' : StepCouplings ρ 𝒢 α₀ α₁ E₀, 𝒞'.g = 𝒞.g → (∀ Y, (Vb 𝒢 𝒞' Y).Qf = (Vb 𝒢 𝒞 Y).Qf) ∧
    ((∀ j, (𝒞'.T j).dom = (𝒞.T j).dom) → ∀ Y r, (Vl 𝒢 𝒞' Y r).Qf = (Vl 𝒢 𝒞 Y r).Qf)) ∧
  -- the linearity in the old terms and their coefficients at the representatives of (ii) (used in `thm:collected-step`): a linear
  -- relation with the sum `0` of its coefficients between terms on the same classes holds for the potentials
  (∀ {ι : Type} [Fintype ι] (c : ι → ℂ) (𝒞 : ι → StepCouplings ρ 𝒢 α₀ α₁ E₀), ∑ i, c i = 0 → (∀ i i', (𝒞 i).g = (𝒞 i').g) →
    (∀ i i' j, ((𝒞 i).T j).dom = ((𝒞 i').T j).dom) →
    (∀ j, 1 ≤ j → j ≤ n → ∀ X, ∀ q, ∀ z ∈ 𝒢.S.TL j ∩ X, ∑ i, c i * ((𝒞 i).T j).E X q z = 0) →
    (∀ j, 1 ≤ j → j ≤ n → ∑ i, c i * ((𝒞 i).β j : ℂ) = 0) →
    (∀ i i' Y r, (Vp 𝒢 (𝒞 i) Y r).Qf = (Vp 𝒢 (𝒞 i') Y r).Qf) ∧
    ∀ (Br : ℝ) (hBr : 1 ≤ Br), Br ≤ 𝒢.Q.Br → ∀ α₀' α₁', LocRadii R₀.L ((R₀.L : ℝ) ^ mM) Br α₀ α₁ csp C₁₈ α₀' α₁' →
      ∀ Z, 𝒢.ZCond Z → ∀ Y, 𝒢.YIn Y Z → ∀ q' U A' K ψ p, 𝒢.StepRep Br hBr Z α₀' α₁' q' U A' K ψ p →
        (∀ i, PairArgs 𝒢.OD (𝒞 i).T Y q' U) → ∀ A, (∀ i, 𝒢.IsField (𝒞 i).g εf A) →
          ∑ i, c i * (Vp 𝒢 (𝒞 i) Y (restrictPairTo 𝒢.S Z Y q')).V A = 0 ∧
          ∑ i, c i * (Vp 𝒢 (𝒞 i) Y (restrictPairTo 𝒢.S Z Y q')).V'' A = 0) ∧
  -- (vi), the potentials are functions of the pair: they do not depend on the background of the setting
  ∀ (D : StepData hG 𝒢.S aV0 aV1 B₃ εBF 𝒢.W) (hD : B₃ * D.ε₁ ≤ cloc) (𝒞 : StepCouplings ρ 𝒢 α₀ α₁ E₀) Y r A,
    (Vl (𝒢.withBg D hD) (𝒞.withBg D hD) Y r).V A = (Vl 𝒢 𝒞 Y r).V A

/-- **The statement of `prop:localised-action`.** For any reference numbers `ρ` satisfying `Cover.PolarisationProperty` and the bounds below,
the numbers are chosen in the order of the core: those which depend on `L`, `G`, `ρ`, and `β_d`, with `a₆`, `C₂₀`, `δ₆` of the conditions `𝗆 ≤ a₆` and `C₂₀e^{−½δ₆M} ≤ 𝗆` (which need not be those of
`IsRefCoefficient`, the numbers `ρ`); the numbers `ν` of `def:block-size` and `def:layer-condition` with small rates and large `R_W`, `M_w`, and the
numbers `δ₁`, `c_rl`, `c'_loc`, `c''_loc`, which depend on `R_W` and `M_w` too (in the core these two are fixed numbers which
depend on `L` and `G`); `q`; then `κ`, `𝗆`, and `C₁₀`; then `M ≥ M(κ, 𝗆)`, the numbers `c'_Γ` and `γ`, and `ε^f(κ, M, 𝗆)`. One system of functions
has the properties for every threshold `ε^f` up to this number (a step uses it for the cut-offs of the inner integral and, with a larger threshold, at the sum of the inner and the outer
field). The functions `Vb`, `Vp`,
`Vl` are those of the background, of the pairs of (ii), and of the pairs of (vi). `C_ot` is any number: the core's
condition `C_otc_loc ≤ 𝗆` holds with it. For the constants of `thm:minimiser` the step data exist for all regular data
(`StepDataExist`), so that the settings of the statement exist, and the minimal configurations are represented by the field of the
fluctuation (`StepFieldsExist`). They can be chosen below any given number `ā`, with `B₃` above any given `C` (`OrbitBound`); so a density can use the same constants. -/
def LocalisedActionStatement (G : GaugeGroup N) (hG : G.LieInput) (R₀ : SeqDom) (P₀ : DerivedConstants hG R₀.L)
    (rM ā C : ℝ) : Prop :=
  ∀ ρ : RefNumbers, 0 < ρ.a₆ → 0 < ρ.C₂₀ → 0 < ρ.δ₆ → 0 < ρ.Ct → 1 ≤ ρ.Cs →
    Cover.PolarisationProperty G hG R₀ P₀ ρ.a₆ ρ.C₂₀ ρ.δ₆ ρ.Ct →
  ∀ βd : ℝ, 0 < βd → βd ≤ P₀.βb → ∀ Cot : ℝ, 0 < Cot →
  ∃ (a₆ C₂₀ δ₆ C₁₈ bnp aV0 aV1 B₃ εBF a₈ : ℝ) (RW₀ : ℕ), 0 < a₆ ∧ 0 < C₂₀ ∧ 0 < δ₆ ∧
    0 < C₁₈ ∧ 0 < bnp ∧ 1 ≤ B₃ ∧ 0 < aV1 ∧ 0 < εBF ∧ 0 < a₈ ∧
    OrbitBound ā C aV0 aV1 B₃ ∧ StepDataExist hG R₀.L aV0 aV1 B₃ εBF ∧ StepFieldsExist hG R₀ rM aV0 aV1 B₃ εBF ∧
  ∀ RW : ℕ, RW₀ ≤ RW → ∃ mw₀ : ℕ, ∀ mw : ℕ, mw₀ ≤ mw →
  ∃ δ₁ crl cΓ₀ cloc' cloc'' : ℝ, 0 < δ₁ ∧ 0 < crl ∧ 0 < cΓ₀ ∧ 0 < cloc' ∧ 0 < cloc'' ∧
  ∀ ν : SettingNumbers, ν.βd = βd → ν.block.L = R₀.L → ν.RW = RW → ν.mw = mw → ν.block.rates.δM ≤ δ₁ →
    P₀.ϱ ≤ ν.layer.ϱb →
  ∃ q : ℕ, ∀ κ : ℝ, kappaL ≤ κ → ∀ mm : ℝ, 0 < mm → mm ≤ a₆ →
  ∃ C₁₀ : ℝ, 0 < C₁₀ ∧ ∀ mM : ℕ, ν.block.Mloc C₂₀ δ₆ κ mm ≤ R₀.L ^ mM →
  ∀ cΓ γ : ℝ, 0 < cΓ → cΓ ≤ cΓ₀ → 0 < γ → γ ≤ crl * Real.exp (-128 * (2 ^ (10 : ℕ) * κ)) →
  ∀ cloc csp cly : ℝ, cloc = cloc' * min mm (min γ cΓ) / ((R₀.L : ℝ) ^ mM) ^ (2 : ℕ) →
    csp = cloc' * min γ cΓ / ((R₀.L : ℝ) ^ mM) ^ (2 : ℕ) →
    cly = cloc'' * min mm (min γ cΓ) / ((R₀.L : ℝ) ^ mM) ^ (2 : ℕ) →
  Cot * cloc ≤ mm ∧
  ∃ εf₀ : ℝ, 0 < εf₀ ∧
  ∀ (α₀ α₁ E₀ : ℝ), 0 < α₀ → 0 < α₁ → min α₀ α₁ = mm → C₁₈ * α₁ ≤ bnp → 1 ≤ E₀ → ∀ k n : ℕ,
  ∃ (Vb : ∀ (𝒢 : StepGeometry hG R₀ P₀ ν κ mm aV0 aV1 B₃ εBF cloc k n mM) (_ : StepCouplings ρ 𝒢 α₀ α₁ E₀),
        Set 𝒢.Tr → Potential 𝒢)
    (Vp : ∀ (𝒢 : StepGeometry hG R₀ P₀ ν κ mm aV0 aV1 B₃ εBF cloc k n mM) (_ : StepCouplings ρ 𝒢 α₀ α₁ E₀)
        (Y : Set 𝒢.Tr), PairOn (N := N) 𝒢.S Y → Potential 𝒢)
    (Vl : ∀ (𝒢 : StepGeometry hG R₀ P₀ ν κ mm aV0 aV1 B₃ εBF cloc k n mM) (_ : StepCouplings ρ 𝒢 α₀ α₁ E₀)
        (Y : Set 𝒢.Tr), PairOn (N := N) 𝒢.S Y → Potential 𝒢),
    ∀ εf : ℝ, 0 < εf → εf ≤ εf₀ → LAClauses rM a₈ εf C₁₀ csp cly C₁₈ q Vb Vp Vl

end RetainedUnit
end CoreLean
