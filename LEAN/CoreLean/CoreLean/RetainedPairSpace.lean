module

public import CoreLean.RetainedDerivedMinimiser
public import CoreLean.RetainedMinimalOrbitStatement

@[expose] public section

/-!
# The space of pairs of a scale (`def:pair-space`)

`def:pair-space` of BALABAN_CORE.tex (`caba3218c234`, line 7406): the sets `𝔘^c_j(X; α₀, α₁, γ₀)` of pairs
`(𝐔, 𝐉)` on the bonds of a domain `X`, with the conditions (i)–(iv), and `𝔘^c_j(X; α₀, α₁) = 𝔘^c_j(X; α₀, α₁, α₀)`.

* `PairSetting`: the fixed data of Section 10. These are the exponent `β_d ∈ (0, 1)`, the number `B_r ≥ 1`, and the
  constants `DerivedConstants` of `def:derived-minimiser`. They also include `M_c = L^{m_c}` with its conditions
  (`LayerConditionData.IsLayerBlockSize`), and `κ₁ ≥ 1` with the block size `M = L^{m_M}` of the sequence `S`,
  which satisfies `def:block-size` (`BlockSizeData.IsBlockSize`). The numbers shared by these definitions are
  identified (`M₁`, `R₁`, `R₂`, `M_w`, `R_W`, `M_c`).
* `PairOn S X`: the pairs on the bonds of `X`, a gauge configuration and a `1`-form on the positive fine bonds with
  both ends in `X` (`supportBondSet`). The pairs are read through `supportedConfigValue` and `formValue`, the
  extensions by `id` and by `0`, which do not change any quantity formed on `X`.
* (i) `PairBox`, `BoxGauge`: a box `□` of `ℝ⁴` is a union of cubes of the preimage of `π_j` (a `CoverGridBox` of
  the cell width `Ma_j/a₀ = ML^j`). Its sides are at most `20LMa_j` and its image lies in `X`. On it there is a
  gauge transformation `v` (values in `G`) with `U^v = e^{ia₀A}` on the bonds of `□`, and
  `a_j‖A‖_∞, a_j²‖∇_{id}A‖_∞ ≤ (s_□/a_j)B_rα₀` (`eq:pair-space-real`). Here `s_□` is the longest side, and the
  component `(∇A)_{μν}(x)` is formed where its cell lies in `□`.
* `DerivedBounds`: the condition (iv) for a real part `U` and a configuration `𝐔` of the torus. It uses
  `derivedMinimiser` (`def:derived-minimiser`) of order `m` on every union `Z ⊂ X` of cubes of `π_{m-1}`, and the
  bounds `eq:pair-space-derived` on the plaquettes and bonds of `Z^{∼-2}` (operation `∼` of `π_{m-1}`).
  `DerivedBounds.mono`: it weakens as `α₀` grows; `DerivedBounds.anti_congr`: it passes to the subsets `Y ⊆ X` and
  reads the configurations on the bonds of `Y` only.
* `PairSpaceRep`: the conditions (i)–(iv) for a representative `𝐔 = e^{ia₀A'}U` with the real part `U`. The second
  entry takes values in `𝔤^c`, as a point of `(G^c)^𝖻 × (𝔤^c)^𝖻`. Condition (iv) is `DerivedBounds`.
* **`pairSpace`** `= 𝔘^c_j(X; α₀, α₁, γ₀)`, **`pairSpace₂`** `= 𝔘^c_j(X; α₀, α₁)`.

The definition is stated for every `X` and `j`; the manuscript's sets are those with `X ∈ 𝐃_j` (`IsLocDomain`)
and `j ∈ [k]`. In (iv) the orders `m ≤ min{j, k}` are used, which for `j ≤ k` are the orders `1 ≤ m ≤ j`.
-/

open Set

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceOperators LatticePaths PairConcrete RetainedVariational
  RetainedGauge
open scoped Matrix.Norms.L2Operator

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => Matˣ

/-! ### The setting -/

/-- The fixed data of Section 10 entering the pair spaces. -/
structure PairSetting (hG : G.LieInput) (S : SeqDom) where
  βd : ℝ
  βd_pos : 0 < βd
  βd_lt_one : βd < 1
  Br : ℝ
  one_le_Br : 1 ≤ Br
  P : DerivedConstants hG S.L
  mc : ℕ
  mc_le : mc ≤ S.mT
  m₁_le : P.m₁ ≤ mc
  layer : LayerConditionData
  layer_M₁ : layer.M₁ = (S.L : ℝ) ^ P.m₁
  layer_R₂ : layer.R₂ = P.R₂
  layer_R₁ : layer.R₁ = P.R₁
  isMc : layer.IsLayerBlockSize S.L mc
  /-- `δ₂` of `δ_⋆` in `eq:layer-condition` is the rate of decay of `thm:background-field` (`def:minimal-sequence`),
  the rate `δ` of the constants `P`. -/
  layer_δ₂ : layer.δ₂ = P.δ
  block : BlockSizeData
  κ₁ : ℝ
  one_le_κ₁ : 1 ≤ κ₁
  block_L : block.L = S.L
  block_Mc : block.Mc = (S.L : ℝ) ^ mc
  block_R₁ : block.R₁ = P.R₁
  block_Mw : block.Mw = layer.Mw
  block_RW : block.RW = layer.RW
  isBlock : block.IsBlockSize κ₁ (S.L ^ S.mM)

variable (S : SeqDom)
local notation "Torus" => Tor (ellT S.L S.mT)
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Cfg" => Config N (SequenceAverages.N0 S)

/-! ### Pairs on the bonds of a set -/

/-- The positive fine bonds of `X` (both ends in `X`). -/
abbrev XBonds (X : Set Torus) := supportBondSet S (fineSet S X)

/-- The pairs `(𝐔, 𝐉)` on the bonds of `X`. -/
abbrev PairOn (X : Set Torus) := SupportedConfig S (fineSet S X) N × (XBonds S X → Mat)

/-- A `1`-form on the bonds of `X`, extended by `0` to the torus. -/
def formValue (X : Set Torus) (J : XBonds S X → Mat) : Form1 N (SequenceAverages.N0 S) := by
  classical
  exact fun i x => if h : (i, x) ∈ supportBondSet S (fineSet S X) then J ⟨(i, x), h⟩ else 0

/-- The restriction of a `1`-form to the bonds of `X`. -/
def restrictForm (X : Set Torus) (J : Form1 N (SequenceAverages.N0 S)) : XBonds S X → Mat :=
  fun b => J b.val.1 b.val.2

/-- The restriction `(U|_X, J|_X)` of a configuration and a `1`-form of the torus. -/
def restrictPair (X : Set Torus) (U : Cfg) (J : Form1 N (SequenceAverages.N0 S)) : PairOn (N := N) S X :=
  (restrictSupport S (fineSet S X) U, restrictForm S X J)

/-- The configuration of a pair, read on the torus. -/
abbrev pairConfig {X : Set Torus} (q : PairOn (N := N) S X) : Cfg := supportedConfigValue S (fineSet S X) q.1

/-! ### The boxes of the condition (i) -/

/-- The cell width `Ma_j/a₀ = L^{m_M}L^j` of the grid `π_j` in fine units. -/
def boxWidth (j : ℕ) : ℕ := S.L ^ S.mM * S.L ^ j

/-- The longest side `s_□` of a box of cubes of `π_j`. -/
def boxSide (j : ℕ) (B : CoverGridBox) : ℝ := ((Finset.univ.sup B.cells : ℕ) : ℝ) * gridSide S (S.L ^ S.mM) j

/-- A box of the condition (i): a union of cubes of the preimage of `π_j` with sides of at most `20LMa_j`, whose
image under the covering map lies in `X`. -/
def PairBox (X : Set Torus) (j : ℕ) (B : CoverGridBox) : Prop :=
  (∀ μ, B.cells μ ≤ 20 * S.L) ∧
    ∀ z ∈ minimalOrbitCoverBox (a0 S) B (boxWidth S j) 0, minimalOrbitCoverProjection S z ∈ X

/-- The gauge of the condition (i) on a box: a gauge transformation `v` with values in `G` on the fine sites of the
box and a `1`-form `A` with `U^v = e^{ia₀A}` on the bonds of the box, `a_j‖A‖_∞ ≤ K` on these bonds, and
`a_j²‖∇_{id}A‖_∞ ≤ K` at the components whose cells lie in the box. -/
def BoxGauge (U : Cfg) (j : ℕ) (B : CoverGridBox) (K : ℝ) : Prop :=
  ∃ (v : CoverSite → GLN) (A : Fin 4 → CoverSite → Mat),
    (∀ x ∈ B.fineSites (boxWidth S j) 0, v x ∈ G.carrier) ∧
    (∀ μ x, x ∈ B.fineSites (boxWidth S j) 0 → x + coverUnit μ ∈ B.fineSites (boxWidth S j) 0 →
      v x * U μ (reduceCover (SequenceAverages.N0 S) x) * (v (x + coverUnit μ))⁻¹ =
        expU (Complex.I • ((a0 S : ℂ) • A μ x))) ∧
    (∀ μ x, x ∈ B.fineSites (boxWidth S j) 0 → x + coverUnit μ ∈ B.fineSites (boxWidth S j) 0 →
      sp S.L S.k j * ‖A μ x‖ ≤ K) ∧
    (∀ μ ν x, x ∈ B.fineSites (boxWidth S j) 0 → x + coverUnit μ ∈ B.fineSites (boxWidth S j) 0 →
      x + coverUnit ν ∈ B.fineSites (boxWidth S j) 0 →
      x + coverUnit μ + coverUnit ν ∈ B.fineSites (boxWidth S j) 0 →
      sp S.L S.k j ^ 2 * ‖((a0 S : ℂ))⁻¹ • (A ν (x + coverUnit μ) - A ν x)‖ ≤ K)

/-! ### The condition on the derived configurations -/

variable {hG : G.LieInput} in
/-- **The condition (iv) of `def:pair-space`** for a real part `U` and a configuration `𝐔 = V` of the torus, at the
scale `j`, on `X`, with the constant `α₀`: for `1 ≤ m ≤ j` (and `m ≤ k`) and every union `Z ⊂ X` of cubes of
`π_{m-1}`, the derived configurations `U_{m,Z}(𝐔; U)` and `U_{m,Z}(U; U)` of `def:derived-minimiser` (the order
`m` of the minimal sequences of `Z`, with the constants `P` and `M_c = L^{mc}`) are defined
(`DerivedHypotheses`), and each of them, `W`, satisfies `eq:pair-space-derived`:
`|W(∂p) - id| ≤ (a_m/a_j) α₀ (a₀/a_m)²` for the plaquettes `p` and `a_m³ ‖J(W)(b)‖ ≤ (a_m/a_j) α₀` for the bonds
`b` of `Z^{∼-2}`, the operation `∼` being that of `π_{m-1}`.  `U` and `V` are read on the bonds of the sets `Z`
only (`DerivedBounds.anti_congr`). -/
def DerivedBounds (P : DerivedConstants hG S.L) (mc : ℕ) (hmc : mc ≤ S.mT) (hm : P.m₁ ≤ mc) (j : ℕ)
    (X : Set Torus) (α₀ : ℝ) (U V : Cfg) : Prop :=
  ∀ m (_ : 1 ≤ m) (_ : m ≤ j) (hmk : m ≤ S.k) (Z : Set Torus), Z ⊆ X →
    IsCubeUnion S (gridSide S (S.L ^ S.mM) (m - 1)) Z →
    DerivedHypotheses S hG P mc m hmk hmc hm Z U V ∧ DerivedHypotheses S hG P mc m hmk hmc hm Z U U ∧
    ∀ W : Cfg, (W = derivedMinimiser S hG P mc m hmk hmc hm Z U V ∨
        W = derivedMinimiser S hG P mc m hmk hmc hm Z U U) →
      (∀ μ ν x, μ ≠ ν → PlaqIn (fineSet S (tildeNeg S (gridSide S (S.L ^ S.mM) (m - 1)) 2 Z)) μ ν x →
        hs ((plaq W μ ν x : Mat) - 1) ≤ sp S.L S.k m / sp S.L S.k j * α₀ * (a0 S / sp S.L S.k m) ^ 2) ∧
      (∀ μ x, x ∈ bondsOf (fineSet S (tildeNeg S (gridSide S (S.L ^ S.mM) (m - 1)) 2 Z)) μ →
        sp S.L S.k m ^ 3 * ‖current (aC S) hG W μ x‖ ≤ sp S.L S.k m / sp S.L S.k j * α₀)

namespace DerivedBounds

variable {S} {hG : G.LieInput} {P : DerivedConstants hG S.L} {mc : ℕ} {hmc : mc ≤ S.mT} {hm : P.m₁ ≤ mc}
  {j : ℕ} {X Y : Set (Tor (ellT S.L S.mT))} {α₀ α₀' : ℝ} {U U' V V' : Config N (SequenceAverages.N0 S)}

/-- The condition (iv) weakens as `α₀` grows. -/
theorem mono (h : DerivedBounds S P mc hmc hm j X α₀ U V) (hα : α₀ ≤ α₀') :
    DerivedBounds S P mc hmc hm j X α₀' U V := by
  have hsp : ∀ i, 0 ≤ sp S.L S.k i := fun i ↦ (Lattices.sp_pos (k := S.k) S.Lpos i).le
  intro m hm1 hmj hmk Z hZ hZc
  obtain ⟨h₁, h₂, h₃⟩ := h m hm1 hmj hmk Z hZ hZc
  refine ⟨h₁, h₂, fun W hW ↦ ⟨fun μ ν x hμν hx ↦ ?_, fun μ x hx ↦ ?_⟩⟩
  · refine ((h₃ W hW).1 μ ν x hμν hx).trans ?_
    gcongr
    exact div_nonneg (hsp m) (hsp j)
  · refine ((h₃ W hW).2 μ x hx).trans ?_
    gcongr
    exact div_nonneg (hsp m) (hsp j)

/-- **The condition (iv) passes to the subsets and reads the configurations on their bonds only**: the
derived configurations on a union `Z ⊂ Y` of cubes read `U` and `V` on the bonds of `Z`, which are bonds of `Y`
(`derivedMinimiser_congr`). -/
theorem anti_congr (hYX : Y ⊆ X) (hU : ∀ μ x, x ∈ bondsOf (fineSet S Y) μ → U μ x = U' μ x)
    (hV : ∀ μ x, x ∈ bondsOf (fineSet S Y) μ → V μ x = V' μ x)
    (h : DerivedBounds S P mc hmc hm j X α₀ U V) : DerivedBounds S P mc hmc hm j Y α₀ U' V' := by
  intro m hm1 hmj hmk Z hZ hZc
  obtain ⟨h₁, h₂, h₃⟩ := h m hm1 hmj hmk Z (hZ.trans hYX) hZc
  set T := derivedReblock S hG P mc m hmk hmc hm Z
  have hZY : SeqDom.ef T ⁻¹' Z ⊆ fineSet S Y := fun _ hx ↦ hZ hx
  have eU := restrictSupport_congr_of_subset hZY hU
  have eV := restrictSupport_congr_of_subset hZY hV
  refine ⟨?_, ?_, fun W hW' ↦ h₃ W ?_⟩
  · unfold DerivedHypotheses at h₁ ⊢
    rwa [← eU, ← eV]
  · unfold DerivedHypotheses at h₂ ⊢
    rwa [← eU]
  · rcases hW' with rfl | rfl
    · exact Or.inl (derivedMinimiser_congr S hG P mc m hmk hmc hm Z eU eV).symm
    · exact Or.inr (derivedMinimiser_congr S hG P mc m hmk hmc hm Z eU eU).symm

end DerivedBounds

/-! ### The conditions of `def:pair-space` -/

variable {S} {hG : G.LieInput}

/-- **The conditions (i)–(iv) of `def:pair-space`** for a pair `q = (𝐔, 𝐉)` on the bonds of `X` with the
representative `𝐔 = e^{ia₀A'}U`: `U` is its real part. -/
structure PairSpaceRep (Q : PairSetting hG S) (j : ℕ) (X : Set Torus) (α₀ α₁ γ₀ : ℝ) (q : PairOn (N := N) S X)
    (U : SupportedConfig S (fineSet S X) N) (A' : XBonds S X → Mat) : Prop where
  /-- The second entry takes values in `𝔤^c`. -/
  second_mem : ∀ b, q.2 b ∈ G.lieC
  /-- `𝐔 = e^{ia₀A'}U` on the bonds of `X`. -/
  rep : ∀ b, q.1 b = expU ((Complex.I * aC S) • A' b) * U b
  /-- (i) `U` is a gauge field. -/
  real_mem : ∀ b, U b ∈ G.carrier
  /-- (i) `|U(∂p) - id| ≤ α₀(a₀/a_j)²` for the plaquettes of `X`. -/
  real_plaq : ∀ μ ν x, μ ≠ ν → PlaqIn (fineSet S X) μ ν x →
    hs ((plaq (supportedConfigValue S (fineSet S X) U) μ ν x : Mat) - 1) ≤ α₀ * (a0 S / sp S.L S.k j) ^ 2
  /-- (i) The gauges `eq:pair-space-real` on the boxes. -/
  real_boxes : ∀ B : CoverGridBox, PairBox S X j B →
    BoxGauge (G := G) S (supportedConfigValue S (fineSet S X) U) j B (boxSide S j B / sp S.L S.k j * Q.Br * α₀)
  /-- (ii) `A'` takes values in `𝔤^c`. -/
  form_mem : ∀ b, A' b ∈ G.lieC
  /-- (ii) `a_j‖A'‖_∞ ≤ α₁` on `X`. -/
  form_sup : sp S.L S.k j * sup1On S X (formValue S X A') ≤ α₁
  /-- (ii) `a_j²‖∇_UA'‖_∞ ≤ α₁` on `X`. -/
  form_grad : sp S.L S.k j ^ 2 * supGradOn S X (supportedConfigValue S (fineSet S X) U) (formValue S X A') ≤ α₁
  /-- (iii) `|𝐔(∂p) - id| ≤ α₀(a₀/a_j)²` for the plaquettes of `X`. -/
  plaq_bound : ∀ μ ν x, μ ≠ ν → PlaqIn (fineSet S X) μ ν x →
    hs ((plaq (pairConfig S q) μ ν x : Mat) - 1) ≤ α₀ * (a0 S / sp S.L S.k j) ^ 2
  /-- (iii) `𝐉` is of the size `γ₀` at scale `j` on `X` with respect to `U`. -/
  second_size : IsOfSize S hG Q.βd X (supportedConfigValue S (fineSet S X) U) j γ₀ (formValue S X q.2)
  /-- (iv) The derived configurations of the orders `m ≤ j` on the unions `Z ⊂ X` of cubes of `π_{m-1}` are
  defined, and both satisfy `eq:pair-space-derived` on `Z^{∼-2}` (`DerivedBounds`). -/
  derived : DerivedBounds S Q.P Q.mc Q.mc_le Q.m₁_le j X α₀ (supportedConfigValue S (fineSet S X) U)
    (pairConfig S q)

/-- **`𝔘^c_j(X; α₀, α₁, γ₀)`** (`def:pair-space`): the pairs on the bonds of `X` with a representative satisfying
the conditions (i)–(iv). -/
def pairSpace (Q : PairSetting hG S) (j : ℕ) (X : Set Torus) (α₀ α₁ γ₀ : ℝ) : Set (PairOn (N := N) S X) :=
  {q | ∃ U A', PairSpaceRep Q j X α₀ α₁ γ₀ q U A'}

/-- **`𝔘^c_j(X; α₀, α₁) = 𝔘^c_j(X; α₀, α₁, α₀)`**. -/
def pairSpace₂ (Q : PairSetting hG S) (j : ℕ) (X : Set Torus) (α₀ α₁ : ℝ) : Set (PairOn (N := N) S X) :=
  pairSpace Q j X α₀ α₁ α₀

end RetainedSmallField
end CoreLean
