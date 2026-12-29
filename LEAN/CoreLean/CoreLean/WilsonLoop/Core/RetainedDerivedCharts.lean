module

public import CoreLean.RetainedPairSpace
public import CoreLean.WilsonLoop.Core.RetainedSupportTrivial
public import CoreLean.WilsonLoop.Core.RetainedTildeNeg

/-!
# The derived configurations are defined — charts, and the trivial configuration

Upstream's derived configuration `CoreLean.RetainedSmallField.derivedMinimiser`
(`CoreLean/RetainedDerivedMinimiser.lean`, Core `def:derived-minimiser`) is the configuration
`U(B)` of a chart of `lem:support-moved-minimiser` (`CoreLean.RetainedSmallField.DerivedChart`)
picked by choice, and the trivial configuration when there is no chart.  Upstream's condition (iv)
of `def:pair-space` (`CoreLean.RetainedSmallField.DerivedBounds`) asks the hypotheses of
`def:derived-minimiser` (`DerivedHypotheses`), not a chart; where no chart is known to exist its
bounds are bounds on the trivial configuration.  This file adds the literal reading of "the derived
configuration is defined", the existence of a chart, together with the conditions of the setting
which upstream's uniform theorem uses and the two statements on the trivial configuration which
the spaces of pairs need.  Everything is stated in upstream's namespace and terms, and can be
offered upstream.

## Main definitions

* `CoreLean.RetainedSmallField.HasDerivedChart`: the derived configuration `U_{n,X}(V; U)` is
  defined: the restrictions of `U` and `V` to the bonds of `X` have a chart.
* `CoreLean.RetainedSmallField.DerivedCharts`: for `1 ≤ m ≤ j` and every union `Z ⊆ X` of cubes of
  `π_{m-1}`, the derived configurations `U_{m,Z}(𝐔; U)` and `U_{m,Z}(U; U)` have charts.

## Main statements

* `CoreLean.RetainedSmallField.HasDerivedChart.derivedHypotheses`,
  `HasDerivedChart.exists_derivedMinimiser_eq`: a chart gives the hypotheses of
  `def:derived-minimiser`, and the derived configuration is the configuration of a chart.
* `CoreLean.RetainedSmallField.DerivedCharts.anti_congr`: the charts on the unions of cubes in
  `Y ⊆ X` read the configurations on the bonds of `Y` only.
* `CoreLean.RetainedSmallField.PairSetting.L_mul_R₂_mul_le`, `PairSetting.ϱb_le`,
  `PairSetting.mc_add_two_le`, `PairSetting.ten_mul_lt_of_five_le`: the conditions on `M_c` and
  `M` of `def:minimal-sequence` and `def:block-size` which upstream's uniform theorem uses;
  `PairSetting.two_mul_mul_pow_mc_le`: the side condition `2(27 + L) M_c ≤ M` of upstream's
  `space_stability_ii`.
* `CoreLean.RetainedSmallField.isCubeUnion_gridSide_succ`: a union of cubes of `π^{L^a}_{m-1}` is a
  union of cubes of `π^{L^b}_m` for `b < a`.
* `CoreLean.RetainedSmallField.derivedDeviation_self`,
  `DerivedChart.config_eq_of_derivedDeviation_eq_zero`: for `𝐔 = U` the deviation vanishes, and a
  chart at the deviation `0` gives its base `U₀`.
* `CoreLean.RetainedSmallField.HasDerivedChart.of_minimal`: a minimal configuration of the data
  of `U` in the axial gauge is the base of a chart, under the hypotheses of `def:derived-minimiser`;
  `HasDerivedChart.of_derivedHypotheses`, `DerivedCharts.of_derivedBounds`: the charts pass from
  `𝐔 = V'` to every `𝐔 = V` with these hypotheses, at the same base.
* `CoreLean.RetainedSmallField.hasDerivedChart_one`: the derived configuration of the trivial
  configuration on a union of cubes of `π^{M_c}_n` has a chart.
* `CoreLean.RetainedSmallField.plaq_derivedMinimiser_one`: it has trivial plaquettes on its support.
* `CoreLean.RetainedSmallField.derivedCharts_one`: under the conditions of
  `def:minimal-sequence` and `def:block-size` which upstream's uniform theorem uses, the derived
  configurations of the trivial configuration have charts.
* `CoreLean.RetainedSmallField.derivedBounds_one`: the trivial configuration satisfies upstream's
  condition (iv) for `α₀ ≥ 0` (Core, `lem:critical-membership` at `U = 1`).

## Implementation notes

That the chart picked by `derivedMinimiser` does not matter is not proved.  Two charts at one
base `U₀` give the same configuration; independence of the base `U₀` (for the fixed data `V₀`) is
the uniqueness of the minimal configuration in the axial gauge (Core, `def:derived-minimiser`,
from `thm:minimiser`(ii) and `thm:support`).  Independence of the real part `U` among the
configurations with the same data is `lem:derived-real-part`.

## References

* Core, `def:derived-minimiser`, `lem:support-moved-minimiser`, `def:pair-space`(iv),
  `lem:critical-membership`, `def:minimal-sequence`, `eq:layer-condition`, `def:block-size`,
  `thm:minimiser`.
-/

@[expose] public section

open Set

noncomputable section

namespace CoreLean

namespace RetainedSmallField

open Lattices RetainedVariational RetainedGauge SequenceOperators SequenceIndex SequenceAverages
  LatticePaths WilsonLoop
open scoped Matrix.Norms.L2Operator

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

/-! ### The conditions of the setting on `M_c` and `M` -/

namespace PairSetting

variable {hG : G.LieInput} {S : SeqDom} (Q : PairSetting hG S)

/-- **`L R₂ M₁ ≤ M_c`**, the first condition of `eq:layer-condition`. -/
theorem L_mul_R₂_mul_le : S.L * Q.P.R₂ * S.L ^ Q.P.m₁ ≤ S.L ^ Q.mc := by
  have h := Q.isMc.1.L_mul_R₂_mul_M₁_le
  rw [Q.layer_R₂, Q.layer_M₁] at h
  exact_mod_cast h

/-- **`ϱ_b ≤ 27 M_c`**, from the third condition of `eq:layer-condition-operators` (the lower
bound of `lem:base-setting`(ii) for the minimal sequences, of the separation `27`). -/
theorem ϱb_le : Q.layer.ϱb ≤ ((27 * S.L ^ Q.mc : ℕ) : ℝ) := by
  push_cast
  exact Q.isMc.1.ϱb_le

/-- **`L² M_c ≤ M`**, the second condition of `eq:block-size`, for the exponents. -/
theorem mc_add_two_le : Q.mc + 2 ≤ S.mM := by
  have h := (Q.block.blockSize_condition Q.isBlock).2.1
  rw [Q.block_L, Q.block_Mc] at h
  have h' : S.L ^ (Q.mc + 2) ≤ S.L ^ S.mM := by
    rw [pow_add, mul_comm]
    exact_mod_cast h
  exact (Nat.pow_le_pow_iff_right (by have := S.three_le_L; omega)).1 h'

/-- **The minimal sequences fit into the torus**: `10 M_c < L^{m_𝕋}` for `L ≥ 5`, since
`10 M_c < L² M_c ≤ M ≤ L^{m_𝕋}`.  The Core assumes `L ≥ 28` throughout (`def:block-size`). -/
theorem ten_mul_lt_of_five_le (hL : 5 ≤ S.L) : 10 * S.L ^ Q.mc < S.L ^ S.mT := by
  have h₀ := pow_pos S.Lpos Q.mc
  have h₂ : 25 ≤ S.L ^ 2 := by nlinarith
  calc 10 * S.L ^ Q.mc < S.L ^ 2 * S.L ^ Q.mc := by nlinarith
    _ = S.L ^ (Q.mc + 2) := by ring
    _ ≤ S.L ^ S.mT :=
      Nat.pow_le_pow_right S.Lpos (by have := Q.mc_add_two_le; have := S.mM_le; omega)

/-- **Upstream's side condition `2(27 + L) M_c ≤ M`** of `space_stability_ii`, for `L ≥ 9`, from
`L² M_c ≤ M` (`def:block-size`, `mc_add_two_le`): `2(27 + L) ≤ L²`. -/
theorem two_mul_mul_pow_mc_le (hL : 9 ≤ S.L) : 2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM := by
  have h₂ : 2 * (27 + S.L) ≤ S.L ^ 2 := by nlinarith
  calc 2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ 2 * S.L ^ Q.mc := Nat.mul_le_mul_right _ h₂
    _ = S.L ^ (Q.mc + 2) := by ring
    _ ≤ S.L ^ S.mM := Nat.pow_le_pow_right S.Lpos Q.mc_add_two_le

end PairSetting

/-! ### The grids of the minimal sequences -/

/-- **A union of cubes of `π^{L^a}_{m-1}` is a union of cubes of `π^{L^b}_m` for `b < a`**: the
side `L^a a_{m-1}` is the odd multiple `L^{a-1-b}` of the side `L^b a_m`.  For `a = m_M`,
`b = m_c` (`L M_c ≤ M`, `def:block-size`) the unions of cubes of `π_{m-1}` are unions of cubes of
the grid `π^{M_c}_m` of the minimal sequences. -/
theorem isCubeUnion_gridSide_succ (S : SeqDom) {a b m : ℕ} (hab : b + 1 ≤ a) (hm : 1 ≤ m)
    (h : b + m ≤ S.mT + S.k) {Z : Set (Tor (ellT S.L S.mT))}
    (hZ : IsCubeUnion S (gridSide S (S.L ^ a) (m - 1)) Z) :
    IsCubeUnion S (gridSide S (S.L ^ b) m) Z := by
  obtain ⟨H, hH⟩ := (S.L_odd.pow : Odd (S.L ^ (a - 1 - b)))
  refine isCubeUnion_refine S (gridSide_pos S b m)
    (Nat.mul_pos (by norm_num) (pow_pos S.Lpos _) : 0 < 2 * S.L ^ (S.mT + S.k - (b + m)))
    (ellT_eq_gridSide S h) (H := H) ?_ hZ
  have e : (2 * H + 1 : ℕ) = S.L ^ (a - 1 - b) := by omega
  rw [e]
  unfold gridSide sp
  push_cast
  have h₁ : a = (a - 1 - b) + b + 1 := by omega
  have h₂ : m = (m - 1) + 1 := by omega
  conv_lhs => rw [h₁]
  conv_rhs => rw [h₂]
  simp only [pow_add, pow_one]
  ring

/-! ### The charts of the derived configurations -/

variable {hG : G.LieInput} in
/-- **The derived configuration is defined** (Core, `def:derived-minimiser`): the restrictions of
the real part `U` and of `𝐔 = V` to the bonds of `X` have a chart of `lem:support-moved-minimiser`
(`DerivedChart`) for the order `n`, so that `derivedMinimiser` is the configuration `U(B)` of the
definition (`HasDerivedChart.exists_derivedMinimiser_eq`). -/
def HasDerivedChart (S : SeqDom) (P : DerivedConstants hG S.L) (mc n : ℕ) (hn : n ≤ S.k)
    (hmc : mc ≤ S.mT) (hm : P.m₁ ≤ mc) (X : Set (Tor (ellT S.L S.mT)))
    (U V : Config N (SequenceAverages.N0 S)) : Prop :=
  Nonempty (DerivedChart S hG P mc n hn hmc hm X
    (restrictSupport (derivedReblock S hG P mc n hn hmc hm X)
      (SeqDom.ef (derivedReblock S hG P mc n hn hmc hm X) ⁻¹' X) U)
    (restrictSupport (derivedReblock S hG P mc n hn hmc hm X)
      (SeqDom.ef (derivedReblock S hG P mc n hn hmc hm X) ⁻¹' X) V))

namespace HasDerivedChart

variable {S : SeqDom} {hG : G.LieInput} {P : DerivedConstants hG S.L} {mc n : ℕ}
  {hn : n ≤ S.k} {hmc : mc ≤ S.mT} {hm : P.m₁ ≤ mc} {X : Set (Tor (ellT S.L S.mT))}
  {U U' V V' : Config N (SequenceAverages.N0 S)}

/-- A chart gives the hypotheses of `def:derived-minimiser`. -/
theorem derivedHypotheses (h : HasDerivedChart S P mc n hn hmc hm X U V) :
    DerivedHypotheses S hG P mc n hn hmc hm X U V :=
  let ⟨d⟩ := h
  d.hypotheses

/-- **The derived configuration is the configuration of a chart**, when there is one. -/
theorem exists_derivedMinimiser_eq (h : HasDerivedChart S P mc n hn hmc hm X U V) :
    ∃ d : DerivedChart S hG P mc n hn hmc hm X
        (restrictSupport (derivedReblock S hG P mc n hn hmc hm X)
          (SeqDom.ef (derivedReblock S hG P mc n hn hmc hm X) ⁻¹' X) U)
        (restrictSupport (derivedReblock S hG P mc n hn hmc hm X)
          (SeqDom.ef (derivedReblock S hG P mc n hn hmc hm X) ⁻¹' X) V),
      derivedMinimiser S hG P mc n hn hmc hm X U V = d.config :=
  let ⟨d⟩ := h
  derivedMinimiserOn_of_chart S hG P mc n hn hmc hm X d

/-- The existence of a chart reads `U` and `V` on the bonds of `X` only. -/
theorem congr
    (hU : restrictSupport (derivedReblock S hG P mc n hn hmc hm X)
      (SeqDom.ef (derivedReblock S hG P mc n hn hmc hm X) ⁻¹' X) U =
      restrictSupport (derivedReblock S hG P mc n hn hmc hm X)
        (SeqDom.ef (derivedReblock S hG P mc n hn hmc hm X) ⁻¹' X) U')
    (hV : restrictSupport (derivedReblock S hG P mc n hn hmc hm X)
      (SeqDom.ef (derivedReblock S hG P mc n hn hmc hm X) ⁻¹' X) V =
      restrictSupport (derivedReblock S hG P mc n hn hmc hm X)
        (SeqDom.ef (derivedReblock S hG P mc n hn hmc hm X) ⁻¹' X) V')
    (h : HasDerivedChart S P mc n hn hmc hm X U V) :
    HasDerivedChart S P mc n hn hmc hm X U' V' := by
  rwa [HasDerivedChart, ← hU, ← hV]

end HasDerivedChart

variable {hG : G.LieInput} in
/-- **The derived configurations are defined** (Core, `def:pair-space`(iv), "the configurations
`U_{m,Z}(𝐔; U)` and `U_{m,Z}(U; U)` of `def:derived-minimiser` are defined"): for `1 ≤ m ≤ j`
(`m ≤ k`) and every union `Z ⊆ X` of cubes of `π_{m-1}`, both derived configurations, of the real
part `U` and of `𝐔 = V`, have a chart (`HasDerivedChart`). -/
def DerivedCharts (S : SeqDom) (P : DerivedConstants hG S.L) (mc : ℕ) (hmc : mc ≤ S.mT)
    (hm : P.m₁ ≤ mc) (j : ℕ) (X : Set (Tor (ellT S.L S.mT)))
    (U V : Config N (SequenceAverages.N0 S)) : Prop :=
  ∀ m (_ : 1 ≤ m) (_ : m ≤ j) (hmk : m ≤ S.k) (Z : Set (Tor (ellT S.L S.mT))), Z ⊆ X →
    IsCubeUnion S (gridSide S (S.L ^ S.mM) (m - 1)) Z →
    HasDerivedChart S P mc m hmk hmc hm Z U V ∧ HasDerivedChart S P mc m hmk hmc hm Z U U

namespace DerivedCharts

variable {S : SeqDom} {hG : G.LieInput} {P : DerivedConstants hG S.L} {mc : ℕ}
  {hmc : mc ≤ S.mT} {hm : P.m₁ ≤ mc} {j : ℕ} {X Y : Set (Tor (ellT S.L S.mT))}
  {U U' V V' : Config N (SequenceAverages.N0 S)}

/-- **The charts pass to the subsets and read the configurations on their bonds only**: the
derived configurations on a union `Z ⊆ Y` of cubes read `U` and `V` on the bonds of `Z`, which are
bonds of `Y`. -/
theorem anti_congr (hYX : Y ⊆ X) (hU : ∀ μ x, x ∈ bondsOf (fineSet S Y) μ → U μ x = U' μ x)
    (hV : ∀ μ x, x ∈ bondsOf (fineSet S Y) μ → V μ x = V' μ x)
    (h : DerivedCharts S P mc hmc hm j X U V) : DerivedCharts S P mc hmc hm j Y U' V' := by
  intro m hm1 hmj hmk Z hZ hZc
  obtain ⟨h₁, h₂⟩ := h m hm1 hmj hmk Z (hZ.trans hYX) hZc
  set T := derivedReblock S hG P mc m hmk hmc hm Z
  have hZY : SeqDom.ef T ⁻¹' Z ⊆ fineSet S Y := fun _ hx ↦ hZ hx
  have eU := restrictSupport_congr_of_subset hZY hU
  have eV := restrictSupport_congr_of_subset hZY hV
  exact ⟨h₁.congr eU eV, h₂.congr eU eU⟩

end DerivedCharts

/-! ### The derived configuration of `𝐔 = U` -/

section Self

variable {S : SeqDom} {hG : G.LieInput} {P : DerivedConstants hG S.L} {mc n : ℕ}
  {hn : n ≤ S.k} {hmc : mc ≤ S.mT} {hm : P.m₁ ≤ mc} {X : Set (Tor (ellT S.L S.mT))}

/-- For `𝐔 = U` the matrix `M^i(𝐔)(c) V₀(c)^{-1}` is `id`. -/
@[simp]
theorem deviationMatrix_self (U : SupportedConfig (derivedReblock S hG P mc n hn hmc hm X)
    (SeqDom.ef (derivedReblock S hG P mc n hn hmc hm X) ⁻¹' X) N)
    (c : LBond (derivedReblock S hG P mc n hn hmc hm X)) :
    deviationMatrix S hG P mc n hn hmc hm X U U c = 1 := by
  simp [deviationMatrix, derivedData]

/-- **For `𝐔 = U` the deviation `B` of `eq:data-deviation` vanishes.** -/
@[simp]
theorem derivedDeviation_self (U : SupportedConfig (derivedReblock S hG P mc n hn hmc hm X)
    (SeqDom.ef (derivedReblock S hG P mc n hn hmc hm X) ⁻¹' X) N) :
    derivedDeviation S hG P mc n hn hmc hm X U U = 0 := by
  funext c
  simp [derivedDeviation, Logarithm.principalLog_one]

/-- For `𝐔 = U` the deviation is defined: the matrix `id` has the spectrum `{1}`. -/
theorem deviationDefined_self (U : SupportedConfig (derivedReblock S hG P mc n hn hmc hm X)
    (SeqDom.ef (derivedReblock S hG P mc n hn hmc hm X) ⁻¹' X) N) :
    DeviationDefined S hG P mc n hn hmc hm X U U := by
  intro c _
  rw [deviationMatrix_self, spectrum.one_eq]
  simp

/-- **At the deviation `B = 0` a chart gives its base**: `U(0) = U₀`, since `𝒜_0 = 0` and
`u_0 = 1` (`RetainedSupportMovedMinimiserAt`).  In particular this holds for `𝐔 = U`
(`derivedDeviation_self`). -/
theorem DerivedChart.config_eq_of_derivedDeviation_eq_zero
    {U V : SupportedConfig (derivedReblock S hG P mc n hn hmc hm X)
      (SeqDom.ef (derivedReblock S hG P mc n hn hmc hm X) ⁻¹' X) N}
    (d : DerivedChart S hG P mc n hn hmc hm X U V)
    (h : derivedDeviation S hG P mc n hn hmc hm X U V = 0) :
    d.config = supportedConfigValue (derivedReblock S hG P mc n hn hmc hm X)
      (SeqDom.ef (derivedReblock S hG P mc n hn hmc hm X) ⁻¹' X) d.U₀ := by
  obtain ⟨hA, hu, -⟩ := d.move
  beta_reduce at hu
  simp only [DerivedChart.config, supportMovedConfig, h]
  simp only [hu]
  simp only [hA, smul_zero, RelativeAverage.moveC_zero]
  funext μ x
  simp [Config.gauge]

end Self

/-! ### The trivial configuration -/

section One

variable {S : SeqDom} {hG : G.LieInput} {P : DerivedConstants hG S.L} {mc n : ℕ}
  {hn : n ≤ S.k} {hmc : mc ≤ S.mT} {hm : P.m₁ ≤ mc} {X : Set (Tor (ellT S.L S.mT))}

/-- The data `V₀` of the trivial configuration is trivial.

The statements below transport along this equation with `congrArg … |>.mpr`: their sets of sites
are written over the torus of `S` where the reblocked domain's torus is expected, which agree only
up to unfolding, so `rw`, `simp` and `▸` cannot abstract the motive. -/
@[simp]
theorem derivedData_one :
    derivedData S hG P mc n hn hmc hm X
      (restrictSupport (derivedReblock S hG P mc n hn hmc hm X)
        (SeqDom.ef (derivedReblock S hG P mc n hn hmc hm X) ⁻¹' X) 1) = 1 := by
  simp [derivedData]

/-- The data of the trivial configuration takes values in `G`. -/
theorem derivedData_one_mem (c : LBond (derivedReblock S hG P mc n hn hmc hm X)) :
    derivedData S hG P mc n hn hmc hm X
      (restrictSupport (derivedReblock S hG P mc n hn hmc hm X)
        (SeqDom.ef (derivedReblock S hG P mc n hn hmc hm X) ⁻¹' X) 1) c ∈ G.carrier :=
  (congrArg (fun V ↦ V c ∈ G.carrier) derivedData_one).mpr G.carrier.one_mem

/-- The data of the trivial configuration is regular with every `ε ≥ 0`. -/
theorem supportedRegularData_derivedData_one {ε : ℝ} (hε : 0 ≤ ε) :
    SupportedRegularData (derivedReblock S hG P mc n hn hmc hm X)
      (SeqDom.ef (derivedReblock S hG P mc n hn hmc hm X) ⁻¹' X)
      (derivedData S hG P mc n hn hmc hm X
        (restrictSupport (derivedReblock S hG P mc n hn hmc hm X)
          (SeqDom.ef (derivedReblock S hG P mc n hn hmc hm X) ⁻¹' X) 1)) ε :=
  (congrArg (fun V ↦ SupportedRegularData _ _ V ε) derivedData_one).mpr
    (supportedRegularData_one _ hε)

/-- The trivial configuration is a minimal configuration of its data, for every `ε ≥ 0`. -/
theorem supportedMinimalField_derivedData_one {ε : ℝ} (hε : 0 ≤ ε) :
    SupportedMinimalField (derivedReblock S hG P mc n hn hmc hm X) hG
      (SeqDom.ef (derivedReblock S hG P mc n hn hmc hm X) ⁻¹' X) ε
      (derivedData S hG P mc n hn hmc hm X
        (restrictSupport (derivedReblock S hG P mc n hn hmc hm X)
          (SeqDom.ef (derivedReblock S hG P mc n hn hmc hm X) ⁻¹' X) 1))
      (restrictSupport (derivedReblock S hG P mc n hn hmc hm X)
        (SeqDom.ef (derivedReblock S hG P mc n hn hmc hm X) ⁻¹' X) 1) :=
  (congrArg (fun V ↦ SupportedMinimalField _ hG _ ε V _) derivedData_one).mpr
    (supportedMinimalField_one hG _ hε)

/-- **The hypotheses of `def:derived-minimiser` hold for `U_{n,X}(1; 1)`**, with
`ε₁ = a^v_1'/C'_d`: the data is trivial, hence regular, and the deviation vanishes. -/
theorem derivedHypotheses_one : DerivedHypotheses S hG P mc n hn hmc hm X 1 1 := by
  have hε : 0 < P.aV1' / P.C_d' := div_pos P.aV1'_pos P.C_d'_pos
  refine ⟨_, hε.le, (mul_div_cancel₀ _ P.C_d'_pos.ne').le, fun _ ↦ ?_, ?_,
    deviationDefined_self _, ?_⟩
  · exact derivedData_one_mem _
  · exact supportedRegularData_derivedData_one hε.le
  · rw [derivedDeviation_self, norm_zero]
    exact mul_pos (one_pos.trans_le P.one_le_C_d) hε

/-- **The derived configuration `U_{n,X}(1; 1)` has trivial plaquettes on `X`**, for `a^v_0 ≥ 0`:
without a chart it is `1`; with a chart it is the base `U₀` (the deviation vanishes,
`DerivedChart.config_eq_of_derivedDeviation_eq_zero`), a minimal configuration of the trivial
data, against which `1` competes (`SupportedMinimalField.plaq_eq_one`). -/
theorem plaq_derivedMinimiser_one (haV0 : 0 ≤ P.aV0) {μ ν : Fin 4}
    {x : Site (SequenceAverages.N0 S)}
    (hp : PlaqIn (SeqDom.ef (derivedReblock S hG P mc n hn hmc hm X) ⁻¹' X) μ ν x) :
    plaq (derivedMinimiser S hG P mc n hn hmc hm X 1 1) μ ν x = 1 := by
  classical
  simp only [derivedMinimiser, derivedMinimiserOn]
  split_ifs with h
  · set d := Classical.choice h
    rw [d.config_eq_of_derivedDeviation_eq_zero (derivedDeviation_self _)]
    have hmin := d.minimal
    replace hmin := (congrArg (fun V ↦ SupportedMinimalField _ hG _ P.aV0 V d.U₀)
      derivedData_one).mp hmin
    exact hmin.plaq_eq_one haV0 hp
  · exact plaq_one μ ν x

/-- **A minimal configuration in the axial gauge gives a chart** (Core, `def:derived-minimiser`,
from `lem:support-moved-minimiser`): if the hypotheses of `def:derived-minimiser` hold for `U` and
`𝐔 = V` on a union `X` of cubes of the grid `π^{M_c}_n` of the minimal sequences, and `U₀` is a
minimal configuration of the data `V₀` of `U` in the axial gauge, then upstream's uniform theorem
(`DerivedConstants.uniform`, with the wide collar of `minimal_support_collar`) gives a chart at the
base `U₀`.  The conditions on `M_c` are those of the uniform theorem. -/
theorem HasDerivedChart.of_minimal {U V : Config N (SequenceAverages.N0 S)}
    (hMc : S.L * P.R₂ * S.L ^ P.m₁ ≤ S.L ^ mc) (hϱ : P.ϱ ≤ ((27 * S.L ^ mc : ℕ) : ℝ))
    (hT : 10 * S.L ^ mc < S.L ^ S.mT) (hn1 : 1 ≤ n)
    (hX : IsCubeUnion S (gridSide S (S.L ^ mc) n) X)
    (hH : DerivedHypotheses S hG P mc n hn hmc hm X U V)
    (U₀ : SupportedConfig (derivedReblock S hG P mc n hn hmc hm X)
      (SeqDom.ef (derivedReblock S hG P mc n hn hmc hm X) ⁻¹' X) N)
    (hmin : SupportedMinimalField (derivedReblock S hG P mc n hn hmc hm X) hG
      (SeqDom.ef (derivedReblock S hG P mc n hn hmc hm X) ⁻¹' X) P.aV0
      (derivedData S hG P mc n hn hmc hm X
        (restrictSupport (derivedReblock S hG P mc n hn hmc hm X)
          (SeqDom.ef (derivedReblock S hG P mc n hn hmc hm X) ⁻¹' X) U)) U₀)
    (hax : IsAxialGauge (derivedReblock S hG P mc n hn hmc hm X)
      (supportedConfigValue (derivedReblock S hG P mc n hn hmc hm X)
        (SeqDom.ef (derivedReblock S hG P mc n hn hmc hm X) ⁻¹' X) U₀)) :
    HasDerivedChart S P mc n hn hmc hm X U V := by
  obtain ⟨ε₁, hε₁, hadm, hmem, hdata, hdef, hsmall⟩ := hH
  have hcollar := minimal_support_collar S hn1 (by omega) hn hmc hX hMc
  obtain ⟨hΩ, D, F₀, hmove, -, hcont, -⟩ := P.uniform (derivedSeq S hG P mc n hn hmc X) rfl hm hMc
    le_rfl hϱ hT X hcollar _ hε₁ hadm _ U₀ hmem hdata hmin
  exact ⟨{ ε₁ := ε₁
           U₀ := U₀
           hΩ := hΩ
           D := D
           F₀ := F₀
           nonneg := hε₁
           admissible := hadm
           data_mem := hmem
           data := hdata
           defined := hdef
           small := hsmall
           minimal := hmin
           axial := hax
           move := hmove
           continuation := hcont }⟩

/-- **A chart for `𝐔 = V'` gives a chart for `𝐔 = V` once the hypotheses of
`def:derived-minimiser` hold for `V`** (Core, the proof of `prop:space-stability`(ii), "The data":
the derived configuration of a moved configuration is defined as soon as its deviation is small):
the base `U₀` of a chart depends on the real part `U` only, and is a minimal configuration of the
data of `U` in the axial gauge, so `HasDerivedChart.of_minimal` rebuilds a chart at the same base
for the deviation of `V`. -/
theorem HasDerivedChart.of_derivedHypotheses {U V V' : Config N (SequenceAverages.N0 S)}
    (hMc : S.L * P.R₂ * S.L ^ P.m₁ ≤ S.L ^ mc) (hϱ : P.ϱ ≤ ((27 * S.L ^ mc : ℕ) : ℝ))
    (hT : 10 * S.L ^ mc < S.L ^ S.mT) (hn1 : 1 ≤ n)
    (hX : IsCubeUnion S (gridSide S (S.L ^ mc) n) X)
    (h : HasDerivedChart S P mc n hn hmc hm X U V')
    (hH : DerivedHypotheses S hG P mc n hn hmc hm X U V) :
    HasDerivedChart S P mc n hn hmc hm X U V :=
  let ⟨d⟩ := h
  .of_minimal hMc hϱ hT hn1 hX hH d.U₀ d.minimal d.axial

variable (S P) in
/-- **The derived configuration `U_{n,X}(1; 1)` has a chart** if `X` is a union of cubes of the grid
`π^{M_c}_n` of the minimal sequences, under the conditions of upstream's uniform theorem
(`DerivedConstants.uniform`): the hypotheses of `def:derived-minimiser` hold
(`derivedHypotheses_one`), and the trivial configuration is a minimal configuration in the axial
gauge for its trivial data (`supportedMinimalField_one`, `isAxialGauge_one`), so
`HasDerivedChart.of_minimal` applies. -/
theorem hasDerivedChart_one (haV0 : 0 ≤ P.aV0)
    (hMc : S.L * P.R₂ * S.L ^ P.m₁ ≤ S.L ^ mc) (hϱ : P.ϱ ≤ ((27 * S.L ^ mc : ℕ) : ℝ))
    (hT : 10 * S.L ^ mc < S.L ^ S.mT) (hn1 : 1 ≤ n)
    (hX : IsCubeUnion S (gridSide S (S.L ^ mc) n) X) :
    HasDerivedChart S P mc n hn hmc hm X 1 1 :=
  .of_minimal hMc hϱ hT hn1 hX derivedHypotheses_one _
    (supportedMinimalField_derivedData_one haV0)
    (by rw [supportedConfigValue_restrictSupport_one]; exact isAxialGauge_one _)

end One

/-- **The derived configurations of the trivial configuration have charts**, under the conditions
which upstream's uniform theorem (`DerivedConstants.uniform`) asks of the minimal sequences:
`L R₂ M₁ ≤ M_c` (the first condition of `eq:layer-condition`, `PairSetting.L_mul_R₂_mul_le`),
`ϱ ≤ 27 M_c` (the lower bound of `lem:base-setting`(ii), `PairSetting.ϱb_le`), `10 M_c < L^{m_𝕋}`
(the minimal sequences fit into the torus, `PairSetting.ten_mul_lt_of_five_le`), and `L M_c ≤ M`
(from `M ≥ L² M_c`, `def:block-size`, `PairSetting.mc_add_two_le`), with `a^v_0 ≥ 0`.

A union `Z` of cubes of `π_{m-1}` is a union of cubes of `π^{M_c}_m`
(`isCubeUnion_gridSide_succ`), on which `hasDerivedChart_one` gives the chart at the base
`U₀ = 1`. -/
theorem derivedCharts_one (S : SeqDom) {hG : G.LieInput} (P : DerivedConstants hG S.L)
    (haV0 : 0 ≤ P.aV0) {mc : ℕ} (hmc : mc ≤ S.mT) (hm : P.m₁ ≤ mc)
    (hMc : S.L * P.R₂ * S.L ^ P.m₁ ≤ S.L ^ mc) (hϱ : P.ϱ ≤ ((27 * S.L ^ mc : ℕ) : ℝ))
    (hT : 10 * S.L ^ mc < S.L ^ S.mT) (hM : mc + 1 ≤ S.mM) (j : ℕ)
    (X : Set (Tor (ellT S.L S.mT))) :
    DerivedCharts S P mc hmc hm j X 1 1 := by
  intro m hm1 _ hmk Z _ hZ
  have h := hasDerivedChart_one S P (hn := hmk) (hmc := hmc) (hm := hm) haV0 hMc hϱ hT hm1
    (isCubeUnion_gridSide_succ S hM hm1 (by omega) hZ)
  exact ⟨h, h⟩

/-- **The charts for `𝐔 = V'` give the charts for `𝐔 = V` once the bounds of the condition (iv)
hold for `V`** (Core, the proof of `prop:space-stability`(ii), "The data"): upstream's
`DerivedBounds` asks the hypotheses of `def:derived-minimiser` for `V`, and on each union `Z` of
cubes of `π_{m-1}` (a union of cubes of `π^{M_c}_m`, `isCubeUnion_gridSide_succ`) the chart of
`V'` rebuilds a chart of `V` at its base (`HasDerivedChart.of_derivedHypotheses`).  The conditions
on `M_c` and `M` are those of `derivedCharts_one`. -/
theorem DerivedCharts.of_derivedBounds {S : SeqDom} {hG : G.LieInput} {P : DerivedConstants hG S.L}
    {mc : ℕ} {hmc : mc ≤ S.mT} {hm : P.m₁ ≤ mc} {j : ℕ} {X : Set (Tor (ellT S.L S.mT))} {α₀ : ℝ}
    {U V V' : Config N (SequenceAverages.N0 S)}
    (hMc : S.L * P.R₂ * S.L ^ P.m₁ ≤ S.L ^ mc) (hϱ : P.ϱ ≤ ((27 * S.L ^ mc : ℕ) : ℝ))
    (hT : 10 * S.L ^ mc < S.L ^ S.mT) (hM : mc + 1 ≤ S.mM)
    (h : DerivedCharts S P mc hmc hm j X U V') (hB : DerivedBounds S P mc hmc hm j X α₀ U V) :
    DerivedCharts S P mc hmc hm j X U V := by
  intro m hm1 hmj hmk Z hZ hZc
  obtain ⟨h₁, h₂⟩ := h m hm1 hmj hmk Z hZ hZc
  exact ⟨h₁.of_derivedHypotheses hMc hϱ hT hm1
    (isCubeUnion_gridSide_succ S hM hm1 (by omega) hZc)
    (hB m hm1 hmj hmk Z hZ hZc).1, h₂⟩

/-- **The trivial configuration satisfies the condition (iv)** (Core, `lem:critical-membership`
for the critical configuration `U = 1`): for `α₀ ≥ 0` and `a^v_0 ≥ 0`, the hypotheses of
`def:derived-minimiser` hold for `U_{m,Z}(1; 1)`, and these configurations have trivial plaquettes
and a vanishing current on `Z^{∼-2}`.

The hypotheses hold with `ε₁ = a^v_1' / C'_d` (`derivedHypotheses_one`).  Both derived
configurations are `U_{m,Z}(1; 1)`, whose plaquettes on `Z` are trivial
(`plaq_derivedMinimiser_one`); the plaquettes of `Z^{∼-2}` and the six plaquettes of each of its
bonds are plaquettes of `Z` (`tildeNeg_subset_of_pos`, `six_plaqIn_of_mem_tildeNeg`, as
`2 a₀ ≤ 2 M a_{m-1}`), so the plaquettes and the current vanish there. -/
theorem derivedBounds_one (S : SeqDom) {hG : G.LieInput} (P : DerivedConstants hG S.L)
    (haV0 : 0 ≤ P.aV0) {mc : ℕ} (hmc : mc ≤ S.mT) (hm : P.m₁ ≤ mc) (j : ℕ)
    (X : Set (Tor (ellT S.L S.mT))) {α₀ : ℝ} (hα : 0 ≤ α₀) :
    DerivedBounds S P mc hmc hm j X α₀ 1 1 := by
  intro m hm1 hmj hmk Z _ _
  refine ⟨derivedHypotheses_one, derivedHypotheses_one, fun W hW ↦ ?_⟩
  obtain rfl : W = derivedMinimiser S hG P mc m hmk hmc hm Z 1 1 := hW.elim id id
  have hside : 0 < gridSide S (S.L ^ S.mM) (m - 1) := gridSide_pos S _ _
  have ha : 2 * a0 S ≤ ((2 : ℕ) : ℝ) * gridSide S (S.L ^ S.mM) (m - 1) := by
    have h₁ : a0 S ≤ sp S.L S.k (m - 1) := by
      simpa [sp, a0] using S.sp_mono (Nat.zero_le (m - 1))
    have h₂ : (1 : ℝ) ≤ (S.L ^ S.mM : ℕ) := by exact_mod_cast Nat.one_le_pow _ _ S.Lpos
    have h₃ := Lattices.sp_pos (k := S.k) S.Lpos (m - 1)
    unfold gridSide
    push_cast at h₂ ⊢
    nlinarith
  have := (Lattices.sp_pos (k := S.k) S.Lpos m).le
  have := (Lattices.sp_pos (k := S.k) S.Lpos j).le
  refine ⟨fun μ ν x _ hx ↦ ?_, fun μ x hx ↦ ?_⟩
  · rw [plaq_derivedMinimiser_one haV0
      (hx.mono (preimage_mono (tildeNeg_subset_of_pos S hside 2 Z))),
      Units.val_one, sub_self, SupportCont.hs_zero]
    positivity
  · rw [current_apply_eq_zero_of_six _ _ fun ν hν ↦
      (six_plaqIn_of_mem_tildeNeg hside ha hx.1 μ ν hν).imp (plaq_derivedMinimiser_one haV0)
        (plaq_derivedMinimiser_one haV0), norm_zero, mul_zero]
    positivity

end RetainedSmallField

end CoreLean
