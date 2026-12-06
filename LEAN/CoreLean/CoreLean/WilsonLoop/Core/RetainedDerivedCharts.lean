import CoreLean.RetainedPairSpace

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
  `M` of `def:minimal-sequence` and `def:block-size` which upstream's uniform theorem uses.
* `CoreLean.RetainedSmallField.isCubeUnion_gridSide_succ`: a union of cubes of `π^{L^a}_{m-1}` is a
  union of cubes of `π^{L^b}_m` for `b < a`.
* `CoreLean.RetainedSmallField.derivedCharts_one` (**sorried**): under the conditions of
  `def:minimal-sequence` and `def:block-size` which upstream's uniform theorem uses, the derived
  configurations of the trivial configuration have charts.
* `CoreLean.RetainedSmallField.derivedBounds_one` (**sorried**): the trivial configuration
  satisfies upstream's condition (iv) for `α₀ ≥ 0` (Core, `lem:critical-membership` at `U = 1`).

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

open Set

noncomputable section

namespace CoreLean

namespace RetainedSmallField

open Lattices RetainedVariational SequenceOperators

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

/-! ### The trivial configuration -/

/-- **The derived configurations of the trivial configuration have charts**, under the conditions
which upstream's uniform theorem (`DerivedConstants.uniform`) asks of the minimal sequences:
`L R₂ M₁ ≤ M_c` (the first condition of `eq:layer-condition`, `PairSetting.L_mul_R₂_mul_le`),
`ϱ ≤ 27 M_c` (the lower bound of `lem:base-setting`(ii), `PairSetting.ϱb_le`), `10 M_c < L^{m_𝕋}`
(the minimal sequences fit into the torus, `PairSetting.ten_mul_lt_of_five_le`), and `L M_c ≤ M`
(from `M ≥ L² M_c`, `def:block-size`, `PairSetting.mc_add_two_le`), with `a^v_0, B₃ ≥ 0`.

The proof (not yet formalised) runs as follows.  A union `Z` of cubes of `π_{m-1}` is a union of
cubes of `π^{M_c}_m` (`isCubeUnion_gridSide_succ`), so the minimal sequence of the order `m` has
the support `Z` with the wide collar (`minimal_support_collar`).  The data `V₀` of `1` is
trivial, regular with `ε₁ = a^v_1'/C'_d`, and the deviation `B` of `1` from it vanishes.  The
configuration `U₀ = 1` is regular (the plaquettes and the current vanish), in the axial gauge (its
averages and transports are `1`), and minimal for `V₀` (its action vanishes, and the action of a
gauge field is nonnegative).  The uniform theorem at `U₀ = 1` gives the inner charts, which with
these data make a `DerivedChart`. -/
theorem derivedCharts_one (S : SeqDom) {hG : G.LieInput} (P : DerivedConstants hG S.L)
    (haV0 : 0 ≤ P.aV0) (hB₃ : 0 ≤ P.B₃) {mc : ℕ} (hmc : mc ≤ S.mT) (hm : P.m₁ ≤ mc)
    (hMc : S.L * P.R₂ * S.L ^ P.m₁ ≤ S.L ^ mc) (hϱ : P.ϱ ≤ ((27 * S.L ^ mc : ℕ) : ℝ))
    (hT : 10 * S.L ^ mc < S.L ^ S.mT) (hM : mc + 1 ≤ S.mM) (j : ℕ)
    (X : Set (Tor (ellT S.L S.mT))) :
    DerivedCharts S P mc hmc hm j X 1 1 := by
  sorry

/-- **The trivial configuration satisfies the condition (iv)** (Core, `lem:critical-membership`
for the critical configuration `U = 1`): for `α₀ ≥ 0` and `a^v_0 ≥ 0`, the hypotheses of
`def:derived-minimiser` hold for `U_{m,Z}(1; 1)`, and these configurations have trivial plaquettes
and a vanishing current on `Z^{∼-2}`.

The proof (not yet formalised) runs as follows.  The data of `1` is trivial, so it is regular
with every `ε₁ > 0`, and the deviation `B` of `1` from it vanishes: the hypotheses of
`def:derived-minimiser` hold with `ε₁ = a^v_1' / C'_d`.  At `B = 0` a chart gives `U(0) = U₀`
(`A 0 = 0`, `u 0 = 1` in `RetainedSupportMovedMinimiserAt`), the minimal configuration for the
trivial data; the configuration `1` competes in the minimisation, so `U₀` has the action `0`,
whence trivial plaquettes on the support and a vanishing current on `Z^{∼-2}`.  Without a chart
the value of `derivedMinimiser` is `1`. -/
theorem derivedBounds_one (S : SeqDom) {hG : G.LieInput} (P : DerivedConstants hG S.L)
    (haV0 : 0 ≤ P.aV0) {mc : ℕ} (hmc : mc ≤ S.mT) (hm : P.m₁ ≤ mc) (j : ℕ)
    (X : Set (Tor (ellT S.L S.mT))) {α₀ : ℝ} (hα : 0 ≤ α₀) :
    DerivedBounds S P mc hmc hm j X α₀ 1 1 := by
  sorry

end RetainedSmallField

end CoreLean
