module

public import CoreLean.WilsonLoop.Core.ComponentFactor
public import CoreLean.WilsonLoop.Core.CubeTestPlaquettes
public import CoreLean.WilsonLoop.Core.LargeFieldFactors
public import CoreLean.WilsonLoop.Core.OldTestsCubes
public import CoreLean.WilsonLoop.Core.SmallPlaquetteTestCube

/-!
# The action of a failed plaquette test — `lem:plaquette-test-action`

A failed plaquette test of a step of the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`, §14.6)
gives its small factor through the action of the background: if the test `f_{□'}(V_{n+1})` of a
cube `□'` of `𝗌_{n+1}` exceeds `ε_{n+1}`, some plaquette `p'` of `T^{(n+1)}` near `□'` has
`|V_{n+1}(∂p') - 1| > ε_{n+1}/B₃`, since otherwise the data of the cube would be regular with the
constant `ε_{n+1}/B₃` and its minimiser would pass the test (`thm:minimiser`(i)); and then the
action of a field `U` of the fine lattice whose plaquettes in the blocks of the corners of `p'`
are small and whose average of the order `n + 1` is `V_{n+1}` on `p'` is at least
`¼ (ε_{n+1}/B₃)² - ½ C_A α⁴` (`lem:coarse-plaquette-action` and `lem:action`(i)).

## Main statements

* `CoreLean.WilsonLoop.CubeSystem.plaqTestValue_le_of_forall_plaqDev_le`: plaquettes at most
  `α (a₀/a_n)²` give a plaquette value at most `α`.
* `CoreLean.WilsonLoop.cubeTestValue_le_of_mem_regularFields`: a field of `𝔘_{□^{∼4}}(α)` has
  `φ ≤ α`, where `□^∼` lies in the top domain of the minimal sequence of the cube.
* `CoreLean.WilsonLoop.HistoryTests.MinimiserSetting.test_le_of_plaqSmallOn`: **the plaquette test
  of a cube is at most `B₃ ε` where the plaquettes of `V_j` in `□^{∼4}` are at most `ε ≤ a^v_1`**.
* `CoreLean.WilsonLoop.re_plaquetteAction_ite_eq_sum`: the action of a set of plaquettes with a
  weight is the sum of `ζ(p) |U(∂p) - 1|² / 2` (`lem:action`(i)).
* `CoreLean.WilsonLoop.regionAction_plaquettesIn_eq_half_sum_sq`: the action of the plaquettes in
  a set is half the sum of the squares `|U(∂p) - 1|²` (`lem:action`(i)).
* `CoreLean.WilsonLoop.Scales.quarter_sq_sub_le_regionAction_of_le_plaqDev`: the action above a
  coarse plaquette `p'` with `|M^j(U)(∂p') - 1| ≥ δ` is at least `¼ δ² - ½ C_A α⁴`.
* `CoreLean.WilsonLoop.HistoryTests.MinimiserSetting.plaquetteTestAction`:
  `lem:plaquette-test-action`.

## Implementation notes

* **The background.**  The Core states the bound of the action for the background `U_{n+1}` of
  the term, and its proof uses two properties of it: its plaquettes in the blocks of the order
  `n + 1` of the corners of `p'` are at most `α (a₀/a_{n+1})²`, `α = L² B₃ ε'`
  (`thm:minimiser`(i), the data being regular with the constant `ε'` of `lem:old-tests`(ii)), and
  its average of the order `n + 1` on the bonds of `p'` is `V_{n+1}`.  The statement here is the
  bound for every field of the fine lattice with these two properties, at any `α ≤ ½ c₂`; the
  second property is used through `|M^{n+1}(U)(∂p') - 1| = |V_{n+1}(∂p') - 1|`.  The blocks of
  the corners may be replaced by any union of cells of `T^{(n+1)}` which contains them.
* **The plaquette `p'`** has its four corners in `□'^{∼4}`: the Core's "meets `□'^{∼4}`" is weaker.
* **The cube `□'`** may be any cube of `𝗌_{n+1}`: the Core's `□' ⊆ D_1` serves the two properties
  of the background, which are hypotheses here.

## References

* Core, `lem:plaquette-test-action`, `lem:coarse-plaquette-action`, `lem:action`(i),
  `def:cube-minimiser`(ii), `thm:minimiser`(i), `lem:old-tests`.
-/

@[expose] public section

open Finset

open scoped ENNReal

noncomputable section

namespace CoreLean

namespace WilsonLoop

variable {N : ℕ}

/-! ### The plaquette value of a regular field -/

namespace CubeSystem

variable {G : GaugeGroup N} (C : CubeSystem) (n : ℕ) {Z : Finset (Site C.size)}
  {T : Finset (Site C.size)}

/-- **Small plaquettes give a small plaquette value** (Core, `eq:plaquette-test`): if
`|U(∂p) - 1| ≤ α (a₀/a_n)²` for the plaquettes of `T^{(0)}` with corners in `T`, then
`(a_n/a₀)² sup_{p ⊂ T} |U(∂p) - 1| ≤ α`; the converse of
`plaqDev_extend_le_of_plaqTestValue_le`. -/
theorem plaqTestValue_le_of_forall_plaqDev_le {U : SupportField G Z} {α : ℝ} (hα : 0 ≤ α)
    (h : ∀ p ∈ plaquettesIn T, (plaqDev (U.extend 1) p : ℝ) ≤ α * (C.spacing 0 / C.spacing n) ^ 2) :
    C.plaqTestValue n T U ≤ ENNReal.ofReal α := by
  have h0 := C.spacing_pos 0
  have hn := C.spacing_pos n
  refine ENNReal.ofReal_le_ofReal ?_
  have hsup : (U.plaqSup T : ℝ) ≤ α * (C.spacing 0 / C.spacing n) ^ 2 := by
    rcases (plaquettesIn T).eq_empty_or_nonempty with hT | hT
    · simp only [SupportField.plaqSup, hT, sup_empty, bot_eq_zero, NNReal.coe_zero]
      positivity
    obtain ⟨p, hp, hp'⟩ := exists_mem_eq_sup _ hT (plaqDev (U.extend 1))
    rw [SupportField.plaqSup, hp']
    exact h p hp
  calc C.plaqValue n T U = (C.spacing n / C.spacing 0) ^ 2 * U.plaqSup T := rfl
    _ ≤ (C.spacing n / C.spacing 0) ^ 2 * (α * (C.spacing 0 / C.spacing n) ^ 2) := by gcongr
    _ = α := by field_simp

end CubeSystem

/-! ### The plaquette test of a cube with small plaquettes -/

section Cube

variable {G : GaugeGroup N} {C : CubeSystem} {eMc M₁ : ℕ} {heMc : eMc ≤ C.mT} {j : ℕ}
  {hj : j ≤ C.k} {c : (C.s j hj).Idx} {hG : G.LieInput}

/-- **A regular field passes the plaquette test with its constant** (Core, `eq:plaquette-test`,
`def:regular-fields`(i)): a field of `𝔘_{□^{∼4}}(α)` has `φ ≤ α`, where `□^∼` lies in the top
domain `Ω_j` of the minimal sequence of `□^{∼4}` (`cubeSupport_subset_cubeSeq_Ω`). -/
theorem cubeTestValue_le_of_mem_regularFields {α : ℝ} (hα : 0 ≤ α)
    (hΩ : cubeSupport C j hj c 1 ⊆ (cubeSeq C eMc M₁ heMc j hj c).Ω j)
    {U : SupportField G (cubeSupport C j hj c 4)}
    (hU : U ∈ regularFields (cubeSeq C eMc M₁ heMc j hj c) (cubeSupport C j hj c 4) hG α) :
    cubeTestValue C j hj c U ≤ ENNReal.ofReal α :=
  C.plaqTestValue_le_of_forall_plaqDev_le j hα fun p hp ↦ hU.1 j hj p
    (plaquettesIn_mono (subset_inter (cubeSupport_mono C j hj c (by norm_num)) hΩ) hp)

end Cube

namespace HistoryTests.MinimiserSetting

variable {G : GaugeGroup N} [CompactSpace G.carrier] [NeZero N] {C : CubeSystem} {r : ℝ} {L : ℕ}
  {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput} {eMc : ℕ}
  {H : HistoryTests C G} (hS : H.MinimiserSetting K hr hG eMc) {j : ℕ} {hj : j ≤ C.k}
  {c : (C.s j hj).Idx} {V : GField G (C.cellNum j)} {ε : ℝ}

include hS

/-- **The plaquette test of a cube where the plaquettes are small** (Core,
`def:cube-minimiser`(ii) with `thm:minimiser`(i); the first step of the proof of
`lem:plaquette-test-action`): if the plaquettes of `V_j` in `□^{∼4}` are at most `ε`,
`0 ≤ ε ≤ a^v_1`, the data of the cube are regular with the constant `ε`, its minimal configuration
lies in `𝔘_{□^{∼4}}(B₃ ε)`, and `f_□(V_j) ≤ B₃ ε`, for `R_j ≥ 7`. -/
theorem test_le_of_plaqSmallOn (hε : 0 ≤ ε) (hε₁ : ε ≤ H.cubeTest.a₁v) (hR : 7 ≤ C.R j)
    (hV : C.PlaqSmallOn j hj (cubeSupport C j hj c 4) ε V) :
    H.cubeTest.test j hj c V ≤ ENNReal.ofReal (K.B₃ * ε) := by
  have hmem := hS.axialMinimiser_mem_regularFields_of_plaqSmallOn H.𝔱 hε hε₁ hV
  have hreg := H.isRegularData_cubeData_of_plaqSmallOn hε hV
  have htop : H.cubeTest.test j hj c V ≠ ⊤ := by
    revert hreg hε₁
    rw [hS.cubeTest_eq]
    intro hε₁ hreg
    obtain ⟨-, -, -, -, h⟩ := hS.isMinimalOrbit.exists_cubeTest_eq hS.L_eq hS.R₂_mul_M₁_le
      hS.eMc_le_eM₂ ((isRegularCubeData_iff ..).2 ⟨ε, hε₁, hreg⟩)
    exact h
  have hM₂ : H.cubeTest.eMc ≤ C.eM₂ := hS.toUsesMinimiserConstants.eMc_eq ▸ hS.eMc_le_eM₂
  rw [hS.test_eq_cubeTestValue_axialMinimiser H.𝔱 htop]
  exact cubeTestValue_le_of_mem_regularFields (mul_nonneg K.B₃_nonneg hε)
    (cubeSupport_subset_cubeSeq_Ω C hS.M₁_le hM₂ (by omega)) hmem

/-- **A failed plaquette test has a large plaquette** (Core, `lem:plaquette-test-action`, the
first assertion): if `f_{□'}(V) > ε ≥ 0` and `ε/B₃ ≤ a^v_1`, a plaquette `p'` of `T^{(j)}` with
its corners in `□'^{∼4}` has `|V(∂p') - 1| > ε/B₃`; otherwise the test would be at most `ε`
(`test_le_of_plaqSmallOn`). -/
theorem exists_lt_plaqDev_of_lt_test (hε : 0 ≤ ε) (hε₁ : ε / K.B₃ ≤ H.cubeTest.a₁v)
    (hR : 7 ≤ C.R j) (h : ENNReal.ofReal ε < H.cubeTest.test j hj c V) :
    ∃ p ∈ plaquettesIn ((C.cells j hj).pointsIn (cubeSupport C j hj c 4)),
      ε / K.B₃ < plaqDev V p := by
  by_contra! h'
  have := hS.test_le_of_plaqSmallOn (div_nonneg hε K.B₃_nonneg) hε₁ hR h'
  rw [mul_div_cancel₀ _ K.B₃_pos.ne'] at this
  exact h.not_ge this

end HistoryTests.MinimiserSetting

/-! ### The action of the plaquettes in a set -/

section Action

variable {G : GaugeGroup N} [NeZero N] {n : ℕ} [NeZero n]

/-- **The action of a set of positive plaquettes with a weight** (Core, `lem:action`(i)): for a
gauge field, `A(ζ χ_Q, U) = Σ_{p ∈ Q} ζ(p) |U(∂p) - 1|² / 2`, with a weight `ζ` of the
plaquettes. -/
theorem re_plaquetteAction_ite_eq_sum (ζ : Site n × Fin 4 × Fin 4 → ℝ)
    {Q : Finset (Site n × Fin 4 × Fin 4)} (hQ : ∀ p ∈ Q, p.2.1 < p.2.2) (U : GField G n) :
    (plaquetteAction (fun p ↦ if p ∈ Q then ζ p else 0) U.toConfig).re =
      ∑ p ∈ Q, ζ p * ((plaqDev U p : ℝ) ^ 2 / 2) := by
  have hU := (GField.isGField_toConfig U).gauge
  have h : plaquetteAction (fun p ↦ if p ∈ Q then ζ p else 0) U.toConfig =
      ∑ p ∈ Q, (ζ p : ℂ) * actionTerm U.toConfig p.2.1 p.2.2 p.1 := by
    rw [plaquetteAction]
    calc _ = ∑ p : Site n × Fin 4 × Fin 4,
          if p ∈ Q then (ζ p : ℂ) * actionTerm U.toConfig p.2.1 p.2.2 p.1 else 0 := by
          rw [Fintype.sum_prod_type]
          refine Fintype.sum_congr _ _ fun x ↦ ?_
          rw [Fintype.sum_prod_type]
          refine Fintype.sum_congr _ _ fun μ ↦ Fintype.sum_congr _ _ fun ν ↦ ?_
          by_cases hp : (x, μ, ν) ∈ Q
          · simp [hp, hQ _ hp]
          · simp [hp]
      _ = _ := by rw [Finset.sum_ite_mem, univ_inter]
  rw [h, Complex.re_sum]
  refine sum_congr rfl fun p _ ↦ ?_
  rw [Complex.re_ofReal_mul, re_actionTerm_eq_half_mul_hs_sq (plaq_mem_unitary hU _ _ _),
    coe_plaqDev]
  ring

/-- **The action of a set of positive plaquettes** (Core, `lem:action`(i)): for a gauge field,
`A(w χ_Q, U) = Σ_{p ∈ Q} w(x_p) |U(∂p) - 1|² / 2`, `x_p` the base point of `p`. -/
theorem regionAction_eq_sum (w : Site n → ℝ) {Q : Finset (Site n × Fin 4 × Fin 4)}
    (hQ : ∀ p ∈ Q, p.2.1 < p.2.2) (U : GField G n) :
    regionAction w Q U.toConfig = ∑ p ∈ Q, w p.1 * ((plaqDev U p : ℝ) ^ 2 / 2) :=
  re_plaquetteAction_ite_eq_sum (fun p ↦ w p.1) hQ U

/-- The action of the plaquettes in a set of sites, with the coupling function `1`, is half the sum
of the squares `|U(∂p) - 1|²` (Core, `lem:action`(i)). -/
theorem regionAction_plaquettesIn_eq_half_sum_sq (W : Finset (Site n)) (U : GField G n) :
    regionAction (fun _ ↦ 1) (plaquettesIn W) U.toConfig =
      (∑ p ∈ plaquettesIn W, (plaqDev U p : ℝ) ^ 2) / 2 := by
  rw [regionAction_eq_sum _ (fun p hp ↦ (mem_plaquettesIn.1 hp).1), sum_div]
  simp

end Action

/-! ### The action above a failed coarse plaquette -/

namespace Scales

variable {G : GaugeGroup N} [CompactSpace G.carrier] [NeZero N] {r : ℝ} (S : Scales)
  (hr : G.IsLogRadius r)

/-- **The action above a failed coarse plaquette** (Core, the proof of
`lem:plaquette-test-action`): let `p'` be a plaquette of `T^{(j)}`, `W` a union of cells of
`T^{(j)}` which contains the corners of `p'`, and `U` a field of the fine lattice whose plaquettes
with corners in `W` are at most `α (a₀/a_j)²`, `α ≤ ½ c₂`.  If `|M^j(U)(∂p') - 1| ≥ δ ≥ 0`, the
action of the plaquettes with corners in `W` is at least `¼ δ² - ½ C_A α⁴`, `C_A = 81 C₀²`,
`C₀ = 2²⁷ N`: `lem:coarse-plaquette-action` and `lem:action`(i). -/
theorem quarter_sq_sub_le_regionAction_of_le_plaqDev {j : ℕ} (hj : j ≤ S.k)
    {W : Finset (Site S.size)} (hW : (S.cells j hj).IsUnion W)
    (p' : Site (S.cellNum j) × Fin 4 × Fin 4) (hp' : DomainSeq.plaqCornerSites j hj p' ⊆ W)
    {U : GField G S.size} {α : ℝ} (hα : α ≤ regAvgSmallConst G r S.L / 2)
    (hU : ∀ x ν ρ, plaqCorners x ν ρ ⊆ W →
      (plaqDev U (x, ν, ρ) : ℝ) ≤ α * (S.spacing 0 / S.spacing j) ^ 2)
    {δ : ℝ} (hδ : 0 ≤ δ) (hδp : δ ≤ plaqDev (fieldAverage S hr j hj U) p') :
    δ ^ 2 / 4 - 81 * (2 ^ 27 * N) ^ 2 * α ^ 4 / 2 ≤
      regionAction (fun _ ↦ 1) (plaquettesIn W) U.toConfig := by
  rw [regionAction_plaquettesIn_eq_half_sum_sq]
  have h := S.half_sq_plaqDev_fieldAverage_sub_le_sum_sq hr hj hW p' hp' hα hU
  have hδ2 : δ ^ 2 ≤ (plaqDev (fieldAverage S hr j hj U) p' : ℝ) ^ 2 := pow_le_pow_left₀ hδ hδp 2
  linarith

end Scales

/-! ### `lem:plaquette-test-action` -/

namespace HistoryTests.MinimiserSetting

variable {G : GaugeGroup N} [CompactSpace G.carrier] [NeZero N] {C : CubeSystem} {r : ℝ} {L : ℕ}
  {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput} {eMc : ℕ}
  {H : HistoryTests C G} (hS : H.MinimiserSetting K hr hG eMc) {j : ℕ} {hj : j ≤ C.k}
  {c : (C.s j hj).Idx} {V : GField G (C.cellNum j)} {ε : ℝ}

include hS

/-- **`lem:plaquette-test-action`** (Core): let `□'` be a cube of `𝗌_j`, `R_j ≥ 7`, whose
plaquette test fails, `f_{□'}(V_j) > ε ≥ 0`, with `ε/B₃ ≤ a^v_1`, and let `α ≤ ½ c₂`.  Then there
is a plaquette `p'` of `T^{(j)}` with its corners in `□'^{∼4}` and `|V_j(∂p') - 1| > ε/B₃`, and
for every union `W` of cells of `T^{(j)}` which contains the corners of `p'` (the blocks of the
order `j` of the corners, in the Core) and every field `U` of the fine lattice whose plaquettes
with corners in `W` are at most `α (a₀/a_j)²` and whose average of the order `j` has
`|M^j(U)(∂p') - 1| = |V_j(∂p') - 1|` (the background of the term, whose average on the bonds of
`p'` is `V_j`), the action of the plaquettes with corners in `W` is at least
`¼ (ε/B₃)² - ½ C_A α⁴`.  The Core's step is `j = n + 1`. -/
theorem plaquetteTestAction (hε : 0 ≤ ε) (hε₁ : ε / K.B₃ ≤ H.cubeTest.a₁v) (hR : 7 ≤ C.R j)
    {α : ℝ} (hα : α ≤ regAvgSmallConst G r C.L / 2)
    (h : ENNReal.ofReal ε < H.cubeTest.test j hj c V) :
    ∃ p' ∈ plaquettesIn ((C.cells j hj).pointsIn (cubeSupport C j hj c 4)),
      ε / K.B₃ < plaqDev V p' ∧
      ∀ W : Finset (Site C.size), (C.cells j hj).IsUnion W →
        DomainSeq.plaqCornerSites j hj p' ⊆ W → ∀ U : GField G C.size,
        (∀ x ν ρ, plaqCorners x ν ρ ⊆ W →
          (plaqDev U (x, ν, ρ) : ℝ) ≤ α * (C.spacing 0 / C.spacing j) ^ 2) →
        plaqDev (fieldAverage C.toScales hr j hj U) p' = plaqDev V p' →
        (ε / K.B₃) ^ 2 / 4 - 81 * (2 ^ 27 * N) ^ 2 * α ^ 4 / 2 ≤
          regionAction (fun _ ↦ 1) (plaquettesIn W) U.toConfig := by
  obtain ⟨p', hp', hlt⟩ := hS.exists_lt_plaqDev_of_lt_test hε hε₁ hR h
  refine ⟨p', hp', hlt, fun W hW hpW U hU hM ↦ ?_⟩
  exact C.toScales.quarter_sq_sub_le_regionAction_of_le_plaqDev hr hj hW p' hpW hα hU
    (div_nonneg hε K.B₃_nonneg) (hM ▸ hlt.le)

end HistoryTests.MinimiserSetting

end WilsonLoop

end CoreLean
