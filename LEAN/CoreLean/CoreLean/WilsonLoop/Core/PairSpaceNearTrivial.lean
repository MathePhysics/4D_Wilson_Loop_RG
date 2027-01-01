module

public import CoreLean.NearActionAnalytic
public import CoreLean.WilsonLoop.Core.AverageLatticeSymmComplex
public import CoreLean.WilsonLoop.Core.CellEnergy
public import CoreLean.WilsonLoop.Core.EvaluationRoots
public import CoreLean.WilsonLoop.Core.FormPullback
public import CoreLean.WilsonLoop.Core.PairCurrentAnalytic
public import CoreLean.WilsonLoop.Core.PolarisationSymmetry
public import CoreLean.WilsonLoop.Core.SpaceStabilityII
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Complex.HolomorphicAnalytic
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Complex.RealDeriv

/-!
# The pairs of small fields lie in the spaces of pairs — Core `lem:cell-energy`

The terms `𝐄(X, ·, z)` of a family of regular terms are constrained on the space `𝔘^c_j(X; α₀, α₁)`
only (Core `def:regular-terms`, `Continuum Limit Drafts/BALABAN_CORE.tex`).  Core `lem:cell-energy`
differentiates them at the trivial field, along the lines `s ↦ e^{i a₀ s L}` and at the minimal
configurations `U_j(e^{iB})`.  This file shows that these pairs stay in the space near the trivial
field, so that the derivatives there are those of the terms: a field `A` with values in `𝔤^c` moves
the trivial pair into `(e^{i a₀ A}, J(e^{i a₀ A}))`, which lies in the space for small `A` by
`prop:space-stability`(ii).

For the holomorphy near `0` only the germ matters, and how small `A` has to be there depends on
everything, also on the torus and the scale.

## Main statements

* `eventually_isShiftOfSize_one`: the five numbers of `eq:shift-domain` are small for small
  fields.
* `exists_ofCurrent_expMul_mem_pairSpace`: the pair of `e^{i a₀ A}` lies in the space of pairs if
  the numbers of `A` are at most `c min{α₀, α₁}`, with `c` independent of the torus and the scale.
* `eventually_ofCurrent_expMul_mem_pairSpace`: **the pair of `e^{i a₀ A}` lies in the space of
  pairs** for small `A` with values in `𝔤^c`.
* `eventually_ofCurrent_zoneE_mem_pairSpace`: the pairs of the minimal configurations of a chart
  lie in the space for data near the trivial data.
* `eventually_ofCurrent_act_zoneE_mem_pairSpace`: the same for their images under the symmetries of
  the lattice.
* `RegularFamily.IsRegular.analyticAt_term_expMul_comp`,
  `RegularFamily.IsRegular.analyticAt_cellSum_expMul_comp`: the terms and the sum of a cell are
  holomorphic at `e^{i a₀ A(w)}` for a holomorphic family `A` of small fields of finitely many
  complex variables; `RegularFamily.IsRegular.analyticAt_term_expMul`,
  `RegularFamily.IsRegular.analyticAt_cellSum_expMul` are the lines `s ↦ e^{i a₀ s A}`.
* `RegularFamily.IsRegular.cellEnergy_eq_iteratedDeriv`: the energy of a cell is the second
  derivative in the complex parameter.

## References

* Core `lem:cell-energy`, `prop:space-stability`(ii), `def:pair-space`, `def:regular-terms`(i),
  `prop:near-derivatives`(v).
-/

@[expose] public section

open Filter
open scoped Topology Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

namespace WilsonLoop

open RetainedSmallField SequenceIndex

variable {N : ℕ}

/-- **The five numbers of `eq:shift-domain` are small for a small field** (Core
`prop:space-stability`), at the trivial gauge field and with `ψ' = 0`. -/
theorem eventually_isShiftOfSize_one (S : Scales) (X : Finset (Site S.size)) (j : ℕ) {β ρ : ℝ}
    (hβ : 0 ≤ β) (hρ : 0 < ρ) :
    ∀ᶠ A in 𝓝 (0 : Form1 N S.size), IsShiftOfSize S 1 X j β ρ A 0 := by
  have hs := S.spacing_pos j
  have hL : (0 : ℝ) < (S.L : ℝ) ^ j := pow_pos (Nat.cast_pos.2 S.L_pos) j
  set ε := ρ / S.spacing j ^ 2 * (1 / (S.L : ℝ) ^ j) ^ β / 2 with hε
  have hε₀ : 0 < ε := by positivity
  have hA : ∀ᶠ A in 𝓝 (0 : Form1 N S.size), ∀ b : Fin 4 × Site S.size,
      S.spacing j * ‖A b.1 b.2‖ < ρ := eventually_all.2 fun b ↦ by
    have : Continuous fun A : Form1 N S.size ↦ S.spacing j * ‖A b.1 b.2‖ := by fun_prop
    exact this.continuousAt.eventually_lt_const (by simpa using hρ)
  have hD : ∀ᶠ A in 𝓝 (0 : Form1 N S.size), ∀ i : Fin 4 × Fin 4 × Site S.size,
      ‖Dfw (S.spacing 0 : ℂ) 1 i.1 (A i.2.1) i.2.2‖ < min ε (ρ / S.spacing j ^ 2) :=
    eventually_all.2 fun i ↦ by
    have hc : Continuous fun A : Form1 N S.size ↦
        DfwLinearMap (S.spacing 0 : ℂ) 1 i.1 (A i.2.1) i.2.2 :=
      (continuous_apply i.2.2).comp
        ((LinearMap.continuous_of_finiteDimensional _).comp (continuous_apply i.2.1))
    refine hc.norm.continuousAt.eventually_lt_const ?_
    have h₀ : DfwLinearMap (S.spacing 0 : ℂ) 1 i.1 ((0 : Form1 N S.size) i.2.1) = 0 := map_zero _
    dsimp only
    rw [h₀, Pi.zero_apply, norm_zero]
    exact lt_min hε₀ (by positivity)
  filter_upwards [hA, hD] with A hA hD
  refine ⟨fun b _ ↦ (hA b).le, ?_, ?_, ?_, ?_, ?_⟩
  · intro x _ μ ν _
    have := (hD (μ, ν, x)).le.trans (min_le_right _ _)
    rwa [le_div_iff₀' (by positivity)] at this
  · intro i x x' γ _ _ _ h0 _ _
    have h₁ : (1 : ℝ) ≤ Blocks.d1 x x' := by exact_mod_cast h0
    have h₂ : (1 / (S.L : ℝ) ^ j) ^ β ≤ ((Blocks.d1 x x' : ℝ) / (S.L ^ j : ℕ)) ^ β := by
      push_cast
      gcongr
    have h₃ : Ad ((1 : Config N S.size).hol γ) (Dfw (S.spacing 0 : ℂ) 1 i.1 (A i.2) x') =
        Dfw (S.spacing 0 : ℂ) 1 i.1 (A i.2) x' := by
      simp [Ad]
    calc _ = ‖Dfw (S.spacing 0 : ℂ) 1 i.1 (A i.2) x' - Dfw (S.spacing 0 : ℂ) 1 i.1 (A i.2) x‖ := by
          rw [← h₃]; rfl
      _ ≤ ε + ε := (norm_sub_le _ _).trans <| add_le_add
          ((hD (i.1, i.2, x')).le.trans (min_le_left _ _))
          ((hD (i.1, i.2, x)).le.trans (min_le_left _ _))
      _ = ρ / S.spacing j ^ 2 * (1 / (S.L : ℝ) ^ j) ^ β := by rw [hε]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h₂ (by positivity)
  · intro x _ _
    simpa using hρ.le
  · exact HolderBoundOn.zero (by positivity)
  · intro b _ _
    simpa using hρ.le

/-- **The pair `(e^{i a₀ A}, J(e^{i a₀ A}))` of a small field lies in the space of pairs** (Core
`prop:space-stability`(ii) at the trivial pair, with `ψ' = 0`): there are numbers `a` and `c > 0`,
which depend on `P₀` only, such that for `0 ≤ α₀, α₁ ≤ a` the pair of a field `A` with values in
`𝔤^c` lies in `𝔘^c_j(X; α₀, α₁)` if its numbers of `eq:shift-domain` on `X`, at the trivial gauge
field, are at most `c min{α₀, α₁}`. -/
theorem exists_ofCurrent_expMul_mem_pairSpace [NeZero N] (G : GaugeGroup N)
    [CompactSpace G.carrier] [ConnectedSpace G.carrier] (hG : G.LieInput) (R₀ : Lattices.SeqDom)
    (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good) :
    ∃ a c : ℝ, 0 < a ∧ 0 < c ∧ ∀ {C : CubeSystem} (P : PairSpaceParams N C G), C.L = R₀.L →
      P.setting.consts.SameNumbers P₀ → 28 ≤ C.L →
    ∀ {j : ℕ}, j ≤ C.k → ∀ (X : Finset (Site C.size)) {α₀ α₁ : ℝ}, 0 ≤ α₀ → 0 ≤ α₁ → α₀ ≤ a →
      α₁ ≤ a → ∀ {A : Form1 N C.size}, (∀ μ x, A μ x ∈ G.lieC) →
      IsShiftOfSize C.toScales 1 X j P.βd (c * min α₀ α₁) A 0 →
      PairOn.ofCurrent (C.spacing 0 : ℂ) P.setting.hG X (expMul (C.spacing 0 : ℂ) A 1) ∈
        pairSpace P j X α₀ α₁ α₀ := by
  obtain ⟨a, c, ha, -, hc, H⟩ := exists_move_mem_pairSpace G hG R₀ P₀ hP₀
  refine ⟨a, c, ha, hc, fun P hL hP h28 j hj X α₀ α₁ hα₀ hα₁ hα₀a hα₁a A hAl hA ↦ ?_⟩
  rw [← PairOn.trivial_move_eq_ofCurrent]
  refine H P hL hP h28 hα₀ hα₁ hα₀a hα₁a le_rfl (U := 1) (A' := 0)
    { j_le := hj
      rep := isPairSpaceRep_trivial P.Br_nonneg (by positivity) (by positivity) (by positivity)
      derived := ?_
      A_mem := hAl
      ψ_mem := fun _ ↦ GaugeGroup.lie_subset_lieC G.zero_mem_lie
      shift := ?_ }
  · rw [SupportField.toConfig_extend_one_one, PairOn.toConfig_trivial]
    exact P.setting.derived_one j X (by positivity)
  · rwa [SupportField.toConfig_extend_one_one]

variable [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] [ConnectedSpace G.carrier]
  {C : CubeSystem} {P : PairSpaceParams N C G} {P₀ : DerivedConstants P.setting.hG C.L}

/-- **The pair `(e^{i a₀ A}, J(e^{i a₀ A}))` lies in the space of pairs for small `A`** (Core
`lem:cell-energy`; `prop:space-stability`(ii) at the trivial pair): for `α₀, α₁ > 0` and every set
`X` of sites there is a neighbourhood of `0` such that the pairs of its fields `A` with values in
`𝔤^c` lie in `𝔘^c_j(X; α₀, α₁)`. -/
theorem eventually_ofCurrent_expMul_mem_pairSpace (hP₀ : P₀.Good)
    (hP : P.setting.consts.SameNumbers P₀) (hL : 28 ≤ C.L) {j : ℕ} (hj : j ≤ C.k)
    (X : Finset (Site C.size)) {α₀ α₁ : ℝ} (hα₀ : 0 < α₀) (hα₁ : 0 < α₁) :
    ∀ᶠ A in 𝓝 (0 : Form1 N C.size), (∀ μ x, A μ x ∈ G.lieC) →
      PairOn.ofCurrent (C.spacing 0 : ℂ) P.setting.hG X (expMul (C.spacing 0 : ℂ) A 1) ∈
        pairSpace P j X α₀ α₁ α₀ := by
  obtain ⟨a, c, ha, hc, H⟩ :=
    exists_ofCurrent_expMul_mem_pairSpace G P.setting.hG C.seqDom P₀ hP₀
  have h₀ : 0 < min α₀ a := lt_min hα₀ ha
  have h₁ : 0 < min α₁ a := lt_min hα₁ ha
  filter_upwards [eventually_isShiftOfSize_one C.toScales X j P.βd_pos.le
    (mul_pos hc (lt_min h₀ h₁))] with A hA hAl
  exact pairSpace_mono (min_le_left _ _) (min_le_left _ _) (min_le_left _ _) <|
    H P rfl hP hL hj X h₀.le h₁.le (min_le_right _ _) (min_le_right _ _) hAl hA

omit [NeZero N] in
/-- **The image of `e^{iaA}` under a symmetry of the lattice is `e^{i a hA}`**, with the action
`LatticeSymm.fieldEquiv` on the fields. -/
theorem LatticeSymm.act_inv_expMul_one {n : ℕ} [NeZero n] (h : LatticeSymm n) (a : ℂ)
    (A : Form1 N n) : AverageHolo.act h⁻¹.bond (expMul a A 1) =
      expMul a
        (fun μ x ↦ h.fieldEquiv (Matrix (Fin N) (Fin N) ℂ) (fun b ↦ A b.1 b.2) (μ, x)) 1 := by
  funext μ x
  change _ = expU ((Complex.I * a) • h.fieldEquiv (Matrix (Fin N) (Fin N) ℂ) _ (μ, x)) * 1
  rw [h⁻¹.act_bond_apply _ (μ, x), LatticeSymm.imageBond_inv, LatticeSymm.sign_inv,
    LatticeSymm.fieldEquiv_apply, LatticeSymm.bondSign]
  by_cases hs : h.sign (h.perm.symm μ)
  · simp [expMul, hs]
  · simp [expMul, hs, expU_neg]

omit [CompactSpace G.carrier] [ConnectedSpace G.carrier] in
/-- The radius of the polydisc of the charts of the minimal configurations is positive (Core
`thm:background-field`(iii)). -/
theorem PairSpaceParams.zoneRadius_pos (P' : PairSpaceParams N C G) :
    0 < P'.setting.consts.C_d * cubeEps C.seqDom P'.setting.pair := by
  have := P'.setting.consts.one_le_C_d
  have := P'.setting.consts.C_d'_pos
  have := P'.setting.consts.aV1'_pos
  unfold cubeEps
  positivity

omit [CompactSpace G.carrier] [ConnectedSpace G.carrier] in
/-- **The image of the field of a chart under a symmetry of the lattice tends to `0` with the data**
(Core `thm:background-field`(iii), `lem:cell-energy`, "The kernel of the cell"): the configuration
`h⁻¹ U_j(e^{iB})` is `e^{i a₀ hℋ(B)}` (`LatticeSymm.act_inv_expMul_one`, `cast_zoneE_eq_expMul`),
with `hℋ(B) → 0` for `B → 0`. -/
theorem tendsto_fieldEquiv_zoneForm {Z : Set (Tor (Lattices.ellT C.seqDom.L C.seqDom.mT))} {m : ℕ}
    {hm : m ≤ C.seqDom.k} (c : ZoneChart C.seqDom P.setting.pair Z m hm) (h : LatticeSymm C.size) :
    Tendsto (fun B : LBond (zoneT C.seqDom P.setting.pair Z m hm) → G.lieCSubmodule P.setting.hG ↦
      (fun μ x ↦ h.fieldEquiv (Matrix (Fin N) (Fin N) ℂ)
        (fun b ↦ zoneForm c (dataL P.setting.hG _ B) b.1 b.2) (μ, x) : Form1 N C.size))
      (𝓝 0) (𝓝 0) := by
  have hr := P.zoneRadius_pos
  -- the field `ℋ(B)` of the chart tends to `0`
  have hlim : Tendsto (fun B : LBond (zoneT C.seqDom P.setting.pair Z m hm) →
      G.lieCSubmodule P.setting.hG ↦ zoneForm c (dataL P.setting.hG _ B)) (𝓝 0) (𝓝 0) := by
    have h := ((zoneH_analyticAt c (B := dataL P.setting.hG _ 0) (by simpa using hr)
      fun _ ↦ Subtype.mem _).continuousAt.comp
        (dataL P.setting.hG _).continuous.continuousAt).tendsto
    have h0 : zoneH c (dataL P.setting.hG _ 0) = 0 := by rw [map_zero]; exact c.move.1
    simp only [Function.comp_apply, h0] at h
    refine tendsto_pi_nhds.2 fun μ ↦ tendsto_pi_nhds.2 fun x ↦ ?_
    simp only [zoneForm, Form1.cast_apply_eq]
    exact tendsto_pi_nhds.1 (tendsto_pi_nhds.1 h μ) _
  -- and so does its image under `h`
  have hact : Tendsto (fun A : Form1 N C.size ↦ (fun μ x ↦
      h.fieldEquiv (Matrix (Fin N) (Fin N) ℂ) (fun b ↦ A b.1 b.2) (μ, x) : Form1 N C.size))
      (𝓝 0) (𝓝 0) := by
    refine Continuous.tendsto' ?_ _ _ ?_
    · exact continuous_pi fun μ ↦ continuous_pi fun x ↦ (continuous_apply (μ, x)).comp
        ((h.fieldEquiv _).continuous.comp (by fun_prop))
    · funext μ x
      exact congrFun (map_zero (h.fieldEquiv (Matrix (Fin N) (Fin N) ℂ))) (μ, x)
  exact hact.comp hlim

/-- **The images of the minimal configurations under the symmetries of the lattice lie in the spaces
of pairs near the trivial data** (Core `lem:cell-energy`, "The kernel of the cell"): for a chart of
the minimal configurations of a sequence, a symmetry `h` of the lattice and `B` near `0` with values
in `𝔤^c`, the pair of `h⁻¹ U_j(e^{iB})` on `X` lies in `𝔘^c_j(X; α₀, α₁)`.  Near the trivial field
the spaces contain all small fields, so their covariance is not needed. -/
theorem eventually_ofCurrent_act_zoneE_mem_pairSpace (hP₀ : P₀.Good)
    (hP : P.setting.consts.SameNumbers P₀) (hL : 28 ≤ C.L) {j : ℕ} (hj : j ≤ C.k)
    {Z : Set (Tor (Lattices.ellT C.seqDom.L C.seqDom.mT))} {m : ℕ} {hm : m ≤ C.seqDom.k}
    (c : ZoneChart C.seqDom P.setting.pair Z m hm) (h : LatticeSymm C.size)
    (X : Finset (Site C.size)) {α₀ α₁ : ℝ} (hα₀ : 0 < α₀) (hα₁ : 0 < α₁) :
    ∀ᶠ B in 𝓝 (0 : LBond (zoneT C.seqDom P.setting.pair Z m hm) → G.lieCSubmodule P.setting.hG),
      PairOn.ofCurrent (C.spacing 0 : ℂ) P.setting.hG X (AverageHolo.act h⁻¹.bond
          ((zoneE c (dataL P.setting.hG _ B)).cast C.size_eq_N0.symm)) ∈
        pairSpace P j X α₀ α₁ α₀ := by
  have hr := P.zoneRadius_pos
  filter_upwards [(tendsto_fieldEquiv_zoneForm c h).eventually
    (eventually_ofCurrent_expMul_mem_pairSpace hP₀ hP hL hj X hα₀ hα₁),
    Metric.ball_mem_nhds 0 hr] with B hB hBr
  rw [cast_zoneE_eq_expMul, h.act_inv_expMul_one]
  refine hB fun μ x ↦ ?_
  have hmem := zoneForm_mem_lieC c (B := dataL P.setting.hG _ B) (fun b ↦ (B b).2)
    ((norm_dataL P.setting.hG _ B).trans_lt (by simpa using hBr))
  simp only [LatticeSymm.fieldEquiv_apply]
  exact (G.lieCSubmodule P.setting.hG).smul_of_tower_mem _ (hmem _ _)

/-- **The pairs of the minimal configurations lie in the spaces of pairs near the trivial data**
(Core `lem:cell-energy`, "The kernel of the cell"; `prop:near-derivatives`(v)): for a chart of
the minimal configurations of a sequence and `B` near `0` with values in `𝔤^c`, the pair of
`U_j(e^{iB})` on `X` lies in `𝔘^c_j(X; α₀, α₁)`. -/
theorem eventually_ofCurrent_zoneE_mem_pairSpace (hP₀ : P₀.Good)
    (hP : P.setting.consts.SameNumbers P₀) (hL : 28 ≤ C.L) {j : ℕ} (hj : j ≤ C.k)
    {Z : Set (Tor (Lattices.ellT C.seqDom.L C.seqDom.mT))} {m : ℕ} {hm : m ≤ C.seqDom.k}
    (c : ZoneChart C.seqDom P.setting.pair Z m hm) (X : Finset (Site C.size)) {α₀ α₁ : ℝ}
    (hα₀ : 0 < α₀) (hα₁ : 0 < α₁) :
    ∀ᶠ B in 𝓝 (0 : LBond (zoneT C.seqDom P.setting.pair Z m hm) → G.lieCSubmodule P.setting.hG),
      PairOn.ofCurrent (C.spacing 0 : ℂ) P.setting.hG X
          ((zoneE c (dataL P.setting.hG _ B)).cast C.size_eq_N0.symm) ∈
        pairSpace P j X α₀ α₁ α₀ := by
  simpa only [inv_one, LatticeSymm.act_one] using
    eventually_ofCurrent_act_zoneE_mem_pairSpace hP₀ hP hL hj c 1 X hα₀ hα₁

namespace RegularFamily

variable {j : ℕ} {hj : j ≤ C.k} {E : RegularFamily N (C.pi j hj) (C.cells j hj)}
  {α₀ α₁ E₀ κ : ℝ}

/-- **A regular term is holomorphic at a holomorphic family of small fields** (Core
`def:regular-terms`(i), `lem:cell-energy`): for a family `w ↦ A w` of fields with values in `𝔤^c`,
holomorphic at `v` with `A v = 0`, the term at the pair of `e^{i a₀ A w}` is holomorphic at `v`. -/
theorem IsRegular.analyticAt_term_expMul_comp {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [FiniteDimensional ℂ V]
    (hE : E.IsRegular G (fun X ↦ pairSpace P j ((C.pi j hj).unionSites X) α₀ α₁ α₀) E₀ κ)
    (hP₀ : P₀.Good) (hP : P.setting.consts.SameNumbers P₀) (hL : 28 ≤ C.L) (hα₀ : 0 < α₀)
    (hα₁ : 0 < α₁) {X : Finset (C.pi j hj).Idx} (hX : X ∈ Cubes.domains (C.pi j hj).num)
    {z : (C.cells j hj).Idx} (hz : z ∈ (C.cells j hj).pointsIn ((C.pi j hj).unionSites X))
    {A : V → Form1 N C.size} {v : V} (hA : AnalyticAt ℂ A v)
    (hA₀ : A v = 0) (hmem : ∀ w μ x, A w μ x ∈ G.lieC) :
    AnalyticAt ℂ (fun w ↦ E X (PairOn.ofCurrent (C.spacing 0 : ℂ) P.setting.hG
      ((C.pi j hj).unionSites X) (expMul (C.spacing 0 : ℂ) (A w) 1)) z) v := by
  have hU : ∀ w, ∀ μ x, expMul (C.spacing 0 : ℂ) (A w) 1 μ x ∈ G.complexified := fun w ↦
    expMul_mem_complexified P.setting.hG (fun _ _ ↦ G.complexified.one_mem) (hmem w)
  have hlim : Tendsto A (𝓝 v) (𝓝 0) := hA₀ ▸ hA.continuousAt.tendsto
  have hnear := (hlim.eventually (eventually_ofCurrent_expMul_mem_pairSpace hP₀ hP hL hj
    ((C.pi j hj).unionSites X) hα₀ hα₁)).and hA.eventually_analyticAt
  obtain ⟨W, hW, hWo, hWv⟩ := eventually_nhds_iff.1 hnear
  refine ((hE.holomorphicNear X hX z hz).holomorphicOn.differentiableOn_comp (U := W)
    (fun w hw ↦ ?_) fun w hw ↦ ⟨(hW w hw).1 (hmem w),
      PairOn.memComplexified_ofCurrent _ _ (hU w)⟩).analyticAt_of_finiteDimensional
      (hWo.mem_nhds hWv)
  have hAw (μ : Fin 4) (x : Site C.size) : AnalyticAt ℂ (fun w ↦ A w μ x) w :=
    analyticAt_pi_iff.1 (analyticAt_pi_iff.1 (hW w hw).2 μ) x
  exact (PairOn.analyticAt_toAmbient_ofCurrent _ _ _ (expMul_family_analyticAt _ (fun _ ↦ 1)
    A (fun _ _ ↦ analyticAt_const) hAw)).differentiableAt.differentiableWithinAt

/-- **A regular term is holomorphic at the trivial field along the line `s ↦ e^{i a₀ s A}`**, for
a field `A` with values in `𝔤^c` (Core `def:regular-terms`(i), `lem:cell-energy`). -/
theorem IsRegular.analyticAt_term_expMul
    (hE : E.IsRegular G (fun X ↦ pairSpace P j ((C.pi j hj).unionSites X) α₀ α₁ α₀) E₀ κ)
    (hP₀ : P₀.Good) (hP : P.setting.consts.SameNumbers P₀) (hL : 28 ≤ C.L) (hα₀ : 0 < α₀)
    (hα₁ : 0 < α₁) {X : Finset (C.pi j hj).Idx} (hX : X ∈ Cubes.domains (C.pi j hj).num)
    {z : (C.cells j hj).Idx} (hz : z ∈ (C.cells j hj).pointsIn ((C.pi j hj).unionSites X))
    {A : Form1 N C.size} (hA : ∀ μ x, A μ x ∈ G.lieC) :
    AnalyticAt ℂ (fun s : ℂ ↦ E X (PairOn.ofCurrent (C.spacing 0 : ℂ) P.setting.hG
      ((C.pi j hj).unionSites X) (expMul (C.spacing 0 : ℂ) (s • A) 1)) z) 0 :=
  hE.analyticAt_term_expMul_comp hP₀ hP hL hα₀ hα₁ hX hz
    (analyticAt_id.smul analyticAt_const) (zero_smul _ _)
    fun s μ x ↦ (G.lieCSubmodule P.setting.hG).smul_mem s (hA μ x)

/-- **The sum of a cell is holomorphic at a holomorphic family of small fields** (Core
`lem:cell-energy`): for a family `w ↦ A w` of fields with values in `𝔤^c`, holomorphic at `v`
with `A v = 0`, the sum of a cell at `e^{i a₀ A w}` is holomorphic at `v`. -/
theorem IsRegular.analyticAt_cellSum_expMul_comp {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    (hE : E.IsRegular G (fun X ↦ pairSpace P j ((C.pi j hj).unionSites X) α₀ α₁ α₀) E₀ κ)
    (hP₀ : P₀.Good) (hP : P.setting.consts.SameNumbers P₀) (hL : 28 ≤ C.L) (hα₀ : 0 < α₀)
    (hα₁ : 0 < α₁) (β : ℝ) (Q S : Finset (Site C.size)) {A : V → Form1 N C.size} {v : V}
    (hA : AnalyticAt ℂ A v) (hA₀ : A v = 0)
    (hmem : ∀ w μ x, A w μ x ∈ G.lieC) :
    AnalyticAt ℂ (fun w ↦ E.cellSum (C.spacing 0) P.setting.hG β Q S
      (expMul (C.spacing 0 : ℂ) (A w) 1)) v := by
  refine Finset.analyticAt_fun_sum _ fun z _ ↦ AnalyticAt.sub
    (Finset.analyticAt_fun_sum _ fun X hX ↦ ?_) (analyticAt_const.mul <|
      Finset.analyticAt_fun_sum _ fun x _ ↦ Finset.analyticAt_fun_sum _ fun μ _ ↦
        Finset.analyticAt_fun_sum _ fun ν _ ↦ ?_)
  · obtain ⟨hX, hz, -⟩ := Finset.mem_filter.1 hX
    exact hE.analyticAt_term_expMul_comp hP₀ hP hL hα₀ hα₁ hX hz hA hA₀ hmem
  · split_ifs
    · exact analyticAt_const.mul <| AnalyticAt.comp
        (g := fun A : Form1 N C.size ↦ actionTerm (expMul (C.spacing 0 : ℂ) A 1) μ ν x)
        (analyticAt_actionTerm_expMul _ _ _ _ _ _) hA
    · exact analyticAt_const

/-- **The sum of a cell is holomorphic at the trivial field along the line `s ↦ e^{i a₀ s A}`**
(Core `lem:cell-energy`): the energy `𝔈_□(F̂)` is the second derivative of a holomorphic
function. -/
theorem IsRegular.analyticAt_cellSum_expMul
    (hE : E.IsRegular G (fun X ↦ pairSpace P j ((C.pi j hj).unionSites X) α₀ α₁ α₀) E₀ κ)
    (hP₀ : P₀.Good) (hP : P.setting.consts.SameNumbers P₀) (hL : 28 ≤ C.L) (hα₀ : 0 < α₀)
    (hα₁ : 0 < α₁) (β : ℝ) (Q S : Finset (Site C.size)) {A : Form1 N C.size}
    (hA : ∀ μ x, A μ x ∈ G.lieC) :
    AnalyticAt ℂ (fun s : ℂ ↦ E.cellSum (C.spacing 0) P.setting.hG β Q S
      (expMul (C.spacing 0 : ℂ) (s • A) 1)) 0 :=
  hE.analyticAt_cellSum_expMul_comp hP₀ hP hL hα₀ hα₁ β Q S
    (analyticAt_id.smul analyticAt_const) (zero_smul _ _)
    fun s μ x ↦ (G.lieCSubmodule P.setting.hG).smul_mem s (hA μ x)

/-- **The energy of an affine field in a cell is a complex derivative** (Core `lem:cell-energy`,
`eq:cell-energy`): it is defined with the real parameter `s` of the line `s ↦ e^{i a₀ s L^{F̂}}`,
and is the second derivative in the complex parameter. -/
theorem IsRegular.cellEnergy_eq_iteratedDeriv
    (hE : E.IsRegular G (fun X ↦ pairSpace P j ((C.pi j hj).unionSites X) α₀ α₁ α₀) E₀ κ)
    (hP₀ : P₀.Good) (hP : P.setting.consts.SameNumbers P₀) (hL : 28 ≤ C.L) (hα₀ : 0 < α₀)
    (hα₁ : 0 < α₁) (β : ℝ) (Q S : Finset (Site C.size)) (x₀ : Site C.size)
    {F : Fin 4 → Fin 4 → Matrix (Fin N) (Fin N) ℂ} (hF : ∀ κ' ν, F κ' ν ∈ G.lie) :
    E.cellEnergy (C.spacing 0) P.setting.hG β Q S x₀ F =
      iteratedDeriv 2 (fun s : ℂ ↦ E.cellSum (C.spacing 0) P.setting.hG β Q S
        (expMul (C.spacing 0 : ℂ) (s • constCurvatureForm (C.spacing 0) x₀ F) 1)) 0 := by
  have h := hE.analyticAt_cellSum_expMul hP₀ hP hL hα₀ hα₁ β Q S fun μ x ↦
    GaugeGroup.lie_subset_lieC (constCurvatureForm_mem_lie (a := C.spacing 0) (x₀ := x₀)
      P.setting.hG hF μ x)
  rw [← Complex.ofReal_zero] at h
  rw [cellEnergy, h.contDiffAt.iteratedDeriv_comp_ofReal, Complex.ofReal_zero]

end RegularFamily

end WilsonLoop

end CoreLean
