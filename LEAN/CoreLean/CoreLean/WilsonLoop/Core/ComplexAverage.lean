module

public import CoreLean.P3B26a
public import CoreLean.WilsonLoop.Core.MovedAverageLevels
public import CoreLean.WilsonLoop.Core.JacobianLevelLocality
public import CoreLean.WilsonLoop.Core.StepMoveField
public import CoreLean.WilsonLoop.Lattice.ConfigCastMove
public import CoreLean.WilsonLoop.Lattice.Form1RestrictOnValues

/-!
# The averages of a configuration near a gauge field as a holomorphic exponential

For a gauge field `U` with small plaquettes and a small form `X` with values in `𝔤^c`, Core
`prop:relative-average-order`(vi) gives `M^n(e^{iX}U)(b) = e^{iB(b)} M^n(U)(b)` with `B(b)` of the
size of `X`.  Core `prop:box-denominator` ("The extension") uses more of `B`: it has values in
`𝔤^c`, and it is holomorphic in `X`.  This file defines `B` by the logarithm and proves both.

## Main definitions

* `CoreLean.WilsonLoop.Scales.complexAverage`: the average `M^n` of a configuration with values in
  `GL_N(ℂ)`, with the series of the logarithm.
* `CoreLean.WilsonLoop.Scales.averageExponent`: the exponent `B` of `M^n(e^{iX}U)` relative to
  `M^n(U)`.
* `CoreLean.Config.restrictOn`: a configuration on the bonds in a set, continued by `1`.
* `CoreLean.WilsonLoop.Scales.IsAverageDefined`: the average of a configuration is defined at a
  bond.

## Main statements

* `CoreLean.WilsonLoop.Scales.complexAverage_congr`: the locality of the average.
* `CoreLean.WilsonLoop.Scales.IsAverageDefined.analyticAt`: the average is holomorphic in the values
  on the bonds of the two blocks, where it is defined.
* `CoreLean.WilsonLoop.exists_fieldAverage_eq_complexAverage`: at a gauge field with small
  plaquettes the average of the configuration is the average `fieldAverage` of the field.
* `CoreLean.WilsonLoop.exists_isAverageExponent`: the exponent has the size of `X`, values in `𝔤^c`,
  and is holomorphic in `X`.

## Implementation notes

* `complexAverage` is total.  It is the iterated average of the Core where the transports and the
  loops which enter it on every scale are in the open charts of the group mean, upstream's condition
  `SFCov.QGood1`.  As the average reads the configuration on the bonds of the two blocks of the bond
  only, `IsAverageDefined` states the condition for the configuration on these bonds, continued by
  `1`.
* The hypotheses are on the bonds of the two blocks of the bond, and the constants do not depend on
  `n` or on the lattice.  Upstream's theorems (`levels_moved_deviation_lieC`, `levels_QGood1`) take
  forms with values in `𝔤^c` which are small at every bond; they are applied to the restriction of
  `X` to the bonds of the blocks, which does not change the average.
* Upstream's cone conditions ask for lattices with at least `4h + 4` sites per side at every level,
  the last one included, which is `m_𝕋 ≥ 2`.  A system of cubes has this
  (`CubeSystem.eM_le_mT`).

## References

* Core, `prop:relative-average-order`, `def:average`, `lem:average`(ii), `lem:average-domain`;
  `prop:box-denominator` ("The extension").
-/

@[expose] public section

open Finset Matrix NormedSpace

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open MultiscaleAverages LevelsBridge AverageHolo

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ
local notation "loga" => (fun W : GLN => LogM (W : Mat))

/-- The configuration `U` on the bonds with both ends in `X`, continued by `1`. -/
def _root_.CoreLean.Config.restrictOn {n : ℕ} [NeZero n] (X : Finset (Site n))
    (U : Config N n) : Config N n :=
  fun μ x ↦ if (μ, x) ∈ bondsIn X then U μ x else 1

/-- The restriction agrees with the configuration on the bonds in `X`. -/
theorem _root_.CoreLean.Config.eqOnBondsIn_restrictOn {n : ℕ} [NeZero n] (X : Finset (Site n))
    (U : Config N n) : EqOnBondsIn X (U.restrictOn X) U :=
  fun _ hb ↦ ite_eq_left hb

namespace Scales

variable (S : Scales) (n : ℕ) (hn : n ≤ S.k)

/-- **The average `M^n(𝐔)` of a configuration** with values in `GL_N(ℂ)` (Core, `def:average`), with
the series of the logarithm in the place of the logarithm of the ball: the holomorphic average. -/
def complexAverage (U : Config N S.size) : Config N (S.cellNum n) := fun μ y ↦
  Mpow S.blockRadius S.mT S.k (fun _ ↦ True) loga (U.cast S.size_eq_nn) n μ
    (y.cast (Scales.cellNum_eq_nn hn))

/-- **The exponent of the average of `e^{iX}U`** relative to that of `U`:
`B = -i log(M^n(e^{iX}U) M^n(U)⁻¹)` (Core, `prop:relative-average-order`(vi)). -/
def averageExponent (U : Config N S.size) (X : Form1 N S.size)
    (b : Fin 4 × Site (S.cellNum n)) : Mat :=
  -Complex.I • LogM ((S.complexAverage n hn (moveC U X) b.1 b.2 *
    (S.complexAverage n hn U b.1 b.2)⁻¹ : GLN) : Mat)

variable {S n hn}

/-- **The average at a bond reads the configuration on the bonds of its two blocks** (Core,
`lem:average`(ii)). -/
theorem complexAverage_congr {b : Fin 4 × Site (S.cellNum n)} {U U' : Config N S.size}
    (h : EqOnBondsIn (S.bondCells hn b) U U') :
    S.complexAverage n hn U b.1 b.2 = S.complexAverage n hn U' b.1 b.2 :=
  Mpow_apply_congr_of_isUnion _ _ hn (S.isUnion_bondCells hn b) h le_rfl b.1 b.2
    (S.centre_mem_bondCells_left hn b) (S.centre_mem_bondCells_right hn b)

/-- The average of `e^{iX}U` at a bond reads `X` on the bonds of the two blocks. -/
theorem complexAverage_moveC_restrictOn (U : Config N S.size) (X : Form1 N S.size)
    (b : Fin 4 × Site (S.cellNum n)) :
    S.complexAverage n hn (moveC U (Form1.restrictOn (· ∈ S.bondCells hn b) X)) b.1 b.2 =
      S.complexAverage n hn (moveC U X) b.1 b.2 :=
  complexAverage_congr fun c hc ↦ by
    simp only [moveC]
    rw [Form1.restrictOn_apply_of_mem _ (mem_bondsIn.1 hc)]

/-- **The average `M^n(𝐔)` is defined at the bond `c` of `T^{(n)}`** (Core, `def:average`,
`lem:average-domain`): on every scale the transports and the loops of the averages which enter it
are in the open charts of the group mean (`SFCov.QGood1`), for the configuration on the two blocks
of `c`. -/
def IsAverageDefined (S : Scales) (n : ℕ) (hn : n ≤ S.k) (U : Config N S.size)
    (c : Fin 4 × Site (S.cellNum n)) : Prop :=
  SFCov.QGood1 S.blockRadius S.mT S.k ((U.restrictOn (S.bondCells hn c)).cast S.size_eq_nn) n c.1
    (c.2.cast (cellNum_eq_nn hn))

/-- **The average is holomorphic in the configuration on the two blocks of the bond**, where it is
defined. -/
theorem IsAverageDefined.analyticAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {hn : n ≤ S.k} {U : E → Config N S.size} {e₀ : E} {c : Fin 4 × Site (S.cellNum n)}
    (h : S.IsAverageDefined n hn (U e₀) c)
    (hU : ∀ b ∈ bondsIn (S.bondCells hn c), AnalyticAt ℂ (fun e ↦ (U e b.1 b.2 : Mat)) e₀) :
    AnalyticAt ℂ (fun e ↦ (S.complexAverage n hn (U e) c.1 c.2 : Mat)) e₀ := by
  have hsize : ∀ l, l < S.k → 4 * S.blockRadius + 4 ≤ nn S.blockRadius S.mT S.k l := fun l hl ↦ by
    have h := S.two_mul_L_add_two_le (i := l + 1) hl
    have := S.L_pos
    rw [cellNum_eq_nn hl, S.L_eq_two_mul_blockRadius_add_one] at h
    rw [nn_succ _ _ _ _ hl]
    nlinarith
  have hU' : ∀ μ z, AnalyticAt ℂ
      (fun e ↦ ((((U e).restrictOn (S.bondCells hn c)).cast S.size_eq_nn μ z : GLN) : Mat)) e₀ := by
    intro μ z
    simp only [Config.cast_apply, Config.restrictOn]
    split_ifs with hb
    · exact hU _ hb
    · exact analyticAt_const
  refine (SFAnalytic.Mpow_analyticAt_active _ hU' hsize n hn c.1 _ h).congr (.of_forall fun e ↦ ?_)
  exact congrArg Units.val (complexAverage_congr (Config.eqOnBondsIn_restrictOn _ (U e)))

end Scales

variable {G : GaugeGroup N}

/-- **The average of a gauge field with small plaquettes** (Core, `def:average`,
`lem:average-domain`(ii)): there is `c > 0`, depending on `G`, `r` and `L`, such that at a bond `b`
of `T^{(n)}` on whose blocks the plaquettes of `U` are at most `α (a₀/a_n)²`, `0 ≤ α ≤ c`, the
average of the configuration of `U` is `fieldAverage`. -/
theorem exists_fieldAverage_eq_complexAverage [NeZero N] [CompactSpace G.carrier] {r : ℝ}
    (hr : G.IsLogRadius r) {h : ℕ} (hh : 1 ≤ h) :
    ∃ c > (0 : ℝ), ∀ {S : Scales}, S.blockRadius = h → ∀ {n : ℕ} {hn : n ≤ S.k}
      {U : GField G S.size} {b : Fin 4 × Site (S.cellNum n)} {α : ℝ}, 0 ≤ α → α ≤ c →
      S.PlaqLeOnBlocks hn b U α → ((fieldAverage S hr n hn U b.1 b.2 : G.carrier) : GLN) =
        S.complexAverage n hn U.toConfig b.1 b.2 := by
  obtain ⟨c, hc, H⟩ := exists_fieldAverage_eq_Mpow_LogM_of_move G hr hh
  refine ⟨c, hc, fun {S} hS {n hn U b α} hα hαc hU ↦ ?_⟩
  rw [H hS hn b (X := 0) (moveC_zero _).symm hα hαc le_rfl hc.le hU (.zero le_rfl b),
    GField.toConfig_cast]
  rfl

/-- **The properties of the exponent of the averages of `e^{iX}U`** at a bond `b` of `T^{(n)}`
(Core, `prop:relative-average-order`(vi)) with the bound `s`:
`M^n(e^{iX}U)(b) = e^{iB} M^n(U)(b)` with `‖B‖ ≤ s`, `B ∈ 𝔤^c`, and `B` is holomorphic in the form
near `X`. -/
structure IsAverageExponent (G : GaugeGroup N) (S : Scales) (n : ℕ) (hn : n ≤ S.k)
    (U : Config N S.size) (X : Form1 N S.size) (b : Fin 4 × Site (S.cellNum n)) (s : ℝ) :
    Prop where
  complexAverage_eq : S.complexAverage n hn (moveC U X) b.1 b.2 =
    expU (Complex.I • S.averageExponent n hn U X b) * S.complexAverage n hn U b.1 b.2
  norm_le : ‖S.averageExponent n hn U X b‖ ≤ s
  mem_lieC : S.averageExponent n hn U X b ∈ G.lieC
  analyticAt : AnalyticAt ℂ (fun X ↦ S.averageExponent n hn U X b) X

/-! ### The restriction of a form to the bonds of the blocks -/

section Restrict

variable {S : Scales} {n : ℕ} {hn : n ≤ S.k} {X : Form1 N S.size} {b : Fin 4 × Site (S.cellNum n)}

/-- The restriction to the bonds of the blocks has its values in `𝔤^c` at every bond. -/
private theorem cast_restrictOn_mem_lieC
    (hX : ∀ c ∈ bondsIn (S.bondCells hn b), X c.1 c.2 ∈ G.lieC) (ρ) (z) :
    Form1.cast S.size_eq_nn (Form1.restrictOn (· ∈ S.bondCells hn b) X) ρ z ∈ G.lieC := by
  rw [Form1.cast_apply_eq]
  exact Form1.ValuedIn.restrictOn_apply_mem
    (fun ν x hx hx' ↦ hX (ν, x) (mem_bondsIn.2 ⟨hx, hx'⟩))
    (GaugeGroup.lie_subset_lieC G.zero_mem_lie) _ _

/-- The restriction to the bonds of the blocks is small at every bond. -/
private theorem norm_cast_restrictOn_lt {t t' : ℝ} (hX : S.NormLeOnBlocks hn b X t) (ht : t < t') :
    ‖Form1.cast S.size_eq_nn (Form1.restrictOn (· ∈ S.bondCells hn b) X)‖ <
      t' * (((2 * S.blockRadius + 1 : ℕ) : ℝ) ^ n)⁻¹ := by
  have ht₀ : 0 ≤ t := hX.nonneg
  have hL : (0 : ℝ) < ((2 * S.blockRadius + 1 : ℕ) : ℝ) ^ n := by positivity
  have h : ∀ ρ z, ‖Form1.restrictOn (· ∈ S.bondCells hn b) X ρ z‖ ≤
      t * (((2 * S.blockRadius + 1 : ℕ) : ℝ) ^ n)⁻¹ :=
    Form1.norm_restrictOn_apply_le (by positivity) fun c hc ↦ by
      rw [← div_eq_mul_inv, le_div_iff₀' hL, ← S.L_eq_two_mul_blockRadius_add_one]
      exact hX c.1 c.2 hc.1 hc.2
  rw [Form1.norm_cast]
  exact ((pi_norm_le_iff_of_nonneg (by positivity)).2 fun ρ ↦
    (pi_norm_le_iff_of_nonneg (by positivity)).2 (h ρ)).trans_lt
      (mul_lt_mul_of_pos_right ht (inv_pos.2 hL))

/-- The configuration `e^{iX}U` restricted to the bonds of the blocks is `e^{iX'}U'` with the
restrictions of `X` and of `U`. -/
private theorem restrictOn_moveC (U : GField G S.size) :
    (moveC U.toConfig X).restrictOn (S.bondCells hn b) =
      moveC ((SupportField.restrict (S.bondCells hn b) U).extend 1).toConfig
        (Form1.restrictOn (· ∈ S.bondCells hn b) X) := by
  funext μ x
  by_cases h : (μ, x) ∈ bondsIn (S.bondCells hn b)
  · rw [Config.restrictOn, ite_eq_left h, moveC, moveC,
      Form1.restrictOn_apply_of_mem _ (mem_bondsIn.1 h)]
    exact congrArg _ (congrArg Subtype.val
      (SupportField.extend_of_mem 1 (SupportField.restrict (S.bondCells hn b) U) h).symm)
  · rw [Config.restrictOn, ite_eq_right h, moveC,
      Form1.restrictOn_apply_of_notMem _ fun h' ↦ h (mem_bondsIn.2 h'), GField.toConfig,
      SupportField.extend_of_notMem _ _ h]
    simp [expU]

/-- The restriction of a gauge field to the bonds of the blocks, continued by `1`, has there the
plaquettes of the field. -/
private theorem Scales.PlaqLeOnBlocks.extend_restrict {U : GField G S.size} {α : ℝ}
    (hU : S.PlaqLeOnBlocks hn b U α) :
    S.PlaqLeOnBlocks hn b ((SupportField.restrict (S.bondCells hn b) U).extend 1) α := by
  intro x ν κ h
  have e := SupportField.eqOnBondsIn_extend 1 U (SupportField.restrict (S.bondCells hn b) U)
  rw [SupportField.extend_restrict] at e
  have e' : plaqDev ((SupportField.restrict (S.bondCells hn b) U).extend 1) (x, ν, κ) =
      plaqDev U (x, ν, κ) := plaqDev_congr (p := (x, ν, κ)) (e.mono h)
  exact (congrArg (fun t : NNReal ↦ (t : ℝ) * ((S.L : ℝ) ^ 2) ^ n) e').trans_le (hU x ν κ h)

end Restrict

/-! ### The exponent -/

variable [NeZero N]

/-- The average of `e^{iX}U` is `e^{iB}M^n(U)` with `B` in `𝔤^c` (upstream's
`levels_moved_deviation_lieC` at the restriction of `X`). -/
private theorem exists_complexAverage_moveC_eq (hG : IsClosed G.mats) {h : ℕ} (hh : 1 ≤ h) :
    ∃ c > (0 : ℝ), ∃ K ≥ (0 : ℝ), ∀ {S : Scales}, S.blockRadius = h → 2 ≤ S.mT →
      ∀ {n : ℕ} {hn : n ≤ S.k} {U : GField G S.size} {X : Form1 N S.size}
        {b : Fin 4 × Site (S.cellNum n)} {α t t' : ℝ}, 0 ≤ α → α ≤ c → t < t' → t' ≤ c →
      S.PlaqLeOnBlocks hn b U α → (∀ c ∈ bondsIn (S.bondCells hn b), X c.1 c.2 ∈ G.lieC) →
      S.NormLeOnBlocks hn b X t → ∃ B ∈ G.lieC, S.complexAverage n hn (moveC U.toConfig X) b.1 b.2 =
        expU (Complex.I • B) * S.complexAverage n hn U.toConfig b.1 b.2 ∧ ‖B‖ ≤ K * t' := by
  obtain ⟨c, K, hc, hK, H⟩ :=
    RetainedRegionalRegularAverages.levels_moved_deviation_lieC G hG h hh
  refine ⟨c, hc, K, hK, ?_⟩
  rintro S rfl hmT n hn U X ⟨μ, y⟩ α t t' hα hαc ht htc hU hXl hX
  obtain ⟨B, hB, hE, hBn⟩ := H S.mT S.k n μ hn (WalkLocal.nn_ge_of S.torusSeqDom S.three_le_L hmT)
    (fun σ ↦ ((y σ).val : ℤ)) _ _ α t' (GField.isGField_toConfig (U.cast S.size_eq_nn)) hα
    (hX.nonneg.trans_lt ht) hαc htc (fun ν κ x _ ↦ hU.plaqLeOnRegion ν κ x)
    (cast_restrictOn_mem_lieC hXl) (norm_cast_restrictOn_lt hX ht)
  rw [S.baseOf_val_self hn y, GField.toConfig_cast, ← moveC_cast] at hE
  exact ⟨B, hB, (Scales.complexAverage_moveC_restrictOn U.toConfig X (μ, y)).symm.trans hE, hBn⟩

/-- The average of `e^{iX}U` is holomorphic in `X` (upstream's `levels_QGood1` at the restriction
of `X`). -/
private theorem exists_analyticAt_complexAverage_moveC (hG : IsClosed G.mats) {h : ℕ}
    (hh : 1 ≤ h) :
    ∃ c > (0 : ℝ), ∀ {S : Scales}, S.blockRadius = h → 2 ≤ S.mT →
      ∀ {n : ℕ} {hn : n ≤ S.k} {U : GField G S.size} {X : Form1 N S.size}
        {b : Fin 4 × Site (S.cellNum n)} {α t : ℝ}, 0 ≤ α → α ≤ c → t < c →
      S.PlaqLeOnBlocks hn b U α → (∀ c ∈ bondsIn (S.bondCells hn b), X c.1 c.2 ∈ G.lieC) →
      S.NormLeOnBlocks hn b X t → AnalyticAt ℂ (fun X ↦
        ((S.complexAverage n hn (moveC U.toConfig X) b.1 b.2 : GLN) : Mat)) X := by
  obtain ⟨c, hc, H⟩ := RetainedRegionalRegularAverages.levels_QGood1 G hG h hh
  refine ⟨c, hc, ?_⟩
  rintro S rfl hmT n hn U X ⟨μ, y⟩ α t hα hαc htc hU hXl hX
  have hQ := H S.mT S.k n μ hn (WalkLocal.nn_ge_of S.torusSeqDom S.three_le_L hmT)
    (fun σ ↦ ((y σ).val : ℤ)) _ _ α c (GField.isGField_toConfig
      (((SupportField.restrict (S.bondCells hn (μ, y)) U).extend 1).cast S.size_eq_nn)) hα hc hαc
    le_rfl (fun ν κ x _ ↦ hU.extend_restrict.plaqLeOnRegion ν κ x) (cast_restrictOn_mem_lieC hXl)
    (norm_cast_restrictOn_lt hX htc)
  rw [S.baseOf_val_self hn y, GField.toConfig_cast, ← moveC_cast, ← restrictOn_moveC] at hQ
  refine Scales.IsAverageDefined.analyticAt (c := (μ, y)) hQ fun c _ ↦ ?_
  simp only [moveC, Units.val_mul, expU_val]
  exact ((NormedSpace.exp_analytic (𝕂 := ℂ) _).comp_of_eq (AnalyticAt.fun_const_smul
    (c := Complex.I) (((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Site S.size ↦ Mat) c.2).comp
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 4 ↦ Site S.size → Mat)
        c.1)).analyticAt X)) rfl).mul analyticAt_const

/-- **The averages of `e^{iX}U` are `e^{iB}M^n(U)` with `B` holomorphic in `X`** (Core,
`prop:relative-average-order`(vi), with the values in `𝔤^c` and the holomorphy which
`prop:box-denominator`, "The extension", uses): there are `c > 0` and `K ≥ 0`, depending on `G` and
`L`, such that for `m_𝕋 ≥ 2`, a gauge field `U` with plaquettes at most `α (a₀/a_n)²` on the blocks
of a bond `b` of `T^{(n)}`, and a form `X` with values in `𝔤^c` and `L^n ‖X‖ ≤ t` on the bonds of
these blocks, `0 ≤ α ≤ c`, `t ≤ c`, the exponent `averageExponent` has the size `K t`, values in
`𝔤^c`, and is holomorphic near `X`. -/
theorem exists_isAverageExponent (hG : IsClosed G.mats) {h : ℕ} (hh : 1 ≤ h) :
    ∃ c > (0 : ℝ), ∃ K ≥ (0 : ℝ), ∀ {S : Scales}, S.blockRadius = h → 2 ≤ S.mT →
      ∀ {n : ℕ} {hn : n ≤ S.k} {U : GField G S.size} {X : Form1 N S.size}
        {b : Fin 4 × Site (S.cellNum n)} {α t : ℝ}, 0 ≤ α → α ≤ c → t ≤ c →
      S.PlaqLeOnBlocks hn b U α → (∀ c ∈ bondsIn (S.bondCells hn b), X c.1 c.2 ∈ G.lieC) →
      S.NormLeOnBlocks hn b X t → IsAverageExponent G S n hn U.toConfig X b (K * t) := by
  obtain ⟨c₁, hc₁, K, hK, H₁⟩ := exists_complexAverage_moveC_eq hG hh
  obtain ⟨c₂, hc₂, H₂⟩ := exists_analyticAt_complexAverage_moveC hG hh
  set M := min (min c₁ c₂) (1 / (2 * (K + 1))) with hM
  have hM₀ : 0 < M := by positivity
  have hM₁ : M ≤ c₁ := (min_le_left _ _).trans (min_le_left _ _)
  have hM₂ : M ≤ c₂ := (min_le_left _ _).trans (min_le_right _ _)
  have hM₃ : M * (2 * (K + 1)) ≤ 1 := (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
  refine ⟨M / 2, by positivity, K, hK, ?_⟩
  intro S hS hmT n hn U X b α t hα hαc htc hU hXl hX
  have ht₀ : 0 ≤ t := hX.nonneg
  have hlog : ∀ {B : Mat} {t' : ℝ}, t' ≤ M → ‖B‖ ≤ K * t' → ‖Complex.I • B‖ < Real.log 2 := by
    intro B t' ht' hB
    rw [norm_smul, Complex.norm_I, one_mul]
    nlinarith [Real.log_two_gt_d9]
  -- the exponent, for every `t' > t`
  have key : ∀ t' > t, t' ≤ M → S.averageExponent n hn U.toConfig X b ∈ G.lieC ∧
      S.complexAverage n hn (moveC U.toConfig X) b.1 b.2 =
        expU (Complex.I • S.averageExponent n hn U.toConfig X b) *
          S.complexAverage n hn U.toConfig b.1 b.2 ∧
      ‖S.averageExponent n hn U.toConfig X b‖ ≤ K * t' := by
    intro t' ht' ht'M
    obtain ⟨B, hB, hE, hBn⟩ := H₁ hS hmT hα (by linarith) ht' (ht'M.trans hM₁) hU hXl hX
    have hBe : S.averageExponent n hn U.toConfig X b = B := by
      rw [Scales.averageExponent, hE, mul_inv_cancel_right, expU_val, LogM_exp (hlog ht'M hBn),
        smul_smul]
      simp
    rw [hBe]
    exact ⟨hB, hE, hBn⟩
  obtain ⟨h₁, h₂, h₃⟩ := key M (by linarith) le_rfl
  refine ⟨h₂, le_of_forall_pos_le_add fun ε hε ↦ ?_, h₁, ?_⟩
  · have hε' : 0 < ε / (K + 1) := by positivity
    refine (key (min M (t + ε / (K + 1))) (lt_min (by linarith) (by linarith))
      (min_le_left _ _)).2.2.trans ((mul_le_mul_of_nonneg_left (min_le_right _ _) hK).trans ?_)
    rw [mul_add, mul_div_left_comm]
    gcongr
    exact mul_le_of_le_one_right hε.le (div_le_one_of_le₀ (by linarith) (by positivity))
  · have h := (analyticOnNhd_LogM _ (norm_exp_sub_one_lt_one (hlog le_rfl h₃))).comp_of_eq
      ((H₂ hS hmT hα (by linarith) (by linarith) hU hXl hX).mul (analyticAt_const (v :=
        (((S.complexAverage n hn U.toConfig b.1 b.2)⁻¹ : GLN) : Mat)))) (by
          rw [← expU_val, eq_mul_inv_of_mul_eq h₂.symm, Units.val_mul]; rfl)
    exact h.fun_const_smul

end CoreLean.WilsonLoop
