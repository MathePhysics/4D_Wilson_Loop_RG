module

public import CoreLean.WilsonLoop.Core.InteriorEvaluationPairs
public import CoreLean.WilsonLoop.Core.MinimiserPairs
public import CoreLean.WilsonLoop.Core.CubeSystemSeqDom
public import CoreLean.WilsonLoop.Core.SeqDomBridge
public import CoreLean.WilsonLoop.Lattice.ConfigCastMove

/-!
# The roots of the minimisers over the trivial gauge field — the first form of the roots of `𝔈°`

The sets `𝔈°_m(X̂; ρ̄)` of the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`, the definition
before `prop:deep-membership`; `Core/InteriorEvaluationPairs.lean`) are formed over roots. The
roots of the first form are the restrictions to `X̂` of the first representatives `(W₀, J(W₀))`,
`W₀ = e^{ia₀ℋ(𝔟_B)}U₀`, of the minimisers `U(B)` of `thm:background-field` over the trivial gauge
field `U₀ = 1`: of a sequence with a block size of at least `M_c` and a separation of at least
`27`, with a support which contains `X̂`, whose layer has an index of at least `m` at the points
whose blocks contain a site of `X̂`, with a function `B` with values in `𝔤^c` bounded as in
`thm:background-field`, whose weighted supremum `Σ_B(y)` (`eq:weighted-data`) is at most
`ϱ⋆ = min{1/(2K_lr), ρ̄₁}` at these points.

Upstream's charts at the trivial pair (`RetainedSmallField.ZoneChart`, the chart of
`thm:background-field`(iii) for the minimal sequence of a set `Z` of the order `j`, of the block
size `M_c` and the separation `27`) give these minimisers: the configuration `zoneE c B` of a chart
is the first representative `e^{ia₀ℋ(B)}` over the trivial gauge field, and its pair with its
current is the moved trivial pair (`ofCurrent_zoneE_J`). This file defines the weighted supremum,
the roots of the first form on the torus of a cube system with a pair setting, proves that they
restrict to roots on the subsets at the lower scales, and builds from them the roots of the sets
`𝔈°` (`EvaluationRoots.ofZone`).

## Main definitions

* `CoreLean.WilsonLoop.weightedSup`: the weighted supremum `Σ_B(y)` of `eq:weighted-data`.
* `CoreLean.WilsonLoop.starRadius`: the radius `ϱ⋆ = min{1/(2K_lr), ρ̄₁}`.
* `CoreLean.WilsonLoop.zoneRoots`: the roots of the first form at the scale `m` on `X`.
* `CoreLean.WilsonLoop.EvaluationRoots.ofZone`: the roots of `𝔈°` whose minimisers are the roots of
  the first form, with the bound `ϱ⋆`, and given roots of the second form.

## Main statements

* `CoreLean.WilsonLoop.weightedSup_le`: the weighted supremum is at most the supremum norm (the
  suppositions on `B` hold if `‖B‖_∞` is small, `lem:minimiser-function`(ii)).
* `CoreLean.WilsonLoop.zoneRoots_restrict`: the roots of the first form restrict to roots on the
  subsets at the lower scales (`IsRestrictClosed`; Core, the proof of `prop:deep-membership`,
  "Minimisers"); `zoneRoots_mono`: they grow with the bound and shrink with the scale.
* `CoreLean.WilsonLoop.cast_zoneE_eq_expMul`: the configuration of a chart is `e^{ia₀ℋ}`.
* `CoreLean.WilsonLoop.ofCurrent_zoneE_eq_trivial_move`,
  `CoreLean.WilsonLoop.exists_eq_trivial_move_of_mem_zoneRoots`: a root of the first form is the
  move of the trivial pair by the field `ℋ = zoneForm c B` of its chart (`aC_zoneT`: the spacing
  `a₀` of the minimal sequences is that of the cube system).
* `CoreLean.WilsonLoop.trivial_mem_zoneRoots`: the trivial pair is a root, given a chart.
* `CoreLean.RetainedSmallField.PairSetting.cubeEps_pos`,
  `CoreLean.RetainedSmallField.PairSetting.C_d_mul_cubeEps_pos`: the radius `C_d ε` of the polydisc
  of upstream's charts is positive.

## Implementation notes

* **Only upstream's minimal sequences.**  The Core admits every sequence with a block size of at
  least `M_c` and a separation of at least `27` whose support contains `X̂`; the roots here are
  those of upstream's minimal sequences of the sets `Z ⊇ X̂` (`def:minimal-sequence`: block size
  exactly `M_c`, separation `27`, reblocked to the block size `M₁`, Core l.5654), the sequences of
  upstream's charts.  This suffices for the Core's only use of these roots, the configurations
  `W^Z_m(B'')` at which the steps read the terms (`lem:space-pairs`).
* **The roots of the second form**, over a base with the conditions of `def:evaluation-pairs`(i)
  for the radii of `prop:chain-membership` (critical, in its axial gauge, with averages regular
  with a constant `ε̂ ≤ ϑ_f` and plaquettes bounded by `K_b ε̄_l`, and a function `B` with
  `Σ_B ≤ 1/(2K_lr)` and `L^{-(ĵ-i)} Σ_B ≤ β_i ≤ 4C'₃ρ_{1,i}`), read numbers of the Core which are
  not formalised (`K_b`, `ε̄_l`, `ϑ_f`, `C'₃`); `EvaluationRoots.ofZone` takes them as a set closed
  under the restrictions.  Upstream's background fields at a base
  (`RetainedVariational.IsBackgroundFieldOn`, `IsBackgroundFieldOn.ofCurrent_J`;
  `MinimiserConstants.exists_backgroundField_isMinimal` for our sequences) give their
  configurations.
* **The number `K_lr > 0`** of `lem:layer-representative` is not formalised;
  `EvaluationRoots.ofZone` takes it as a positive number, and forms `ϱ⋆ = min{1/(2K_lr), ρ̄₁}`
  from it and the radius `ρ̄₁`.
* **The weighted distance and the number `δ₂`** are upstream's: the weighted distance of the
  sequence (`wdist` of its domain data) and the number `δ` of the derived constants, the rate of
  the bounds of `thm:background-field`.
* **The bound of `B`** is the radius of upstream's chart, `‖B‖_∞ < C_d ε` with `ε = a'^v_1/C'_d`
  (`cubeEps`), where the Core asks `‖B(c)‖ ≤ C_d ε_B` for an `ε_B` with `C'_d ε_B ≤ a^v_1`.
* **The sites in the blocks.**  A block `Δ(y)` of the sequence contains a site `x` of `X̂` when the
  point `x` of the torus (`Scales.emb`) lies in it.

## References

* Core `def:evaluation-pairs`(i), the sets `𝔈°` before `prop:deep-membership`,
  `prop:deep-membership`, `eq:weighted-data`, `lem:minimiser-function`(ii), `thm:background-field`,
  `def:minimal-sequence`.
-/

@[expose] public section

open Set

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

namespace WilsonLoop

open Lattices RetainedSmallField RetainedVariational SequenceIndex

/-! ### The weighted supremum -/

/-- **The weighted supremum** `Σ_B(y) = sup_{c'} e^{-½δ d(y, c'_-)} ‖B(c')‖` of a function `B` on
the bonds of the layers of a sequence `T` at a point `y` of the torus (Core `eq:weighted-data`),
with the weighted distance `d` of the sequence and the rate `δ`. -/
def weightedSup {E : Type*} [SeminormedAddCommGroup E] (T : SeqDom) (δ : ℝ) (B : LBond T → E)
    (y : Tor (ellT T.L T.mT)) : ℝ :=
  ⨆ c : LBond T, Real.exp (-(δ / 2) * (wdist T.toContSeq.D y c.1.2.1).toReal) * ‖B c‖

section WeightedSup

variable {E : Type*} [SeminormedAddCommGroup E] {T : SeqDom} {δ : ℝ} {B : LBond T → E}
  {y : Tor (ellT T.L T.mT)}

/-- **Each weighted value is at most the weighted supremum.** -/
theorem exp_mul_norm_le_weightedSup (c : LBond T) :
    Real.exp (-(δ / 2) * (wdist T.toContSeq.D y c.1.2.1).toReal) * ‖B c‖ ≤ weightedSup T δ B y :=
  le_ciSup (Finite.bddAbove_range (fun c : LBond T ↦
    Real.exp (-(δ / 2) * (wdist T.toContSeq.D y c.1.2.1).toReal) * ‖B c‖)) c

/-- The weighted supremum is nonnegative. -/
theorem weightedSup_nonneg : 0 ≤ weightedSup T δ B y :=
  Real.iSup_nonneg fun _ ↦ by positivity

/-- **The weighted supremum is at most the supremum of the values** (Core
`lem:minimiser-function`(ii): "the suppositions on `B̂` hold if `‖B̂‖_∞ ≤ C_d ε̂`"), for a rate
`δ ≥ 0`. -/
theorem weightedSup_le (hδ : 0 ≤ δ) {r : ℝ} (hr : 0 ≤ r) (hB : ∀ c, ‖B c‖ ≤ r) :
    weightedSup T δ B y ≤ r :=
  Real.iSup_le (fun c ↦ (mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.2
    (mul_nonpos_of_nonpos_of_nonneg (by linarith) ENNReal.toReal_nonneg))).trans (hB c)) hr

/-- The weighted supremum of `0` vanishes. -/
@[simp]
theorem weightedSup_zero : weightedSup T δ (0 : LBond T → E) y = 0 :=
  le_antisymm (Real.iSup_le (fun _ ↦ by simp) le_rfl) weightedSup_nonneg

end WeightedSup

/-! ### The roots of the first form -/

/-- **The radius `ϱ⋆ = min{1/(2K_lr), ρ̄₁}`** of the weighted supremum of the roots of the first
form (Core, the sets `𝔈°` before `prop:deep-membership`), for the number `K_lr` of
`lem:layer-representative` and the radius `ρ̄₁`. -/
def starRadius (Klr ρ₁ : ℝ) : ℝ := min (1 / (2 * Klr)) ρ₁

/-- `ϱ⋆ ≥ 0` for `K_lr > 0` and `ρ̄₁ ≥ 0`. -/
theorem starRadius_nonneg {Klr ρ₁ : ℝ} (hK : 0 < Klr) (hρ : 0 ≤ ρ₁) : 0 ≤ starRadius Klr ρ₁ :=
  le_min (by positivity) hρ

/-! ### The radius of upstream's charts -/

section ChartRadius

variable [NeZero N] {G : GaugeGroup N} {hG : G.LieInput} {S : SeqDom}

/-- **The constant `ε = a'^v_1/C'_d > 0`** of upstream's charts at the trivial pair
(`cubeEps`). -/
theorem _root_.CoreLean.RetainedSmallField.PairSetting.cubeEps_pos (Q : PairSetting hG S) :
    0 < cubeEps S Q :=
  div_pos Q.P.aV1'_pos Q.P.C_d'_pos

/-- **The radius `C_d ε > 0` of the polydisc of upstream's charts** at the trivial pair. -/
theorem _root_.CoreLean.RetainedSmallField.PairSetting.C_d_mul_cubeEps_pos
    (Q : PairSetting hG S) : 0 < Q.P.C_d * cubeEps S Q :=
  mul_pos (zero_lt_one.trans_le Q.P.one_le_C_d) Q.cubeEps_pos

end ChartRadius

variable [NeZero N] {G : GaugeGroup N} {C : CubeSystem}

/-- **The roots of the first form** at the scale `m` on `X` (Core, the sets `𝔈°` before
`prop:deep-membership`, `def:evaluation-pairs`(i)), with the bound `ϱs` of the weighted supremum
(the Core's `ϱ⋆`, `starRadius`): the pairs `(W₀, J(W₀))` on the bonds of `X`, with the trivial gauge
field of their base, of the first representatives `W₀ = zoneE c B = e^{ia₀ℋ(B)}` of the
minimisers over the trivial gauge field of a chart `c` of upstream's (`ZoneChart`) for upstream's
minimal sequence `T` of a set `Z ⊇ X` of an order `j` (block size `M_c`, separation `27`,
reblocked to `M₁`) on the torus of `C`, at a function `B` with values in `𝔤^c` in the polydisc of
the chart, such that at every point `y` of the determining set of `T` whose block contains a site
of `X` the layer has an index of at least `m` and the weighted supremum `Σ_B(y)` is at most
`ϱs`. -/
def zoneRoots (P : PairSpaceParams N C G) (ϱs : ℝ) (m : ℕ) (X : Finset (Site C.size)) :
    Set (PairOn N X × SupportField G X) :=
  {p | ∃ (Z : Set (Tor (ellT C.seqDom.L C.seqDom.mT))) (j : ℕ) (hj : j ≤ C.seqDom.k)
    (c : ZoneChart C.seqDom P.setting.pair Z j hj)
    (B : LBond (zoneT C.seqDom P.setting.pair Z j hj) → Mat),
      C.toTorus X ⊆ Z ∧ (∀ b, B b ∈ G.lieC) ∧
      ‖B‖ < P.setting.consts.C_d * cubeEps C.seqDom P.setting.pair ∧
      (∀ q ∈ (zoneT C.seqDom P.setting.pair Z j hj).detSet,
        (∃ x ∈ X, C.emb x ∈ (zoneT C.seqDom P.setting.pair Z j hj).Δy q) →
          m ≤ q.1 ∧ weightedSup _ P.setting.consts.δ B q.2 ≤ ϱs) ∧
      p = (PairOn.ofCurrent (C.spacing 0) P.setting.hG X ((zoneE c B).cast C.size_eq_N0.symm), 1)}

omit [NeZero N] in
/-- The restriction of the trivial gauge field is trivial. -/
@[simp]
theorem SupportField.restrict_extend_one {X Y : Finset (Site C.size)} :
    SupportField.restrict X ((1 : SupportField G Y).extend 1) = 1 := by
  rw [SupportField.extend_one_one]
  rfl

/-- **The roots of the first form grow with the bound and shrink with the scale.** -/
theorem zoneRoots_mono {P : PairSpaceParams N C G} {ϱs ϱs' : ℝ} {j m : ℕ}
    (hϱ : ϱs ≤ ϱs') (hjm : j ≤ m) (X : Finset (Site C.size)) :
    zoneRoots P ϱs m X ⊆ zoneRoots P ϱs' j X := fun _ ⟨Z, i, hi, c, B, hZ, hB, hBn, hdet, hp⟩ ↦
  ⟨Z, i, hi, c, B, hZ, hB, hBn, fun q hq hqX ↦
    ⟨hjm.trans (hdet q hq hqX).1, (hdet q hq hqX).2.trans hϱ⟩, hp⟩

/-- **The roots of the first form restrict to roots on the subsets at the lower scales** (Core, the
proof of `prop:deep-membership`, "Minimisers"): the support contains the subset, the points whose
blocks contain a site of the subset are among those for the set, and the conditions there weaken
at a lower scale; the pair of `W₀` restricts to the pair of `W₀` on the subset. -/
theorem zoneRoots_restrict (P : PairSpaceParams N C G) (ϱs : ℝ) :
    IsRestrictClosed (zoneRoots P ϱs) := by
  intro j m X Y hXY p hjm hp
  obtain ⟨Z, i, hi, c, B, hZ, hB, hBn, hdet, rfl⟩ := hp
  refine ⟨Z, i, hi, c, B, (C.toTorus_mono hXY).trans hZ, hB, hBn, fun q hq hqX ↦ ?_, ?_⟩
  · obtain ⟨x, hx, hxq⟩ := hqX
    obtain ⟨hm, hs⟩ := hdet q hq ⟨x, hXY hx, hxq⟩
    exact ⟨hjm.trans hm, hs⟩
  · rw [SupportField.restrict_extend_one]
    rfl

/-- **The spacing `a₀` of the minimal sequences** is that of the cube system. -/
theorem aC_zoneT (P : PairSpaceParams N C G) {Z : Set (Tor (ellT C.seqDom.L C.seqDom.mT))}
    {j : ℕ} (hj : j ≤ C.seqDom.k) :
    PairConcrete.aC (zoneT C.seqDom P.setting.pair Z j hj) = (C.spacing 0 : ℂ) := by
  change ((SequenceAverages.a0 C.seqDom : ℝ) : ℂ) = _
  exact congrArg _ (DomainSeq.a0_toSeqDom _)

/-- The fine lattice of the cube system is that of the minimal sequences of its charts. -/
theorem size_eq_N0_zoneT (P : PairSpaceParams N C G) {Z : Set (Tor (ellT C.seqDom.L C.seqDom.mT))}
    {j : ℕ} (hj : j ≤ C.seqDom.k) :
    C.size = SequenceAverages.N0 (zoneT C.seqDom P.setting.pair Z j hj) :=
  C.size_eq_N0

/-- **The field `ℋ(B)` of a chart on the lattice of the cube system**: upstream's `zoneH c B`,
transported from the fine lattice of the minimal sequence of the chart. -/
abbrev zoneForm {P : PairSpaceParams N C G} {Z : Set (Tor (ellT C.seqDom.L C.seqDom.mT))}
    {j : ℕ} {hj : j ≤ C.seqDom.k} (c : ZoneChart C.seqDom P.setting.pair Z j hj)
    (B : LBond (zoneT C.seqDom P.setting.pair Z j hj) → Mat) : Form1 N C.size :=
  Form1.cast (size_eq_N0_zoneT P hj).symm (zoneH c B)

/-- **The configuration of a chart is `e^{ia₀ℋ(B)}`**, on the lattice of the cube system
(`aC_zoneT`: the spacing `a₀` of the minimal sequences is that of the cube system). -/
theorem cast_zoneE_eq_expMul {P : PairSpaceParams N C G}
    {Z : Set (Tor (ellT C.seqDom.L C.seqDom.mT))} {j : ℕ} {hj : j ≤ C.seqDom.k}
    (c : ZoneChart C.seqDom P.setting.pair Z j hj)
    (B : LBond (zoneT C.seqDom P.setting.pair Z j hj) → Mat) :
    (zoneE c B).cast C.size_eq_N0.symm = expMul (C.spacing 0 : ℂ) (zoneForm c B) 1 := by
  set H : Form1 N (SequenceAverages.N0 C.seqDom) := zoneH c B
  have hE : (zoneE c B : Config N (SequenceAverages.N0 C.seqDom)) =
      expMul (C.spacing 0 : ℂ) H 1 := by
    rw [← aC_zoneT P hj]
    exact zoneE_eq_expMul c B
  rw [hE, expMul_cast, Config.cast_one]
  rfl

/-- **The pair of a chart is the moved trivial pair** (Core `def:evaluation-pairs`(i), the first
representative over the trivial gauge field, `ofCurrent_zoneE_J`): the pair
`(e^{ia₀ℋ(B)}, J(e^{ia₀ℋ(B)}))` of a chart on `X` is the move of the trivial pair by the field
`ℋ(B)` of the chart with `ψ' = 0`, at every bond (`aC_zoneT`: the spacing `a₀` of the minimal
sequences is that of the cube system). -/
theorem ofCurrent_zoneE_eq_trivial_move {P : PairSpaceParams N C G}
    {Z : Set (Tor (ellT C.seqDom.L C.seqDom.mT))} {j : ℕ} {hj : j ≤ C.seqDom.k}
    (c : ZoneChart C.seqDom P.setting.pair Z j hj)
    (B : LBond (zoneT C.seqDom P.setting.pair Z j hj) → Mat) (X : Finset (Site C.size)) :
    PairOn.ofCurrent (C.spacing 0) P.setting.hG X ((zoneE c B).cast C.size_eq_N0.symm) =
      (PairOn.trivial : PairOn N X).move (C.spacing 0) P.setting.hG (zoneForm c B) 0 := by
  rw [PairOn.trivial_move_eq_ofCurrent, cast_zoneE_eq_expMul]

/-- The field of a chart has its values in `𝔤^c` in the polydisc of the chart. -/
theorem zoneForm_mem_lieC {P : PairSpaceParams N C G}
    {Z : Set (Tor (ellT C.seqDom.L C.seqDom.mT))} {j : ℕ} {hj : j ≤ C.seqDom.k}
    (c : ZoneChart C.seqDom P.setting.pair Z j hj)
    {B : LBond (zoneT C.seqDom P.setting.pair Z j hj) → Mat} (hB : ∀ b, B b ∈ G.lieC)
    (hBn : ‖B‖ < P.setting.consts.C_d * cubeEps C.seqDom P.setting.pair) (μ : Fin 4)
    (x : Site C.size) : zoneForm c B μ x ∈ G.lieC := by
  rw [zoneForm, Form1.cast_apply_eq]
  exact (c.move.2.2 B hBn hB).2.1 μ _

/-- **A root of the first form is the moved trivial pair** (Core `def:evaluation-pairs`(i), the
first representative over the trivial gauge field): its gauge field is trivial, and the pair is the
move `(e^{ia₀ℋ}, J(e^{ia₀ℋ}))` of the trivial pair by a field `ℋ` with values in `𝔤^c`
(`ofCurrent_zoneE_eq_trivial_move`, with `ℋ = zoneForm c B`). -/
theorem exists_eq_trivial_move_of_mem_zoneRoots {P : PairSpaceParams N C G} {ϱs : ℝ} {m : ℕ}
    {X : Finset (Site C.size)} {p : PairOn N X × SupportField G X}
    (hp : p ∈ zoneRoots P ϱs m X) :
    ∃ H : Form1 N C.size, (∀ μ x, H μ x ∈ G.lieC) ∧
      p = ((PairOn.trivial : PairOn N X).move (C.spacing 0) P.setting.hG H 0, 1) := by
  obtain ⟨Z, i, hi, c, B, -, hB, hBn, -, rfl⟩ := hp
  exact ⟨zoneForm c B, zoneForm_mem_lieC c hB hBn, by rw [ofCurrent_zoneE_eq_trivial_move]⟩

/-- **The trivial pair is a root of the first form**, given a chart for a set `Z ⊇ X` whose layers
have an index of at least `m` at the points whose blocks contain a site of `X`: the root at
`B = 0`, for a bound `ϱs ≥ 0`. -/
theorem trivial_mem_zoneRoots {P : PairSpaceParams N C G} {ϱs : ℝ} (hϱ : 0 ≤ ϱs) {m : ℕ}
    {X : Finset (Site C.size)} {Z : Set (Tor (ellT C.seqDom.L C.seqDom.mT))} {j : ℕ}
    (hj : j ≤ C.seqDom.k)
    (c : ZoneChart C.seqDom P.setting.pair Z j hj) (hZ : C.toTorus X ⊆ Z)
    (hlay : ∀ q ∈ (zoneT C.seqDom P.setting.pair Z j hj).detSet,
      (∃ x ∈ X, C.emb x ∈ (zoneT C.seqDom P.setting.pair Z j hj).Δy q) → m ≤ q.1) :
    ((PairOn.trivial : PairOn N X), (1 : SupportField G X)) ∈ zoneRoots P ϱs m X := by
  have hr := P.setting.pair.C_d_mul_cubeEps_pos
  refine ⟨Z, j, hj, c, 0, hZ, fun _ ↦ G.lieCSubmodule P.setting.hG |>.zero_mem, by simpa using hr,
    fun q hq hqX ↦ ⟨hlay q hq hqX, by simpa using hϱ⟩, ?_⟩
  have h0 : zoneH c 0 = 0 := c.move.1
  have h1 : (zoneE c 0 : Config N (SequenceAverages.N0 C.seqDom)) = 1 := by
    rw [zoneE_eq_expMul, h0, expMul_zero_left]
    rfl
  rw [h1, Config.cast_one, PairOn.ofCurrent_one]

/-! ### The roots of the sets `𝔈°` -/

/-- **The roots of the sets `𝔈°` with the roots of the first form** (Core, the sets `𝔈°` before
`prop:deep-membership`): the roots of the minimisers are the roots of the first form
(`zoneRoots`, with the bound `ϱ⋆ = min{1/(2K_lr), ρ̄₁}` for the number `K_lr` of
`lem:layer-representative` and the radius `ρ̄₁`) and given roots `base` of the second form,
closed under the restrictions to the subsets at the lower scales; the sets `𝔈_{m'}(Y; ρ)` of
`prop:chain-membership` are given. -/
def EvaluationRoots.ofZone (P : PairSpaceParams N C G) (Klr : ℝ) (_hKlr : 0 < Klr) (ρ₁ : ℝ)
    (base : (m : ℕ) → (X : Finset (Site C.size)) → Set (PairOn N X × SupportField G X))
    (base_restrict : IsRestrictClosed base)
    (chain : (m' : ℕ) → (Y : Finset (Site C.size)) → Set (PairOn N Y × SupportField G Y)) :
    EvaluationRoots C G where
  minimiser m X := zoneRoots P (starRadius Klr ρ₁) m X ∪ base m X
  minimiser_restrict _ _ _ _ hXY _ hjm hp :=
    hp.imp (zoneRoots_restrict P _ hXY hjm) (base_restrict hXY hjm)
  chain := chain

/-- The roots of the first form are roots of `EvaluationRoots.ofZone`. -/
theorem zoneRoots_subset_ofZone {P : PairSpaceParams N C G} {Klr : ℝ} {hKlr : 0 < Klr} {ρ₁ : ℝ}
    {base : (m : ℕ) → (X : Finset (Site C.size)) → Set (PairOn N X × SupportField G X)}
    {base_restrict : IsRestrictClosed base}
    {chain : (m' : ℕ) → (Y : Finset (Site C.size)) → Set (PairOn N Y × SupportField G Y)}
    (m : ℕ) (X : Finset (Site C.size)) :
    zoneRoots P (starRadius Klr ρ₁) m X ⊆
      (EvaluationRoots.ofZone P Klr hKlr ρ₁ base base_restrict chain).minimiser m X :=
  Set.subset_union_left

end WilsonLoop

end CoreLean
