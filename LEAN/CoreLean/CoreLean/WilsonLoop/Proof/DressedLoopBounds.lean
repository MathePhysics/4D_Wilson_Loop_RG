module

public import CoreLean.WilsonLoop.Core.Label
public import CoreLean.WilsonLoop.Proof.ComparisonRegion

/-!
# The constants and the bounds of the class of dressed loops — [WL] `def:dressed-loop`

The class of dressed loops ([WL] `def:dressed-loop`, `Proof/DressedLoop.lean`) is defined with
constants which do not depend on the step (clause (v)) and with bounds which do, which the
statements about the run form from the parameters of the steps (`Proof/DressedLoopRun.lean`):
the numbers of `eq:scalar-bounds`, the four terms of the insertion bound `eq:insertion-bound`, the
bounds `A^×_j` of the cross species (`eq:cross-bound`), the bound `C_c ρ_k` of the supremum
form `eq:sup-clause` with the radius `𝖺_k` of the space of the step, and the bounds of the groups
made at the step (`eq:production-clause`, `eq:species-production`).

## Main definitions

* `CoreLean.WilsonLoop.extentRate`: the extent rate `ν_e = ν/(2 C_box Λ_*)`.
* `CoreLean.WilsonLoop.crossSizeRate`, `CoreLean.WilsonLoop.supSizeRate`: the fractions
  `λ = 15/16` and `λ_c = 15/16 - 1/8192` of the reserve with which the sizes are weighted in
  `eq:cross-bound` and `eq:sup-clause`.
* `CoreLean.WilsonLoop.DressedLoopConstants`: the constants of the clauses (the reserve `ν`, the
  rates `c_att`, `c'_*`), with the rate `η_w` of the tail weights.
* `CoreLean.WilsonLoop.DressedLoopBounds`: the numbers of the bounds at a step.
* `CoreLean.WilsonLoop.insertionBound`: the right side of `eq:insertion-bound`.

## References

* [WL] `def:dressed-loop`, `eq:insertion-bound`, `eq:marks`, `eq:scalar-bounds`,
  `eq:cross-bound`, `eq:sup-clause`, `eq:production-clause`, `eq:species-production`,
  `app:constants`.
-/

@[expose] public section

open Finset

noncomputable section

namespace CoreLean.WilsonLoop

variable {N : ℕ} {C : CubeSystem} {G : GaugeGroup N}

/-- **The extent rate** `ν_e = ν/(2 C_box Λ_*)` ([WL] `app:constants`), for the reserve `ν` and the
bound `Λ_*` of the chord–arc constants. -/
def extentRate (ν Λ : ℝ) : ℝ := ν / (2 * boxConstant * Λ)

/-- **The rate of the sizes of the cross species** `λ = 15/16` ([WL] `eq:cross-bound`): [WL] asks
the bound with rates `λ_k(W) ∈ [15/16, 1]`, which is the bound with `λ = 15/16`, the sizes being
nonnegative. -/
def crossSizeRate : ℝ := 15 / 16

/-- **The rate of the sizes in the supremum clause** `λ_c = 15/16 - 1/8192` ([WL]
`eq:sup-clause`). -/
def supSizeRate : ℝ := 15 / 16 - 1 / 8192

/-- **The constants of the class of dressed loops** ([WL] `def:dressed-loop`, clause (v): they
depend on the constants of the construction, `Λ_*`, the characters and the shape constants, and not
on the step, the cutoff, the torus, the term or the number of loops), for the bound `Λ` of the
chord–arc constants of the loops (`Λ_*`; [WL] Appendix `app:constants`): the reserve `ν ∈ (0, 1]`
(fixed with `Λ_*`, Appendix `app:conditions`), the rate `c_att ≤ ν_e/8` of the attached and of the
wrapping insertions and the rate `c'_* ≤ ν_e/4` of the marks, with the extent rate
`ν_e = ν/(2 C_box Λ_*)` (`extentRate`); and the constants of the sets `𝒮_n(U)` of
`eq:space-of-step` (`stepNbhd`): `c_𝖿` of the radius `𝖺_n` (`eq:step-radius`), `c_F ∈ (0, 1]`, and
the Hölder exponent `β_d ∈ (0, 1)` of the Core.  [WL] gives `c_𝖿` as
`min{c_mv c_a c_𝔈/(16(1 + β₀)), 1/(16 C_J)}/B_♯` from constants of the Core which are not
formalised; here it is a positive constant.  The rate of the tail weights is
`η_w = 5ν/(16 Λ_*)` (`tailRate`).  [WL] fixes `ν` with `Λ_*` (`app:conditions`); the statements
about the run take the rates independent of the representations as well
(`DressedRunConstants.AmplitudeLE`). The constants of the bounds (`C_χ`, `C_c`, `C_{S'}`, …) enter
through the numbers of the bounds (`DressedLoopBounds`), which the statements about the run form
from them. -/
structure DressedLoopConstants (Λ : ℝ) where
  /-- The reserve `ν`, the rate with which the sizes of the groups are weighted. -/
  ν : ℝ
  ν_pos : 0 < ν
  ν_le_one : ν ≤ 1
  /-- The rate `c_att` of the attached and of the wrapping insertions. -/
  catt : ℝ
  catt_pos : 0 < catt
  catt_le : catt ≤ extentRate ν Λ / 8
  /-- The rate `c'_*` of the marks (`eq:marks`). -/
  cmark : ℝ
  cmark_pos : 0 < cmark
  cmark_le : cmark ≤ extentRate ν Λ / 4
  /-- The constant `c_𝖿 > 0` of the radius `𝖺_n = ½ c_𝖿 min(α_{0,n}, α_{1,n})` of the space of
  the step ([WL] `eq:step-radius`). -/
  cf : ℝ
  cf_pos : 0 < cf
  /-- The constant `c_F ∈ (0, 1]` of the plaquettes in the sets `𝒮_n(U)` ([WL]
  `eq:space-of-step`). -/
  cF : ℝ
  cF_pos : 0 < cF
  cF_le_one : cF ≤ 1
  /-- The Hölder exponent `β_d ∈ (0, 1)` of the second entries (Core `def:local-divergence-form`),
  with which the five numbers of `eq:space-of-step` are formed. -/
  βd : ℝ
  βd_pos : 0 < βd
  βd_lt_one : βd < 1

namespace DressedLoopConstants

variable {Λ : ℝ} (c : DressedLoopConstants Λ)

/-- **The rate of the tail weights** `η_w = 5ν/(16 Λ_*) = (5/8) ν_e C_box` ([WL] `app:constants`,
`eq:tail-weights`). -/
def tailRate : ℝ := 5 * c.ν / (16 * Λ)

/-- `η_w = (5/8) ν_e C_box` ([WL] `app:constants`). -/
theorem tailRate_eq : c.tailRate = 5 / 8 * extentRate c.ν Λ * boxConstant := by
  rcases eq_or_ne Λ 0 with rfl | hΛ
  · simp [tailRate, extentRate]
  · simp only [tailRate, extentRate, boxConstant]
    field_simp
    ring

theorem tailRate_pos (hΛ : 0 < Λ) : 0 < c.tailRate := by
  have := c.ν_pos
  unfold tailRate
  positivity

/-- The extent rate of the constants is positive (`0 < c_att ≤ ν_e / 8`). -/
theorem extentRate_pos : 0 < extentRate c.ν Λ := by
  linarith [c.catt_pos, c.catt_le]

end DressedLoopConstants

/-- **The numbers of the bounds of the class at a step** ([WL] `def:dressed-loop`), which depend on
the step, the run, the ensemble and the torus, and which the statements about the run form from
the parameters of the steps: the bound `Σ_{j ≤ k} ε_j(𝒞, T)` of the constant `E_const,k`, the
bounds `C_lt τ̂_j²` of the local terms of the steps `j` at a traversal (`eq:scalar-bounds`), and the
coefficients of the four terms of the insertion bound `eq:insertion-bound` with the range of the
collar of its marks, the bounds `A^×_j` of `eq:cross-bound` with their growth factors, the
bound `C_c ρ_k` of `eq:sup-clause` with the radius `𝖺_k` of the sets `𝒮_k(U)` of the space of the
step (`eq:step-radius`), and the bounds `2 C_{S'} ρ_k`, with the factors of the cross and of the
wrapping species, of `eq:production-clause` and `eq:species-production`. -/
structure DressedLoopBounds where
  /-- The bound `Σ_{j ≤ k} ε_j(𝒞, T)` of `|E_const,k|` ([WL] `eq:scalar-bounds`,
  `eq:step-remainder`). -/
  constBound : ℝ
  /-- The bound `C_lt τ̂_j²` of the local terms of the step `j` at a traversal of that step ([WL]
  `eq:scalar-bounds`). -/
  localBound : ℕ → ℝ
  /-- The coefficient `C_χ ρ̃_k` of the deviation `δ*_𝔫` in `eq:insertion-bound`. -/
  devCoeff : ℝ
  /-- The coefficient `C ρ̂_k` of the decay `e^{-c_att d_k(𝔫)/M}` in `eq:insertion-bound`. -/
  attCoeff : ℝ
  /-- The coefficient `C ρ_{t,k}` of the marks `𝔪_k(𝔫)` in `eq:insertion-bound`. -/
  markCoeff : ℝ
  /-- The number `q` of the collar of `2q` layers of the marks `𝔪_k(𝔫)` (`eq:marks`): [WL]'s
  range `𝗊_k` of the step (`lem:regions`(iii), `stepRange`), or a bound of it (the run takes
  `⌊R_k/8⌋ + 1`, `cubeRange`). -/
  collarRange : ℕ
  /-- The last term `Σ_{j=1}^{k} 2 C_{S'} L^{k-j} ρ_j e^{-c_att N^{(j)}_min/M}` of
  `eq:insertion-bound`. -/
  wrapBound : ℝ
  /-- The bound `A^×_j = P_j(𝒞) [C_cr 𝔞_j e^{-ν_× d_j/M} + 𝟏_𝐑(j) C^𝐑_cr 𝔢̄(g_j)
  e^{-ν d_j/(2 u_⋆ M)}]` of the cross species made at the step `j` ([WL] `eq:cross-bound`). -/
  crossBound : ℕ → ℝ
  /-- The factor `2^{k-j+1}` by which the masses of the cross species made at the step `j` may
  have grown by the step `k` ([WL] `eq:cross-bound`): an `𝐑`-operation multiplies them by at most
  `1 + C_𝐑 𝔢_k ≤ 2` ([WL] `sec:assembly`, "The cross species on the other terms"; Supplement
  `S-prop:operation-groups`(iv)), once at each of the steps `j, …, k`.  Before the operation of the
  step `k` it is `2^{k-j}` (`TubeSetting.runBoundsBeforeOperation`). -/
  crossGrowth : ℕ → ℝ
  /-- The bound `C_c ρ_k` of the supremum form `eq:sup-clause` of the deviation species. -/
  supBound : ℝ
  /-- The radius `𝖺_k = ½ c_𝖿 min(α_{0,k}, α_{1,k})` of the sets `𝒮_k(U)` of the space of the step
  ([WL] `eq:step-radius`, `eq:space-of-step`). -/
  stepRadius : ℝ
  /-- The bound `2 C_{S'} ρ_k` of the groups made at the step at a traversal or a cube
  (`eq:production-clause`). -/
  productionBound : ℝ
  /-- The bound `2 C_{S'} ρ_k e^{-ν_× d_k/M}` of the groups of the cross species made at the step
  at a traversal or a cube (`eq:species-production`). -/
  crossProductionBound : ℝ
  /-- The bound `2 C_{S'} ρ_k e^{-c_att N^{(k)}_min/M}` of the groups of the wrapping species made
  at the step at a traversal or a cube (`eq:species-production`). -/
  wrapProductionBound : ℝ

/-- **The numbers of the bounds are nonnegative**, except the coefficients `C ρ̂_k` and `C ρ_{t,k}`
of the two terms of `eq:insertion-bound` which vanish without a large-field region (the run forms
`ρ_{t,k} = C_t g_k (1 + 2 r_k)` from the coupling, whose sign the parameters of a step do not fix;
`insertionBound_nonneg` asks for them separately). -/
structure DressedLoopBounds.Nonneg (b : DressedLoopBounds) : Prop where
  constBound : 0 ≤ b.constBound
  localBound : ∀ j, 0 ≤ b.localBound j
  devCoeff : 0 ≤ b.devCoeff
  wrapBound : 0 ≤ b.wrapBound
  crossBound : ∀ j, 0 ≤ b.crossBound j
  crossGrowth : ∀ j, 0 ≤ b.crossGrowth j
  supBound : 0 ≤ b.supBound
  productionBound : 0 ≤ b.productionBound
  crossProductionBound : 0 ≤ b.crossProductionBound
  wrapProductionBound : 0 ≤ b.wrapProductionBound

variable {Λ : ℝ}

/-- **The right side of the insertion bound** ([WL] `eq:insertion-bound`) at the traversal `𝔫` of
the step `k` of the loops `γ`, for the background `U = U_k` of a term with the label `ℓ`:

`C_χ ρ̃_k δ*_𝔫(U_k) + C ρ̂_k e^{-c_att d_k(𝔫)/M} + C ρ_{t,k} 𝔪_k(𝔫) + Σ_j 2 C_{S'} L^{k-j} ρ_j …`,

with the deviation `δ*_𝔫` over the plaquettes of `Ω_k` (`deviationQuantity`, the radii
`C_box M (t + 1)` in units of the scale `k`), the distance `d_k(𝔫)` from `𝔫` to `Z_k` in units of
the scale `k` (no decay if `Z_k = ∅`), and the marks of the cubes of `π_k` in the collar of `2q`
layers about `Z_k` (`markSum`, with `q = b.collarRange`, [WL]'s `𝗊_k` or a bound of it). -/
def insertionBound (c : DressedLoopConstants Λ) (b : DressedLoopBounds) {k : ℕ}
    (ℓ : Label C k) {κ : Type*} (γ : κ → List (Bond C.size)) (U : GField G C.size)
    (𝔫 : κ × ℕ) : ℝ :=
  let S := traversalSites γ (C.L ^ k) 𝔫
  b.devCoeff * deviationQuantity c.tailRate (ℓ.Ω k) S (C.L ^ k) (boxConstant * C.M) U +
    b.attCoeff * expDecay (c.catt / (C.M * C.L ^ k)) (setDist S (ℓ.Z k)) +
    b.markCoeff * markSum (C.pi k ℓ.ord_le) (ℓ.Z k) (2 * b.collarRange)
      (c.cmark / (C.M * C.L ^ k)) S +
    b.wrapBound

theorem insertionBound_nonneg (c : DressedLoopConstants Λ) {b : DressedLoopBounds}
    (hb : b.Nonneg) (hatt : 0 ≤ b.attCoeff) (hmark : 0 ≤ b.markCoeff) {k : ℕ} (ℓ : Label C k)
    {κ : Type*} (γ : κ → List (Bond C.size)) (U : GField G C.size) (𝔫 : κ × ℕ) :
    0 ≤ insertionBound c b ℓ γ U 𝔫 := by
  have := hb.devCoeff
  have := hb.wrapBound
  have := deviationQuantity_nonneg c.tailRate (ℓ.Ω k) (traversalSites γ (C.L ^ k) 𝔫) (C.L ^ k)
    (boxConstant * C.M) U
  have := expDecay_nonneg (c.catt / (C.M * C.L ^ k))
    (setDist (traversalSites γ (C.L ^ k) 𝔫) (ℓ.Z k))
  have := markSum_nonneg (C.pi k ℓ.ord_le) (ℓ.Z k) (2 * b.collarRange)
    (c.cmark / (C.M * C.L ^ k)) (traversalSites γ (C.L ^ k) 𝔫)
  unfold insertionBound
  positivity

/-- **Without a large-field region** the insertion bound has only the deviation and the wrapping
term: `e^{-c_att d_k(𝔫)/M}` vanishes at the distance `⊤` from the empty set, and there are no
marks. -/
theorem insertionBound_of_Z_eq_empty (c : DressedLoopConstants Λ) (b : DressedLoopBounds) {k : ℕ}
    {ℓ : Label C k} (hZ : ℓ.Z k = ∅) {κ : Type*} (γ : κ → List (Bond C.size))
    (U : GField G C.size) (𝔫 : κ × ℕ) :
    insertionBound c b ℓ γ U 𝔫 = b.devCoeff * deviationQuantity c.tailRate (ℓ.Ω k)
      (traversalSites γ (C.L ^ k) 𝔫) (C.L ^ k) (boxConstant * C.M) U + b.wrapBound := by
  simp [insertionBound, hZ]

/-- **Without a large-field region the insertion bound is nonnegative** with nonnegative bounds:
it is the deviation and the wrapping term. -/
theorem insertionBound_nonneg_of_Z_eq_empty (c : DressedLoopConstants Λ) {b : DressedLoopBounds}
    (hb : b.Nonneg) {k : ℕ} {ℓ : Label C k} (hZ : ℓ.Z k = ∅) {κ : Type*}
    (γ : κ → List (Bond C.size)) (U : GField G C.size) (𝔫 : κ × ℕ) :
    0 ≤ insertionBound c b ℓ γ U 𝔫 := by
  rw [insertionBound_of_Z_eq_empty c b hZ]
  exact add_nonneg (mul_nonneg hb.devCoeff (deviationQuantity_nonneg _ _ _ _ _ _)) hb.wrapBound

end CoreLean.WilsonLoop
