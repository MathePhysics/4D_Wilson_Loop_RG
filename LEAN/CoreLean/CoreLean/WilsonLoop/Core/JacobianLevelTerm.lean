import CoreLean.WilsonLoop.Core.JacobianPolymer
import CoreLean.WilsonLoop.Core.PairSpace
import CoreLean.WilsonLoop.Core.SequenceAveragesCovariance

/-!
# The Jacobian terms as functions of the fine configuration — `lem:pair-terms`

The Core's `lem:pair-terms` (`Continuum Limit Drafts/BALABAN_CORE.tex`) reads the numbers `𝗓_c` of
`lem:jacobian-factor`, and with them the polymer terms `𝖹(X) = Σ_{c : X_c = X} 𝗓_c`
(`eq:jacobian-polymer`, `Core/JacobianPolymer.lean`), at the average `M^n(𝐔)` of the configuration
`𝐔` of a pair of the fine lattice: `𝗓_c(𝐔) := 𝗓_c(M^n(𝐔))`.  This file reads the average `M^n` of
the complex configurations of a system of cubes as upstream's iterated average
`MultiscaleAverages.Mpow`, forms the terms `𝖹(X; 𝐔)` of the fine configurations, and proves their
properties as functions of `𝐔`.

## Main definitions

* `CoreLean.WilsonLoop.CubeSystem.levelAverage C r n U`: `M^n(U)` for a configuration `U` of the
  fine lattice of `C` (Core, `def:average`, with the logarithm on the ball of radius `r`):
  upstream's `Mpow`, read on `T^{(n)}` as the lattice with `L` times as many sites per side as
  `T^{(n+1)}`.
* `CoreLean.WilsonLoop.CubeSystem.levelGrid C n`: the cubes of `π_{n+1}` read on `T^{(n)}`, of side
  `L M` in units of `a_n`, with the same indices as `π_{n+1}`.
* `CoreLean.WilsonLoop.CubeSystem.jacobianLevelTerm C hG r n X U`: `𝖹(X; U)`, the term of
  `eq:jacobian-polymer` of a union `X` of cubes of `π_{n+1}` at `M^n(U)`.

## Main statements

* `CoreLean.WilsonLoop.CubeSystem.levelAverage_gauge`: **`lem:average`(iii) iterated**,
  `M^n(U^u) = M^n(U)^{u ∘ L^n}` for the gauge transformations with values in `G`
  (`MultiscaleAverages.Mpow_inBall_gauge`).
* `CubeSystem.norm_jacobianLevelTerm_le`, `CubeSystem.jacobianLevelTerm_eq_zero_of_lt`,
  `CubeSystem.sum_domains_jacobianLevelTerm`: **`lem:pair-terms`(ii)**, the bound
  `|𝖹(X; ·)| ≤ 22 d (M + 1)⁴`, the vanishing unless `d_{n+1}(X) ≤ 15`, and `Σ_X 𝖹(X) = Σ_c 𝗓_c`.
* `CubeSystem.jacobianLevelTerm_gauge`: **`lem:pair-terms`(ii), the invariance**, under the gauge
  transformations of the whole fine lattice with values in `G` (through `lem:average`(iii)).
* `CubeSystem.jacobianLevelTerm_congr`: `𝖹(X; U)` reads `M^n(U)` only on the bonds of `X`.
* `CubeSystem.exists_levelAverage_moveC_of_isPairSpaceRep` (sorried): **`lem:pair-terms`(i), the
  passage to `lem:jacobian-factor`**: at the representative `𝐔 = e^{i a₀ A'} U` of a pair of the
  space of `X ⊇ X_c` with small constants, `V = M^n(U)` satisfies the hypothesis of
  `lem:jacobian-factor` at `c`, and `M^n(e^{i a₀ A'} U) = e^{i B(A')} V` on the blocks of `c` with a
  form `B(A')` with values in `𝔤^c`, complex differentiable in `A'` and small
  (`lem:unit-objects`).
* `CubeSystem.exists_differentiableOn_jacobianLevelTerm_moveC`: **`lem:pair-terms`(i), (ii), the
  holomorphy**: at a fixed real part, `A' ↦ 𝖹(X; e^{i a₀ A'} U)` is holomorphic on the forms of the
  representatives of the pairs of the space of `X`.

## Implementation notes

* **The configuration of the pair.**  The terms are functions of the fine configuration; a pair
  `q` on `X` enters through its configuration continued by `1` (`PairOn.toConfig`), and the
  holomorphy through its representatives `e^{i a₀ A'} U`, as in the Core's proof.  The invariance
  under the gauge transformations of the sites of `X` alone, and the reading of the pair on the
  bonds of `X` only, follow from the locality of `M^n` along its backward cones in `X`
  (`CubeSystem.jacobianPairTerm_gauge`, `CubeSystem.jacobianLevelTerm_congr_of_eqOnBondsIn`,
  `Core/JacobianLevelLocality.lean`).
* **The holomorphy at a fixed real part.**  The Core asks the holomorphy of `𝖹(X; ·)` on an open
  subset of the manifold of pairs containing `𝔘^c` (sec:terms); here it is the complex
  differentiability in the forms `A'` of the representatives (`repForms`) at a fixed real part `U`.
* **The constant of the passage** `c₀` plays the role of the Core's `c'_Γ` of
  `eq:space-admissible`; the Core takes it from `lem:unit-second-entry` and the walks of the step,
  the statement here asks only for some positive constant depending on `G`, `r` and `L`.

## References

* Core, `def:average`, `lem:average`(iii), `lem:pair-terms`(i), (ii), `eq:jacobian-polymer`,
  `lem:jacobian-factor`, `lem:unit-objects`, `def:pair-space`, `eq:space-admissible`.
-/

open Finset Module

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

open WilsonLoop GaugeGroup Lattices SequenceIndex MultiscaleAverages

namespace WilsonLoop

/-! ### The average of order `n` on a system of cubes -/

namespace CubeSystem

variable (C : CubeSystem) {n : ℕ}

/-- The fine lattice of `C` has `L^n` times as many sites per side as `T^{(n)}`, read as the
lattice with `L` times as many sites per side as `T^{(n+1)}`. -/
theorem size_eq_pow_mul (hn : n + 1 ≤ C.k) :
    C.size = C.L ^ n * (C.L * C.cellNum (n + 1)) := by
  rw [C.L_mul_cellNum_succ (by omega)]
  exact (C.fineSize_cellNum (by omega)).trans (fineSize_eq _ _ _)

/-- `T^{(n)}` is upstream's lattice `T^{(n)}` (`nn h m_𝕋 k n` sites per side, `h` the half-width
of the blocks), read as the lattice with `L` times as many sites per side as `T^{(n+1)}`. -/
theorem nn_eq_L_mul_cellNum (hn : n + 1 ≤ C.k) :
    nn C.blockRadius C.mT C.k n = C.L * C.cellNum (n + 1) := by
  rw [C.L_mul_cellNum_succ (by omega), Scales.cellNum_eq_nn (by omega)]

/-- **The average `M^n(U)`** of a configuration `U` of the fine lattice of `C` (Core,
`def:average`): upstream's iterated average `MultiscaleAverages.Mpow` with the domain and the
logarithm of the Core (the ball of radius `r`, `Average.logU`), as `UnitForm.unitConfig`, a
configuration of `T^{(n)}`, read as the lattice with `L` times as many sites per side as
`T^{(n+1)}`. -/
def levelAverage (r : ℝ) (n : ℕ) (hn : n + 1 ≤ C.k) (U : Config N C.size) :
    Config N (C.L * C.cellNum (n + 1)) :=
  (Mpow C.blockRadius C.mT C.k (Average.InBall r) Average.logU (U.cast C.size_eq_nn) n).cast
    (C.nn_eq_L_mul_cellNum hn)

variable {C} {r : ℝ} {hn : n + 1 ≤ C.k}

/-- The average of the trivial configuration is trivial (`Mpow_inBall_one`). -/
@[simp]
theorem levelAverage_one : C.levelAverage r n hn (1 : Config N C.size) = 1 := by
  rw [levelAverage, Config.cast_one, Mpow_inBall_one (by omega), Config.cast_one]

/-- **`lem:average`(iii) on a system of cubes**: `M^n(U^u) = M^n(U)^{u ∘ L^n}` for a gauge
transformation of the fine lattice with values in `G` (`Mpow_inBall_gauge`), `L^n y` being the
site of the fine lattice of the site `y` of `T^{(n)}` (upstream's `SFCov.ups`). -/
theorem levelAverage_gauge {G : GaugeGroup N} (U : Config N C.size) {u : Site C.size → GLN}
    (hu : ∀ x, u x ∈ G.carrier) :
    C.levelAverage r n hn (U.gauge u) = (C.levelAverage r n hn U).gauge fun y ↦
      u ((SFCov.ups C.blockRadius C.mT C.k n (y.cast (C.nn_eq_L_mul_cellNum hn).symm)).cast
        C.size_eq_nn.symm) := by
  rw [levelAverage, Config.cast_gauge, Mpow_inBall_gauge _ (fun _ ↦ hu _) n (by omega),
    Config.cast_gauge]
  rfl

/-- `L ≤ M`: the block size `M = L^{e_M}` has `e_M ≥ 2`. -/
theorem L_le_M (C : CubeSystem) : C.L ≤ C.M := by
  have := C.eM₂_add_two_le
  calc C.L = C.L ^ 1 := (pow_one _).symm
    _ ≤ C.L ^ C.eM := Nat.pow_le_pow_right C.L_pos (by omega)

/-- `2M < L M`, the side of the cubes of `π_{n+1}` in units of `a_n`. -/
theorem two_mul_M_lt (C : CubeSystem) : 2 * C.M < C.L * C.M := by
  have : 0 < C.M := pow_pos C.L_pos _
  have := C.three_le_L
  nlinarith

variable (C) in
/-- **The cubes of `π_{n+1}` read on `T^{(n)}`**: the grid of side `L M` (in units of `a_n`) with
the same cubes and the same indices as `π_{n+1}` (`CubeGrid.coarsen`). -/
def levelGrid (n : ℕ) (hn : n + 1 ≤ C.k) : CubeGrid (C.L * C.cellNum (n + 1)) :=
  (C.pi (n + 1) hn).coarsen (C.L ^ n) (C.L * C.M) (pow_pos C.L_pos _) (C.size_eq_pow_mul hn)
    (by rw [pi_side]; ring)

@[simp]
theorem levelGrid_side : (C.levelGrid n hn).side = C.L * C.M := rfl

theorem levelGrid_num : (C.levelGrid n hn).num = (C.pi (n + 1) hn).num := rfl

/-! ### The Jacobian terms of the fine configurations -/

variable {G : GaugeGroup N} (hG : G.LieInput)

/-- **The Jacobian term `𝖹(X; U)` of a union of cubes of `π_{n+1}`** (Core, `eq:jacobian-polymer`,
`lem:pair-terms`(ii)): `𝖹(X; U) = Σ_{c : X_c = X} 𝗓_c(M^n(U))`, the term `jacobianPolymerTerm` of
`X` at the average `M^n(U)` of the fine configuration `U` (`levelAverage`), the cubes of `π_{n+1}`
being read on `T^{(n)}` (`levelGrid`). -/
def jacobianLevelTerm (C : CubeSystem) (hG : G.LieInput) (r : ℝ) (n : ℕ) (hn : n + 1 ≤ C.k)
    (X : Finset (C.pi (n + 1) hn).Idx) (U : Config N C.size) : ℂ :=
  jacobianPolymerTerm hG r C.L (C.levelGrid n hn) C.M X (C.levelAverage r n hn U)

variable {X : Finset (C.pi (n + 1) hn).Idx}

/-- **The bound `|𝖹(X; U)| ≤ 22 d (M + 1)⁴`** (Core, `lem:pair-terms`(ii),
`eq:pair-terms-bounds`), at every configuration. -/
theorem norm_jacobianLevelTerm_le (U : Config N C.size) :
    ‖C.jacobianLevelTerm hG r n hn X U‖ ≤ 22 * finrank ℝ (LieSpace hG) * (C.M + 1) ^ 4 :=
  norm_jacobianPolymerTerm_le rfl C.three_le_L

/-- **`𝖹(X; U) = 0` unless `d_{n+1}(X) ≤ 15`** (Core, `lem:pair-terms`(ii)). -/
theorem jacobianLevelTerm_eq_zero_of_lt (h : 15 < (C.levelGrid n hn).linSize X)
    (U : Config N C.size) : C.jacobianLevelTerm hG r n hn X U = 0 :=
  jacobianPolymerTerm_eq_zero_of_lt (by rw [levelGrid_side]; exact C.two_mul_M_lt) h

variable (r) in
/-- **`Σ_X 𝖹(X; U) = Σ_c 𝗓_c(M^n(U))`** (Core, `eq:jacobian-polymer`), the sum over the polymers
of `π_{n+1}`. -/
theorem sum_domains_jacobianLevelTerm (U : Config N C.size) :
    ∑ X ∈ Cubes.domains (C.pi (n + 1) hn).num, C.jacobianLevelTerm hG r n hn X U =
      ∑ c, jacobianTerm hG r C.L (C.levelAverage r n hn U) c :=
  sum_domains_jacobianPolymerTerm (g := C.levelGrid n hn)

/-- **The gauge invariance of `𝖹(X; ·)`, on the whole lattice** (Core, `lem:pair-terms`(ii)): for
a gauge transformation `u` of the whole fine lattice with values in `G`, acting on the fine
configuration, `𝖹(X; U^u) = 𝖹(X; U)`; the average is covariant (`levelAverage_gauge`,
`lem:average`(iii)) and `𝖹(X)` is invariant at the average (`jacobianPolymerTerm_gauge`,
`lem:jacobian-factor`(v)).

The Core's invariance, under the gauge transformations of the sites of `X` acting on the pair, is
`CubeSystem.jacobianPairTerm_gauge` (`Core/JacobianLevelLocality.lean`), from this one and the
locality of `M^n` along its backward cones in `X`. -/
theorem jacobianLevelTerm_gauge (U : Config N C.size) {u : Site C.size → GLN}
    (hu : ∀ x, u x ∈ G.carrier) :
    C.jacobianLevelTerm hG r n hn X (U.gauge u) = C.jacobianLevelTerm hG r n hn X U := by
  rw [jacobianLevelTerm, levelAverage_gauge U hu]
  exact jacobianPolymerTerm_gauge (by have := C.L_le_M; omega) _ fun _ _ ↦ hu _

/-- **Locality of `𝖹(X; ·)` through the average** (Core, `lem:pair-terms`): `𝖹(X; U)` reads
`M^n(U)` only on the bonds of `T^{(n)}` with both ends in `X` (`jacobianPolymerTerm_congr_config`,
`L ≤ M`). -/
theorem jacobianLevelTerm_congr {U U' : Config N C.size}
    (h : ∀ σ x, x ∈ (C.levelGrid n hn).unionSites X →
      x + unit _ σ ∈ (C.levelGrid n hn).unionSites X →
        C.levelAverage r n hn U σ x = C.levelAverage r n hn U' σ x) :
    C.jacobianLevelTerm hG r n hn X U = C.jacobianLevelTerm hG r n hn X U' :=
  jacobianPolymerTerm_congr_config rfl C.L_le_M (C.two_le_cellNum _) h

/-! ### The pairs of the space of `X_c` -/

variable [NeZero N] {L : ℕ}

variable (L) in
/-- **The pairs of the space of `X_c` satisfy the hypotheses of `lem:jacobian-factor` at `c`**
(Core, `lem:pair-terms`(i), from `lem:unit-objects` and `lem:unit-maps`): for a radius `r` of the
logarithm (`GaugeGroup.IsLogRadius`) there is a constant `c₀ > 0`, depending on `G`, `r` and `L`,
such that for every system of cubes with the blocking
factor `L`, every positive bond `c` of `T^{(n+1)}`, every set `X` of fine sites which contains
`X_c` (the cubes of `π_{n+1}` meeting the ball of radius `M a_n` about `c_-`), the constants
`α₀, α₁ ≥ 0` with `4 M B_r α₀ + 2 α₁ < L c₀` (the Core's `eq:space-admissible`, `c₀` in the place
of `c'_Γ`) and every real part `U` of a pair on `X` with the conditions (i)–(iii) of
`def:pair-space` at the scale `n + 1`:

* the average `V = M^n(U)` satisfies the hypothesis of `lem:unit-average-bond` at `c` with a form
  with values in `𝔤` and a radius `ρ` (`IsRealNearTrivial`);
* there is a form `B(A')` of `T^{(n)}` with values in `𝔤^c`, complex differentiable at each form
  `A'` of the representatives (`repForms`), with `M^n(e^{i a₀ A'} U) = e^{i B(A')} V` on the bonds
  of the two blocks of `c` and `‖B(A')‖_c + ρ < c_um = jacobianHoloRadius r L`, the domain of the
  holomorphy of `𝗓_c` (`differentiableOn_jacobianTerm_moveC`).

Against the Core's statement: the condition `7 γ₀ < γ` is dropped (`γ₀` is free), and so is
`X_c ⊂ Λ`; the constants are `α₀, α₁ ≥ 0` instead of `> 0`; the conclusion is the hypothesis of
`lem:jacobian-factor` in the form of the ball `B¹(c)` (`IsRealNearTrivial`, `blockNorm`) rather
than through the pair itself; and the holomorphy is at a fixed real part `U`, in the forms `A'` of
the representatives, rather than on an open subset of the manifold of pairs containing `𝔘^c`
(sec:terms).

The Core's proof restricts the quadruple of the pair (`lem:space-admissible`) to a cube `□ ∈ 𝒟_n`
of the walks near `c_-` and reads `M^n(𝐔) = e^{iX} V` from `lem:unit-objects`.  Not yet proved:
it needs the holomorphy and the bounds of the iterated average near the trivial field
(`lem:unit-local-field`) on the cubes of `π_{n+1}`. -/
theorem exists_levelAverage_moveC_of_isPairSpaceRep (hG : G.LieInput) (hr : G.IsLogRadius r) :
    ∃ c₀ > 0, ∀ (C : CubeSystem), C.L = L → ∀ (P : PairSpaceParams N C G) (n : ℕ)
      (hn : n + 1 ≤ C.k) (c : Fin 4 × Site (C.cellNum (n + 1))) {X : Finset (Site C.size)},
      (C.pi (n + 1) hn).unionSites ((C.levelGrid n hn).jacobianCubes C.L C.M c) ⊆ X →
      ∀ {α₀ α₁ γ₀ : ℝ}, 0 ≤ α₀ → 0 ≤ α₁ → 4 * C.M * P.Br * α₀ + 2 * α₁ < C.L * c₀ →
      ∀ U : SupportField G X, (repForms C G P.βd P.Br (n + 1) α₀ α₁ γ₀ U).Nonempty →
      ∃ ρ : ℝ, IsRealNearTrivial C.L G (C.levelAverage r n hn (U.extend 1).toConfig) c ρ ∧
        ∃ B : Form1 N C.size → Fin 4 → Site (C.L * C.cellNum (n + 1)) → G.lieCSubmodule hG,
          (∀ A' ∈ repForms C G P.βd P.Br (n + 1) α₀ α₁ γ₀ U, DifferentiableAt ℂ B A') ∧
          ∀ A' ∈ repForms C G P.βd P.Br (n + 1) α₀ α₁ γ₀ U,
            (∀ σ x, blockPair C.L c.1 c.2 x → blockPair C.L c.1 c.2 (x + unit _ σ) →
              C.levelAverage r n hn
                  (AverageHolo.moveC (U.extend 1).toConfig ((C.spacing 0 : ℂ) • A')) σ x =
                AverageHolo.moveC (C.levelAverage r n hn (U.extend 1).toConfig)
                  (fun σ x ↦ (B A' σ x : Mat)) σ x) ∧
            blockNorm C.L c (fun σ x ↦ (B A' σ x : Mat)) + ρ < jacobianHoloRadius r C.L := by
  sorry

/-- **`A' ↦ 𝖹(X; e^{i a₀ A'} U)` is holomorphic on the representatives of the pairs of the space of
`X`** (Core, `lem:pair-terms`(i), (ii), the holomorphy): with the constant `c₀` of
`exists_levelAverage_moveC_of_isPairSpaceRep`, for a union `X` of cubes of `π_{n+1}`, the constants
`α₀, α₁ ≥ 0` with `4 M B_r α₀ + 2 α₁ < L c₀` and a real part `U` on the sites of `X`, the function
`A' ↦ 𝖹(X; e^{i a₀ A'} U)` is holomorphic on the forms of the representatives (`repForms`): each
`𝗓_c`, `X_c = X`, is `𝗓_c(e^{i B(A')} V)` there, holomorphic by `lem:jacobian-factor`(iii)
(`differentiableOn_jacobianTerm_moveC`).

The Core's holomorphy is on an open subset of the manifold of pairs containing `𝔘^c` (sec:terms);
here it is the complex differentiability on the forms of the representatives at a fixed real part,
the form in which `exists_levelAverage_moveC_of_isPairSpaceRep` gives it. -/
theorem exists_differentiableOn_jacobianLevelTerm_moveC (hG : G.LieInput) (hr : G.IsLogRadius r) :
    ∃ c₀ > 0, ∀ (C : CubeSystem), C.L = L → ∀ (P : PairSpaceParams N C G) (n : ℕ)
      (hn : n + 1 ≤ C.k) (X : Finset (C.pi (n + 1) hn).Idx) {α₀ α₁ γ₀ : ℝ}, 0 ≤ α₀ → 0 ≤ α₁ →
      4 * C.M * P.Br * α₀ + 2 * α₁ < C.L * c₀ →
      ∀ U : SupportField G ((C.pi (n + 1) hn).unionSites X),
        DifferentiableOn ℂ
          (fun A' ↦ C.jacobianLevelTerm hG r n hn X
            (AverageHolo.moveC (U.extend 1).toConfig ((C.spacing 0 : ℂ) • A')))
          (repForms C G P.βd P.Br (n + 1) α₀ α₁ γ₀ U) := by
  obtain ⟨c₀, hc₀, h⟩ := exists_levelAverage_moveC_of_isPairSpaceRep (L := L) hG hr
  refine ⟨c₀, hc₀, fun C hCL P n hn X α₀ α₁ γ₀ h₀ h₁ hα U ↦ ?_⟩
  rcases (repForms C G P.βd P.Br (n + 1) α₀ α₁ γ₀ U).eq_empty_or_nonempty with hU | hU
  · rw [hU]
    exact differentiableOn_empty
  unfold jacobianLevelTerm jacobianPolymerTerm
  refine DifferentiableOn.fun_sum fun c hc ↦ ?_
  simp only [mem_filter, mem_univ, true_and] at hc
  subst hc
  obtain ⟨ρ, hV, B, hB, hBA⟩ := h C hCL P n hn c subset_rfl h₀ h₁ hα U hU
  refine ((differentiableOn_jacobianTerm_moveC hG hr C.odd_L (C.two_le_cellNum _) hV).comp
    (fun A' hA' ↦ (hB A' hA').differentiableWithinAt) fun A' hA' ↦ (hBA A' hA').2).congr
    fun A' hA' ↦ ?_
  exact jacobianTerm_congr_config hG C.odd_L (C.two_le_cellNum _) (hBA A' hA').1

end CubeSystem

end WilsonLoop

end CoreLean
