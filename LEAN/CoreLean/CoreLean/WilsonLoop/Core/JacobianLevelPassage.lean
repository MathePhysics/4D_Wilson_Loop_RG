import CoreLean.WilsonLoop.Core.JacobianLevelLocality
import CoreLean.WilsonLoop.Core.StepCascade
import CoreLean.WilsonLoop.Core.StepCoordinateSetting

/-!
# The passage of the pairs to the hypotheses of `lem:jacobian-factor` — `lem:pair-terms`(i)

The Core's `lem:pair-terms`(i) (`Continuum Limit Drafts/BALABAN_CORE.tex`) states that for a pair
`(𝐔, 𝐉)` of the space of `X_c` (`def:pair-space`, the cubes of `π_{n+1}` near the bond `c` of
`T^{(n+1)}`), the average `M^n(𝐔)` satisfies the hypotheses of `lem:jacobian-factor` at `c`, so
that the number `𝗓_c(𝐔) := 𝗓_c(M^n(𝐔))` is defined, holomorphic in the form `A'` of
`𝐔 = e^{i a₀ A'} U` at a fixed real part `U`.  The hypotheses have a real part, the hypothesis of
`lem:unit-average-bond` at `c` for the real average `V = M^n(U)`, and a complex part,
`M^n(𝐔) = e^{iX} V` with a small form `X`, holomorphic in `A'`.

This file proves the real part from the plaquette condition (i) of `def:pair-space` alone, through
`prop:unit-linearising`(iv) at one bond (`exists_isNearTrivialWith_fieldAverage`), and states the
complex part, which needs the holomorphy of the iterated average near the trivial field
(`lem:unit-local-field`), as a separate lemma.  Together they give the hypotheses of
`lem:jacobian-factor`, and with them the holomorphy of the terms `𝖹(X; ·)` in the representatives.

## Main statements

* `CoreLean.WilsonLoop.CubeSystem.levelAverage_toConfig_eq_fieldAverage`: `M^n` of a gauge field
  on a system of cubes is the average `fieldAverage` of the scales, read on `T^{(n)}`.
* `CoreLean.WilsonLoop.CubeSystem.bondCells_subset_unionSites_jacobianCubes`: the two cells of
  order `n + 1` of a bond `c` of `T^{(n+1)}` lie in `X_c`.
* `CoreLean.WilsonLoop.CubeSystem.exists_isRealNearTrivial_levelAverage`: **the real part of
  `lem:pair-terms`(i)**: a gauge field whose plaquettes in `X_c` are at most `β (a₀/a_{n+1})²`
  has an average `M^n` with the hypothesis of `lem:unit-average-bond` at `c`, with a
  real form and the radius `r_0²/(32 L³)` (`IsRealNearTrivial`).
* `CoreLean.WilsonLoop.CubeSystem.exists_levelAverage_moveC_eq_of_isPairSpaceRep`: **the complex
  part of `lem:pair-terms`(i)** (not yet proved).
* `CoreLean.WilsonLoop.CubeSystem.exists_levelAverage_moveC_of_isPairSpaceRep`: **the pairs of the
  space of `X_c` satisfy the hypotheses of `lem:jacobian-factor` at `c`.**
* `CoreLean.WilsonLoop.CubeSystem.exists_differentiableOn_jacobianLevelTerm_moveC`:
  **`lem:pair-terms`(i), (ii), the holomorphy**: `A' ↦ 𝖹(X; e^{i a₀ A'} U)` is holomorphic on the
  forms of the representatives.

## Implementation notes

* **The holomorphy at a fixed real part.**  The Core asks the holomorphy of `𝖹(X; ·)` on an open
  subset of the manifold of pairs containing `𝔘^c` (sec:terms); here it is the complex
  differentiability in the forms `A'` of the representatives (`repForms`) at a fixed real part `U`.
* **The constant of the passage** `c₀` plays the role of the Core's `c'_Γ` of
  `eq:space-admissible`; the Core takes it from `lem:unit-second-entry` and the walks of the step,
  the statement here asks only for some positive constant depending on `G`, `r` and `L`.
* **The radius of the real part** is `r_0²/(32 L³)` (`unitNearRadius`), the radius which
  `prop:unit-linearising`(iv) gives; the complex part is stated with it, so that the two parts fit
  together under `‖X‖_c + ρ < c_um` (`jacobianHoloRadius`).
* The group `G` is compact, as in the Core (`def:group`): the real part reads the averages
  `fieldAverage` of the scales, which are formed with the compactness of `G`.

## References

* Core, `def:average`, `lem:pair-terms`(i), (ii), `lem:jacobian-factor`, `lem:unit-average-bond`,
  `prop:unit-linearising`(iv), `lem:unit-objects`, `lem:unit-local-field`, `def:pair-space`,
  `eq:space-admissible`.
-/

open Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

open WilsonLoop GaugeGroup Lattices SequenceIndex MultiscaleAverages

namespace WilsonLoop

namespace CubeSystem

variable {C : CubeSystem} {n : ℕ}

/-! ### The average of a gauge field -/

section Average

variable {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ}

/-- **`M^n` of a gauge field is the average of the scales**: on a system of cubes, the average
`levelAverage` of the configuration of a gauge field `V` is the configuration of the average
`fieldAverage` of the scales of `C`, read on `T^{(n)}` as the lattice with `L` times as many sites
per side as `T^{(n+1)}`. -/
theorem levelAverage_toConfig_eq_fieldAverage (hr : G.IsLogRadius r) (hn : n + 1 ≤ C.k)
    (V : GField G C.size) :
    C.levelAverage r n hn V.toConfig =
      ((fieldAverage C.toScales hr n (by omega) V).cast
        (C.L_mul_cellNum_succ (by omega)).symm).toConfig := by
  rw [levelAverage, ← GField.toConfig_cast, ← toConfig_fieldAverage_cast hr C.toScales,
    ← GField.toConfig_cast, GField.cast_cast]

end Average

/-! ### The cells of a bond lie in `X_c` -/

variable (C) in
/-- **The two cells of order `n + 1` of a bond `c` of `T^{(n+1)}` lie in `X_c`**, the union of the
cubes of `π_{n+1}` near `c` (`CubeGrid.jacobianCubes`): a fine site in the cell of `c_-` or `c_+`
lies in a cell of `T^{(n)}` whose point lies in the block of `c_-` or `c_+`
(`CubeGrid.mem_unionSites_jacobianCubes_of_blockIdx`). -/
theorem bondCells_subset_unionSites_jacobianCubes (hn : n + 1 ≤ C.k)
    (c : Fin 4 × Site (C.cellNum (n + 1))) :
    C.bondCells hn c ⊆
      (C.pi (n + 1) hn).unionSites ((C.levelGrid n hn).jacobianCubes C.L C.M c) := by
  intro x hx
  have e := C.L_mul_cellNum_succ (j := n) (by omega)
  have hdvd : (C.cells n (by omega)).side ∣ (C.cells (n + 1) hn).side :=
    Scales.grid_side_dvd _ _ (by omega)
  obtain ⟨w, hw⟩ : ∃ w : Site (C.L * C.cellNum (n + 1)),
      (w.cast e : Site (C.cellNum n)) = (C.cells n (by omega)).cubeOf x :=
    ⟨_, Site.cast_cast_symm e _⟩
  have hx' := CubeGrid.parent_cubeOf (C.cells_side_dvd_pi_succ hn)
    ((C.cells n (by omega)).centre ((C.cells n (by omega)).cubeOf x))
  rw [CubeGrid.cubeOf_centre, CubeGrid.parent_cubeOf (C.cells_side_dvd_pi_succ hn), ← hw,
    cubeOf_centre_cells C hn w] at hx'
  have hpw (σ : Fin 4) : CubeGrid.parent (C.cells n (by omega)) (C.cells (n + 1) hn)
      ((C.cells n (by omega)).cubeOf x) σ = blockIdx C.L (C.cellNum (n + 1)) (w σ) := by
    refine (Scales.parent_cells_apply hn _ σ).trans ?_
    rw [← hw, blockIdx_cast_apply]
  refine CubeGrid.mem_unionSites.2 (hx' ▸ CubeGrid.mem_unionSites.1
    (CubeGrid.mem_unionSites_jacobianCubes_of_blockIdx rfl C.L_le_M ?_))
  rw [Scales.mem_bondCells, ← CubeGrid.parent_cubeOf hdvd] at hx
  rcases hx with h | h
  · exact Or.inl fun σ ↦ (hpw σ).symm.trans (congrFun h σ)
  · exact Or.inr fun σ ↦ (hpw σ).symm.trans (congrFun h σ)

/-! ### The real part -/

variable [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ}

/-- **The real part of `lem:pair-terms`(i)** (Core, `lem:pair-terms`(i), through
`prop:unit-linearising`(iv) at one bond, `exists_isNearTrivialWith_fieldAverage`): for a radius
`r` of the logarithm there is `β > 0`, depending on `G`, `r` and `L`, such
that for every system of cubes with the blocking factor `L`, every bond `c` of `T^{(n+1)}`, every
set `X` of fine sites containing `X_c` and every gauge field `V` whose positive plaquettes in `X`
are at most `β (a₀/a_{n+1})²` (the condition (i) of `def:pair-space` at the scale `n + 1`, with
`α₀ ≤ β`), the average `M^n(V)` satisfies the hypothesis of `lem:unit-average-bond` at `c` with a
form with values in `𝔤` and the radius `r_0²/(32 L³)` (`IsRealNearTrivial`). -/
theorem exists_isRealNearTrivial_levelAverage (hr : G.IsLogRadius r) (L : ℕ) :
    ∃ β > (0 : ℝ), ∀ {C : CubeSystem}, C.L = L → ∀ {n : ℕ} (hn : n + 1 ≤ C.k)
      (c : Fin 4 × Site (C.cellNum (n + 1))) {X : Finset (Site C.size)},
      (C.pi (n + 1) hn).unionSites ((C.levelGrid n hn).jacobianCubes C.L C.M c) ⊆ X →
      ∀ V : GField G C.size,
      (∀ p ∈ plaquettesIn X, (plaqDev V p : ℝ) ≤ β * (C.spacing 0 / C.spacing (n + 1)) ^ 2) →
        IsRealNearTrivial C.L G (C.levelAverage r n hn V.toConfig) c (unitNearRadius r C.L) := by
  obtain ⟨β, hβ, h⟩ := exists_isNearTrivialWith_fieldAverage hr L
  refine ⟨β, hβ, fun {C} hCL n hn c X hX V hV ↦ ?_⟩
  have hsp : (C.spacing 0 / C.spacing (n + 1)) ^ 2 ≤ (C.spacing 0 / C.spacing n) ^ 2 :=
    pow_le_pow_left₀ (div_nonneg (C.spacing_pos 0).le (C.spacing_pos _).le)
      (div_le_div_of_nonneg_left (C.spacing_pos 0).le (C.spacing_pos n)
        (C.spacing_monotone n.le_succ)) 2
  obtain ⟨u, A, hu, hA, -⟩ := h (S := C.toScales) hCL hn c V hβ.le le_rfl fun x ν ρ hx ↦
    plaqDev_le_of_forall_mem_plaquettesIn (by positivity) (fun p hp ↦ (hV p hp).trans
      (mul_le_mul_of_nonneg_left hsp hβ.le))
      (hx.trans ((bondCells_subset_unionSites_jacobianCubes C hn c).trans hX))
  rw [levelAverage_toConfig_eq_fieldAverage hr]
  exact ⟨u, A, hu, hA⟩

/-- **The real part of `lem:pair-terms`(i) at the pairs of the space of `X_c`**: the average
`M^n(U)` of the real part `U` of a representative of a pair of the space of a set containing
`X_c`, with the conditions of `def:pair-space` at the scale `n + 1` and `α₀ ≤ β`, satisfies the
hypothesis of `lem:unit-average-bond` at `c` (`exists_isRealNearTrivial_levelAverage`, from the
condition (i) alone). -/
theorem exists_isRealNearTrivial_levelAverage_of_isPairSpaceRep (hr : G.IsLogRadius r)
    (L : ℕ) :
    ∃ β > (0 : ℝ), ∀ {C : CubeSystem}, C.L = L → ∀ {n : ℕ} (hn : n + 1 ≤ C.k)
      (c : Fin 4 × Site (C.cellNum (n + 1))) {X : Finset (Site C.size)},
      (C.pi (n + 1) hn).unionSites ((C.levelGrid n hn).jacobianCubes C.L C.M c) ⊆ X →
      ∀ {βd Br α₀ α₁ γ₀ : ℝ} {q : PairOn N X} {U : SupportField G X} {A' : Form1 N C.size},
      IsPairSpaceRep C G βd Br (n + 1) α₀ α₁ γ₀ q U A' → α₀ ≤ β →
        IsRealNearTrivial C.L G (C.levelAverage r n hn (U.extend 1).toConfig) c
          (unitNearRadius r C.L) := by
  obtain ⟨β, hβ, h⟩ := exists_isRealNearTrivial_levelAverage hr L
  exact ⟨β, hβ, @fun C hCL n hn c X hX βd Br α₀ α₁ γ₀ q U A' hq h₀β ↦
    h hCL hn c hX (U.extend 1) fun p hp ↦
      (hq.plaq_le p hp).trans (mul_le_mul_of_nonneg_right h₀β (sq_nonneg _))⟩

/-! ### The pairs of the space of `X_c` -/

variable {L : ℕ}

variable (L) in
/-- **The complex part of `lem:pair-terms`(i)** (Core, `lem:pair-terms`(i), from
`lem:unit-objects` and `prop:relative-average-order`): for a radius `r` of the logarithm there is a
constant `c₀ > 0`, depending on `G`, `r` and `L`, such that for every system of cubes with the
blocking factor `L`, every positive bond `c` of `T^{(n+1)}`, every set `X` of fine sites which
contains `X_c`, the constants `α₀, α₁ ≥ 0` with `4 M B_r α₀ + 2 α₁ < L c₀` (the Core's
`eq:space-admissible`, `c₀` in the place of `c'_Γ`) and every real part `U` on `X`, there is a form
`B(A')` of `T^{(n)}` with values in `𝔤^c`, complex differentiable at each form `A'` of the
representatives (`repForms`), with `M^n(e^{i a₀ A'} U) = e^{i B(A')} M^n(U)` on the bonds of the
two blocks of `c` and `‖B(A')‖_c + r_0²/(32 L³) < c_um = jacobianHoloRadius r L`, the domain of
the holomorphy of `𝗓_c` (`differentiableOn_jacobianTerm_moveC`) about the radius of the real part
(`exists_isRealNearTrivial_levelAverage`).

The Core's proof restricts the quadruple of the pair (`lem:space-admissible`) to a cube `□ ∈ 𝒟_n`
of the walks near `c_-` and reads `M^n(𝐔) = e^{iX} V` from `lem:unit-objects`.  Not yet proved:
its content for every odd `L ≥ 3` is the holomorphy and the bounds of the iterated average near
the real fields, `prop:relative-average-order`, with constants depending on `L` and `G`.
Upstream's `unitLocalField` (`lem:unit-local-field`) covers it for `28 ≤ L` only, the regime of
the Core from `sec:small-field` on (`L ≥ 28`, and `L ≥ 49` from `sec:cluster-expansion`), which
[WL]'s `eq:blocking-factor-condition` (`L ≥ 2^52`) contains. -/
theorem exists_levelAverage_moveC_eq_of_isPairSpaceRep (hG : G.LieInput)
    (hr : G.IsLogRadius r) :
    ∃ c₀ > 0, ∀ (C : CubeSystem), C.L = L → ∀ (P : PairSpaceParams N C G) (n : ℕ)
      (hn : n + 1 ≤ C.k) (c : Fin 4 × Site (C.cellNum (n + 1))) {X : Finset (Site C.size)},
      (C.pi (n + 1) hn).unionSites ((C.levelGrid n hn).jacobianCubes C.L C.M c) ⊆ X →
      ∀ {α₀ α₁ γ₀ : ℝ}, 0 ≤ α₀ → 0 ≤ α₁ → 4 * C.M * P.Br * α₀ + 2 * α₁ < C.L * c₀ →
      ∀ U : SupportField G X,
        ∃ B : Form1 N C.size → Fin 4 → Site (C.L * C.cellNum (n + 1)) → G.lieCSubmodule hG,
          (∀ A' ∈ repForms C G P.βd P.Br (n + 1) α₀ α₁ γ₀ U, DifferentiableAt ℂ B A') ∧
          ∀ A' ∈ repForms C G P.βd P.Br (n + 1) α₀ α₁ γ₀ U,
            (∀ σ x, blockPair C.L c.1 c.2 x → blockPair C.L c.1 c.2 (x + unit _ σ) →
              C.levelAverage r n hn
                  (AverageHolo.moveC (U.extend 1).toConfig ((C.spacing 0 : ℂ) • A')) σ x =
                AverageHolo.moveC (C.levelAverage r n hn (U.extend 1).toConfig)
                  (fun σ x ↦ (B A' σ x : Mat)) σ x) ∧
            blockNorm C.L c (fun σ x ↦ (B A' σ x : Mat)) + unitNearRadius r C.L <
              jacobianHoloRadius r C.L := by
  sorry

variable (L) in
/-- **The pairs of the space of `X_c` satisfy the hypotheses of `lem:jacobian-factor` at `c`**
(Core, `lem:pair-terms`(i), from `lem:unit-objects` and `lem:unit-maps`): for a radius `r` of
the logarithm (`GaugeGroup.IsLogRadius`) there is a constant `c₀ > 0`,
depending on `G`, `r` and `L`, such that for every system of cubes with the blocking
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

The real part is `exists_isRealNearTrivial_levelAverage_of_isPairSpaceRep` with `ρ = r_0²/(32 L³)`,
for `α₀ ≤ β`, which the bound on `α₀` gives for `c₀ ≤ 4 β` since `L ≤ M` and `B_r ≥ 1`; the complex
part is `exists_levelAverage_moveC_eq_of_isPairSpaceRep`.

Against the Core's statement: the condition `7 γ₀ < γ` is dropped (`γ₀` is free), and so is
`X_c ⊂ Λ`; the constants are `α₀, α₁ ≥ 0` instead of `> 0`; the conclusion is the hypothesis of
`lem:jacobian-factor` in the form of the ball `B¹(c)` (`IsRealNearTrivial`, `blockNorm`) rather
than through the pair itself; and the holomorphy is at a fixed real part `U`, in the forms `A'` of
the representatives, rather than on an open subset of the manifold of pairs containing `𝔘^c`
(sec:terms). -/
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
  obtain ⟨β, hβ, hreal⟩ := exists_isRealNearTrivial_levelAverage_of_isPairSpaceRep hr L
  obtain ⟨c₀, hc₀, hcx⟩ := exists_levelAverage_moveC_eq_of_isPairSpaceRep L hG hr
  refine ⟨min c₀ (4 * β), lt_min hc₀ (by positivity),
    fun C hCL P n hn c X hX α₀ α₁ γ₀ h₀ h₁ hα U ⟨A', q, hq⟩ ↦ ?_⟩
  have hα₀ : α₀ ≤ β := by
    have hL : (0 : ℝ) < C.L := by exact_mod_cast C.L_pos
    have hLM : (C.L : ℝ) ≤ C.M := by exact_mod_cast C.L_le_M
    have hBr := P.one_le_Br
    have : C.L * α₀ ≤ C.M * P.Br * α₀ := by
      have : (C.L : ℝ) ≤ C.M * P.Br := hLM.trans (le_mul_of_one_le_right (by positivity) hBr)
      exact mul_le_mul_of_nonneg_right this h₀
    have := hα.trans_le (mul_le_mul_of_nonneg_left (min_le_right c₀ (4 * β)) hL.le)
    nlinarith
  obtain ⟨B, hB, hBA⟩ := hcx C hCL P n hn c hX h₀ h₁
    (hα.trans_le (mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity))) U
  exact ⟨_, hreal hCL hn c hX hq hα₀, B, hB, hBA⟩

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
  obtain ⟨c₀, hc₀, h⟩ := exists_levelAverage_moveC_of_isPairSpaceRep L hG hr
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
