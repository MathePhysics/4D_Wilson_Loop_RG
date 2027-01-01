module

public import CoreLean.WilsonLoop.Core.LabelNoLargeFields
public import CoreLean.WilsonLoop.Core.LayerCubes
public import CoreLean.WilsonLoop.Core.LocalisationLocality
public import CoreLean.WilsonLoop.Core.StepBlockField

/-!
# The field of the localisation expansion at the step `n`

[WL] (`WILSON_LOOPS_CONTINUUM_LIMIT.tex`, `sec:localisation-expansion`) expands the words of the
step `k ≥ 1` on the term without large-field regions in parameters `s(Δ)` on the cubes `Δ` of the
grid `π_k`, through the field `𝐇(s, B') = 𝓗_k(s; 𝔟) - 𝓗_k(s; 0)` of Core `lem:step-field`, formed
with the operators with parameters of Core `def:parameter-operators` at the background
`(U_{k+1}, J(U_{k+1}))`, at the constraint field `𝔟 = a_k⁻¹B'` on `𝖻(Ω_{k+1})`.  Its properties
(a)–(c) are Core `prop:parameter-field` and `lem:step-field`, and the identification of the moved
background with the minimal configuration at the block field is Core `prop:action-fluctuation`
and `thm:background-field`(iii): the minimal configuration at the block field `e^{iB'}V^{(k)}` is a
gauge transform of `e^{iη𝐇(1, B')}U_{k+1}`, `η = L^{-k}`, for `‖B'‖ ≤ a₈`.
This last radius depends on the minimiser constants by Core `eq:coordinates-constant`.
Locality and the analytic bounds hold on the full complex field ball.

This file defines what such a field is, and the setting in which the Core gives it.  Its existence
with the numbers of the Core is `exists_stepLocalisationField` (`Core/LocalisationNumbers.lean`),
and the expansion of the words of the empty family at the step derived from it is in
`Core/StepLocalisationWords.lean`.

## Main definitions

* `HistoryTests.BoundaryChangeStep.MovesToBlockBackground` states (a′) for a field function.
* `HistoryTests.BoundaryChangeStep.IsLocalisationField S R ε εᵣ C_𝐇 𝐇`: `𝐇` is a field of the
  localisation expansion of the step `S`, with the radii `R`, `ε` and the constant `C_𝐇`, the
  locality (b) for the walls of `π_n`, reading `B'` on `𝖻(Ω_{n+1})` only, with the bound
  `|∇_{U_{n+1}}𝐇| ≤ C_𝐇|B'|` of (c), and (a′): at `‖B'‖ < εᵣ` the moved background
  `e^{iη𝐇(1, B')}U_{n+1}` is a gauge transform of the minimal configuration at the block field.
* `HistoryTests.BoundaryChangeStep.IsLocalisationSetting`: the hypotheses of Core
  `prop:parameter-field` and `prop:action-fluctuation` at the step, on the term without large-field
  regions, with the mean transports and `κ_s ≥ 0`.

## Main statements

* `HistoryTests.BoundaryChangeStep.IsLocalisationSetting.mono`: the setting is monotone in the
  threshold; `IsLocalisationSetting.le_threshold`: `ε₁ ≤ c` in it.
* `HistoryTests.BoundaryChangeStep.evaluationField_apply_of_notMem_of_isRegularData`,
  `HistoryTests.BoundaryChangeStep.evaluationField_apply_of_notMem`: `V^{(n)} = V_n` off
  `𝖻(Ω_{n+1})` (Core, the remark after `def:step-setting`, and `thm:minimiser`).
* `HistoryTests.BoundaryChangeStep.IsLocalisationField.norm_Dfw_le_norm_cubeIndicator`: the local
  bound `|∇_{U_{n+1}}𝐇_Y(s, B')| ≤ C_𝐇|B'|_Y` of `eq:localised-h-bound`.

## Implementation notes

* **The support.**  The step is taken with the numbers `M₁`, `R₂` of `thm:minimiser` for its
  support, those for which the Core's minimiser on the support is the minimal configuration
  (`HistoryTests.MinimiserSetting.axialMinimiser_mem`).
* **The setting.**  Core `prop:parameter-field` is stated "in the setting of
  `lem:second-operator-walks`(ii)", for an admissible quadruple and `γ ≤ c₁₂e^{-112κ₁}`, and Core
  `lem:step-field` and `prop:action-fluctuation` apply it at the background quadruple `(U_{n+1}, 0,
  0, J)`.  At the step the walk families of these lemmata are those built by the Core from the
  setting of the step (Core `thm:walk-structure`, `lem:minimiser-walks`,
  `lem:second-operator-walks`), the conditions of `lem:perturbed-block-inverse` and the hypotheses
  on the block size follow from `M ≥ M_*(κ₁)` (Core `def:block-size`), and the background quadruple
  is admissible for a number `γ` with `L³B₃ε₁ < γ` under `eq:background-admissible` (Core
  `lem:background-admissible`).  So `IsLocalisationSetting` asks the setting of the step, `M ≥
  M_*(κ₁)` and the smallness of `ε₁`: `M ε₁ ≤ c` (for `eq:background-admissible` and
  `thm:background-field`) and `ε₁ ≤ c e^{-112κ₁}` (for `L³B₃ε₁ < γ ≤ c₁₂e^{-112κ₁}`), with a
  threshold `c` given by the theorem (`LocalisationNumbers.threshold`,
  `Core/LocalisationNumbers.lean`).  The walk families and `γ` are internal to the proof.  The
  setting asks the mean transports (`UsesMeanTransports`), as `exists_isStepReferenceFamily` does,
  as a standing condition of the Core (`def:transports`: the rule is "fixed throughout an argument";
  `sec:fluctuation-field`, where `def:step-setting` and `prop:action-fluctuation` stand: "the mean
  transports are used, `𝔱 = m`"), and `κ_s ≥ 0`, a standing condition of the Core as well
  (`def:parameters`: `κ_s ∈ (0, 1]`), through which the constant `ε₁` of the regularity is a
  constant `ε' = 2L²(1 + κ_s)ε̂` of `lem:old-tests` (`HistoryTests.newDataConstant_div_eq`,
  `Core/NewDataConstant.lean`).
* **The field `B'`** is a `1`-form on all the bonds of `T^{(n)}`; the Core's constraint field
  `𝔟` is `a_n⁻¹B'` on `𝖻(Ω_{n+1})` and `0` on the other bonds of the layers, so that `𝐇` and the
  block field (`HistoryTests.BoundaryChangeStep.blockField`) read `B'` on `𝖻(Ω_{n+1})` only.
  Off `𝖻(Ω_{n+1})` the block field is `V_n`, which is `V^{(n)}` there
  (`HistoryTests.BoundaryChangeStep.evaluationField_apply_of_notMem`).
* **What is not stated.**  Two properties of [WL] (a), (c) are not fields of `IsLocalisationField`,
  for want of the objects: the Hölder bound of the differences, `5C_𝐇|B'|_Y`, needs the exponent
  `β_d` of Core `def:block-bounds`, which is not located in the Lean (upstream's `holderNorm` takes
  the exponent as a parameter); and the Landau condition `RD^*𝐇(1, B') = 0` needs the operator `R`
  of the step, which upstream has only on its own sequences (`PairConcrete`, `RealPreimage`), with
  no bridge to the step's sequence of domains.  Neither enters the expansion of the words of the
  empty family.

## References

* [WL], `sec:localisation-expansion`: (a)–(c), "The expansion of a word".
* Core (`BALABAN_CORE.tex`): `def:step-setting`, `def:block-size`, `thm:minimiser`,
  `lem:minimiser-walks`, `lem:second-operator-walks`, `prop:parameter-field`, `lem:step-field`,
  `lem:background-admissible`, `prop:action-fluctuation`, `thm:background-field`.
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

namespace WilsonLoop

open Cubes CubeGrid GaugeGroup

variable {N : ℕ} {C : CubeSystem} {G : GaugeGroup N} [CompactSpace G.carrier]

namespace HistoryTests.BoundaryChangeStep

variable {H : HistoryTests C G} {eM₁ R₂ : ℕ}
  {n : ℕ} {ℓ : Label C n} {hk : n < C.k} {σ : ℓ.StepChoice hk} (S : H.BoundaryChangeStep eM₁ R₂ σ)

/-! ### The field of the localisation expansion of a step -/

/-- The real move (a′) of [WL] `sec:localisation-expansion` for a function of the parameters
and the block field (Core `prop:action-fluctuation`, `thm:background-field`(iii)). At parameters
one, moving the background by `L⁻ⁿ f(1,B')` gives the block background up to gauge. -/
def MovesToBlockBackground (ε : ℝ)
    (f : ((C.pi n hk.le).Idx → ℂ) → Form1 N (C.cellNum n) → Form1 N C.size) : Prop :=
  ∀ (B' : Form1 N (C.cellNum n)) (hB' : ∀ μ x, B' μ x ∈ G.lie), ‖B'‖ < ε →
    ∃ (hmem : ∀ μ x, (((C.L : ℂ) ^ n)⁻¹ • f 1 B') μ x ∈ G.lie)
      (u : GaugeTransform G.carrier C.size),
      S.background.move (((C.L : ℂ) ^ n)⁻¹ • f 1 B') hmem = u • S.blockBackground B' hB'

/-- **`F` is a field of the localisation expansion of the step `S`** ([WL]
`sec:localisation-expansion`, (a)–(c); Core `prop:parameter-field`, `lem:step-field`,
`prop:action-fluctuation`): a field `F(s, B')` (in [WL] `𝐇(s, B')`) of the fine lattice, of the
parameters on the cubes of the grid `π_n` (side `M L^n`) and of a field `B'` of `T^{(n)}`, with
* the radius `R` of the parameters, the radius `ε` of the fields and the constant `C_𝐇` of its
  bound ([WL] (c), `eq:localised-h-bound`; in [WL] `R = e^{κ₁}`, `ε = c₁₂e^{-112κ₁}`,
  `C_𝐇 = 4C₁₉c₁(½, δ₅)e^{112κ₁}`);
* the locality (b) for the walls of `π_n`, with the cube of the initial site of each fine bond and
  the cube `CubeSystem.cellCube` of the initial site of each bond of `T^{(n)}`;
* `𝐇` reads `B'` on the bonds of `𝖻(Ω_{n+1})` only: the constraint field `𝔟` of [WL] is `a_n⁻¹B'`
  there and `0` on the other bonds of the layers;
* the second bound of `eq:localised-h-bound`, `|∇_{U_{n+1}}𝐇| ≤ C_𝐇|B'|`, in the units of the step:
  the covariant forward differences (`CoreLean.Dfw`) at the background `U_{n+1}` with the spacing
  `η = L^{-n}` of the fine lattice in these units;
* (a′): on the separate real ball `‖B'‖ < εᵣ` (Core `prop:action-fluctuation`,
  `eq:coordinates-constant`), for `B'` with values in `𝔤`, the move `η𝐇(1, B')` has values in
  `𝔤`, and the background `U_{n+1}` of the step moved by it is a gauge transform of the minimal
  configuration at the block field `e^{iB'}V^{(n)}`
  (`HistoryTests.BoundaryChangeStep.blockBackground`) ([WL] "The expansion of a word": "a gauge
  transform of the minimal configuration by (a) and Core, Theorem `thm:background-field`(iii)";
  Core `prop:action-fluctuation`).

The bounds are stated at `Y` the whole torus, as `LocalisationField.norm_le`; at a set `Y` of
cubes they follow by the locality (`IsLocalisationField.norm_Dfw_le_norm_cubeIndicator`).  The
Hölder bound of the differences in (c) and the Landau condition `RD^*𝐇(1, B') = 0` of (a) are not
stated: see the implementation notes of the module. -/
structure IsLocalisationField (R ε εᵣ CH : ℝ)
    (F : LocalisationField G C.size (C.cellNum n) (C.pi n hk.le).Idx) : Prop where
  /-- The radius of the parameters is `R`. -/
  paramRadius_eq : F.paramRadius = R
  /-- The radius of the fields is `ε`. -/
  fieldRadius_eq : F.fieldRadius = ε
  /-- The constant of the bound is `C_𝐇`. -/
  normConst_eq : F.normConst = CH
  /-- The locality (b) for the walls of `π_n`. -/
  isLocal : F.IsLocal (wallGraph (ZMod (C.pi n hk.le).num)) (fun _ x ↦ (C.pi n hk.le).cubeOf x)
    (fun _ y ↦ C.cellCube n hk.le y)
  /-- `𝐇` reads `B'` on `𝖻(Ω_{n+1})` only. -/
  toFun_eq_of_eqOn_stepBonds : ∀ ⦃s : (C.pi n hk.le).Idx → ℂ⦄
    ⦃B₁ B₂ : Fin 4 → Site (C.cellNum n) → Matrix (Fin N) (Fin N) ℂ⦄,
    (s, B₁) ∈ F.domain → (s, B₂) ∈ F.domain →
    (∀ μ x, (μ, x) ∈ C.stepBonds hk σ.region → B₁ μ x = B₂ μ x) → F s B₁ = F s B₂
  /-- The bound `|∇_{U_{n+1}}𝐇(s, B')| ≤ C_𝐇|B'|` of the covariant differences, in the units of
  the step. -/
  norm_Dfw_le : ∀ ⦃s : (C.pi n hk.le).Idx → ℂ⦄
    ⦃B' : Fin 4 → Site (C.cellNum n) → Matrix (Fin N) (Fin N) ℂ⦄, (s, B') ∈ F.domain →
    ∀ μ ν x, ‖Dfw ((C.L : ℂ) ^ n)⁻¹ S.background.toConfig ν (F s B' μ) x‖ ≤ CH * ‖B'‖
  /-- (a′): at `‖B'‖ < εᵣ` the moved background is a gauge transform of the minimal configuration
  at the block field. -/
  exists_move_eq_smul : S.MovesToBlockBackground εᵣ F

variable [NeZero N] {r : ℝ} {L : ℕ}

/-- **The setting of the localisation expansion at the step `S`** (Core `prop:parameter-field`,
`lem:step-field`, `prop:action-fluctuation`, on [WL]'s term without large-field regions), for the
numbers `K` of `thm:minimiser` with the block size `M_c = L^{eMc}` of the cubes, the data `D` of
the block size, a threshold `c`, the parameter `κ₁` of Core `def:block-size` and the constant `ε₁`
of the regularity of the data:
* the setting of `thm:minimiser` for the tests (`HistoryTests.MinimiserSetting`);
* the mean transports, `𝔱 = m` (`HistoryTests.UsesMeanTransports`), as a standing condition of the
  Core (`def:transports`: the rule is fixed throughout an argument; `sec:fluctuation-field`, before
  `def:step-setting`: the mean transports are used);
* `κ_s ≥ 0`, a standing condition of the Core (`def:parameters`: `κ_s ∈ (0, 1]`);
* [WL]'s term: the label of the step has no large-field regions (`Label.NoLargeFields`);
* the setting of the step (Core `def:step-setting`, `DomainSeq.IsStepSetting`) for the new
  sequence and the data of the step after it, with the numbers of the tests and `B₃` of `K`:
  `M ≥ M_c`, the data regular with the constant `ε₁`, `4B₃ε₁ ≤ a^v_1`;
* `κ₁ ≥ 1` and the block size `M ≥ M_*(κ₁)` (Core `def:block-size`, `BlockSizeData.IsBlockSize`);
* the smallness of `ε₁`: `M ε₁ ≤ c` and `ε₁ ≤ c e^{-112κ₁}` (see the implementation notes of the
  module: `eq:background-admissible`, `thm:background-field` and `L³B₃ε₁ < γ ≤ c₁₂e^{-112κ₁}`). -/
structure IsLocalisationSetting (K : MinimiserConstants G r L) (hr : G.IsLogRadius r)
    (hG : G.LieInput) (eMc : ℕ) (D : RetainedSmallField.BlockSizeData) (c κ₁ ε₁ : ℝ) : Prop where
  /-- The setting of `thm:minimiser` for the tests. -/
  minimiserSetting : H.MinimiserSetting K hr hG eMc
  /-- The tests use the mean transports (Core `def:transports`: the rule is "fixed throughout an
  argument"; `sec:fluctuation-field`: "the mean transports are used, `𝔱 = m`"). -/
  usesMeanTransports : H.UsesMeanTransports
  /-- The softness of the tests is nonnegative (Core `def:parameters`: `κ_s ∈ (0, 1]`). -/
  κs_nonneg : 0 ≤ H.κs
  /-- The label of the step has no large-field regions. -/
  noLargeFields : ℓ.NoLargeFields
  /-- The setting of the step (Core `def:step-setting`). -/
  isStepSetting : (ℓ.step σ S.hLR).toDomainSeq.IsStepSetting H.cubeTest.hr H.cubeTest.hG
    H.cubeTest.a₀v H.cubeTest.a₁v K.B₃ (C.L ^ eMc) n
    (Data.afterStep H.cubeTest.hr n hk S.V S.Vn) ε₁
  /-- `κ₁ ≥ 1` (Core `def:block-size`). -/
  one_le_κ₁ : 1 ≤ κ₁
  /-- The block size is at least `M_*(κ₁)` (Core `def:block-size`). -/
  isBlockSize : D.IsBlockSize κ₁ C.M
  /-- `M ε₁ ≤ c`. -/
  M_mul_le : (C.M : ℝ) * ε₁ ≤ c
  /-- `ε₁ ≤ c e^{-112κ₁}`. -/
  le_mul_exp : ε₁ ≤ c * Real.exp (-(112 * κ₁))

variable {S} {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput} {eMc : ℕ}
  {D : RetainedSmallField.BlockSizeData} {c c' κ₁ ε₁ : ℝ}

/-- **The setting of the localisation expansion is monotone in the threshold**: the setting with
the threshold `c'` is the setting with every `c ≥ c'`, the threshold entering through the upper
bounds `M ε₁ ≤ c` and `ε₁ ≤ c e^{-112κ₁}` only. -/
theorem IsLocalisationSetting.mono (h : S.IsLocalisationSetting K hr hG eMc D c' κ₁ ε₁)
    (hc : c' ≤ c) : S.IsLocalisationSetting K hr hG eMc D c κ₁ ε₁ :=
  { h with
    M_mul_le := h.M_mul_le.trans hc
    le_mul_exp := h.le_mul_exp.trans (mul_le_mul_of_nonneg_right hc (Real.exp_pos _).le) }

/-- **In the setting of the localisation expansion `ε₁ ≤ c`** for a threshold `c ≥ 0`:
`ε₁ ≤ c e^{-112κ₁}` and `κ₁ ≥ 1`. -/
theorem IsLocalisationSetting.le_threshold (h : S.IsLocalisationSetting K hr hG eMc D c κ₁ ε₁)
    (hc : 0 ≤ c) : ε₁ ≤ c :=
  h.le_mul_exp.trans (mul_le_of_le_one_right hc
    (Real.exp_le_one_iff.2 (by linarith [h.one_le_κ₁])))

end HistoryTests.BoundaryChangeStep

/-! ### The field `V^{(n)}` off `𝖻(Ω_{n+1})` -/

namespace HistoryTests.BoundaryChangeStep

variable [NeZero N] {r : ℝ} {L : ℕ} {H : HistoryTests C G} {K : MinimiserConstants G r L}
  {hr : G.IsLogRadius r} {hG : G.LieInput} {eMc Mc n : ℕ} {ℓ : Label C n} {hk : n < C.k}
  {σ : ℓ.StepChoice hk} {ε₁ : ℝ}

/-- **`V^{(n)} = V_n` off `𝖻(Ω_{n+1})`** (Core, the remark after `def:step-setting`: off `𝖻(𝒪)`
the field `V^{(n)}` "is given by `V`"; `thm:minimiser`: the minimal configuration `U_{n+1}` has
the data as averages): in the setting of `thm:minimiser` for the tests, on a label without
large-field regions and for data regular on the support of the step with a constant `ε₁ ≤ a^v_1`
(at `n = 0` the support is `Ω₁^∼`, for any region `Ω₁`), for a step whose support has the numbers
`M₁`, `R₂` of `thm:minimiser`, the field `V^{(n)} = M^n(U_{n+1})` is the field `V_n` of the step at
the bonds of `T^{(n)}` outside `𝖻(Ω_{n+1})`.  These are bonds of the layer `Γ_n` of the new sequence
(`Ω_n = 𝕋`), and the minimiser has the data `V_n` as averages there (`fieldsWithData`), at the
bonds with both ends in the support; at `n = 0` the other bonds carry the datum `V₀ = V_n` of the
continuation.  So the block field (`blockField`) is `e^{iB'}V^{(n)}` with the field `V^{(n)}` of
`prop:action-fluctuation`, which is `V_n` off `𝖻(Ω_{n+1})`. -/
theorem evaluationField_apply_of_notMem_of_isRegularData (S : H.BoundaryChangeStep K.eM₁ K.R₂ σ)
    (hS : H.MinimiserSetting K hr hG eMc) (hℓ : ℓ.NoLargeFields) (hε₁ : ε₁ ≤ H.cubeTest.a₁v)
    (hreg : IsRegularData H.cubeTest.hr (ℓ.step σ S.hLR).toDomainSeq S.W.sites
      (Data.afterStep H.cubeTest.hr n hk S.V S.Vn) ε₁)
    {μ : Fin 4} {x : Site (C.cellNum n)} (hb : (μ, x) ∉ C.stepBonds hk σ.region) :
    S.evaluationField μ x = S.Vn μ x := by
  rw [CubeSystem.mem_stepBonds, not_or] at hb
  by_cases hW : (C.cells n hk.le).centre x ∈ S.W.sites ∧
      (C.cells n hk.le).centre (x + unit _ μ) ∈ S.W.sites
  · have hlayer : (μ, x) ∈ (ℓ.step σ S.hLR).toDomainSeq.layerBonds n hk.le := by
      rw [DomainSeq.mem_layerBonds, Label.toDomainSeq_step_Ω, Function.update_self,
        Function.update_of_ne (Nat.succ_ne_self n).symm, hℓ.Ω_eq_univ le_rfl]
      exact ⟨Or.inl (mem_univ _), hb⟩
    exact hS.stepEvaluationField_apply_of_mem_layerBonds S.W hε₁ hreg hlayer hW.1 hW.2
  · obtain rfl : n = 0 := by
      by_contra hn
      have h1 : (ℓ.step σ S.hLR).toDomainSeq.Ω 1 = univ := by
        rw [Label.toDomainSeq_step_Ω, Function.update_of_ne (by omega), hℓ.Ω_eq_univ (by omega)]
      exact hW ⟨S.W.Ω_one_subset (h1 ▸ mem_univ _), S.W.Ω_one_subset (h1 ▸ mem_univ _)⟩
    obtain ⟨y, rfl⟩ : ∃ y : Site C.size, y.cast C.cellNum_zero.symm = x :=
      ⟨x.cast C.cellNum_zero, Site.cast_symm_cast _ _⟩
    have hy : (μ, y) ∉ bondsIn S.W.sites := by
      have h₁ : (C.cells 0 hk.le).centre (y.cast C.cellNum_zero.symm) = y :=
        C.centre_cells_zero_cast y
      have h₂ : (C.cells 0 hk.le).centre (y.cast C.cellNum_zero.symm + unit _ μ) = y + unit _ μ :=
        C.centre_cells_zero_cast_add_unit y μ
      rw [mem_bondsIn]
      exact fun h ↦ hW ⟨(congrArg (· ∈ S.W.sites) h₁).mpr h.1,
        (congrArg (· ∈ S.W.sites) h₂).mpr h.2⟩
    have h₀ : fieldAverage C.toScales H.cubeTest.hr 0 hk.le S.background μ
        (y.cast C.cellNum_zero.symm) = S.background μ ((y.cast C.cellNum_zero.symm).cast
          C.cellNum_zero) :=
      GField.cast_apply_eq (C.fineSize_cellNum (j := 0) (by omega)) _ μ _
    rw [evaluationField_eq, h₀, Site.cast_cast_symm, background, stepMinimiser,
      stepBackgroundField, SupportField.extend_of_notMem _ _ hy, Data.background_apply,
      Data.afterStep_self]

/-- **`V^{(n)} = V_n` off `𝖻(Ω_{n+1})` in the setting of the step** (Core `def:step-setting`), where
the data are regular on the torus: the case of `evaluationField_apply_of_notMem_of_isRegularData`
with the constant `ε₁ ≤ a^v_1` of the setting. -/
theorem evaluationField_apply_of_notMem (S : H.BoundaryChangeStep K.eM₁ K.R₂ σ)
    (hS : H.MinimiserSetting K hr hG eMc) (hℓ : ℓ.NoLargeFields)
    (hset : (ℓ.step σ S.hLR).toDomainSeq.IsStepSetting H.cubeTest.hr H.cubeTest.hG
      H.cubeTest.a₀v H.cubeTest.a₁v K.B₃ Mc n (Data.afterStep H.cubeTest.hr n hk S.V S.Vn) ε₁)
    {μ : Fin 4} {x : Site (C.cellNum n)} (hb : (μ, x) ∉ C.stepBonds hk σ.region) :
    S.evaluationField μ x = S.Vn μ x :=
  S.evaluationField_apply_of_notMem_of_isRegularData hS hℓ (hset.le_a₁v_of_one_le K.one_le_B₃)
    (fun j hj p hp _ ↦ hset.isRegularData j hj p hp (subset_univ _)) hb

end HistoryTests.BoundaryChangeStep

/-! ### The local bound of the field -/

namespace HistoryTests.BoundaryChangeStep

variable {H : HistoryTests C G} {eM₁ R₂ : ℕ}
  {n : ℕ} {ℓ : Label C n} {hk : n < C.k} {σ : ℓ.StepChoice hk} {S : H.BoundaryChangeStep eM₁ R₂ σ}
  {R ε εᵣ CH : ℝ} {F : LocalisationField G C.size (C.cellNum n) (C.pi n hk.le).Idx}

/-- **The local bound of the covariant differences** ([WL] `sec:localisation-expansion`(c), the
second bound of `eq:localised-h-bound`: `|∇_{U_{n+1}}𝐇_Y(s, B')| ≤ C_𝐇|B'|_Y`): on the polydisc,
for parameters vanishing outside a set `Y` of cubes, the covariant differences of `𝐇(s, B')` at
`U_{n+1}`, in the units of the step, are at most `C_𝐇‖B'_Y‖`, with the restriction `B'_Y` of `B'` to
the bonds whose cube lies in `Y` (`cubeIndicator`), whose norm is `|B'|_Y`.  The field at `B'` is
the field at `B'_Y` (`LocalisationField.IsLocal.toFun_congr_right`), to which the bound
`IsLocalisationField.norm_Dfw_le` applies; the field `𝐇_Y` of [WL] at the parameters `s` on a
component `Y` of `𝔖` and `0` elsewhere is such a field. -/
theorem IsLocalisationField.norm_Dfw_le_norm_cubeIndicator (hF : S.IsLocalisationField R ε εᵣ CH F)
    {s : (C.pi n hk.le).Idx → ℂ} {B' : Fin 4 → Site (C.cellNum n) → Matrix (Fin N) (Fin N) ℂ}
    (hp : (s, B') ∈ F.domain) {Y : Finset (C.pi n hk.le).Idx} (hs : ∀ i ∉ Y, s i = 0)
    (μ ν : Fin 4) (x : Site C.size) :
    ‖Dfw ((C.L : ℂ) ^ n)⁻¹ S.background.toConfig ν (F s B' μ) x‖ ≤
      CH * ‖cubeIndicator (fun _ y ↦ C.cellCube n hk.le y) (Y : Set (C.pi n hk.le).Idx) B'‖ := by
  have hpY : (s, cubeIndicator (fun _ y ↦ C.cellCube n hk.le y) (Y : Set _) B') ∈ F.domain :=
    F.mem_domain_of_norm_le hp le_rfl norm_cubeIndicator_le
  rw [hF.isLocal.toFun_congr_right hp hpY hs
    fun μ x h ↦ (cubeIndicator_of_mem (Finset.mem_coe.2 h)).symm]
  exact hF.norm_Dfw_le hpY μ ν x

end HistoryTests.BoundaryChangeStep

end WilsonLoop

end CoreLean
