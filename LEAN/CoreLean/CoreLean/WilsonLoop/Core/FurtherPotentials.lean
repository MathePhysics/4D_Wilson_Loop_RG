module

public import CoreLean.WilsonLoop.Core.MeanActivityTerm

@[expose] public section

/-!
# Data at pulled-back parameters and with further potentials — `prop:mean-integral`(iv)

`prop:mean-integral`(iv) of the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`) compares the
fluctuation integrals of data with the potentials `𝐕` and `𝐕 + 𝐖`, for small further potentials
`𝐖`: it adds `s𝐖` to the potentials, with a new complex parameter `s` in the disc `|s| < ρ`, and
applies the lemma of Schwarz in `s`.  This file provides the data and their settings:

* the data at parameters pulled back along a map `φ : P' → P` (`FluctuationData.comapParam`), the
  data at `φ λ'`: holomorphic maps carry the setting along (`IsData.comapParam`,
  `IsActivitySetting.comapParam`, `IsMeanActivitySetting.comapParam`), and their terms are those of
  the data at `φ λ'` (`FluctuationData.paramTerm_comapParam`);
* the data with the potentials `𝐕 + 𝐖` (`FluctuationData.addPotential`), for further potentials
  `𝐖` with the bounds of the part `𝐕''` of the potentials (`DomainGeometry.IsFurtherPotential`),
  which are data with `ε_V + ε_W` (`IsData.addPotential`);
* the data with the potentials `𝐕 + s𝐖` with the parameters `(λ, s)`
  (`FluctuationData.addSmulPotential`), which are the data `𝐕 + s𝐖` at every `s`
  (`FluctuationData.paramTerm_addSmulPotential`), `𝐕` at `s = 0` and `𝐕 + 𝐖` at `s = 1`.

## Main definitions

* `FluctuationData.comapParam`, `FluctuationData.addPotential`,
  `FluctuationData.addSmulPotential`.
* `DomainGeometry.IsFurtherPotential`: the conditions of `prop:mean-integral`(iv) on the further
  potentials `𝐖(Y; λ, A)`: Borel in `A`, reading the field on the bonds of `Y`, holomorphic in `λ`,
  and `|𝐖(Y; λ, A)| ≤ E₀ ε_W e^{-4/5 κ d_n(Y)}` below the threshold.

## Main statements

* `FluctuationData.IsData.addPotential`: data with further potentials of the constant `ε_W` are
  data with the constant `ε_V + ε_W` (the kernels of the potentials are unchanged).
* `IsMeanActivitySetting.addPotential`: the Core's "the data with the potentials `𝐕 + 𝐖` satisfy
  the hypotheses of the proposition with the same number `ε'_V`", when the shifted data have the
  constants `(κ, E₀, ε'_V - ε_W)`;
  `IsMeanActivitySetting.addSmulPotential`: the same for the data `𝐕 + s𝐖` on `𝓛 × {|s| < ρ}`
  (the proof of `prop:mean-integral`(iv)).

## Implementation notes

* **The further potentials** are added to the part `𝐕''` of the potentials, as in the Core's
  proof: `IsData.potential_decomposition` keeps the kernel `𝒬` of the data and bounds
  `𝐕'' + 𝐖`.
* **The threshold of `𝐖`.**  The Core asks the bound of `𝐖` for `‖A(b)‖ < 5/3 t`, the fields of
  data with a mean; the data shifted by `μ`, `‖μ(b)‖ ≤ t/3`, read `𝐖` at `A - μ` with
  `‖A(b)‖ < 4/3 t` (`DomainGeometry.IsFurtherPotential.shift`).

## References

* Core, `prop:mean-integral`(iv) and its proof, `def:fluctuation-data`, `def:data-mean`,
  `lem:data-mean`(i).
-/

open Metric Set

noncomputable section

namespace CoreLean.WilsonLoop

/-! ### Pulled-back parameters and further potentials -/

namespace FluctuationData

variable {T F P P' P'' ι 𝔊 : Type*} {E : 𝔊 → Type*} (D : FluctuationData T F P ι 𝔊 E)

/-- **The data at the parameters `φ λ'`**, for a map `φ : P' → P` of the parameters: the
potentials `𝐕(Y; φ λ', A)` and the marked factors `𝒳_G(φ λ', A)`; the cut-offs and the bonds of
the marked factors are unchanged. -/
@[simps]
def comapParam (φ : P' → P) : FluctuationData T F P' ι 𝔊 E where
  cutoff := D.cutoff
  potential y l := D.potential y (φ l)
  markedBonds := D.markedBonds
  marked G l := D.marked G (φ l)

@[simp]
theorem comapParam_id : D.comapParam id = D :=
  rfl

@[simp]
theorem comapParam_comapParam (φ : P' → P) (ψ : P'' → P') :
    (D.comapParam φ).comapParam ψ = D.comapParam (φ ∘ ψ) :=
  rfl

/-- **The data with the potentials `𝐕 + 𝐖`**, for further potentials `𝐖(Y; λ, A)`
(Core, `prop:mean-integral`(iv)); the cut-offs and the marked factors are unchanged. -/
@[simps]
def addPotential (W : ι → P → (T → F) → ℂ) : FluctuationData T F P ι 𝔊 E where
  cutoff := D.cutoff
  potential y l A := D.potential y l A + W y l A
  markedBonds := D.markedBonds
  marked := D.marked

@[simp]
theorem addPotential_zero : D.addPotential 0 = D := by
  cases D
  simp [addPotential]

theorem comapParam_addPotential (W : ι → P → (T → F) → ℂ) (φ : P' → P) :
    (D.addPotential W).comapParam φ = (D.comapParam φ).addPotential fun y l ↦ W y (φ l) :=
  rfl

/-- The shift of the data with further potentials is the shifted data with the shifted further
potentials. -/
theorem shift_addPotential [AddGroup F] (W : ι → P → (T → F) → ℂ) (μ : T → F) :
    (D.addPotential W).shift μ = (D.shift μ).addPotential fun y l A ↦ W y l (A - μ) :=
  rfl

theorem shift_comapParam [AddGroup F] (φ : P' → P) (μ : T → F) :
    (D.comapParam φ).shift μ = (D.shift μ).comapParam φ :=
  rfl

/-- **The data with the potentials `𝐕 + s𝐖`, with the parameters `(λ, s)`** (Core, the proof of
`prop:mean-integral`(iv)): at `(λ, s)` the potentials `𝐕(Y; λ, A) + s 𝐖(Y; λ, A)` and the marked
factors `𝒳_G(λ, A)`. -/
def addSmulPotential (W : ι → P → (T → F) → ℂ) : FluctuationData T F (P × ℂ) ι 𝔊 E :=
  (D.comapParam Prod.fst).addPotential fun y p A ↦ p.2 * W y p.1 A

/-- At a fixed `s`, the data `𝐕 + s𝐖` with the parameters `(λ, s)` are the data with the potentials
`𝐕 + s𝐖`. -/
theorem comapParam_addSmulPotential (W : ι → P → (T → F) → ℂ) (s : ℂ) :
    (D.addSmulPotential W).comapParam (fun l ↦ (l, s)) = D.addPotential (s • W) :=
  rfl

end FluctuationData

/-- **Further potentials** (Core, `prop:mean-integral`(iv)): functions `𝐖(Y; λ, A)` of the
domains `Y`, the parameters `λ ∈ 𝓛` and the fields `A`, Borel in `A`, reading the field on the
bonds of `Y` only, holomorphic in `λ ∈ 𝓛` and bounded by `E₀ ε_W e^{-4/5 κ d_n(Y)}` where
`ν(A(b)) < t` on the bonds of `Y`: the bounds of the part `𝐕''` of the potentials of
`eq:data-potential-bounds` with `ε_W` in the place of `ε_V`.  As for the potentials of the data
(`FluctuationData.IsData`), `𝐖` is asked to be Borel on the whole space. -/
structure DomainGeometry.IsFurtherPotential {T F P ι : Type*} [AddCommGroup F] [Module ℝ F]
    [MeasurableSpace F] [NormedAddCommGroup P] [NormedSpace ℂ P] (Y : DomainGeometry T ι)
    (ν : Seminorm ℝ F) (𝓛 : Set P) (κ E₀ εW t : ℝ) (W : ι → P → (T → F) → ℂ) : Prop where
  /-- `𝐖` is Borel in the field. -/
  measurable : ∀ y, ∀ l ∈ 𝓛, Measurable (W y l)
  /-- `𝐖(Y; λ, ·)` reads the field on the bonds of `Y` only. -/
  congr : ∀ y l (A A' : T → F), (∀ b ∈ Y.bonds y, A b = A' b) → W y l A = W y l A'
  /-- `𝐖` is holomorphic in the parameters, below the threshold. -/
  differentiableOn : ∀ y (A : T → F), (∀ b ∈ Y.bonds y, ν (A b) < t) →
    DifferentiableOn ℂ (fun l ↦ W y l A) 𝓛
  /-- `|𝐖(Y; λ, A)| ≤ E₀ ε_W e^{-4/5 κ d_n(Y)}` below the threshold. -/
  norm_le : ∀ y, ∀ l ∈ 𝓛, ∀ A : T → F, (∀ b ∈ Y.bonds y, ν (A b) < t) →
    ‖W y l A‖ ≤ E₀ * εW * Real.exp (-(4 / 5 * κ * Y.size y))

namespace DomainGeometry.IsFurtherPotential

variable {T F P ι : Type*} [AddCommGroup F] [Module ℝ F] [MeasurableSpace F]
  [NormedAddCommGroup P] [NormedSpace ℂ P] {Y : DomainGeometry T ι} {ν : Seminorm ℝ F}
  {𝓛 : Set P} {κ E₀ εW t : ℝ} {W : ι → P → (T → F) → ℂ}
  (hW : Y.IsFurtherPotential ν 𝓛 κ E₀ εW t W)
include hW

/-- Further potentials of the constant `ε_W` have every larger constant, for `E₀ ≥ 0`. -/
theorem mono {εW' : ℝ} (hE₀ : 0 ≤ E₀) (hε : εW ≤ εW') :
    Y.IsFurtherPotential ν 𝓛 κ E₀ εW' t W :=
  { hW with
    norm_le := fun y l hl A hA ↦ (hW.norm_le y l hl A hA).trans <|
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hε hE₀) (Real.exp_pos _).le }

/-- **Further potentials at parameters pulled back along a holomorphic map** `φ : P' → P` which
maps `𝓛'` into `𝓛`. -/
theorem comp {P' : Type*} [NormedAddCommGroup P'] [NormedSpace ℂ P'] {𝓛' : Set P'} {φ : P' → P}
    (hφ : DifferentiableOn ℂ φ 𝓛') (hmaps : MapsTo φ 𝓛' 𝓛) :
    Y.IsFurtherPotential ν 𝓛' κ E₀ εW t fun y l ↦ W y (φ l) where
  measurable y _ hl := hW.measurable y _ (hmaps hl)
  congr y l := hW.congr y (φ l)
  differentiableOn y A hA := (hW.differentiableOn y A hA).comp hφ hmaps
  norm_le y _ hl := hW.norm_le y _ (hmaps hl)

/-- **Further potentials times a bounded holomorphic function** `f` of the parameters, with
`|f| ≤ r` on `𝓛`, have the constant `r ε_W`. -/
theorem mul {f : P → ℂ} (hf : DifferentiableOn ℂ f 𝓛) {r : ℝ}
    (hfr : ∀ l ∈ 𝓛, ‖f l‖ ≤ r) :
    Y.IsFurtherPotential ν 𝓛 κ E₀ (r * εW) t fun y l A ↦ f l * W y l A where
  measurable y l hl := (hW.measurable y l hl).const_mul _
  congr y l A A' h := by rw [hW.congr y l A A' h]
  differentiableOn y A hA := hf.mul (hW.differentiableOn y A hA)
  norm_le y l hl A hA := by
    rw [norm_mul]
    have hr : 0 ≤ r := (norm_nonneg _).trans (hfr l hl)
    calc ‖f l‖ * ‖W y l A‖ ≤ r * (E₀ * εW * Real.exp (-(4 / 5 * κ * Y.size y))) :=
          mul_le_mul (hfr l hl) (hW.norm_le y l hl A hA) (norm_nonneg _) hr
      _ = _ := by ring

/-- **Shifted further potentials**: `A ↦ 𝐖(Y; λ, A - μ)` satisfies the conditions below a
threshold `t` at whose fields `ν(A(b) - μ(b)) < t'`, for `𝐖` below `t'` (Core, the proof of
`prop:mean-integral`(iv): `‖A(b)‖ < 4/3 t` and `‖μ(b)‖ ≤ t/3` give `‖A(b) - μ(b)‖ < 5/3 t`). -/
theorem shift [MeasurableSub F] {t' : ℝ} {μ : T → F} (hμ : ∀ b X, ν X < t' → ν (X - μ b) < t) :
    Y.IsFurtherPotential ν 𝓛 κ E₀ εW t' fun y l A ↦ W y l (A - μ) where
  measurable y l hl := (hW.measurable y l hl).comp (measurable_id.sub_const μ)
  congr y l A A' h := hW.congr y l _ _ fun b hb ↦ by simp [h b hb]
  differentiableOn y A hA := hW.differentiableOn y (A - μ) fun b hb ↦ hμ b _ (hA b hb)
  norm_le y l hl A hA := hW.norm_le y l hl (A - μ) fun b hb ↦ hμ b _ (hA b hb)

end DomainGeometry.IsFurtherPotential

/-! ### The conditions of the data -/

namespace FluctuationData

variable {T F P P' ι 𝔊 : Type*} {E : 𝔊 → Type*} [∀ G, NormedAddCommGroup (E G)]
  [∀ G, NormedSpace ℂ (E G)] [AddCommGroup F] [Module ℝ F] [NormedAddCommGroup P]
  [NormedSpace ℂ P] [NormedAddCommGroup P'] [NormedSpace ℂ P'] [MeasurableSpace F]
  [∀ G, MeasurableSpace (E G)] {D : FluctuationData T F P ι 𝔊 E} {Y : DomainGeometry T ι}
  {ν : Seminorm ℝ F} {𝓛 : Set P} {κ E₀ εV t : ℝ}

/-- **Data at parameters pulled back along a holomorphic map** `φ : P' → P` which maps `𝓛'` into
`𝓛` are data on `𝓛'`, with the same constants. -/
theorem IsData.comapParam (hD : D.IsData Y ν 𝓛 κ E₀ εV t) {𝓛' : Set P'} {φ : P' → P}
    (hφ : DifferentiableOn ℂ φ 𝓛') (hmaps : MapsTo φ 𝓛' 𝓛) :
    (D.comapParam φ).IsData Y ν 𝓛' κ E₀ εV t where
  εV_nonneg := hD.εV_nonneg
  measurable_cutoff := hD.measurable_cutoff
  cutoff_mem_Icc := hD.cutoff_mem_Icc
  cutoff_eq_one := hD.cutoff_eq_one
  cutoff_eq_zero := hD.cutoff_eq_zero
  measurable_potential y _ hl := hD.measurable_potential y _ (hmaps hl)
  potential_congr y l := hD.potential_congr y (φ l)
  differentiableOn_potential y A hA := (hD.differentiableOn_potential y A hA).comp hφ hmaps
  potential_decomposition y _ hl := hD.potential_decomposition y _ (hmaps hl)
  measurable_marked G _ hl := hD.measurable_marked G _ (hmaps hl)
  marked_congr G l := hD.marked_congr G (φ l)
  differentiableOn_marked G A hA := (hD.differentiableOn_marked G A hA).comp hφ hmaps
  bounded_marked G := (hD.bounded_marked G).imp fun _ hC _ hl ↦ hC _ (hmaps hl)

/-- **Data with further potentials** (Core, the proof of `prop:mean-integral`(iv)): if the data
have the constants `(κ, E₀, ε_V)` and the further potentials `𝐖` the constant `ε_W ≥ 0`, the data
with the potentials `𝐕 + 𝐖` have the constants `(κ, E₀, ε_V + ε_W)`: `𝐖` is added to the part
`𝐕''` of the potentials, whose kernels are unchanged. -/
theorem IsData.addPotential (hD : D.IsData Y ν 𝓛 κ E₀ εV t) {εW : ℝ}
    {W : ι → P → (T → F) → ℂ} (hW : Y.IsFurtherPotential ν 𝓛 κ E₀ εW t W) (hεW : 0 ≤ εW) :
    (D.addPotential W).IsData Y ν 𝓛 κ E₀ (εV + εW) t where
  εV_nonneg := add_nonneg hD.εV_nonneg hεW
  measurable_cutoff := hD.measurable_cutoff
  cutoff_mem_Icc := hD.cutoff_mem_Icc
  cutoff_eq_one := hD.cutoff_eq_one
  cutoff_eq_zero := hD.cutoff_eq_zero
  measurable_potential y l hl := (hD.measurable_potential y l hl).add (hW.measurable y l hl)
  potential_congr y l A A' h := by
    simp only [addPotential_potential, hD.potential_congr y l A A' h, hW.congr y l A A' h]
  differentiableOn_potential y A hA :=
    (hD.differentiableOn_potential y A hA).add (hW.differentiableOn y A hA)
  potential_decomposition y l hl A hA := by
    obtain ⟨K, hK, hV⟩ := hD.potential_decomposition y l hl A hA
    refine ⟨K, fun b b' X X' ↦ (hK b b' X X').trans ?_, ?_⟩
    · have := mul_nonneg (mul_nonneg (Real.exp_pos (-(2 * κ * (Y.size y + Y.numCubes y)))).le
        (apply_nonneg ν X)) (apply_nonneg ν X')
      simp only [mul_assoc] at this ⊢
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hεW) this
    · rw [addPotential_potential, add_sub_right_comm]
      refine (norm_add_le _ _).trans ?_
      have := hW.norm_le y l hl A hA
      linarith
  measurable_marked := hD.measurable_marked
  marked_congr := hD.marked_congr
  differentiableOn_marked := hD.differentiableOn_marked
  bounded_marked := hD.bounded_marked

end FluctuationData

/-! ### The settings of `lem:activity-term` and `lem:data-mean`(iii) -/

section Settings

variable {T F P P' ι 𝔊 E' Q W : Type*} {E : 𝔊 → Type*} [Fintype T] [Fintype ι] [Fintype 𝔊]
  [DecidableEq Q] [NormedAddCommGroup F] [NormedSpace ℝ F] [MeasurableSpace F]
  [NormedAddCommGroup P] [NormedSpace ℂ P] [NormedAddCommGroup P'] [NormedSpace ℂ P']
  [∀ G, NormedAddCommGroup (E G)] [∀ G, NormedSpace ℂ (E G)] [∀ G, MeasurableSpace (E G)]
  [NormedAddCommGroup E'] [NormedSpace ℂ E'] [NormedAddCommGroup W] [NormedSpace ℂ W]
  {K : FluctuationGeometry T ι 𝔊 Q} {D : FluctuationData T F P ι 𝔊 E}
  {m : ContinuousMultilinearMap ℂ E E'} {c : FibrePairing F W} {ν : Seminorm ℝ F} {𝓛 : Set P}
  {κ E₀ εV t κ₁ δI M Xsup cA CA ηm Cν : ℝ} {a : P → (T → F) × (T → F)}
  {Wp : ι → P → (T → F) → ℂ}

/-- **The setting of `lem:activity-term` at parameters pulled back** along a holomorphic map
`φ : P' → P` which maps the open set `𝓛'` into `𝓛`. -/
theorem IsActivitySetting.comapParam
    (h : IsActivitySetting K D m ν 𝓛 κ E₀ εV t κ₁ δI M Xsup cA CA) {𝓛' : Set P'} {φ : P' → P}
    (hφ : DifferentiableOn ℂ φ 𝓛') (hmaps : MapsTo φ 𝓛' 𝓛) (h𝓛' : IsOpen 𝓛') :
    IsActivitySetting K (D.comapParam φ) m ν 𝓛' κ E₀ εV t κ₁ δI M Xsup cA CA :=
  { h with
    isData := h.isData.comapParam hφ hmaps
    isMarkedOn := h.isMarkedOn
    isOpen := h𝓛'
    norm_marked_le := fun _ hl ↦ h.norm_marked_le _ (hmaps hl) }

/-- **The setting of `lem:activity-term` for data with further potentials**, once these are data
with the constants of the setting. -/
theorem IsActivitySetting.addPotential
    (h : IsActivitySetting K D m ν 𝓛 κ E₀ εV t κ₁ δI M Xsup cA CA)
    (hD : (D.addPotential Wp).IsData K.toDomainGeometry ν 𝓛 κ E₀ εV t) :
    IsActivitySetting K (D.addPotential Wp) m ν 𝓛 κ E₀ εV t κ₁ δI M Xsup cA CA :=
  { h with
    isData := hD
    isMarkedOn := h.isMarkedOn
    norm_marked_le := h.norm_marked_le }

namespace IsMeanActivitySetting

variable (h : IsMeanActivitySetting K D m c ν 𝓛 κ E₀ εV t κ₁ δI M Xsup cA CA ηm Cν a)
include h

/-- The set of the parameters of the setting of `lem:data-mean`(iii) is open. -/
theorem isOpen : IsOpen 𝓛 := by
  rcases 𝓛.eq_empty_or_nonempty with h𝓛 | ⟨l, hl⟩
  · exact h𝓛 ▸ isOpen_empty
  · exact (h.isActivitySetting hl).isOpen

/-- **The setting of `lem:data-mean`(iii) at parameters pulled back** along a holomorphic map
`φ : P' → P` which maps the open set `𝓛'` into `𝓛`, with the mean `λ' ↦ ã(φ λ')`. -/
theorem comapParam {𝓛' : Set P'} {φ : P' → P} (hφ : DifferentiableOn ℂ φ 𝓛')
    (hmaps : MapsTo φ 𝓛' 𝓛) (h𝓛' : IsOpen 𝓛') :
    IsMeanActivitySetting K (D.comapParam φ) m c ν 𝓛' κ E₀ εV t κ₁ δI M Xsup cA CA ηm Cν
      fun l ↦ a (φ l) where
  isMean := h.isMean.comp hφ hmaps
  norm_le_mul := h.norm_le_mul
  isActivitySetting_shift μ hμ := (h.isActivitySetting_shift μ hμ).comapParam hφ hmaps h𝓛'

/-- **The data with further potentials satisfy the hypotheses of `prop:mean-integral` with the same
`ε'_V`** (Core, `prop:mean-integral`(iv)): if the data shifted by every real `μ` with
`ν(μ(b)) ≤ t/3` have the constants `(κ, E₀, ε₀)` at the threshold `4/3 t` and the further
potentials `𝐖` the constant `ε_W ≥ 0` below `5/3 t`, with `ε₀ + ε_W = ε'_V`, then the data with
the potentials `𝐕 + 𝐖` are in the setting of `lem:data-mean`(iii) with `ε'_V` (the Core:
`ε₀ = ε_W = ½ε'_V`). -/
theorem addPotential [MeasurableSub F] {ε₀ εW : ℝ}
    (hD : ∀ μ : T → F, (∀ b, ν (μ b) ≤ t / 3) →
      (D.shift μ).IsData K.toDomainGeometry ν 𝓛 κ E₀ ε₀ (4 / 3 * t))
    (hW : K.toDomainGeometry.IsFurtherPotential ν 𝓛 κ E₀ εW (5 / 3 * t) Wp) (hεW : 0 ≤ εW)
    (hε : ε₀ + εW = εV) :
    IsMeanActivitySetting K (D.addPotential Wp) m c ν 𝓛 κ E₀ εV t κ₁ δI M Xsup cA CA ηm Cν a where
  isMean := h.isMean
  norm_le_mul := h.norm_le_mul
  isActivitySetting_shift μ hμ := (h.isActivitySetting_shift μ hμ).addPotential <| by
    rw [← hε]
    exact (hD μ hμ).addPotential (hW.shift fun b X hX ↦ by
      linarith [map_sub_le_add ν X (μ b), hμ b]) hεW

/-- **The data `𝐕 + s𝐖` on `𝓛 × {|s| < ρ}` satisfy the hypotheses of `prop:mean-integral` with the
same `ε'_V`** (Core, the proof of `prop:mean-integral`(iv)): as `addPotential`, for the further
potentials `s𝐖` of the constant `ρ ε_W`, with `ε₀ + ρ ε_W = ε'_V`; the mean is `ã(λ)`. -/
theorem addSmulPotential [MeasurableSub F] {ε₀ εW ρ : ℝ}
    (hD : ∀ μ : T → F, (∀ b, ν (μ b) ≤ t / 3) →
      (D.shift μ).IsData K.toDomainGeometry ν 𝓛 κ E₀ ε₀ (4 / 3 * t))
    (hW : K.toDomainGeometry.IsFurtherPotential ν 𝓛 κ E₀ εW (5 / 3 * t) Wp) (hεW : 0 ≤ εW)
    (hρ : 0 ≤ ρ) (hε : ε₀ + ρ * εW = εV) :
    IsMeanActivitySetting K (D.addSmulPotential Wp) m c ν (𝓛 ×ˢ ball 0 ρ) κ E₀ εV t κ₁ δI M Xsup
      cA CA ηm Cν fun p ↦ a p.1 := by
  have hmaps : MapsTo Prod.fst (𝓛 ×ˢ ball (0 : ℂ) ρ) 𝓛 := fun _ hp ↦ hp.1
  exact (h.comapParam differentiableOn_fst hmaps (h.isOpen.prod isOpen_ball)).addPotential
    (fun μ hμ ↦ (hD μ hμ).comapParam differentiableOn_fst hmaps)
    ((hW.comp differentiableOn_fst hmaps).mul differentiableOn_snd fun p hp ↦
      (mem_ball_zero_iff.1 hp.2).le) (mul_nonneg hρ hεW) hε

end IsMeanActivitySetting

end Settings

/-! ### The terms -/

namespace FluctuationData

variable {T F W P P' ι 𝔊 Q Q' E' : Type*} [Fintype T] [DecidableEq T] [NormedAddCommGroup F]
  [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
  [NormedAddCommGroup W] [NormedSpace ℂ W] [DecidableEq Q] [NormedAddCommGroup E']
  [NormedSpace ℂ E'] {E : 𝔊 → Type*} [∀ G, NormedAddCommGroup (E G)] [∀ G, NormedSpace ℂ (E G)]
  [Fintype ι] [Fintype 𝔊] (D : FluctuationData T F P ι 𝔊 E) (K : FluctuationGeometry T ι 𝔊 Q)
  (m : ContinuousMultilinearMap ℂ E E') (c : FibrePairing F W)
  (O : P → Finset Q → (Q' → ℂ) → ConditioningOperators T W)

/-- **The terms `f(Z₀; s)` of the data at pulled-back parameters** are those of the data at the
parameters `φ λ'`, with the operators at `φ λ'`. -/
theorem paramTerm_comapParam (φ : P' → P) (l : P') (a : (T → F) × (T → F)) :
    (D.comapParam φ).paramTerm K m c (fun l ↦ O (φ l)) l a = D.paramTerm K m c O (φ l) a :=
  rfl

/-- **The terms of the data `𝐕 + s𝐖` at `(λ, s)`** are those of the data with the potentials
`𝐕 + s𝐖` at `λ`. -/
theorem paramTerm_addSmulPotential (Wp : ι → P → (T → F) → ℂ) (l : P) (s : ℂ)
    (a : (T → F) × (T → F)) :
    (D.addSmulPotential Wp).paramTerm K m c (fun p ↦ O p.1) (l, s) a =
      (D.addPotential (s • Wp)).paramTerm K m c O l a :=
  rfl

/-- At `s = 1` the data `𝐕 + s𝐖` are the data with the potentials `𝐕 + 𝐖`. -/
theorem paramTerm_addSmulPotential_one (Wp : ι → P → (T → F) → ℂ) (l : P)
    (a : (T → F) × (T → F)) :
    (D.addSmulPotential Wp).paramTerm K m c (fun p ↦ O p.1) (l, 1) a =
      (D.addPotential Wp).paramTerm K m c O l a := by
  rw [paramTerm_addSmulPotential, one_smul]

/-- At `s = 0` the data `𝐕 + s𝐖` are the data. -/
theorem paramTerm_addSmulPotential_zero (Wp : ι → P → (T → F) → ℂ) (l : P)
    (a : (T → F) × (T → F)) :
    (D.addSmulPotential Wp).paramTerm K m c (fun p ↦ O p.1) (l, 0) a =
      D.paramTerm K m c O l a := by
  rw [paramTerm_addSmulPotential, zero_smul, addPotential_zero]

end FluctuationData

end CoreLean.WilsonLoop
