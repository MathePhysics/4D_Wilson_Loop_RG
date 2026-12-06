import CoreLean.WilsonLoop.Core.RealUnitAverage
import CoreLean.WilsonLoop.GaugeGroup.HaarDensity
import CoreLean.WilsonLoop.Lattice.Glue

/-!
# The coordinates of the fluctuation and their Jacobian

A step of the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`, `sec:fluctuation-field`) integrates
the field `V_j` on a set `𝖻'` of bonds of the unit lattice with its averages `W` on a set `𝖼'` of
bonds of the block lattice held fixed.  It does so in the coordinates

`B'_W(B̃) = C_W B̃ - h_W D̃_W(C_W B̃)`, `Ψ(W, B̃) = e^{i B'_W(B̃)} V^ref_W`
(`eq:fluctuation-coordinates`),

where `B̃` is a function on `𝖻'^*` with values in `𝔤` and `V^ref_W` a reference field with the
averages `W`; the averages of `Ψ(W, B̃)` are `W`, `Ψ` is injective, and the Haar measure of `V_j`
is the image of `𝒥(W, B̃) dB̃ dW` (`thm:fluctuation-coordinates`, `eq:fluctuation-jacobian`), with
the Jacobian `eq:jacobian` built on the density `σ` of the Haar measure in exponential
coordinates (`lem:haar-density`, `GaugeGroup/HaarDensity.lean`).  This file defines these objects
and states the theorem.

## Main definitions

* `CoreLean.WilsonLoop.lieForm T B`: a function `B` on a finite set `T` of bonds with values in
  `𝔤`, extended by zero to a form (`lieForm_eq_sum`: the sum of the forms `δ_b B(b)`); and
  `compressForms T T' A`, the real linear map of such functions defined by a map `A` of forms.
* `CoreLean.WilsonLoop.lieRestrict T B`: the restriction of a form to `T`, with values projected
  onto `𝔤`, a left inverse of `lieForm` (`lieRestrict_lieForm`, `lieForm_lieRestrict`,
  `lieRestrict_unitProj_lieForm_starBonds`).
* `CoreLean.WilsonLoop.linearisedForm`, `linearisedField`: `B'_W(B̃)`, as a form and as a function
  on `𝖻'` with values in `𝔤`; `fluctCoord`: `Ψ(W, B̃)`, a gauge field on `𝖻'`
  (`eq:fluctuation-coordinates`).
* `CoreLean.WilsonLoop.fluctJacobian`: the Jacobian `𝒥(W, B̃)` (`eq:jacobian`), with its factors
  `unitQcLie` (`L q_c` as a real linear map of `𝔤`), `centralFactor` (`Π_c |det(L q_c)|⁻¹`, the
  factor `z^{(n)}` of `def:step-weights`(iii)) and `linearisingDet` (`det(I - h ∂D̃/∂B (C B̃))`).
* `CoreLean.WilsonLoop.coarseAverage`: the averages on `𝖼'` of a gauge field.
* `CoreLean.WilsonLoop.IsReferenceFamily`: the hypotheses of `thm:fluctuation-coordinates` on the
  family `W ↦ V^ref_W`.

## Main statements

* `thm:fluctuation-coordinates`: (i) `coarseAverage_glue_fluctCoord`, (ii) `injOn_fluctCoord`,
  `exists_fluctCoord_eq`; (iii) `integral_eq_integral_fluctCoord` (`eq:fluctuation-jacobian`),
  sorried.
* The steps of the proof of (i), (ii):
  `IsCoordinateSetting.norm_unitProj_le_unitFixedRadius_div_two`,
  `IsCoordinateSetting.norm_linearisedForm_le` (`‖C_W B̃‖_∞ ≤ a_7/2`, `‖B'_W(B̃)‖_∞ ≤ a_7`),
  `IsCoordinateSetting.unitAvgLog_unitLinearising` (`F(B') = L Q̃ B`),
  `IsCoordinateSetting.unitAvgLog_linearisedForm` (`F(B'_W(B̃)) = 0`),
  `IsCoordinateSetting.unitProj_lieForm_lieRestrict` (a form in the kernel of `Q̃` is `C` of its
  restriction to `𝖻'^*`), and `IsCoordinateSetting.blockAverage_glue_eq_iff` (the averages of
  `e^{iX} V^ref`, completed by the fixed field, are those of `V^ref` iff `F(X) = 0`); in a real
  setting (`IsRealCoordinateSetting`), `IsRealCoordinateSetting.linearisedForm_apply_mem_lie`,
  `IsRealCoordinateSetting.lieForm_linearisedField` (`B'_W(B̃)` has values in `𝔤`),
  `IsRealCoordinateSetting.norm_lieForm_linearisedField_le` and
  `IsRealCoordinateSetting.add_unitH_unitC_apply_mem_lie` (the inverse of the linearising
  transformation is real).
* `IsRealUnitAverage.bijective_unitQcLie`, `IsRealUnitAverage.centralFactor_pos`: in a real
  setting the real linear maps `L q_c` of `𝔤` are bijective and `Π_c |det(L q_c)|⁻¹ > 0`.

## Implementation notes

* **Values in `𝔤`.**  The Core's `B'_W(B̃)` has values in `𝔤` by `prop:unit-linearising`(ii)
  (reality of `D̃`) and `lem:unit-average-bond`(iv) (reality of `q_c`).  To have `Ψ(W, B̃)` a gauge
  field by definition, `linearisedField` projects the values of the form `linearisedForm` onto
  `𝔤` (`GaugeGroup.LieSpace.proj`), which changes nothing where they lie in `𝔤`: in a real setting
  `linearisedForm` is the extension by zero of `linearisedField`
  (`IsRealCoordinateSetting.lieForm_linearisedField`); likewise the
  determinants of `eq:jacobian`, "of real linear maps of `𝔤`", are those of the compressions
  `GaugeGroup.LieSpace.compress` of the maps `L q_c` and `h ∂D̃/∂B`, which are their restrictions
  where they preserve `𝔤`.
* **Fields on sets of bonds.**  A gauge field on `𝖻'` is a function `𝖻' → G`, with the product
  `Measure.pi` of the Haar measures; its averages on `𝖼'` are taken after gluing it with the fixed
  field off `𝖻'` (`GField.glue`), as in the Core.  A function on `𝖻'^*` with values in `𝔤` is a
  function `𝖻'^* → 𝔤` with the product of the Lebesgue measures of `𝔤` (`volume`).
* **The number `a_8`.**  The Core fixes a number `a_8` subject to the conditions
  `eq:coordinates-constant`, of which only the first, `(2 + 4 L³ C_ul) a_8 ≤ a_7`, is used in the
  proof of (i)–(iii) (the others serve `prop:action-fluctuation`).  The statements here hold for
  every `a_8` with this first condition, positive for (ii) (the image) and (iii), which includes
  the Core's `a_8`; (i) and the injectivity in (ii) do not need `a_8 > 0`.
* **The proof of (i), (ii)** follows the Core.  The reference fields are gauge fields, so that the
  setting is real (`IsRealCoordinateSetting.of_gField`, `Core/RealUnitAverage.lean`) and
  `B'_W(B̃)` has values in `𝔤`; the averages of `Ψ(W, B̃)` are those of `e^{iB'} V^ref`
  (`IsCoordinateSetting.blockAverage_glue_eq_iff`), and `prop:unit-linearising`(iii) gives (i).
  For the image, `B = B'' + h C̃(B'')` (`IsCoordinateSetting.eq_unitLinearising_add_unitH_unitC`)
  lies in the kernel of `Q̃` and has values in `𝔤`, and `C` reads `B` off the central bonds only
  (`unitProj_congr`), so that `B = C B̃` with `B̃` the restriction of `B` to `𝖻'^*`
  (`IsCoordinateSetting.unitProj_lieForm_lieRestrict`).  Upstream's
  proof (`CoreLean.RetainedUnit.fluct_avg`, `Bprime_inj`, `Bprime_surj`, `fluct_image`,
  `RetainedFluctuationCoordinates.lean`) is on the multiscale lattices and on configurations; the
  proofs here hold on every lattice `L m` with `m ≥ 3` and for the fields with values in `G`.
* **Lattice size.**  As in `Core/CoordinateSetting.lean`, the block lattice has at least three
  points per side.
* **Not stated.**  The paragraph "the case of a step" of the proof of
  `thm:fluctuation-coordinates` (`V^ref_W = V^{(n)}_W` is a reference family) needs the minimiser
  in the axial gauge of `thm:background-field` as a function of `W` and
  `prop:unit-linearising`(iv), neither of which is formalised yet.

## References

* Core, `def:group`, `def:unit-average`, `def:coordinate-setting`, `prop:unit-linearising`,
  `lem:haar-density`, `thm:fluctuation-coordinates`, `eq:fluctuation-coordinates`,
  `eq:fluctuation-jacobian`, `eq:jacobian`.
-/

open Function MeasureTheory Filter Topology

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

open GaugeGroup

namespace WilsonLoop

/-! ### Functions on sets of bonds with values in `𝔤` -/

section LieForm

variable {G : GaugeGroup N} {hG : G.LieInput} {n : ℕ}

variable (hG) in
/-- **A function on a finite set `T` of bonds with values in `𝔤`, extended by zero to a form**,
a real linear map. -/
def lieForm (T : Finset (Fin 4 × Site n)) : (T → LieSpace hG) →ₗ[ℝ] Form1 N n where
  toFun B μ x := if h : (μ, x) ∈ T then LieSpace.val (B ⟨(μ, x), h⟩) else 0
  map_add' B B' := by
    funext μ x
    by_cases h : (μ, x) ∈ T <;> simp [h]
  map_smul' a B := by
    funext μ x
    by_cases h : (μ, x) ∈ T <;> simp [h]

theorem lieForm_apply_of_mem {T : Finset (Fin 4 × Site n)} (B : T → LieSpace hG) {μ : Fin 4}
    {x : Site n} (h : (μ, x) ∈ T) : lieForm hG T B μ x = LieSpace.val (B ⟨(μ, x), h⟩) := by
  simp [lieForm, h]

theorem lieForm_apply_of_notMem {T : Finset (Fin 4 × Site n)} (B : T → LieSpace hG) {μ : Fin 4}
    {x : Site n} (h : (μ, x) ∉ T) : lieForm hG T B μ x = 0 := by
  simp [lieForm, h]

/-- The values of `lieForm` lie in `𝔤`. -/
theorem lieForm_apply_mem {T : Finset (Fin 4 × Site n)} (B : T → LieSpace hG) (μ : Fin 4)
    (x : Site n) : lieForm hG T B μ x ∈ G.lie := by
  by_cases h : (μ, x) ∈ T
  · rw [lieForm_apply_of_mem B h]
    exact LieSpace.val_mem _
  · rw [lieForm_apply_of_notMem B h]
    exact G.zero_mem_lie

/-- The value of `B` at a bond of `T` has a norm at most `‖lieForm T B‖_∞`. -/
theorem norm_val_le_norm_lieForm [NeZero n] {T : Finset (Fin 4 × Site n)} (B : T → LieSpace hG)
    (b : T) :
    ‖LieSpace.val (B b)‖ ≤ ‖lieForm hG T B‖ :=
  calc ‖LieSpace.val (B b)‖ = ‖lieForm hG T B b.1.1 b.1.2‖ := by rw [lieForm_apply_of_mem B b.2]
    _ ≤ ‖lieForm hG T B‖ := Form1.norm_apply_le _ _ _

/-- **`‖lieForm T B‖_∞ ≤ a`** if and only if the values of `B` have norms at most `a ≥ 0`. -/
theorem norm_lieForm_le_iff [NeZero n] {T : Finset (Fin 4 × Site n)} {B : T → LieSpace hG} {a : ℝ}
    (ha : 0 ≤ a) : ‖lieForm hG T B‖ ≤ a ↔ ∀ b, ‖LieSpace.val (B b)‖ ≤ a := by
  refine ⟨fun h b ↦ (norm_val_le_norm_lieForm B b).trans h, fun h ↦ ?_⟩
  refine (pi_norm_le_iff_of_nonneg ha).2 fun μ ↦ (pi_norm_le_iff_of_nonneg ha).2 fun x ↦ ?_
  by_cases hx : (μ, x) ∈ T
  · rw [lieForm_apply_of_mem B hx]
    exact h _
  · rw [lieForm_apply_of_notMem B hx, norm_zero]
    exact ha

/-- **`lieForm` as a sum of forms carried by one bond**: `B = Σ_{b ∈ T} δ_b B(b)`. -/
theorem lieForm_eq_sum {T : Finset (Fin 4 × Site n)} (B : T → LieSpace hG) :
    lieForm hG T B = ∑ b : T, Form1.single b.1 (LieSpace.val (B b)) := by
  funext μ x
  simp only [Finset.sum_apply]
  by_cases h : (μ, x) ∈ T
  · rw [lieForm_apply_of_mem B h, Finset.sum_eq_single ⟨(μ, x), h⟩ (fun b _ hb ↦
      Form1.single_apply_of_ne _ fun e ↦ hb (Subtype.ext e.symm)) (by simp)]
    exact (Form1.single_apply_self _ _).symm
  · rw [lieForm_apply_of_notMem B h]
    exact (Finset.sum_eq_zero fun b _ ↦ Form1.single_apply_of_ne _ fun e ↦ h (e ▸ b.2)).symm

/-- **A function on the central bonds as a form**: the function on `𝖻'` which vanishes on `𝖻'^*`
and has the values `ν(c)` at the central bonds `b_0(c)` (`CoordinateSets.bondSplit`) is the form
`Σ_{c ∈ 𝖼'} δ_{b_0(c)} ν(c)`. -/
theorem lieForm_bondSplit_symm_zero {L m : ℕ} [NeZero m] (S : CoordinateSets L m) (hL : Odd L)
    (ν : S.coarse → LieSpace hG) :
    lieForm hG S.fine ((S.bondSplit hL ℝ (LieSpace hG)).symm (0, ν)) =
      ∑ c : S.coarse, Form1.single (unitCentralBond L c.1) (LieSpace.val (ν c)) := by
  rw [lieForm_eq_sum, ← (S.bondEquiv hL).sum_comp, Fintype.sum_sum_type]
  simp [CoordinateSets.bondSplit_symm_apply_bondEquiv]

/-- **`C` changes nothing off the central bonds, on the functions on `𝖻'^*`**: `C B̃` vanishes off
`𝖻'` (Core, `def:unit-average`(iii); `unitProj_apply_of_forall_ne`). -/
theorem unitProj_lieForm_starBonds_apply_of_notMem_fine {L m : ℕ} [NeZero (L * m)] {r : ℝ}
    {V : Config N (L * m)} {S : CoordinateSets L m} (B : S.starBonds → LieSpace hG) {μ : Fin 4}
    {x : Site (L * m)} (h : (μ, x) ∉ S.fine) :
    unitProj r L V S.coarse (lieForm hG S.starBonds B) μ x = 0 := by
  rw [unitProj_apply_of_forall_ne (fun c hc e ↦ h (e ▸ S.unitCentralBond_mem c hc)),
    lieForm_apply_of_notMem _ fun h' ↦ h (S.starBonds_subset h')]

variable (hG) in
/-- **The restriction of a form to a finite set `T` of bonds, with its values projected onto
`𝔤`**: the function `b ↦ proj B(b)` on `T`, a real linear map.  It is a left inverse of `lieForm`
(`lieRestrict_lieForm`), and a right inverse on the forms with values in `𝔤` on `T` which vanish
off `T` (`lieForm_lieRestrict`). -/
def lieRestrict (T : Finset (Fin 4 × Site n)) : Form1 N n →ₗ[ℝ] (T → LieSpace hG) :=
  LinearMap.pi fun b ↦ LieSpace.proj hG ∘ₗ
    ((Form1.eval (N := N) b.1).toLinearMap.restrictScalars ℝ)

theorem lieRestrict_apply (T : Finset (Fin 4 × Site n)) (B : Form1 N n) (b : T) :
    lieRestrict hG T B b = LieSpace.proj hG (B b.1.1 b.1.2) :=
  rfl

/-- Where `B` has a value in `𝔤`, `lieRestrict` reads it without the projection. -/
theorem val_lieRestrict_apply_of_mem {T : Finset (Fin 4 × Site n)} {B : Form1 N n} {b : T}
    (h : B b.1.1 b.1.2 ∈ G.lie) : LieSpace.val (lieRestrict hG T B b) = B b.1.1 b.1.2 := by
  rw [lieRestrict_apply, LieSpace.proj_eq_mk h, LieSpace.val_mk]

@[simp]
theorem lieRestrict_lieForm (T : Finset (Fin 4 × Site n)) (X : T → LieSpace hG) :
    lieRestrict hG T (lieForm hG T X) = X := by
  funext b
  rw [lieRestrict_apply, lieForm_apply_of_mem X b.2, LieSpace.proj_val]

/-- **A form with values in `𝔤` on `T` which vanishes off `T` is the extension by zero of its
restriction to `T`.** -/
theorem lieForm_lieRestrict {T : Finset (Fin 4 × Site n)} {B : Form1 N n}
    (hB : ∀ b ∈ T, B b.1 b.2 ∈ G.lie) (h₀ : ∀ μ x, (μ, x) ∉ T → B μ x = 0) :
    lieForm hG T (lieRestrict hG T B) = B := by
  funext μ x
  by_cases h : (μ, x) ∈ T
  · rw [lieForm_apply_of_mem _ h, val_lieRestrict_apply_of_mem (hB _ h)]
  · rw [lieForm_apply_of_notMem _ h, h₀ μ x h]

/-- **`B̃` is the restriction of `C B̃` to `𝖻'^*`** (Core, `def:unit-average`(iii): `C B̃ = B̃` on
`𝖻'^*`), so that `B̃ ↦ C B̃` is injective. -/
theorem lieRestrict_unitProj_lieForm_starBonds {L m : ℕ} [NeZero (L * m)] {r : ℝ}
    {V : Config N (L * m)} {S : CoordinateSets L m} (B : S.starBonds → LieSpace hG) :
    lieRestrict hG S.starBonds (unitProj r L V S.coarse (lieForm hG S.starBonds B)) = B := by
  funext b
  rw [lieRestrict_apply, unitProj_apply_of_forall_ne (CoordinateSets.mem_starBonds.1 b.2).2,
    lieForm_apply_of_mem B b.2, LieSpace.proj_val]

variable (hG) in
/-- **The real linear map of the functions with values in `𝔤` defined by a real linear map `A` of
the forms**, from the functions on a finite set `T` of bonds of one lattice to those on a finite
set `T'` of bonds of another: `X ↦ (b ↦ proj (A X)(b))`, with `X` extended by zero.  If `A` maps
the forms with values in `𝔤` to themselves, it is the restriction of `A` followed by the
restriction to `T'`; the Core's determinant "of the functions on `𝖻'` with values in `𝔤`"
(`eq:jacobian`, `T = T'`) is that of such a map, and the constraint `L Q̃` of [WL]
`eq:gaussian-normalisation` is such a map from `𝖻(𝕋)` to `𝖼(𝕋)`. -/
def compressForms {n' : ℕ} (T : Finset (Fin 4 × Site n)) (T' : Finset (Fin 4 × Site n'))
    (A : Form1 N n →ₗ[ℝ] Form1 N n') : (T → LieSpace hG) →ₗ[ℝ] (T' → LieSpace hG) :=
  LinearMap.pi fun b ↦ LieSpace.proj hG ∘ₗ
    ((Form1.eval (N := N) b.1).toLinearMap.restrictScalars ℝ) ∘ₗ A ∘ₗ lieForm hG T

theorem compressForms_apply {n' : ℕ} (T : Finset (Fin 4 × Site n))
    (T' : Finset (Fin 4 × Site n')) (A : Form1 N n →ₗ[ℝ] Form1 N n') (X : T → LieSpace hG)
    (b : T') : compressForms hG T T' A X b = LieSpace.proj hG (A (lieForm hG T X) b.1.1 b.1.2) :=
  rfl

/-- Where `A` gives a value in `𝔤`, `compressForms` reads it without the projection: if `A` maps
the forms with values in `𝔤` on `T` to forms with values in `𝔤` on `T'`, `compressForms T T' A` is
the restriction of `A`. -/
theorem val_compressForms_apply_of_mem {n' : ℕ} {T : Finset (Fin 4 × Site n)}
    {T' : Finset (Fin 4 × Site n')} {A : Form1 N n →ₗ[ℝ] Form1 N n'} {X : T → LieSpace hG}
    {b : T'} (h : A (lieForm hG T X) b.1.1 b.1.2 ∈ G.lie) :
    LieSpace.val (compressForms hG T T' A X b) = A (lieForm hG T X) b.1.1 b.1.2 := by
  rw [compressForms_apply, LieSpace.proj_eq_mk h, LieSpace.val_mk]

end LieForm

/-! ### The coordinates `Ψ(W, B̃)` (`eq:fluctuation-coordinates`) -/

section Coordinates

variable {G : GaugeGroup N} (hG : G.LieInput) {m : ℕ} (r : ℝ) (L : ℕ)
  [NeZero (L * m)] (S : CoordinateSets L m)

/-- **The form `B'_W(B̃) = C_W B̃ - h_W D̃_W(C_W B̃)`** (Core, `eq:fluctuation-coordinates`), at the
reference configuration `V = V^ref_W`, for a function `B̃` on `𝖻'^*` with values in `𝔤` extended by
zero: the linearising transformation (`unitLinearising`) of `C_W B̃`. -/
def linearisedForm (V : Config N (L * m)) (B : S.starBonds → LieSpace hG) : Form1 N (L * m) :=
  unitLinearising r L V S.coarse (unitProj r L V S.coarse (lieForm hG S.starBonds B))

/-- **`B'_W(B̃)` as a function on `𝖻'` with values in `𝔤`** (Core, `eq:fluctuation-coordinates`):
the values of `linearisedForm` on `𝖻'`, projected onto `𝔤` (`lieRestrict`).  In a real setting
they lie in `𝔤` (by `prop:unit-linearising`(ii) and `lem:unit-average-bond`(iv)), and the
extension by zero of `linearisedField` is `linearisedForm`
(`IsRealCoordinateSetting.lieForm_linearisedField`; see the module docstring). -/
def linearisedField (V : Config N (L * m)) (B : S.starBonds → LieSpace hG) :
    S.fine → LieSpace hG :=
  fun b ↦ LieSpace.proj hG (linearisedForm hG r L S V B b.1.1 b.1.2)

theorem linearisedField_eq_lieRestrict (V : Config N (L * m)) (B : S.starBonds → LieSpace hG) :
    linearisedField hG r L S V B = lieRestrict hG S.fine (linearisedForm hG r L S V B) :=
  rfl

/-- **The coordinates `Ψ(W, B̃) = e^{i B'_W(B̃)} V^ref_W`** (Core, `eq:fluctuation-coordinates`), a
gauge field on `𝖻'`, for the reference field `V = V^ref_W`. -/
def fluctCoord (V : GField G (L * m)) (B : S.starBonds → LieSpace hG) : S.fine → G.carrier :=
  fun b ↦ LieSpace.expChart (linearisedField hG r L S V.toConfig B b) * V b.1.1 b.1.2

theorem fluctCoord_apply (V : GField G (L * m)) (B : S.starBonds → LieSpace hG) (b : S.fine) :
    fluctCoord hG r L S V B b =
      LieSpace.expChart (linearisedField hG r L S V.toConfig B b) * V b.1.1 b.1.2 :=
  rfl

variable {hG r L S}

/-- **Off the central bonds, `B'_W(B̃) = B̃`** (Core, after `thm:fluctuation-coordinates`):
`C_W B̃ = B̃` on `𝖻'^*`, and `h_W` vanishes there. -/
theorem linearisedForm_apply_of_mem_starBonds (V : Config N (L * m))
    (B : S.starBonds → LieSpace hG) {μ : Fin 4} {x : Site (L * m)} (h : (μ, x) ∈ S.starBonds) :
    linearisedForm hG r L S V B μ x = LieSpace.val (B ⟨(μ, x), h⟩) := by
  have hne := (CoordinateSets.mem_starBonds.1 h).2
  rw [linearisedForm, unitLinearising_apply, Pi.sub_apply, Pi.sub_apply,
    unitH_apply_of_forall_ne hne, sub_zero, unitProj_apply_of_forall_ne hne,
    lieForm_apply_of_mem B h]

/-- **`B'_W(B̃)` vanishes off `𝖻'`**: `C_W B̃` and `h_W D̃_W(C_W B̃)` are carried by `𝖻'^*` and by
the central bonds of `𝖼'`, which lie in `𝖻'`. -/
theorem linearisedForm_apply_of_notMem_fine (V : Config N (L * m))
    (B : S.starBonds → LieSpace hG) {μ : Fin 4} {x : Site (L * m)} (h : (μ, x) ∉ S.fine) :
    linearisedForm hG r L S V B μ x = 0 := by
  rw [linearisedForm, unitLinearising_apply, Pi.sub_apply, Pi.sub_apply,
    unitH_apply_of_forall_ne (fun c hc he ↦ h (he ▸ S.unitCentralBond_mem c hc)), sub_zero,
    unitProj_lieForm_starBonds_apply_of_notMem_fine B h]

/-- **Off the central bonds, `B'_W(B̃)(b) = B̃(b)`**, as elements of `𝔤`. -/
theorem linearisedField_apply_of_mem_starBonds (V : Config N (L * m))
    (B : S.starBonds → LieSpace hG) (b : S.fine) (h : b.1 ∈ S.starBonds) :
    linearisedField hG r L S V B b = B ⟨b.1, h⟩ := by
  rw [linearisedField, linearisedForm_apply_of_mem_starBonds V B h, LieSpace.proj_val]

/-- **Off the central bonds, `Ψ(W, B̃)` is the exponential chart** `B̃ ↦ e^{iB̃} V^ref_W` (Core,
after `thm:fluctuation-coordinates`). -/
theorem fluctCoord_apply_of_mem_starBonds (V : GField G (L * m))
    (B : S.starBonds → LieSpace hG) (b : S.fine) (h : b.1 ∈ S.starBonds) :
    fluctCoord hG r L S V B b = LieSpace.expChart (B ⟨b.1, h⟩) * V b.1.1 b.1.2 := by
  rw [fluctCoord_apply, linearisedField_apply_of_mem_starBonds _ B b h]

variable (hG r L S)

/-- **The map `L q_c` as a real linear map of `𝔤`** (Core, `eq:jacobian`, `def:step-weights`(iii)):
the compression to `𝔤` of `L q_c` (`unitQc`), which is its restriction where `q_c` preserves `𝔤`
(in a real setting, `lem:unit-average-bond`(iv), `LieSpace.compress_eq_restrict`).  At a complex
configuration `q_c` does not preserve `𝔤`, and `lem:jacobian-factor`(ii) takes instead the
determinant of the complex linear map `L q_c` of `𝔤^c`, which is not this one. -/
def unitQcLie (V : Config N (L * m)) (c : Fin 4 × Site m) : LieSpace hG →ₗ[ℝ] LieSpace hG :=
  LieSpace.compress hG (((L : ℂ) • unitQc r L V c).toLinearMap.restrictScalars ℝ)

/-- **The factor of the central bonds** (Core, `eq:step-constant`): `z = ∏_{c ∈ s} |det(L q_c)|⁻¹`
for a set `s` of bonds of the block lattice, the determinant being that of the real linear map
`L q_c` of `𝔤` (`unitQcLie`), as in `lem:jacobian-factor`(iv).  At a step, `s = 𝖼(Ω_{n+1})` and
`V` is the field of the data of `lem:old-tests`(ii), and this is `z^{(n)}` of
`def:step-weights`(iii).  This is the real determinant of `lem:jacobian-factor`(iv); at complex
fields `lem:jacobian-factor`(ii) uses the complex determinant on `𝔤^c`, not defined here. -/
def centralFactor (V : Config N (L * m)) (s : Finset (Fin 4 × Site m)) : ℝ :=
  ∏ c ∈ s, |LinearMap.det (unitQcLie hG r L V c)|⁻¹

/-- **The determinant of the linearising transformation** (Core, `eq:jacobian`, the last factor):
`det(I - h_W ∂D̃_W/∂B (C_W B̃))`, the determinant of a real linear map of the functions on `𝖻'`
with values in `𝔤`.  `h_W ∂D̃_W/∂B` is the complex derivative of `B ↦ h_W D̃_W(B)`, which reads
`D̃_W(B)` on `𝖼'` only (`unitH_congr`), where it is holomorphic
(`IsCoordinateSetting.differentiableOn_unitD_apply`). -/
def linearisingDet (V : Config N (L * m)) (B : S.starBonds → LieSpace hG) : ℝ :=
  LinearMap.det (LinearMap.id - compressForms hG S.fine S.fine
    ((fderiv ℂ (fun B ↦ unitH r L V S.coarse (unitD r L V B))
      (unitProj r L V S.coarse (lieForm hG S.starBonds B))).toLinearMap.restrictScalars ℝ))

/-- **The Jacobian `𝒥(W, B̃)`** (Core, `eq:jacobian`), at the reference configuration
`V = V^ref_W`:

`𝒥 = ∏_{c ∈ 𝖼'} (σ₀ |det(L q_c)|)⁻¹ ∏_{b ∈ 𝖻'} σ(B'_W(B̃)(b)) det(I - h_W ∂D̃_W/∂B (C_W B̃))`,

the first product being `σ₀^{-#𝖼'}` times the factor of the central bonds (`centralFactor`), with
the determinants of the real linear maps `L q_c` of `𝔤` (`unitQcLie`), the last determinant that
of a real linear map of the functions on `𝖻'` with values in `𝔤` (`linearisingDet`).  The three
factors come from the elimination of the central bonds, from the density of the Haar measure, and
from the linearising transformation. -/
def fluctJacobian [CompactSpace G.carrier] (V : Config N (L * m))
    (B : S.starBonds → LieSpace hG) : ℝ :=
  (haarDensityZero hG ^ S.coarse.card)⁻¹ * centralFactor hG r L V S.coarse *
    (∏ b, haarDensity hG (linearisedField hG r L S V B b)) * linearisingDet hG r L S V B

end Coordinates

/-! ### The real linear maps `L q_c` of a real invertible average -/

section RealUnitAverage

variable {G : GaugeGroup N} {m : ℕ} {r : ℝ} {L : ℕ} [NeZero (L * m)] {V : Config N (L * m)}
  {cs : Finset (Fin 4 × Site m)} (hV : IsRealUnitAverage G r L V cs)
include hV

/-- In a real invertible average, the real linear map `L q_c` of `𝔤` (`unitQcLie`) is bijective. -/
theorem IsRealUnitAverage.bijective_unitQcLie (hG : G.LieInput) {c : Fin 4 × Site m}
    (hc : c ∈ cs) : Bijective (unitQcLie hG r L V c) := by
  have hinj : Injective (unitQcLie hG r L V c) := fun X Y hXY ↦ by
    have h := congrArg LieSpace.val hXY
    simp only [unitQcLie, LieSpace.val_compress_of_mapsTo (T := ((L : ℂ) • unitQc r L V c :
      Mat →L[ℂ] Mat).toLinearMap.restrictScalars ℝ) fun _ hZ ↦ hV.mapsTo_unitQc hG hc hZ] at h
    have h₁ : ((L : ℂ) • unitQc r L V c) (LieSpace.val X) =
        ((L : ℂ) • unitQc r L V c) (LieSpace.val Y) := h
    refine LieSpace.val_injective ?_
    rw [← ContinuousLinearMap.ringInverse_apply_apply (hV.isUnit c hc) (LieSpace.val X), h₁,
      ContinuousLinearMap.ringInverse_apply_apply (hV.isUnit c hc)]
  exact ⟨hinj, LinearMap.injective_iff_surjective.1 hinj⟩

/-- **The factor `∏_c |det(L q_c)|⁻¹` is positive** in a real setting, the maps `L q_c` of `𝔤`
being invertible. -/
theorem IsRealUnitAverage.centralFactor_pos (hG : G.LieInput) : 0 < centralFactor hG r L V cs :=
  Finset.prod_pos fun _ hc ↦ inv_pos.2 <| abs_pos.2
    (LinearEquiv.isUnit_det' (LinearEquiv.ofBijective _ (hV.bijective_unitQcLie hG hc))).ne_zero

end RealUnitAverage

/-! ### The coordinates in a setting of the coordinates -/

section RealSetting

variable {G : GaugeGroup N} {hG : G.LieInput} {m : ℕ} {r : ℝ} {L : ℕ} [NeZero (L * m)]
  {S : CoordinateSets L m} {F V : Config N (L * m)} (hr : G.IsLogRadius r) (hL : Odd L)

section Setting

variable (hS : IsCoordinateSetting G r S F V)
include hS hr hL

/-- **The bound of `C_W B̃`** (Core, the proof of `thm:fluctuation-coordinates`):
`‖C B‖_∞ ≤ (1 + 2 L³ C_ul) ‖B‖_∞ ≤ a_7/2` for `‖B‖_∞ ≤ a_8`, by the first condition of
`eq:coordinates-constant`. -/
theorem IsCoordinateSetting.norm_unitProj_le_unitFixedRadius_div_two (hm : 2 ≤ m) {a₈ : ℝ}
    (ha₈' : (2 + 4 * L ^ 3 * unitConst r L) * a₈ ≤ unitFixedRadius r L) {B : Form1 N (L * m)}
    (hB : ‖B‖ ≤ a₈) : ‖unitProj r L V S.coarse B‖ ≤ unitFixedRadius r L / 2 := by
  have : NeZero m := ⟨by omega⟩
  have hC := (unitConst_pos hr.pos hL.pos).le
  calc ‖unitProj r L V S.coarse B‖ ≤ (1 + 2 * L ^ 3 * unitConst r L) * ‖B‖ :=
        hS.norm_unitProj_le hr hL hm B
    _ ≤ (1 + 2 * L ^ 3 * unitConst r L) * a₈ := by gcongr
    _ ≤ unitFixedRadius r L / 2 := by linarith

/-- **The bound of `B'_W(B̃)`** (Core, the proof of `thm:fluctuation-coordinates`):
`‖B'_W(B̃)‖_∞ ≤ a_7` for `‖C_W B̃‖_∞ ≤ a_7/2`. -/
theorem IsCoordinateSetting.norm_linearisedForm_le (hm : 2 ≤ m) {B : S.starBonds → LieSpace hG}
    (hB : ‖unitProj r L V S.coarse (lieForm hG S.starBonds B)‖ ≤ unitFixedRadius r L / 2) :
    ‖linearisedForm hG r L S V B‖ ≤ unitFixedRadius r L := by
  have : NeZero m := ⟨by omega⟩
  exact hS.norm_unitLinearising_le hr hL hm hB

/-- **The left side of `eq:unit-average` at `B' = B - h D̃(B)` is `L Q̃ B`** (Core, the proof of
`thm:fluctuation-coordinates`(i), (ii)): `F(B')(c) = L (Q̃ B')(c) + C̃(B')(c) = L (Q̃ B)(c)` at
every `c ∈ 𝖼'`, for `‖B‖_∞ ≤ a_7` (`eq:unit-average`, `prop:unit-linearising`(iii)). -/
theorem IsCoordinateSetting.unitAvgLog_unitLinearising (hm : 3 ≤ m) {B : Form1 N (L * m)}
    (hB : ‖B‖ ≤ unitFixedRadius r L) {c : Fin 4 × Site m} (hc : c ∈ S.coarse) :
    unitAvgLog r L V (unitLinearising r L V S.coarse B) c.1 c.2 =
      (L : ℂ) • unitQ r L V B c.1 c.2 := by
  have : NeZero m := ⟨by omega⟩
  rw [unitAvgLog_apply_eq_add, hS.unitQ_unitLinearising_add_unitC hr hL hm hB hc]

/-- **`F(B'_W(B̃)) = 0` on `𝖼'`** (Core, the proof of `thm:fluctuation-coordinates`(i)): since
`C_W B̃` lies in the kernel of `Q̃`, `F(B') = L Q̃ C_W B̃ = 0`
(`IsCoordinateSetting.unitAvgLog_unitLinearising`). -/
theorem IsCoordinateSetting.unitAvgLog_linearisedForm (hm : 3 ≤ m)
    {B : S.starBonds → LieSpace hG}
    (hB : ‖unitProj r L V S.coarse (lieForm hG S.starBonds B)‖ ≤ unitFixedRadius r L)
    {c : Fin 4 × Site m} (hc : c ∈ S.coarse) :
    unitAvgLog r L V (linearisedForm hG r L S V B) c.1 c.2 = 0 := by
  have : NeZero m := ⟨by omega⟩
  rw [linearisedForm, hS.unitAvgLog_unitLinearising hr hL hm hB hc,
    unitQ_unitProj hL hm hc (hS.isUnit_unitQc hr hL (by omega) hc), smul_zero]

/-- **A form in the kernel of `Q̃` is `C` of its restriction to `𝖻'^*`** (Core, the proof of
`thm:fluctuation-coordinates`(ii): `B = C B̃`): if `(Q̃ B)(c) = 0` at every `c ∈ 𝖼'`, `B` vanishes
off `𝖻'` and has values in `𝔤` on `𝖻'^*`, then `B = C B̃` with `B̃` the restriction of `B` to
`𝖻'^*`, since `C` reads `B` off the central bonds only (`unitProj_congr`) and fixes the kernel of
`Q̃` (`unitProj_eq_self`). -/
theorem IsCoordinateSetting.unitProj_lieForm_lieRestrict (hm : 3 ≤ m) {B : Form1 N (L * m)}
    (hQ : ∀ c ∈ S.coarse, unitQ r L V B c.1 c.2 = 0) (h₀ : ∀ μ x, (μ, x) ∉ S.fine → B μ x = 0)
    (hBg : ∀ b ∈ S.starBonds, B b.1 b.2 ∈ G.lie) :
    unitProj r L V S.coarse (lieForm hG S.starBonds (lieRestrict hG S.starBonds B)) = B := by
  have : NeZero m := ⟨by omega⟩
  refine (unitProj_congr hL hm (fun c hc ↦ hS.isUnit_unitQc hr hL (by omega) hc)
    fun σ w hσ ↦ ?_).trans (unitProj_eq_self hQ)
  by_cases h : (σ, w) ∈ S.starBonds
  · rw [lieForm_apply_of_mem _ h, val_lieRestrict_apply_of_mem (hBg _ h)]
  · rw [lieForm_apply_of_notMem _ h,
      h₀ σ w fun hf ↦ h (CoordinateSets.mem_starBonds.2 ⟨hf, hσ⟩)]

end Setting

namespace IsRealCoordinateSetting

variable (hS : IsRealCoordinateSetting G r S F V)
include hS hr hL

/-- **`B'_W(B̃)` has values in `𝔤`** (Core, the proof of `thm:fluctuation-coordinates`, by
`prop:unit-linearising`(ii)) in a real setting, for `‖C_W B̃‖_∞ ≤ a_7`: `C_W B̃` has values in
`𝔤`, `q_c` and `h` preserving `𝔤`, and so has `h D̃(C_W B̃)`. -/
theorem linearisedForm_apply_mem_lie (hm : 2 ≤ m) {B : S.starBonds → LieSpace hG}
    (hB : ‖unitProj r L V S.coarse (lieForm hG S.starBonds B)‖ ≤ unitFixedRadius r L)
    (σ : Fin 4) (w : Site (L * m)) : linearisedForm hG r L S V B σ w ∈ G.lie :=
  hS.unitLinearising_apply_mem_lie hG hr hL hm hB
    ((hS.isRealUnitAverage hG hr hL hm).unitProj_apply_mem_lie hG (lieForm_apply_mem B)) σ w

/-- **`B'_W(B̃)` as a form is the extension by zero of the function `B'_W(B̃)` on `𝖻'`** in a real
setting, for `‖C_W B̃‖_∞ ≤ a_7`: `linearisedField` changes nothing on `𝖻'`, where the values lie in
`𝔤`, and the form vanishes off `𝖻'`. -/
theorem lieForm_linearisedField (hm : 2 ≤ m) {B : S.starBonds → LieSpace hG}
    (hB : ‖unitProj r L V S.coarse (lieForm hG S.starBonds B)‖ ≤ unitFixedRadius r L) :
    lieForm hG S.fine (linearisedField hG r L S V B) = linearisedForm hG r L S V B := by
  rw [linearisedField_eq_lieRestrict]
  exact lieForm_lieRestrict (fun b _ ↦ hS.linearisedForm_apply_mem_lie hr hL hm hB b.1 b.2)
    fun _ _ ↦ linearisedForm_apply_of_notMem_fine _ _

/-- **`B'_W(B̃)` is small** (Core, the proof of `thm:fluctuation-coordinates`): in a real setting,
the function `B'_W(B̃)` on `𝖻'` has `‖B'_W(B̃)‖_∞ ≤ a_7` for `‖C_W B̃‖_∞ ≤ a_7/2`. -/
theorem norm_lieForm_linearisedField_le (hm : 2 ≤ m) {B : S.starBonds → LieSpace hG}
    (hB : ‖unitProj r L V S.coarse (lieForm hG S.starBonds B)‖ ≤ unitFixedRadius r L / 2) :
    ‖lieForm hG S.fine (linearisedField hG r L S V B)‖ ≤ unitFixedRadius r L := by
  rw [hS.lieForm_linearisedField hr hL hm
    (hB.trans (half_le_self (unitFixedRadius_pos hr.pos hL.pos).le))]
  exact hS.norm_linearisedForm_le hr hL hm hB

/-- **The inverse of the linearising transformation is real** (Core, the proof of
`thm:fluctuation-coordinates`(ii)): in a real setting, for a form `B'` with values in `𝔤` and
`‖B'‖_∞ < r_0`, `B' + h C̃(B')` has values in `𝔤` (`lem:unit-average-bond`(iv)). -/
theorem add_unitH_unitC_apply_mem_lie (hG : G.LieInput) (hm : 2 ≤ m) {B' : Form1 N (L * m)}
    (hB' : ‖B'‖ < unitRadius r L) (hBg : ∀ σ w, B' σ w ∈ G.lie) (σ : Fin 4) (w : Site (L * m)) :
    (B' + unitH r L V S.coarse (unitC r L V B')) σ w ∈ G.lie := by
  refine (lieSubmodule hG).add_mem (hBg σ w)
    ((hS.isRealUnitAverage hG hr hL hm).unitH_apply_mem_lie hG (fun c hc ↦ ?_) σ w)
  obtain ⟨u, A, h⟩ := hS.near c hc
  exact unitC_apply_mem_lie hG hr hL hm h (hS.valuedIn_lie hr hL hc h) (fun σ w _ _ ↦ hBg σ w)
    ((blockNorm_le_norm c _).trans_lt hB')

end IsRealCoordinateSetting

end RealSetting

/-! ### `thm:fluctuation-coordinates` -/

section Theorem

variable {G : GaugeGroup N} [CompactSpace G.carrier] {hG : G.LieInput} {m : ℕ} {r : ℝ}
  (hr : G.IsLogRadius r) {L : ℕ} [NeZero (L * m)] (S : CoordinateSets L m)

/-- **The averages on `𝖼'` of a gauge field of the unit lattice**: `c ↦ M(V)(c)`, a gauge field
on `𝖼'`. -/
def coarseAverage (V : GField G (L * m)) : S.coarse → G.carrier :=
  fun c ↦ blockAverage G hr L V c.1.1 c.1.2

/-- **The hypotheses of `thm:fluctuation-coordinates` on the reference fields**: `𝒲` is a Borel
set of gauge fields on `𝖼'`, and for `W ∈ 𝒲` the gauge field `V^ref_W = Vref W` depends
continuously on `W`, forms with the sets `S` and the fixed field `F` a setting of the coordinates
(`IsCoordinateSetting`), and has the averages `M(V^ref_W)(c) = W(c)` on `𝖼'`. -/
structure IsReferenceFamily (F : GField G (L * m)) (𝒲 : Set (S.coarse → G.carrier))
    (Vref : (S.coarse → G.carrier) → GField G (L * m)) : Prop where
  /-- `𝒲` is a Borel set. -/
  measurableSet : MeasurableSet 𝒲
  /-- `V^ref_W` depends continuously on `W ∈ 𝒲`. -/
  continuousOn : ContinuousOn Vref 𝒲
  /-- `V^ref_W` forms a setting of the coordinates with the fixed field. -/
  isCoordinateSetting : ∀ W ∈ 𝒲, IsCoordinateSetting G r S F.toConfig (Vref W).toConfig
  /-- `V^ref_W` has the averages `W` on `𝖼'`. -/
  coarseAverage_eq : ∀ W ∈ 𝒲, coarseAverage hr S (Vref W) = W

variable {hr S} {F : GField G (L * m)} {𝒲 : Set (S.coarse → G.carrier)}
  {Vref : (S.coarse → G.carrier) → GField G (L * m)} {a₈ : ℝ}

/-- **The averages of `e^{iX} V^ref` on `𝖼'`, completed by the fixed field** (Core, the proof of
`thm:fluctuation-coordinates`, "the fixed field"): for a gauge field `v = e^{iX} V^ref` on `𝖻'`,
with a function `X` on `𝖻'` with values in `𝔤` and `‖X‖_∞ < r_0`, the average at `c ∈ 𝖼'` of `v`
completed by the fixed field is that of `V^ref` if and only if `F(X)(c) = 0` (`eq:unit-average`,
`X` extended by zero).  The average at `c` reads the bonds of `B^1(c)` (`lem:average`(ii)), which
lie in `𝖻' ∪ 𝖿'`, and `V^ref` is the fixed field on `𝖿'`; so it is the average of `e^{iX} V^ref`,
and the matrix under the logarithm of `eq:unit-average` is within `1/4` of `1`
(`lem:unit-average-bond`(i)). -/
theorem IsCoordinateSetting.blockAverage_glue_eq_iff {V : GField G (L * m)}
    (hS : IsCoordinateSetting G r S F.toConfig V.toConfig) (hL : Odd L) (hm : 2 ≤ m)
    {v : S.fine → G.carrier} {X : S.fine → LieSpace hG}
    (hv : ∀ b, v b = LieSpace.expChart (X b) * V b.1.1 b.1.2)
    (hX : ‖lieForm hG S.fine X‖ < unitRadius r L) {c : Fin 4 × Site m} (hc : c ∈ S.coarse) :
    blockAverage G hr L (GField.glue S.fine v F) c.1 c.2 = blockAverage G hr L V c.1 c.2 ↔
      unitAvgLog r L V.toConfig (lieForm hG S.fine X) c.1 c.2 = 0 := by
  have e : (GField.glue S.fine v F).toConfig.blockAverage r L c.1 c.2 =
      (AverageHolo.moveC V.toConfig (lieForm hG S.fine X)).blockAverage r L c.1 c.2 :=
    Config.blockAverage_congr hL hm fun σ w hw hw' ↦ by
      by_cases hb : (σ, w) ∈ S.fine
      · simp only [GField.toConfig, GField.glue_of_mem hb, hv, AverageHolo.moveC,
          lieForm_apply_of_mem X hb, Subgroup.coe_mul, LieSpace.coe_expChart]
      · have hf := hS.eq_fixed (σ, w) ⟨hb, c, hc, hw, hw'⟩
        simp only [GField.toConfig] at hf
        simp only [GField.toConfig, GField.glue_of_notMem hb, AverageHolo.moveC,
          lieForm_apply_of_notMem X hb, smul_zero, expU_zero, one_mul, hf]
  obtain ⟨u, A, h⟩ := hS.near c hc
  rw [Subtype.ext_iff, coe_blockAverage_apply, coe_blockAverage_apply, e,
    unitAvgLog_apply_eq_zero_iff ((norm_blockAverage_mul_inv_sub_one_le hr hL hm h
      ((blockNorm_le_norm c _).trans_lt hX)).trans_lt (by norm_num))]

/-- **`thm:fluctuation-coordinates`(i)**: the averages of `Ψ(W, B̃)` on `𝖼'`, taken with the fixed
field on `𝖿'`, are `W`, for `W ∈ 𝒲` and `‖B̃‖_∞ ≤ a_8`. -/
theorem coarseAverage_glue_fluctCoord (hL : Odd L) (hm : 3 ≤ m)
    (hV : IsReferenceFamily hr S F 𝒲 Vref)
    (ha₈' : (2 + 4 * L ^ 3 * unitConst r L) * a₈ ≤ unitFixedRadius r L)
    {W : S.coarse → G.carrier} (hW : W ∈ 𝒲) {B : S.starBonds → LieSpace hG}
    (hB : ‖lieForm hG S.starBonds B‖ ≤ a₈) :
    coarseAverage hr S (GField.glue S.fine (fluctCoord hG r L S (Vref W) B) F) = W := by
  have hS := IsRealCoordinateSetting.of_gField (hV.isCoordinateSetting W hW)
  have hC := hS.norm_unitProj_le_unitFixedRadius_div_two hr hL (by omega) ha₈' hB
  have hC' := hC.trans (half_le_self (unitFixedRadius_pos hr.pos hL.pos).le)
  have hX := (hS.norm_lieForm_linearisedField_le hr hL (by omega) hC).trans_lt
    ((unitFixedRadius_le_unitRadius_div_two hr.pos hL.pos).trans_lt
      (half_lt_self (unitRadius_pos hr.pos hL.pos)))
  conv_rhs => rw [← hV.coarseAverage_eq W hW]
  funext c
  refine (hS.blockAverage_glue_eq_iff hL (by omega) (fun b ↦ fluctCoord_apply hG r L S _ B b) hX
    c.2).2 ?_
  rw [hS.lieForm_linearisedField hr hL (by omega) hC']
  exact hS.unitAvgLog_linearisedForm hr hL hm hC' c.2

/-- **`thm:fluctuation-coordinates`(ii), injectivity**: `(W, B̃) ↦ Ψ(W, B̃)` is injective on the
pairs with `W ∈ 𝒲` and `‖B̃‖_∞ ≤ a_8`. -/
theorem injOn_fluctCoord (hL : Odd L) (hm : 3 ≤ m)
    (hV : IsReferenceFamily hr S F 𝒲 Vref)
    (ha₈' : (2 + 4 * L ^ 3 * unitConst r L) * a₈ ≤ unitFixedRadius r L) :
    Set.InjOn (fun p : (S.coarse → G.carrier) × (S.starBonds → LieSpace hG) ↦
        fluctCoord hG r L S (Vref p.1) p.2)
      (𝒲 ×ˢ {B | ‖lieForm hG S.starBonds B‖ ≤ a₈}) := by
  have : NeZero m := ⟨by omega⟩
  rintro ⟨W₁, B₁⟩ ⟨hW₁, hB₁⟩ ⟨W₂, B₂⟩ ⟨hW₂, hB₂⟩ he
  simp only [Set.mem_ofPred_eq] at hW₁ hW₂ hB₁ hB₂ he
  -- the averages: `W₁ = W₂` by (i)
  obtain rfl : W₁ = W₂ := by
    rw [← coarseAverage_glue_fluctCoord hL hm hV ha₈' hW₁ hB₁, he,
      coarseAverage_glue_fluctCoord hL hm hV ha₈' hW₂ hB₂]
  have hS := IsRealCoordinateSetting.of_gField (hV.isCoordinateSetting W₁ hW₁)
  have hC₁ := hS.norm_unitProj_le_unitFixedRadius_div_two hr hL (by omega) ha₈' hB₁
  have hC₂ := hS.norm_unitProj_le_unitFixedRadius_div_two hr hL (by omega) ha₈' hB₂
  have ha₇ := unitFixedRadius_pos hr.pos hL.pos
  -- `B'` is small, so that the exponential chart is injective there
  have hπ : unitFixedRadius r L < Real.pi := by
    linarith [unitFixedRadius_le_unitRadius_div_two hr.pos hL.pos,
      unitRadius_le_one (r := r) hL.pos, Real.pi_gt_three]
  -- `e^{iB'₁} = e^{iB'₂}` on every bond gives `B'₁ = B'₂`
  have hfield : linearisedField hG r L S (Vref W₁).toConfig B₁ =
      linearisedField hG r L S (Vref W₁).toConfig B₂ := funext fun b ↦
    LieSpace.injOn_expChart
      ((norm_val_le_norm_lieForm _ b).trans_lt
        ((hS.norm_lieForm_linearisedField_le hr hL (by omega) hC₁).trans_lt hπ))
      ((norm_val_le_norm_lieForm _ b).trans_lt
        ((hS.norm_lieForm_linearisedField_le hr hL (by omega) hC₂).trans_lt hπ))
      (mul_right_cancel (congrFun he b))
  have hform : linearisedForm hG r L S (Vref W₁).toConfig B₁ =
      linearisedForm hG r L S (Vref W₁).toConfig B₂ := by
    rw [← hS.lieForm_linearisedField hr hL (by omega) (hC₁.trans (half_le_self ha₇.le)), hfield,
      hS.lieForm_linearisedField hr hL (by omega) (hC₂.trans (half_le_self ha₇.le))]
  -- the injectivity of the linearising transformation gives `C B̃₁ = C B̃₂`, and `B̃` is the
  -- restriction of `C B̃` to `𝖻'^*`
  have hC := hS.injOn_unitLinearising hr hL hm
    (mem_closedBall_zero_iff.2 (hC₁.trans (half_le_self ha₇.le)))
    (mem_closedBall_zero_iff.2 (hC₂.trans (half_le_self ha₇.le))) hform
  refine Prod.ext rfl ?_
  rw [← lieRestrict_unitProj_lieForm_starBonds (r := r) (V := (Vref W₁).toConfig) B₁, hC,
    lieRestrict_unitProj_lieForm_starBonds]

/-- **`thm:fluctuation-coordinates`(ii), the image**: a gauge field `V_j` on `𝖻'` whose averages
`W` on `𝖼'` (with the fixed field) lie in `𝒲` and which satisfies
`‖(1/i) log(V_j(b) V^ref_W(b)⁻¹)‖ ≤ a_8/4` on `𝖻'` is `Ψ(W, B̃)` for some `B̃` with
`‖B̃‖_∞ ≤ a_8`.  The hypothesis on `V_j` is stated as `V_j(b) = e^{iX} V^ref_W(b)` with `X ∈ 𝔤`,
`‖X‖ ≤ a_8/4` in the operator norm (the norm of the Core): this is the Core's hypothesis, since
`log e^{iX} = iX` for `‖X‖ < log 2` (`lem:logarithm`(i)) and the logarithm of an element of `G`
near `1` is `i` times an element of `𝔤` (`lem:logarithm`(ii)); it does not read the logarithm
series `LogM` outside its domain, where `LogM` has no meaning. -/
theorem exists_fluctCoord_eq (hL : Odd L) (hm : 3 ≤ m)
    (hV : IsReferenceFamily hr S F 𝒲 Vref) (ha₈ : 0 < a₈)
    (ha₈' : (2 + 4 * L ^ 3 * unitConst r L) * a₈ ≤ unitFixedRadius r L)
    {Vj : S.fine → G.carrier} (hW : coarseAverage hr S (GField.glue S.fine Vj F) ∈ 𝒲)
    (hVj : ∀ b : S.fine, ∃ X : LieSpace hG, ‖LieSpace.val X‖ ≤ a₈ / 4 ∧
      Vj b = LieSpace.expChart X *
        Vref (coarseAverage hr S (GField.glue S.fine Vj F)) b.1.1 b.1.2) :
    ∃ B : S.starBonds → LieSpace hG, ‖lieForm hG S.starBonds B‖ ≤ a₈ ∧
      fluctCoord hG r L S (Vref (coarseAverage hr S (GField.glue S.fine Vj F))) B = Vj := by
  have : NeZero m := ⟨by omega⟩
  set W := coarseAverage hr S (GField.glue S.fine Vj F)
  choose X hX hXe using hVj
  have hS := IsRealCoordinateSetting.of_gField (hV.isCoordinateSetting W hW)
  have ha : a₈ ≤ unitFixedRadius r L / 2 := by
    have : 0 ≤ 4 * (L : ℝ) ^ 3 * unitConst r L * a₈ :=
      mul_nonneg (by have := unitConst_pos hr.pos hL.pos; positivity) ha₈.le
    linarith
  -- `B'' = (1/i) log(V_j V^ref_W⁻¹)`, a function on `𝖻'` with values in `𝔤`
  have hB'' : ‖lieForm hG S.fine X‖ ≤ a₈ / 4 := (norm_lieForm_le_iff (by positivity)).2 hX
  have hB''r : ‖lieForm hG S.fine X‖ < unitRadius r L := by
    linarith [unitFixedRadius_le_unitRadius_div_two hr.pos hL.pos]
  -- `B = B'' + h C̃(B'')`, the preimage of `B''` under the linearising transformation
  obtain ⟨B, hB, hBe⟩ := hS.exists_unitLinearising_eq hr hL hm (B' := lieForm hG S.fine X)
    (by linarith)
  have hBdef := hS.eq_unitLinearising_add_unitH_unitC hr hL hm hB
  rw [hBe] at hBdef
  -- `M(e^{iB''} V^ref)(c) = W(c) = M(V^ref)(c)`, so `L Q̃ B = F(B'') = 0` on `𝖼'`
  have hQ : ∀ c ∈ S.coarse, unitQ r L (Vref W).toConfig B c.1 c.2 = 0 := fun c hc ↦ by
    have hF := (hS.blockAverage_glue_eq_iff hL (by omega) hXe hB''r hc).1
      (congrFun (hV.coarseAverage_eq W hW) ⟨c, hc⟩).symm
    rw [← hBe, hS.unitAvgLog_unitLinearising hr hL hm hB hc] at hF
    exact (smul_eq_zero.1 hF).resolve_left (Nat.cast_ne_zero.2 hL.pos.ne')
  -- `‖B‖_∞ ≤ ‖B''‖_∞ + ‖B‖_∞/6`, so `‖B‖_∞ ≤ a_8`
  have hBn : ‖B‖ ≤ a₈ := by
    have h₁ := hS.norm_unitLinearising_sub_le_div_six hr hL (by omega) hB
    rw [hBe] at h₁
    have h₂ := norm_sub_le (lieForm hG S.fine X) (lieForm hG S.fine X - B)
    rw [sub_sub_cancel] at h₂
    linarith
  -- `B` has values in `𝔤`
  have hBg : ∀ σ w, B σ w ∈ G.lie := fun σ w ↦ by
    rw [hBdef]
    exact hS.add_unitH_unitC_apply_mem_lie hr hL hG (by omega) hB''r (lieForm_apply_mem X) σ w
  -- `B = C B̃` with `B̃` the restriction of `B` to `𝖻'^*`, so that `B'_W(B̃) = B''`
  have hCB := hS.unitProj_lieForm_lieRestrict (hG := hG) hr hL hm hQ
    (fun σ w hf ↦ by
      rw [hBdef, Pi.add_apply, Pi.add_apply, lieForm_apply_of_notMem _ hf,
        unitH_apply_of_forall_ne (fun c hc e ↦ hf (e ▸ S.unitCentralBond_mem c hc)), add_zero])
    fun b _ ↦ hBg b.1 b.2
  refine ⟨lieRestrict hG S.starBonds B, (norm_lieForm_le_iff ha₈.le).2 fun b ↦ ?_,
    funext fun b ↦ ?_⟩
  · rw [val_lieRestrict_apply_of_mem (hBg _ _)]
    exact (Form1.norm_apply_le _ _ _).trans hBn
  · rw [fluctCoord_apply, hXe b, linearisedField, linearisedForm, hCB, hBe,
      lieForm_apply_of_mem X b.2, LieSpace.proj_val]

/-- **`thm:fluctuation-coordinates`(iii), `eq:fluctuation-jacobian`**: for a bounded Borel function
`Φ` of the gauge fields on `𝖻'` which vanishes outside the image of `Ψ` and a bounded Borel function
`f` of the gauge fields on `𝖼'`,

`∫ f(M(V_j)) Φ(V_j) dV_j = ∫_𝒲 f(W) ∫_{‖B̃‖_∞ ≤ a_8} Φ(Ψ(W, B̃)) 𝒥(W, B̃) dB̃ dW`,

with the product Haar measures on `𝖻'` and `𝖼'` and the product Lebesgue measure on the functions
on `𝖻'^*` with values in `𝔤`. -/
theorem integral_eq_integral_fluctCoord (hL : Odd L) (hm : 3 ≤ m)
    (hV : IsReferenceFamily hr S F 𝒲 Vref) (ha₈ : 0 < a₈)
    (ha₈' : (2 + 4 * L ^ 3 * unitConst r L) * a₈ ≤ unitFixedRadius r L)
    {Φ : (S.fine → G.carrier) → ℝ} (hΦ : Measurable Φ) (hΦb : ∃ C, ∀ V, |Φ V| ≤ C)
    (hΦ0 : ∀ V, (∀ W ∈ 𝒲, ∀ B : S.starBonds → LieSpace hG, ‖lieForm hG S.starBonds B‖ ≤ a₈ →
      fluctCoord hG r L S (Vref W) B ≠ V) → Φ V = 0)
    {f : (S.coarse → G.carrier) → ℝ} (hf : Measurable f) (hfb : ∃ C, ∀ W, |f W| ≤ C) :
    ∫ Vj, f (coarseAverage hr S (GField.glue S.fine Vj F)) * Φ Vj ∂(Measure.pi fun _ ↦ haar G) =
      ∫ W in 𝒲, f W * ∫ B in {B : S.starBonds → LieSpace hG | ‖lieForm hG S.starBonds B‖ ≤ a₈},
        Φ (fluctCoord hG r L S (Vref W) B) * fluctJacobian hG r L S (Vref W).toConfig B
          ∂volume ∂(Measure.pi fun _ ↦ haar G) := by
  sorry

end Theorem

end WilsonLoop

end CoreLean
