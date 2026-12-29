module

public import CoreLean.WilsonLoop.Core.CoordinateSetting
public import CoreLean.WilsonLoop.GaugeGroup.LieSpace
public import CoreLean.WilsonLoop.ForMathlib.MeasureTheory.PiCongr

/-!
# Functions on sets of bonds with values in `𝔤`

The fluctuation field of a step of the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`,
`sec:fluctuation-field`) and the Gaussian measures of [WL] are functions on finite sets of bonds
with values in `𝔤`, such as the function `B̃` on `𝖻'^*` of `thm:fluctuation-coordinates`.  This file
relates them to the forms of the lattice (`Form1`), on which the averages, `Q̃`, `h` and `C` act.

## Main definitions

* `CoreLean.WilsonLoop.lieForm T B`: a function `B` on a finite set `T` of bonds with values in
  `𝔤`, extended by zero to a form, a real linear map.
* `CoreLean.WilsonLoop.valForm`, `CoreLean.WilsonLoop.projForm`: a form with values in `𝔤` as a
  form with values in `M_N(ℂ)`, and the projection of a form onto `𝔤` bond by bond.
* `CoreLean.WilsonLoop.lieRestrict T B`: the restriction of a form to `T`, with its values
  projected onto `𝔤`, a left inverse of `lieForm`.
* `CoreLean.WilsonLoop.compressForms T T' A`: the real linear map of such functions defined by a
  real linear map `A` of forms.
* `CoreLean.WilsonLoop.lieAd hG T hv`: the adjoint action `B̃ ↦ (Ad_{v(b_-)} B̃(b))_b` of a gauge
  transformation `v` with values in `G`.

## Main statements

* `CoreLean.WilsonLoop.norm_val_le_norm_lieForm`, `norm_lieForm_le_iff`: the supremum norm of
  `lieForm T B` is that of the values of `B`.
* `CoreLean.WilsonLoop.lieForm_eq_sum`: `lieForm T B = Σ_{b ∈ T} δ_b B(b)`; `lieForm_single`:
  `lieForm T (δ_b X) = δ_b X`;
  `lieForm_piInr`: the same for a function on the central bonds of `𝖼'`.
* `CoreLean.WilsonLoop.lieRestrict_lieForm`, `lieForm_lieRestrict`: `lieRestrict` is a left
  inverse of `lieForm`, and a right inverse on the forms with values in `𝔤` on `T` which vanish
  off `T`.
* `CoreLean.WilsonLoop.unitProj_lieForm_apply_of_notMem_fine`,
  `lieRestrict_unitProj_lieForm`: for a function `B̃` on `T ⊆ 𝖻'^*`, `C B̃` vanishes off `𝖻'`
  and `B̃` is the restriction of `C B̃` to `𝖻'^*` (`def:unit-average`(iii)).
* `CoreLean.WilsonLoop.val_compressForms_apply_of_mem`: where `A` preserves `𝔤`,
  `compressForms T T' A` is the restriction of `A`.
* `CoreLean.WilsonLoop.lieForm_injective`, `lieForm_lieAd`: the extension by zero is injective,
  and it carries `lieAd` to the gauge transformation `AdF1 v` of the forms.
* `CoreLean.WilsonLoop.measurePreserving_lieAd`: `lieAd` preserves the Lebesgue measure.

## References

* Core, `def:coordinate-setting`, `def:unit-average`(iii), `thm:fluctuation-coordinates`,
  `eq:jacobian`.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

variable {N : ℕ}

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

/-- **A function carried by one bond as a form**: `lieForm T (δ_b X) = δ_b X`. -/
@[simp]
theorem lieForm_single {T : Finset (Fin 4 × Site n)} (b : T) (X : LieSpace hG) :
    lieForm hG T (Pi.single b X) = Form1.single b.1 (LieSpace.val X) := by
  rw [lieForm_eq_sum, Finset.sum_eq_single b (fun b' _ hb' ↦ by simp [hb']) (by simp)]
  simp

/-- **A function on the central bonds as a form**: the function on `𝖻'` which vanishes on `𝖻'^*`
and has the values `ν(c)` at the central bonds `b_0(c)` (the extension by zero
`ContinuousLinearMap.piInr` along `CoordinateSets.bondEquiv`) is the form
`Σ_{c ∈ 𝖼'} δ_{b_0(c)} ν(c)`. -/
theorem lieForm_piInr {L m : ℕ} [NeZero m] (S : CoordinateSets L m) (hL : Odd L)
    (ν : S.coarse → LieSpace hG) :
    lieForm hG S.fine (ContinuousLinearMap.piInr (S.bondEquiv hL) ℝ (LieSpace hG) ν) =
      ∑ c : S.coarse, Form1.single (unitCentralBond L c.1) (LieSpace.val (ν c)) := by
  rw [lieForm_eq_sum, ← (S.bondEquiv hL).sum_comp, Fintype.sum_sum_type]
  simp

/-- **`C` changes nothing off the central bonds, on the functions on `T ⊆ 𝖻'^*`**: `C B̃` vanishes
off `𝖻'` (Core, `def:unit-average`(iii); `unitProj_apply_of_forall_ne`). -/
theorem unitProj_lieForm_apply_of_notMem_fine {L m : ℕ} [NeZero (L * m)] {r : ℝ}
    {V : Config N (L * m)} {S : CoordinateSets L m} {T : Finset (Fin 4 × Site (L * m))}
    (hT : T ⊆ S.starBonds) (B : T → LieSpace hG) {μ : Fin 4} {x : Site (L * m)}
    (h : (μ, x) ∉ S.fine) : unitProj r L V S.coarse (lieForm hG T B) μ x = 0 := by
  rw [unitProj_apply_of_forall_ne (fun c hc e ↦ h (e ▸ S.unitCentralBond_mem c hc)),
    lieForm_apply_of_notMem _ fun h' ↦ h (S.starBonds_subset (hT h'))]

variable (hG) in
/-- **A form with values in `𝔤` as a form with values in `M_N(ℂ)`**, a real linear map; a right
inverse of `projForm` (`projForm_valForm`). -/
def valForm : (Fin 4 × Site n → LieSpace hG) →ₗ[ℝ] Form1 N n where
  toFun A μ x := LieSpace.val (A (μ, x))
  map_add' A A' := by funext μ x; simp
  map_smul' c A := by funext μ x; simp

@[simp]
theorem valForm_apply (A : Fin 4 × Site n → LieSpace hG) (μ : Fin 4) (x : Site n) :
    valForm hG A μ x = LieSpace.val (A (μ, x)) :=
  rfl

theorem valForm_mem_lie (A : Fin 4 × Site n → LieSpace hG) (μ : Fin 4) (x : Site n) :
    valForm hG A μ x ∈ G.lie :=
  LieSpace.val_mem _

variable (hG) in
/-- **The projection of a form onto `𝔤`, bond by bond**: `B ↦ (b ↦ proj B(b))`, a continuous
real linear map.  It is a left inverse of `valForm` (`projForm_valForm`), and a right inverse on
the forms with values in `𝔤` (`valForm_projForm_of_mem`). -/
def projForm [NeZero n] : Form1 N n →L[ℝ] (Fin 4 × Site n → LieSpace hG) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun B b ↦ LieSpace.proj hG (B b.1 b.2)
      map_add' := fun B B' ↦ funext fun b ↦ (LieSpace.proj hG).map_add (B b.1 b.2) (B' b.1 b.2)
      map_smul' := fun c B ↦ funext fun b ↦ (LieSpace.proj hG).map_smul c (B b.1 b.2) }

@[simp]
theorem projForm_apply [NeZero n] (B : Form1 N n) (b : Fin 4 × Site n) :
    projForm hG B b = LieSpace.proj hG (B b.1 b.2) :=
  rfl

@[simp]
theorem projForm_valForm [NeZero n] (A : Fin 4 × Site n → LieSpace hG) :
    projForm hG (valForm hG A) = A := by
  funext b
  rw [projForm_apply, valForm_apply, LieSpace.proj_val]

/-- A form with values in `𝔤` is the form of its projection. -/
theorem valForm_projForm_of_mem [NeZero n] {B : Form1 N n} (hB : ∀ μ x, B μ x ∈ G.lie) :
    valForm hG (projForm hG B) = B := by
  funext μ x
  rw [valForm_apply, projForm_apply, LieSpace.proj_eq_mk (hB μ x), LieSpace.val_mk]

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

/-- `lieRestrict` reads the projection `projForm` of the form on `T`. -/
theorem lieRestrict_apply_eq_projForm [NeZero n] (T : Finset (Fin 4 × Site n)) (B : Form1 N n)
    (b : T) : lieRestrict hG T B b = projForm hG B b.1 :=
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

variable (hG) in
/-- The extension by zero of the functions on `T` with values in `𝔤` is injective. -/
theorem lieForm_injective (T : Finset (Fin 4 × Site n)) : Function.Injective (lieForm hG T) :=
  Function.LeftInverse.injective (g := lieRestrict hG T) (lieRestrict_lieForm T)

/-- **A form with values in `𝔤` on `T` which vanishes off `T` is the extension by zero of its
restriction to `T`.** -/
theorem lieForm_lieRestrict {T : Finset (Fin 4 × Site n)} {B : Form1 N n}
    (hB : ∀ b ∈ T, B b.1 b.2 ∈ G.lie) (h₀ : ∀ μ x, (μ, x) ∉ T → B μ x = 0) :
    lieForm hG T (lieRestrict hG T B) = B := by
  funext μ x
  by_cases h : (μ, x) ∈ T
  · rw [lieForm_apply_of_mem _ h, val_lieRestrict_apply_of_mem (hB _ h)]
  · rw [lieForm_apply_of_notMem _ h, h₀ μ x h]

/-- **`B̃` is the restriction of `C B̃` to `T`**, for a function `B̃` on a set `T ⊆ 𝖻'^*` (Core,
`def:unit-average`(iii): `C B̃ = B̃` on `𝖻'^*`), so that `B̃ ↦ C B̃` is injective. -/
theorem lieRestrict_unitProj_lieForm {L m : ℕ} [NeZero (L * m)] {r : ℝ}
    {V : Config N (L * m)} {S : CoordinateSets L m} {T : Finset (Fin 4 × Site (L * m))}
    (hT : T ⊆ S.starBonds) (B : T → LieSpace hG) :
    lieRestrict hG T (unitProj r L V S.coarse (lieForm hG T B)) = B := by
  funext b
  rw [lieRestrict_apply, unitProj_apply_of_forall_ne (CoordinateSets.mem_starBonds.1 (hT b.2)).2,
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

/-! ### The adjoint action on the functions with values in `𝔤` -/

section LieAd

variable {G : GaugeGroup N} (hG : G.LieInput) {n : ℕ} (T : Finset (Fin 4 × Site n))

/-- **The adjoint action of a gauge transformation with values in `G` on the functions on a set
`T` of bonds with values in `𝔤`**: `(Ad_v B̃)(b) = Ad_{v(b_-)} B̃(b)`, by the isometries
`LieSpace.adIsometry`; its extension by zero is the gauge transform of the extension of `B̃`
(`lieForm_lieAd`).  It is `LinearEquiv.piCongr'` along the identity with these weights
(`LinearEquiv.piCongr'_refl_left`). -/
def lieAd {v : Site n → (Matrix (Fin N) (Fin N) ℂ)ˣ} (hv : ∀ x, v x ∈ G.carrier) :
    (T → LieSpace hG) ≃ₗ[ℝ] (T → LieSpace hG) :=
  LinearEquiv.piCongrRight fun b ↦ (LieSpace.adIsometry hG (hv b.1.2)).toLinearEquiv

variable {hG T} {v : Site n → (Matrix (Fin N) (Fin N) ℂ)ˣ} {hv : ∀ x, v x ∈ G.carrier}

@[simp]
theorem lieAd_apply (B : T → LieSpace hG) (b : T) :
    lieAd hG T hv B b = LieSpace.adIsometry hG (hv b.1.2) (B b) :=
  rfl

theorem val_lieAd_apply (B : T → LieSpace hG) (b : T) :
    LieSpace.val (lieAd hG T hv B b) = Ad (v b.1.2) (LieSpace.val (B b)) :=
  rfl

/-- The extension by zero of `Ad_v B̃` is `Ad_v` of the extension of `B̃`. -/
theorem lieForm_lieAd (B : T → LieSpace hG) :
    lieForm hG T (lieAd hG T hv B) = AdF1 v (lieForm hG T B) := by
  funext μ x
  by_cases hb : (μ, x) ∈ T
  · simp only [AdF1, lieForm_apply_of_mem _ hb, val_lieAd_apply]
  · rw [lieForm_apply_of_notMem _ hb, AdF1, lieForm_apply_of_notMem _ hb]
    simp [Ad]

variable (hG T) in
/-- **`Ad_v` preserves the Lebesgue measure** of the functions on `T` with values in `𝔤`: it acts
at each bond by an isometry of `𝔤` (Core `lem:norms`(iii), `LieSpace.adIsometry`). -/
theorem measurePreserving_lieAd (hv : ∀ x, v x ∈ G.carrier) :
    MeasureTheory.MeasurePreserving (lieAd hG T hv : (T → LieSpace hG) → T → LieSpace hG)
      MeasureTheory.volume MeasureTheory.volume :=
  LinearIsometryEquiv.volume_preserving_piCongr' (φ := fun _ ↦ LieSpace hG)
    (ψ := fun _ ↦ LieSpace hG) (Equiv.refl T) fun b ↦ LieSpace.adIsometry hG (hv b.1.2)

end LieAd

end WilsonLoop

end CoreLean
