module

public import CoreLean.SequenceOperators
public import CoreLean.WilsonLoop.Core.CompressedInverseConj
public import CoreLean.WilsonLoop.Core.CompressedInverseRetract
public import CoreLean.WilsonLoop.Core.FieldComplexification
public import CoreLean.WilsonLoop.ForMathlib.LinearAlgebra.Complex.RealFormSchur
public import CoreLean.WilsonLoop.GaugeGroup.LieComplexify
public import CoreLean.WilsonLoop.GaugeGroup.PreservesLie

/-!
# The compressions to the `𝔤^c`-valued functions, and the compressed inverses

Upstream's operators of a sequence (Core `def:operators`, `def:landau-operators`) are complex
linear maps of matrix-valued functions, and their inverses are compressed inverses
`cinv Π T = Π (ΠTΠ + 1 - Π)⁻¹` (`CompressedInverse.cinv`) for the pointwise orthogonal
projection `Π = π` onto `𝔤^c` (`SequenceOperators.piFun`).  Our operators of the levels are real
linear maps of the `𝔤`-valued `ℓ²` functions, compressions `proj ∘ T ∘ val`
(`LieSpace.compressL2`), and their complex extensions act on the `𝔤^c`-valued functions
(`RealForm.piLp` of `LieSpace.realForm`).

This file connects the two.  The `𝔤^c`-valued functions are an exact model of the range of `π`:
the inclusion `valLieC` and the projection `projLieC` satisfy `projLieC ∘ valLieC = 1` and
`valLieC ∘ projLieC = π`.  So the compressed inverse is the inverse of the compression
`compressLieC T = projLieC ∘ T ∘ valLieC` (`compressLieC_cinv_piFun`, from
`CompressedInverse.cinv_eq_comp_ringInverse_comp_of_eq`), with no hypothesis on `T`.  Where `T`
preserves the `𝔤`-valued functions, `compressLieC T` is the complex extension of the real
compression `compressL2 T` (`extendHom_compressL2_eq_compressLieC`), and the compressed inverse
of `T` is the inverse of `compressL2 T` on the `𝔤`-valued functions (`cinv_piFun_valL2`,
`compressL2_cinv_piFun`).  The compressions are multiplicative on the maps which preserve `𝔤^c`
(`GaugeGroup.PreservesLieC`, `compressLieC_comp_of_preservesLieC`) and additive
(`compressLieC_add`, …).

These are the rules by which the operators of the old sequence at the trivial configuration
(`G' = (Δ'_𝖺)⁻¹`, `R`, `G = (Δ_𝖺)⁻¹`, `(QGQ^*)⁻¹`) become composites of complex extensions of
real operators and of their inverses, whose symbols are composites and inverses of symbols
(Supplement `S-sec:symbols`, "Symbols").

## Main definitions

* `GaugeGroup.LieSpace.valLieC hG ι`, `GaugeGroup.LieSpace.projLieC hG ι`: the inclusion of the
  `𝔤^c`-valued functions into the matrix-valued functions, and the pointwise projection `π` onto
  them.
* `GaugeGroup.LieSpace.compressLieC hG T`: the compression `π ∘ T ∘ val` to the `𝔤^c`-valued
  functions.

## Main statements

* `GaugeGroup.LieSpace.compressLieC_cinv_piFun`: **the compression of the compressed inverse is
  the inverse of the compression**, `(cinv π T)_c = (T_c)⁻¹`; between two maps,
  `compressLieC_comp_cinv_piFun_comp`.
* `GaugeGroup.LieSpace.compressLieC_Mop_cinv_piFun`, `compressLieC_Xop_piFun`,
  `compressLieC_Rop_piFun`, `compressLieC_Hop_piFun`: the same for upstream's composite operators
  `Q'G'²Q'^*`, `P`, `R` and `H` of the compressed inverses.
* `SequenceOperators.piF0_univ_eq_piFun`, `SequenceOperators.piF1_univ_eq_conj`,
  `SequenceOperators.cinv_piF1_univ`: on the torus upstream's compressions of the forms are `π`,
  and the compressed inverse of the `1`-forms is that of `π` through the currying.
* `GaugeGroup.LieSpace.projForm1L2_piF1_univ`, `GaugeGroup.LieSpace.compressForm1L2_piF1_univ_comp`:
  the real compressions of the `1`-forms do not see the compression on the torus.
* `GaugeGroup.LieSpace.preservesLieC_cinv_piFun`, `GaugeGroup.PreservesLie.cinv_piFun`:
  the compressed inverse preserves the `𝔤^c`-valued functions, and the `𝔤`-valued ones if `T`
  does; so do upstream's composites `P` and `R` (`GaugeGroup.PreservesLie.xop`,
  `GaugeGroup.PreservesLie.rop`).
* `GaugeGroup.LieSpace.preservesLie_of_piFun_star`: a map commuting with `π` and with the
  conjugate transpose preserves the `𝔤`-valued functions.
* `GaugeGroup.LieSpace.compressL2_piFun_comp`,
  `GaugeGroup.LieSpace.piFun_apply_valL2_of_preservesLie`: the real compression does not see a
  projection `π` after the map, and `π T val = val T_ℝ` where `π T` preserves `𝔤`.
* `GaugeGroup.LieSpace.compressL2_comp_of_preservesLie`,
  `GaugeGroup.LieSpace.compressL2_restrictScalars_comp`: the real compressions are multiplicative
  on the maps which preserve `𝔤`.
* `GaugeGroup.LieSpace.extendHom_compressL2_eq_compressLieC`: for a map preserving the
  `𝔤`-valued functions, the complex extension of its real compression is its compression to `𝔤^c`.
* `GaugeGroup.LieSpace.coe_extendHom_compressL2_apply`,
  `GaugeGroup.LieSpace.coe_extendHom_compressForm1L2_apply`: so it acts as the map on the
  `𝔤^c`-valued functions, and on the `𝔤^c`-valued `1`-forms.
* `GaugeGroup.LieSpace.cinv_piFun_valL2`, `GaugeGroup.LieSpace.compressL2_cinv_piFun`: for such a
  map `T`, `cinv π T` is the inverse of the real compression of `T` on the `𝔤`-valued functions.
* `GaugeGroup.LieSpace.preservesLie_piFun_comp_of_cinv`,
  `GaugeGroup.LieSpace.compressL2_cinv_piFun_of_mem`: the same if only the compressed inverse is
  known to have values in `𝔤`; `GaugeGroup.LieSpace.compressForm1L2_cinv_piF1` for the `1`-forms
  on the torus.
* `GaugeGroup.LieSpace.compressL2_Mop_cinv_piFun`, `compressL2_Xop_piFun`, `compressL2_Rop_piFun`:
  the real compressions of upstream's composites `Q'G'²Q'^*`, `P` and `R` of maps preserving `𝔤`
  are the same composites of the real compressions and of their inverses.
* `GaugeGroup.LieSpace.compressL2_add`, `compressL2_sub`, `compressL2_smul`: the real compression
  is linear in the map.

## References

* Core `def:operators`, `def:landau-operators`; Supplement `S-sec:symbols` ("Symbols").
-/

@[expose] public section

open CoreLean.CompressedInverse CoreLean.SequenceOperators

noncomputable section

namespace CoreLean

variable {N : ℕ}

namespace GaugeGroup.LieSpace

variable {G : GaugeGroup N} (hG : G.LieInput) {ι κ ν : Type*}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- The complexified Lie algebra `𝔤^c`. -/
local notation "𝔤ᶜ" => G.lieCSubmodule hG

/-! ### The inclusion and the projection -/

variable (ι) in
/-- **The inclusion of the `𝔤^c`-valued functions into the matrix-valued functions**, a complex
linear map. -/
def valLieC : (ι → 𝔤ᶜ) →ₗ[ℂ] (ι → Mat) :=
  LinearMap.compLeft (G.lieCSubmodule hG).subtype ι

variable (ι) in
/-- **The pointwise orthogonal projection `π` onto `𝔤^c`**, as a map to the `𝔤^c`-valued
functions (`piProj`). -/
def projLieC : (ι → Mat) →ₗ[ℂ] (ι → 𝔤ᶜ) :=
  LinearMap.compLeft ((RelativeAverage.piL hG).toLinearMap.codRestrict (G.lieCSubmodule hG)
    (CoreLean.proj_mem hG)) ι

variable {hG} in
@[simp]
theorem valLieC_apply (F : ι → 𝔤ᶜ) (i : ι) : valLieC hG ι F i = F i :=
  rfl

@[simp]
theorem coe_projLieC_apply (A : ι → Mat) (i : ι) :
    (projLieC hG ι A i : Mat) = CoreLean.piProj hG (A i) :=
  rfl

variable {hG} in
/-- **`π ∘ val = 1`** on the `𝔤^c`-valued functions. -/
@[simp]
theorem projLieC_valLieC (F : ι → 𝔤ᶜ) : projLieC hG ι (valLieC hG ι F) = F :=
  funext fun i ↦ Subtype.ext (RelativeAverage.piProj_self hG (F i).2)

theorem projLieC_comp_valLieC : projLieC hG ι ∘ₗ valLieC hG ι = LinearMap.id :=
  LinearMap.ext projLieC_valLieC

/-- **`val ∘ π = π`**: the `𝔤^c`-valued functions are an exact model of the range of `π`. -/
theorem valLieC_comp_projLieC : valLieC hG ι ∘ₗ projLieC hG ι = piFun hG ι :=
  rfl

/-- **`val ∘ π` is the identity on the functions with values in `𝔤^c`.** -/
theorem valLieC_projLieC_of_mem {A : ι → Mat} (hA : ∀ i, A i ∈ G.lieC) :
    valLieC hG ι (projLieC hG ι A) = A :=
  funext fun i ↦ RelativeAverage.piProj_self hG (hA i)

variable {hG} in
/-- The `𝔤`-valued functions are `𝔤^c`-valued: `val` of the real form is `val` of `ℓ²`. -/
theorem valLieC_piLp_incl (f : L2 hG ι) :
    valLieC hG ι ((RealForm.piLp (fun _ : ι ↦ realForm hG) 2).incl f) = valL2 hG ι f :=
  funext fun i ↦ by
    rw [valLieC_apply, RealForm.piLp_incl_apply, coe_realForm_incl_apply, valL2_apply]

/-- **The maps preserving `𝔤`, through the inclusion of the `𝔤`-valued `ℓ²` functions.** -/
theorem preservesLie_iff_valL2 {T : (ι → Mat) → (κ → Mat)} :
    PreservesLie G T ↔ ∀ f k, T (valL2 hG ι f) k ∈ G.lie := by
  refine preservesLie_iff.trans ⟨fun h f ↦ h _ (valL2_apply_mem f), fun h A hA k ↦ ?_⟩
  simpa only [valL2_projL2_of_mem hA] using h (projL2 hG ι A) k

/-- **The real compressions are multiplicative on the maps which preserve `𝔤`**
(`compressL2_comp_of_mapsTo`). -/
theorem compressL2_comp_of_preservesLie (T : (κ → Mat) →ₗ[ℝ] (ν → Mat))
    {T' : (ι → Mat) →ₗ[ℝ] (κ → Mat)} (hT' : PreservesLie G T') :
    compressL2 hG (T ∘ₗ T') = compressL2 hG T ∘ₗ compressL2 hG T' :=
  compressL2_comp_of_mapsTo T ((preservesLie_iff_valL2 hG).1 hT')

/-- **The real compressions of complex linear maps are multiplicative on the maps which preserve
`𝔤`** (`compressL2_comp_of_preservesLie`). -/
theorem compressL2_restrictScalars_comp (T : (κ → Mat) →ₗ[ℂ] (ν → Mat))
    {T' : (ι → Mat) →ₗ[ℂ] (κ → Mat)} (hT' : PreservesLie G T') :
    compressL2 hG ((T ∘ₗ T').restrictScalars ℝ) =
      compressL2 hG (T.restrictScalars ℝ) ∘ₗ compressL2 hG (T'.restrictScalars ℝ) := by
  rw [LinearMap.restrictScalars_comp]
  exact compressL2_comp_of_preservesLie hG (T.restrictScalars ℝ) hT'

/-- **The real compression is additive.** -/
theorem compressL2_add (T T' : (ι → Mat) →ₗ[ℝ] (κ → Mat)) :
    compressL2 hG (T + T') = compressL2 hG T + compressL2 hG T' := by
  rw [compressL2, compressL2, compressL2, LinearMap.add_comp, LinearMap.comp_add]

/-- **The real compression commutes with the differences.** -/
theorem compressL2_sub (T T' : (ι → Mat) →ₗ[ℝ] (κ → Mat)) :
    compressL2 hG (T - T') = compressL2 hG T - compressL2 hG T' := by
  rw [compressL2, compressL2, compressL2, LinearMap.sub_comp, LinearMap.comp_sub]

/-- **The real compression is homogeneous under the real scalars.** -/
theorem compressL2_smul (r : ℝ) (T : (ι → Mat) →ₗ[ℝ] (κ → Mat)) :
    compressL2 hG (r • T) = r • compressL2 hG T := by
  rw [compressL2, compressL2, LinearMap.smul_comp, LinearMap.comp_smul]

/-- **The real compression of a real multiple of a complex linear map** is the real multiple of
its real compression. -/
theorem compressL2_restrictScalars_ofReal_smul (r : ℝ) (T : (ι → Mat) →ₗ[ℂ] (κ → Mat)) :
    compressL2 hG (((r : ℂ) • T).restrictScalars ℝ) = r • compressL2 hG (T.restrictScalars ℝ) := by
  rw [← compressL2_smul]
  congr 1

/-- **The real compression of the `1`-forms is homogeneous under the real scalars.** -/
theorem compressForm1L2_smul {n n' : ℕ} (r : ℝ) (T : Form1 N n →ₗ[ℝ] Form1 N n') :
    compressForm1L2 hG (r • T) = r • compressForm1L2 hG T := by
  rw [compressForm1L2, compressForm1L2, LinearMap.smul_comp, LinearMap.comp_smul]

/-- **The real compression of the `1`-forms is additive.** -/
theorem compressForm1L2_add {n n' : ℕ} (T T' : Form1 N n →ₗ[ℝ] Form1 N n') :
    compressForm1L2 hG (T + T') = compressForm1L2 hG T + compressForm1L2 hG T' := by
  rw [compressForm1L2, LinearMap.add_comp, LinearMap.comp_add]
  rfl

/-- **The real compression of the `1`-forms of a difference** is the difference. -/
theorem compressForm1L2_sub {n n' : ℕ} (T T' : Form1 N n →ₗ[ℝ] Form1 N n') :
    compressForm1L2 hG (T - T') = compressForm1L2 hG T - compressForm1L2 hG T' := by
  rw [compressForm1L2, LinearMap.sub_comp, LinearMap.comp_sub]
  rfl

/-- **The real compression of the `1`-forms of a real multiple of a complex linear map** is the
real multiple of its real compression. -/
theorem compressForm1L2_restrictScalars_ofReal_smul {n n' : ℕ} (r : ℝ)
    (T : Form1 N n →ₗ[ℂ] Form1 N n') :
    compressForm1L2 hG (((r : ℂ) • T).restrictScalars ℝ) =
      r • compressForm1L2 hG (T.restrictScalars ℝ) := by
  rw [← compressForm1L2_smul]
  congr 1

/-- **The maps preserving `𝔤^c`, through the inclusion of the `𝔤^c`-valued functions.** -/
theorem preservesLieC_iff_valLieC {T : (ι → Mat) → (κ → Mat)} :
    PreservesLieC G T ↔ ∀ F k, T (valLieC hG ι F) k ∈ G.lieC := by
  refine preservesLieC_iff.trans ⟨fun h F ↦ h _ fun i ↦ (F i).2, fun h A hA k ↦ ?_⟩
  simpa only [valLieC_projLieC_of_mem hG hA] using h (projLieC hG ι A) k

/-- **`π` preserves the `𝔤^c`-valued functions**: its values lie in `𝔤^c`. -/
theorem preservesLieC_piFun : PreservesLieC G (piFun hG ι) :=
  preservesLieC_of_forall_mem fun A k ↦ (projLieC hG ι A k).2

/-- **`π` preserves the `𝔤`-valued functions**: it is the identity on them. -/
theorem preservesLie_piFun : PreservesLie G (piFun hG ι) :=
  preservesLie_iff.2 fun A hA k ↦ by
    rw [← valLieC_comp_projLieC, LinearMap.comp_apply,
      valLieC_projLieC_of_mem hG fun i ↦ G.lie_subset_lieC (hA i)]
    exact hA k

/-- **A map commuting with `π` and with the conjugate transpose preserves the `𝔤`-valued
functions**: `𝔤` is the set of the Hermitian elements of `𝔤^c` (`GaugeGroup.mem_lie_iff`). -/
theorem preservesLie_of_piFun_star {T : (ι → Mat) → (κ → Mat)}
    (hπ : ∀ A, T (piFun hG ι A) = piFun hG κ (T A)) (hstar : ∀ A, T (star A) = star (T A)) :
    PreservesLie G T := by
  refine preservesLie_iff.2 fun A hA k ↦ mem_lie_iff.2 ⟨?_, ?_⟩
  · rw [← valLieC_projLieC_of_mem hG fun i ↦ G.lie_subset_lieC (hA i), ← LinearMap.comp_apply,
      valLieC_comp_projLieC, hπ]
    exact (projLieC hG κ (T A) k).2
  · have hA' : star A = A := funext fun i ↦ (mem_lie_iff.1 (hA i)).2
    rw [← Matrix.star_eq_conjTranspose, ← Pi.star_apply, ← hstar, hA']

/-! ### The compressions -/

/-- **The compression of a complex linear map of matrix-valued functions** to the `𝔤^c`-valued
functions: `π ∘ T ∘ val`.  Where `T` preserves the `𝔤^c`-valued functions it is the restriction of
`T` (`valLieC_compressLieC_of_preservesLieC`). -/
def compressLieC (T : (ι → Mat) →ₗ[ℂ] (κ → Mat)) : (ι → 𝔤ᶜ) →ₗ[ℂ] (κ → 𝔤ᶜ) :=
  projLieC hG κ ∘ₗ T ∘ₗ valLieC hG ι

variable {hG} in
theorem compressLieC_apply (T : (ι → Mat) →ₗ[ℂ] (κ → Mat)) (F : ι → 𝔤ᶜ) :
    compressLieC hG T F = projLieC hG κ (T (valLieC hG ι F)) :=
  rfl

@[simp]
theorem compressLieC_id :
    compressLieC hG (LinearMap.id : (ι → Mat) →ₗ[ℂ] (ι → Mat)) = LinearMap.id :=
  projLieC_comp_valLieC hG

@[simp]
theorem compressLieC_zero : compressLieC hG (0 : (ι → Mat) →ₗ[ℂ] (κ → Mat)) = 0 := by
  ext; simp [compressLieC_apply]

@[simp]
theorem compressLieC_add (T T' : (ι → Mat) →ₗ[ℂ] (κ → Mat)) :
    compressLieC hG (T + T') = compressLieC hG T + compressLieC hG T' :=
  LinearMap.ext fun F ↦ by simp [compressLieC_apply]

@[simp]
theorem compressLieC_sub (T T' : (ι → Mat) →ₗ[ℂ] (κ → Mat)) :
    compressLieC hG (T - T') = compressLieC hG T - compressLieC hG T' :=
  LinearMap.ext fun F ↦ by simp [compressLieC_apply]

@[simp]
theorem compressLieC_smul (c : ℂ) (T : (ι → Mat) →ₗ[ℂ] (κ → Mat)) :
    compressLieC hG (c • T) = c • compressLieC hG T :=
  LinearMap.ext fun F ↦ by simp [compressLieC_apply]

variable {hG} in
/-- **The compression of a map which preserves the `𝔤^c`-valued functions is its restriction.** -/
theorem valLieC_compressLieC_of_preservesLieC {T : (ι → Mat) →ₗ[ℂ] (κ → Mat)}
    (hT : PreservesLieC G T) (F : ι → 𝔤ᶜ) :
    valLieC hG κ (compressLieC hG T F) = T (valLieC hG ι F) :=
  valLieC_projLieC_of_mem hG ((preservesLieC_iff_valLieC hG).1 hT F)

/-- **The compressions are multiplicative on the maps which preserve the `𝔤^c`-valued
functions**: if `T'` does, the compression of `T ∘ T'` is that of `T` after that of `T'`. -/
theorem compressLieC_comp_of_preservesLieC (T : (κ → Mat) →ₗ[ℂ] (ν → Mat))
    {T' : (ι → Mat) →ₗ[ℂ] (κ → Mat)} (hT' : PreservesLieC G T') :
    compressLieC hG (T ∘ₗ T') = compressLieC hG T ∘ₗ compressLieC hG T' :=
  LinearMap.ext fun F ↦ by
    simp only [LinearMap.comp_apply, compressLieC_apply,
      valLieC_projLieC_of_mem hG ((preservesLieC_iff_valLieC hG).1 hT' F)]

/-- **The compression of `T ∘ π` is that of `T`.** -/
@[simp]
theorem compressLieC_comp_piFun (T : (κ → Mat) →ₗ[ℂ] (ν → Mat)) :
    compressLieC hG (T ∘ₗ piFun hG κ) = compressLieC hG T := by
  ext F
  simp only [compressLieC_apply, LinearMap.comp_apply, ← valLieC_comp_projLieC hG,
    projLieC_valLieC]

/-- **The compression of `π ∘ T` is that of `T`.** -/
@[simp]
theorem compressLieC_piFun_comp (T : (ι → Mat) →ₗ[ℂ] (κ → Mat)) :
    compressLieC hG (piFun hG κ ∘ₗ T) = compressLieC hG T :=
  LinearMap.ext fun F ↦ funext fun k ↦ Subtype.ext <| by
    simp [compressLieC_apply, piFun, piProj_idem]

/-! ### The compressed inverse -/

/-- **The compression of the compressed inverse is the inverse of the compression**:
`π (cinv π T) val = (π T val)⁻¹`, for every `T`, both sides being `0` when `π T val` is not
invertible.  The `𝔤^c`-valued functions are an exact model of the range of `π`
(`projLieC_comp_valLieC`, `valLieC_comp_projLieC`), so `cinv π T = val (π T val)⁻¹ π`
(`CompressedInverse.cinv_eq_comp_ringInverse_comp_of_eq`). -/
theorem compressLieC_cinv_piFun (T : Module.End ℂ (ι → Mat)) :
    compressLieC hG (cinv (piFun hG ι) T) = Ring.inverse (compressLieC hG T) := by
  rw [cinv_eq_comp_ringInverse_comp_of_eq (projLieC_comp_valLieC hG) (valLieC_comp_projLieC hG)]
  ext F
  simp only [compressLieC_apply, LinearMap.comp_apply, projLieC_valLieC]
  rfl

/-- **The compressed inverse is the inclusion of the inverse of the compression**:
`cinv π T = val (π T val)⁻¹ π`. -/
theorem cinv_piFun_eq_valLieC_comp (T : Module.End ℂ (ι → Mat)) :
    cinv (piFun hG ι) T =
      valLieC hG ι ∘ₗ Ring.inverse (compressLieC hG T) ∘ₗ projLieC hG ι :=
  cinv_eq_comp_ringInverse_comp_of_eq (projLieC_comp_valLieC hG) (valLieC_comp_projLieC hG) T

/-- **The compressed inverse preserves `𝔤^c`**: its values are those of `π`. -/
theorem preservesLieC_cinv_piFun (T : Module.End ℂ (ι → Mat)) :
    PreservesLieC G (cinv (piFun hG ι) T) :=
  preservesLieC_of_forall_mem fun A k ↦ by
    rw [cinv_piFun_eq_valLieC_comp]
    exact (Ring.inverse (compressLieC hG T) (projLieC hG ι A) k).2

/-- **A compressed inverse between two maps compresses to the inverse of the compression**:
`π (A (cinv π T) B) val = (π A val) (π T val)⁻¹ (π B val)`, for all `A`, `T`, `B`: the compressed
inverse preserves `𝔤^c` and does not see the complement of `𝔤^c` (`CompressedInverse.cinv_P`), so
the compression is multiplicative here, and the compression of the compressed inverse is the
inverse of the compression (`compressLieC_cinv_piFun`). -/
theorem compressLieC_comp_cinv_piFun_comp (A : (ι → Mat) →ₗ[ℂ] (ν → Mat))
    (T : Module.End ℂ (ι → Mat)) (B : (κ → Mat) →ₗ[ℂ] (ι → Mat)) :
    compressLieC hG (A ∘ₗ cinv (piFun hG ι) T ∘ₗ B) =
      compressLieC hG A ∘ₗ Ring.inverse (compressLieC hG T) ∘ₗ compressLieC hG B := by
  have hB : cinv (piFun hG ι) T ∘ₗ B = cinv (piFun hG ι) T ∘ₗ piFun hG ι ∘ₗ B :=
    LinearMap.ext fun x ↦ (cinv_P (piFun_idem hG ι) (B x)).symm
  have hπB : PreservesLieC G (piFun hG ι ∘ₗ B) :=
    preservesLieC_of_forall_mem fun x k ↦ (projLieC hG ι (B x) k).2
  have hXπB := (preservesLieC_cinv_piFun hG T).comp hπB
  rw [hB, compressLieC_comp_of_preservesLieC hG A hXπB,
    compressLieC_comp_of_preservesLieC hG _ hπB, compressLieC_piFun_comp,
    compressLieC_cinv_piFun]

section Composites

variable (T : Module.End ℂ (ι → Matrix (Fin N) (Fin N) ℂ))
  (Q : (ι → Matrix (Fin N) (Fin N) ℂ) →ₗ[ℂ] (κ → Matrix (Fin N) (Fin N) ℂ))
  (Qs : (κ → Matrix (Fin N) (Fin N) ℂ) →ₗ[ℂ] (ι → Matrix (Fin N) (Fin N) ℂ))

/-- **The compression of `Q'G'²Q'^*`** (`CompressedInverse.Mop`) for `G' = cinv π T`: the same
operator of the compressions, `G'` becoming `(π T val)⁻¹`. -/
theorem compressLieC_Mop_cinv_piFun :
    compressLieC hG (Mop (cinv (piFun hG ι) T) Q Qs) =
      Mop (Ring.inverse (compressLieC hG T)) (compressLieC hG Q) (compressLieC hG Qs) := by
  ext F
  simp only [Mop, compressLieC_apply, LinearMap.comp_apply, cinv_piFun_eq_valLieC_comp hG T,
    projLieC_valLieC]

/-- **The compression of `P = G'Q'^*(Q'G'²Q'^*)⁻¹Q'G'`** (`CompressedInverse.Xop`) for
`G' = cinv π T` and the compression `π` on both spaces: the same operator of the compressions,
the compressed inverses becoming inverses (`compressLieC_Mop_cinv_piFun`). -/
theorem compressLieC_Xop_piFun :
    compressLieC hG (Xop (piFun hG κ) (cinv (piFun hG ι) T) Q Qs) =
      Ring.inverse (compressLieC hG T) ∘ₗ compressLieC hG Qs ∘ₗ
        Ring.inverse (Mop (Ring.inverse (compressLieC hG T)) (compressLieC hG Q)
          (compressLieC hG Qs)) ∘ₗ compressLieC hG Q ∘ₗ Ring.inverse (compressLieC hG T) := by
  rw [Xop, cinv_piFun_eq_valLieC_comp hG (Mop _ Q Qs), compressLieC_Mop_cinv_piFun]
  ext F
  simp only [compressLieC_apply, LinearMap.comp_apply, cinv_piFun_eq_valLieC_comp hG T,
    projLieC_valLieC]

/-- **The compression of `π` is the identity.** -/
@[simp]
theorem compressLieC_piFun : compressLieC hG (piFun hG ι) = LinearMap.id := by
  ext F
  simp [compressLieC_apply, ← valLieC_comp_projLieC]

/-- **The compression of `R = π - P`** (`CompressedInverse.Rop`, `compressLieC_Xop_piFun`). -/
theorem compressLieC_Rop_piFun :
    compressLieC hG (Rop (piFun hG ι) (piFun hG κ) (cinv (piFun hG ι) T) Q Qs) =
      LinearMap.id - Ring.inverse (compressLieC hG T) ∘ₗ compressLieC hG Qs ∘ₗ
        Ring.inverse (Mop (Ring.inverse (compressLieC hG T)) (compressLieC hG Q)
          (compressLieC hG Qs)) ∘ₗ compressLieC hG Q ∘ₗ Ring.inverse (compressLieC hG T) := by
  rw [Rop, compressLieC_sub, compressLieC_Xop_piFun, compressLieC_piFun]

/-- **The compression of `H = GQ^*(QGQ^*)⁻¹`** (`CompressedInverse.Hop`) for `G = cinv π T` and
the compression `π` of the functions on the layers. -/
theorem compressLieC_Hop_piFun :
    compressLieC hG (Hop (piFun hG κ) (cinv (piFun hG ι) T) Q Qs) =
      Ring.inverse (compressLieC hG T) ∘ₗ compressLieC hG Qs ∘ₗ
        Ring.inverse (compressLieC hG Q ∘ₗ Ring.inverse (compressLieC hG T) ∘ₗ
          compressLieC hG Qs) := by
  rw [Hop, cinv_piFun_eq_valLieC_comp hG (Q ∘ₗ _ ∘ₗ Qs), compressLieC_comp_cinv_piFun_comp]
  ext F
  simp only [compressLieC_apply, LinearMap.comp_apply, cinv_piFun_eq_valLieC_comp hG T,
    projLieC_valLieC]

end Composites

/-! ### The complex extensions of the real compressions -/

/-- **The complex extension of the real compression of a map preserving `𝔤` is its compression to
`𝔤^c`** (`extendHom_compressL2_eq`): `T(A + iB) = TA + iTB`. -/
theorem extendHom_compressL2_eq_compressLieC {T : (ι → Mat) →ₗ[ℂ] (κ → Mat)}
    (hT : PreservesLie G T) :
    (RealForm.piLp (fun _ ↦ realForm hG) 2).extendHom (RealForm.piLp (fun _ ↦ realForm hG) 2)
      (compressL2 hG (T.restrictScalars ℝ)) = compressLieC hG T :=
  WilsonLoop.extendHom_compressL2_eq hG ((preservesLie_iff_valL2 hG).1 hT) fun F k ↦ by
    rw [compressLieC_apply, coe_projLieC_apply,
      RelativeAverage.piProj_self hG
        (hT.preservesLieC.apply_mem (A := valLieC hG ι F) (fun i ↦ (F i).2) k)]
    rfl

/-- **The complex extension of the real compression of a map preserving `𝔤` acts as the map on the
`𝔤^c`-valued functions** (`extendHom_compressL2_eq_compressLieC`). -/
theorem coe_extendHom_compressL2_apply {T : (ι → Mat) →ₗ[ℂ] (κ → Mat)} (hT : PreservesLie G T)
    (F : ι → G.lieCSubmodule hG) (k : κ) :
    ((RealForm.piLp (fun _ ↦ realForm hG) 2).extendHom (RealForm.piLp (fun _ ↦ realForm hG) 2)
      (compressL2 hG (T.restrictScalars ℝ)) F k : Mat) = T (valLieC hG ι F) k := by
  rw [extendHom_compressL2_eq_compressLieC hG hT, compressLieC_apply, coe_projLieC_apply,
    RelativeAverage.piProj_self hG
      (hT.preservesLieC.apply_mem (A := valLieC hG ι F) (fun i ↦ (F i).2) k)]

/-- **The complex extension of the compression of a complex linear map of `1`-forms which preserves
the `𝔤`-valued forms acts as the map on the `𝔤^c`-valued forms**
(`coe_extendHom_compressL2_apply`, read through the currying of upstream's `Form1`). -/
theorem coe_extendHom_compressForm1L2_apply {n n' : ℕ} {T : Form1 N n →ₗ[ℂ] Form1 N n'}
    (hT : ∀ B : Form1 N n, (∀ μ x, B μ x ∈ G.lie) → ∀ μ x, T B μ x ∈ G.lie)
    (F : Fin 4 × Site n → G.lieCSubmodule hG) (b : Fin 4 × Site n') :
    ((RealForm.piLp (fun _ ↦ realForm hG) 2).extendHom (RealForm.piLp (fun _ ↦ realForm hG) 2)
      (compressForm1L2 hG (T.restrictScalars ℝ)) F b : Mat) =
      T (fun μ x ↦ F (μ, x)) b.1 b.2 :=
  coe_extendHom_compressL2_apply hG
    (T := (LinearEquiv.curry ℂ _ (Fin 4) (Site n')).symm.toLinearMap ∘ₗ T ∘ₗ
      (LinearEquiv.curry ℂ _ (Fin 4) (Site n)).toLinearMap)
    (preservesLie_iff.2 fun _ hA _ ↦ hT _ (fun μ x ↦ hA (μ, x)) _ _) F b

variable [Finite ι]

variable {hG} in
/-- **The compressed inverse of a map preserving `𝔤` is the inverse of its real compression** on
the `𝔤`-valued functions: `cinv π T (val f) = val ((proj T val)⁻¹ f)`.  The complex extension of
the real compression is the compression to `𝔤^c` (`extendHom_compressL2_eq_compressLieC`), whose
inverse is the extension of the real inverse (`RealForm.extend_ringInverse`). -/
theorem cinv_piFun_valL2 {T : Module.End ℂ (ι → Mat)} (hT : PreservesLie G T) (f : L2 hG ι) :
    cinv (piFun hG ι) T (valL2 hG ι f) =
      valL2 hG ι (Ring.inverse (compressL2 hG (T.restrictScalars ℝ)) f) := by
  have : Fintype ι := Fintype.ofFinite ι
  set e := RealForm.piLp (fun _ : ι ↦ realForm hG) 2
  have hext : e.extend (compressL2 hG (T.restrictScalars ℝ)) = compressLieC hG T := by
    rw [← RealForm.extendHom_self, extendHom_compressL2_eq_compressLieC hG hT]
  rw [cinv_piFun_eq_valLieC_comp, LinearMap.comp_apply, LinearMap.comp_apply,
    ← valLieC_piLp_incl, projLieC_valLieC, ← hext, ← RealForm.extend_ringInverse,
    RealForm.extend_incl, valLieC_piLp_incl]

/-- **The compressed inverse of a map preserving `𝔤` preserves `𝔤`** (`cinv_piFun_valL2`). -/
theorem _root_.CoreLean.GaugeGroup.PreservesLie.cinv_piFun {T : Module.End ℂ (ι → Mat)}
    (hT : PreservesLie G T) :
    PreservesLie G (cinv (piFun hG ι) T) :=
  (preservesLie_iff_valL2 hG).2 fun f k ↦ by
    rw [cinv_piFun_valL2 hT]
    exact valL2_apply_mem _ k

omit [Finite ι] in
/-- **`P = G'Q'^*(Q'G'²Q'^*)⁻¹Q'G'` preserves `𝔤`** (`CompressedInverse.Xop`) if `G' = T`,
`Q' = A` and `Q'^* = B` do, the inverse being compressed by `π` (`PreservesLie.cinv_piFun`). -/
theorem _root_.CoreLean.GaugeGroup.PreservesLie.xop [Finite κ] {T : Module.End ℂ (ι → Mat)}
    {A : (ι → Mat) →ₗ[ℂ] (κ → Mat)} {B : (κ → Mat) →ₗ[ℂ] (ι → Mat)} (hT : PreservesLie G T)
    (hA : PreservesLie G A) (hB : PreservesLie G B) :
    PreservesLie G (Xop (piFun hG κ) T A B) := by
  have hM : PreservesLie G (Mop T A B) := hA.comp (hT.comp (hT.comp hB))
  exact hT.comp (hB.comp ((hM.cinv_piFun hG).comp (hA.comp hT)))

omit [Finite ι] in
/-- **`R = π - P` preserves `𝔤`** (`CompressedInverse.Rop`) if `G' = T`, `Q' = A` and `Q'^* = B`
do (`PreservesLie.xop`). -/
theorem _root_.CoreLean.GaugeGroup.PreservesLie.rop [Finite κ] {T : Module.End ℂ (ι → Mat)}
    {A : (ι → Mat) →ₗ[ℂ] (κ → Mat)} {B : (κ → Mat) →ₗ[ℂ] (ι → Mat)} (hT : PreservesLie G T)
    (hA : PreservesLie G A) (hB : PreservesLie G B) :
    PreservesLie G (Rop (piFun hG ι) (piFun hG κ) T A B) :=
  (preservesLie_piFun hG).sub hG (hT.xop hG hA hB)

/-- **The real compression of the compressed inverse of a map preserving `𝔤` is the inverse of
its real compression**: `proj (cinv π T) val = (proj T val)⁻¹` (`cinv_piFun_valL2`). -/
theorem compressL2_cinv_piFun {T : Module.End ℂ (ι → Mat)} (hT : PreservesLie G T) :
    compressL2 hG ((cinv (piFun hG ι) T).restrictScalars ℝ) =
      Ring.inverse (compressL2 hG (T.restrictScalars ℝ)) :=
  LinearMap.ext fun f ↦ by
    rw [compressL2_apply, LinearMap.restrictScalars_apply, cinv_piFun_valL2 hT, projL2_valL2]

omit [Finite ι] in
/-- `π` fixes the `𝔤`-valued functions. -/
@[simp]
theorem piFun_valL2 (f : L2 hG ι) : piFun hG ι (valL2 hG ι f) = valL2 hG ι f :=
  funext fun i ↦ RelativeAverage.piProj_self hG (G.lie_subset_lieC (valL2_apply_mem f i))

omit [Finite ι] in
/-- **The real compression of `π` is the identity**: `π` fixes the `𝔤`-valued functions. -/
@[simp]
theorem compressL2_piFun : compressL2 hG ((piFun hG ι).restrictScalars ℝ) = LinearMap.id :=
  LinearMap.ext fun f ↦ by
    rw [compressL2_apply, LinearMap.restrictScalars_apply, piFun_valL2, projL2_valL2,
      LinearMap.id_apply]

omit [Finite ι] in
/-- **`π` drops out of a real compression**: the projection onto `𝔤` factors through `π`
(`proj_piProj`). -/
theorem compressL2_piFun_comp [NeZero N] (T : (κ → Mat) →ₗ[ℂ] (ι → Mat)) :
    compressL2 hG ((piFun hG ι ∘ₗ T).restrictScalars ℝ) = compressL2 hG (T.restrictScalars ℝ) :=
  LinearMap.ext fun f ↦ by
    simp only [compressL2_apply, LinearMap.restrictScalars_apply, LinearMap.comp_apply, projL2,
      LinearMap.compLeft]
    congr 1
    funext k
    exact proj_piProj _

omit [Finite ι] in
/-- **The real form of an operator which preserves `𝔤` up to `π`**: if `π ∘ T` maps the
`𝔤`-valued functions to `𝔤`-valued ones, `π T f` is the real compression of `T` applied to `f`
(`valL2_compressL2_of_mapsTo`, `compressL2_piFun_comp`). -/
theorem piFun_apply_valL2_of_preservesLie [NeZero N] {T : (κ → Mat) →ₗ[ℂ] (ι → Mat)}
    (hT : PreservesLie G (piFun hG ι ∘ₗ T)) (f : L2 hG κ) :
    piFun hG ι (T (valL2 hG κ f)) = valL2 hG ι (compressL2 hG (T.restrictScalars ℝ) f) := by
  rw [← compressL2_piFun_comp, valL2_compressL2_of_mapsTo ((preservesLie_iff_valL2 hG).1 hT)]
  rfl

/-- **A map whose compressed inverse preserves `𝔤` preserves `𝔤` up to `π`.** The compressed
inverse is injective on the `𝔤`-valued functions, hence onto them in finite dimension, and `π ∘ T`
undoes it. Without invertibility this fails, the compressed inverse then being `0`. -/
theorem preservesLie_piFun_comp_of_cinv {T : Module.End ℂ (ι → Mat)}
    (hK : IsUnit (ckern (piFun hG ι) T)) (h : PreservesLie G (cinv (piFun hG ι) T)) :
    PreservesLie G (piFun hG ι ∘ₗ T) := by
  have : Fintype ι := Fintype.ofFinite ι
  let F := compressL2 hG ((cinv (piFun hG ι) T).restrictScalars ℝ)
  have hF (f) : piFun hG ι (T (valL2 hG ι (F f))) = valL2 hG ι f := by
    rw [show valL2 hG ι (F f) = cinv (piFun hG ι) T (valL2 hG ι f) from
      valL2_projL2_of_mem ((preservesLie_iff_valL2 hG).1 h f), P_T_cinv (piFun_idem hG ι) hK,
      piFun_valL2]
  have hs : Function.Surjective F := LinearMap.injective_iff_surjective.1 fun f g hfg ↦ by
    rw [← projL2_valL2 (hG := hG) f, ← hF f, hfg, hF, projL2_valL2]
  refine (preservesLie_iff_valL2 hG).2 fun f k ↦ ?_
  obtain ⟨g, rfl⟩ := hs f
  rw [LinearMap.comp_apply, hF]
  exact valL2_apply_mem g k

/-- **The real compression of a compressed inverse with real values** is the inverse of the real
compression of `π ∘ T` (Core `def:landau-operators`(iv)). Only the values of the inverse need to
be real, not those of `T`, which is the case where the reality of a Green operator is known. -/
theorem compressL2_cinv_piFun_of_mem {T : Module.End ℂ (ι → Mat)}
    (hK : IsUnit (ckern (piFun hG ι) T))
    (hr : ∀ f i, cinv (piFun hG ι) T (valL2 hG ι f) i ∈ G.lie) :
    compressL2 hG ((cinv (piFun hG ι) T).restrictScalars ℝ) =
      Ring.inverse (compressL2 hG ((piFun hG ι ∘ₗ T).restrictScalars ℝ)) := by
  have hP : piFun hG ι * piFun hG ι = piFun hG ι := LinearMap.ext (piFun_idem hG ι)
  have he : cinv (piFun hG ι) (piFun hG ι ∘ₗ T) = cinv (piFun hG ι) T := by
    change cinv _ (piFun hG ι * T) = _
    rw [cinv, cinv, ckern, ckern, ← mul_assoc, hP]
  rw [← he, compressL2_cinv_piFun hG
    (preservesLie_piFun_comp_of_cinv hG hK ((preservesLie_iff_valL2 hG).2 hr))]

section RealComposites

variable [Finite κ] {T : Module.End ℂ (ι → Matrix (Fin N) (Fin N) ℂ)}
  {Q : (ι → Matrix (Fin N) (Fin N) ℂ) →ₗ[ℂ] (κ → Matrix (Fin N) (Fin N) ℂ)}
  {Qs : (κ → Matrix (Fin N) (Fin N) ℂ) →ₗ[ℂ] (ι → Matrix (Fin N) (Fin N) ℂ)}

omit [Finite κ] in
/-- **The real compression of `Q'G'²Q'^*`** (`CompressedInverse.Mop`) for `G' = cinv π T` and
maps `T`, `Q'^*` preserving `𝔤`: the same composite of the real compressions, `G'` becoming the
inverse of the compression of `T` (`compressL2_cinv_piFun`). -/
theorem compressL2_Mop_cinv_piFun (hT : PreservesLie G T) (hQs : PreservesLie G Qs) :
    compressL2 hG ((Mop (cinv (piFun hG ι) T) Q Qs).restrictScalars ℝ) =
      compressL2 hG (Q.restrictScalars ℝ) ∘ₗ Ring.inverse (compressL2 hG (T.restrictScalars ℝ)) ∘ₗ
        Ring.inverse (compressL2 hG (T.restrictScalars ℝ)) ∘ₗ
          compressL2 hG (Qs.restrictScalars ℝ) := by
  have hGp := hT.cinv_piFun hG
  have h₁ : PreservesLie G (cinv (piFun hG ι) T ∘ₗ Qs) := hGp.comp hQs
  have h₂ : PreservesLie G (cinv (piFun hG ι) T ∘ₗ cinv (piFun hG ι) T ∘ₗ Qs) := hGp.comp h₁
  rw [Mop, compressL2_restrictScalars_comp hG _ h₂, compressL2_restrictScalars_comp hG _ h₁,
    compressL2_restrictScalars_comp hG _ hQs, compressL2_cinv_piFun hG hT]

/-- **The real compression of `P = G'Q'^*(Q'G'²Q'^*)⁻¹Q'G'`** (`CompressedInverse.Xop`) for
`G' = cinv π T`, the compression `π` on both spaces and maps `T`, `Q'`, `Q'^*` preserving `𝔤`:
the same composite of the real compressions, the compressed inverses becoming inverses
(`compressL2_cinv_piFun`, `compressL2_Mop_cinv_piFun`); the real form of
`compressLieC_Xop_piFun`. -/
theorem compressL2_Xop_piFun (hT : PreservesLie G T) (hQ : PreservesLie G Q)
    (hQs : PreservesLie G Qs) :
    compressL2 hG ((Xop (piFun hG κ) (cinv (piFun hG ι) T) Q Qs).restrictScalars ℝ) =
      Ring.inverse (compressL2 hG (T.restrictScalars ℝ)) ∘ₗ
        compressL2 hG (Qs.restrictScalars ℝ) ∘ₗ
        Ring.inverse (compressL2 hG (Q.restrictScalars ℝ) ∘ₗ
          Ring.inverse (compressL2 hG (T.restrictScalars ℝ)) ∘ₗ
          Ring.inverse (compressL2 hG (T.restrictScalars ℝ)) ∘ₗ
          compressL2 hG (Qs.restrictScalars ℝ)) ∘ₗ
        compressL2 hG (Q.restrictScalars ℝ) ∘ₗ
          Ring.inverse (compressL2 hG (T.restrictScalars ℝ)) := by
  have hGp := hT.cinv_piFun hG
  have hM : PreservesLie G (Mop (cinv (piFun hG ι) T) Q Qs) := hQ.comp (hGp.comp (hGp.comp hQs))
  have h₁ : PreservesLie G (Q ∘ₗ cinv (piFun hG ι) T) := hQ.comp hGp
  have h₂ : PreservesLie G (cinv (piFun hG κ) (Mop (cinv (piFun hG ι) T) Q Qs) ∘ₗ Q ∘ₗ
      cinv (piFun hG ι) T) := (hM.cinv_piFun hG).comp h₁
  have h₃ : PreservesLie G (Qs ∘ₗ cinv (piFun hG κ) (Mop (cinv (piFun hG ι) T) Q Qs) ∘ₗ Q ∘ₗ
      cinv (piFun hG ι) T) := hQs.comp h₂
  rw [Xop, compressL2_restrictScalars_comp hG _ h₃, compressL2_restrictScalars_comp hG _ h₂,
    compressL2_restrictScalars_comp hG _ h₁, compressL2_restrictScalars_comp hG _ hGp,
    compressL2_cinv_piFun hG hM, compressL2_Mop_cinv_piFun hG hT hQs, compressL2_cinv_piFun hG hT]

/-- **The real compression of `R = π - P`** (`CompressedInverse.Rop`) for `G' = cinv π T`, the
compression `π` on both spaces and maps `T`, `Q'`, `Q'^*` preserving `𝔤`
(`compressL2_Xop_piFun`); the real form of `compressLieC_Rop_piFun`. -/
theorem compressL2_Rop_piFun (hT : PreservesLie G T) (hQ : PreservesLie G Q)
    (hQs : PreservesLie G Qs) :
    compressL2 hG ((Rop (piFun hG ι) (piFun hG κ) (cinv (piFun hG ι) T) Q Qs).restrictScalars ℝ) =
      LinearMap.id - Ring.inverse (compressL2 hG (T.restrictScalars ℝ)) ∘ₗ
        compressL2 hG (Qs.restrictScalars ℝ) ∘ₗ
        Ring.inverse (compressL2 hG (Q.restrictScalars ℝ) ∘ₗ
          Ring.inverse (compressL2 hG (T.restrictScalars ℝ)) ∘ₗ
          Ring.inverse (compressL2 hG (T.restrictScalars ℝ)) ∘ₗ
          compressL2 hG (Qs.restrictScalars ℝ)) ∘ₗ
        compressL2 hG (Q.restrictScalars ℝ) ∘ₗ
          Ring.inverse (compressL2 hG (T.restrictScalars ℝ)) := by
  rw [Rop, show (piFun hG ι - Xop (piFun hG κ) (cinv (piFun hG ι) T) Q Qs).restrictScalars ℝ =
      (piFun hG ι).restrictScalars ℝ -
        (Xop (piFun hG κ) (cinv (piFun hG ι) T) Q Qs).restrictScalars ℝ from rfl,
    compressL2_sub, compressL2_piFun,
    compressL2_Xop_piFun hG hT hQ hQs]

end RealComposites

end GaugeGroup.LieSpace

/-! ### The compressions of the forms on the torus

On the torus (the Dirichlet domain `Ω_D = 𝕋`) upstream's compressions of the `0`- and `1`-forms
(`SequenceOperators.piF0`, `SequenceOperators.piF1`) are `π` value by value, the latter read
through the currying `Form1 N n = Fin 4 → Site n → Mat`. -/

namespace SequenceOperators

variable {G : GaugeGroup N} (hG : G.LieInput) {n : ℕ} [NeZero n]

/-- **On the torus the compression of the `0`-forms is `π`.** -/
theorem piF0_univ_eq_piFun : piF0 hG (Set.univ : Set (Site n)) = piFun hG (Site n) := by
  ext l x
  simp [piF0, piFun]

omit [NeZero n] in
/-- **On the torus the compression of the `1`-forms is `π`**, read through the currying of the
`1`-forms. -/
theorem piF1_univ_eq_conj :
    piF1 hG (Set.univ : Set (Site n)) =
      (LinearEquiv.curry ℂ (Matrix (Fin N) (Fin N) ℂ) (Fin 4) (Site n)).conj
        (piFun hG (Fin 4 × Site n)) := by
  refine LinearMap.ext fun A ↦ funext fun μ ↦ funext fun x ↦ ?_
  simp [piF1, piFun, bondsOf, LinearEquiv.conj_apply]

omit [NeZero n] in
/-- **On the torus the compressed inverse of the `1`-forms is that of `π`**, read through the
currying of the `1`-forms (`CompressedInverse.cinv_conj`): with
`GaugeGroup.LieSpace.compressLieC_cinv_piFun`, it is the inverse of the compression of `T` to the
`𝔤^c`-valued functions on the bonds. -/
theorem cinv_piF1_univ (T : Module.End ℂ (Form1 N n)) :
    cinv (piF1 hG (Set.univ : Set (Site n))) T =
      (LinearEquiv.curry ℂ (Matrix (Fin N) (Fin N) ℂ) (Fin 4) (Site n)).conj
        (cinv (piFun hG (Fin 4 × Site n))
          ((LinearEquiv.curry ℂ (Matrix (Fin N) (Fin N) ℂ) (Fin 4) (Site n)).symm.conj T)) := by
  rw [piF1_univ_eq_conj, ← cinv_conj]
  congr 1

end SequenceOperators

/-- **The projection to the `𝔤`-valued `1`-forms does not see the compression on the torus**
(`GaugeGroup.LieSpace.proj_piProj`). -/
theorem GaugeGroup.LieSpace.projForm1L2_piF1_univ [NeZero N] {G : GaugeGroup N}
    (hG : G.LieInput) {n : ℕ} (A : Form1 N n) :
    projForm1L2 hG n (piF1 hG Set.univ A) = projForm1L2 hG n A := by
  rw [piF1_univ_eq_conj]
  exact WithLp.ofLp_injective 2 <| funext fun c ↦ proj_piProj (A c.1 c.2)

/-- **The real compression of an operator composed with the compression on the torus** is that of
the operator, read through the currying (`GaugeGroup.LieSpace.projForm1L2_piF1_univ`). -/
theorem GaugeGroup.LieSpace.compressForm1L2_piF1_univ_comp [NeZero N] {G : GaugeGroup N}
    (hG : G.LieInput) {n : ℕ} (T : Module.End ℂ (Form1 N n)) :
    compressForm1L2 hG ((piF1 hG Set.univ ∘ₗ T).restrictScalars ℝ) =
      compressL2 hG (((LinearEquiv.curry ℂ (Matrix (Fin N) (Fin N) ℂ) (Fin 4)
        (Site n)).symm.conj T).restrictScalars ℝ) :=
  LinearMap.ext fun f ↦ projForm1L2_piF1_univ hG (T (valForm1L2 hG n f))

/-- **The real compression of a compressed inverse of the `1`-forms on the torus** is the inverse of
the real compression, if its values on the real forms are real (Core `def:landau-operators`(iv)):
`GaugeGroup.LieSpace.compressL2_cinv_piFun_of_mem` read through the currying. -/
theorem GaugeGroup.LieSpace.compressForm1L2_cinv_piF1 {G : GaugeGroup N} (hG : G.LieInput)
    {n : ℕ} [NeZero n] {T : Module.End ℂ (Form1 N n)} (hK : IsUnit (ckern (piF1 hG Set.univ) T))
    (hr : ∀ (f : L2 hG (Fin 4 × Site n)) μ x,
      cinv (piF1 hG Set.univ) T (valForm1L2 hG n f) μ x ∈ G.lie) :
    compressForm1L2 hG ((cinv (piF1 hG Set.univ) T).restrictScalars ℝ) =
      Ring.inverse (compressForm1L2 hG ((piF1 hG Set.univ ∘ₗ T).restrictScalars ℝ)) := by
  let e := LinearEquiv.curry ℂ (Matrix (Fin N) (Fin N) ℂ) (Fin 4) (Site n)
  have hk : ckern (piFun hG (Fin 4 × Site n)) (e.symm.conj T) =
      e.symm.conjRingEquiv (ckern (piF1 hG Set.univ) T) := by
    rw [piF1_univ_eq_conj]
    simp only [ckern, map_add, map_sub, map_mul, map_one]
    rfl
  rw [cinv_piF1_univ] at hr ⊢
  rw [piF1_univ_eq_conj]
  exact compressL2_cinv_piFun_of_mem hG (T := e.symm.conj T)
    (hk ▸ hK.map e.symm.conjRingEquiv) fun f i ↦ hr f i.1 i.2

end CoreLean
