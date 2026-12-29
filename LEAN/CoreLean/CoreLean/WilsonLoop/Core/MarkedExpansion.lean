module

public import CoreLean.WilsonLoop.Core.ActivityProduct
public import CoreLean.WilsonLoop.Core.VacuumBound
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Normed.Module.PiTensorProduct.FiniteDimensional
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Normed.Module.PiTensorProduct.PartitionSplitting

/-!
# The expectation of marked factors — `lem:marked-expansion`

The Core's `lem:marked-expansion` (`Continuum Limit Drafts/BALABAN_CORE.tex`): in the setting of
`lem:fluctuation-identity`, if the activities `𝖧_∅(Z)` of the data without marked factors on the
polymers `Z` which meet `Λ` satisfy `eq:vacuum-activity-bound`,
`|𝖧_∅(Z)| ≤ e^{-5κ} e^{-κ d(Z)}` with `κ ≥ κ_vac`, then the series `Ψ(M)`, `Ψ_≥(T)` of the
clusters of these polymers converge absolutely, the integral `𝖨_∅` without marked factors does not
vanish, and
`𝖨 / 𝖨_∅ = Σ_𝔐 Q(𝔐) ⊗_{M ∈ 𝔐} e^{-Ψ(M)} 𝖧_{𝔊(M)}(M)` (`eq:marked-expansion`),
the sum over the families `𝔐` of pairwise compatible marked polymers whose sets `𝔊(M)` form a
partition of the marks.

The proof is the Core's.  The polymer representation `𝖨 = Σ_𝔐 Ξ(𝔐) ⊗_{M ∈ 𝔐} 𝖧_{𝔊(M)}(M)`
and `𝖨_∅ = Ξ(∅)` (`IsFluctuationIdentitySetting.integral_eq_sum_xim_smul_glueAlong`,
`IsFluctuationIdentitySetting.vacuumIntegral_eq_xim_empty`) are combined with the ratio
`Ξ(𝔐) / Ξ(∅) = Q(𝔐) Π_M e^{-Ψ(M)}`, which upstream proves for the grid of cubes with its linear
size `CoreLean.size` (`CoreLean.PolymerGrid.marked_ratio`, `CoreLean.PolymerGrid.marked_expansion`,
from `lem:fluctuation-kp`); on the polymers, which are connected, that size is the linear size
`CubeGrid.linSize` of the Core (`CubeGrid.linSize_eq_size`).

## Main statements

All in the setting of `lem:fluctuation-identity` (`IsFluctuationIdentitySetting`):

* `IsFluctuationIdentitySetting.vacuumIntegral_ne_zero`: `𝖨_∅ ≠ 0`.
* `IsFluctuationIdentitySetting.inv_vacuumIntegral_smul_integral_eq_sum_glueAlong`:
  **`eq:marked-expansion`**, with the tensor product `⊗_{M ∈ 𝔐}` the map `J` of the partition
  `(𝔊(M))_{M ∈ 𝔐}` of a splitting of the product of the marked factors over the partitions of the
  marks (`ContinuousMultilinearMap.PartitionSplitting`), with or without marks;
  `IsFluctuationIdentitySetting.inv_vacuumIntegral_smul_integral_eq_sum_piTensorProduct`: the
  same with the tensor products `⨂_{G ∈ 𝔊(M)} E G` of the marked factors, the Core's form, for
  every product `m` of the marked factors.
* `IsFluctuationIdentitySetting.inv_vacuumIntegral_smul_integral_eq_sum`: the same with
  `𝖧(⋃ 𝔐)`, the activity of the data with all marks, in the place of `⊗_{M ∈ 𝔐} 𝖧_{𝔊(M)}(M)`;
  `IsFluctuationIdentitySetting.inv_vacuumIntegral_smul_integral_of_isEmpty`: without marks,
  `𝖨 / 𝖨_∅ = m()`.
* `IsFluctuationIdentitySetting.inv_vacuumIntegral_smul_integral_eq_sum_prod`: the same with the
  product `Π_{M ∈ 𝔐} 𝖧_{𝔊(M)}(M)` of a commutative algebra, for marked factors with values in it,
  with or without marks.

The vacuum bound (`CubeGrid.IsVacuumBounded`), the absolute convergence of `Ψ(M)` and `Ψ_≥(T)`
over the individual clusters, their bounds `c #(M)` and the ratio `Ξ(𝔐) / Ξ(∅)` are in
`Core/VacuumBound.lean`.

## Implementation notes

* **The tensor product over the marked polymers.**  The Core writes the term of `𝔐` as
  `Q(𝔐) ⊗_{M ∈ 𝔐} e^{-Ψ(M)} 𝖧_{𝔊(M)}(M)`.  Since `𝔐` runs over a sum, the identification of the
  tensor products is a splitting of the product `m` of the marked factors over all partitions of
  the marks (`ContinuousMultilinearMap.PartitionSplitting`), and `⊗_{M ∈ 𝔐}` is its map `J` of the
  partition `(𝔊(M))_{M ∈ 𝔐}` (`ContinuousMultilinearMap.PartitionSplitting.glueAlong`):
  `inv_vacuumIntegral_smul_integral_eq_sum_glueAlong`, with the factors `e^{-Ψ(M)}` inside `J` as
  in the Core.  `inv_vacuumIntegral_smul_integral_eq_sum` carries `𝖧(⋃ 𝔐)`, the activity of the
  data with all marks, in the place of `⊗_{M ∈ 𝔐} 𝖧_{𝔊(M)}(M)`, to which it is equal by
  `lem:fluctuation-identity`(iii) (`IsActivityTermConstants.activity_sup_eq_glueAlong`).
* **The rate of the vacuum bound** is a number `κ' ≥ κ_vac` independent of the constant `κ` of
  the data; the Core's reading `κ' = κ` is a special case.
* **The clusters.**  `Ψ(M)`, `Ψ_≥(T)` and `Q(𝔐)` are upstream's `CoreLean.PolymerGrid.Psi`,
  `CoreLean.PolymerGrid.PsiGe` and `CoreLean.PolymerGrid.Qm`: series over the number `k + 1` of
  the polymers of a cluster `𝒞 = (Z_1, …, Z_{k+1})` of the finite sums of
  `φ^T(𝒞) = (1/(k+1)!) ρ^T(𝒞) Π_j H(Z_j)` over the clusters with the property; the absolute
  convergence of the Core, over the individual clusters, is
  `CubeGrid.IsVacuumBounded.summable_norm_phiT`.
* **Marks.**  `inv_vacuumIntegral_smul_integral_eq_sum` takes `[Nonempty 𝔊]`, as the statements
  of `Core/MarkedPolymerSum.lean` with `𝖧(⋃ 𝔐)`: without marks `𝖧(⋃ ∅) = 0`, while `𝖨 / 𝖨_∅` is
  the constant product of the marked factors.  The tensor and product forms hold with or without
  marks: without marks the empty tensor product is `J_∅() = m()`.

## References

* Core, `lem:marked-expansion` and its proof, `eq:marked-expansion`, `lem:fluctuation-kp`,
  `eq:vacuum-activity-bound`, `lem:fluctuation-identity`(iv); [WL]
  (`Continuum Limit Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex`), `prop:marked-polymers`
  (`|Ψ(M)| ≤ c #(M)`).
-/

@[expose] public section

open Finset

noncomputable section

namespace CoreLean.WilsonLoop

open _root_.CoreLean.PolymerGrid

/-! ### `eq:marked-expansion` -/

namespace IsFluctuationIdentitySetting

variable {F W : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F] [NormedAddCommGroup W] [NormedSpace ℂ W]
  {c : FibrePairing F W} {γf CB cA CA : ℝ}
  {T ι 𝔊 P : Type} {E : 𝔊 → Type} [Fintype T] [DecidableEq T] [Fintype ι] [Fintype 𝔊]
  [NormedAddCommGroup P] [NormedSpace ℂ P] [∀ G, NormedAddCommGroup (E G)]
  [∀ G, NormedSpace ℂ (E G)] [∀ G, FiniteDimensional ℂ (E G)] [∀ G, MeasurableSpace (E G)]
  [∀ G, BorelSpace (E G)] {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℂ E'] [CompleteSpace E']
  {n : ℕ} [NeZero n] {g G : CubeGrid n} {K : FluctuationGeometry T ι 𝔊 g.Idx}
  {D : FluctuationData T F P ι 𝔊 E} {m : ContinuousMultilinearMap ℂ E E'} {ν : Seminorm ℝ F}
  {𝓛 : Set P} {κ E₀ εV t κ₁ δI M Xsup κv : ℝ}
  {O : P → Finset g.Idx → (G.Idx → ℂ) → ConditioningOperators T W} {l : P}
  {Γ : QuadraticForm ℝ (T → F)} {Tr : PiLp 2 (fun _ : T ↦ F) →L[ℝ] (T → F)} {Λ : Finset G.Idx}

omit [CompleteSpace E'] in
/-- **`𝖨_∅ ≠ 0`** (Core, `lem:marked-expansion`): in the setting of `lem:fluctuation-identity`
(`IsFluctuationIdentitySetting`), if the activities `𝖧_∅` of the data without marks on the polymers
which meet `Λ` satisfy `eq:vacuum-activity-bound` with a rate `κ' ≥ κ_vac`, the fluctuation
integral `𝖨_∅` of the data without marked factors does not vanish. -/
theorem vacuumIntegral_ne_zero
    (h : IsFluctuationIdentitySetting c γf CB cA CA K D m ν 𝓛 κ E₀ εV t κ₁ δI M Xsup O Γ Tr l Λ)
    (hκv : kappaVac ≤ κv)
    (hH : G.IsVacuumBounded κv
      fun Z : Cubes.polymersMeeting Λ ↦ D.vacuumActivity g G K c O l 0 Z) :
    D.vacuumIntegral Γ l ≠ 0 := by
  rw [h.vacuumIntegral_eq_xim_empty]
  exact hH.xim_empty_ne_zero (fun _ ↦ Cubes.isConn_of_mem_polymersMeeting) hκv

open scoped Classical in
/-- **`eq:marked-expansion`** (Core, `lem:marked-expansion`): in the setting of
`lem:fluctuation-identity`, for data with marked factors, if the activities `𝖧_∅` of the data
without marks on the polymers which meet `Λ` satisfy `eq:vacuum-activity-bound` with a rate
`κ' ≥ κ_vac`, then
`𝖨 / 𝖨_∅ = Σ_𝔐 Q(𝔐) Π_{M ∈ 𝔐} e^{-Ψ(M)} 𝖧(⋃ 𝔐)`,
the sum over the families `𝔐` of pairwise compatible marked polymers whose sets `𝔊(M)` form a
partition of the marks (`Cubes.IsMarkedFamily`), with `Ψ(M)` and `Q(𝔐)` formed from the clusters
of the polymers which meet `Λ` with the activities `𝖧_∅` (`CoreLean.PolymerGrid.Psi`,
`CoreLean.PolymerGrid.Qm`).  `𝖨_∅ ≠ 0` is `vacuumIntegral_ne_zero`, and the absolute convergence
of the series `Ψ(M)`, `Ψ_≥(T)` over the individual clusters is
`CubeGrid.IsVacuumBounded.summable_norm_phiT` (with `tsum_clTerm_eq_tsum_phiT`).  The proof
divides `integral_eq_sum_xim_smul` by `vacuumIntegral_eq_xim_empty` and applies
`CubeGrid.IsVacuumBounded.inv_xim_empty_smul_sum`.

The term of `𝔐` carries `𝖧(⋃ 𝔐)`, the activity of the union of the members of `𝔐` for the data
with all marks, in the place of the Core's `⊗_{M ∈ 𝔐} 𝖧_{𝔊(M)}(M)`, to which it is equal by
`lem:fluctuation-identity`(iii) (`IsActivityTermConstants.activity_sup_eq_glueAlong`); the form
with the tensor product is `inv_vacuumIntegral_smul_integral_eq_sum_glueAlong`.  The marks are
nonempty, as in `integral_eq_sum_markedPairs`: without them `𝖧(⋃ ∅) = 0`. -/
theorem inv_vacuumIntegral_smul_integral_eq_sum [Nonempty 𝔊]
    (h : IsFluctuationIdentitySetting c γf CB cA CA K D m ν 𝓛 κ E₀ εV t κ₁ δI M Xsup O Γ Tr l Λ)
    (hκv : kappaVac ≤ κv)
    (hH : G.IsVacuumBounded κv
      fun Z : Cubes.polymersMeeting Λ ↦ D.vacuumActivity g G K c O l 0 Z) :
    (D.vacuumIntegral Γ l)⁻¹ • D.integral m Γ l =
      ∑ 𝔐 with Cubes.IsMarkedFamily (K.markedCover g G) 𝔐,
        (Qm (Cubes.polymersMeeting Λ) (fun Z ↦ D.vacuumActivity g G K c O l 0 Z) 𝔐 *
            ∏ M ∈ 𝔐, Complex.exp (-Psi (Cubes.polymersMeeting Λ)
              (fun Z ↦ D.vacuumActivity g G K c O l 0 Z) M)) •
          activity g G (D.paramTerm K m c O l 0) (𝔐.sup id) := by
  rw [h.vacuumIntegral_eq_xim_empty, h.integral_eq_sum_xim_smul]
  exact hH.inv_xim_empty_smul_sum (fun _ ↦ Cubes.isConn_of_mem_polymersMeeting) hκv _ _

/-- **`𝖨 / 𝖨_∅ = m()` without marks** (Core, `lem:marked-expansion` for `𝔊 = ∅`, where the only
family is `𝔐 = ∅`, with `Q(∅) = 1` and the empty tensor product `1`): in the setting of
`lem:fluctuation-identity` with the hypotheses of `vacuumIntegral_ne_zero`, for data without marks
and any product `m` of the empty family of marked factors, `𝖨_∅⁻¹ 𝖨` is the constant `m()`
(`FluctuationData.integral_eq_vacuumIntegral_smul`). -/
theorem inv_vacuumIntegral_smul_integral_of_isEmpty [IsEmpty 𝔊]
    (h : IsFluctuationIdentitySetting c γf CB cA CA K D m ν 𝓛 κ E₀ εV t κ₁ δI M Xsup O Γ Tr l Λ)
    (hκv : kappaVac ≤ κv)
    (hH : G.IsVacuumBounded κv
      fun Z : Cubes.polymersMeeting Λ ↦ D.vacuumActivity g G K c O l 0 Z) :
    (D.vacuumIntegral Γ l)⁻¹ • D.integral m Γ l = m isEmptyElim := by
  rw [D.integral_eq_vacuumIntegral_smul, smul_smul,
    inv_mul_cancel₀ (h.vacuumIntegral_ne_zero hκv hH), one_smul]

open scoped Classical in
/-- **`eq:marked-expansion`** (Core, `lem:marked-expansion`): in the setting of
`lem:fluctuation-identity`, if the activities `𝖧_∅` of the data without marks on the polymers which
meet `Λ` satisfy `eq:vacuum-activity-bound` with a rate `κ' ≥ κ_vac`, then for a splitting `s` of
the product `m` of the marked factors over the partitions of the marks
(`ContinuousMultilinearMap.PartitionSplitting`)
`𝖨 / 𝖨_∅ = Σ_𝔐 Q(𝔐) ⊗_{M ∈ 𝔐} e^{-Ψ(M)} 𝖧_{𝔊(M)}(M)`,
the sum over the families `𝔐` of pairwise compatible marked polymers whose sets `𝔊(M)` form a
partition of the marks (`Cubes.IsMarkedFamily`), with `Ψ(M)` and `Q(𝔐)` formed from the clusters
of the polymers which meet `Λ` with the activities `𝖧_∅` (`CoreLean.PolymerGrid.Psi`,
`CoreLean.PolymerGrid.Qm`).  The tensor product `⊗_{M ∈ 𝔐}` is the map `J` of the partition
`(𝔊(M))_{M ∈ 𝔐}` of the marks (`ContinuousMultilinearMap.PartitionSplitting.glueAlong`), and
`𝖧_{𝔊(M)}` the activity of the data with the marked factors of `𝔊(M)` and their product
`f_{𝔊(M)}`.  With or without marks: without marks the only family is `𝔐 = ∅`, with `Q(∅) = 1` and
the empty tensor product `J_∅() = m()`.  `𝖨_∅ ≠ 0` is `vacuumIntegral_ne_zero`, and the absolute
convergence of the series `Ψ(M)`, `Ψ_≥(T)` over the individual clusters is
`CubeGrid.IsVacuumBounded.summable_norm_phiT`.  The proof is the Core's: it divides
`integral_eq_sum_xim_smul_glueAlong` by `vacuumIntegral_eq_xim_empty` and applies
`CubeGrid.IsVacuumBounded.inv_xim_empty_smul_sum`. -/
theorem inv_vacuumIntegral_smul_integral_eq_sum_glueAlong [DecidableEq 𝔊]
    (h : IsFluctuationIdentitySetting c γf CB cA CA K D m ν 𝓛 κ E₀ εV t κ₁ δI M Xsup O Γ Tr l Λ)
    (hκv : kappaVac ≤ κv)
    (hH : G.IsVacuumBounded κv
      fun Z : Cubes.polymersMeeting Λ ↦ D.vacuumActivity g G K c O l 0 Z)
    {V : Finset 𝔊 → Type} [∀ S, NormedAddCommGroup (V S)] [∀ S, NormedSpace ℂ (V S)]
    [∀ S, CompleteSpace (V S)] (s : m.PartitionSplitting V) :
    (D.vacuumIntegral Γ l)⁻¹ • D.integral m Γ l =
      ∑ 𝔐 with Cubes.IsMarkedFamily (K.markedCover g G) 𝔐,
        Qm (Cubes.polymersMeeting Λ) (fun Z ↦ D.vacuumActivity g G K c O l 0 Z) 𝔐 •
          s.glueAlong (Cubes.marksIn (K.markedCover g G)) 𝔐 fun M ↦
            Complex.exp (-Psi (Cubes.polymersMeeting Λ)
                (fun Z ↦ D.vacuumActivity g G K c O l 0 Z) M) •
              activity g G (D.restrictParamTerm K (Cubes.marksIn (K.markedCover g G) M)
                (s.blockProd (Cubes.marksIn (K.markedCover g G) M)) c O l 0) M := by
  rw [h.vacuumIntegral_eq_xim_empty, h.integral_eq_sum_xim_smul_glueAlong s,
    hH.inv_xim_empty_smul_sum (fun _ ↦ Cubes.isConn_of_mem_polymersMeeting) hκv]
  refine sum_congr rfl fun 𝔐 _ ↦ ?_
  rw [ContinuousMultilinearMap.map_smul_univ, mul_smul, ← prod_coe_sort 𝔐]

open scoped Classical in
/-- **`eq:marked-expansion` with the tensor products of the marked factors** (Core,
`lem:marked-expansion`, with the tensor product of `lem:fluctuation-identity`(iii)):
`inv_vacuumIntegral_smul_integral_eq_sum_glueAlong` for the splitting of the product `m` of the
marked factors through the tensor products of the parts
(`ContinuousMultilinearMap.PartitionSplitting.ofPiTensorProduct`), which exists for every `m`;
the spaces `⨂_{G ∈ 𝔊(M)} E G` are normed and complete since the spaces of the marked factors are
finite-dimensional.  The activity `𝖧_{𝔊(M)}(M)` is that of the data with the marked factors of
`𝔊(M)` and their tensor product `tprodL : Π_{G ∈ 𝔊(M)} E G → ⨂_{G ∈ 𝔊(M)} E G`, and
`⊗_{M ∈ 𝔐}` is the continuous linear map `liftIsometry m : ⨂_G E G → E'` (of norm `‖m‖`) after
the isometry `⨂_{M ∈ 𝔐} ⨂_{G ∈ 𝔊(M)} E G ≅ ⨂_G E G` of the projective norms.  The Core's case is
`m = tprodL`, where `⊗_{M ∈ 𝔐}` is that isometry
(`ContinuousMultilinearMap.PartitionSplitting.ofPiTensorProduct_tprodL_glue`). -/
theorem inv_vacuumIntegral_smul_integral_eq_sum_piTensorProduct [DecidableEq 𝔊]
    (h : IsFluctuationIdentitySetting c γf CB cA CA K D m ν 𝓛 κ E₀ εV t κ₁ δI M Xsup O Γ Tr l Λ)
    (hκv : kappaVac ≤ κv)
    (hH : G.IsVacuumBounded κv
      fun Z : Cubes.polymersMeeting Λ ↦ D.vacuumActivity g G K c O l 0 Z) :
    (D.vacuumIntegral Γ l)⁻¹ • D.integral m Γ l =
      ∑ 𝔐 with Cubes.IsMarkedFamily (K.markedCover g G) 𝔐,
        Qm (Cubes.polymersMeeting Λ) (fun Z ↦ D.vacuumActivity g G K c O l 0 Z) 𝔐 •
          (ContinuousMultilinearMap.PartitionSplitting.ofPiTensorProduct m).glueAlong
            (Cubes.marksIn (K.markedCover g G)) 𝔐 fun M ↦
            Complex.exp (-Psi (Cubes.polymersMeeting Λ)
                (fun Z ↦ D.vacuumActivity g G K c O l 0 Z) M) •
              activity g G (D.restrictParamTerm K (Cubes.marksIn (K.markedCover g G) M)
                (PiTensorProduct.tprodL ℂ) c O l 0) M :=
  h.inv_vacuumIntegral_smul_integral_eq_sum_glueAlong hκv hH
    (ContinuousMultilinearMap.PartitionSplitting.ofPiTensorProduct m)

end IsFluctuationIdentitySetting

/-! ### `eq:marked-expansion` with the product over the marked polymers -/

namespace IsFluctuationIdentitySetting

variable {F W : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F] [NormedAddCommGroup W] [NormedSpace ℂ W]
  {c : FibrePairing F W} {γf CB cA CA : ℝ}
  {T ι 𝔊 P 𝔸 : Type} [Fintype T] [DecidableEq T] [Fintype ι] [Fintype 𝔊] [NormedAddCommGroup P]
  [NormedSpace ℂ P] [NormedCommRing 𝔸] [NormedAlgebra ℂ 𝔸] [CompleteSpace 𝔸]
  [FiniteDimensional ℂ 𝔸] [MeasurableSpace 𝔸] [BorelSpace 𝔸] {n : ℕ} [NeZero n]
  {g G : CubeGrid n} {K : FluctuationGeometry T ι 𝔊 g.Idx}
  {D : FluctuationData T F P ι 𝔊 fun _ ↦ 𝔸} {ν : Seminorm ℝ F} {𝓛 : Set P}
  {κ E₀ εV t κ₁ δI M Xsup κv : ℝ}
  {O : P → Finset g.Idx → (G.Idx → ℂ) → ConditioningOperators T W} {l : P}
  {Γ : QuadraticForm ℝ (T → F)} {Tr : PiLp 2 (fun _ : T ↦ F) →L[ℝ] (T → F)} {Λ : Finset G.Idx}

open scoped Classical in
/-- **`eq:marked-expansion` with the Core's product over the marked polymers** (Core,
`lem:marked-expansion`): for marked factors with values in a finite-dimensional complete normed
commutative `ℂ`-algebra `𝔸` and their product `m = Π_G`, under the hypotheses of
`inv_vacuumIntegral_smul_integral_eq_sum`,
`𝖨 / 𝖨_∅ = Σ_𝔐 (Q(𝔐) Π_{M ∈ 𝔐} e^{-Ψ(M)}) • Π_{M ∈ 𝔐} 𝖧_{𝔊(M)}(M)`, the Core's
`Σ_𝔐 Q(𝔐) ⊗_{M ∈ 𝔐} e^{-Ψ(M)} 𝖧_{𝔊(M)}(M)` with the tensor product the product of `𝔸`
(`integral_eq_sum_xim_smul_prod`, the case `ContinuousMultilinearMap.PartitionSplitting.mkPiAlgebra`
of `integral_eq_sum_xim_smul_glueAlong`).  With or without marks: without marks `𝔐 = ∅` is the
only family, with `Q(∅) = 1` and the empty product `1`. -/
theorem inv_vacuumIntegral_smul_integral_eq_sum_prod
    (h : IsFluctuationIdentitySetting c γf CB cA CA K D
      (ContinuousMultilinearMap.mkPiAlgebra ℂ 𝔊 𝔸) ν 𝓛 κ E₀ εV t κ₁ δI M Xsup O Γ Tr l Λ)
    (hκv : kappaVac ≤ κv)
    (hH : G.IsVacuumBounded κv
      fun Z : Cubes.polymersMeeting Λ ↦ D.vacuumActivity g G K c O l 0 Z) :
    (D.vacuumIntegral Γ l)⁻¹ • D.integral (ContinuousMultilinearMap.mkPiAlgebra ℂ 𝔊 𝔸) Γ l =
      ∑ 𝔐 with Cubes.IsMarkedFamily (K.markedCover g G) 𝔐,
        (Qm (Cubes.polymersMeeting Λ) (fun Z ↦ D.vacuumActivity g G K c O l 0 Z) 𝔐 *
            ∏ M ∈ 𝔐, Complex.exp (-Psi (Cubes.polymersMeeting Λ)
              (fun Z ↦ D.vacuumActivity g G K c O l 0 Z) M)) •
          ∏ M ∈ 𝔐, activity g G
            (D.restrictParamTerm K (Cubes.marksIn (K.markedCover g G) M)
              (ContinuousMultilinearMap.mkPiAlgebra ℂ (Cubes.marksIn (K.markedCover g G) M) 𝔸)
              c O l 0) M := by
  rw [h.vacuumIntegral_eq_xim_empty, h.integral_eq_sum_xim_smul_prod]
  exact hH.inv_xim_empty_smul_sum (fun _ ↦ Cubes.isConn_of_mem_polymersMeeting) hκv _ _

end IsFluctuationIdentitySetting

end CoreLean.WilsonLoop
