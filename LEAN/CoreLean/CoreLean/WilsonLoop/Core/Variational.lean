module

public import CoreLean.WilsonLoop.Core.FieldAverageDomain
public import CoreLean.WilsonLoop.Core.RegularFields

/-!
# The variational problem on a support: data, constraint sets, minimal fields

This file sets up the variational problem of the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`)
on a support: the data, the fields with given averages, the constraint set, and the minimal
fields; the critical fields are in `Core/CriticalFields.lean`.  That a minimiser exists when the
constraint set is nonempty and lies in the domain on which the averages are continuous is
`Core/MinimiserExistence.lean`.

## The definitions of the Core

* `def:regular-fields`(ii): *data* on the determining set are a gauge field `V` on the
  bonds of the layers; `𝔙(V)` is the set of the gauge fields `U` on `T^{(0)}` with
  `M^j(U)(c) = V(c)` for the bonds `c` of `Γ_j`, `j ∈ [k]₀`.
* `def:regular-data`: for a bond `c` of a plaquette of the data of `Γ_j` with no end
  in `Ω_j`, `V(c) := M(V)(c)`; the data is regular with the constant `ε₁` if
  `|V(∂p') - 1| ≤ ε₁` for every plaquette `p'` of the data.
* `def:minimal`: for `U ∈ 𝔘(ε₀) ∩ 𝔙(V)`, `U` is *critical* if
  `⟨δA, J(U)⟩ = 0` for every `1`-form `δA` with values in `𝔤` and `Q δA = 0`, with the operator
  `Q = Q(U)` of `def:operators`; it is *minimal* in `𝔘(ε₀) ∩ 𝔙(V)` if `A(U) ≤ A(U')` for every
  `U'` in this set.
* `def:support`(ii), (iii): on a support `W` the data and `𝔙_W(V)` are formed with
  the bonds of the layers with both ends in `W`, the action is `A_W`, and the forms `δA` live on
  the bonds of `W`.
* `thm:minimiser`(i) (and the paragraph "Minimality" of its proof): for regular data with
  `ε₁ ≤ a^v_1` there is a `U ∈ 𝔘(B₃ε₁) ∩ 𝔙(V)` which is minimal in `𝔘(a^v_0) ∩ 𝔙(V)`;
  `thm:support` states it on a support.

## The model

* The lattice `T^{(j)}` has `Scales.cellNum j` points per side, and the data are a family
  `V : CoreLean.WilsonLoop.Data G S` of gauge fields on all of `T^{(j)}`, `j ≥ 0`; only their
  values on the bonds of the layers (and, for the regularity, on the bonds of `𝖡¹_c`) enter.
* The field on `W` is continued off `W` by the datum `V₀` of the layer `Γ₀`
  (`CoreLean.WilsonLoop.Data.background`).  For a support every bond off `W` is a bond of `Γ₀`
  (`def:support`, the proof of `lem:support`), on which a field of `𝔙(V)` equals `V₀`; so the
  continued field is the field on the torus which `lem:support` associates with the field on `W`,
  and `M^j` of the continued field is `M^j` of the Core.
* The averages of order `j` are `CoreLean.WilsonLoop.fieldAverage` (`Core/FieldAverageDomain.lean`).
* The critical fields (`def:minimal`(i)) need the operator `Q(U)` of `def:operators`, which is
  upstream's `Qseq`; they are `CoreLean.WilsonLoop.IsCritical` in `Core/CriticalFields.lean`,
  after the bridge to upstream's supported problem.

## Main definitions

* `CoreLean.WilsonLoop.Data`, `CoreLean.WilsonLoop.Data.background` (continuous in the data,
  `CoreLean.WilsonLoop.Data.continuous_background`); the data form a Borel space
  (`CoreLean.WilsonLoop.Data.instBorelSpace`).
* `CoreLean.WilsonLoop.Data.piecewise`: the data equal to `W` on a family of sets of bonds and to
  `W'` elsewhere, a Borel function of `(W, W')` (`Measurable.data_piecewise`).
* `CoreLean.WilsonLoop.Data.averages`: the data `i ↦ M^i(V)` of the averages of all orders of a
  gauge field of the fine lattice, a Borel function of the field (`Data.measurable_averages`).
* `CoreLean.WilsonLoop.dataPlaqField`, `CoreLean.WilsonLoop.IsRegularData`: the data with the
  averages on the outer bonds of the plaquettes, and regular data on `W` (`def:regular-data`);
  `dataPlaqField` is `V_j` on the bonds with an end in `Ω_j` (`dataPlaqField_apply_of_mem`) and
  the average `M(V_{j-1})` on the others (`dataPlaqField_succ_apply_of_not_mem`); the trivial
  data are regular with the constant `0` (`isRegularData_one`).
* `CoreLean.WilsonLoop.fieldsWithData`: `𝔙_W(V)`.
* `CoreLean.WilsonLoop.constraintSet`: `𝔘_W(α) ∩ 𝔙_W(V)`.
* `CoreLean.WilsonLoop.IsMinimal`: `def:minimal`(ii) on `W`.
* `CoreLean.WilsonLoop.MinimiserExists`: the statement of `thm:minimiser`(i) on `W`, as a `Prop`.

## Main statements

* `CoreLean.WilsonLoop.IsRegularData.eventually_nhds`: data near data regular with a constant
  `ε₀` are regular with every constant `ε > ε₀`, where the data on the plaquettes are continuous
  (`continuousAt_dataPlaqField_succ`; on the layers with `Ω_j = 𝕋`,
  `continuous_dataPlaqField_of_Ω_eq_univ`).
* `CoreLean.WilsonLoop.isMinimal_one`: the trivial field is minimal for the trivial data.

## Implementation notes

The definitions of this file are the problem on the torus-level data of `CoreLean.WilsonLoop`.
Upstream states the same problem on its retained layer: `CoreLean.RetainedVariational.DataFibre`,
`RegularData`, `MinimalField` and `CriticalField` (`RetainedVariationalProblem.lean`), with
`CoreLean.RetainedGauge.RegularField` and the covariance theorem
`CoreLean.RetainedVariational.retained_problem_covariance`.  On a support they are
identified with upstream's supported problem (`RetainedSupportRestriction.lean`):
`regularFields ↔ SupportedRegularField` in `Core/SupportedConfigBridge.lean`,
`fieldsWithData ↔ SupportedDataFibre` and `IsMinimal ↔ SupportedMinimalField` in
`Core/SupportedFibreBridge.lean`.  On the torus `W = univ` they are upstream's torus problem
(`Core/TorusProblemBridge.lean`, which also pulls upstream's `lem:support` back to our notions);
`IsRegularData ↔ RegularData` on the torus, for `√N · 4L² ε₁ ≤ r_G` and `2L ≤ RM`, is
`Core/RegularDataBridge.lean`.  Their gauge covariance is `Core/VariationalCovariance.lean`.

## References

* Core, `def:regular-fields`(ii), `def:regular-data`, `def:minimal`, `def:support`,
  `thm:minimiser`(i), `thm:support`.
-/

@[expose] public section

noncomputable section

open scoped Topology

namespace CoreLean

namespace WilsonLoop

variable {N : ℕ}

/-! ### Data -/

/-- Data for the scales `S`: a gauge field on every lattice `T^{(j)}` (Core,
`def:regular-fields`(ii)).  Only the values on the bonds of the layers enter `𝔙(V)`. -/
abbrev Data (G : GaugeGroup N) (S : Scales) := (j : ℕ) → GField G (S.cellNum j)

namespace Data

variable {G : GaugeGroup N} {S : Scales}

/-- The datum of the layer `Γ₀` as a gauge field on the fine lattice: the background by which a
field on a support is continued. -/
def background (V : Data G S) : GField G S.size := (V 0).cast S.cellNum_zero

/-- The background of the trivial data is the trivial field. -/
@[simp]
theorem background_one : (1 : Data G S).background = 1 :=
  GField.cast_one _

/-- The background `V₀` of data at a fine bond is the datum of the layer `0` at the same bond. -/
theorem background_apply (V : Data G S) (μ : Fin 4) (x : Site S.size) :
    V.background μ x = V 0 μ (x.cast S.cellNum_zero.symm) := by
  rw [background, GField.cast_apply, Site.cast_eq_natCast_val]

/-- The data whose datum of the layer `j` is `V` and whose other data are trivial, such as the
data `e^{iB}` of the layer `Γ_j = T^{(j)}` of the torus sequence `Ω_1 = ⋯ = Ω_j = 𝕋` (Core,
`def:polarisation`, `eq:moved-minimiser` at the trivial base). -/
def ofLayer (j : ℕ) (V : GField G (S.cellNum j)) : Data G S :=
  Pi.mulSingle (M := fun j ↦ GField G (S.cellNum j)) j V

/-- The datum of the layer `j` of `ofLayer j V` is `V`. -/
@[simp]
theorem ofLayer_same (j : ℕ) (V : GField G (S.cellNum j)) : ofLayer j V j = V :=
  Pi.mulSingle_eq_same _ _

/-- The data of the other layers of `ofLayer j V` are trivial. -/
@[simp]
theorem ofLayer_of_ne {j i : ℕ} (V : GField G (S.cellNum j)) (hi : i ≠ j) : ofLayer j V i = 1 :=
  Pi.mulSingle_eq_of_ne hi _

/-- The trivial datum on a layer gives the trivial data. -/
@[simp]
theorem ofLayer_one (j : ℕ) : ofLayer j (1 : GField G (S.cellNum j)) = (1 : Data G S) :=
  Pi.mulSingle_one _

/-- The data whose datum of the layer `0` is `V` and whose other data are trivial: the data of a
label of the order `0` (Core, the proof of `thm:inductive`), which reads the layer `0` only. -/
def ofZero (V : GField G (S.cellNum 0)) : Data G S :=
  ofLayer 0 V

/-- The datum of the layer `0` of `ofZero V` is `V`. -/
@[simp]
theorem ofZero_zero (V : GField G (S.cellNum 0)) : ofZero V 0 = V :=
  ofLayer_same _ _

/-- The data of the other layers of `ofZero V` are trivial. -/
@[simp]
theorem ofZero_of_ne_zero (V : GField G (S.cellNum 0)) {j : ℕ} (hj : j ≠ 0) : ofZero V j = 1 :=
  ofLayer_of_ne _ hj

/-- The data form a Borel space: a countable product of second countable Borel spaces. -/
instance instBorelSpace : BorelSpace (Data G S) :=
  Pi.borelSpace

/-- The background `V₀` of the data depends continuously on the data. -/
theorem continuous_background : Continuous (Data.background (G := G) (S := S)) :=
  (GField.continuous_cast _).comp (continuous_apply 0)

/-- The background of the data of the order `0` is their datum `V`. -/
@[simp]
theorem background_ofZero (V : GField G (S.cellNum 0)) :
    (ofZero V).background = V.cast S.cellNum_zero := by
  rw [background, ofZero_zero]

/-! ### Data pieced together from two data -/

/-- **The data equal to `W` on the bonds of `B` and to `W'` elsewhere**: on the lattice `T^{(i)}`,
`i ≤ k`, the field glued (`GField.glue`) from the values of `W_i` on the bonds of `B_i` and from
`W'_i`; `W'_i` beyond `k`.  The data of the Core which equal one field on the bonds near a region
and another elsewhere (`def:boundary-field`(i), `def:successive-sequences`(iii),
`def:box-fluctuation`(v)) are of this form. -/
def piecewise (B : ∀ i, i ≤ S.k → Finset (Fin 4 × Site (S.cellNum i))) (W W' : Data G S) :
    Data G S :=
  fun i ↦ if hi : i ≤ S.k then GField.glue (B i hi) (GField.restrict (B i hi) (W i)) (W' i)
    else W' i

variable {B : ∀ i, i ≤ S.k → Finset (Fin 4 × Site (S.cellNum i))}

/-- The pieced data are `W` on the bonds of `B`. -/
@[simp]
theorem piecewise_apply_of_mem {W W' : Data G S} {i : ℕ} (hi : i ≤ S.k) {μ : Fin 4}
    {y : Site (S.cellNum i)} (h : (μ, y) ∈ B i hi) : piecewise B W W' i μ y = W i μ y := by
  simp [piecewise, hi, h]

/-- The pieced data are `W'` off the bonds of `B`. -/
@[simp]
theorem piecewise_apply_of_notMem {W W' : Data G S} {i : ℕ} (hi : i ≤ S.k) {μ : Fin 4}
    {y : Site (S.cellNum i)} (h : (μ, y) ∉ B i hi) : piecewise B W W' i μ y = W' i μ y := by
  simp [piecewise, hi, h]

/-- The pieced data are `W'` beyond `k`. -/
theorem piecewise_apply_of_not_le (W W' : Data G S) {i : ℕ} (hi : ¬i ≤ S.k) :
    piecewise B W W' i = W' i := by
  simp [piecewise, hi]

/-- With no bonds, the pieced data are `W'`. -/
@[simp]
theorem piecewise_empty (W W' : Data G S) : piecewise (fun _ _ ↦ ∅) W W' = W' := by
  funext i
  by_cases hi : i ≤ S.k
  · funext μ y
    exact piecewise_apply_of_notMem hi (Finset.notMem_empty _)
  · exact piecewise_apply_of_not_le W W' hi

/-- Data pieced together from the same data are these data. -/
@[simp]
theorem piecewise_self (W : Data G S) : piecewise B W W = W := by
  funext i
  by_cases hi : i ≤ S.k
  · funext μ y
    by_cases h : (μ, y) ∈ B i hi
    · exact piecewise_apply_of_mem hi h
    · exact piecewise_apply_of_notMem hi h
  · exact piecewise_apply_of_not_le W W hi

end Data

/-- **Pieced data are a Borel function of the two data** (`GField.measurable_glue`). -/
@[fun_prop]
theorem _root_.Measurable.data_piecewise {G : GaugeGroup N} {S : Scales} {α : Type*}
    [MeasurableSpace α] {B : ∀ i, i ≤ S.k → Finset (Fin 4 × Site (S.cellNum i))}
    {f g : α → Data G S}
    (hf : Measurable f) (hg : Measurable g) : Measurable fun a ↦ Data.piecewise B (f a) (g a) := by
  refine measurable_pi_iff.2 fun i ↦ ?_
  have hfi : Measurable fun a ↦ f a i := (measurable_pi_apply i).comp hf
  have hgi : Measurable fun a ↦ g a i := (measurable_pi_apply i).comp hg
  by_cases hi : i ≤ S.k
  · simp only [Data.piecewise, hi, ↓reduceDIte]
    exact (GField.measurable_glue _).comp (((GField.measurable_restrict _).comp hfi).prodMk hgi)
  · simpa only [Data.piecewise, hi, ↓reduceDIte] using hgi

/-! ### The averages of all orders of a gauge field -/

namespace Data

variable {G : GaugeGroup N} [CompactSpace G.carrier] {S : Scales} {r : ℝ} (hr : G.IsLogRadius r)

/-- **The averages of all orders of a gauge field** of the fine lattice, as data: on the lattice
`T^{(i)}`, `i ≤ k`, the average `M^i(V)` (Core, `def:average`); `1` beyond `k`.  The data of a
cube (`cubeData`) are the averages of a straight extension (`cubeData_eq_averages`). -/
def averages (V : GField G S.size) : Data G S :=
  fun i ↦ if hi : i ≤ S.k then fieldAverage S hr i hi V else 1

/-- The averages of order `i ≤ k` are `M^i(V)`. -/
theorem averages_apply_of_le (V : GField G S.size) {i : ℕ} (hi : i ≤ S.k) :
    averages hr V i = fieldAverage S hr i hi V := by
  simp [averages, hi]

/-- The averages are `1` beyond `k`. -/
theorem averages_apply_of_not_le (V : GField G S.size) {i : ℕ} (hi : ¬i ≤ S.k) :
    averages hr V i = 1 := by
  simp [averages, hi]

/-- **The averages of all orders are a Borel function of the field** (`measurable_fieldAverage`). -/
@[fun_prop]
theorem measurable_averages : Measurable (averages (S := S) hr) := by
  refine measurable_pi_iff.2 fun i ↦ ?_
  by_cases hi : i ≤ S.k
  · simpa only [averages, hi, ↓reduceDIte] using measurable_fieldAverage (hr := hr) S i hi
  · simpa only [averages, hi, ↓reduceDIte] using measurable_const

end Data

section Problem

variable {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ} {S : Scales} {e : ℕ} {he : e ≤ S.mT}
  {R : ℕ} (hr : G.IsLogRadius r) (D : DomainSeq S e he R) (W : Finset (Site S.size))

/-- The data on the plaquettes of the layer `Γ_j` (Core, `def:regular-data`): `V_j` on the bonds
with an end in `Ω_j`, and the average `M(V_{j-1})` on the others. -/
def dataPlaqField (V : Data G S) : (j : ℕ) → j ≤ S.k → GField G (S.cellNum j)
  | 0, _ => V 0
  | j + 1, hj => fun μ y ↦
    if (S.cells (j + 1) hj).centre y ∈ D.Ω (j + 1) ∨
        (S.cells (j + 1) hj).centre (y + unit _ μ) ∈ D.Ω (j + 1) then V (j + 1) μ y
    else blockAverage G hr S.L ((V j).cast (S.L_mul_cellNum_succ (by omega)).symm) μ y

variable {hr D} in
/-- **The data on the plaquettes of a layer read its datum at the same bond**: two data which agree
on the layers below `j` and on the layer `j` at a bond give the same datum `dataPlaqField` at the
bond. -/
theorem dataPlaqField_apply_congr {V V' : Data G S} {j : ℕ} (hj : j ≤ S.k)
    (hlt : ∀ i < j, V i = V' i) {b : Fin 4 × Site (S.cellNum j)} (hb : V j b.1 b.2 = V' j b.1 b.2) :
    dataPlaqField hr D V j hj b.1 b.2 = dataPlaqField hr D V' j hj b.1 b.2 := by
  cases j with
  | zero => exact hb
  | succ i =>
    simp only [dataPlaqField, hlt i (Nat.lt_succ_self i)]
    split_ifs
    exacts [hb, rfl]

/-- The data are regular on `W` with the constant `ε₁` (Core, `def:regular-data` and
`def:support`(ii)): `|V(∂p') - 1| ≤ ε₁` for the plaquettes `p'` of the data of every layer whose
corners lie in `W`, with the averages `M(V)` on the bonds of `p'` with no end in `Ω_j`.  For
`W = 𝕋` this is `def:regular-data`. -/
def IsRegularData (V : Data G S) (ε₁ : ℝ) : Prop :=
  ∀ j (hj : j ≤ S.k), ∀ p ∈ D.layerPlaquettes j hj, DomainSeq.plaqCornerSites j hj p ⊆ W →
    (plaqDev (dataPlaqField hr D V j hj) p : ℝ) ≤ ε₁

variable {hr D W} in
/-- **The regularity reads the data on the plaquettes of the layers only**: two data whose
`dataPlaqField` agree on the bonds of every plaquette of the data of every layer are regular with
the same constants (`plaqDev_congr`). -/
theorem isRegularData_congr {V V' : Data G S}
    (h : ∀ j (hj : j ≤ S.k), ∀ p ∈ D.layerPlaquettes j hj,
      EqOnBondsIn (plaqCorners p.1 p.2.1 p.2.2) (dataPlaqField hr D V j hj)
        (dataPlaqField hr D V' j hj))
    {ε₁ : ℝ} : IsRegularData hr D W V ε₁ ↔ IsRegularData hr D W V' ε₁ :=
  forall₂_congr fun j hj ↦ forall₂_congr fun p hp ↦ by
    rw [plaqDev_congr (eqOnBondsIn_toConfig_iff.2 (h j hj p hp))]

/-- Data regular with the constant `ε₁` are regular with every larger constant. -/
theorem IsRegularData.mono {hr : G.IsLogRadius r} {D : DomainSeq S e he R}
    {W : Finset (Site S.size)} {V : Data G S} {ε₁ ε₁' : ℝ} (h : IsRegularData hr D W V ε₁)
    (hε : ε₁ ≤ ε₁') : IsRegularData hr D W V ε₁' :=
  fun j hj p hp hpW ↦ (h j hj p hp hpW).trans hε

/-- **The constant of regular data on the torus is nonnegative** (infrastructure, no label; Core,
`def:regular-fields`): some layer has a plaquette of the data
(`DomainSeq.exists_mem_layerPlaquettes`), whose deviation `|V(∂p') - 1| ≥ 0` is at most `ε₁`. -/
theorem IsRegularData.nonneg {hr : G.IsLogRadius r} {D : DomainSeq S e he R} {V : Data G S}
    {ε₁ : ℝ} (h : IsRegularData hr D Finset.univ V ε₁) : 0 ≤ ε₁ :=
  let ⟨j, hj, p, hp⟩ := D.exists_mem_layerPlaquettes
  (plaqDev (dataPlaqField hr D V j hj) p).2.trans (h j hj p hp (Finset.subset_univ _))

/-- **The data of the plaquettes of the trivial data are trivial**: `V_j = 1` on the bonds with
an end in `Ω_j`, and `M(1) = 1` on the others (`blockAverage_one`). -/
@[simp]
theorem dataPlaqField_one (j : ℕ) (hj : j ≤ S.k) : dataPlaqField hr D (1 : Data G S) j hj = 1 := by
  cases j with
  | zero => rfl
  | succ j =>
    funext μ y
    simp only [dataPlaqField, Pi.one_apply, GField.cast_one, blockAverage_one, ite_self]

/-- **The trivial data are regular with the constant `0`** (Core, `def:regular-data`), on every
set `W` and for every sequence of domains: their plaquettes are `1`. -/
theorem isRegularData_one : IsRegularData hr D W (1 : Data G S) 0 := fun j hj p _ _ ↦ by
  rw [dataPlaqField_one, plaqDev_one, NNReal.coe_zero]

/-- On a bond with an end in `Ω_j`, our data on the plaquettes of `Γ_j` is the datum `V_j`. -/
theorem dataPlaqField_apply_of_mem (V : Data G S) {j : ℕ} (hj : j ≤ S.k)
    {b : Fin 4 × Site (S.cellNum j)}
    (hb : (S.cells j hj).centre b.2 ∈ D.Ω j ∨ (S.cells j hj).centre (b.2 + unit _ b.1) ∈ D.Ω j) :
    dataPlaqField hr D V j hj b.1 b.2 = V j b.1 b.2 := by
  cases j with
  | zero => rfl
  | succ j => exact ite_eq_left_of_eq_true _ _ (eq_true hb)

/-- On a bond with no end in `Ω_{j+1}`, our data on the plaquettes of `Γ_{j+1}` is the average
`M(V_j)` (Core, `def:regular-data`). -/
theorem dataPlaqField_succ_apply_of_not_mem (V : Data G S) {j : ℕ} (hj : j + 1 ≤ S.k)
    {b : Fin 4 × Site (S.cellNum (j + 1))}
    (hb : ¬ ((S.cells (j + 1) hj).centre b.2 ∈ D.Ω (j + 1) ∨
      (S.cells (j + 1) hj).centre (b.2 + unit _ b.1) ∈ D.Ω (j + 1))) :
    dataPlaqField hr D V (j + 1) hj b.1 b.2 =
      blockAverage G hr S.L ((V j).cast (S.L_mul_cellNum_succ (by omega)).symm) b.1 b.2 :=
  ite_eq_right_of_eq_false _ _ (eq_false hb)

/-- On a plaquette with all corners in `Ω_j`, our data on the plaquettes of `Γ_j` is `V_j`. -/
theorem plaqDev_dataPlaqField_of_subset (V : Data G S) {j : ℕ} (hj : j ≤ S.k)
    {p : Site (S.cellNum j) × Fin 4 × Fin 4} (hp : DomainSeq.plaqCornerSites j hj p ⊆ D.Ω j) :
    plaqDev (dataPlaqField hr D V j hj) p = plaqDev (V j) p := by
  obtain ⟨y, μ, ν⟩ := p
  simp only [DomainSeq.plaqCornerSites, Finset.insert_subset_iff,
    Finset.singleton_subset_iff] at hp
  obtain ⟨h1, h2, h3, -⟩ := hp
  ext
  simp only [coe_plaqDev, plaq_eq, GField.toConfig_apply]
  rw [dataPlaqField_apply_of_mem hr D V hj (b := (μ, y)) (Or.inl h1),
    dataPlaqField_apply_of_mem hr D V hj (b := (ν, y + unit _ μ)) (Or.inl h2),
    dataPlaqField_apply_of_mem hr D V hj (b := (μ, y + unit _ ν)) (Or.inl h3),
    dataPlaqField_apply_of_mem hr D V hj (b := (ν, y)) (Or.inl h1)]

/-! ### Continuity in the data and the regular data near given data -/

/-- **The data on the plaquettes of the layer `0` are continuous in the data**: they are `V₀`. -/
theorem continuous_dataPlaqField_zero (hj : 0 ≤ S.k) :
    Continuous fun V : Data G S ↦ dataPlaqField hr D V 0 hj :=
  continuous_apply 0

/-- **The data on the plaquettes of the layer `j + 1` are continuous at `V₀`** when the averages
`M(V_j)` which they read, on the bonds with no end in `Ω_{j+1}`, are continuous at `V₀`: on the
other bonds they are the datum `V_{j+1}` (`dataPlaqField_apply_of_mem`). -/
theorem continuousAt_dataPlaqField_succ {V₀ : Data G S} {j : ℕ} (hj : j + 1 ≤ S.k)
    (h : ∀ b : Fin 4 × Site (S.cellNum (j + 1)),
      ¬ ((S.cells (j + 1) hj).centre b.2 ∈ D.Ω (j + 1) ∨
        (S.cells (j + 1) hj).centre (b.2 + unit _ b.1) ∈ D.Ω (j + 1)) →
      ContinuousAt (fun V : Data G S ↦
        blockAverage G hr S.L ((V j).cast (S.L_mul_cellNum_succ (by omega)).symm) b.1 b.2) V₀) :
    ContinuousAt (fun V ↦ dataPlaqField hr D V (j + 1) hj) V₀ := by
  refine continuousAt_pi.2 fun μ ↦ continuousAt_pi.2 fun y ↦ ?_
  by_cases hb : (S.cells (j + 1) hj).centre y ∈ D.Ω (j + 1) ∨
      (S.cells (j + 1) hj).centre (y + unit _ μ) ∈ D.Ω (j + 1)
  · have : (fun V : Data G S ↦ dataPlaqField hr D V (j + 1) hj μ y) = fun V ↦ V (j + 1) μ y :=
      funext fun V ↦ dataPlaqField_apply_of_mem hr D V hj (b := (μ, y)) hb
    rw [this]
    exact ((continuous_apply y).comp ((continuous_apply μ).comp
      (continuous_apply (j + 1)))).continuousAt
  · have : (fun V : Data G S ↦ dataPlaqField hr D V (j + 1) hj μ y) = fun V ↦
        blockAverage G hr S.L ((V j).cast (S.L_mul_cellNum_succ (by omega)).symm) μ y :=
      funext fun V ↦ dataPlaqField_succ_apply_of_not_mem hr D V hj (b := (μ, y)) hb
    rw [this]
    exact h (μ, y) hb

/-- **On a layer `j` with `Ω_j = 𝕋` the data on the plaquettes are continuous in the data**: they
are the datum `V_j` (no average is read), as on every layer `j ≤ p` of the torus sequence of the
order `p` (`DomainSeq.torus`). -/
theorem continuous_dataPlaqField_of_Ω_eq_univ {j : ℕ} (hj : j ≤ S.k) (hΩ : D.Ω j = Finset.univ) :
    Continuous fun V : Data G S ↦ dataPlaqField hr D V j hj := by
  cases j with
  | zero => exact continuous_dataPlaqField_zero hr D hj
  | succ j =>
    exact continuous_iff_continuousAt.2 fun _ ↦ continuousAt_dataPlaqField_succ hr D hj
      fun _ hb ↦ absurd (Or.inl (hΩ ▸ Finset.mem_univ _)) hb

/-- **Data near regular data are regular with a larger constant** (Core, `def:regular-data`): if
`V₀` is regular on `W` with the constant `ε₀ < ε` and the data on the plaquettes of every layer are
continuous at `V₀` (`continuousAt_dataPlaqField_succ`, `continuous_dataPlaqField_of_Ω_eq_univ`),
then the data near `V₀` are regular on `W` with the constant `ε`: the condition is a finite
conjunction of strict inequalities `|V(∂p') - 1| < ε` between functions continuous at `V₀`
(`continuous_plaqDev`).  Upstream's counterpart, for its regular fields along a continuous curve,
is `RetainedVariational.eventually_regularField_of_margin` (`RetainedVariationalMinimum.lean`). -/
theorem IsRegularData.eventually_nhds {hr : G.IsLogRadius r} {D : DomainSeq S e he R}
    {W : Finset (Site S.size)} {V₀ : Data G S} {ε₀ ε : ℝ}
    (hV₀ : IsRegularData hr D W V₀ ε₀) (hε : ε₀ < ε)
    (hc : ∀ j (hj : j ≤ S.k), ContinuousAt (fun V ↦ dataPlaqField hr D V j hj) V₀) :
    ∀ᶠ V in 𝓝 V₀, IsRegularData hr D W V ε := by
  have h : ∀ j ∈ Finset.range (S.k + 1), ∀ᶠ V in 𝓝 V₀, ∀ hj : j ≤ S.k,
      ∀ p ∈ D.layerPlaquettes j hj, DomainSeq.plaqCornerSites j hj p ⊆ W →
        (plaqDev (dataPlaqField hr D V j hj) p : ℝ) ≤ ε := by
    intro j hj'
    have hj : j ≤ S.k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj')
    have hp : ∀ p ∈ D.layerPlaquettes j hj, ∀ᶠ V in 𝓝 V₀,
        DomainSeq.plaqCornerSites j hj p ⊆ W → (plaqDev (dataPlaqField hr D V j hj) p : ℝ) ≤ ε :=
      fun p hp ↦ by
        by_cases hpW : DomainSeq.plaqCornerSites j hj p ⊆ W
        · have hcont : ContinuousAt (fun V ↦ (plaqDev (dataPlaqField hr D V j hj) p : ℝ)) V₀ :=
            (NNReal.continuous_coe.comp (continuous_plaqDev p)).continuousAt.comp (hc j hj)
          exact (hcont.eventually_lt continuousAt_const ((hV₀ j hj p hp hpW).trans_lt hε)).mono
            fun _ h _ ↦ h.le
        · exact .of_forall fun _ h ↦ absurd h hpW
    exact ((Filter.eventually_all_finset _).2 hp).mono fun _ h _ ↦ h
  exact ((Filter.eventually_all_finset _).2 h).mono fun _ hV j hj ↦
    hV j (Finset.mem_range.2 (Nat.lt_succ_of_le hj)) hj

/-- The set `𝔙_W(V)` of the fields on `W` with the data `V` (Core, `def:regular-fields`(ii),
`def:support`(ii)): `M^j(U)(c) = V(c)` for the bonds `c` of `Γ_j` with both ends in `W`, the field
`U` being continued off `W` by the datum `V₀`. -/
def fieldsWithData (V : Data G S) : Set (SupportField G W) :=
  {U | ∀ j (hj : j ≤ S.k), ∀ b ∈ D.layerBonds j hj, (S.cells j hj).centre b.2 ∈ W →
    (S.cells j hj).centre (b.2 + unit _ b.1) ∈ W →
      fieldAverage S hr j hj (U.extend V.background) b.1 b.2 = V j b.1 b.2}

/-- The constraint set `𝔘_W(α) ∩ 𝔙_W(V)` of the variational problem on `W` (Core,
`def:minimal`, `def:support`). -/
def constraintSet (hG : G.LieInput) (α : ℝ) (V : Data G S) : Set (SupportField G W) :=
  regularFields D W hG α ∩ fieldsWithData hr D W V

/-- A field is *minimal* in `𝔘_W(ε₀) ∩ 𝔙_W(V)` if it lies in this set and has the least action
`A_W` on it (Core, `def:minimal`(ii), `def:support`(iii)). -/
def IsMinimal (hG : G.LieInput) (ε₀ : ℝ) (V : Data G S) (U : SupportField G W) : Prop :=
  U ∈ constraintSet hr D W hG ε₀ V ∧
    IsMinOn SupportField.action (constraintSet hr D W hG ε₀ V) U

/-- **The trivial field has the trivial data**: `M^j(1) = 1` (`fieldAverage_one`), so `1 ∈ 𝔙_W(1)`
(Core, `def:regular-fields`(ii)). -/
theorem one_mem_fieldsWithData : (1 : SupportField G W) ∈ fieldsWithData hr D W 1 :=
  fun j hj _ _ _ _ ↦ by
    rw [Data.background_one, SupportField.extend_one_one, fieldAverage_one]
    rfl

/-- **The trivial field is minimal for the trivial data** (Core, `def:minimal`(ii), the remark
after `thm:minimiser`): for every `ε₀ ≥ 0` it lies in `𝔘_W(ε₀) ∩ 𝔙_W(1)`
(`one_mem_regularFields`, `one_mem_fieldsWithData`) and its action `0` is the least
(`SupportField.action_one_le`).  Upstream's form is `RetainedVariational.supportedMinimalField_one`
(the bridge is `supportedMinimalField_toSupported_iff`, for `ε₀ ≤ c₂` and a set with upstream's
collar). -/
theorem isMinimal_one [NeZero N] (hG : G.LieInput) {ε₀ : ℝ} (hε₀ : 0 ≤ ε₀) :
    IsMinimal hr D W hG ε₀ 1 1 :=
  ⟨⟨one_mem_regularFields hε₀, one_mem_fieldsWithData hr D W⟩, fun U _ ↦ U.action_one_le⟩

/-- The statement of `thm:minimiser`(i) on `W` (Core, `thm:support`), for given numbers
`a^v_0`, `a^v_1`, `B₃`: for data which are regular on `W` with a constant `0 ≤ ε₁ ≤ a^v_1` there
is a field in `𝔘_W(B₃ ε₁) ∩ 𝔙_W(V)` which is minimal in `𝔘_W(a^v_0) ∩ 𝔙_W(V)`.  It holds at the
Core's numbers on every support by `CoreLean.WilsonLoop.exists_isCriticalOrbit`
(`CoreLean.WilsonLoop.CriticalOrbit.minimiserExists`). -/
def MinimiserExists (hG : G.LieInput) (a₀v a₁v B₃ : ℝ) : Prop :=
  ∀ (V : Data G S) (ε₁ : ℝ), 0 ≤ ε₁ → ε₁ ≤ a₁v → IsRegularData hr D W V ε₁ →
    ∃ U ∈ regularFields D W hG (B₃ * ε₁), IsMinimal hr D W hG a₀v V U

end Problem

end WilsonLoop

end CoreLean
