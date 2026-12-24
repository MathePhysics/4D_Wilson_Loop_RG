module

public import CoreLean.WilsonLoop.Core.BoundaryField
public import CoreLean.WilsonLoop.Core.History
public import CoreLean.WilsonLoop.Core.MinimalSequenceDepth
public import CoreLean.WilsonLoop.GaugeGroup.LieSpace

@[expose] public section

/-!
# The boundary fields of a label and of a formation — `def:boundary-field`, `def:other-terms`(ii)

A boundary term of a density of the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`,
`def:other-terms`(ii)) has an argument `h = (h_i)_{i ≤ j}`, the *boundary field*, a family of
functions on the bonds `𝖲_i` "of `def:boundary-field`(ii) for the step which formed the regions of
the index `i` of the label"; and "in a density the term is taken ... at the boundary fields
`h_i = 𝐇^{(i-1)}(U)` of the background `U`, the fields `eq:covariant-boundary-field` of the steps
which formed the label".  The sets of a step (`Λ_{i-1}`, `Λ_i`, `Ω_i`, `S_i`) can be changed by the
later operations `𝐑` (`Label.rLabel`), so the boundary fields are defined by recursion on the
formation of the label (`Label.Formation`), which records every intermediate label: a step from
`ℓ` of the order `n` sets the field of the index `n + 1` to the boundary field of the new label
`ℓ.step σ`, an operation keeps the fields.

The objects of a step for a general sequence of domains are in `Core/BoundaryField.lean`; this file
takes them to a label formed by a step, with the geometry of the step on which their covariance
rests, and to the formation of a label.  The covariance itself (`lem:boundary-covariance`(i)) is
in `Core/LabelBoundaryCovariance.lean`.

## Main definitions

* `CoreLean.WilsonLoop.BoundaryParams`: the numbers of the boundary fields of the labels, those of
  the plaquette tests (`CubeTestParams`) with the transport rule `𝔱` and the Core's conditions
  `M ≥ L² M_c` and `M₁ ≤ M_c`; `CubeTestParams.toBoundaryNumbers`,
  `BoundaryParams.toBoundaryNumbers`: the numbers of a step for the sequence of a label.
* `CoreLean.WilsonLoop.Label.boundaryRegion`: `𝖸 = cl(Λ_n \ Λ_{n+1})` (`def:boundary-field`(i)).
* `CoreLean.WilsonLoop.Label.boundarySeq`: the sequence of a label localised to `𝖸`, of the order
  `n + 1`; `Label.boundaryData`: the mixed data of a configuration.
* `CoreLean.WilsonLoop.Label.stepBoundaryField`: `𝐇^{(n)}(𝐔)` of a label of the order `≥ n + 1`,
  recorded on the bonds `𝖲 = Label.boundaryBonds (n + 1)` as a form of the fine lattice.
* `CoreLean.WilsonLoop.Label.stepBoundaryBonds`, `Label.stepBoundaryFieldLie`: the set `𝖲` and
  the boundary field `𝐇^{(n)}(𝐔)` as bonds of `T^{(n)}` and as a field with values in `𝔤`, the
  form which the change of variables `Ψ_{n+1}` (`Core/BoundaryChange.lean`) takes.
* `CoreLean.WilsonLoop.Label.Formation.boundaryBonds`: the bonds `𝖲_i` of the step which formed
  the regions of the index `i`.
* `CoreLean.WilsonLoop.Label.Formation.boundaryFields`: the boundary fields `h_i = 𝐇^{(i-1)}(𝐔)` of
  the steps which formed the label.

## Main statements

* `CoreLean.WilsonLoop.Label.Formation.boundaryFields_step_self`,
  `.boundaryFields_step_of_ne`, `.boundaryFields_operation`: the recursion.
* `CoreLean.WilsonLoop.Label.Formation.boundaryFields_eq_zero_of_notMem`: the field of the index
  `i` vanishes off `𝖲_i`.
* `CoreLean.WilsonLoop.Label.measurable_stepBoundaryField`,
  `CoreLean.WilsonLoop.Label.Formation.measurable_boundaryFields`: the boundary fields are Borel
  functions of the configuration, with no hypothesis.
* `CoreLean.WilsonLoop.Label.val_stepBoundaryFieldLie`: the field with values in `𝔤` is
  `eq:covariant-boundary-field` where that lies in `𝔤`.
* `CoreLean.WilsonLoop.Label.distGE_step_Ω_sdiff_boundarySeq`: the localised sequence reaches the
  boundary of `Ω_{n+1}` (the remark after `def:minimal-sequence`).
* `CoreLean.WilsonLoop.Label.mem_step_Ω_iff_of_dinf_le`: near the boundary of `Ω_{n+1}`, two close
  sites outside the localised domain lie on one side of it.
* `CoreLean.WilsonLoop.Label.mem_boundaryRegion_of_mem_step_Ω`: the bonds across the boundary of
  `Ω_{n+1}` lie in `𝖸`.
* `CoreLean.WilsonLoop.Label.boundaryData_gauge`: the mixed data at `𝐔^w` are those of the
  transformed averages.

## Implementation notes

* **The numbers** are a `BoundaryParams` (the log radius, `𝔤`, `M_c`, `M₁`, `a^v_0`, `a^v_1` and
  the transport rule `𝔱`; a density takes the numbers of its tests,
  `DensityConstants.boundaryParams`), which carry the Core's conditions `M ≥ L² M_c`
  (`eq:block-size`) and `M₁ ≤ M_c` (from `eq:layer-condition`): under the first the localised
  sequences are sequences of domains, and under both they reach the boundary of the new domain
  `Ω_{n+1}` (`Label.distGE_step_Ω_sdiff_boundarySeq`), the geometry of `lem:boundary-covariance`.
* **The bonds `𝖲_i`** are those of the step at the moment it formed the label
  (`Formation.boundaryBonds`); the class of the boundary terms of a density reads them
  (`CoreTerm.IsDensityTerm`).

## References

* Core, `def:boundary-field`, `eq:covariant-boundary-field`, `lem:boundary-covariance`,
  `def:other-terms`(ii), `def:history`.
-/

open Finset

noncomputable section

namespace CoreLean

namespace WilsonLoop

variable {N : ℕ}

/-! ### The numbers -/

/-- **The numbers of the boundary fields of the labels** (Core, `def:boundary-field`): the numbers
of the plaquette tests (`CubeTestParams`: the log radius `r_G`, `𝔤`, the block size `M_c` of the
minimal sequences, the distance `M₁`, `a^v_0`, `a^v_1`), the transport rule `𝔱` of the axial gauge
and of the transports `τ_x`, and the Core's standing conditions `M ≥ L² M_c` (`eq:block-size`) and
`M₁ ≤ M_c` (a consequence of the first condition `M_c ≥ L R₂ M₁` of `eq:layer-condition`, since
`L R₂ ≥ 1`).  Under them the sequence of a label localised to a set is a sequence of domains with
the block size `M_c`, and it reaches the boundary of the new domain of a step
(`Label.distGE_step_Ω_sdiff_boundarySeq`). -/
structure BoundaryParams (C : CubeSystem) (G : GaugeGroup N) extends CubeTestParams C G where
  /-- The transport rule of the axial gauge and of the transports `τ_x`. -/
  𝔱 : TransportRule G C.toScales
  /-- `M ≥ L² M_c` for the block size `M = L^{eM}` of the labels (Core, `eq:block-size`). -/
  eMc_add_two_le : eMc + 2 ≤ C.eM
  /-- `M₁ ≤ M_c`, from the first condition `M_c ≥ L R₂ M₁` of Core `eq:layer-condition`. -/
  M₁_le : M₁ ≤ C.L ^ eMc

/-- **The numbers of the boundary field** (`BoundaryNumbers`) for the sequences of the labels,
which have the block size `M = L^{eM}` and the separation `27`: those of the plaquette tests, with a
transport rule and `M_c ≤ M`. -/
@[simps]
def CubeTestParams.toBoundaryNumbers {C : CubeSystem} {G : GaugeGroup N} (P : CubeTestParams C G)
    (𝔱 : TransportRule G C.toScales) (h : P.eMc ≤ C.eM) : BoundaryNumbers G C.toScales C.eM 27 where
  r := P.r
  hr := P.hr
  hG := P.hG
  𝔱 := 𝔱
  eMc := P.eMc
  heMc := P.heMc
  eMc_le := h
  le_R := le_rfl
  M₁ := P.M₁
  a₀v := P.a₀v
  a₁v := P.a₁v

namespace BoundaryParams

variable {C : CubeSystem} {G : GaugeGroup N} (P : BoundaryParams C G)

/-- `M_c ≤ M`: the block size of the labels is a multiple of `M_c` (`eq:block-size`). -/
theorem eMc_le_eM : P.eMc ≤ C.eM :=
  (Nat.le_add_right _ 2).trans P.eMc_add_two_le

/-- The numbers of the boundary field of a step (`BoundaryNumbers`) for the sequence of a label,
which has the block size `M` and the separation `27`. -/
@[simps!]
def toBoundaryNumbers : BoundaryNumbers G C.toScales C.eM 27 :=
  P.toCubeTestParams.toBoundaryNumbers P.𝔱 P.eMc_le_eM

end BoundaryParams

/-! ### The boundary field of a label -/

namespace Label

variable {C : CubeSystem} {G : GaugeGroup N} [CompactSpace G.carrier] {ord : ℕ}

/-- **The set `𝖸 = cl(Λ_n \ Λ_{n+1})`** (Core, `def:boundary-field`(i)) of a label, as a set of fine
sites: the sites of `Λ_n` not in `Λ_{n+1}` (a closed union of cells, so the closure is the set
itself).  For `n = 0`, `Λ₀ = 𝕋`. -/
def boundaryRegion (ℓ : Label C ord) (n : ℕ) : Finset (Site C.size) := ℓ.Λ n \ ℓ.Λ (n + 1)

@[simp]
theorem mem_boundaryRegion {ℓ : Label C ord} {n : ℕ} {x : Site C.size} :
    x ∈ ℓ.boundaryRegion n ↔ x ∈ ℓ.Λ n ∧ x ∉ ℓ.Λ (n + 1) :=
  mem_sdiff

/-- `𝖸 = Z_{n+1} \ Z_n`, with the regions of large fields `Z_j = Λ_jᶜ` (`Label.Z`). -/
theorem boundaryRegion_eq_Z_sdiff (ℓ : Label C ord) (n : ℕ) :
    ℓ.boundaryRegion n = ℓ.Z (n + 1) \ ℓ.Z n := by
  ext x
  simp [Z, and_comm]

theorem boundaryRegion_subset (ℓ : Label C ord) (n : ℕ) : ℓ.boundaryRegion n ⊆ ℓ.Λ n :=
  sdiff_subset

theorem disjoint_boundaryRegion (ℓ : Label C ord) (n : ℕ) :
    Disjoint (ℓ.boundaryRegion n) (ℓ.Λ (n + 1)) :=
  sdiff_disjoint

variable (P : BoundaryParams C G) (ℓ : Label C ord) (n : ℕ) (hn : n + 1 ≤ C.k)

/-- **The sequence of the label localised to `𝖸`, of the order `n + 1`** (Core,
`def:boundary-field`(i), `def:localised-sequence`), with the block size `M_c` and the distance
`M₁` of the numbers `P` (a sequence of domains since `M_c ≤ M`, `BoundaryParams.eMc_le_eM`). -/
def boundarySeq : DomainSeq C.toScales P.eMc P.heMc 27 :=
  ℓ.toDomainSeq.boundarySeq P.toBoundaryNumbers (ℓ.boundaryRegion n) n hn

/-- **The data of `U_𝖸(𝐔)`** (Core, `def:boundary-field`(i), (iii)): the mixed data of the fields
`V_{n+1} = M^{n+1}(𝐔)` and `V_n = M^n(𝐔)`, with the region `Ω_{n+1}` of the label. -/
def boundaryData (F : GField G C.size) : Data G C.toScales :=
  ℓ.toDomainSeq.boundaryData P.toBoundaryNumbers n hn (fieldAverage C.toScales P.hr (n + 1) hn F)
    (fieldAverage C.toScales P.hr n (Nat.le_of_succ_le hn) F)

open scoped Classical in
/-- **The boundary field `𝐇^{(n)}(𝐔)` of the step to the order `n + 1`**, recorded on the bonds
`𝖲` (Core, `def:boundary-field`(ii), (iii), `eq:covariant-boundary-field`): at the record `(μ, x)`
of a bond of `𝖲 = Label.boundaryBonds (n + 1)` (a bond of `T^{(n)}` with the first end `x`), the
value `DomainSeq.covariantBoundaryField` at the bond `(μ, x_n)`, `x_n` the cell of `x`, for the
sequence of the label, the set `𝖸` and the numbers `P`; `0` at the other records. -/
def stepBoundaryField (F : GField G C.size) : Form1 N C.size := fun μ x ↦
  if (μ, x) ∈ ℓ.boundaryBonds (n + 1) then
    ℓ.toDomainSeq.covariantBoundaryField P.toBoundaryNumbers (ℓ.boundaryRegion n) n hn F
      (μ, (C.cells n (Nat.le_of_succ_le hn)).cubeOf x)
  else 0

variable {P ℓ n hn}

omit [CompactSpace G.carrier] in
/-- The domains of the localised sequence of a label are `Ω_i ∩ Ω_i(𝖸)`, truncated above the
order `n + 1`. -/
@[simp]
theorem boundarySeq_Ω (i : ℕ) :
    (ℓ.boundarySeq P n hn).Ω i =
      ℓ.Ω i ∩ minimalΩ C.toScales P.eMc P.M₁ (ℓ.boundaryRegion n) (n + 1) i :=
  rfl

omit [CompactSpace G.carrier] in
/-- The domains of the localised sequence of a label lie in those of the label. -/
theorem boundarySeq_Ω_subset (i : ℕ) : (ℓ.boundarySeq P n hn).Ω i ⊆ ℓ.Ω i :=
  DomainSeq.boundarySeq_Ω_subset i

omit [CompactSpace G.carrier] in
/-- The localised sequence has no domains above the order `n + 1`. -/
theorem boundarySeq_Ω_of_lt {i : ℕ} (hi : n + 1 < i) : (ℓ.boundarySeq P n hn).Ω i = ∅ := by
  rw [boundarySeq_Ω, minimalΩ_of_lt hi, inter_empty]

/-- On the bonds with an end in `Ω_{n+1}` the data of `U_𝖸(𝐔)` are the averages of
`Q^{s*}_{n+1} M^{n+1}(𝐔)`. -/
theorem boundaryData_of_mem {F : GField G C.size} {i : ℕ} (hi : i ≤ C.k) {μ : Fin 4}
    {y : Site (C.cellNum i)} (h : (μ, y) ∈ C.bondsMeeting i hi (ℓ.Ω (n + 1))) :
    ℓ.boundaryData P n hn F i μ y = fieldAverage C.toScales P.hr i hi
      (straightExt C.toScales (n + 1) hn (fieldAverage C.toScales P.hr (n + 1) hn F)) μ y :=
  DomainSeq.boundaryData_of_mem hi h

/-- On the other bonds the data of `U_𝖸(𝐔)` are the averages of `Q^{s*}_n M^n(𝐔)`. -/
theorem boundaryData_of_notMem {F : GField G C.size} {i : ℕ} (hi : i ≤ C.k) {μ : Fin 4}
    {y : Site (C.cellNum i)} (h : (μ, y) ∉ C.bondsMeeting i hi (ℓ.Ω (n + 1))) :
    ℓ.boundaryData P n hn F i μ y = fieldAverage C.toScales P.hr i hi
      (straightExt C.toScales n (Nat.le_of_succ_le hn)
        (fieldAverage C.toScales P.hr n (Nat.le_of_succ_le hn) F)) μ y :=
  DomainSeq.boundaryData_of_notMem hi h

/-- The mixed data at `𝐔^w` are the mixed data of the transforms of `M^{n+1}(𝐔)` and `M^n(𝐔)` by
the gauge transformation `w` of `T^{(0)}` at the centres of their cells (`lem:average`(iii),
`fieldAverage_gauge`). -/
theorem boundaryData_gauge (F : GField G C.size) (w : Site C.size → G.carrier) :
    ℓ.boundaryData P n hn (F.gauge w) =
      ℓ.toDomainSeq.boundaryData P.toBoundaryNumbers n hn
        ((fieldAverage C.toScales P.hr (n + 1) hn F).gauge
          fun y ↦ w ((C.cells (n + 1) hn).centre y))
        ((fieldAverage C.toScales P.hr n (Nat.le_of_succ_le hn) F).gauge
          fun y ↦ w ((C.cells n (Nat.le_of_succ_le hn)).centre y)) := by
  rw [boundaryData, fieldAverage_gauge, fieldAverage_gauge]

theorem stepBoundaryField_of_notMem {F : GField G C.size} {μ : Fin 4} {x : Site C.size}
    (hx : (μ, x) ∉ ℓ.boundaryBonds (n + 1)) : ℓ.stepBoundaryField P n hn F μ x = 0 := by
  simp [stepBoundaryField, hx]

/-- At the record `(μ, x)` of the bond `(μ, y)` of `𝖲`, the boundary field is
`𝐇^{(n)}(𝐔)(μ, y)`. -/
theorem stepBoundaryField_fineBond {F : GField G C.size} {b : Fin 4 × Site (C.cellNum n)}
    (hb : C.fineBond n (Nat.le_of_succ_le hn) b ∈ ℓ.boundaryBonds (n + 1)) :
    ℓ.stepBoundaryField P n hn F b.1 ((C.cells n (Nat.le_of_succ_le hn)).centre b.2) =
      ℓ.toDomainSeq.covariantBoundaryField P.toBoundaryNumbers (ℓ.boundaryRegion n) n hn F b := by
  have hb' : (b.1, (C.cells n (Nat.le_of_succ_le hn)).centre b.2) ∈ ℓ.boundaryBonds (n + 1) := hb
  simp only [stepBoundaryField, hb', ↓reduceIte]
  exact congrArg _ (Prod.ext rfl (CubeGrid.cubeOf_centre (g := C.cells n _) b.2))

variable (P ℓ n hn) in
/-- **The boundary field `𝐇^{(n)}(𝐔)` of a label is a Borel function of the configuration `𝐔`**
(`DomainSeq.measurable_covariantBoundaryField`). -/
@[fun_prop]
theorem measurable_stepBoundaryField : Measurable (ℓ.stepBoundaryField P n hn) := by
  classical
  refine measurable_pi_iff.2 fun μ ↦ measurable_pi_iff.2 fun x ↦ ?_
  unfold stepBoundaryField
  split_ifs
  · exact (measurable_pi_apply _).comp (DomainSeq.measurable_covariantBoundaryField ..)
  · exact measurable_const

omit [CompactSpace G.carrier] in
variable (P) in
/-- **The localised sequence reaches the boundary of the new domain** (Core, the remark after
`def:minimal-sequence`, with `eq:block-size`, `eq:layer-condition` and `def:step-regions`(vi)):
for a label formed by a step to the order `n + 1`, the sites of `Ω_{n+1}` which are not in the
domain `Ω_{n+1} ∩ Ω_{n+1}(𝖸)` of the sequence localised to `𝖸` lie at an `ℓ^∞`-distance greater
than `L^{n+1}` (the side of a block of the order `n + 1`) from the complement of `Ω_{n+1}`.  So
no bond of the layers `0, …, n` of the localised sequence joins `Ω_{n+1}` to its complement, and
the blocks of the points of `T^{(n+1)}` near the boundary of `Ω_{n+1}`, which the averages
`M(V_n)` on the layer `n + 1` read, lie on one side of it: near the boundary of `Ω_{n+1}` the
layers `n` and `n + 1` of the localised sequence are those of the label.
This is the geometry on which the proof of `lem:boundary-covariance`(i) rests ("on the layers at
scales `n + 1` and `n`, which the localised sequence has away from the boundary of `𝖸`").

The Core's argument: `Ω_{n+1}(𝖸)` contains every point of `𝖸` at the distance `t_{n+1}` from
`𝖸ᶜ` (`subset_minimalDomain_of_distGE`, the depth estimate of the remark after
`def:minimal-sequence`), so a point `x` of `Ω_{n+1}` outside it lies within `t_{n+1}` of a point
`z ∉ 𝖸 = Λ_n \ Λ_{n+1}`.  If `z ∉ Λ_n`, `x` is at the distance `8 M R_{n+1} a_{n+1}` from `z`
(`Label.distGE_Z_of_mem_newRegions`); if `z ∈ Λ_{n+1} ⊆ Ω_{n+1}^{∼-2}`, every point of
`Ω_{n+1}ᶜ` is at the distance `2 M R_{n+1} a_{n+1}` from `z`.  Both exceed `t_{n+1} + a_{n+1}`,
since `M₁ ≤ M_c`, `M ≥ L² M_c` and `R_{n+1} ≥ 1` (`minimalDepth_add_pow_le`; the condition `hLR` is
only that of `Label.step`). -/
theorem distGE_step_Ω_sdiff_boundarySeq {ℓ₀ : Label C n} {hk : n < C.k}
    {σ : ℓ₀.StepChoice hk} {hLR : 27 < 8 * C.L * C.R (n + 1)} :
    DistGE (C.L ^ (n + 1))
      ((ℓ₀.step σ hLR).Ω (n + 1) \ ((ℓ₀.step σ hLR).boundarySeq P n hk).Ω (n + 1))
      ((ℓ₀.step σ hLR).Ω (n + 1))ᶜ := by
  intro x hx y hy
  rw [mem_sdiff, boundarySeq_Ω, minimalΩ_of_le le_rfl, mem_inter, not_and] at hx
  obtain ⟨hxΩ, hxY⟩ := hx
  have hxY' := hxY hxΩ
  -- `x` lies within the depth `t_{n+1}` of a point `z ∉ 𝖸`
  obtain ⟨z, hz, hzx⟩ := exists_dinf_le_of_not_distGE fun h ↦
    hxY' (mem_minimalDomain_of_distGE (by have := P.heMc; omega) h)
  rw [step_Ω_succ] at hxΩ hy
  -- the margin `t_{n+1} + a_{n+1} ≤ 2 M R_{n+1} a_{n+1}`
  have hmargin : minimalDepth C.toScales P.eMc P.M₁ (n + 1) + C.L ^ (n + 1) ≤
      2 * (C.r (n + 1) hk).side := by
    refine (minimalDepth_add_pow_le P.M₁_le (n + 1)).trans ?_
    rw [C.r_side (j := n + 1) hk, CubeSystem.M, CubeSystem.R]
    have h1 : C.L ^ (P.eMc + 2) ≤ C.L ^ C.eM := Nat.pow_le_pow_right C.L_pos P.eMc_add_two_le
    have h2 : 0 < C.L ^ C.eR (n + 1) := pow_pos C.L_pos _
    rw [mul_assoc]
    exact Nat.mul_le_mul_left 2
      (Nat.mul_le_mul_right _ (h1.trans (Nat.le_mul_of_pos_right _ h2)))
  have hpos : 0 < C.L ^ (n + 1) := pow_pos C.L_pos _
  by_contra hlt
  rw [mem_compl, mem_boundaryRegion, not_and_or, not_not] at hz
  rcases hz with hzΛ | hzΛ
  · -- `z ∈ Z_n`, at the distance `8 M R_{n+1} a_{n+1}` from `Ω_{n+1}`
    rw [step_Λ_of_ne _ _ (by omega)] at hzΛ
    have h := ℓ₀.distGE_Z_of_mem_newRegions σ.region.2 x hxΩ z (mem_compl.2 hzΛ)
    have hs : 8 * C.M * C.R (n + 1) * C.L ^ (n + 1) = 8 * (C.r (n + 1) hk).side := by
      rw [C.r_side (j := n + 1) hk]; ring
    rw [hs, Blocks.dinf_comm] at h
    omega
  · -- `z ∈ Λ_{n+1} ⊆ Ω_{n+1}^{∼-2}`, at the distance `2 M R_{n+1} a_{n+1}` from `Ω_{n+1}ᶜ`
    rw [step_Λ_succ] at hzΛ
    have hz2 : z ∈ (C.r (n + 1) hk).unionSites (Cubes.shrink 2 ↑σ.region) :=
      CubeGrid.unionSites_mono σ.newΛ_subset_shrink_two hzΛ
    have h := (C.r (n + 1) hk).distGE_unionSites (r := 2)
      (X := Cubes.shrink 2 ↑σ.region) (Y := (↑σ.region)ᶜ)
      (fun c hc c' hc' hn ↦ mem_compl.1 hc' (Cubes.mem_shrink.1 hc c' hn)) z hz2 y
      (by rw [CubeGrid.unionSites_compl]; exact hy)
    have := Blocks.dinf_triangle z x y
    omega

omit [CompactSpace G.carrier] in
variable (P) in
/-- **The sides of the boundary of `Ω_{n+1}` near it**: two sites outside the domain
`Ω_{n+1} ∩ Ω_{n+1}(𝖸)` of the localised sequence of a label formed by a step, at the
`ℓ^∞`-distance at most `L^{n+1}`, are both in `Ω_{n+1}` or both outside it
(`distGE_step_Ω_sdiff_boundarySeq`). -/
theorem mem_step_Ω_iff_of_dinf_le {ℓ₀ : Label C n} {hk : n < C.k} {σ : ℓ₀.StepChoice hk}
    {hLR : 27 < 8 * C.L * C.R (n + 1)} {x x' : Site C.size}
    (hx : x ∉ ((ℓ₀.step σ hLR).boundarySeq P n hk).Ω (n + 1))
    (hx' : x' ∉ ((ℓ₀.step σ hLR).boundarySeq P n hk).Ω (n + 1))
    (hd : Blocks.dinf x x' ≤ C.L ^ (n + 1)) :
    x ∈ (ℓ₀.step σ hLR).Ω (n + 1) ↔ x' ∈ (ℓ₀.step σ hLR).Ω (n + 1) := by
  have h := distGE_step_Ω_sdiff_boundarySeq P (σ := σ) (hLR := hLR)
  have hpos : 0 < C.L ^ (n + 1) := pow_pos C.L_pos _
  constructor
  · intro hxΩ
    by_contra hx'Ω
    have := h x (mem_sdiff.2 ⟨hxΩ, hx⟩) x' (mem_compl.2 hx'Ω)
    omega
  · intro hx'Ω
    by_contra hxΩ
    have := h x' (mem_sdiff.2 ⟨hx'Ω, hx'⟩) x (mem_compl.2 hxΩ)
    rw [Blocks.dinf_comm] at this
    omega

omit [CompactSpace G.carrier] in
/-- **The bonds across the boundary of `Ω_{n+1}` lie in `𝖸`** (Core, `def:step-regions`, as in the
proof of `lem:boundary-covariance`(i)): for a label formed by a step, a site of `Ω_{n+1}` and a site
outside it at the `ℓ^∞`-distance at most `L^{n+1}` both lie in `𝖸 = Λ_n \ Λ_{n+1}`.  The new
domain `Ω_{n+1}` is at the distance `8 M R_{n+1} a_{n+1}` from `Z_n = Λ_nᶜ`
(`distGE_Z_of_mem_newRegions`), and `Λ_{n+1} ⊆ Ω_{n+1}^{∼-2}` at the distance `2 M R_{n+1} a_{n+1}`
from the complement of `Ω_{n+1}`. -/
theorem mem_boundaryRegion_of_mem_step_Ω {ℓ₀ : Label C n} {hk : n < C.k}
    {σ : ℓ₀.StepChoice hk} {hLR : 27 < 8 * C.L * C.R (n + 1)} {x x' : Site C.size}
    (hx : x ∈ (ℓ₀.step σ hLR).Ω (n + 1)) (hx' : x' ∉ (ℓ₀.step σ hLR).Ω (n + 1))
    (hd : Blocks.dinf x x' ≤ C.L ^ (n + 1)) :
    x ∈ (ℓ₀.step σ hLR).boundaryRegion n ∧ x' ∈ (ℓ₀.step σ hLR).boundaryRegion n := by
  rw [step_Ω_succ] at hx hx'
  have hpos : 0 < C.L ^ (n + 1) := pow_pos C.L_pos _
  have hside : C.L ^ (n + 1) ≤ (C.r (n + 1) hk).side := by
    rw [C.r_side (j := n + 1) hk, CubeSystem.M, CubeSystem.R]
    exact Nat.le_mul_of_pos_left _ (Nat.mul_pos (pow_pos C.L_pos _) (pow_pos C.L_pos _))
  -- the sites near `Ω_{n+1}` lie in `Λ_n`
  have hΛ : ∀ z, Blocks.dinf x z ≤ C.L ^ (n + 1) → z ∈ (ℓ₀.step σ hLR).Λ n := fun z hz ↦ by
    rw [step_Λ_of_ne _ _ (by omega)]
    by_contra hzΛ
    have h := ℓ₀.distGE_Z_of_mem_newRegions σ.region.2 x hx z (mem_compl.2 hzΛ)
    have hs : 8 * C.M * C.R (n + 1) * C.L ^ (n + 1) = 8 * (C.r (n + 1) hk).side := by
      rw [C.r_side (j := n + 1) hk]; ring
    omega
  -- the sites near `Ω_{n+1}ᶜ` lie outside `Λ_{n+1}`
  have hΛ' : ∀ z, Blocks.dinf z x' ≤ C.L ^ (n + 1) → z ∉ (ℓ₀.step σ hLR).Λ (n + 1) :=
    fun z hz hzΛ ↦ by
      rw [step_Λ_succ] at hzΛ
      have hz2 : z ∈ (C.r (n + 1) hk).unionSites (Cubes.shrink 2 ↑σ.region) :=
        CubeGrid.unionSites_mono σ.newΛ_subset_shrink_two hzΛ
      have h := (C.r (n + 1) hk).distGE_unionSites (r := 2)
        (X := Cubes.shrink 2 ↑σ.region) (Y := (↑σ.region)ᶜ)
        (fun c hc c' hc' hn ↦ mem_compl.1 hc' (Cubes.mem_shrink.1 hc c' hn)) z hz2 x'
        (by rw [CubeGrid.unionSites_compl]; exact mem_compl.2 hx')
      omega
  exact ⟨mem_boundaryRegion.2 ⟨hΛ x (by simp), hΛ' x hd⟩,
    mem_boundaryRegion.2 ⟨hΛ x' hd, hΛ' x' (by simp)⟩⟩

/-! #### The set `𝖲` and the boundary field with values in `𝔤` -/

/-- **The set `𝖲` of the step to the order `n + 1`, as bonds of `T^{(n)}`** (Core,
`def:boundary-field`(ii)): the bonds whose records lie in `Label.boundaryBonds (n + 1)`, the
bonds of `𝖻^*(Ω_{n+1})` with an end in `S^{∼2}_{n+1}`. -/
def stepBoundaryBonds (ℓ : Label C ord) (n : ℕ) (hn : n + 1 ≤ C.k) :
    Set (Fin 4 × Site (C.cellNum n)) :=
  C.fineBond n (Nat.le_of_succ_le hn) ⁻¹' ℓ.boundaryBonds (n + 1)

/-- **The boundary field `𝐇^{(n)}(𝐔)` of a label with values in `𝔤`** (Core,
`def:boundary-field`(ii), (iii)), at the bonds of `T^{(n)}`: the projection onto `𝔤` of
`Label.stepBoundaryField` at the record of the bond.  On `𝖲` it is the field
`eq:covariant-boundary-field` where that lies in `𝔤` (`val_stepBoundaryFieldLie`), and `0`
off `𝖲`.  The projection `LieSpace.proj` is orthogonal for the Hilbert–Schmidt scalar product,
not contracting for the operator norm: a bound on the operator norm of `𝐇^{(n)}` passes to this
field where the value lies in `𝔤` (by `lem:logarithm`(ii), where the argument of the logarithm
is within `r_G` of `1`). -/
def stepBoundaryFieldLie (P : BoundaryParams C G) (ℓ : Label C ord) (n : ℕ) (hn : n + 1 ≤ C.k)
    (F : GField G C.size) (b : Fin 4 × Site (C.cellNum n)) : GaugeGroup.LieSpace P.hG :=
  GaugeGroup.LieSpace.proj P.hG
    (ℓ.stepBoundaryField P n hn F b.1 ((C.cells n (Nat.le_of_succ_le hn)).centre b.2))

variable {P : BoundaryParams C G} {ℓ : Label C ord} {n : ℕ} {hn : n + 1 ≤ C.k}

/-- **The boundary field with values in `𝔤` is `eq:covariant-boundary-field`** at a bond of `𝖲`
where the value of that field lies in `𝔤`. -/
theorem val_stepBoundaryFieldLie {F : GField G C.size} {b : Fin 4 × Site (C.cellNum n)}
    (hb : b ∈ ℓ.stepBoundaryBonds n hn)
    (hmem : ℓ.toDomainSeq.covariantBoundaryField P.toBoundaryNumbers (ℓ.boundaryRegion n) n hn F b
      ∈ G.lie) :
    GaugeGroup.LieSpace.val (ℓ.stepBoundaryFieldLie P n hn F b) =
      ℓ.toDomainSeq.covariantBoundaryField P.toBoundaryNumbers (ℓ.boundaryRegion n) n hn F b := by
  rw [stepBoundaryFieldLie, stepBoundaryField_fineBond hb, GaugeGroup.LieSpace.proj_eq_mk hmem,
    GaugeGroup.LieSpace.val_mk]

/-- The boundary field with values in `𝔤` vanishes off `𝖲`. -/
theorem stepBoundaryFieldLie_of_notMem {F : GField G C.size} {b : Fin 4 × Site (C.cellNum n)}
    (hb : b ∉ ℓ.stepBoundaryBonds n hn) : ℓ.stepBoundaryFieldLie P n hn F b = 0 := by
  rw [stepBoundaryFieldLie, stepBoundaryField_of_notMem hb, map_zero]

variable (P ℓ n hn) in
/-- **The boundary field with values in `𝔤` is a Borel function of the configuration.** -/
theorem measurable_stepBoundaryFieldLie : Measurable (ℓ.stepBoundaryFieldLie P n hn) := by
  refine measurable_pi_iff.2 fun b ↦ ?_
  have h := (GaugeGroup.LieSpace.projL P.hG).continuous.measurable.comp
    ((measurable_pi_apply ((C.cells n (Nat.le_of_succ_le hn)).centre b.2)).comp
      ((measurable_pi_apply b.1).comp (measurable_stepBoundaryField P ℓ n hn)))
  exact h

end Label

/-! ### The boundary fields of a formation -/

namespace Label.Formation

variable {C : CubeSystem} {G : GaugeGroup N} [CompactSpace G.carrier]

/-- **The bonds `𝖲_i` of a formed label** (Core, `def:other-terms`(ii)): for each index `i`, the
bonds of `def:boundary-field`(ii) of the step which formed the regions of the index `i`, by their
records; a step to the order `n + 1` sets `𝖲_{n+1}` to the bonds `Label.boundaryBonds (n + 1)` of
the label it forms, an operation keeps them, and the empty label has none. -/
def boundaryBonds : {n : ℕ} → {ℓ : Label C n} → ℓ.Formation → ℕ → Set (Fin 4 × Site C.size)
  | _, _, .zero => fun _ ↦ ∅
  | _, _, @Formation.step _ n ℓ f _ σ hLR =>
      Function.update f.boundaryBonds (n + 1) ((ℓ.step σ hLR).boundaryBonds (n + 1))
  | _, _, .operation f _ _ => f.boundaryBonds

variable (P : BoundaryParams C G)

/-- **The boundary fields `h_i = 𝐇^{(i-1)}(𝐔)` of a formed label** (Core, `def:other-terms`(ii),
last sentence; `eq:covariant-boundary-field`) at a configuration `𝐔` of `T^{(0)}`, by recursion on
the formation: a step from a label `ℓ` of the order `n` sets the field of the index `n + 1` to the
boundary field `Label.stepBoundaryField` of the label `ℓ.step σ` it forms (with the sets of that
label: `Λ_n`, `Λ_{n+1}`, `Ω_1, …, Ω_{n+1}`, `S_{n+1}`), an operation keeps the fields, and the
empty label has none.  In a density they are taken at the background (`CoreTerm.IsDensityTerm`). -/
def boundaryFields :
    {n : ℕ} → {ℓ : Label C n} → ℓ.Formation → GField G C.size → ScaleForms N C.size
  | _, _, .zero, _ => 0
  | _, _, @Formation.step _ n ℓ f hk σ hLR, F =>
      Function.update (boundaryFields f F) (n + 1) ((ℓ.step σ hLR).stepBoundaryField P n hk F)
  | _, _, .operation f _ _, F => boundaryFields f F

variable {P}

@[simp]
theorem boundaryBonds_zero (i : ℕ) : (Formation.zero (C := C)).boundaryBonds i = ∅ :=
  rfl

@[simp]
theorem boundaryBonds_step_self {n : ℕ} {ℓ : Label C n} (f : ℓ.Formation) (hk : n < C.k)
    (σ : ℓ.StepChoice hk) (hLR : 27 < 8 * C.L * C.R (n + 1)) :
    (f.step hk σ hLR).boundaryBonds (n + 1) = (ℓ.step σ hLR).boundaryBonds (n + 1) :=
  Function.update_self ..

theorem boundaryBonds_step_of_ne {n : ℕ} {ℓ : Label C n} (f : ℓ.Formation) (hk : n < C.k)
    (σ : ℓ.StepChoice hk) (hLR : 27 < 8 * C.L * C.R (n + 1)) {i : ℕ} (hi : i ≠ n + 1) :
    (f.step hk σ hLR).boundaryBonds i = f.boundaryBonds i :=
  Function.update_of_ne hi ..

@[simp]
theorem boundaryBonds_operation {n : ℕ} {ℓ : Label C n} (f : ℓ.Formation) (ρ : ℓ.RChoice)
    (hLR : 27 < C.L * C.R n) : (f.operation ρ hLR).boundaryBonds = f.boundaryBonds :=
  rfl

@[simp]
theorem boundaryFields_zero (F : GField G C.size) :
    (Formation.zero (C := C)).boundaryFields P F = 0 :=
  rfl

/-- A step to the order `n + 1` sets the boundary field of the index `n + 1`. -/
@[simp]
theorem boundaryFields_step_self {n : ℕ} {ℓ : Label C n} (f : ℓ.Formation) (hk : n < C.k)
    (σ : ℓ.StepChoice hk) (hLR : 27 < 8 * C.L * C.R (n + 1)) (F : GField G C.size) :
    (f.step hk σ hLR).boundaryFields P F (n + 1) =
      (ℓ.step σ hLR).stepBoundaryField P n hk F :=
  Function.update_self ..

/-- A step keeps the boundary fields of the other indices. -/
theorem boundaryFields_step_of_ne {n : ℕ} {ℓ : Label C n} (f : ℓ.Formation) (hk : n < C.k)
    (σ : ℓ.StepChoice hk) (hLR : 27 < 8 * C.L * C.R (n + 1)) (F : GField G C.size) {i : ℕ}
    (hi : i ≠ n + 1) : (f.step hk σ hLR).boundaryFields P F i = f.boundaryFields P F i :=
  Function.update_of_ne hi ..

/-- An operation keeps the boundary fields. -/
@[simp]
theorem boundaryFields_operation {n : ℕ} {ℓ : Label C n} (f : ℓ.Formation) (ρ : ℓ.RChoice)
    (hLR : 27 < C.L * C.R n) (F : GField G C.size) :
    (f.operation ρ hLR).boundaryFields P F = f.boundaryFields P F :=
  rfl

/-- **The boundary field of the index `i` vanishes off the bonds `𝖲_i`** of the step which formed
the regions of the index `i`: the terms read it there only (`def:other-terms`(ii)). -/
theorem boundaryFields_eq_zero_of_notMem {n : ℕ} {ℓ : Label C n} (f : ℓ.Formation)
    (F : GField G C.size) {i : ℕ} {μ : Fin 4} {x : Site C.size}
    (hx : (μ, x) ∉ f.boundaryBonds i) : f.boundaryFields P F i μ x = 0 := by
  induction f with
  | zero => rfl
  | @step n ℓ f hk σ hLR ih =>
    rcases eq_or_ne i (n + 1) with rfl | hi
    · rw [boundaryBonds_step_self] at hx
      rw [boundaryFields_step_self, Label.stepBoundaryField_of_notMem hx]
    · rw [boundaryBonds_step_of_ne _ _ _ _ hi] at hx
      rw [boundaryFields_step_of_ne _ _ _ _ _ hi, ih hx]
  | operation f ρ hLR ih => exact ih hx

/-- **The boundary fields of a formed label are a Borel function of the configuration**
(`Label.measurable_stepBoundaryField`, by induction on the formation). -/
@[fun_prop]
theorem measurable_boundaryFields {n : ℕ} {ℓ : Label C n} (f : ℓ.Formation) :
    Measurable (f.boundaryFields (G := G) P) := by
  induction f with
  | zero => exact measurable_const
  | @step n ℓ f hk σ hLR ih =>
    exact measurable_update'.comp (ih.prodMk ((ℓ.step σ hLR).measurable_stepBoundaryField P n hk))
  | operation f ρ hLR ih => exact ih

/-- The bonds `𝖲_i` of the indices above the order of the label are empty. -/
theorem boundaryBonds_of_lt {n : ℕ} {ℓ : Label C n} (f : ℓ.Formation) {i : ℕ} (hi : n < i) :
    f.boundaryBonds i = ∅ := by
  induction f generalizing i with
  | zero => rfl
  | @step n ℓ f hk σ hLR ih => rw [boundaryBonds_step_of_ne _ _ _ _ (by omega), ih (by omega)]
  | operation f ρ hLR ih => exact ih hi

/-- The boundary fields of the indices above the order of the label vanish. -/
theorem boundaryFields_of_lt {n : ℕ} {ℓ : Label C n} (f : ℓ.Formation) (F : GField G C.size)
    {i : ℕ} (hi : n < i) : f.boundaryFields P F i = 0 := by
  funext μ x
  exact f.boundaryFields_eq_zero_of_notMem F (by simp [f.boundaryBonds_of_lt hi])

end Label.Formation

end WilsonLoop

end CoreLean

end
