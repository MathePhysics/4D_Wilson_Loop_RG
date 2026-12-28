module

public import CoreLean.PairDirichletLayerGeometry
public import CoreLean.BlockFormBumpAverage
public import CoreLean.RelativeAverageG
public import CoreLean.SeqDomFine
public import CoreLean.WilsonLoop.Core.TopLayerScale
public import CoreLean.WilsonLoop.Lattice.ConfigCast

/-!
# The constraint field of a step on the layer `n` of a sequence

The proof of Core `lem:remainder-local` ("The parameters") localises the field with parameters of
`prop:parameter-field` at the constraint field `𝔟` which equals `a_n⁻¹B'` on the bonds of `𝖻(𝒪)` and
`0` on the other bonds of the layers of the old sequence.  The bonds of `𝖻(𝒪)` are bonds of
`T^{(n)}` in the layer `n` whose first ends lie in `Ω_n` (`lem:layer-bonds`(i)), the bonds on which
`lem:step-field`(i) allows `𝔟` to be supported.  This file places a `1`-form `B'` of `T^{(n)}` on
those bonds of the layers of any sequence of domains `T`, for a selection `E` of bonds of
`T^{(n)}`, with the units of `prop:parameter-field`.

## Main definitions

* `SequenceIndex.LBond.levelBond`: a bond `(j, y, μ)` of the layers read as the bond
  `(μ, crd n y)` of `T^{(n)}`.
* `SequenceIndex.LBond.IsLevelRow`: `c` is a bond of the layer `n` with first end in `Ω_n` and
  bond of `T^{(n)}` in `E`.
* `Lattices.SeqDom.localisationRows`: the constraint field `c ↦ a_c⁻¹ π(B'(c))` on these bonds and
  `0` on the others, complex linear in `B'` on all matrix-valued forms.

## Main statements

* `localisationRows_of_mem_lieC`: on `𝔤^c`-valued forms the rows are `a_n⁻¹B'` on the selected
  bonds.
* `ac_mul_norm_localisationRows_le`: `a_c ‖𝔟(c)‖ ≤ √N ‖B'‖_∞` (Core `lem:norms`).
* `localisationRows_apply_congr`: the row at `c` reads `B'` at the bond `levelBond c` only.
* `scale_eq_and_sc_eq_of_localisationRows_ne_zero`: if `Ω_{n+1} = ∅`, a nonzero row has the scale
  `n` and its initial centre has the scale `n`, the hypothesis of `lem:step-field`(i)
  (`WalkFamilies.step_field_i`).

## Implementation notes

The projection `π` is the orthogonal projection onto `𝔤^c` (`piProj`); it is the identity on
`𝔤^c`, and its operator norm on the matrices with the operator norm is at most `√N`.  Upstream's
`RetainedUnit.constraintRowL` is the map `Λ` of the old sequence of a step without selection and
without projection; upstream obtains the support on `𝖻(𝒪)` from the support of `B'`
(`RetainedUnit.rowsQ_support`).  On a full sequence (`Lattices.SeqDom.IsFull`) every bond of the
layers has the scale `n` and its first end in `Ω_n = 𝕋`
(`CoreLean.WilsonLoop.Core.StepLocalisationRows`).

## References

* Core `def:step-setting`, `eq:layers`, `lem:layer-bonds`, `lem:norms`, `prop:parameter-field`,
  `lem:step-field`, the proof of `lem:remainder-local` ("The parameters").
* [WL] `sec:localisation-expansion` (b), (c).
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

open Lattices SequenceAverages MultiscaleAverages

namespace SequenceIndex.LBond

variable {T : SeqDom} {n l : ℕ} (hl : nn (hS T) T.mT T.k n = l)

/-- **The bond of `T^{(n)}` of a bond of the layers** (Core `eq:layers`): the bond `(j, y, μ)` read
as the bond `(μ, crd n y)` of `T^{(n)}`, on the sites `Site l` of a lattice of the same side.  It is
the bond itself when `j = n`. -/
def levelBond (c : LBond T) : Fin 4 × Site l :=
  (c.1.2.2, Site.cast hl (crd T n c.1.2.1))

@[simp]
theorem levelBond_fst (c : LBond T) : (c.levelBond hl).1 = c.1.2.2 :=
  rfl

@[simp]
theorem levelBond_snd (c : LBond T) : (c.levelBond hl).2 = Site.cast hl (crd T n c.1.2.1) :=
  rfl

variable (E : Finset (Fin 4 × Site l))

/-- **The bonds which carry the constraint field** (Core `lem:step-field`(i), the proof of
`lem:remainder-local`): `c` is a bond of the layer `n`, its first end lies in `Ω_n`, and its bond of
`T^{(n)}` lies in the selection `E`. -/
def IsLevelRow (c : LBond T) : Prop :=
  c.scale = n ∧ c.1.2.1 ∈ T.Ω n ∧ c.levelBond hl ∈ E

/-- **A bond of the layer `n` with first end in `Ω_n` has its initial centre at the scale `n`** when
`Ω_{n+1} = ∅` (Core `eq:layers`): the first end is a point of the last domain. -/
theorem sc_layerInitialCenter_eq {c : LBond T}
    (hc : c.1.2.1 ∈ T.Ω n) (hΩ : T.Ω (n + 1) = ∅) :
    T.toDomSeq.sc (WalkLocal.layerInitialCenter c).1 = n := by
  change T.toDomSeq.sc (SmallFieldBlocks.bc T.toDomSeq _) = n
  rw [SmallFieldBlocks.sc_bc]
  refine T.toDomSeq.sc_eq_of_mem_of_succ_eq_empty ?_ ?_
  · rw [SeqDom.mem_toDomSeq_Ω, BlockFormDirichlet.LayerBump.ef_initialFine]
    exact hc
  · ext x
    simp only [Set.mem_empty_iff_false, iff_false]
    rw [SeqDom.mem_toDomSeq_Ω, hΩ]
    exact Set.notMem_empty _

end SequenceIndex.LBond

namespace Lattices.SeqDom

open SequenceIndex

variable {N l : ℕ} [NeZero l] {G : GaugeGroup N} (T : SeqDom) (hG : G.LieInput) {n : ℕ}
  (hl : nn (hS T) T.mT T.k n = l) (E : Finset (Fin 4 × Site l))

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

open Classical in
/-- **The constraint field of a form of `T^{(n)}` on the layers of `T`** (Core, the proof of
`lem:remainder-local`, "The parameters"; [WL] `sec:localisation-expansion`): the value
`a_c⁻¹ π(B'(c))` at a bond `c` of the layer `n` with first end in `Ω_n` and bond in `E`
(`LBond.IsLevelRow`), and `0` at the other bonds of the layers.  The orthogonal projection `π` onto
`𝔤^c` extends the map to all matrix-valued forms (Core `lem:norms`). -/
def localisationRows : Form1 N l →L[ℂ] (LBond T → Mat) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun B c ↦
        if c.IsLevelRow hl E then (c.ac : ℂ)⁻¹ • piProj hG (B (c.levelBond hl).1 (c.levelBond hl).2)
        else 0
      map_add' := fun B B' ↦ funext fun c ↦ by
        simp only [Pi.add_apply, proj_add, smul_add]
        split_ifs <;> simp
      map_smul' := fun z B ↦ funext fun c ↦ by
        simp only [Pi.smul_apply, RingHom.id_apply, proj_smul]
        split_ifs <;> simp [smul_comm z] }

open Classical in
theorem localisationRows_apply (B : Form1 N l) (c : LBond T) :
    T.localisationRows hG hl E B c =
      if c.IsLevelRow hl E then
        (c.ac : ℂ)⁻¹ • piProj hG (B (c.levelBond hl).1 (c.levelBond hl).2)
      else 0 :=
  rfl

variable {T hG hl E}

theorem localisationRows_apply_of_isLevelRow (B : Form1 N l) {c : LBond T}
    (hc : c.IsLevelRow hl E) :
    T.localisationRows hG hl E B c =
      (c.ac : ℂ)⁻¹ • piProj hG (B (c.levelBond hl).1 (c.levelBond hl).2) := by
  rw [localisationRows_apply, ite_eq_left hc]

theorem localisationRows_apply_of_not_isLevelRow (B : Form1 N l) {c : LBond T}
    (hc : ¬c.IsLevelRow hl E) : T.localisationRows hG hl E B c = 0 := by
  rw [localisationRows_apply, ite_eq_right hc]

/-- **On `𝔤^c`-valued forms the row is `a_n⁻¹B'`** on the selected bonds of the layer `n` and `0`
elsewhere ([WL] `sec:localisation-expansion`, Core `lem:remainder-local`). -/
theorem localisationRows_of_mem_lieC [NeZero N] (B : Form1 N l) (hB : ∀ μ x, B μ x ∈ G.lieC)
    {c : LBond T} (hc : c.IsLevelRow hl E) :
    T.localisationRows hG hl E B c =
      (sp T.L T.k n : ℂ)⁻¹ • B (c.levelBond hl).1 (c.levelBond hl).2 := by
  rw [localisationRows_apply_of_isLevelRow B hc, RelativeAverage.piProj_self hG (hB _ _), LBond.ac,
    show c.1.1 = n from hc.1]

variable (hG hl E) in
/-- Every row lies in `𝔤^c`, as Core `prop:parameter-field`(iii) asks of `𝔟`. -/
theorem localisationRows_mem (B : Form1 N l) (c : LBond T) :
    T.localisationRows hG hl E B c ∈ G.lieC := by
  rw [localisationRows_apply]
  split_ifs
  · exact (G.lieCSubmodule hG).smul_mem _ (proj_mem hG _)
  · exact (G.lieCSubmodule hG).zero_mem

variable (hG hl E) in
/-- **The weight of a row cancels the change of units** (Core `lem:step-field`(i), `lem:norms`):
`a_c ‖𝔟(c)‖ ≤ √N ‖B'‖_∞`; the factor `√N` is the cost of the projection on all matrices. -/
theorem ac_mul_norm_localisationRows_le [NeZero N] (B : Form1 N l) (c : LBond T) :
    c.ac * ‖T.localisationRows hG hl E B c‖ ≤ Real.sqrt N * ‖B‖ := by
  rw [localisationRows_apply]
  split_ifs
  · rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos c.ac_pos,
      ← mul_assoc, mul_inv_cancel₀ c.ac_pos.ne', one_mul]
    exact (opNorm_proj_le hG _).trans (mul_le_mul_of_nonneg_left
      ((norm_le_pi_norm _ _).trans (norm_le_pi_norm _ _)) (Real.sqrt_nonneg _))
  · rw [norm_zero, mul_zero]
    positivity

/-- **On `𝔤^c`-valued forms the weight of a row cancels the change of units exactly**:
`a_c ‖𝔟(c)‖ ≤ ‖B'‖_∞`, without the cost `√N` of the projection (Core `lem:step-field`(i), the
units of `‖𝔟‖_{∞,(-1)}`; `lem:norms`(iv), `π` is the identity on `𝔤^c`). -/
theorem ac_mul_norm_localisationRows_le_of_mem_lieC [NeZero N] {B : Form1 N l}
    (hB : ∀ μ x, B μ x ∈ G.lieC) (c : LBond T) :
    c.ac * ‖T.localisationRows hG hl E B c‖ ≤ ‖B‖ := by
  by_cases hc : c.IsLevelRow hl E
  · rw [localisationRows_apply_of_isLevelRow B hc, RelativeAverage.piProj_self hG (hB _ _),
      norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos c.ac_pos,
      ← mul_assoc, mul_inv_cancel₀ c.ac_pos.ne', one_mul]
    exact (norm_le_pi_norm _ _).trans (norm_le_pi_norm _ _)
  · rw [localisationRows_apply_of_not_isLevelRow B hc, norm_zero, mul_zero]
    exact norm_nonneg _

/-- **The row at `c` reads the form at the bond `levelBond c` only.** -/
theorem localisationRows_apply_congr {B B' : Form1 N l} {c : LBond T}
    (h : c.IsLevelRow hl E →
      B (c.levelBond hl).1 (c.levelBond hl).2 = B' (c.levelBond hl).1 (c.levelBond hl).2) :
    T.localisationRows hG hl E B c = T.localisationRows hG hl E B' c := by
  by_cases hc : c.IsLevelRow hl E
  · rw [localisationRows_apply_of_isLevelRow B hc, localisationRows_apply_of_isLevelRow B' hc,
      h hc]
  · rw [localisationRows_apply_of_not_isLevelRow B hc,
      localisationRows_apply_of_not_isLevelRow B' hc]

/-- **The rows read the form on `E` only** ([WL] `sec:localisation-expansion`). -/
theorem localisationRows_congr {B B' : Form1 N l} (h : ∀ b ∈ E, B b.1 b.2 = B' b.1 b.2) :
    T.localisationRows hG hl E B = T.localisationRows hG hl E B' :=
  funext fun _ ↦ localisationRows_apply_congr fun hc ↦ h _ hc.2.2

/-- **A nonzero row lies on the layer `n`, with its initial centre at the scale `n`**, when
`Ω_{n+1} = ∅`: the hypothesis on `𝔟` of Core `lem:step-field`(i) (`WalkFamilies.step_field_i`). -/
theorem scale_eq_and_sc_eq_of_localisationRows_ne_zero (hΩ : T.Ω (n + 1) = ∅) {B : Form1 N l}
    {c : LBond T} (h : T.localisationRows hG hl E B c ≠ 0) :
    c.scale = n ∧ T.toDomSeq.sc (WalkLocal.layerInitialCenter c).1 = n := by
  by_cases hc : c.IsLevelRow hl E
  · exact ⟨hc.1, LBond.sc_layerInitialCenter_eq hc.2.1 hΩ⟩
  · exact absurd (localisationRows_apply_of_not_isLevelRow B hc) h

end Lattices.SeqDom

end CoreLean
