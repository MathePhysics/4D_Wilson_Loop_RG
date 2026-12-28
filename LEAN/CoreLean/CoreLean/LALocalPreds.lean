module

public import CoreLean.GridPerm
public import CoreLean.GridCellBase
public import CoreLean.WilsonLoop.Lattice.PlaqIn
public import Mathlib.Algebra.Group.ForwardDiff
public import Mathlib.Algebra.Lie.Semisimple.Basic
public import Mathlib.Algebra.Lie.TraceForm
public import Mathlib.Analysis.CStarAlgebra.Unitary.Connected
public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.Analysis.InnerProductSpace.NormDet
public import Mathlib.GroupTheory.GroupAction.Blocks
public import Mathlib.GroupTheory.SemidirectProduct
public import Mathlib.MeasureTheory.Measure.Complex
public import Mathlib.MeasureTheory.Measure.Haar.MulEquivHaarChar
public import Mathlib.MeasureTheory.Measure.Tilted
public import Mathlib.MeasureTheory.VectorMeasure.WithDensity

@[expose] public section

/-! # The bonds, plaquettes, and interior bonds of a set and of its image under a grid map

BALABAN_CORE.tex, proof of `prop:activity-locality`, "The pairs": the conditions of `def:pair-space` and
`def:local-divergence-form` are bounds "at the plaquettes, the bonds, and the sites of `X`". For `W ⊂ X̂` and a site
`x ∈ X̂`, a site `x + w` with `|w|_∞ ≤ 3` lies in `W` iff `τ(x) + σw` lies in `τ(W)` (`ofsW_iff`, from
`GridMap.ofs_mem_image_iff`); the corners of a plaquette at `x` or at `x − e_ν` and the ends of a bond at `x` are such
sites, so the bonds, the plaquettes, and the interior bonds of `W` at `x` are those of `τ(W)` at `τ(x)`
(`bondsOf_mapW_iff`, `plaqIn_ofs_mapW_iff`, `interior_mapW_iff`).
* `ofsW_iff`, `abs_offs_le_three`, `bondsOf_mapW_iff`, `plaqIn_ofs_mapW_iff`, `interior_mapW_iff`. -/

open Set
open scoped Classical Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace GridMaps

open Lattices WalkFamilies WalkBridge PartitionUnity WalkLocal Transports RetainedSmallField LatticePaths
  SequenceOperators

variable {T T' : SeqDom} {n : ℕ} {X₀ : Set (Site (SequenceAverages.N0 T))} (τ : GridMap T T' n X₀)
  (hN : 7 ≤ SequenceAverages.N0 T) (hN' : 7 ≤ SequenceAverages.N0 T') {W : Set (Site (SequenceAverages.N0 T))}
  (hW : W ⊆ X₀)

include hN hN' hW in
/-- **Sites at offsets of at most `3` from a site of `X̂`** lie in `W` iff the offset images lie in `τ(W)`. -/
lemma ofsW_iff {x : Site (SequenceAverages.N0 T)} (hx : x ∈ X₀) {w : Fin 4 → ℤ} (hw : ∀ i, |w i| ≤ 3) :
    ofs (τ.map x) (w ∘ τ.σ.symm) ∈ τ.map '' W ↔ ofs x w ∈ W :=
  τ.ofs_mem_image_iff hW hx (fun i => by have := hw i; omega) (fun i => by have := hw i; omega)

/-- The offsets of the corners of the plaquettes at `x + c e_κ` and of the ends of a bond are at most `3`. -/
lemma abs_offs_le_three (κ μ ν i : Fin 4) {c : ℤ} (hc : |c| ≤ 1) (a b : ℤ) (ha : |a| ≤ 1) (hb : |b| ≤ 1) :
    |((Pi.single κ c : Fin 4 → ℤ) + (Pi.single μ a : Fin 4 → ℤ) + (Pi.single ν b : Fin 4 → ℤ)) i| ≤ 3 := by
  rw [Pi.add_apply, Pi.add_apply]
  have h1 := abs_single_le_one κ i hc
  have h2 := abs_single_le_one μ i ha
  have h3 := abs_single_le_one ν i hb
  exact (abs_add_le _ _).trans (by linarith [abs_add_le ((Pi.single κ c : Fin 4 → ℤ) i) ((Pi.single μ a : Fin 4 → ℤ) i)])

include hN hN' hW in
/-- **The bonds of `W` at `x ∈ X̂` are those of `τ(W)` at `τ(x)`.** -/
lemma bondsOf_mapW_iff {x : Site (SequenceAverages.N0 T)} (hx : x ∈ X₀) (μ : Fin 4) :
    τ.map x ∈ bondsOf (τ.map '' W) (τ.σ μ) ↔ x ∈ bondsOf W μ := by
  show (τ.map x ∈ τ.map '' W ∧ τ.map x + unit _ (τ.σ μ) ∈ τ.map '' W) ↔ (x ∈ W ∧ x + unit _ μ ∈ W)
  rw [τ.injOn.mem_image_iff hW hx, add_unit_eq_ofs, add_unit_eq_ofs, ← single_comp_symm τ.σ μ 1,
    ofsW_iff τ hN hN' hW hx fun i => (abs_single_le_one μ i (by norm_num)).trans (by norm_num)]

include hN hN' hW in
/-- **The plaquettes of `W` at `x + c e_κ`, `|c| ≤ 1`, `x ∈ X̂`, are those of `τ(W)` at `τ(x) + c e_{σ(κ)}`,
in the permuted directions.** -/
lemma plaqIn_ofs_mapW_iff {x : Site (SequenceAverages.N0 T)} (hx : x ∈ X₀) (κ : Fin 4) {c : ℤ} (hc : |c| ≤ 1)
    (μ ν : Fin 4) :
    PlaqIn (τ.map '' W) (τ.σ μ) (τ.σ ν) (ofs (τ.map x) (Pi.single (τ.σ κ) c)) ↔
      PlaqIn W μ ν (ofs x (Pi.single κ c)) := by
  have e0 : ∀ {M : ℕ} [NeZero M] (κ μ ν : Fin 4) (y : Site M),
      ofs y (Pi.single κ c) = ofs y (Pi.single κ c + Pi.single μ 0 + Pi.single ν 0) := fun κ μ ν y => by simp
  have e1 : ∀ {M : ℕ} [NeZero M] (κ μ ν : Fin 4) (y : Site M),
      ofs y (Pi.single κ c) + unit M μ = ofs y (Pi.single κ c + Pi.single μ 1 + Pi.single ν 0) := fun κ μ ν y => by
    rw [ofs_add_single, ofs_add_single, one_smul, zero_smul, add_zero]
  have e2 : ∀ {M : ℕ} [NeZero M] (κ μ ν : Fin 4) (y : Site M),
      ofs y (Pi.single κ c) + unit M ν = ofs y (Pi.single κ c + Pi.single μ 0 + Pi.single ν 1) := fun κ μ ν y => by
    rw [ofs_add_single, ofs_add_single, one_smul, zero_smul, add_zero]
  have e3 : ∀ {M : ℕ} [NeZero M] (κ μ ν : Fin 4) (y : Site M),
      ofs y (Pi.single κ c) + unit M μ + unit M ν = ofs y (Pi.single κ c + Pi.single μ 1 + Pi.single ν 1) :=
    fun κ μ ν y => by rw [ofs_add_single, ofs_add_single, one_smul, one_smul]
  have es : ∀ a b : ℤ, ((Pi.single κ c : Fin 4 → ℤ) + (Pi.single μ a : Fin 4 → ℤ) + (Pi.single ν b : Fin 4 → ℤ)) ∘
      τ.σ.symm = (Pi.single (τ.σ κ) c : Fin 4 → ℤ) + (Pi.single (τ.σ μ) a : Fin 4 → ℤ) +
        (Pi.single (τ.σ ν) b : Fin 4 → ℤ) := fun a b => by
    rw [← single_comp_symm τ.σ κ c, ← single_comp_symm τ.σ μ a, ← single_comp_symm τ.σ ν b]; rfl
  have h := fun (a b : ℤ) (ha : |a| ≤ 1) (hb : |b| ≤ 1) =>
    (iff_of_eq (congrArg (fun v => ofs (τ.map x) v ∈ τ.map '' W) (es a b))).symm.trans
      (ofsW_iff τ hN hN' hW hx
        (w := (Pi.single κ c : Fin 4 → ℤ) + (Pi.single μ a : Fin 4 → ℤ) + (Pi.single ν b : Fin 4 → ℤ))
        fun i => abs_offs_le_three κ μ ν i hc a b ha hb)
  unfold PlaqIn
  rw [e3 (τ.σ κ), e1 (τ.σ κ), e2 (τ.σ κ), e0 (τ.σ κ) (τ.σ μ) (τ.σ ν), e3 κ, e1 κ, e2 κ, e0 κ μ ν, h 0 0 (by norm_num) (by norm_num), h 1 0 (by norm_num) (by norm_num),
    h 0 1 (by norm_num) (by norm_num), h 1 1 (by norm_num) (by norm_num)]

include hN hN' hW in
/-- **The interior bonds of `W` at `x ∈ X̂` are those of `τ(W)` at `τ(x)`.** -/
lemma interior_mapW_iff {x : Site (SequenceAverages.N0 T)} (hx : x ∈ X₀) (μ : Fin 4) :
    IsInteriorBond T' (τ.map '' W) (τ.σ μ) (τ.map x) ↔ IsInteriorBond T W μ x := by
  unfold IsInteriorBond
  rw [bondsOf_mapW_iff τ hN hN' hW hx μ]
  refine and_congr_right fun _ => Iff.trans (τ.σ.forall_congr_right (q := fun ν' => ν' ≠ τ.σ μ →
    PlaqIn (τ.map '' W) (τ.σ μ) ν' (τ.map x) ∧ PlaqIn (τ.map '' W) (τ.σ μ) ν' (τ.map x - unit _ ν'))).symm
    (forall_congr' fun ν => imp_congr τ.σ.injective.ne_iff ?_)
  have p0 := plaqIn_ofs_mapW_iff τ hN hN' hW hx ν (c := 0) (by norm_num) μ ν
  have p1 := plaqIn_ofs_mapW_iff τ hN hN' hW hx ν (c := -1) (by norm_num) μ ν
  simp only [Pi.single_zero, ofs_zero] at p0
  rw [← sub_unit_eq_ofs, ← sub_unit_eq_ofs] at p1
  rw [p0, p1]

end GridMaps
end CoreLean
