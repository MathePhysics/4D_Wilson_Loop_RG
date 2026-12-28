module

public import CoreLean.RetainedTripleSetStatement
public import Mathlib.Tactic.Monotonicity.Lemmas
public import HaarChartDensity
public import HaarChartDensity.ChangeOfVariables
public import Mathlib.Algebra.Order.Archimedean.Real.Hom
public import Mathlib.MeasureTheory.Integral.TorusIntegral
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.RingTheory.Etale.Weakly
public import Mathlib.RingTheory.PicardGroup
public import Mathlib.Topology.Algebra.Star.Unitary

@[expose] public section

/-!
# `prop:parameter-field`(iv): the geometry of a component

`LocGeom Z C`: the points within distance `4` of a point of `Z` lie on its side of `C`, the cubes of the rows lie on
the side of their initial points, and the cubes of the points of the enlargements of `Z ∩ C` and `Z \ C` lie on their
sides. It is symmetric in `C` and its complement (`LocGeom.compl`), and it gives the separation of `Z ∩ C` and `Z \ C`
(`LocGeom.sep`), the bonds of `Z` not leaving `C` (`LocGeom.zc`), and the separation of the bonds of the glued forms
(`LocGeom.bond`).
-/

open scoped Classical Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkLocal SequenceOperators ConcretePairing PairConcrete
  MultiscaleAverages Filter Topology

variable {N : ℕ} [NeZero N] {S : SeqDom} {G : GaugeGroup N}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Cfg" => Config N (SequenceAverages.N0 S)
local notation "Torus" => Tor (ellT S.L S.mT)

/-- **The geometry of a component** `C` of the support `Z`. -/
structure LocGeom (Z C : Set Torus) : Prop where
  nbhd : ∀ x : Fine, S.ef x ∈ Z → ∀ w : Fine, Blocks.dinf w x ≤ 4 → (S.ef w ∈ C ↔ S.ef x ∈ C)
  cubeP : ∀ b : retainedTripleSetRows (S := S) Z, b.val.val.2.1 ∈ C →
    ∀ z : Fine, S.ef z ∈ retainedTripleSetCube b.val.val.2.1 → S.ef z ∈ C
  cubeQ : ∀ b : retainedTripleSetRows (S := S) Z, b.val.val.2.1 ∉ C →
    ∀ z : Fine, S.ef z ∈ retainedTripleSetCube b.val.val.2.1 → S.ef z ∉ C
  encP : ∀ x ∈ retainedTripleSetEnlargement (S := S) (Z ∩ C), ∀ z : Fine, S.ef z ∈ retainedTripleSetCube x → S.ef z ∈ C
  encQ : ∀ x ∈ retainedTripleSetEnlargement (S := S) (Z ∩ Cᶜ), ∀ z : Fine, S.ef z ∈ retainedTripleSetCube x →
    S.ef z ∉ C

omit [NeZero N] in
theorem LocGeom.compl {Z C : Set Torus} (h : LocGeom (S := S) Z C) : LocGeom (S := S) Z Cᶜ where
  nbhd x hx w hw := by
    have := h.nbhd x hx w hw
    simp only [Set.mem_compl_iff]; exact not_congr this
  cubeP b hb z hz := h.cubeQ b hb z hz
  cubeQ b hb z hz := by
    have hb' : b.val.val.2.1 ∈ C := by simpa using hb
    simpa using h.cubeP b hb' z hz
  encP := h.encQ
  encQ x hx z hz := by
    rw [compl_compl] at hx
    simpa using h.encP x hx z hz

omit [NeZero N] in
theorem LocGeom.sep {Z C : Set Torus} (h : LocGeom (S := S) Z C) :
    ∀ x w : Fine, (S.ef x ∈ Z ∧ S.ef x ∈ C) → (S.ef w ∈ Z ∧ S.ef w ∉ C) → 4 < Blocks.dinf w x := by
  intro x w hx hw
  by_contra hle
  push Not at hle
  exact hw.2 ((h.nbhd x hx.1 w hle).2 hx.2)

omit [NeZero N] in
theorem LocGeom.zc {Z C : Set Torus} (h : LocGeom (S := S) Z C) :
    ∀ (x : Fine) (μ : Fin 4), S.ef x ∈ Z → S.ef (x + unit _ μ) ∈ Z → S.ef x ∈ C → S.ef (x + unit _ μ) ∈ C :=
  fun x μ hx _ hxC => (h.nbhd x hx _ ((dinf_add_unit x μ).trans (by norm_num))).2 hxC

omit [NeZero N] in
theorem LocGeom.bond {Z C : Set Torus} (h : LocGeom (S := S) Z C) :
    ∀ (x : Fine) (i : Fin 4), (S.ef x ∈ C ↔ S.ef (x + unit _ i) ∈ C) ∨ (S.ef x ∉ Z ∧ S.ef (x + unit _ i) ∉ Z) := by
  intro x i
  by_cases hx : S.ef x ∈ Z
  · left; exact (h.nbhd x hx _ ((dinf_add_unit x i).trans (by norm_num))).symm
  · by_cases hxi : S.ef (x + unit _ i) ∈ Z
    · left
      have hd : Blocks.dinf x (x + unit _ i) ≤ 4 := by
        rw [Blocks.dinf_comm]; exact (dinf_add_unit x i).trans (by norm_num)
      exact h.nbhd _ hxi x hd
    · right; exact ⟨hx, hxi⟩

omit [NeZero N] in
/-- Near a point of `Z ∩ C` the configurations agree if they agree on the bonds of `C`. -/
theorem LocGeom.near {Z C : Set Torus} (h : LocGeom (S := S) Z C) (V V' : Cfg)
    (hV : ∀ i x, S.ef x ∈ C → S.ef (x + unit _ i) ∈ C → V' i x = V i x) :
    ∀ x : Fine, (S.ef x ∈ Z ∧ S.ef x ∈ C) → ∀ κ z, Blocks.dinf z x ≤ 2 → V κ z = V' κ z := by
  intro x hx κ z hz
  have h1 := (h.nbhd x hx.1 z (hz.trans (by norm_num))).2 hx.2
  have hz' : Blocks.dinf (z + unit _ κ) x ≤ 4 := by
    have ht := Blocks.dinf_triangle (z + unit _ κ) z x
    have := dinf_add_unit z κ
    omega
  have h2 := (h.nbhd x hx.1 _ hz').2 hx.2
  exact (hV κ z h1 h2).symm

end WalkFamilies
end CoreLean
