module

public import CoreLean.GridCellBase
public import CoreLean.BGA5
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

/-! # The boxes of the condition (i) of the space of pairs in a union of cubes

BALABAN_CORE.tex, proof of `prop:activity-locality`, "The pairs": "The boxes of (i) are boxes of `ℝ⁴`". A box of the
condition (i) is a union of the closed cells of the preimage of `π_j`, of the odd side `w = L^{m_M + j}` fine
spacings, centred at fine sites; its boundary lies on the half-integer fine coordinates. So for a union `X` of cubes of
a side `(2h + 1)a₀` centred at fine sites the box projects into `X` iff its fine sites do (`coverBox_sub_iff`): a point
of the box is within `a₀/2` of a fine site of the box (the rounding of its coordinates, clamped to the box), and the
fine sites of a cube of `X` lie within `ha₀` of its centre.
* `odd_half_cast`, `coverBox_sub_iff`. -/

open Set
open scoped Classical Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace GridMaps

open Lattices WalkFamilies SequenceAverages RetainedSmallField SequenceIndex LatticePaths RetainedGauge
  RetainedVariational

variable (S : SeqDom)

/-- **A box of cells of odd side projects into a union of cubes iff its fine sites do.** -/
theorem coverBox_sub_iff {h : ℕ} {C : Set (Tor (ellT S.L S.mT))}
    (hC : C ⊆ Lat (ellT S.L S.mT) (((2 * h + 1 : ℕ) : ℝ) * SequenceAverages.a0 S)) (B : CoverGridBox) {w : ℕ}
    (hw : Odd w) :
    (∀ z ∈ minimalOrbitCoverBox (SequenceAverages.a0 S) B w 0,
        minimalOrbitCoverProjection S z ∈ cubesOf S (((2 * h + 1 : ℕ) : ℝ) * SequenceAverages.a0 S) C) ↔
      ∀ x ∈ B.fineSites w 0, S.ef (reduceCover (SequenceAverages.N0 S) x) ∈
        cubesOf S (((2 * h + 1 : ℕ) : ℝ) * SequenceAverages.a0 S) C := by
  have ha := CoreLean.SequenceAverages.a0_pos S
  obtain ⟨k, rfl⟩ := hw
  have hk2 : (2 * k + 1) / 2 = k := by omega
  -- the point of the torus of a fine site of the cover
  have hproj : ∀ x : CoverSite, minimalOrbitCoverProjection S (fun μ => SequenceAverages.a0 S * (x μ : ℝ)) =
      S.ef (reduceCover (SequenceAverages.N0 S) x) := fun x => by
    funext μ
    show ((SequenceAverages.a0 S * (x μ : ℝ) : ℝ) : AddCircle (ellT S.L S.mT)) = S.ef (projZ S x) μ
    rw [ef_proj]
    congr 1
    show eta S.L S.k * _ = _
    ring
  constructor
  · intro H x hx
    rw [← hproj]
    refine H _ fun μ => ?_
    obtain ⟨h1, h2⟩ := hx μ
    rw [hk2] at h1 h2
    have r1 : ((2 * k + 1 : ℤ) * B.firstCell μ - k : ℤ) ≤ x μ := by push_cast at h1; linarith only [h1]
    have r2 : x μ ≤ ((2 * k + 1 : ℤ) * (B.firstCell μ + B.cells μ - 1) + k : ℤ) := by
      push_cast at h2; linarith only [h2]
    have r1' : (2 * (k : ℝ) + 1) * (B.firstCell μ : ℝ) - k ≤ (x μ : ℝ) := by exact_mod_cast r1
    have r2' : (x μ : ℝ) ≤ (2 * (k : ℝ) + 1) * ((B.firstCell μ : ℝ) + (B.cells μ : ℝ) - 1) + k := by
      exact_mod_cast r2
    constructor
    · refine mul_le_mul_of_nonneg_left ?_ ha.le
      push_cast; linarith only [r1']
    · refine mul_le_mul_of_nonneg_left ?_ ha.le
      push_cast; linarith only [r2']
  · intro H z hz
    -- the integer bounds of the box and the rounding, clamped
    set m : Fin 4 → ℤ := fun μ => (2 * k + 1 : ℤ) * B.firstCell μ - k with hm
    set M : Fin 4 → ℤ := fun μ => (2 * k + 1 : ℤ) * (B.firstCell μ + B.cells μ - 1) + k with hM
    have hu : ∀ μ, ((m μ : ℤ) : ℝ) - 1 / 2 ≤ z μ / SequenceAverages.a0 S ∧
        z μ / SequenceAverages.a0 S ≤ ((M μ : ℤ) : ℝ) + 1 / 2 := fun μ => by
      obtain ⟨h1, h2⟩ := hz μ
      push_cast at h1 h2
      constructor
      · rw [le_div_iff₀ ha]; simp only [hm]; push_cast; linarith only [h1]
      · rw [div_le_iff₀ ha]; simp only [hM]; push_cast; linarith only [h2]
    set p : CoverSite := fun μ => min ⌊z μ / SequenceAverages.a0 S + 1 / 2⌋ (M μ) with hp
    have hpb : ∀ μ, m μ ≤ p μ ∧ p μ ≤ M μ ∧ |z μ / SequenceAverages.a0 S - (p μ : ℝ)| ≤ 1 / 2 := fun μ => by
      obtain ⟨u1, u2⟩ := hu μ
      have f1 := Int.floor_le (z μ / SequenceAverages.a0 S + 1 / 2)
      have f2 := Int.lt_floor_add_one (z μ / SequenceAverages.a0 S + 1 / 2)
      have fm : m μ ≤ ⌊z μ / SequenceAverages.a0 S + 1 / 2⌋ := Int.le_floor.2 (by linarith only [u1])
      simp only [hp]
      have hmM : m μ ≤ M μ := by
        have hc : (0 : ℤ) ≤ (2 * k + 1 : ℤ) * ((B.cells μ : ℤ) - 1) :=
          mul_nonneg (by positivity) (by have := B.cells_pos μ; omega)
        simp only [hm, hM]; linarith only [hc]
      refine ⟨le_min fm hmM, min_le_right _ _, ?_⟩
      rcases le_total ⌊z μ / SequenceAverages.a0 S + 1 / 2⌋ (M μ) with hle | hle
      · rw [min_eq_left hle, abs_le]; constructor <;> linarith only [f1, f2]
      · rw [min_eq_right hle, abs_le]
        have : ((M μ : ℤ) : ℝ) ≤ ((⌊z μ / SequenceAverages.a0 S + 1 / 2⌋ : ℤ) : ℝ) := by exact_mod_cast hle
        constructor <;> linarith only [this, f1, u2]
    have hpX := H p fun μ => by
      obtain ⟨b1, b2, -⟩ := hpb μ
      show _ ∧ _
      rw [hk2]
      exact ⟨by simp only [hm] at b1; push_cast; omega, by simp only [hM] at b2; push_cast; omega⟩
    simp only [cubesOf, mem_iUnion] at hpX ⊢
    obtain ⟨c, hc, hpc⟩ := hpX
    refine ⟨c, hc, ?_⟩
    rw [mem_cell] at hpc ⊢
    have hd : ‖S.ef (reduceCover (SequenceAverages.N0 S) p) - c‖ ≤ h * SequenceAverages.a0 S := by
      rw [norm_ef_sub_lat (hC hc)] at hpc ⊢
      have h1 : (Blocks.dinf (reduceCover (SequenceAverages.N0 S) p) (crd S 0 c) : ℝ) < h + 1 := by
        have : (Blocks.dinf (reduceCover (SequenceAverages.N0 S) p) (crd S 0 c) : ℝ) * SequenceAverages.a0 S <
            (h + 1) * SequenceAverages.a0 S := by
          push_cast at hpc; linarith only [hpc, ha]
        exact lt_of_mul_lt_mul_right this ha.le
      have h2 : Blocks.dinf (reduceCover (SequenceAverages.N0 S) p) (crd S 0 c) ≤ h := by
        exact_mod_cast Nat.lt_succ_iff.1 (by exact_mod_cast h1)
      have h3 : (Blocks.dinf (reduceCover (SequenceAverages.N0 S) p) (crd S 0 c) : ℝ) ≤ h := by exact_mod_cast h2
      exact mul_le_mul_of_nonneg_right h3 ha.le
    have hz' : ‖minimalOrbitCoverProjection S z - S.ef (reduceCover (SequenceAverages.N0 S) p)‖ ≤
        SequenceAverages.a0 S / 2 := by
      rw [← hproj]
      refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun μ => ?_
      show ‖((z μ : ℝ) : AddCircle (ellT S.L S.mT)) - ((SequenceAverages.a0 S * (p μ : ℝ) : ℝ) :
        AddCircle (ellT S.L S.mT))‖ ≤ _
      rw [← AddCircle.coe_sub]
      refine QuotientAddGroup.norm_mk_le_norm.trans ?_
      obtain ⟨-, -, hpz⟩ := hpb μ
      rw [Real.norm_eq_abs]
      have e : z μ - SequenceAverages.a0 S * (p μ : ℝ) =
          SequenceAverages.a0 S * (z μ / SequenceAverages.a0 S - (p μ : ℝ)) := by field_simp
      rw [e, abs_mul, abs_of_pos ha]
      exact (mul_le_mul_of_nonneg_left hpz ha.le).trans (le_of_eq (by ring))
    calc ‖minimalOrbitCoverProjection S z - c‖
        = ‖(minimalOrbitCoverProjection S z - S.ef (reduceCover (SequenceAverages.N0 S) p)) +
            (S.ef (reduceCover (SequenceAverages.N0 S) p) - c)‖ := by congr 1; abel
      _ ≤ SequenceAverages.a0 S / 2 + h * SequenceAverages.a0 S := (norm_add_le _ _).trans (add_le_add hz' hd)
      _ = ((2 * h + 1 : ℕ) : ℝ) * SequenceAverages.a0 S / 2 := by push_cast; ring

end GridMaps
end CoreLean
