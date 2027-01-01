module

public import CoreLean.LAVIs
public import CoreLean.MovedPlaquette
public import CoreLean.WilsonLoop.Core.MoveOperators

/-!
# The bounds of a gauge field after a small real move

Let `U` be a gauge field with the bounds `eq:base-setting` on a set `Z`, and let `A` be a form with
values in `𝔤` with a small norm of the background field.  Then the configuration `(e^{ia₀A}U)^w`
has these bounds on `Z`, with a constant which is a multiple of the constant of `U` and the norm of
`A`.  In Core, `lem:complex-minimisers` this gives the bounds of the minimiser at real data near
the data of the centre.

## Main statements

* `CoreLean.RetainedVariational.retainedBaseFieldBounds_moveC`: the bounds of `e^{ia₀A}U`.
* `CoreLean.RetainedVariational.retainedBaseFieldBounds_constraintChartMove`: those of
  `(e^{ia₀A}U)^w`.

## References

* Core `lem:complex-minimisers`, `cor:moved-plaquette`, `eq:current-expansion`, `eq:base-setting`.
-/

@[expose] public section

noncomputable section

namespace CoreLean.RetainedVariational

open Lattices SeqDom SequenceIndex SequenceAverages SequenceOperators PairConcrete WalkLocal
  LatticePaths RetainedSmallField BlockHolonomies RetainedGauge
open scoped Matrix.Norms.L2Operator

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {S : SeqDom}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Fine" => Site (SequenceAverages.N0 S)

/-- **The bounds of a gauge field after a small real move** (Core, `cor:moved-plaquette` and
`eq:current-expansion`). -/
theorem retainedBaseFieldBounds_moveC (hG : G.LieInput) (hcx : G.carrier ≤ G.complexified)
    (hRM : S.L ≤ S.R * S.L ^ S.mM) (hL : 2 ≤ S.L) {Z : Set (Site (SequenceAverages.N0 S))}
    {U : Config N (SequenceAverages.N0 S)} (hU : LatticeKappa.IsGField G U) {α s : ℝ} (hα : 0 ≤ α)
    (hαs : α ≤ 1 / (512 * Real.sqrt N)) (hs₀ : 0 ≤ s) (hss : s ≤ 1 / (512 * Real.sqrt N))
    (hB : RetainedBaseFieldBounds (S := S) hG Z U α) {A : Form1 N (SequenceAverages.N0 S)}
    (hA : ∀ μ x, A μ x ∈ G.lie) (hAs : backgroundFieldNorm U A ≤ s) :
    RetainedBaseFieldBounds (S := S) hG Z (AverageHolo.moveC U (aC S • A))
      ((S.L : ℝ) ^ 3 * (α + (10 + 2560 * N) * s)) := by
  have hN₁ : (1 : ℝ) ≤ Real.sqrt N := Real.one_le_sqrt.2 (by exact_mod_cast NeZero.one_le)
  have hN₀ : (0 : ℝ) < Real.sqrt N := one_pos.trans_le hN₁
  have hL₁ : (1 : ℝ) ≤ (S.L : ℝ) ^ 3 := one_le_pow₀ (by exact_mod_cast S.Lpos)
  have h48 : 1 / (512 * Real.sqrt N) ≤ 1 / (48 * Real.sqrt N) :=
    one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_right (by norm_num) hN₀.le)
  have hαN : Real.sqrt N * α ≤ 1 / 512 := by
    refine (mul_le_mul_of_nonneg_left hαs hN₀.le).trans_eq ?_
    field_simp
  have hs₁ : s ≤ 1 / 512 :=
    hss.trans (one_div_le_one_div_of_le (by norm_num) (le_mul_of_one_le_right (by norm_num) hN₁))
  -- the unit of a site of `Ω_j` is at least that of `Ω_j`
  have hunit {j : ℕ} {z : Fine} (hz : z ∈ S.toDomSeq.Ω j) :
      sp S.L S.k j ≤ vectorBlockSpacing S z := by
    rw [WalkFamilies.vectorBlockSpacing_eq_sp]
    exact S.sp_mono ((S.toDomSeq.mem_iff z j).1 hz)
  intro j hj
  have hsp := Lattices.sp_pos S.Lpos (k := S.k) j
  have hsp₀ : SequenceAverages.a0 S ≤ sp S.L S.k j := by
    have h := S.sp_mono (Nat.zero_le j)
    simpa only [sp, a0, pow_zero, one_mul] using h
  refine ⟨fun μ ν x hP ↦ ?_, fun μ x hx hx' hsix ↦ ?_⟩
  · have h₁ := (hB j hj).1 μ ν x hP
    have hv {z : Fine} (hz : z ∈ Z ∩ S.toDomSeq.Ω j) (i : Fin 4) : sp S.L S.k j * ‖A i z‖ ≤ s :=
      (mul_norm_le_backgroundFieldNorm (hunit hz.2) i).trans hAs
    have hd (i l : Fin 4) :
        sp S.L S.k j ^ 2 * ‖MovedPlaquette.Dcov U A (SequenceAverages.a0 S) i l x‖ ≤ s :=
      (sq_mul_norm_Dfw_le_backgroundFieldNorm hsp.le (hunit hP.1.2) i l).trans hAs
    have h₂ := MovedPlaquette.moved_plaquette G (NeZero.pos N) U hU A μ ν x (a0_pos S) hsp₀ hα hs₀ h₁
      (hv hP.1 μ) (hv hP.2.1 ν) (hv hP.2.2.1 μ) (hv hP.1 ν) (hd μ ν) (hd ν μ) hαN hs₁
    have h₃ : hs (((plaq (AverageHolo.moveC U (aC S • A)) μ ν x : (Mat)ˣ) : Mat) -
        ((plaq U μ ν x : (Mat)ˣ) : Mat)) ≤ 10 * s * (SequenceAverages.a0 S / sp S.L S.k j) ^ 2 :=
      h₂.1.trans h₂.2
    have h₄ : ((plaq (AverageHolo.moveC U (aC S • A)) μ ν x : (Mat)ˣ) : Mat) - 1 =
        (((plaq (AverageHolo.moveC U (aC S • A)) μ ν x : (Mat)ˣ) : Mat) -
          ((plaq U μ ν x : (Mat)ˣ) : Mat)) + (((plaq U μ ν x : (Mat)ˣ) : Mat) - 1) := by abel
    rw [h₄]
    refine (hs_add_le _ _).trans ((add_le_add h₃ h₁).trans ?_)
    rw [← add_mul]
    refine mul_le_mul_of_nonneg_right (le_trans ?_ (le_mul_of_one_le_left (by positivity) hL₁))
      (sq_nonneg _)
    have : 0 ≤ 2560 * (N : ℝ) * s := by positivity
    linarith only [this]
  · have h := norm_current_moveC_le_of_six hG hcx hRM hL hU hα (hαs.trans h48) hs₀ (hss.trans h48) hB
      (fun μ x ↦ G.lie_subset_lieC (hA μ x)) hAs hx.1 hx'.1 hsix
    rw [le_div_iff₀' (pow_pos hsp 3)]
    refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hsp.le (hunit hx.2) 3)
      (norm_nonneg _)).trans (h.trans ?_)
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    linarith only [hs₀]

/-- **The bounds of the configuration `(e^{ia₀A}U)^w`** for a small form `A` with values in `𝔤`. -/
theorem retainedBaseFieldBounds_constraintChartMove (hG : G.LieInput)
    (hcx : G.carrier ≤ G.complexified) (hRM : S.L ≤ S.R * S.L ^ S.mM) (hL : 2 ≤ S.L)
    {Z : Set (Site (SequenceAverages.N0 S))} {U : Config N (SequenceAverages.N0 S)}
    (hU : LatticeKappa.IsGField G U) {α s : ℝ} (hα : 0 ≤ α) (hαs : α ≤ 1 / (512 * Real.sqrt N))
    (hs₀ : 0 ≤ s) (hss : s ≤ 1 / (512 * Real.sqrt N))
    (hB : RetainedBaseFieldBounds (S := S) hG Z U α) {A : Form1 N (SequenceAverages.N0 S)}
    (hA : ∀ μ x, A μ x ∈ G.lie) (hAs : backgroundFieldNorm U A ≤ s)
    (hw : ∀ x, principalAdmissibleTransformation S .mean U (AverageHolo.moveC U (aC S • A)) x ∈
      G.carrier) :
    RetainedBaseFieldBounds (S := S) hG Z (constraintChartMove S U A)
      ((S.L : ℝ) ^ 3 * (α + (10 + 2560 * N) * s)) :=
  RetainedUnit.retainedBaseFieldBounds_gauge hG hw
    (retainedBaseFieldBounds_moveC hG hcx hRM hL hU hα hαs hs₀ hss hB hA hAs)

end CoreLean.RetainedVariational
