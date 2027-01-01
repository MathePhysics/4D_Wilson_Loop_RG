module

public import CoreLean.WilsonLoop.Core.BoundaryFieldDecay
public import CoreLean.WilsonLoop.Core.FramedFieldBounds

/-!
# The values of a field with a source in the frame of its pair

`prop:parameter-field`(iii), (vii) of the Core for the function with a source `𝓗_𝔧(s; 𝔟)` on the cubes, at a
pair with a frame `(W, 𝕁_W; k)`: in the gauge of the frame it has its values in `𝔤^c` and is, on every bond of
the lattice, at most a multiple of the bounds of the constraint field and of the source term.

## Main statements

* `DomainSeq.AdF1_gauge_inv_paramCubeSourceField_mem_lieC`: the values in the gauge of the frame.
* `DomainSeq.paramCubeSourceField_mem_lieC`: the values of the field, where `Ad_k` maps `𝔤^c` to itself.
* `DomainSeq.spacingAt_mul_norm_AdF1_paramCubeSourceField_le`: the bound on every bond.

## References

* Core `prop:parameter-field`(iii), (vii), `eq:summation`, `def:chain-fields`.
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open RetainedVariational Transports Lattices SeqDom SequenceAverages PairConcrete SequenceIndex WalkFamilies WalkLocal Blocks

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {hG : G.LieInput} {C : CubeSystem} {e : ℕ} {he : e ≤ C.mT} {R : ℕ}
  [NeZero R] {D : DomainSeq C.toScales e he R} {n : ℕ} {hn : n ≤ C.k} {κ : ℝ}
  {E : ParameterFamilies D.toSeqDom hG C.eM n κ} {A₀ : Finset (C.pi n hn).Idx} {s : (C.pi n hn).Idx → ℂ}
  {F : PairFrame N C.size} {𝔧 : Form1 N C.size} {𝔟 : LBond D.toSeqDom → Matrix (Fin N) (Fin N) ℂ}

/-- **The field with a source in the gauge of the frame has its values in `𝔤^c`** (Core,
`prop:parameter-field`(iii)). -/
theorem DomainSeq.AdF1_gauge_inv_paramCubeSourceField_mem_lieC (μ : Fin 4) (x : Site C.size) :
    AdF1 F.gauge⁻¹ (D.paramCubeSourceField E A₀ s F 𝔧 𝔟) μ x ∈ G.lieC := by
  have h₁ : AdF1 F.gauge⁻¹ (D.paramCubeSourceField E A₀ s F 𝔧 𝔟) μ x =
      (E.sourceSolution (D.torusRegion A₀) (D.torusCubes (CubeSystem.parameterCubes A₀ s)) (D.torusParameters s)
        (F.toQuad D) (AdF1 (F.toGauge D)⁻¹ (Form1.cast D.size_eq_N0 𝔧)) (ParameterFamilies.gaugeRow (F.toGauge D)⁻¹ 𝔟)).val μ (x.cast D.size_eq_N0) := by
    have h₂ : F.gauge⁻¹ x * F.toGauge D (x.cast D.size_eq_N0) = 1 := by simp [PairFrame.toGauge]
    rw [DomainSeq.paramCubeSourceField, AdF1, Form1.cast_apply_eq, ParameterFamilies.framedSourceSolution, AdF1, ← Ad_mul, h₂, Ad_one]
  rw [h₁]
  exact retainedTripleFineSpace_mem_lie hG _ _ μ _

/-- **The field with a source has its values in `𝔤^c`** (Core, `prop:parameter-field`(iii)) at every site at
which the transformation of the frame maps `𝔤^c` to itself. -/
theorem DomainSeq.paramCubeSourceField_mem_lieC {x : Site C.size} (hx : F.gauge x ∈ G.lieCStabilizer)
    (μ : Fin 4) : D.paramCubeSourceField E A₀ s F 𝔧 𝔟 μ x ∈ G.lieC := by
  have h₁ : D.paramCubeSourceField E A₀ s F 𝔧 𝔟 μ x =
      Ad (F.gauge x) (AdF1 F.gauge⁻¹ (D.paramCubeSourceField E A₀ s F 𝔧 𝔟) μ x) := by
    rw [AdF1, Pi.inv_apply, ← Ad_mul, mul_inv_cancel, Ad_one]
  rw [h₁]
  exact (GaugeGroup.mem_lieCStabilizer.1 hx _).2
    (DomainSeq.AdF1_gauge_inv_paramCubeSourceField_mem_lieC (E := E) (A₀ := A₀) (s := s) (F := F) (𝔧 := 𝔧) (𝔟 := 𝔟) μ x)

/-- **The field with a source on every bond in the gauge of the frame** (Core, `prop:parameter-field`(vii),
`eq:summation`): `a_i‖Ad_k⁻¹𝓗_𝔧(b)‖ ≤ C₁₉(8c₁(½, δ₅)r + e^{112κ}ρ)`, for a constraint field with the bound
`e^{112κ} sup a_i‖𝔟‖ ≤ r` and a source term which is at most `ρ`. -/
theorem DomainSeq.spacingAt_mul_norm_AdF1_paramCubeSourceField_le {B : Finset (C.pi n hn).Idx} {r ρ : ℝ} {T : Finset (Site C.size)}
    (h : D.IsCubeFieldDefined E A₀ s F B) (h𝔟 : D.IsSmallCubeSource E A₀ s F 1 𝔧 𝔟)
    (hr : Real.exp (112 * κ) * D.cubeRowNorm E A₀ s F 𝔟 ≤ r) (hρ : 0 ≤ ρ)
    (h𝔧 : D.DecaysFrom T (F.config.cast D.size_eq_N0) E.β (E.θ / 2) ρ (D.cubeForce E A₀ s F 𝔧))
    (μ : Fin 4) (x : Site C.size) :
    D.spacingAt x * ‖AdF1 F.gauge⁻¹ (D.paramCubeSourceField E A₀ s F 𝔧 𝔟) μ x‖ ≤
      E.C₁₉ * (8 * summationC1 C.L (1 / 2) (E.θ / 2) * r + Real.exp (112 * κ) * ρ) := by
  obtain ⟨H, hH⟩ : ∃ H : Form1 N C.size, H = AdF1 F.gauge⁻¹ (D.paramCubeSourceField E A₀ s F 𝔧 𝔟) := ⟨_, rfl⟩
  have h₁ : yNorm (F.config.cast D.size_eq_N0) E.β (AdF1 (F.toGauge D)⁻¹ (Form1.cast D.size_eq_N0 (D.paramCubeSourceField E A₀ s F 𝔧 𝔟))) (blkPt (x.cast D.size_eq_N0)) ≤
      E.C₁₉ * (8 * summationC1 C.L (1 / 2) (E.θ / 2) * (r / 1) + Real.exp (112 * κ) * ρ * Real.exp (-(E.θ / 4 * 0))) * Real.exp (-(E.θ / 4 * 0)) :=
    DomainSeq.decaysFrom_paramCubeSourceField_of_le (y := blkPt (x.cast D.size_eq_N0)) (t := 0) (q := 0) h le_rfl h𝔟 (by rw [one_mul]; exact hr)
      (fun c _ _ ↦ SeqDom.dF_nonneg _ _ _) hρ h𝔧 fun v _ ↦ by rw [add_zero, zero_div]; exact SeqDom.dF_nonneg _ _ _
  rw [← PairFrame.cast_AdF1_gauge_inv, ← hH, mul_zero, neg_zero, Real.exp_zero, mul_one, mul_one, div_one] at h₁
  rw [← hH]
  have h₃ : D.spacingAt x * ‖fun i ↦ Form1.cast D.size_eq_N0 H i (x.cast D.size_eq_N0)‖ ≤ yNorm (F.config.cast D.size_eq_N0) E.β (Form1.cast D.size_eq_N0 H) (blkPt (x.cast D.size_eq_N0)) := by
    rw [DomainSeq.spacingAt_eq_vectorBlockSpacing]
    exact (site_le_yNorm (F.config.cast D.size_eq_N0) E.β (Form1.cast D.size_eq_N0 H) (x.cast D.size_eq_N0)).1
  have h₄ : ‖H μ x‖ ≤ ‖fun i ↦ Form1.cast D.size_eq_N0 H i (x.cast D.size_eq_N0)‖ := by
    refine le_trans (le_of_eq ?_) (norm_le_pi_norm (fun i ↦ Form1.cast D.size_eq_N0 H i (x.cast D.size_eq_N0)) μ)
    rw [Form1.cast_apply_cast]
  exact (mul_le_mul_of_nonneg_left h₄ (C.toScales.spacing_pos _).le).trans (h₃.trans h₁)

end CoreLean.WilsonLoop

end
