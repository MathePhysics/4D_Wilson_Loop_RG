module

public import CoreLean.WilsonLoop.Core.ChainFieldDecay

/-!
# The values of a field of a chain in the frame of its pair

`prop:parameter-field`(iii), (v) of the Core for the field `𝓗°(s; 𝔟)` on the cubes at a pair with a frame
`(W, 𝕁_W; k)`: in the gauge of the frame, `Ad_k⁻¹𝓗°(s; 𝔟)` has its values in `𝔤^c` and is, on every
bond of the lattice, at most a multiple of the bound of the constraint field.

## Main statements

* `DomainSeq.AdF1_gauge_inv_paramCubeField_mem_lieC`: the values in the gauge of the frame.
* `DomainSeq.paramCubeField_mem_lieC`: the values of the field, where `Ad_k` maps `𝔤^c` to itself.
* `DomainSeq.spacing_mul_norm_AdF1_paramCubeField_le`: the bound on every bond.

## References

* Core `prop:parameter-field`(iii), (v), `eq:summation`, `def:chain-fields`.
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
  {F : PairFrame N C.size} {𝔟 : LBond D.toSeqDom → Matrix (Fin N) (Fin N) ℂ}

/-- **The field in the gauge of the frame has its values in `𝔤^c`** (Core,
`prop:parameter-field`(iii)). -/
theorem DomainSeq.AdF1_gauge_inv_paramCubeField_mem_lieC (μ : Fin 4) (x : Site C.size) :
    AdF1 F.gauge⁻¹ (D.paramCubeField E A₀ s F 𝔟) μ x ∈ G.lieC := by
  have h₁ : AdF1 F.gauge⁻¹ (D.paramCubeField E A₀ s F 𝔟) μ x =
      E.field (D.torusRegion A₀) (D.torusCubes (CubeSystem.parameterCubes A₀ s)) (D.torusParameters s)
        (F.toQuad D) (ParameterFamilies.gaugeRow (F.toGauge D)⁻¹ 𝔟) μ (x.cast D.size_eq_N0) := by
    rw [DomainSeq.paramCubeField, AdF1, Form1.cast_apply_eq, ParameterFamilies.framedField, AdF1,
      ← Ad_mul]
    have h₂ : F.gauge⁻¹ x * F.toGauge D (x.cast D.size_eq_N0) = 1 := by simp [PairFrame.toGauge]
    rw [h₂, Ad_one]
  rw [h₁]
  exact (G.lieCSubmodule hG).sub_mem (retainedTripleFineSpace_mem_lie hG _ _ μ _)
    (retainedTripleFineSpace_mem_lie hG _ _ μ _)

/-- **The field has its values in `𝔤^c`** (Core, `prop:parameter-field`(iii)) at every site at which
the transformation of the frame maps `𝔤^c` to itself. -/
theorem DomainSeq.paramCubeField_mem_lieC {x : Site C.size} (hx : F.gauge x ∈ G.lieCStabilizer)
    (μ : Fin 4) : D.paramCubeField E A₀ s F 𝔟 μ x ∈ G.lieC := by
  have h₁ : D.paramCubeField E A₀ s F 𝔟 μ x =
      Ad (F.gauge x) (AdF1 F.gauge⁻¹ (D.paramCubeField E A₀ s F 𝔟) μ x) := by
    rw [AdF1, Pi.inv_apply, ← Ad_mul, mul_inv_cancel, Ad_one]
  rw [h₁]
  exact (GaugeGroup.mem_lieCStabilizer.1 hx _).2
    (DomainSeq.AdF1_gauge_inv_paramCubeField_mem_lieC μ x)

/-- **The field on every bond in the gauge of the frame** (Core, `prop:parameter-field`(v),
`eq:summation`): if the constraint field is small with the room `a`, then
`a₀‖Ad_k⁻¹𝓗°(b)‖ ≤ 8C₁₉c₁(½, δ₅)c₁₂/a`. -/
theorem DomainSeq.spacing_mul_norm_AdF1_paramCubeField_le {B : Finset (C.pi n hn).Idx} {a : ℝ}
    (h : D.IsCubeFieldDefined E A₀ s F B) (ha : 1 ≤ a) (h𝔟 : D.IsSmallCubeData E A₀ s F a 𝔟)
    (μ : Fin 4) (x : Site C.size) :
    C.spacing 0 * ‖AdF1 F.gauge⁻¹ (D.paramCubeField E A₀ s F 𝔟) μ x‖ ≤
      E.C₁₉ * (8 * summationC1 C.L (1 / 2) (E.θ / 2) * (E.c₁₂ / a)) := by
  obtain ⟨H, hH⟩ : ∃ H : Form1 N C.size, H = AdF1 F.gauge⁻¹ (D.paramCubeField E A₀ s F 𝔟) := ⟨_, rfl⟩
  have h₁ := DomainSeq.decaysFrom_paramCubeField (T := univ) h ha h𝔟 (fun _ _ _ ↦ mem_univ _)
    (blkPt (x.cast D.size_eq_N0)) 0 fun v _ ↦ SeqDom.dF_nonneg _ _ _
  rw [← PairFrame.cast_AdF1_gauge_inv, ← hH, mul_zero, neg_zero, Real.exp_zero, mul_one] at h₁
  rw [← hH]
  have h₃ := (site_le_yNorm (F.config.cast D.size_eq_N0) E.β (Form1.cast D.size_eq_N0 H)
    (x.cast D.size_eq_N0)).1
  rw [← DomainSeq.spacingAt_eq_vectorBlockSpacing] at h₃
  have h₄ : ‖H μ x‖ ≤ ‖fun i ↦ Form1.cast D.size_eq_N0 H i (x.cast D.size_eq_N0)‖ := by
    refine le_trans (le_of_eq ?_)
      (norm_le_pi_norm (fun i ↦ Form1.cast D.size_eq_N0 H i (x.cast D.size_eq_N0)) μ)
    rw [Form1.cast_apply_cast]
  have h₅ : C.spacing 0 ≤ D.spacingAt x := C.toScales.spacing_monotone (Nat.zero_le _)
  exact (mul_le_mul h₅ h₄ (norm_nonneg _) ((C.toScales.spacing_pos 0).le.trans h₅)).trans (h₃.trans h₁)

end CoreLean.WilsonLoop

end
