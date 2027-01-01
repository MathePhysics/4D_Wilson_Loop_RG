module

public import CoreLean.WilsonLoop.Core.ConstantFieldGauge
public import CoreLean.WilsonLoop.Core.GaugeFieldCones
public import CoreLean.WilsonLoop.Core.MinimiserDerivativeCentre
public import CoreLean.WilsonLoop.Core.MoveCharts
public import CoreLean.WilsonLoop.Core.ProductFormDifference

/-!
# The gauge of a move near a constant field

The derivative `Λ_W K` of the transformation of a gauged move at the centre of a block of side `b` is at most a constant
times `b‖K‖`.  In the gauge of a cube in which `W = e^{ia₀B}` it is smaller if `K` is almost constant there:
`Λ₁X = 0` for a constant form `X`, and `Λ_W X - Λ₁X` is at most a constant times `b‖B‖·b‖X‖` by Schwarz's lemma in
the variable `z ↦ e^{iza₀B}`.  Hence
`‖Λ_W K‖ ≤ C(b sup‖Ad_u K - X‖ + b‖B‖·b‖X‖)` (Core, `lem:collar-flow`, "Three linear maps").

## Main statements

* `CoreLean.WilsonLoop.exists_norm_moveGaugeDeriv_le_near_const`

## References

* Core `lem:collar-flow`, `lem:gauged-covariance`, `lem:gauged-bound`.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SeqDom SequenceAverages SequenceIndex MultiscaleAverages PairConcrete RetainedGauge
  RetainedVariational WalkLocal Filter
open scoped Topology

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- The derivative of the transformation of a move reads the configuration on the block of the site. -/
theorem moveGaugeDeriv_congr_of_block {S : SeqDom} (p : BPt S) {W W' : Config N (SequenceAverages.N0 S)}
    (hW : ∀ μ z, S.ef z ∈ S.Δy p.val → S.ef (z + unit _ μ) ∈ S.Δy p.val → W μ z = W' μ z)
    (K : Form1 N (SequenceAverages.N0 S)) {x : Site (SequenceAverages.N0 S)} (hx : S.ef x ∈ S.Δy p.val) :
    moveGaugeDeriv S W K x = moveGaugeDeriv S W' K x := by
  have hsize (j : ℕ) (hj : j < p.val.1) : 4 * hS S + 2 ≤ nn (hS S) S.mT S.k j :=
    (by omega : 4 * hS S + 2 ≤ 4 * hS S + 4).trans
      (RetainedUnit.four_h_le_nn S (hj.trans_le p.property.1))
  have h₁ : (fun A : Form1 N (SequenceAverages.N0 S) ↦
      (principalAdmissibleTransformation S .mean W (AverageHolo.moveC W (aC S • A)) x : Mat)) =
      fun A ↦ (principalAdmissibleTransformation S .mean W' (AverageHolo.moveC W' (aC S • A)) x : Mat) := by
    funext A
    refine congrArg Units.val (admissibleTransformationWith_congr_on_determining_block S .mean
      (fun W : (Mat)ˣ ↦ CoreLean.Logarithm.principalLog (W : Mat)) p hsize (U₀ := W) (U₀' := W')
      (W := AverageHolo.moveC W (aC S • A)) (W' := AverageHolo.moveC W' (aC S • A))
      (fun μ z hz hz' ↦ hW μ z hz hz') (fun μ z hz hz' ↦ ?_) x hx)
    exact congrArg (expU (Complex.I • (aC S • A) μ z) * ·) (hW μ z hz hz')
  rw [moveGaugeDeriv, moveGaugeDeriv, h₁]

/-- **The gauge of a move in the direction of an almost constant form** (Core, `lem:collar-flow`, "Three linear
maps").  There are numbers `ρ > 0` and `C > 0`, which depend on the block size and `G` only, with the following
property.  Let `u` be a gauge transformation with values in `G` such that `W^u = e^{ia₀B}` at the bonds of the
block of a point `y` of the determining set, of side `b`, with `b‖B‖ ≤ β ≤ ρ` there.  If `Ad_u K` differs on
the block from a constant form `X` with `b‖X‖ ≤ m` by at most `ω/b`, then `‖(Λ_W K)(y)‖ ≤ C(ω + βm)`. -/
theorem exists_norm_moveGaugeDeriv_le_near_const [NeZero N] (G : GaugeGroup N) [CompactSpace G.carrier] (h : ℕ)
    (hh : 1 ≤ h) :
    ∃ ρ C : ℝ, 0 < ρ ∧ 0 < C ∧ ∀ S : SeqDom, hS S = h → 2 * S.L ≤ S.R * S.L ^ S.mM → ∀ p : BPt S,
      ∀ {W : Config N (SequenceAverages.N0 S)} {u : Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ}
        {B K : Form1 N (SequenceAverages.N0 S)} {X : Fin 4 → Matrix (Fin N) (Fin N) ℂ} {β ω m : ℝ},
      (∀ z, u z ∈ G.carrier) →
      (∀ μ z, S.ef z ∈ S.Δy p.val → S.ef (z + unit _ μ) ∈ S.Δy p.val →
        W.gauge u μ z = expU (Complex.I • aC S • B μ z) ∧ sp S.L S.k p.val.1 * ‖B μ z‖ ≤ β ∧
          sp S.L S.k p.val.1 * ‖Ad (u z) (K μ z) - X μ‖ ≤ ω) →
      0 ≤ β → β ≤ ρ → 0 ≤ ω → 0 ≤ m → (∀ μ, sp S.L S.k p.val.1 * ‖X μ‖ ≤ m) →
      ∀ x, S.ef x = p.val.2 → ‖moveGaugeDeriv S W K x‖ ≤ C * (ω + β * m) := by
  obtain ⟨ρ, C, hρ, hC, hcharts⟩ := exists_hasMoveCharts (N := N) G h hh
  refine ⟨ρ, C * (1 + 2 / ρ), hρ, by positivity, ?_⟩
  intro S hSh hRM p W u B K X β ω m hu hB hβ hβρ hω hm hX x hx
  have hb : 0 < sp S.L S.k p.val.1 := Lattices.sp_pos S.Lpos _
  have hxp : S.ef x ∈ S.Δy p.val := by
    rw [hx]
    exact S.mem_Δy.mpr ⟨CoreLean.RetainedGauge.cell_self S _ _, SFBounds.T_zero_of_mem S p.property.2.1.2⟩
  have hsize (j : ℕ) (hj : j < S.k) : 4 * hS S + 2 ≤ nn (hS S) S.mT S.k j :=
    (by omega : 4 * hS S + 2 ≤ 4 * hS S + 4).trans (RetainedUnit.four_h_le_nn S hj)
  -- the truncated form
  classical
  obtain ⟨B', hB'⟩ : ∃ B' : Form1 N (SequenceAverages.N0 S), B' = fun μ z ↦
    if S.ef z ∈ S.Δy p.val ∧ S.ef (z + unit _ μ) ∈ S.Δy p.val then B μ z else 0 := ⟨_, rfl⟩
  have hB₁ (μ : Fin 4) (z : Site (SequenceAverages.N0 S)) : vectorBlockSpacing S z * ‖B' μ z‖ ≤ β := by
    rw [hB']
    change vectorBlockSpacing S z * ‖if _ then _ else _‖ ≤ β
    split_ifs with h₁
    · rw [determiningBlock_local_spacing S p z h₁.1]; exact (hB μ z h₁.1 h₁.2).2.1
    · rw [norm_zero, mul_zero]; exact hβ
  -- the charts at the multiples of the form
  have hone : LatticeKappa.IsGField G (RelativeAverage.oneC : Config N (SequenceAverages.N0 S)) :=
    fun _ _ ↦ G.carrier.one_mem
  have hpl (q : BPt S) (hq : 1 ≤ q.val.1) :
      DeterminingBlockPlaquetteChart S q (RelativeAverage.oneC : Config N (SequenceAverages.N0 S)) 0 :=
    determiningBlock_chart_plaquettes_local S q hq (by exact_mod_cast hRM) RelativeAverage.oneC le_rfl Set.univ
      (fun _ _ _ ↦ Set.mem_univ _) fun μ ν z _ _ ↦ by
        rw [LevelsBridge.plaq_oneC, Units.val_one, sub_self, CoreLean.SupportCont.hs_zero, zero_mul]
  have hch (z : ℂ) (hz : ‖z‖ * β ≤ ρ) : HasMoveCharts G S RelativeAverage.oneC (z • B') C :=
    hcharts S hSh RelativeAverage.oneC 0 le_rfl (by rw [mul_zero]; exact hρ.le) hone hpl (z • B') fun μ y ↦ by
      rw [Pi.smul_apply, Pi.smul_apply, norm_smul, mul_left_comm]
      exact (mul_le_mul_of_nonneg_left (hB₁ μ y) (norm_nonneg z)).trans hz
  have hch₁ : HasMoveCharts G S RelativeAverage.oneC B' C := by
    have h₁ := hch 1 (by rw [norm_one, one_mul]; exact hβρ)
    rwa [one_smul] at h₁
  -- the configuration in the gauge of the cube
  obtain ⟨V, hV⟩ : ∃ V : Config N (SequenceAverages.N0 S),
    V = AverageHolo.moveC RelativeAverage.oneC (aC S • B') := ⟨_, rfl⟩
  obtain ⟨K', hK'⟩ : ∃ K' : Form1 N (SequenceAverages.N0 S), K' = AdF1 u K := ⟨_, rfl⟩
  have hWV : moveGaugeDeriv S W K x = moveGaugeDeriv S (V.gauge fun z ↦ (u z)⁻¹) (AdF1 (fun z ↦ (u z)⁻¹) K') x := by
    have h₁ : AdF1 (fun z ↦ (u z)⁻¹) K' = K := by
      rw [hK']; funext μ z; exact Ad_inv_Ad _ _
    rw [h₁]
    refine moveGaugeDeriv_congr_of_block p (fun μ z hz hz' ↦ ?_) K hxp
    have h₂ : V μ z = W.gauge u μ z := by
      rw [(hB μ z hz hz').1, hV, hB']
      change expU (Complex.I • aC S • (if _ then _ else _)) * 1 = _
      rw [ite_eq_left ⟨hz, hz'⟩, mul_one]
    have h₃ : V.gauge (fun z ↦ (u z)⁻¹) μ z = (W.gauge u).gauge (fun z ↦ (u z)⁻¹) μ z := by
      rw [Config.gauge, Config.gauge, h₂]
    rw [h₃, RelativeAverage.gauge_gauge_inv]
  have huinv (z : Site (SequenceAverages.N0 S)) (Y : Mat) : ‖Ad (u z)⁻¹ Y‖ = ‖Y‖ := by
    have h₁ := SmallPlaquettes.norm_Ad_unitary G (hu z) (Ad (u z)⁻¹ Y)
    rw [← Ad_mul, mul_inv_cancel, Ad_one] at h₁
    exact h₁.symm
  have hcov : moveGaugeDeriv S (V.gauge fun z ↦ (u z)⁻¹) (AdF1 (fun z ↦ (u z)⁻¹) K') x =
      Ad (u x)⁻¹ (moveGaugeDeriv S V K' x) := by
    rw [hV]
    refine moveGaugeDeriv_gauge hsize hch₁.chart_move (hch₁.near) (fun z Y ↦ ?_) K' x
    rw [huinv]
    linarith only [norm_nonneg Y]
  rw [hWV, hcov, huinv]
  -- the form is a constant up to the oscillation
  obtain ⟨X', hX'⟩ : ∃ X' : Form1 N (SequenceAverages.N0 S), X' = fun μ _ ↦ X μ := ⟨_, rfl⟩
  have hsplit : moveGaugeDeriv S V K' x = moveGaugeDeriv S V (K' - X') x + moveGaugeDeriv S V X' x := by
    unfold moveGaugeDeriv
    rw [map_sub, smul_sub, sub_add_cancel]
  have h₁ : ‖moveGaugeDeriv S V (K' - X') x‖ ≤ C * ω := by
    have h₂ := hch₁.norm_deriv_le p (K' - X') (ω / sp S.L S.k p.val.1) (by positivity) (fun μ z hz hz' ↦ by
      rw [le_div_iff₀' hb, hK', hX']
      exact (hB μ z hz hz').2.2) x hxp
    rwa [mul_div_cancel₀ ω hb.ne', ← hV] at h₂
  -- the constant form
  have h₂ : ‖moveGaugeDeriv S V X' x‖ ≤ 2 * (C * m) * (β / ρ) := by
    obtain ⟨f, hf⟩ : ∃ f : ℂ → Mat, f = fun z ↦
      moveGaugeDeriv S (AverageHolo.moveC RelativeAverage.oneC (aC S • z • B')) X' x := ⟨_, rfl⟩
    have h₃ := norm_sub_le_of_scaling (f := f) (q := β) (c := ρ) (M := C * m) hβ hβρ hρ fun z hz ↦ ⟨?_, ?_⟩
    · have h₄ : f 1 = moveGaugeDeriv S V X' x := by rw [hf, hV]; simp only [one_smul]
      have h₅ : f 0 = 0 := by
        rw [hf]
        simp only [zero_smul, smul_zero, RelativeAverage.moveC_zero]
        have h₆ := moveGaugeDeriv_one_const_eq_zero (N := N) S p.property.1 (y := p.val.2) p.property.2
          (by
            have h₇ := (hch 0 (by rw [norm_zero, zero_mul]; exact hρ.le)).chart_move
            rw [zero_smul, smul_zero, RelativeAverage.moveC_zero] at h₇
            exact (analyticAt_principalAdmissibleTransformation_zero hsize h₇ _).differentiableAt) X
        rw [hX']
        have h₇ : crd S 0 p.val.2 = x := by rw [← hx]; exact SequenceAverages.crd_zero_emb S x
        rwa [h₇] at h₆
      rwa [h₄, h₅, sub_zero] at h₃
    · rw [hf]
      refine (analyticAt_moveGaugeDeriv_family (S := S) (U := RelativeAverage.oneC)
        (X := fun z : ℂ ↦ aC S • z • B') (K := fun _ ↦ X') (B := z) hsize ?_ (hch z hz).chart_move
        analyticAt_const x).differentiableAt
      exact (analyticAt_id.smul analyticAt_const).fun_const_smul (c := aC S)
    · rw [hf]
      have h₄ := (hch z hz).norm_deriv_le p X' (m / sp S.L S.k p.val.1) (by positivity) (fun μ y _ _ ↦ by
        rw [le_div_iff₀' hb, hX']; exact hX μ) x hxp
      rwa [mul_div_cancel₀ m hb.ne'] at h₄
  rw [hsplit]
  refine (norm_add_le _ _).trans ?_
  have h₃ : C * (1 + 2 / ρ) * (ω + β * m) = C * ω + 2 * (C * m) * (β / ρ) + (C * (2 / ρ) * ω + C * (β * m)) := by
    ring
  have h₄ : 0 ≤ C * (2 / ρ) * ω + C * (β * m) := by positivity
  linarith only [h₁, h₂, h₃, h₄]

end CoreLean.WilsonLoop

end

end
