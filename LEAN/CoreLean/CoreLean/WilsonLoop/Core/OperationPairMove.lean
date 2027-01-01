module

public import CoreLean.WilsonLoop.Core.FirstLinkUnitNorm
public import CoreLean.WilsonLoop.Core.FormedPairMove
public import CoreLean.WilsonLoop.Core.OperationArgumentFamily
public import CoreLean.WilsonLoop.Core.OperationPieceGeometry
public import CoreLean.WilsonLoop.Core.OuterOperationMargins

/-!
# The move of the argument of an operation over its base

Core, `prop:membership-operation`, `lem:factor-field`(ii), `def:chain-base`(iii): over a family of pairs from the real pairs to an argument of an operation, every pair is `e^{ia₀𝔄}W₀` for the configuration `W₀` of its base, and the form `𝔄` has the profile `2^{-(n-m)}ρ_{0,m}` of the layers.

## Main statements

* `StepRadii.IsValid.quarter_pow_mul_le`: the radii of the layers.
* `OperationSetting.IsArgumentFamily.move`: **the move of the argument**.
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open RetainedVariational Transports Lattices SeqDom SequenceAverages PairConcrete RetainedSmallField Blocks

/-- **The radii of the layers** (Core, `lem:factor-field`(i)): `4^{-(n-m)}ρ_{0,n} ≤ 2^{-(n-m)}ρ_{0,m}`. -/
theorem StepRadii.IsValid.quarter_pow_mul_le {N L : ℕ} {ρ : StepRadii} (hρ : ρ.IsValid N L) {i n : ℕ} (hin : i ≤ n) : (1 / 4 : ℝ) ^ (n - i) * ρ.ρ₀ n ≤ 2⁻¹ ^ (n - i) * ρ.ρ₀ i := by
  rcases hin.eq_or_lt with rfl | hlt
  · simp
  have h₁ := hρ.growth₀ i n hlt
  have h₂ : (1 / 4 : ℝ) ^ (n - i) * 2 ^ (n - i) = 2⁻¹ ^ (n - i) := by rw [← mul_pow]; norm_num
  have h₃ : 0 ≤ (2⁻¹ : ℝ) ^ (n - i) * ρ.ρ₀ i := mul_nonneg (by positivity) (hρ.ρ₀_nonneg i)
  calc (1 / 4 : ℝ) ^ (n - i) * ρ.ρ₀ n ≤ (1 / 4) ^ (n - i) * (3 / 4 * 2 ^ (n - i) * ρ.ρ₀ i) := mul_le_mul_of_nonneg_left h₁ (by positivity)
    _ = 3 / 4 * ((1 / 4 : ℝ) ^ (n - i) * 2 ^ (n - i) * ρ.ρ₀ i) := by ring
    _ = 3 / 4 * (2⁻¹ ^ (n - i) * ρ.ρ₀ i) := by rw [h₂]
    _ ≤ _ := by linarith only [h₃]

/-- **The spacing of a layer against that of the last layer**: `a_m ≤ 4^{-(n-m)}a_n`. -/
theorem Scales.spacing_le_quarter_pow_mul (S : Scales) (hL : 4 ≤ S.L) {i n : ℕ} (hin : i ≤ n) : S.spacing i ≤ (1 / 4 : ℝ) ^ (n - i) * S.spacing n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hin
  rw [Nat.add_sub_cancel_left]
  induction k with
  | zero => simp
  | succ k ih =>
    have h₁ : (4 : ℝ) * S.spacing (i + k) ≤ S.spacing (i + k + 1) := by
      rw [S.spacing_succ]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hL) (S.spacing_pos _).le
    have h₂ : (0 : ℝ) ≤ (1 / 4) ^ k := by positivity
    calc S.spacing i ≤ (1 / 4 : ℝ) ^ k * S.spacing (i + k) := ih (Nat.le_add_right _ _)
      _ ≤ (1 / 4 : ℝ) ^ k * (1 / 4 * S.spacing (i + k + 1)) := mul_le_mul_of_nonneg_left (by linarith only [h₁]) h₂
      _ = (1 / 4 : ℝ) ^ (k + 1) * S.spacing (i + (k + 1)) := by rw [pow_succ, ← Nat.add_assoc]; ring

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {B : OperationBase G} {K : OperationConstants G B} {T : ThresholdData} {f c ϖ : ℝ} {a : StepNumbers} {C : CubeSystem} {n : ℕ}

/-- **The move of the argument of an operation over its base** (Core, `prop:membership-operation`, `def:chain-base`(iii), `lem:factor-field`(ii)): let `W₀ = e^{ia₀𝐒₀}U` be the configuration of the base of a pair of the family. Then the pair is `e^{ia₀𝔄}W₀` on every bond for the logarithm `𝔄`, which has values in `𝔤^c` and vanishes off the domain of the pair. In the units of
the new sequence `𝔄` has the profile `2^{-(n-m)}ρ_{0,m}` with the constant `c_∂`, if `12c ≤ c_∂` for the constant `c` of `ρ_{2,j} = cρ_{0,j}`. -/
theorem OperationSetting.IsArgumentFamily.move {S : OperationSetting G K T f c ϖ a C n} {Cb : ℝ} {𝒟 : Set S.t.1.label.ChainDomains} {Yp : Finset (C.pi n S.t.1.label.ord_le).Idx} {fc : Finset (C.pi n S.t.1.label.ord_le).Idx → Label.ComponentFields C n (S.op n).toOperationParams G}
    {p : PairData S.Φ.D₀.toSeqDom N} {Pz : ℂ → PairData S.Φ.D₀.toSeqDom N} {Fz : ℂ → BaseForms N S.Φ.D₀.toSeqDom} (hA : S.IsArgumentFamily Cb 𝒟 Yp fc p Pz Fz) (hR : 8 ≤ C.R n) (hc : 0 ≤ c) (hc' : 12 * c ≤ K.cb) (hsm : 4 * (c * S.Φ.ρ.ρ₀ n) ≤ 1 / 4) {y : ℝ} (hy : y ∈ Set.Icc (-1 : ℝ) 1)
    {D : S.t.1.label.ChainDomains} (hD : D ∈ 𝒟) {W₀ : Config N C.size} {𝔄₀ : Form1 N C.size}
    (hW : W₀ = expMul (C.spacing 0 : ℂ) (Form1.cast S.Φ.D₀.size_eq_N0.symm (Form1.restrictOn (· ∈ fineSet S.Φ.D₀.toSeqDom (Pz (y * Complex.I)).X) (Fz (y * Complex.I)).base)) (S.A.centre.chainOf S.ξ.treated fc).base.toConfig)
    (h𝔄 : 𝔄₀ = logForm (S := C.toScales) W₀ ((Pz (y * Complex.I)).Ub.cast S.Φ.D₀.size_eq_N0.symm)) :
    (Pz (y * Complex.I)).Ub.cast S.Φ.D₀.size_eq_N0.symm = expMul (C.spacing 0 : ℂ) 𝔄₀ W₀ ∧
      (∀ b : Fin 4 × Site C.size, 𝔄₀ b.1 b.2 ∈ G.lieC ∧ C.spacing 0 * ‖𝔄₀ b.1 b.2‖ ≤ K.cb * S.A.h𝒳.layerProfile S.A.hL S.Φ.ρ.ρ₀ b.2 ∧
        ‖(((Pz (y * Complex.I)).Ub.cast S.Φ.D₀.size_eq_N0.symm b.1 b.2 * (W₀ b.1 b.2)⁻¹ : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) - 1‖ < 1) ∧
      (∀ b ∉ bondsIn ((C.pi n S.t.1.label.ord_le).unionSites Yp ∩ (S.t.1.label.support ∪ S.t.1.label.treatedRegion S.ξ.treated)), 𝔄₀ b.1 b.2 = 0) ∧
      ∀ x ∈ (S.A.h𝒳.firstSetting S.A.𝔫.toBoundaryParams S.A.hL ((C.pi n S.t.1.label.ord_le).unionSites D.Y₃)).plusSites,
        unitNorm ((SupportField.restrict (S.A.h𝒳.firstSetting S.A.𝔫.toBoundaryParams S.A.hL ((C.pi n S.t.1.label.ord_le).unionSites D.Y₃)).X (S.A.centre.chainOf S.ξ.treated fc).base).extend 1).toConfig 𝔄₀
          ((S.A.h𝒳.firstSetting S.A.𝔫.toBoundaryParams S.A.hL ((C.pi n S.t.1.label.ord_le).unionSites D.Y₃)).D.spacingAt x) x ≤ K.cb * S.A.h𝒳.layerProfile S.A.hL S.Φ.ρ.ρ₀ x := by
  obtain ⟨hPj, -, hPX, hPU⟩ := hA.fixed (y * Complex.I)
  have hv : S.Φ.ρ.IsValid N S.Φ.D₀.toSeqDom.L := S.hΦ.valid
  have hρc : S.Φ.ρ.c = c := by rw [S.hρ]; rfl
  have hj : (Pz (y * Complex.I)).j = n := hPj.trans hA.order
  have hρ₂ : S.Φ.ρ.ρ₂ (Pz (y * Complex.I)).j = c * S.Φ.ρ.ρ₀ n := by rw [hj, StepRadii.ρ₂, hρc]
  have hL₄ : 4 ≤ C.L := (by norm_num : 4 ≤ 28).trans S.A.hL
  obtain ⟨T₀, hT₀⟩ : ∃ T₀ : Finset (Site C.size), T₀ = (C.pi n S.t.1.label.ord_le).unionSites Yp ∩ (S.t.1.label.support ∪ S.t.1.label.treatedRegion S.ξ.treated) := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q : ℝ, q = 4 * (c * S.Φ.ρ.ρ₀ n) := ⟨_, rfl⟩
  have hq₀ : 0 ≤ q := hq ▸ mul_nonneg (by norm_num) (mul_nonneg hc (hv.ρ₀_nonneg n))
  obtain ⟨h₁, h₂, h₃, h₄⟩ := logForm_of_mem_formedSet S.A.hL S.Φ.D₀ (Q := S.Φ.Q₀) (ρ := S.Φ.ρ) (α := S.Φ.αr) (𝔅 := rootBases S.Φ.c.minimiser S.Φ.c.hr S.Φ.c.hG S.Φ.nb S.Φ.ρ.Kreg S.Φ.ρ.reg S.Φ.D₀) (s := .strict) (p := (Pz (y * Complex.I), Fz (y * Complex.I))) hv (hA.mem y hy) (X₀ := T₀)
    (hT₀ ▸ hPX.trans hA.set) (V := (S.A.centre.chainOf S.ξ.treated fc).base) (hPU.trans hA.gauge) (fun b hb ↦ hA.off (y * Complex.I) b (hT₀ ▸ hb)) (by dsimp only; rw [hρ₂]; exact hsm) (W := W₀) hW (𝔄 := 𝔄₀) h𝔄
  dsimp only at h₂ h₄
  rw [hρ₂, hj, ← hq] at h₂ h₄
  -- the units of the layers
  have hsc (x : Site C.size) : (S.A.h𝒳.chainNewSeq S.A.hL).toDomSeq.sc x ≤ n := (S.A.h𝒳.chainNewSeq S.A.hL).sc_le_of_notMem (by simp [Label.AreSmallOld.chainNewSeq_Ω_succ (h𝒳 := S.A.h𝒳) (hL := S.A.hL)])
  have hprof (x : Site C.size) : 3 * ((1 / 4 : ℝ) ^ (n - (S.A.h𝒳.chainNewSeq S.A.hL).toDomSeq.sc x) * q) ≤ K.cb * S.A.h𝒳.layerProfile S.A.hL S.Φ.ρ.ρ₀ x := by
    have h₅ := hv.quarter_pow_mul_le (hsc x)
    have h₆ : 0 ≤ (2⁻¹ : ℝ) ^ (n - (S.A.h𝒳.chainNewSeq S.A.hL).toDomSeq.sc x) * S.Φ.ρ.ρ₀ ((S.A.h𝒳.chainNewSeq S.A.hL).toDomSeq.sc x) := mul_nonneg (by positivity) (hv.ρ₀_nonneg _)
    calc 3 * ((1 / 4 : ℝ) ^ (n - (S.A.h𝒳.chainNewSeq S.A.hL).toDomSeq.sc x) * q) = 12 * c * ((1 / 4 : ℝ) ^ (n - (S.A.h𝒳.chainNewSeq S.A.hL).toDomSeq.sc x) * S.Φ.ρ.ρ₀ n) := by rw [hq]; ring
      _ ≤ 12 * c * (2⁻¹ ^ (n - (S.A.h𝒳.chainNewSeq S.A.hL).toDomSeq.sc x) * S.Φ.ρ.ρ₀ ((S.A.h𝒳.chainNewSeq S.A.hL).toDomSeq.sc x)) := mul_le_mul_of_nonneg_left h₅ (mul_nonneg (by norm_num) hc)
      _ ≤ _ := mul_le_mul_of_nonneg_right hc' h₆
  have hval (i : ℕ) (hi : i ≤ n) (b : Fin 4 × Site C.size) : C.spacing i * ‖𝔄₀ b.1 b.2‖ ≤ (1 / 4 : ℝ) ^ (n - i) * q := by
    calc C.spacing i * ‖𝔄₀ b.1 b.2‖ ≤ (1 / 4 : ℝ) ^ (n - i) * C.spacing n * ‖𝔄₀ b.1 b.2‖ := mul_le_mul_of_nonneg_right (C.toScales.spacing_le_quarter_pow_mul hL₄ hi) (norm_nonneg _)
      _ = (1 / 4 : ℝ) ^ (n - i) * (C.spacing n * ‖𝔄₀ b.1 b.2‖) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (h₂ b).2.1 (by positivity)
  have hpos (x : Site C.size) : 0 ≤ (1 / 4 : ℝ) ^ (n - (S.A.h𝒳.chainNewSeq S.A.hL).toDomSeq.sc x) * q := mul_nonneg (by positivity) hq₀
  refine ⟨h₁, fun b ↦ ⟨(h₂ b).1, ?_, (h₂ b).2.2⟩, hT₀ ▸ h₃, fun x hx ↦ ?_⟩
  · have h₅ : C.spacing 0 ≤ C.spacing ((S.A.h𝒳.chainNewSeq S.A.hL).toDomSeq.sc b.2) := C.toScales.spacing_monotone (Nat.zero_le _)
    have h₆ := (mul_le_mul_of_nonneg_right h₅ (norm_nonneg (𝔄₀ b.1 b.2))).trans (hval _ (hsc b.2) b)
    linarith only [h₆, hprof b.2, hpos b.2]
  -- the unit norm at a site, from the bounds in the layers
  obtain ⟨-, -, -, hY₄, -, -, -⟩ := (S.isPieceGeometry hR).outerStageDomains (D := D) (hA.stage D hD).1
  rw [(hA.stage D hD).2] at hY₄
  refine (S.A.h𝒳.unitNorm_le_of_layers S.A.hL S.A.𝔫.toBoundaryParams hY₄ (U := (S.A.centre.chainOf S.ξ.treated fc).base) (c := 𝔄₀) (q := fun i ↦ (1 / 4 : ℝ) ^ (n - i) * q) (fun μ w ↦ hval 0 (Nat.zero_le _) (μ, w)) (fun μ w ↦ hval _ (hsc w) (μ, w)) (fun μ ν w _ hw ↦ ?_) hx).trans (hprof x)
  obtain ⟨i, hi⟩ : ∃ i, i = (S.A.h𝒳.chainNewSeq S.A.hL).toDomSeq.sc w := ⟨_, rfl⟩
  have hin : i ≤ n := hi ▸ hsc w
  have hai : 0 < C.spacing i := C.toScales.spacing_pos i
  have h₆ := C.toScales.spacing_le_quarter_pow_mul hL₄ hin
  have h₈ : C.spacing i ^ 2 ≤ (1 / 4 : ℝ) ^ (n - i) * C.spacing n ^ 2 := by
    calc C.spacing i ^ 2 = C.spacing i * C.spacing i := sq _
      _ ≤ (1 / 4 : ℝ) ^ (n - i) * C.spacing n * C.spacing n := mul_le_mul h₆ (C.toScales.spacing_monotone hin) hai.le (hai.le.trans h₆)
      _ = _ := by ring
  rw [← hi]
  refine (mul_le_mul_of_nonneg_right h₈ (norm_nonneg _)).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (h₄ μ ν w (hT₀ ▸ hw)) (by positivity)

end CoreLean.WilsonLoop

end
