module

public import CoreLean.RetainedTripleFixedPointStatement
public import CoreLean.RetainedDivergenceFixedTranspose
public import CoreLean.RetainedPotentialFormula

@[expose] public section

/-! The Lie-valued lifts and their trace bounds in the supported triple. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom SequenceIndex SequenceAverages SequenceOperators PairConcrete
  BlockFormDirichlet ConcretePairing SmallFieldBlocks SFBounds
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {S : SeqDom} {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Scalars" => Form0 N (SequenceAverages.N0 S)
local notation "Tensors" => Form2 N (SequenceAverages.N0 S)
local notation "Cfg" => Config N (SequenceAverages.N0 S)
local notation "Torus" => Tor (ellT S.L S.mT)
local notation "Rows[" ΩD "]" => (retainedLayerBonds S ΩD → Mat)
local notation "Space[" hG "," ΩD "]" => retainedTripleFineSpace hG ΩD
local notation "spc[" x "]" => vectorBlockSpacing S x
local notation "RM" => ((S.R * S.L ^ S.mM : ℕ) : ℝ)

omit [NeZero N] in
theorem retainedTripleFineSpace_mem_lie (hG : G.LieInput) (ΩD : Set Torus) (A : Space[hG,ΩD]) :
    A.val ∈ lieForms hG := by
  obtain ⟨B, hB⟩ := A.property
  exact hB ▸ QLieC.piF1_mem hG (S.ef ⁻¹' ΩD) B

omit [NeZero N] in
theorem retainedTripleCompress_self (hG : G.LieInput) (ΩD : Set Torus) (A : Space[hG,ΩD]) :
    retainedTripleCompress hG ΩD A.val = A := by
  apply Subtype.ext
  obtain ⟨B, hB⟩ := A.property
  change piF1 hG (S.ef ⁻¹' ΩD) A.val = A.val
  rw [← hB, piF1_idem]

omit [NeZero N] in
theorem retainedTripleCompress_lie_projection (hG : G.LieInput) (ΩD : Set Torus) (A : Forms) :
    retainedTripleCompress hG ΩD (piF1 hG Set.univ A) = retainedTripleCompress hG ΩD A := by
  apply Subtype.ext
  funext μ x
  change (bondsOf (S.ef ⁻¹' ΩD) μ).indicator (fun y => piProj hG (piF1 hG Set.univ A μ y)) x =
    (bondsOf (S.ef ⁻¹' ΩD) μ).indicator (fun y => piProj hG (A μ y)) x
  by_cases hx : x ∈ bondsOf (S.ef ⁻¹' ΩD) μ
  · have hAll : x ∈ bondsOf Set.univ μ := ⟨Set.mem_univ _, Set.mem_univ _⟩
    have h : piF1 hG Set.univ A μ x = piProj hG (A μ x) := by
      change (bondsOf Set.univ μ).indicator (fun y => piProj hG (A μ y)) x = _
      exact Set.indicator_of_mem hAll _
    rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, h, piProj_idem]
  · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx]

omit [NeZero N] in
theorem retainedTripleLift_eq (hG : G.LieInput) (ΩD : Set Torus) (op : RetainedTripleOperators hG ΩD)
    (ν : Rows[ΩD]) (hν : ∀ c, ν c ∈ G.lieC) : retainedTripleLift hG ΩD op ν = (op.H ν).val := by
  have he : piFun hG (retainedLayerBonds S ΩD) ν = ν := funext fun c => RelativeAverage.piProj_self hG (hν c)
  change (op.H (piFun hG (retainedLayerBonds S ΩD) ν)).val = _
  rw [he]

omit [NeZero N] in
theorem retainedTripleLift_mem (hG : G.LieInput) (ΩD : Set Torus) (op : RetainedTripleOperators hG ΩD)
    (ν : Rows[ΩD]) : retainedTripleLift hG ΩD op ν ∈ lieForms hG :=
  retainedTripleFineSpace_mem_lie hG ΩD (op.H (piFun hG (retainedLayerBonds S ΩD) ν))

theorem retainedTripleResponseNorm_field_le (V : Cfg) (w : Bp S → ℝ) (hw : ∀ y, 0 < w y)
    (β : ℝ) (A : Forms) : landauFieldNorm V w A ≤ retainedTripleResponseNorm V w β A := by
  let y : Bp S := ⟨bc S.toDomSeq 0,bc_mem_detB S 0⟩
  exact le_add_of_nonneg_right (solution_holder_local_norm_nonneg V w hw β (-2)
    (fun i : Fin 4 × Fin 4 => Dfw (aC S) V i.1 (A i.2)) y)

/-- The ambient extension of the lift has the same response bound with
the norm of the layer Lie projection. -/
theorem retainedTripleLift_response_bound (hG : G.LieInput) (ΩD : Set Torus) (V : Cfg)
    (op : RetainedTripleOperators hG ΩD) {β B θ : ℝ} (hB : 0 ≤ B)
    (h : RetainedTripleOperatorBounds hG ΩD V op β B θ)
    (w : Bp S → ℝ) (hw : landauWeightOfRate θ w) (ν : Rows[ΩD]) :
    retainedTripleResponseNorm V w β (retainedTripleLift hG ΩD op ν) ≤
      (B * Real.sqrt N) * retainedLinearisingLayerNorm ΩD w ν := by
  let π := piFun hG (retainedLayerBonds S ΩD)
  let m := retainedLinearisingLayerNorm ΩD w ν
  have hm : 0 ≤ m := retainedLinearisingLayerNorm_nonneg ΩD w (fun y => (hw.1 y).le) ν
  have hν : ∀ c, π ν c ∈ G.lieC := fun c => proj_mem hG (ν c)
  have hmπ : retainedLinearisingLayerNorm ΩD w (π ν) ≤ Real.sqrt N * m := by
    apply (retainedLinearisingLayerNorm_le ΩD w (π ν) (mul_nonneg (Real.sqrt_nonneg _) hm)).2
    intro c
    let w₀ := retainedAverageLayerWeight S w (-1) c.val
    have hw₀ : 0 ≤ w₀ := mul_nonneg (hw.1 _).le (Real.rpow_nonneg c.val.ac_pos.le _)
    have he := (retainedLinearisingLayerNorm_le ΩD w ν hm).1 le_rfl c
    change w₀ * ‖ν c‖ ≤ m at he
    change w₀ * ‖piProj hG (ν c)‖ ≤ Real.sqrt N * m
    calc
      _ ≤ w₀ * (Real.sqrt N * ‖ν c‖) := mul_le_mul_of_nonneg_left (opNorm_proj_le hG _) hw₀
      _ = Real.sqrt N * (w₀ * ‖ν c‖) := mul_left_comm _ _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left he (Real.sqrt_nonneg _)
  have hH := (h.lift w hw (π ν) hν).1
  calc
    _ ≤ B * retainedLinearisingLayerNorm ΩD w (π ν) := hH
    _ ≤ B * (Real.sqrt N * m) := mul_le_mul_of_nonneg_left hmπ hB
    _ = _ := by rw [mul_assoc]

/-- The full-matrix field estimate used by the linearising equation. -/
theorem retainedTripleLift_bound (hG : G.LieInput) (ΩD : Set Torus) (V : Cfg)
    (op : RetainedTripleOperators hG ΩD) {β B θ : ℝ} (hB : 0 ≤ B)
    (h : RetainedTripleOperatorBounds hG ΩD V op β B θ) :
    RetainedLinearisingHBound ΩD V (retainedTripleLift hG ΩD op) (B * Real.sqrt N) θ :=
  fun w hw ν => (retainedTripleResponseNorm_field_le V w hw.1 β _).trans
    (retainedTripleLift_response_bound hG ΩD V op hB h w hw ν)

/-- The weighted trace transpose of the actual layer Lie lift of the triple. -/
theorem retainedTripleLift_transpose_bound (hG : G.LieInput) (ΩD : Set Torus) (V : Cfg)
    (op : RetainedTripleOperators hG ΩD) {β B θ σ Csum : ℝ} (hB : 0 ≤ B) (hθ : 0 ≤ θ)
    (h : RetainedTripleOperatorBounds hG ΩD V op β B θ)
    (hV : ∀ i x, V i x ∈ G.complexified)
    (hTrans : ∀ y : Bp S, VectorBlockTransports S V y 2) (hRM : 8 * (S.L : ℝ)^2 ≤ RM)
    (hCsum : 0 ≤ Csum) (hSum : ∀ c : Bp S, (∑ y : Bp S, Real.exp (-((θ - σ) * dB S y c))) ≤ Csum)
    (v : Bp S → ℝ) (hv : landauWeightOfRate σ v)
    (K : Tensors) (ψ : Scalars) (p : Forms) (hKanti : ∀ i j x, K i j x = -K j i x)
    {MK Mψ Mp : ℝ} (hMK : 0 ≤ MK) (hMψ : 0 ≤ Mψ) (hMp : 0 ≤ Mp)
    (hK : ∀ i j x, landauSiteWeight v x * spc[x]^2 * ‖K i j x‖ ≤ MK)
    (hψ : ∀ x, landauSiteWeight v x * spc[x]^2 * ‖ψ x‖ ≤ Mψ)
    (hp : ∀ i x, landauSiteWeight v x * spc[x]^3 * ‖p i x‖ ≤ Mp) :
    RetainedPairLayerBound ΩD v (-3)
      (retainedDivergenceLiftTranspose ΩD (retainedTripleLift hG ΩD op) (landauDivergenceCurrent V K ψ p))
      ((N : ℝ) * (B * Real.sqrt N * Csum *
        (32 * MK + (8 * (S.L : ℝ)^2 * Real.exp (6 * θ)) * Mψ + 4 * Mp))) :=
  retained_divergence_lift_transpose_weighted hG ΩD V (retainedTripleLift hG ΩD op)
    (retainedDivergenceLiftTranspose ΩD (retainedTripleLift hG ΩD op))
    (retainedDivergence_liftTranspose_pair ΩD (retainedTripleLift hG ΩD op))
    (retainedTripleLift_mem hG ΩD op) hV hTrans hRM (mul_nonneg hB (Real.sqrt_nonneg _)) hθ hCsum hSum
    (retainedTripleLift_bound hG ΩD V op hB h) v hv K ψ p hKanti hMK hMψ hMp hK hψ hp

omit [NeZero N] in
/-- The polarized formula of the quadratic correction built with the triple's lift. -/
theorem retainedTripleQuadraticOperator_pair (hG : G.LieInput) (ΩD : Set Torus) (V : Cfg)
    (J : Forms) (op : RetainedTripleOperators hG ΩD)
    (hSym : ∀ A B, retainedConstraintQuadratic ΩD V A B = retainedConstraintQuadratic ΩD V B A)
    (A B : Forms) :
    pairForm1 (aC S) (retainedTripleQuadraticOperator hG ΩD V J op A) B =
      2 * pairForm1 (aC S) (retainedTripleLift hG ΩD op (retainedConstraintQuadratic ΩD V A B)) J := by
  unfold retainedTripleQuadraticOperator
  rw [symOp_spec]
  simp only [LinearMap.smul_apply, LinearMap.compr₂_apply, LinearMap.comp_apply, smul_eq_mul]
  change (2 : ℂ)⁻¹ *
    (2 * pairForm1 (aC S) (retainedTripleLift hG ΩD op (retainedConstraintQuadratic ΩD V A B)) J +
      2 * pairForm1 (aC S) (retainedTripleLift hG ΩD op (retainedConstraintQuadratic ΩD V B A)) J) = _
  rw [hSym B A]
  ring

omit [NeZero N] in
/-- The physical quadratic correction is the transpose of the mixed
quadratic relative average applied to the triple's transposed current. -/
theorem retainedTripleQuadraticOperator_apply (hG : G.LieInput) (ΩD : Set Torus) (V : Cfg)
    (J : Forms) (op : RetainedTripleOperators hG ΩD)
    (hSym : ∀ A B, retainedConstraintQuadratic ΩD V A B = retainedConstraintQuadratic ΩD V B A) (A : Forms) :
    retainedTripleQuadraticOperator hG ΩD V J op A = retainedConstraintTranspose ΩD
      ((2 : ℂ) • LinearMap.pi (fun c : retainedLayerBonds S ΩD => (LinearMap.proj c.val).comp
        (C2 S (fun _ => True) (fun W : Matˣ => LogM (W : Mat)) V A)))
      (retainedDivergenceLiftTranspose ΩD (retainedTripleLift hG ΩD op) J) := by
  let P := pairForm1 (aC S) (N := N) (n := SequenceAverages.N0 S)
  let Q := wpair (N := N) (fun c : retainedLayerBonds S ΩD => c.val.ac^4)
  let H := retainedTripleLift hG ΩD op
  let μ := retainedDivergenceLiftTranspose ΩD H J
  let L : Forms →ₗ[ℂ] Rows[ΩD] := (2 : ℂ) • LinearMap.pi fun c : retainedLayerBonds S ΩD =>
    (LinearMap.proj c.val).comp (C2 S (fun _ => True) (fun W : Matˣ => LogM (W : Mat)) V A)
  apply sub_eq_zero.1
  apply (pairForm1_nondegenerate (a0_pos S)).1
  intro B
  change P (retainedTripleQuadraticOperator hG ΩD V J op A - retainedConstraintTranspose ΩD L μ) B = 0
  rw [map_sub, LinearMap.sub_apply, sub_eq_zero]
  calc
    _ = 2 * P (H (retainedConstraintQuadratic ΩD V A B)) J :=
      retainedTripleQuadraticOperator_pair hG ΩD V J op hSym A B
    _ = 2 * Q (retainedConstraintQuadratic ΩD V A B) μ := by
      rw [show P (H (retainedConstraintQuadratic ΩD V A B)) J =
        Q (retainedConstraintQuadratic ΩD V A B) μ from
          (pairForm1_apply _ _ _).trans (retainedDivergence_liftTranspose_pair ΩD H J _).symm]
    _ = Q μ (L B) := by
      rw [wpair_symm _ μ]
      change 2 * Q (retainedConstraintQuadratic ΩD V A B) μ = Q ((2 : ℂ) • retainedConstraintQuadratic ΩD V A B) μ
      rw [map_smul, LinearMap.smul_apply, smul_eq_mul]
    _ = _ := (transpose_spec _ _ _ _ _ _).symm

/-- The actual supported triple gradient, with the fine compression applied
to the physical trace formula for the given lift. -/
theorem retainedTripleGradient_formula (hG : G.LieInput) (ΩD : Set Torus) (V : Cfg)
    (hV : ∀ i x, V i x ∈ G.complexified) (J : Forms) (op : RetainedTripleOperators hG ΩD)
    (D : Forms → Rows[ΩD]) (A : Space[hG,ΩD]) (hD : AnalyticAt ℂ D A.val) :
    let H := retainedTripleLift hG ΩD op
    let Ht := retainedDivergenceLiftTranspose ΩD H
    retainedTripleGradient hG ΩD V J op D A = retainedTripleCompress hG ΩD
      (retainedPotentialGradientExpressionForLift hG ΩD V J H Ht D (hessLin (aC S) hG (aC_ne S) V) A.val) := by
  intro H Ht
  let A' : lieForms (n := SequenceAverages.N0 S) hG := ⟨A.val, retainedTripleFineSpace_mem_lie hG ΩD A⟩
  have hp : retainedLieProjection hG A.val = A' := retainedLieProjection_self hG A'
  have hH (ν : Rows[ΩD]) : H ν ∈ lieForms hG := retainedTripleLift_mem hG ΩD op ν
  let Δ := hessLin (aC S) hG (aC_ne S) V
  have hΔ (B : Forms) (hB : B ∈ lieForms hG) (C : Forms) (hC : C ∈ lieForms hG) :
      pair1 (aC S) B (Δ C) = pair1 (aC S) C (Δ B) :=
    pair1_hessOp_symm (aC S) hG (aC_ne S) V hB hC
  have hFormula := retained_potential_gradient_of_lift hG ΩD V hV J H Ht hH
    (retainedDivergence_liftTranspose_pair ΩD H) D Δ hΔ A' hD
  unfold retainedTripleGradient
  rw [hp]
  change retainedTripleCompress hG ΩD (retainedPotentialGradient hG _ A') = _
  rw [show retainedPotentialGradient hG (fun B : lieForms hG => retainedTriplePotential hG ΩD V J op D B.val) A' =
      piF1 hG Set.univ (retainedPotentialGradientExpressionForLift hG ΩD V J H Ht D Δ A.val) from hFormula]
  apply retainedTripleCompress_lie_projection

end

end CoreLean.WalkLocal
