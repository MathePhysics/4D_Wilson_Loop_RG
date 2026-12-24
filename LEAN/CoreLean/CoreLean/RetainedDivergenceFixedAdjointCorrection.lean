module

public import CoreLean.RetainedDivergenceFixedAdjointInput

@[expose] public section

/-! The first Landau correction inside the lift transpose. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom SequenceIndex SequenceAverages SequenceOperators PairConcrete
  ConcretePairing SmallFieldBlocks SFBounds BlockFormDirichlet
open scoped Classical Matrix.Norms.L2Operator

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
local notation "RM" => ((S.R * S.L^S.mM : ℕ) : ℝ)
local notation "spc[" x "]" => vectorBlockSpacing S x
set_option quotPrecheck false in
local notation "P[" x "]" => (⟨bc S.toDomSeq x,bc_mem_detB S x⟩ : Bp S)

/-- A fine component evaluated in its determining block is bounded
by the actual weighted local Hölder norm. -/
theorem retainedDivergence_local_weighted_value {ι : Type} [Finite ι] (V : Cfg)
    (w : Bp S → ℝ) (hw : ∀ y, 0 < w y) {β : ℝ} (f : ι → Scalars) (i : ι) (x : Fine) :
    w (P[x]) * spc[x]^2 * ‖f i x‖ ≤ landauLocalHolderNorm V w β (-2) f := by
  let y : Bp S := P[x]
  have hx : Blocks.dinf x y.val < S.L ^ S.toDomSeq.sc y.val := by
    have h := dinf_lt_of_blk S (mem_blk_bc S x)
    exact_mod_cast h
  obtain ⟨A,H,hA,hH,hSum,hVal,_⟩ := local_box_envelopes V w hw β (-2) f y
  have hsp : a0 S * aB S y = spc[x] := by
    unfold aB vectorBlockSpacing y
    rw [sc_bc]
  rw [hsp,show (-2 : ℝ) = ((-2 : ℤ) : ℝ) by norm_num,Real.rpow_intCast,zpow_neg] at hSum
  have hNorm : w y * (A + H) ≤ (spc[x]^2)⁻¹ * landauLocalHolderNorm V w β (-2) f := by
    rw [show ((-2 : ℤ) : ℝ) = (-2 : ℝ) by norm_num] at hSum
    exact hSum
  calc
    _ ≤ w y * spc[x]^2 * (A + H) := mul_le_mul_of_nonneg_left
      ((hVal i x hx).trans (le_add_of_nonneg_right hH)) (mul_nonneg (hw y).le (sq_nonneg _))
    _ = spc[x]^2 * (w y * (A + H)) := by ring
    _ ≤ spc[x]^2 * ((spc[x]^2)⁻¹ * landauLocalHolderNorm V w β (-2) f) :=
      mul_le_mul_of_nonneg_left hNorm (sq_nonneg _)
    _ = _ := by rw [← mul_assoc,mul_inv_cancel₀ (pow_ne_zero 2 (vectorBlockSpacing_pos S x).ne'),one_mul]

/-- Symmetry lets the first Landau correction act on the supported
layer probe. The test field itself may be ambient. -/
theorem retainedDivergence_Hpi_transpose_first_correction (hG : G.LieInput) (ΩD : Set Torus)
    (V : Cfg) (J : Forms) (k : Forms →ₗ[ℂ] Tensors) (s : Forms →ₗ[ℂ] Scalars)
    (m : Forms →ₗ[ℂ] Forms) {β B θ Csum : ℝ} (hB : 0 ≤ B) (hθ : 0 ≤ θ) (hCsum : 0 ≤ Csum)
    (hV : ∀ i x, V i x ∈ G.complexified)
    (hTrans : ∀ y : Bp S, VectorBlockTransports S V y 2) (hRM : 8 * (S.L : ℝ)^2 ≤ RM)
    (hSum : ∀ c : Bp S, (∑ y : Bp S, Real.exp (-(θ * dB S y c))) ≤ Csum)
    (hH : RetainedLinearisingHBound ΩD V (retainedLinearisingHpi hG ΩD V J) B θ)
    (hAnti : ∀ u i j x, k u i j x = -k u j i x)
    (hVertex : ∀ u, dirichletDeltaPi S hG (retainedFunctionalData ΩD V J) u =
      landauDivergenceCurrent V (k u) (s u) (m u))
    (hNorm : ∀ w, landauWeightOfRate θ w → ∀ u, piF1 hG (S.ef ⁻¹' ΩD) u = u →
      retainedDivergenceOperatorSourceNorm V w β (k u) (s u) (m u) ≤ landauFieldNorm V w u)
    (A : lieForms hG) :
    retainedLayerOrderThreeNorm ΩD (retainedLinearisingHpiTranspose hG ΩD V J
      (dirichletDeltaPi S hG (retainedFunctionalData ΩD V J) A.val)) ≤
      ((N : ℝ) * B * Csum * (36 + 8 * (S.L : ℝ)^2)) * landauFieldNorm V (fun _ => 1) A.val := by
  let d := retainedFunctionalData ΩD V J
  let Δ := dirichletDeltaPi S hG d
  let H := retainedLinearisingHpi hG ΩD V J
  let Ht := retainedLinearisingHpiTranspose hG ΩD V J
  let n := landauFieldNorm V (fun _ => 1) A.val
  let C := B * Csum * (36 + 8 * (S.L : ℝ)^2) * n
  let Y := Ht (Δ A.val)
  have hn : 0 ≤ n := landauFieldNorm_nonneg V _ (fun _ => zero_le_one) A.val
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have hCoeff : (N : ℝ) * C = ((N : ℝ) * B * Csum * (36 + 8 * (S.L : ℝ)^2)) * n := by dsimp only [C]; ring
  have hCY : 0 ≤ (N : ℝ) * C := mul_nonneg (Nat.cast_nonneg N) hC
  have hBound : RetainedPairLayerBound ΩD (fun _ => 1) (-3) Y ((N : ℝ) * C) := by
    intro c
    change 1 * c.val.ac^(-(-3 : ℝ)) * ‖Y c‖ ≤ _
    rw [one_mul,neg_neg,show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num,Real.rpow_natCast]
    refine retainedDivergence_layer_test ΩD c Y hC fun Z => ?_
    let ν : Rows[ΩD] := Pi.single c Z
    let u := H ν
    let v (y : Bp S) := Real.exp (θ * dB S y (layerInitialCenter c.val))
    let M := B * (c.val.ac * ‖Z‖)
    have hM : 0 ≤ M := mul_nonneg hB (mul_nonneg c.val.ac_pos.le (norm_nonneg _))
    have hv := retainedLinearisingLocalWeight θ hθ (layerInitialCenter c.val)
    have hf : landauFieldNorm V v u ≤ M := (hH v hv ν).trans
      (mul_le_mul_of_nonneg_left (retainedDivergence_lift_one_row ΩD c θ Z) hB)
    have hNs := (hNorm v hv u (retainedDivergence_Hpi_supported hG ΩD V J ν)).trans hf
    let y : Bp S := P[(0 : Fine)]
    have hk₀ : 0 ≤ landauLocalHolderNorm V v β (-2) (fun i : Fin 4 × Fin 4 => k u i.1 i.2) :=
      solution_holder_local_norm_nonneg V v hv.1 β (-2) _ y
    have hs₀ : 0 ≤ landauLocalHolderNorm V v β (-2) (fun _ : Unit => s u) :=
      solution_holder_local_norm_nonneg V v hv.1 β (-2) _ y
    have hp₀ : 0 ≤ landauValueNorm v (-3) (m u) := solution_holder_norm_nonneg v (fun z => (hv.1 z).le) _ _
    have hk' : landauLocalHolderNorm V v β (-2) (fun i : Fin 4 × Fin 4 => k u i.1 i.2) ≤ M := by
      unfold retainedDivergenceOperatorSourceNorm at hNs
      linarith only [hNs,hs₀,hp₀]
    have hs' : landauLocalHolderNorm V v β (-2) (fun _ : Unit => s u) ≤ M := by
      unfold retainedDivergenceOperatorSourceNorm at hNs
      linarith only [hNs,hk₀,hp₀]
    have hp' : landauValueNorm v (-3) (m u) ≤ M := by
      unfold retainedDivergenceOperatorSourceNorm at hNs
      linarith only [hNs,hk₀,hs₀]
    have hk (i j : Fin 4) (x : Fine) : v (P[x]) * spc[x]^2 * ‖k u i j x‖ ≤ M :=
      (retainedDivergence_local_weighted_value V v hv.1 (β := β)
        (fun i : Fin 4 × Fin 4 => k u i.1 i.2) (i,j) x).trans hk'
    have hs (x : Fine) : v (P[x]) * spc[x]^2 * ‖s u x‖ ≤ M :=
      (retainedDivergence_local_weighted_value V v hv.1 (β := β) (fun _ : Unit => s u) () x).trans hs'
    have hp (i : Fin 4) (x : Fine) : v (P[x]) * spc[x]^3 * ‖m u i x‖ ≤ M := by
      have h := (landauValue_sample_le v (-3) (m u) i x).trans hp'
      simpa only [landauSiteWeight,neg_neg,show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num,Real.rpow_natCast] using h
    have hA (i : Fin 4) (x : Fine) : 1 * spc[x] * ‖A.val i x‖ ≤ n := by
      have h : landauSiteWeight (fun _ => 1) x * spc[x]^(-(-1 : ℝ)) * ‖A.val i x‖ ≤ n :=
        (landauValue_sample_le (fun _ : Bp S => 1) (-1) A.val i x).trans (le_max_left _ _)
      simpa only [landauSiteWeight,neg_neg,Real.rpow_one] using h
    have hD (i j : Fin 4) (x : Fine) : 1 * spc[x]^2 * ‖Dfw (aC S) V i (A.val j) x‖ ≤ n := by
      have h : landauSiteWeight (fun _ => 1) x * spc[x]^(-(-2 : ℝ)) *
          ‖Dfw (aC S) V i (A.val j) x‖ ≤ n :=
        (landauValue_sample_le (fun _ : Bp S => 1) (-2)
          (fun q : Fin 4 × Fin 4 => Dfw (aC S) V q.1 (A.val q.2)) (i,j) x).trans (le_max_right _ _)
      simpa only [landauSiteWeight,neg_neg,show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,Real.rpow_natCast] using h
    have hDs (x : Fine) : 1 * spc[x]^2 * ‖Ds1L (aC S) V A.val x‖ ≤ (8 * (S.L : ℝ)^2) * n := by
      have h := (retained_landau_Ds1_weighted hG V hV hTrans (ρ := 0) le_rfl hRM (fun _ => 1)
        (retainedLinearisingWeight_one 0 le_rfl) A.val A.property).2 x
      simpa only [landauSiteWeight,mul_zero,Real.exp_zero,mul_one] using h
    have h := retainedDivergence_adjoint_trace_bound V (fun _ => 1) v (fun _ => zero_lt_one) hv.1 A.val (m u)
      (k u) (s u) hn (by positivity) (hAnti u) hA hD hDs hk hs hp
    have hvSum : (∑ z : Bp S, (1 * v z)⁻¹) ≤ Csum := by
      simpa only [one_mul,v,← Real.exp_neg] using hSum (layerInitialCenter c.val)
    have hSym : pair1 (aC S) u (Δ A.val) = pair1 (aC S) A.val (Δ u) :=
      (deltaPiFor_symm S d (dirichletGaugeFunction S hG d) u A.val).symm.trans (pairForm1_symm _ _ _)
    change ‖wpair (fun r : retainedLayerBonds S ΩD => r.val.ac^4) ν (Ht (Δ A.val))‖ ≤ _
    rw [retainedDivergence_Ht_pair,hSym,hVertex]
    exact ((h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hvSum hn) (by positivity))).trans_eq
      (by dsimp only [C,M]; ring))
  have hY : retainedLayerOrderThreeNorm ΩD Y ≤ (N : ℝ) * C := (retainedLayerOrderThreeNorm_le ΩD Y hCY).2 hBound
  have h := hY.trans_eq hCoeff
  unfold Y Ht Δ d n at h
  exact h

end

end CoreLean.WalkLocal
