module

public import CoreLean.RetainedTripleSetTransposeRows
public import CoreLean.RetainedTripleSetBounds
public import CoreLean.RetainedTripleSetLocality

@[expose] public section

/-! The weighted lift moments from the physical sources on the enlarged set. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom SequenceIndex SequenceAverages SequenceOperators PairConcrete ConcretePairing
  SFBounds Transports RetainedVariational BlockFormDirichlet
open scoped Classical Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {S : SeqDom} {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Tensors" => Form2 N (SequenceAverages.N0 S)
local notation "Scalars" => Form0 N (SequenceAverages.N0 S)
local notation "Cfg" => Config N (SequenceAverages.N0 S)
local notation "Torus" => Tor (ellT S.L S.mT)
local notation "Rows[" Z "]" => (retainedTripleSetRows Z → Mat)
local notation "spc[" x "]" => vectorBlockSpacing S x
local notation "RM" => ((S.R*S.L^S.mM : ℕ) : ℝ)

private theorem tripleSet_far_forward_zero (hG : G.LieInput) (Z : Set Torus) (V : Cfg)
    (A : retainedTripleFineSpace hG Z) (i : Fin 4) (x : Fine)
    (hx : S.ef x ∉ Z) (hx' : S.ef (x+unit _ i) ∉ Z) :
    Dfw (aC S) V i (A.val i) x = 0 := by
  simp only [Dfw,retainedTripleSet_supported_zero hG Z A i _ hx,
    retainedTripleSet_supported_zero hG Z A i _ hx',Ad,mul_zero,zero_mul,sub_self,smul_zero]

/-- Backward differences of the supported lift use only inverse bonds
supplied by the local representations of the pair. -/
theorem retainedTripleSet_supported_Ds1_bound (hG : G.LieInput) (hCarrier : G.carrier ≤ G.complexified)
    (Z : Set Torus) (V : Cfg) {εp α₁ θ : ℝ} {trivial : Prop}
    (hBg : RetainedTripleSetBackground (G := G) Z V εp α₁ trivial)
    (hα : α₁ ≤ 1/32) (hRM : 8*(S.L : ℝ)^2 ≤ RM) (hθ : 0 ≤ θ)
    (w : Bp S → ℝ) (hw : landauWeightOfRate θ w) (A : retainedTripleFineSpace hG Z) :
    ∀ x, landauSiteWeight w x * spc[x]^2 * ‖Ds1L (aC S) V A.val x‖ ≤
      8 * (S.L : ℝ)^2 * Real.exp (6*θ) * landauFieldNorm V w A.val := by
  apply retained_landau_Ds1_weighted_of_backward_transport V hθ hRM w hw A.val
  intro i x
  let z := x-unit _ i
  let f := Dfw (aC S) V i (A.val i) z
  change ‖Ad (V i z)⁻¹ f‖ ≤ 2*‖f‖
  by_cases hz : S.ef z ∈ retainedTripleSetEnlargement Z
  · exact ((retainedTripleSet_local_bond hCarrier hBg hα i z hz).2 f).2
  · have hz₀ : S.ef z ∉ Z := fun h =>
      hz (retainedTripleSet_mem_enlargement h (by rw [dist_self]; exact (a0_pos S).le))
    have hz₁ : S.ef (z+unit _ i) ∉ Z := fun h =>
      hz (retainedTripleSet_mem_enlargement h (by rw [dist_comm]; exact support_neighbor_dist S z i))
    have h : f = 0 := tripleSet_far_forward_zero hG Z V A i z hz₀ hz₁
    rw [h]
    simp only [Ad,mul_zero,zero_mul,norm_zero,le_refl]

/-- The exact three regional value envelopes used in the trace pairing.
Only the first two components have order minus two. -/
structure RetainedTripleSetSourceValues (Z' : Set Torus) (w : Bp S → ℝ)
    (K : Tensors) (ψ : Scalars) (p : Forms) (MK Mψ Mp : ℝ) : Prop where
  tensor : ∀ i j x, S.ef x ∈ Z' → landauSiteWeight w x * spc[x]^2 * ‖K i j x‖ ≤ MK
  scalar : ∀ x, S.ef x ∈ Z' → landauSiteWeight w x * spc[x]^2 * ‖ψ x‖ ≤ Mψ
  value : ∀ i x, S.ef x ∈ Z' → landauSiteWeight w x * spc[x]^3 * ‖p i x‖ ≤ Mp

/-- The transpose bound only uses the value envelopes of the divergence
source over the actual enlargement. -/
theorem retainedTripleSet_lift_transpose_bound (hG : G.LieInput) (hCarrier : G.carrier ≤ G.complexified)
    (Z : Set Torus) (V : Cfg) (op : RetainedTripleSetOperators hG Z)
    {εp α₁ β B θ σ Csum : ℝ} {trivial : Prop}
    (hBg : RetainedTripleSetBackground (G := G) Z V εp α₁ trivial)
    (hα : α₁ ≤ 1/32) (hRM : 8*(S.L : ℝ)^2 ≤ RM)
    (hB : 0 ≤ B) (hθ : 0 ≤ θ) (hCsum : 0 ≤ Csum)
    (hOp : RetainedTripleSetOperatorBounds hG Z V op β B θ)
    (hSum : ∀ c : Bp S, (∑ y : Bp S, Real.exp (-((θ-σ)*dB S y c))) ≤ Csum)
    (v : Bp S → ℝ) (hv : landauWeightOfRate σ v)
    (K : Tensors) (ψ : Scalars) (p : Forms)
    (hAnti : ∀ i j x, S.ef x ∈ retainedTripleSetEnlargement Z → K i j x = -K j i x)
    {MK Mψ Mp : ℝ} (hMK : 0 ≤ MK) (hMψ : 0 ≤ Mψ) (hMp : 0 ≤ Mp)
    (hSrc : RetainedTripleSetSourceValues (retainedTripleSetEnlargement Z) v K ψ p MK Mψ Mp) :
    retainedTripleSetLayerOrderThreeNorm Z v
      (retainedTripleSetLiftTranspose hG Z op (landauDivergenceCurrent V K ψ p)) ≤
      (N : ℝ) * (B * Real.sqrt N * Csum *
        (32*MK + (8*(S.L : ℝ)^2*Real.exp (6*θ))*Mψ + 4*Mp)) := by
  let Z' := retainedTripleSetEnlargement Z
  let K' : Tensors := fun i j x => if S.ef x ∈ Z' then K i j x else 0
  let ψ' : Scalars := fun x => if S.ef x ∈ Z' then ψ x else 0
  let p' : Forms := fun i x => if S.ef x ∈ Z' then p i x else 0
  let Ht := retainedTripleSetLiftTranspose hG Z op
  let f := landauDivergenceCurrent V K' ψ' p'
  have hComp : retainedTripleCompress hG Z f = retainedTripleCompress hG Z (landauDivergenceCurrent V K ψ p) :=
    retainedTripleSet_current_congr hG (Y := Set.univ) (fun _ _ => Set.subset_univ _) V V
      (fun _ _ _ => rfl) (K',ψ',p') (K,ψ,p)
      (fun _ _ _ hx => ite_eq_left hx) (fun _ hx => ite_eq_left hx) (fun _ _ hx => ite_eq_left hx)
  have hHt : Ht f = Ht (landauDivergenceCurrent V K ψ p) :=
    retainedTripleSetLiftTranspose_compress_congr hG Z op hComp
  have hK' (i j : Fin 4) (x : Fine) : K' i j x = -K' j i x := by
    by_cases hx : S.ef x ∈ Z'
    · simpa only [K',ite_eq_left hx] using hAnti i j x hx
    · simp only [K',ite_eq_right hx,neg_zero]
  have hKv (i j : Fin 4) (x : Fine) : landauSiteWeight v x * spc[x]^2 * ‖K' i j x‖ ≤ MK := by
    by_cases hx : S.ef x ∈ Z'
    · simpa only [K',ite_eq_left hx] using hSrc.tensor i j x hx
    · simpa only [K',ite_eq_right hx,norm_zero,mul_zero] using hMK
  have hψv (x : Fine) : landauSiteWeight v x * spc[x]^2 * ‖ψ' x‖ ≤ Mψ := by
    by_cases hx : S.ef x ∈ Z'
    · simpa only [ψ',ite_eq_left hx] using hSrc.scalar x hx
    · simpa only [ψ',ite_eq_right hx,norm_zero,mul_zero] using hMψ
  have hpv (i : Fin 4) (x : Fine) : landauSiteWeight v x * spc[x]^3 * ‖p' i x‖ ≤ Mp := by
    by_cases hx : S.ef x ∈ Z'
    · simpa only [p',ite_eq_left hx] using hSrc.value i x hx
    · simpa only [p',ite_eq_right hx,norm_zero,mul_zero] using hMp
  let Cdiv := 8*(S.L : ℝ)^2*Real.exp (6*θ)
  let C := B*Real.sqrt N*Csum*(32*MK + Cdiv*Mψ + 4*Mp)
  have hCdiv : 0 ≤ Cdiv := by dsimp only [Cdiv]; positivity
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  change retainedTripleSetLayerOrderThreeNorm Z v (Ht (landauDivergenceCurrent V K ψ p)) ≤ (N : ℝ)*C
  rw [← hHt]
  apply (retainedTripleSetLayerOrderThreeNorm_le Z v _ (mul_nonneg (Nat.cast_nonneg _) hC)).2
  intro c
  let y₀ := layerInitialCenter c.val
  let Yw : Rows[Z] := (v y₀ : ℂ) • Ht f
  have hNorm : v y₀ * c.val.ac^3 * ‖(Ht f) c‖ = c.val.ac^3 * ‖Yw c‖ := by
    rw [show Yw c = (v y₀ : ℂ) • (Ht f) c from rfl,norm_smul,
      Complex.norm_real,Real.norm_of_nonneg (hv.1 y₀).le]
    ring
  change v y₀ * c.val.ac^(-(-3 : ℝ)) * ‖(Ht f) c‖ ≤ _
  rw [neg_neg,show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num,Real.rpow_natCast,hNorm]
  refine retainedDivergence_layer_test_of_spacing (fun b : retainedTripleSetRows Z => b.val.ac)
    c c.val.ac_pos Yw hC fun A => ?_
  let ν : Rows[Z] := Pi.single c A
  let u := retainedTripleSetLift hG Z op ν
  let u₀ : retainedTripleFineSpace hG Z := op.H (piFun hG (retainedTripleSetRows Z) ν)
  let w (y : Bp S) := Real.exp (θ * dB S y y₀)
  let M := B*Real.sqrt N*(c.val.ac*‖A‖)
  have hB' : 0 ≤ B*Real.sqrt N := mul_nonneg hB (Real.sqrt_nonneg _)
  have hM : 0 ≤ M := mul_nonneg hB' (mul_nonneg c.val.ac_pos.le (norm_nonneg _))
  have hw := retainedLinearisingLocalWeight θ hθ y₀
  have hU : landauFieldNorm V w u ≤ M :=
    (retainedTripleSetLift_weighted_bound hG Z V op hB hOp w hw ν).trans
      (mul_le_mul_of_nonneg_left (retainedTripleSet_single_layer_norm Z c θ A) hB')
  have hu (i : Fin 4) (x : Fine) : landauSiteWeight w x * spc[x] * ‖u i x‖ ≤ M := by
    have h := (landauValue_sample_le w (-1) u i x).trans ((le_max_left _ _).trans hU)
    simpa only [neg_neg,Real.rpow_one] using h
  have hD (i j : Fin 4) (x : Fine) : landauSiteWeight w x * spc[x]^2 * ‖Dfw (aC S) V i (u j) x‖ ≤ M := by
    have h := (landauValue_sample_le w (-2) (fun b : Fin 4 × Fin 4 => Dfw (aC S) V b.1 (u b.2)) (i,j) x).trans
      ((le_max_right _ _).trans hU)
    simpa only [neg_neg,show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,Real.rpow_natCast] using h
  have hDs (x : Fine) : landauSiteWeight w x * spc[x]^2 * ‖Ds1L (aC S) V u x‖ ≤ Cdiv*M :=
    (retainedTripleSet_supported_Ds1_bound hG hCarrier Z V hBg hα hRM hθ w hw u₀ x).trans
      (mul_le_mul_of_nonneg_left hU hCdiv)
  have hTrace := retainedDivergence_adjoint_trace_bound V w v hw.1 hv.1 u p' K' ψ' hM hCdiv hK' hu hD hDs
    hKv hψv hpv
  have hWt : (∑ y : Bp S, (w y*v y)⁻¹)*v y₀ ≤ Csum :=
    retainedDivergence_exp_weight_sum v hv y₀ (hSum y₀)
  have hS : 0 ≤ 32*MK + Cdiv*Mψ + 4*Mp := by positivity
  change ‖wpair (fun b : retainedTripleSetRows Z => b.val.ac^4) ν ((v y₀ : ℂ) • Ht f)‖ ≤ _
  rw [map_smul,norm_smul,Complex.norm_real,Real.norm_of_nonneg (hv.1 y₀).le,
    retainedTripleSetLiftTranspose_pair]
  refine (mul_le_mul_of_nonneg_left hTrace (hv.1 y₀).le).trans ?_
  calc
    _ = ((∑ y : Bp S, (w y*v y)⁻¹)*v y₀)*M*(32*MK + Cdiv*Mψ + 4*Mp) := by ring
    _ ≤ Csum*M*(32*MK + Cdiv*Mψ + 4*Mp) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hWt hM) hS
    _ = _ := by dsimp only [C,M]; ring

end

end CoreLean.WalkLocal
