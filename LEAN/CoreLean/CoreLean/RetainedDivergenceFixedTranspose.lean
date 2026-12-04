import CoreLean.RetainedDivergenceFixedPointStatement
import CoreLean.RetainedLandauDivergenceGauge
import CoreLean.SFShellDecay

/-! The retained Landau lift transposed onto a divergence source. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom SequenceIndex SequenceAverages SequenceOperators PairConcrete
  ConcretePairing SmallFieldBlocks SFBounds BlockFormDirichlet Matrix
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
local notation "spc[" x "]" => vectorBlockSpacing S x
set_option quotPrecheck false in
local notation "P[" x "]" => (⟨bc S.toDomSeq x,bc_mem_detB S x⟩ : Bp S)
local notation "RM" => ((S.R * S.L^S.mM : ℕ) : ℝ)

private theorem retainedDivergence_trace_volume (f : Bp S → ℝ) :
    (∑ x : Fine, (a0 S)^4 * (spc[x]^4)⁻¹ * f (P[x])) = ∑ y : Bp S, f y := by
  let g (x : Fine) := if h : x ∈ detB S.toDomSeq then f ⟨x,h⟩ else 0
  have hg (y : Bp S) : g y.val = f y := dite_eq_left y.property
  have h := sum_fine_bc S g
  rw [← Finset.sum_coe_sort (detB S.toDomSeq) g] at h
  rw [Finset.sum_congr rfl fun y _ => hg y] at h
  refine (Finset.sum_congr rfl fun x _ => ?_).trans h
  rw [hg (P[x])]
  change (a0 S)^4 * ((a0 S * (S.L : ℝ) ^ S.toDomSeq.sc x)^4)⁻¹ * f (P[x]) =
    ((S.L : ℝ) ^ (4 * S.toDomSeq.sc (bc S.toDomSeq x)))⁻¹ * f (P[x])
  rw [sc_bc, mul_pow, ← pow_mul, Nat.mul_comm (S.toDomSeq.sc x) 4]
  field_simp [(a0_pos S).ne', (show (S.L : ℝ) ≠ 0 by exact_mod_cast S.Lpos.ne')]

private theorem retainedDivergence_pair0_bound (w : Bp S → ℝ) (hw : ∀ y, 0 < w y)
    (u v : Scalars) (m k : ℕ) (hmk : m + k = 4) {A B : ℝ} (hA : 0 ≤ A)
    (hu : ∀ x, w (P[x]) * spc[x]^m * ‖u x‖ ≤ A)
    (hv : ∀ x, spc[x]^k * ‖v x‖ ≤ B) :
    ‖pair0 (aC S) u v‖ ≤ (∑ y : Bp S, (w y)⁻¹) * (A * B) := by
  unfold pair0
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.sum_mul]
  calc
    _ ≤ ∑ x : Fine, ((a0 S)^4 * (spc[x]^4)⁻¹ * (w (P[x]))⁻¹) * (A * B) := by
      refine Finset.sum_le_sum fun x _ => ?_
      have hx := vectorBlockSpacing_pos S x
      have hProd : (w (P[x]) * spc[x]^4) * (‖u x‖ * ‖v x‖) ≤ A * B := by
        calc
          _ = (w (P[x]) * spc[x]^m * ‖u x‖) * (spc[x]^k * ‖v x‖) := by
            rw [← hmk, pow_add]
            ring
          _ ≤ _ := mul_le_mul (hu x) (hv x) (by positivity) hA
      have hVal := (le_inv_mul_iff₀ (mul_pos (hw _) (pow_pos hx 4))).2 hProd
      have hTr := (norm_ntr_le_opNorm (u x * v x)).trans (norm_mul_le _ _)
      have ha : ‖(aC S)^4‖ = (a0 S)^4 := by
        rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg (a0_pos S).le]
      rw [norm_mul, ha]
      exact (mul_le_mul_of_nonneg_left (hTr.trans hVal) (by positivity)).trans_eq (by
        rw [mul_inv]
        ring)
    _ = _ := by
      rw [← Finset.sum_mul, retainedDivergence_trace_volume (fun y => (w y)⁻¹), Finset.sum_mul]

private theorem retainedDivergence_layer_test (ΩD : Set Torus) (c : retainedLayerBonds S ΩD)
    (Y : Rows[ΩD]) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ Z : Mat, ‖wpair (fun p : retainedLayerBonds S ΩD => p.val.ac^4) (Pi.single c Z) Y‖ ≤
      c.val.ac * C * ‖Z‖) :
    c.val.ac^3 * ‖Y c‖ ≤ (N : ℝ) * C := by
  let Z := Y c
  have ha := c.val.ac_pos
  have h₀ := h Zᴴ
  rw [wpair_apply, Finset.sum_eq_single c] at h₀
  · simp only [Pi.single_eq_same, Matrix.l2_opNorm_conjTranspose] at h₀
    change ‖(c.val.ac : ℂ)^4 * ntr (Zᴴ * Z)‖ ≤ c.val.ac * C * ‖Z‖ at h₀
    rw [Schur.ntr_conj_self] at h₀
    rw [norm_mul,norm_pow,Complex.norm_real,Real.norm_of_nonneg ha.le,
      Complex.norm_real,Real.norm_of_nonneg (sq_nonneg _)] at h₀
    have hSq : c.val.ac^3 * hs Z^2 ≤ C * ‖Z‖ := by
      apply le_of_mul_le_mul_left _ ha
      calc
        _ = c.val.ac^4 * hs Z^2 := by ring
        _ ≤ c.val.ac * C * ‖Z‖ := h₀
        _ = _ := by ring
    have hNorm := opNorm_le_sqrt_mul_hs Z
    change c.val.ac^3 * ‖Z‖ ≤ _
    by_cases hZ : hs Z = 0
    · have hzero : ‖Z‖ = 0 := le_antisymm (by simpa only [hZ,mul_zero] using hNorm) (norm_nonneg _)
      rw [hzero,mul_zero]
      positivity
    · have hpos : 0 < hs Z := lt_of_le_of_ne (hs_nonneg _) (Ne.symm hZ)
      have hz : c.val.ac^3 * hs Z ≤ C * Real.sqrt N := by
        apply le_of_mul_le_mul_left _ hpos
        calc
          _ = c.val.ac^3 * hs Z^2 := by ring
          _ ≤ C * ‖Z‖ := hSq
          _ ≤ _ := (mul_le_mul_of_nonneg_left hNorm hC).trans_eq (by ring)
      calc
        _ ≤ Real.sqrt N * (c.val.ac^3 * hs Z) := by
          exact (mul_le_mul_of_nonneg_left hNorm (by positivity)).trans_eq (by ring)
        _ ≤ Real.sqrt N * (C * Real.sqrt N) := mul_le_mul_of_nonneg_left hz (Real.sqrt_nonneg _)
        _ = _ := by rw [mul_left_comm,Real.mul_self_sqrt (Nat.cast_nonneg _),mul_comm]
  · intro p _ hp
    simp [Pi.single_eq_of_ne hp,ntr]
  · simp

/-- Pair the retained layer transpose with its physical fine lift. -/
theorem retainedDivergence_Ht_pair (hG : G.LieInput) (ΩD : Set Torus)
    (V : Cfg) (J W : Forms) (ν : Rows[ΩD]) :
    wpair (fun c : retainedLayerBonds S ΩD => c.val.ac^4) ν (retainedLinearisingHpiTranspose hG ΩD V J W) =
      pair1 (aC S) (retainedLinearisingHpi hG ΩD V J ν) W := by
  let H := dirichletHpi hG ΩD V J
  let Ht := transpose (pairLB S N) (pairForm1 (aC S)) (pairLB_nondegenerate S N) H
  calc
    _ = pairLB S N (extendLayerData S ν) (Ht W) := by
      rw [extendLayerData_pair]
      simp only [retainedLinearisingHpiTranspose,LinearMap.comp_apply,wpair_apply,Complex.ofReal_pow]
      rfl
    _ = pairLB S N (Ht W) (extendLayerData S ν) := pairLB_symm S N _ _
    _ = pairForm1 (aC S) W (H (extendLayerData S ν)) := transpose_spec _ _ _ _ _ _
    _ = _ := by
      rw [pairForm1_symm, ← retainedLayerExtendL_eq ΩD ν]
      rfl

private theorem retainedDivergence_lift_one_row (ΩD : Set Torus) (c : retainedLayerBonds S ΩD)
    (θ : ℝ) (Z : Mat) :
    retainedLinearisingLayerNorm ΩD (fun y => Real.exp (θ * dB S y (layerInitialCenter c.val)))
      (Pi.single c Z) ≤ c.val.ac * ‖Z‖ := by
  apply (retainedLinearisingLayerNorm_le ΩD _ _ (mul_nonneg c.val.ac_pos.le (norm_nonneg _))).2
  intro d
  change Real.exp (θ * dB S (layerInitialCenter d.val) (layerInitialCenter c.val)) *
    d.val.ac^(-(-1 : ℝ)) * ‖(Pi.single c Z : Rows[ΩD]) d‖ ≤ _
  by_cases hd : d = c
  · subst d
    simp only [dB, S.dF_self, mul_zero, Real.exp_zero, neg_neg,Real.rpow_one,one_mul,Pi.single_eq_same]
    exact le_rfl
  · rw [Pi.single_eq_of_ne hd,norm_zero,mul_zero]
    exact mul_nonneg c.val.ac_pos.le (norm_nonneg _)

private theorem retainedDivergence_adjoint_trace_bound (V : Cfg) (w : Bp S → ℝ)
    (hw : ∀ y, 0 < w y) (u p : Forms) (K : Tensors) (ψ : Scalars)
    {M MK Mψ Mp Cdiv : ℝ} (hM : 0 ≤ M) (hCdiv : 0 ≤ Cdiv)
    (hKanti : ∀ i j x, K i j x = -K j i x)
    (hu : ∀ i x, w (P[x]) * spc[x] * ‖u i x‖ ≤ M)
    (hD : ∀ i j x, w (P[x]) * spc[x]^2 * ‖Dfw (aC S) V i (u j) x‖ ≤ M)
    (hDs : ∀ x, w (P[x]) * spc[x]^2 * ‖Ds1L (aC S) V u x‖ ≤ Cdiv * M)
    (hK : ∀ i j x, spc[x]^2 * ‖K i j x‖ ≤ MK)
    (hψ : ∀ x, spc[x]^2 * ‖ψ x‖ ≤ Mψ)
    (hp : ∀ i x, spc[x]^3 * ‖p i x‖ ≤ Mp) :
    ‖pair1 (aC S) u (landauDivergenceCurrent V K ψ p)‖ ≤
      (∑ y : Bp S, (w y)⁻¹) * M * (32 * MK + Cdiv * Mψ + 4 * Mp) := by
  let R := ∑ y : Bp S, (w y)⁻¹
  have hR : 0 ≤ R := Finset.sum_nonneg fun y _ => inv_nonneg.mpr (hw y).le
  have hMK : 0 ≤ MK := (by positivity : 0 ≤ spc[(0 : Fine)]^2 * ‖K 0 0 0‖).trans (hK 0 0 0)
  have hCurl (i j : Fin 4) (x : Fine) :
      w (P[x]) * spc[x]^2 * ‖D1 (aC S) V u i j x‖ ≤ 2 * M := by
    change w (P[x]) * spc[x]^2 * ‖Dfw (aC S) V i (u j) x - Dfw (aC S) V j (u i) x‖ ≤ _
    refine (mul_le_mul_of_nonneg_left (norm_sub_le _ _) (by positivity [hw (P[x])])).trans ?_
    rw [mul_add,two_mul]
    exact add_le_add (hD i j x) (hD j i x)
  have hTensor : ‖pair2 (aC S) (D1 (aC S) V u) K‖ ≤ 16 * (R * (2 * M * MK)) := by
    unfold pair2
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ i : Fin 4, ∑ j : Fin 4, R * (2 * M * MK) := by
        refine Finset.sum_le_sum fun i _ => (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
        by_cases hij : i < j
        · simp only [ite_eq_left hij]
          exact retainedDivergence_pair0_bound w hw (D1 (aC S) V u i j) (K i j)
            2 2 (by norm_num) (by positivity) (hCurl i j) (hK i j)
        · simp only [ite_eq_right hij,norm_zero]
          positivity
      _ = _ := by simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]; ring
  have hScalar : ‖pair0 (aC S) (Ds1L (aC S) V u) ψ‖ ≤ R * ((Cdiv * M) * Mψ) :=
    retainedDivergence_pair0_bound w hw _ _ 2 2 (by norm_num) (mul_nonneg hCdiv hM) hDs hψ
  have hValue : ‖pair1 (aC S) u p‖ ≤ 4 * (R * (M * Mp)) := by
    unfold pair1
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _ : Fin 4, R * (M * Mp) := Finset.sum_le_sum fun i _ =>
        retainedDivergence_pair0_bound w hw (u i) (p i) 1 3 (by norm_num) hM
          (fun x => by simpa only [pow_one] using hu i x) (hp i)
      _ = _ := by simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul, Nat.cast_ofNat]
  have hScalarPair : pair1 (aC S) u (D0 (aC S) V ψ) = pair0 (aC S) (Ds1L (aC S) V u) ψ := by
    rw [pair1_comm', pair1_D0, pair0_comm']
    rfl
  have hAnti : ∀ i j : Fin 4, i ≠ j → K j i = fun x => -K i j x :=
    fun i j _ => funext (hKanti j i)
  rw [landauDivergenceCurrent,pair1_add_right,pair1_add_right, ← pair2_D1 (aC S) V u K hAnti, hScalarPair]
  exact ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add hTensor hScalar)) hValue)).trans_eq
    (by ring)

/-- The weighted retained lift gives the order-minus-three bound on
its transpose for all three divergence sources. -/
theorem retained_divergence_Hpi_transpose (hG : G.LieInput) (ΩD : Set Torus) (V : Cfg)
    (J : Forms) (hV : ∀ i x, V i x ∈ G.complexified)
    (hTrans : ∀ y : Bp S, VectorBlockTransports S V y 2)
    (hRM : 8 * (S.L : ℝ)^2 ≤ RM)
    {B θ Csum : ℝ} (hB : 0 ≤ B) (hθ : 0 ≤ θ) (hCsum : 0 ≤ Csum)
    (hSum : ∀ c : Bp S, (∑ y : Bp S, Real.exp (-(θ * dB S y c))) ≤ Csum)
    (hH : RetainedLinearisingHBound ΩD V (retainedLinearisingHpi hG ΩD V J) B θ)
    (K : Tensors) (ψ : Scalars) (p : Forms) (hKanti : ∀ i j x, K i j x = -K j i x)
    {MK Mψ Mp : ℝ} (hMK : 0 ≤ MK) (hMψ : 0 ≤ Mψ) (hMp : 0 ≤ Mp)
    (hK : ∀ i j x, spc[x]^2 * ‖K i j x‖ ≤ MK)
    (hψ : ∀ x, spc[x]^2 * ‖ψ x‖ ≤ Mψ)
    (hp : ∀ i x, spc[x]^3 * ‖p i x‖ ≤ Mp) :
    RetainedPairLayerBound ΩD (fun _ => 1) (-3)
      (retainedLinearisingHpiTranspose hG ΩD V J (landauDivergenceCurrent V K ψ p))
      ((N : ℝ) * (B * Csum * (32 * MK + (8 * (S.L : ℝ)^2 * Real.exp (6 * θ)) * Mψ + 4 * Mp))) := by
  intro c
  let f := landauDivergenceCurrent V K ψ p
  let Y := retainedLinearisingHpiTranspose hG ΩD V J f
  let Cdiv := 8 * (S.L : ℝ)^2 * Real.exp (6 * θ)
  let C := B * Csum * (32 * MK + Cdiv * Mψ + 4 * Mp)
  change 1 * c.val.ac^(-(-3 : ℝ)) * ‖Y c‖ ≤ (N : ℝ) * C
  rw [one_mul,neg_neg,show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num,Real.rpow_natCast]
  have hCdiv : 0 ≤ Cdiv := by dsimp only [Cdiv]; positivity
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  refine retainedDivergence_layer_test ΩD c Y hC fun Z => ?_
  let ν : Rows[ΩD] := Pi.single c Z
  let u := retainedLinearisingHpi hG ΩD V J ν
  let w (y : Bp S) := Real.exp (θ * dB S y (layerInitialCenter c.val))
  let M := B * (c.val.ac * ‖Z‖)
  have hM : 0 ≤ M := mul_nonneg hB (mul_nonneg c.val.ac_pos.le (norm_nonneg _))
  have hw := retainedLinearisingLocalWeight θ hθ (layerInitialCenter c.val)
  have hU : landauFieldNorm V w u ≤ M := (hH w hw ν).trans
    (mul_le_mul_of_nonneg_left (retainedDivergence_lift_one_row ΩD c θ Z) hB)
  have hu (i : Fin 4) (x : Fine) : w (P[x]) * spc[x] * ‖u i x‖ ≤ M := by
    have h := (landauValue_sample_le w (-1) u i x).trans ((le_max_left _ _).trans hU)
    simpa only [landauSiteWeight,neg_neg,Real.rpow_one] using h
  have hD (i j : Fin 4) (x : Fine) : w (P[x]) * spc[x]^2 * ‖Dfw (aC S) V i (u j) x‖ ≤ M := by
    have h := (landauValue_sample_le w (-2)
      (fun q : Fin 4 × Fin 4 => Dfw (aC S) V q.1 (u q.2)) (i,j) x).trans ((le_max_right _ _).trans hU)
    simpa only [landauSiteWeight,neg_neg,show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,Real.rpow_natCast] using h
  have hDs (x : Fine) : w (P[x]) * spc[x]^2 * ‖Ds1L (aC S) V u x‖ ≤ Cdiv * M :=
    ((retained_landau_Ds1_weighted hG V hV hTrans hθ hRM w hw u
      (retainedLinearisingHpi_mem hG ΩD V J ν)).2 x).trans (mul_le_mul_of_nonneg_left hU hCdiv)
  have h := retainedDivergence_adjoint_trace_bound V w hw.1 u p K ψ hM hCdiv hKanti hu hD hDs hK hψ hp
  have hW : (∑ y : Bp S, (w y)⁻¹) ≤ Csum := by
    simp only [w,← Real.exp_neg]
    exact hSum _
  change ‖wpair (fun d : retainedLayerBonds S ΩD => d.val.ac^4) ν Y‖ ≤ c.val.ac * C * ‖Z‖
  rw [retainedDivergence_Ht_pair]
  exact (h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hW hM)
    (by positivity : 0 ≤ 32 * MK + Cdiv * Mψ + 4 * Mp))).trans_eq (by dsimp only [C,M]; ring)

end

end CoreLean.WalkLocal
