module

public import CoreLean.RetainedSupportExteriorMove

@[expose] public section

/-! Weighted estimates for the explicit exterior fluctuation. -/

namespace CoreLean.RetainedVariational

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators WalkLocal RetainedGauge
  PairConcrete LatticeKappa SmallFieldBlocks BlockFormDirichlet ConcretePairing SequenceSymmetry RelativeAverage SFBounds
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} {G : GaugeGroup N} {S : SeqDom}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "TorS" => Tor (ellT S.L S.mT)
local notation "Cfg" => Config N (SequenceAverages.N0 S)
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Rows" => LBond S → Mat

private theorem support_exterior_form_zero (W : Set Fine) (Ω : Set TorS) (hΩ : S.IsWide Ω)
    (B : Rows) (i : Fin 4) (x : Fine) (hx : x ∈ bondsOf (S.ef ⁻¹' Ω) i) :
    retainedSupportExteriorForm W Ω hΩ B i x = 0 := by
  classical
  simp [retainedSupportExteriorForm, hx]

private theorem support_exterior_form_near_first (W : Set Fine) (Ω : Set TorS) (hΩ : S.IsWide Ω)
    (B : Rows) (i : Fin 4) {x : Fine} {y : TorS} (hy : y ∈ S.Ω 1)
    (hx : dist (S.ef x) y ≤ 4 * a0 S) : retainedSupportExteriorForm W Ω hΩ B i x = 0 := by
  have hScale : 5 * a0 S ≤ 2 * sp S.L S.k 1 := by
    have hL : (3 : ℝ) ≤ S.L := by exact_mod_cast S.three_le_L
    have h := mul_le_mul_of_nonneg_right hL (a0_pos S).le
    simp only [sp, pow_one, a0] at h ⊢
    linarith only [h, (a0_pos S).le]
  have hEnd : dist (S.ef (x + unit _ i)) y ≤ 5 * a0 S :=
    (dist_triangle _ (S.ef x) y).trans ((add_le_add (support_neighbor_dist S x i) hx).trans_eq (by ring))
  exact support_exterior_form_zero W Ω hΩ B i x
    ⟨retained_nested_wide_margin Ω hΩ y hy _ (hx.trans (by linarith [hScale, a0_pos S])),
      retained_nested_wide_margin Ω hΩ y hy _ (hEnd.trans hScale)⟩

private theorem support_exterior_form_pointwise (W : Set Fine) (Ω : Set TorS) (hΩ : S.IsWide Ω)
    (B : Rows) (i : Fin 4) (x : Fine) :
    a0 S * ‖retainedSupportExteriorForm W Ω hΩ B i x‖ ≤ ‖B‖ := by
  let H := aC S • retainedSupportExteriorForm W Ω hΩ B
  have h := ((norm_le_pi_norm (H i) x).trans (norm_le_pi_norm H i)).trans
    (retained_support_exterior_form_size W Ω hΩ B)
  change ‖aC S • retainedSupportExteriorForm W Ω hΩ B i x‖ ≤ ‖B‖ at h
  rwa [norm_smul, aC, Complex.norm_real, Real.norm_of_nonneg (a0_pos S).le] at h

private theorem support_exterior_spacing_zero (x : Fine) (hx : x ∉ S.toDomSeq.Ω 1) :
    vectorBlockSpacing S x = a0 S := by
  have hs : S.toDomSeq.sc x = 0 := by
    by_contra! h
    exact hx ((S.toDomSeq.mem_iff x 1).mpr (Nat.pos_of_ne_zero h))
  simp [vectorBlockSpacing, a0, hs]

private theorem support_exterior_scaled_difference (n : ℕ) (u : Matˣ) (hu : u ∈ G.carrier)
    (X Y : Mat) (r : ℝ) (hX : (a0 S)^n * ‖X‖ ≤ r) (hY : (a0 S)^n * ‖Y‖ ≤ r) :
    (a0 S)^(n + 1) * ‖(aC S)⁻¹ • (Ad u X - Y)‖ ≤ 2 * r := by
  have ha := a0_pos S
  have hDiff := norm_sub_le (Ad u X) Y
  rw [GaugeGroup.opNorm_Ad hu] at hDiff
  rw [norm_smul, norm_inv, aC, Complex.norm_real, Real.norm_of_nonneg ha.le, pow_succ]
  calc
    _ = (a0 S)^n * ‖Ad u X - Y‖ := by field_simp
    _ ≤ (a0 S)^n * (‖X‖ + ‖Y‖) := mul_le_mul_of_nonneg_left hDiff (pow_nonneg ha.le _)
    _ ≤ _ := by linarith only [hX, hY]

/-- The value and forward-difference norms of the exterior move are
controlled entirely at scale zero, where the prescribed data are unaveraged. -/
theorem retained_support_exterior_first_bounds [NeZero N] (W : Set Fine) (Ω : Set TorS) (hΩ : S.IsWide Ω)
    (U : Cfg) (hU : IsGField G U) (B : Rows) :
    landauFieldNorm U (fun _ => 1) (retainedSupportExteriorForm W Ω hΩ B) ≤ 2 * ‖B‖ := by
  let A := retainedSupportExteriorForm W Ω hΩ B
  have ha := a0_pos S
  have hPoint (i : Fin 4) (x : Fine) : a0 S * ‖A i x‖ ≤ ‖B‖ :=
    support_exterior_form_pointwise W Ω hΩ B i x
  have hZero (i : Fin 4) (x : Fine) (hx : x ∈ S.toDomSeq.Ω 1) : A i x = 0 :=
    support_exterior_form_near_first W Ω hΩ B i (S.mem_toDomSeq_Ω.mp hx)
      (by rw [dist_self]; positivity)
  have hValue : landauValueNorm (fun _ => 1) (-1) A ≤ 2 * ‖B‖ := by
    apply landauValueNorm_le
    intro i x
    simp only [landauSiteWeight, one_mul, neg_neg, Real.rpow_one]
    by_cases hx : x ∈ S.toDomSeq.Ω 1
    · rw [hZero i x hx, norm_zero, mul_zero]
      positivity
    · rw [support_exterior_spacing_zero x hx]
      exact (hPoint i x).trans (by linarith only [norm_nonneg B])
  have hGrad : landauValueNorm (fun _ => 1) (-2) (fun i : Fin 4 × Fin 4 => Dfw (aC S) U i.1 (A i.2)) ≤
      2 * ‖B‖ := by
    apply landauValueNorm_le
    rintro ⟨μ, i⟩ x
    simp only [landauSiteWeight, one_mul, neg_neg, Real.rpow_two]
    by_cases hx : x ∈ S.toDomSeq.Ω 1
    · have hn : A i (x + unit _ μ) = 0 := support_exterior_form_near_first W Ω hΩ B i
        (S.mem_toDomSeq_Ω.mp hx) ((support_neighbor_dist S x μ).trans (by linarith only [ha.le]))
      simp [Dfw, hZero i x hx, hn, Ad, norm_nonneg]
    · rw [support_exterior_spacing_zero x hx, Dfw]
      exact support_exterior_scaled_difference (S := S) 1 _ (hU μ x) _ _ _
        (by simpa only [pow_one] using hPoint i (x + unit _ μ)) (by simpa only [pow_one] using hPoint i x)
  exact max_le hValue hGrad

private theorem support_exterior_scaled_sum (f : Fin 4 → Mat) (r : ℝ)
    (hf : ∀ j, (a0 S)^3 * ‖f j‖ ≤ r) : (a0 S)^3 * ‖∑ j, f j‖ ≤ 4 * r := by
  calc
    _ ≤ (a0 S)^3 * ∑ j, ‖f j‖ :=
      mul_le_mul_of_nonneg_left (norm_sum_le _ _) (pow_nonneg (a0_pos S).le _)
    _ = ∑ j : Fin 4, (a0 S)^3 * ‖f j‖ := Finset.mul_sum _ _ _
    _ ≤ ∑ _j : Fin 4, r := Finset.sum_le_sum (fun j _ => hf j)
    _ = _ := by simp

/-- Both second differences of the exterior fluctuation have the physical
order-minus-three bound. They vanish near all positive layers. -/
theorem retained_support_exterior_second_bounds [NeZero N] (W : Set Fine) (Ω : Set TorS)
    (hΩ : S.IsWide Ω) (U : Cfg) (hU : IsGField G U) (B : Rows) :
    let A := retainedSupportExteriorForm W Ω hΩ B
    landauValueNorm (fun _ => 1) (-3) (Ds2 (aC S) U (D1 (aC S) U A)) ≤ 32 * ‖B‖ ∧
    landauValueNorm (fun _ => 1) (-3) (fun i => Lap (aC S) U (A i)) ≤ 16 * ‖B‖ := by
  intro A
  have hPoint (i : Fin 4) (x : Fine) : (a0 S)^1 * ‖A i x‖ ≤ ‖B‖ := by
    rw [pow_one]
    exact support_exterior_form_pointwise W Ω hΩ B i x
  have hRev (μ : Fin 4) (x : Fine) : U.val ⟨x, μ, false⟩ ∈ G.carrier := by
    change (U μ (x - unit _ μ))⁻¹ ∈ G.carrier
    exact G.carrier.inv_mem (hU μ (x - unit _ μ))
  have hFwd (i μ : Fin 4) (x : Fine) : (a0 S)^2 * ‖Dfw (aC S) U μ (A i) x‖ ≤ 2 * ‖B‖ :=
    support_exterior_scaled_difference 1 _ (hU μ x) _ _ _ (hPoint i (x + unit _ μ)) (hPoint i x)
  have hCurl (μ i : Fin 4) (x : Fine) : (a0 S)^2 * ‖D1 (aC S) U A μ i x‖ ≤ 4 * ‖B‖ := by
    unfold D1
    have h := mul_le_mul_of_nonneg_left (norm_sub_le (Dfw (aC S) U μ (A i) x) (Dfw (aC S) U i (A μ) x))
      (sq_nonneg (a0 S))
    linarith only [h, hFwd i μ x, hFwd μ i x]
  have hDivTerm (μ i : Fin 4) (x : Fine) :
      (a0 S)^3 * ‖Dbw (aC S) U μ (D1 (aC S) U A μ i) x‖ ≤ 8 * ‖B‖ :=
    (support_exterior_scaled_difference 2 _ (hRev μ x) _ _ _
      (hCurl μ i (x - unit _ μ)) (hCurl μ i x)).trans_eq (by ring)
  have hLapTerm (μ i : Fin 4) (x : Fine) :
      (a0 S)^3 * ‖Dbw (aC S) U μ (Dfw (aC S) U μ (A i)) x‖ ≤ 4 * ‖B‖ :=
    (support_exterior_scaled_difference 2 _ (hRev μ x) _ _ _
      (hFwd i μ (x - unit _ μ)) (hFwd i μ x)).trans_eq (by ring)
  have hFwdZero (i μ : Fin 4) {x : Fine} {y : TorS} (hy : y ∈ S.Ω 1)
      (hx : dist (S.ef x) y ≤ 3 * a0 S) : Dfw (aC S) U μ (A i) x = 0 := by
    have hEnd : dist (S.ef (x + unit _ μ)) y ≤ 4 * a0 S :=
      (dist_triangle _ (S.ef x) y).trans ((add_le_add (support_neighbor_dist S x μ) hx).trans_eq (by ring))
    have h₁ := support_exterior_form_near_first W Ω hΩ B i hy (hx.trans (by linarith only [(a0_pos S).le]))
    have h₂ := support_exterior_form_near_first W Ω hΩ B i hy hEnd
    change A i x = 0 at h₁
    change A i (x + unit _ μ) = 0 at h₂
    simp only [Dfw, h₁, h₂, Ad, mul_zero, zero_mul, sub_zero, smul_zero]
  have hNear (x : Fine) (μ : Fin 4) : dist (S.ef (x - unit _ μ)) (S.ef x) ≤ 3 * a0 S := by
    have h := support_neighbor_dist S (x - unit _ μ) μ
    rw [sub_add_cancel, dist_comm] at h
    exact h.trans (by linarith only [(a0_pos S).le])
  have hAt (x : Fine) : dist (S.ef x) (S.ef x) ≤ 3 * a0 S := by rw [dist_self]; positivity [a0_pos S]
  have hRpow (x : Fine) : vectorBlockSpacing S x ^ (3 : ℝ) = vectorBlockSpacing S x ^ (3 : ℕ) := by
    exact_mod_cast Real.rpow_natCast (vectorBlockSpacing S x) 3
  constructor
  · apply landauValueNorm_le
    intro i x
    simp only [landauSiteWeight, one_mul, neg_neg, hRpow]
    by_cases hx : x ∈ S.toDomSeq.Ω 1
    · have hy := S.mem_toDomSeq_Ω.mp hx
      have hZ (μ : Fin 4) : Dbw (aC S) U μ (D1 (aC S) U A μ i) x = 0 := by
        simp [Dbw, D1, hFwdZero _ _ hy (hAt x), hFwdZero _ _ hy (hNear x μ), Ad]
      simp [Ds2, hZ, norm_nonneg]
    · rw [support_exterior_spacing_zero x hx, Ds2]
      refine (support_exterior_scaled_sum (fun μ => if μ ≠ i then Dbw (aC S) U μ (D1 (aC S) U A μ i) x else 0)
        (8 * ‖B‖) (fun μ => ?_)).trans_eq (by ring)
      split_ifs
      · exact hDivTerm μ i x
      · simp
  · apply landauValueNorm_le
    intro i x
    simp only [landauSiteWeight, one_mul, neg_neg, hRpow]
    by_cases hx : x ∈ S.toDomSeq.Ω 1
    · have hy := S.mem_toDomSeq_Ω.mp hx
      have hZ (μ : Fin 4) : Dbw (aC S) U μ (Dfw (aC S) U μ (A i)) x = 0 := by
        simp [Dbw, hFwdZero _ _ hy (hAt x), hFwdZero _ _ hy (hNear x μ), Ad]
      simp [Lap, hZ, norm_nonneg]
    · rw [support_exterior_spacing_zero x hx, Lap]
      exact (support_exterior_scaled_sum _ _ (fun μ => hLapTerm μ i x)).trans_eq (by ring)

/-- The exterior form satisfies the physical Landau equation: its
divergence vanishes wherever a vector in the scalar projection range can live. -/
theorem retained_support_exterior_in_landau [NeZero N] (hG : G.LieInput) (W : Set Fine) (Ω : Set TorS)
    (hΩ : S.IsWide Ω) (U : Cfg) (J : Forms) (B : Rows)
    (hData : RetainedNestedDirichletPairData hG Ω U J) :
    InLandauGauge S hG Ω U (retainedSupportExteriorForm W Ω hΩ B) := by
  let d := retainedFunctionalData Ω U J
  let R := RsD S hG d.inN d.log d.U d.aa d.ΩD
  let A := retainedSupportExteriorForm W Ω hΩ B
  let f := Ds1 (aC S) U A
  let Y : Set TorS := {x | ∃ y ∈ S.Ω 1, dist x y ≤ 2 * sp S.L S.k 1}
  have hY (y : TorS) (hy : y ∈ S.Ω 1) (x : TorS) (hx : dist x y ≤ 5 * sp S.L S.k 1) : x ∈ Ω := by
    rcases hΩ with h | h
    · rw [h]
      exact Set.mem_univ _
    · exact h _ ⟨y, hy, hx⟩
  have hScale : a0 S ≤ sp S.L S.k 1 := by
    simpa only [sp, pow_zero, one_mul, a0] using S.sp_mono (Nat.zero_le 1)
  have hf (x : Fine) (hx : S.ef x ∈ Y) : f x = 0 := by
    obtain ⟨y, hy, hxy⟩ := hx
    have hxΩ := hY y hy (S.ef x) (hxy.trans (by linarith [Lattices.sp_pos (k := S.k) S.Lpos 1]))
    have hPlus (μ : Fin 4) : S.ef (x + unit _ μ) ∈ Ω := by
      apply hY y hy
      have h := dist_triangle (S.ef (x + unit _ μ)) (S.ef x) y
      linarith only [h, hxy, hScale, support_neighbor_dist S x μ, Lattices.sp_pos (k := S.k) S.Lpos 1]
    have hMinus (μ : Fin 4) : S.ef (x - unit _ μ) ∈ Ω := by
      apply hY y hy
      have hNear := support_neighbor_dist S (x - unit _ μ) μ
      rw [sub_add_cancel, dist_comm] at hNear
      have h := dist_triangle (S.ef (x - unit _ μ)) (S.ef x) y
      linarith only [h, hxy, hScale, hNear, Lattices.sp_pos (k := S.k) S.Lpos 1]
    change Ds1 (aC S) U A x = 0
    unfold Ds1
    refine Finset.sum_eq_zero fun μ _ => ?_
    have h₁ : A μ x = 0 := support_exterior_form_zero W Ω hΩ B μ x ⟨hxΩ, hPlus μ⟩
    have h₂ : A μ (x - unit _ μ) = 0 := support_exterior_form_zero W Ω hΩ B μ (x - unit _ μ)
      ⟨hMinus μ, by rwa [sub_add_cancel]⟩
    simp only [Dbw, h₁, h₂, Ad, mul_zero, zero_mul, sub_zero, smul_zero]
  change R f = 0
  apply (pairForm0_nondegenerate (N := N) (n := SequenceAverages.N0 S) (a0_pos S)).1
  intro v
  have hSym := RsD_symm S hG d hData.base.1 hData.base.2.1 f v
  change pairForm0 (aC S) (R f) v = pairForm0 (aC S) f (R v) at hSym
  rw [hSym, wpair_apply]
  have hRange := scalar_dirichlet_projection_range S hG d hData.base.1 hData.base.2.1 hData.scalarAverage
  have hv : R v ∈ Set.range R := ⟨v, rfl⟩
  change Set.range R = {w | ∃ g, piF0 hG d.ΩD g = g ∧ Qpseq S d.inN d.log U g = 0 ∧
    piF0 hG d.ΩD (DeltaP S d.inN d.log U d.aa g) = w} at hRange
  rw [hRange] at hv
  obtain ⟨g, _, hQ, hEq⟩ := hv
  refine Finset.sum_eq_zero fun x _ => ?_
  by_cases hx : S.ef x ∈ Y
  · rw [hf x hx, zero_mul]
    simp [ntr]
  · have hDelta := (scalar_avg_kernel_delta_supported S d.inN d.log U d.aa Y
      (fun _ hy _ hx => ⟨_, hy, hx⟩) g hQ x hx).2
    have hvZero : R v x = 0 := by
      rw [← hEq]
      change (S.ef ⁻¹' Ω).indicator (fun x => piProj hG (DeltaP S d.inN d.log U d.aa g x)) x = 0
      by_cases hΩx : x ∈ S.ef ⁻¹' Ω
      · rw [Set.indicator_of_mem hΩx, hDelta]
        exact piProj_self hG (GaugeGroup.lieCSubmodule hG).zero_mem
      · exact Set.indicator_of_notMem hΩx _
    rw [hvZero, mul_zero]
    simp [ntr]

end

end CoreLean.RetainedVariational
