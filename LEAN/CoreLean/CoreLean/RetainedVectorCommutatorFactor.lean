module

public import CoreLean.RetainedVectorCommutatorSymmetry
public import CoreLean.RetainedWalkUnitsPointwise
public import CoreLean.VecWalkUnits

@[expose] public section

/-! Factor norms for families of one-forms. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom WalkBridge SequenceAverages SequenceOperators PairConcrete
  SFBounds SmallFieldBlocks Transports
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {S : SeqDom} {N : ℕ} [NeZero N]
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "logM" => fun W : Matˣ => LogM (W : Mat)
local notation "spacing[" y "]" => (a0 S * aB S y)
set_option quotPrecheck false in
local notation "block[" y "]" => Blk S.toDomSeq (S.toDomSeq.sc (y : Bp S).1) y.1

omit [NeZero N] in
/-- A common bound on the component operators passes to the physical
Hilbert–Schmidt family norm with the same coefficient. -/
theorem retained_vector_unitL2_family {ι : Type} [Fintype ι] (F J : ι → Forms)
    {C : ℝ} (hC : 0 ≤ C) (hPt : ∀ i, VecUnits.n2 (F i) ≤ C * VecUnits.n2 (J i)) :
    retainedVectorUnitL2 F ≤ C * retainedVectorUnitL2 J := by
  have hSum : (∑ i, VecUnits.n2 (F i)^2) ≤ C^2 * ∑ i, VecUnits.n2 (J i)^2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← mul_pow]
    exact pow_le_pow_left₀ (VecUnits.n2_nonneg _) (hPt i) 2
  unfold retainedVectorUnitL2
  calc
    _ ≤ (a0 S)^2 * Real.sqrt (C^2 * ∑ i, VecUnits.n2 (J i)^2) :=
      mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hSum) (sq_nonneg _)
    _ = _ := by rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hC]; ring

omit [NeZero N] in
private theorem retained_vector_physicalL2_family {ι : Type} [Fintype ι] (F J : ι → Forms)
    {C : ℝ} (hC : 0 ≤ C) (hPt : ∀ i, physicalVectorL2 (F i) ≤ C * physicalVectorL2 (J i)) :
    retainedVectorUnitL2 F ≤ C * retainedVectorUnitL2 J := by
  refine retained_vector_unitL2_family F J hC fun i => ?_
  have h := hPt i
  change (a0 S)^2 * VecUnits.n2 (F i) ≤ C * ((a0 S)^2 * VecUnits.n2 (J i)) at h
  apply le_of_mul_le_mul_left _ (pow_pos (a0_pos S) 2)
  exact h.trans_eq (by ring)

omit [NeZero N] in
/-- Componentwise value and Hölder bounds give the corresponding
family bounds with the same two coefficients. -/
theorem retained_vector_unitHolder_family {ι : Type} [Fintype ι]
    (U : Config N (SequenceAverages.N0 S)) (β : ℝ) (y : Bp S) (F : ι → Forms) {H A : ℝ}
    (hH : 0 ≤ H) (hA : 0 ≤ A)
    (hHolder : ∀ (k : ι) (μ : Fin 4),
      holderNorm S.L (S.toDomSeq.sc y.1) U β (fun (_ : Unit) => F k μ) ≤ H)
    (hVal : ∀ k μ x, ‖F k μ x‖ ≤ A) :
    retainedVectorUnitHolder U β y F ≤ H + A := by
  have hh : holderNorm S.L (S.toDomSeq.sc y.1) U β (fun i : ι × Fin 4 => F i.1 i.2) ≤ H := by
    apply (holderNorm_le_iff hH).2
    intro i x x' γ hne hd hγ
    exact (holderNorm_le_iff hH).1 (hHolder i.1 i.2) () x x' γ hne hd hγ
  have hV : ‖F‖ ≤ A := (pi_norm_le_iff_of_nonneg hA).2 fun k =>
    (pi_norm_le_iff_of_nonneg hA).2 fun μ =>
      (pi_norm_le_iff_of_nonneg hA).2 fun x => hVal k μ x
  exact add_le_add hh hV

set_option maxHeartbeats 3500000 in
-- Compare the same block in the ambient and clipped local sequence.
/-- The vector first-output difference and Laplacian of the localized
factor, using the same local propagator bounds and the same collar. -/
theorem retained_vector_factor_DF_Lap_pointwise {G : GaugeGroup N} (hG : G.LieInput)
    (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R)
    {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)
    {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD)
    {q : (toScales S hM hR).Idx} (hqD : (toDomainsDirichlet S hM hR hD).InD q)
    (U₀ U W : Config N (SequenceAverages.N0 S)) {δ β ε Ch B₀ Bβ B'₀ B'β : ℝ}
    (hδ : 0 ≤ δ) (hB₀ : 0 ≤ B₀) (hCh : 1 ≤ Ch) :
    let hq := inD_of_inDdir S hM hR hD hqD
    let T := cubeT hM hR hq hme heM
    let Ω := cubeSmallFieldDomain hM hR hme heM (r := 0) hq ΩD
    let D := T.ef ⁻¹' Ω
    let h := hWDir S hM hR hD q
    let c := cubeC hM hR (q := q)
    let m := Ch / sM S q.1
    let Glocal : Module.End ℂ Forms := GsD T hG (fun _ => True) logM U 1 D (aC_ne T)
    let F : Module.End ℂ Forms := HL (N := N) h * Glocal * HL h
    RetainedWalkCubeLocalGeometry hM hR hme heM hq ΩD →
    RetainedWalkCubeLeibniz U q.1 c →
    (∀ b κ x, ‖walkCubeCutoffDifference b κ h x‖ ≤ m) →
    (∀ x, S.ef x ∈ ΩD →
      ‖WalkCommutators.lapF (aC S) (fun z => (h z : ℂ)) x‖ ≤ 4 * Ch / (sM S q.1)^2) →
    (∀ ν z, z ∈ nearD T D → U ν z = W ν z) →
    CubeSmallFieldOperatorAgreement (S := T) hG D U W →
    VectorPhysicalPropagatorClaims (S := T) hG Ω U₀ W δ β ε B₀ Bβ B'₀ B'β →
    ∀ y p : Bp S, y.1 ∈ tcube S q.1 c 0 → p.1 ∈ tcube S q.1 c 0 →
      RetainedWalkCubeNeighbourhood q.1 c δ Ch y p →
      ∀ (ι : Type) [Fintype ι] (Λ : ι → Forms),
      (∀ i μ x, x ∉ block[p] → Λ i μ x = 0) → ∀ (b : Bool) (κ : Fin 4) (i : ι)
        (μ : Fin 4) (x : Fine), x ∈ block[y] →
      ‖vectorSignedDiff b (aC S) U κ (F (Λ i)) μ x‖ ≤
        2 * Ch * B₀ * spacing[y] * Real.exp (-(δ * dB S y p)) * ‖Λ‖ ∧
      ‖Lap (aC S) U (F (Λ i) μ) x‖ ≤
        (1 + 4 * Ch + 12 * Ch * S.L * Real.exp (34 * S.L * δ)) * B₀ *
          Real.exp (-(δ * dB S y p)) * ‖Λ‖ := by
  intro hq T Ω D h c m Glocal F hGeo hLeib hFirst hSecond hUW hOp hPhys y p hy hp hNear
    ι _ Λ hSrc b κ i μ x hx
  have hmono := tcube_mono S q.1 c (by decide : 0 ≤ 3)
  obtain ⟨yT, hTy, hTyScale, hTyBlk⟩ := retained_walk_unit_local_block hGeo y (hmono hy)
  obtain ⟨pT, hTp, _, hTpBlk⟩ := retained_walk_unit_local_block hGeo p (hmono hp)
  have hTySp : a0 T * aB T yT = spacing[y] := congrArg (a0 S * ·) hTyScale
  let E := Real.exp (-(δ * dB S y p))
  let J := HL h (Λ i)
  let v := Glocal J
  let K : Module.End ℂ Forms := GsD T hG (fun _ => True) logM W 1 D (aC_ne T)
  have hK : Glocal = K := hOp.vector
  have hv : v = K J := congrArg (fun A : Module.End ℂ Forms => A J) hK
  have hSupp (z : Fine) (hz : z ∉ D) : v μ z = 0 :=
    GsD_out hG T U 1 D (aC_ne T) J μ hz
  have hCut (z : Fine) : |h z| ≤ 1 := by
    have H := (toDomainsDirichlet S hM hR hD).pu_mem q (WalkBridge.lift S z)
    exact (abs_of_nonneg H.1).trans_le H.2
  have hΛ (j : Fin 4) (z : Fine) : ‖Λ i j z‖ ≤ ‖Λ‖ :=
    (norm_le_pi_norm _ z).trans ((norm_le_pi_norm _ j).trans (norm_le_pi_norm _ i))
  have hJ (j : Fin 4) (z : Fine) : ‖J j z‖ ≤ ‖Λ‖ := by
    change ‖(h z : ℂ) • Λ i j z‖ ≤ ‖Λ‖
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
    exact (mul_le_mul (hCut z) (hΛ j z) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
  have hJp : VecUnits.SuppIn
      (↑(Blk T.toDomSeq (T.toDomSeq.sc pT.1) pT.1) : Set (Site (SequenceAverages.N0 T))) J := by
    intro j z hz
    have hzp : z ∉ block[p] := hTpBlk ▸ hz
    change (h z : ℂ) • Λ i j z = 0
    rw [hSrc i j z hzp, smul_zero]
  have hxT : x ∈ Blk T.toDomSeq (T.toDomSeq.sc yT.1) yT.1 := hTyBlk ▸ hx
  have hRaw (b' : Bool) (κ' : Fin 4) := hPhys.pointwise yT pT x hxT b' μ κ' J ‖Λ‖ (norm_nonneg _) hJ hJp
  have hV := (hRaw b κ).1
  have hE : Real.exp (-(δ * dB T yT pT)) ≤ E := by
    apply Real.exp_le_exp.mpr
    change -(δ * T.dF yT.1 pT.1) ≤ -(δ * S.dF y.1 p.1)
    rw [hTy, hTp]
    exact neg_le_neg (mul_le_mul_of_nonneg_left (hGeo.distance y.1 p.1) hδ)
  have ha : 0 ≤ spacing[y] := mul_nonneg (a0_pos S).le (aB_pos S y).le
  have hVe : ‖v μ x‖ ≤ B₀ * (spacing[y]^2 * (E * ‖Λ‖)) := by
    change ‖K J μ x‖ ≤
      (B₀ * Real.exp (-(δ * dB T yT pT))) * ((a0 T * aB T yT)^2 * ‖Λ‖) at hV
    rw [← hv] at hV
    rw [hTySp] at hV
    calc
      _ ≤ (B₀ * Real.exp (-(δ * dB T yT pT))) * (spacing[y]^2 * ‖Λ‖) := hV
      _ ≤ (B₀ * E) * (spacing[y]^2 * ‖Λ‖) := by gcongr
      _ = _ := by ring
  have hDve (b' : Bool) (κ' : Fin 4) :
      ‖signedDiff b' (aC S) U κ' (v μ) x‖ ≤ B₀ * (spacing[y] * (E * ‖Λ‖)) := by
    have hDv := (hRaw b' κ').2.1
    change ‖vectorSignedDiff (T := S) b' (aC S) W κ' (K J) μ x‖ ≤
      (B₀ * Real.exp (-(δ * dB T yT pT))) * ((a0 T * aB T yT) * ‖Λ‖) at hDv
    have hFrame : signedDiff (T := S) b' (aC S) U κ' (v μ) =
        signedDiff (T := S) b' (aC S) W κ' (v μ) :=
      signedDiff_frame_eq (T := T) b' (aC T) κ' hUW (v μ) hSupp
    rw [← hv, vectorSignedDiff_apply, ← hFrame, hTySp] at hDv
    calc
      _ ≤ (B₀ * Real.exp (-(δ * dB T yT pT))) * (spacing[y] * ‖Λ‖) := hDv
      _ ≤ (B₀ * E) * (spacing[y] * ‖Λ‖) := by gcongr
      _ = _ := by ring
  have hm : m * spacing[y] ≤ Ch := hNear.2.2.2.2.2
  have hEn : 0 ≤ E * ‖Λ‖ := mul_nonneg (Real.exp_pos _).le (norm_nonneg _)
  constructor
  · rw [vectorSignedDiff_apply]
    change ‖signedDiff b (aC S) U κ (hmulL h (v μ)) x‖ ≤ _
    rw [(hLeib b κ x h (v μ)).1]
    let aH := ‖walkCubeCutoffDifference b κ h x‖
    have hA0 : 0 ≤ aH := norm_nonneg _
    have hT := norm_add_le
      ((h (walkCubeShift b κ x) : ℂ) • signedDiff b (aC S) U κ (v μ) x)
      (walkCubeCutoffDifference b κ h x • v μ x)
    rw [norm_smul, norm_smul, Complex.norm_real, Real.norm_eq_abs] at hT
    have hBound := vec_units_i_DF (a := spacing[y]) (B := B₀) (q := E) (Λ := ‖Λ‖)
      (hCut (walkCubeShift b κ x))
      (show |aH| ≤ m by simpa only [abs_of_nonneg hA0] using hFirst b κ x) hm hCh ha hB₀ hEn
      (by simpa only [mul_assoc] using hDve b κ) (by simpa only [mul_assoc] using hVe)
      (by simpa only [abs_of_nonneg hA0] using hT) (norm_nonneg _) (norm_nonneg _)
    exact hBound.trans_eq (by ring)
  · let M := sM S q.1
    let Eu := Real.exp (34 * (S.L : ℝ) * δ)
    have hL : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
    have hEu : 1 ≤ Eu := by
      rw [← Real.exp_zero]
      exact Real.exp_le_exp.mpr (by positivity)
    have hLap : ‖Lap (aC S) U (v μ) x‖ ≤ B₀ * (E * ‖Λ‖) := by
      have H := (hRaw b κ).2.2
      change ‖Lap (aC T) W (K J μ) x‖ ≤ (B₀ * Real.exp (-(δ * dB T yT pT))) * ‖Λ‖ at H
      rw [← hv] at H
      have hFrame : Lap (aC S) U (v μ) x = Lap (aC T) W (v μ) x :=
        retained_walk_unit_lap_frame (S := T) (aC T) hUW (v μ) hSupp x
      rw [hFrame]
      exact H.trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hE hB₀)
        (norm_nonneg _)).trans_eq (by ring))
    have hGradient (b' : Bool) (κ' : Fin 4) :
        ‖signedDiff (T := S) b' (aC S) U κ' (v μ) x‖ ≤ S.L * spacing[y] * Eu * B₀ * (E * ‖Λ‖) := by
      refine (hDve b' κ').trans ?_
      calc
        _ ≤ (S.L * Eu) * (B₀ * (spacing[y] * (E * ‖Λ‖))) :=
          le_mul_of_one_le_left (by positivity) (one_le_mul_of_one_le_of_one_le hL hEu)
        _ = _ := by ring
    have hSecond' (hx' : v μ x ≠ 0) :
        ‖WalkCommutators.lapF (aC S) (fun z => (h z : ℂ)) x‖ ≤ 4 * Ch * (M⁻¹)^2 := by
      have hxD : x ∈ D := not_not.mp (fun hxD => hx' (hSupp x hxD))
      exact (hSecond x hxD.1).trans_eq (by rw [div_eq_mul_inv, inv_pow])
    have hMpos : 0 < M := sM_pos (S := S) q.1
    have haM : spacing[y] ≤ M := by
      have hMul : (Ch / M) * spacing[y] ≤ Ch := hm
      rw [div_mul_eq_mul_div, div_le_iff₀ hMpos] at hMul
      exact le_of_mul_le_mul_left hMul (zero_lt_one.trans_le hCh)
    have hRoom₂ : (M⁻¹)^2 * spacing[y]^2 ≤ 1 := by
      rw [← mul_pow]
      apply (pow_le_pow_left₀ (mul_nonneg (inv_nonneg.mpr hMpos.le) ha)
        (show M⁻¹ * spacing[y] ≤ 1 by rw [← div_eq_inv_mul, div_le_one hMpos]; exact haM) 2).trans_eq
      exact one_pow 2
    change ‖Lap (aC S) U (hmulL h (v μ)) x‖ ≤ _
    refine (retained_walk_unit_Lap_pointwise U h (v μ) x (div_nonneg (zero_le_one.trans hCh) hMpos.le)
      ha (zero_le_one.trans hCh) hB₀ hEn (zero_le_one.trans hL) (zero_le_one.trans hEu)
      (sq_nonneg _) hm hRoom₂ (hCut x) (fun b' κ' => hFirst b' κ' x) hSecond' hLap hGradient
      (by simpa only [mul_assoc] using hVe)).trans_eq ?_
    dsimp only [E, Eu]
    ring

set_option maxHeartbeats 1800000 in
-- The local block estimate uses the product of the two output cutoffs.
/-- The undifferentiated localized vector factor in the physical family
norm, with the block estimate at the common small-field rate. -/
theorem retained_vector_factor_value_l2 {G : GaugeGroup N} (hG : G.LieInput)
    (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R)
    {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)
    {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD)
    {q : (toScales S hM hR).Idx} (hqD : (toDomainsDirichlet S hM hR hD).InD q)
    (U W : Config N (SequenceAverages.N0 S)) {δ B₀ : ℝ} (hδ : 0 ≤ δ) (hB₀ : 0 ≤ B₀) :
    let hq := inD_of_inDdir S hM hR hD hqD
    let T := cubeT hM hR hq hme heM
    let Ω := cubeSmallFieldDomain hM hR hme heM (r := 0) hq ΩD
    let h := hWDir S hM hR hD q
    let c := cubeC hM hR (q := q)
    let Glocal : Module.End ℂ Forms := GsD T hG (fun _ => True) logM U 1 (T.ef ⁻¹' Ω) (aC_ne T)
    let F : Module.End ℂ Forms := HL (N := N) h * Glocal * HL h
    RetainedWalkCubeLocalGeometry hM hR hme heM hq ΩD →
    CubeSmallFieldOperatorAgreement (S := T) hG (T.ef ⁻¹' Ω) U W →
    VectorPhysicalBlockL2Claims (S := T) hG Ω W δ B₀ →
    ∀ y p : Bp S, y.1 ∈ tcube S q.1 c 0 → p.1 ∈ tcube S q.1 c 0 →
      ∀ (ι : Type) [Fintype ι] (Λ : ι → Forms),
      (∀ i μ x, x ∉ block[p] → Λ i μ x = 0) →
      ∀ (g : Fine → ℝ), (∀ x, x ∉ block[y] → g x = 0) →
      retainedVectorUnitL2 (fun i => HL g (F (Λ i))) ≤
        B₀ * ‖g‖ * spacing[y]^2 * Real.exp (-(δ * dB S y p)) * retainedVectorUnitL2 Λ := by
  intro hq T Ω h c Glocal F hGeo hOp hPhys y p hy hp ι _ Λ hSrc g hg
  have hmono := tcube_mono S q.1 c (by decide : 0 ≤ 3)
  obtain ⟨yT, hTy, hTyScale, hTyBlk⟩ := retained_walk_unit_local_block hGeo y (hmono hy)
  obtain ⟨pT, hTp, _, hTpBlk⟩ := retained_walk_unit_local_block hGeo p (hmono hp)
  have hTySp : a0 T * aB T yT = spacing[y] := congrArg (a0 S * ·) hTyScale
  have hE : Real.exp (-(δ * dB T yT pT)) ≤ Real.exp (-(δ * dB S y p)) := by
    apply Real.exp_le_exp.mpr
    change -(δ * T.dF yT.1 pT.1) ≤ -(δ * S.dF y.1 p.1)
    rw [hTy, hTp]
    exact neg_le_neg (mul_le_mul_of_nonneg_left (hGeo.distance y.1 p.1) hδ)
  have hCut (z : Fine) : |h z| ≤ 1 := by
    have H : 0 ≤ h z ∧ h z ≤ 1 := (toDomainsDirichlet S hM hR hD).pu_mem q (WalkBridge.lift S z)
    rw [abs_of_nonneg H.1]
    exact H.2
  let ζ : Fine → ℝ := fun x => g x * h x
  have hζ : ‖ζ‖ ≤ ‖g‖ := by
    apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2
    intro x
    simp only [ζ, norm_mul, Real.norm_eq_abs (h x)]
    exact (mul_le_mul (norm_le_pi_norm g x) (hCut x) (abs_nonneg _) (norm_nonneg _)).trans_eq
      (mul_one _)
  have hζY (z : Fine) (hz : z ∉ Blk T.toDomSeq (T.toDomSeq.sc yT.1) yT.1) : ζ z = 0 := by
    rw [hTyBlk] at hz
    simp only [ζ, hg z hz, zero_mul]
  let C := B₀ * ‖g‖ * spacing[y]^2 * Real.exp (-(δ * dB S y p))
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  apply retained_vector_physicalL2_family _ _ hC
  intro i
  let J : Forms := HL h (Λ i)
  let Wlocal := GsD T hG (fun _ => True) logM W 1 (T.ef ⁻¹' Ω) (aC_ne T)
  have hF : HL g (F (Λ i)) = HL ζ (Wlocal J) := by
    change HL g (HL h (Glocal J)) = _
    have hEq : Glocal = Wlocal := hOp.vector
    rw [hEq, VecUnits.HL_mul]
    rfl
  have hJp : VecUnits.SuppIn
      (↑(Blk T.toDomSeq (T.toDomSeq.sc pT.1) pT.1) : Set (Site (SequenceAverages.N0 T))) J := by
    intro j z hz
    have hzp : z ∉ block[p] := hTpBlk ▸ hz
    change (h z : ℂ) • Λ i j z = 0
    rw [hSrc i j z hzp, smul_zero]
  have hJ : physicalVectorL2 J ≤ physicalVectorL2 (Λ i) := by
    have H := VecUnits.n2_HL_le h zero_le_one hCut (Λ i)
    change (a0 S)^2 * VecUnits.n2 J ≤ (a0 S)^2 * VecUnits.n2 (Λ i)
    exact mul_le_mul_of_nonneg_left (by simpa only [one_mul] using H) (sq_nonneg _)
  have hV := ((hPhys yT pT true true ζ hζY).1 J hJp).1
  rw [hF]
  have hLocal : physicalVectorL2 (HL ζ (Wlocal J)) ≤
      (B₀ * Real.exp (-(δ * dB T yT pT))) * (spacing[y]^2 * (‖ζ‖ * physicalVectorL2 J)) := by
    change physicalVectorL2 (HL ζ (Wlocal J)) ≤
      (B₀ * Real.exp (-(δ * dB T yT pT))) * ((a0 T * aB T yT)^2 * (‖ζ‖ * physicalVectorL2 J)) at hV
    rwa [hTySp] at hV
  refine hLocal.trans ?_
  have hJ₀ : 0 ≤ physicalVectorL2 J := mul_nonneg (sq_nonneg _) (VecUnits.n2_nonneg _)
  calc
    _ ≤ (B₀ * Real.exp (-(δ * dB S y p))) * (spacing[y]^2 * (‖g‖ * physicalVectorL2 (Λ i))) := by
      gcongr
    _ = _ := by dsimp only [C]; ring

end

end CoreLean.WalkLocal
