module

public import CoreLean.RetainedVectorCommutatorFactorInputHolder
public import CoreLean.RetainedVectorCommutatorFactor
public import CoreLean.RetainedWalkUnitsHolderRemainder

@[expose] public section

/-! The family Hölder bound on a physical vector factor with a signed input. -/
namespace CoreLean.WalkLocal

open Lattices SeqDom WalkBridge SequenceAverages SequenceOperators PairConcrete SFBounds SmallFieldBlocks Transports
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {S : SeqDom} {N : ℕ} [NeZero N]
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "logM" => fun W : Matˣ => LogM (W : Mat)
set_option quotPrecheck false in
local notation "block[" y "]" => Blk S.toDomSeq (S.toDomSeq.sc (y : Bp S).1) y.1

set_option maxHeartbeats 4800000 in
/-- The signed input difference of the localized vector factor in the
family block Hölder norm, including all nearby correction blocks. -/
theorem retained_vector_factor_FD_holder {G : GaugeGroup N} (hG : G.LieInput)
    (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R)
    {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)
    {q : (toScales S hM hR).Idx} (hq : (toDomains S hM hR).InD q)
    {ΩD : Set (Tor (ellT S.L S.mT))}
    (hGeo : RetainedWalkCubeLocalGeometry hM hR hme heM hq ΩD)
    {U V W : Config N (SequenceAverages.N0 S)} {c_sf δ Ch β β₀ ε B₀ Bβ B'₀ B'β : ℝ}
    (hδ : 0 ≤ δ) (hCh : 1 ≤ Ch) (hβ : 0 ≤ β) (hβ₁ : β ≤ 1) (hβ₀ : β ≤ β₀)
    (hB₀ : 0 ≤ B₀) (hBβ : 0 ≤ Bβ) (hB'β : 0 ≤ B'β) :
    let T := cubeT hM hR hq hme heM
    let Ω := cubeSmallFieldDomain hM hR hme heM (r := 0) hq ΩD
    let D := T.ef ⁻¹' Ω
    let c := cubeC hM hR (q := q)
    let K : Module.End ℂ Forms := GsD T hG (fun _ => True) logM U 1 D (aC_ne T)
    (∀ ν z, z ∈ nearD T D → U ν z = W ν z) →
    CubeSmallFieldOperatorAgreement (S := T) hG D U W →
    VectorPhysicalPropagatorClaims (S := T) hG Ω V W δ β₀ ε B₀ Bβ B'₀ B'β →
    RetainedWalkCubeTransport U V q.1 c c_sf →
    RetainedWalkCubeLeibniz U q.1 c →
    RetainedWalkCubeFirstDifferences U ΩD q.1 c →
    ∀ h : Fine → ℝ, (∀ z, |h z| ≤ 1) → (∀ b κ z, ‖walkCubeCutoffDifference b κ h z‖ ≤ Ch / sM S q.1) →
    ∀ y p : Bp S, y.1 ∈ tcube S q.1 c 0 → p.1 ∈ tcube S q.1 c 0 →
      RetainedWalkCubeNeighbourhood q.1 c δ Ch y p → RetainedWalkCubeNeighbourhood q.1 c δ Ch p p →
      RetainedWalkCubeProducts U V q.1 h Ch y p →
      ∀ ζ : Fine → ℝ, (∀ z ∉ walkCubeEnlargedBlock y, ζ z = 0) →
      ∀ (ι : Type) [Fintype ι] (Λ : ι → Forms),
      retainedVectorUnitSource (G := G) (S.ef ⁻¹' ΩD) (↑block[p] : Set Fine) Λ → ∀ (b : Bool) (κ : Fin 4),
      let F : Module.End ℂ Forms := HL (N := N) h * K * HL h
      retainedVectorUnitHolder U β y (fun i => HL ζ (F (vectorSignedDiff b (aC S) U κ (Λ i)))) ≤
        retainedVectorUnitConstant S.L N Ch δ * (B₀ + Bβ) * (a0 S * aB S y) *
          (walkCubeCutoffHolder (S.toDomSeq.sc y.1) β ζ + ‖ζ‖) * Real.exp (-(δ * dB S y p)) * ‖Λ‖ := by
  intro T Ω D c K hUW hOp hPhys hTransport hLeib hDiff h hh hFirst y p hy hp hNear hNearP hProd ζ hζ ι _ Λ hΛ b κ F
  let a := a0 S * aB S y
  let Q := Real.exp (-(δ * dB S y p))
  let E := Real.exp (34 * (S.L : ℝ) * δ)
  let Z := walkCubeCutoffHolder (S.toDomSeq.sc y.1) β ζ + ‖ζ‖
  let m := Ch / sM S q.1
  let A := ‖Λ‖
  let Nc := 3 * (8 * (S.L : ℝ) + 2)^4
  let B := 16 * Nc * Ch^2 * (S.L : ℝ)^2 * E
  let C := B * (B₀ + Bβ) * a * Z * Q * A
  let ζ₀ z := ζ z * h z
  let t := 2 * Ch * (S.L : ℝ)^2 * B₀ * E * Q * a * A
  have hCh₀ := zero_le_one.trans hCh
  have hA : 0 ≤ A := norm_nonneg _
  have ha : 0 ≤ a := mul_nonneg (a0_pos S).le (aB_pos S y).le
  have hQ : 0 ≤ Q := Real.exp_nonneg _
  have hE : 1 ≤ E := Real.one_le_exp (by positivity)
  have hL : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have hL₂ : 1 ≤ (S.L : ℝ)^2 := one_le_pow₀ hL
  have hL' : (S.L : ℝ) ≤ (S.L : ℝ)^2 := le_self_pow₀ hL (by omega)
  have hm : 0 ≤ m := div_nonneg hCh₀ (sM_pos (S := S) q.1).le
  have hZ : 0 ≤ Z := add_nonneg holderNorm_nonneg (norm_nonneg _)
  have ht : 0 ≤ t := by dsimp only [t]; positivity
  have hNc : 1 ≤ Nc := one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ (by linarith : 1 ≤ 8 * (S.L : ℝ) + 2))
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have hRoom : m * a ≤ Ch := hNear.2.2.2.2.2
  have hζ₀ (z : Fine) (hz : z ∉ walkCubeEnlargedBlock y) : ζ₀ z = 0 := by simp only [ζ₀, hζ z hz, zero_mul]
  have hZ₀ : walkCubeCutoffHolder (S.toDomSeq.sc y.1) β ζ₀ + ‖ζ₀‖ ≤ (1 + Ch) * Z := by
    simpa only [add_zero] using ((hProd.2.2 β hβ hβ₁).1 ζ 0 hζ)
  have hClip : (↑block[p] : Set Fine) ⊆ tcube S q.1 c 3 :=
    (((hNearP.1 p hp).2.2 p (retained_walk_unit_near_self p)).2).trans (tcube_mono S q.1 c (by decide : 1 ≤ 3))
  let Out : ι → Forms := fun i => HL ζ (F (vectorSignedDiff b (aC S) U κ (Λ i)))
  have hOut (i : ι) (μ : Fin 4) : walkUnitHolder U y β (Out i μ) ≤ C := by
    let J : Forms := HL h (Λ i)
    let R : Forms := -(fun j => walkUnitSourceCorrection U h b κ (Λ i j))
    let v := K (vectorSignedDiff b (aC S) U κ J)
    let f₁ := hmulL ζ₀ (v μ)
    let f₂ := hmulL ζ₀ (K R μ)
    have hsupp : VecUnits.SuppIn (↑block[p] : Set Fine) (Λ i) := (hΛ i).2
    have hWide : VecUnits.SuppIn (walkCubeEnlargedBlock p) (Λ i) := by
      intro j z hz
      apply hsupp j z
      intro hz'
      have hd := dinf_le_half S hz'
      have hHalf := Blocks.two_half_add_one S.L_odd (S.toDomSeq.sc p.1)
      exact hz (show Blocks.dinf z p.1 < S.L ^ S.toDomSeq.sc p.1 by omega)
    have hJD : VecUnits.SuppIn D J := by
      intro j z hz
      by_cases hz' : z ∈ block[p]
      · have hOut : z ∉ S.ef ⁻¹' ΩD := fun hz'' => hz ((hGeo.clipped z (hClip hz')).mpr hz'')
        have hZero := (hΛ i).1.2 j z (fun hz'' => hOut hz''.1)
        change (h z : ℂ) • Λ i j z = 0
        rw [hZero, smul_zero]
      · exact VecUnits.HL_supp h hsupp j z hz'
    have hJV (j : Fin 4) (z : Fine) : ‖J j z‖ ≤ A := by
      change ‖(h z : ℂ) • Λ i j z‖ ≤ ‖Λ‖
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
      have hd := (norm_le_pi_norm (Λ i j) z).trans ((norm_le_pi_norm (Λ i) j).trans (norm_le_pi_norm Λ i))
      exact (mul_le_mul (hh z) hd (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
    have hMain := (retained_vector_factor_source_holder_principal hG hM hR hme heM hq hGeo hδ hβ hβ₁ hβ₀
      hBβ hB'β hTransport y p hy hp ζ₀ hζ₀ J hA (VecUnits.HL_supp h hWide) hJV b b κ κ μ hUW hOp hPhys hJD).1
    have h₁ : walkUnitHolder U y β f₁ ≤ 6 * (1 + Ch) * Bβ * a * Z * Q * A := by
      have hZ' : ‖ζ₀‖ + walkCubeCutoffHolder (S.toDomSeq.sc y.1) β ζ₀ ≤ (1 + Ch) * Z := (add_comm _ _).le.trans hZ₀
      refine hMain.trans ?_
      calc
        _ ≤ 6 * (Bβ * Q) * (a * (((1 + Ch) * Z) * A)) := by gcongr
        _ = _ := by ring
    have hRS (j : Fin 4) (z : Fine) (hz : S.L ^ S.toDomSeq.sc p.1 < Blocks.dinf z p.1) : R j z = 0 := by
      change -walkUnitSourceCorrection U h b κ (Λ i j) z = 0
      rw [(retained_walk_unit_source_correction hp hNearP hLeib h b κ (Λ i j) (hFirst b κ) (hWide j) z).1 hz,
        neg_zero]
    have hRV (j : Fin 4) (z : Fine) : ‖R j z‖ ≤ 2 * m * A := by
      change ‖-walkUnitSourceCorrection U h b κ (Λ i j) z‖ ≤ _
      rw [norm_neg]
      exact ((retained_walk_unit_source_correction hp hNearP hLeib h b κ (Λ i j) (hFirst b κ) (hWide j) z).2).trans
        (mul_le_mul_of_nonneg_left ((norm_le_pi_norm (Λ i) j).trans (norm_le_pi_norm Λ i)) (by positivity))
    let Rw (r : Bp S) : Forms := fun j => Set.indicator (↑block[r] : Set Fine) (R j)
    let Fw (r : Bp S) := hmulL ζ₀ (K (Rw r) μ)
    have hBlocks : ∑ r ∈ walkCubeNearBlocks p, Rw r = R := by
      funext j
      rw [Finset.sum_apply]
      exact retained_walk_unit_source_blocks p (R j) (hRS j)
    have hw (r : Bp S) (hr : r ∈ walkCubeNearBlocks p) : walkUnitHolder U y β (Fw r) ≤ 4 * ((1 + Ch) * Z) * t := by
      have hwV (j : Fin 4) (z : Fine) : ‖Rw r j z‖ ≤ 2 * m * A := by
        simp only [Rw, Set.indicator_apply]
        split
        · exact hRV j z
        · rw [norm_zero]
          positivity
      have hwS : VecUnits.SuppIn (↑block[r] : Set Fine) (Rw r) :=
        fun j z hz => Set.indicator_of_notMem hz _
      let v := K (Rw r)
      have hwOut (z : Fine) (hz : z ∉ S.ef ⁻¹' ΩD) : v μ z = 0 :=
        GsD_out hG T U 1 D (aC_ne T) (Rw r) μ (fun hz' => hz hz'.1)
      have hNearV (z : Fine) (hz : Blocks.dinf z y.1 ≤ 2 * S.L ^ S.toDomSeq.sc y.1) :=
        retained_vector_green_near_block hG hM hR hme heM hq hGeo hδ hB₀ y p hy hp hNear
          r hr (Rw r) (by positivity : 0 ≤ 2 * m * A) hwS hwV hUW hOp hPhys z (hz.trans (by omega)) μ
      have ht₁ : B₀ * ((S.L : ℝ) * a)^2 * (E * Q) * (2 * m * A) ≤ t := by
        calc
          _ = (m * a) * (2 * (S.L : ℝ)^2 * B₀ * E * Q * a * A) := by ring
          _ ≤ _ := (mul_le_mul_of_nonneg_right hRoom (by positivity)).trans_eq (by dsimp only [t]; ring)
      have ht₂ : a * (B₀ * ((S.L : ℝ) * a) * (E * Q) * (2 * m * A)) ≤ t := by
        calc
          _ ≤ a * (B₀ * ((S.L : ℝ)^2 * a) * (E * Q) * (2 * m * A)) := by gcongr
          _ = (m * a) * (2 * (S.L : ℝ)^2 * B₀ * E * Q * a * A) := by ring
          _ ≤ _ := (mul_le_mul_of_nonneg_right hRoom (by positivity)).trans_eq (by dsimp only [t]; ring)
      have hDeriv (d : Bool) (ν : Fin 4) (z : Fine) (hz : Blocks.dinf z y.1 ≤ 2 * S.L ^ S.toDomSeq.sc y.1) :
          a * ‖signedDiff (T := S) d (aC S) U ν (v μ) z‖ ≤ t := by
        have H := (hNearV z hz).2 d ν
        change ‖vectorSignedDiff (T := S) d (aC S) U ν v μ z‖ ≤ _ at H
        rw [vectorSignedDiff_apply] at H
        exact (mul_le_mul_of_nonneg_left H ha).trans ht₂
      have H := retained_walk_unit_holder_from_differences hDiff y hy hβ hβ₁ ζ₀ (v μ) ht hζ₀ hwOut
        (fun z hz => (hNearV z hz).1.trans ht₁) (fun _ => hDeriv)
      exact H.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hZ₀ (by norm_num)) ht)
    have hSum : f₂ = ∑ r ∈ walkCubeNearBlocks p, Fw r := by
      let op : Module.End ℂ Forms := HL ζ₀ * K
      change op R μ = _
      simp only [Fw, ← show ∀ r, op (Rw r) μ = hmulL ζ₀ (K (Rw r) μ) from fun _ => rfl,
        ← Finset.sum_apply, ← map_sum, hBlocks]
    have h₂ : walkUnitHolder U y β f₂ ≤ (16 * Nc * Ch^2 * (S.L : ℝ)^2 * E) * B₀ * a * Z * Q * A := by
      have hCard : ((walkCubeNearBlocks p).card : ℝ) ≤ Nc := by
        dsimp only [Nc]
        exact_mod_cast (hNear.1 p hp).2.1
      rw [hSum]
      refine (walkUnitHolder_sum_le U y β _ _).trans ((Finset.sum_le_sum hw).trans ?_)
      rw [Finset.sum_const, nsmul_eq_mul]
      calc
        _ ≤ Nc * (4 * ((1 + Ch) * Z) * t) := mul_le_mul_of_nonneg_right hCard (by positivity)
        _ ≤ Nc * (4 * ((2 * Ch) * Z) * t) := by gcongr <;> linarith only [hCh]
        _ = _ := by dsimp only [t]; ring
    have hSplit : Out i μ = f₁ + f₂ := by
      have hs : HL h (vectorSignedDiff b (aC S) U κ (Λ i)) = vectorSignedDiff b (aC S) U κ J + R := by
        rw [retained_vector_walk_unit_source_split hLeib h b κ (Λ i), sub_eq_add_neg]
      change HL ζ (HL h (K (HL h (vectorSignedDiff b (aC S) U κ (Λ i))))) μ = _
      rw [VecUnits.HL_mul, hs, map_add, map_add, Pi.add_apply]
      rfl
    have hCoef : 6 * (1 + Ch) ≤ B := by
      have h₀ : 1 ≤ Nc * Ch * (S.L : ℝ)^2 * E := one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hNc hCh) hL₂) hE
      have h₁ : (16 * Ch) * 1 ≤ (16 * Ch) * (Nc * Ch * (S.L : ℝ)^2 * E) :=
        mul_le_mul_of_nonneg_left h₀ (by positivity)
      dsimp only [B]
      nlinarith only [h₁, hCh]
    rw [hSplit]
    refine (walkUnitHolder_add_le U y β f₁ f₂).trans ((add_le_add h₁ h₂).trans ?_)
    calc
      _ ≤ B * Bβ * a * Z * Q * A + B * B₀ * a * Z * Q * A := by gcongr
      _ = C := by dsimp only [C]; ring
  have hH (i : ι) (μ : Fin 4) : holderNorm S.L (S.toDomSeq.sc y.1) U β (fun (_ : Unit) => Out i μ) ≤ C :=
    (le_add_of_nonneg_right (norm_nonneg _)).trans (hOut i μ)
  have hV (i : ι) (μ : Fin 4) (z : Fine) : ‖Out i μ z‖ ≤ C :=
    (norm_le_pi_norm _ z).trans ((le_add_of_nonneg_left holderNorm_nonneg).trans (hOut i μ))
  refine (retained_vector_unitHolder_family U β y Out hC hC hH hV).trans ?_
  let Cn := retainedVectorUnitConstant S.L N Ch δ
  have hN : (1 : ℝ) ≤ N := by exact_mod_cast NeZero.pos N
  have hPadding : 1 ≤ N * (S.L : ℝ)^4 := one_le_mul_of_one_le_of_one_le hN (one_le_pow₀ hL)
  have hCn : 2 * B ≤ Cn := by
    calc
      _ = 32 * (Nc * Ch^2 * (S.L : ℝ)^2 * E) := by dsimp only [B]; ring
      _ ≤ ((2^10 : ℝ) * (N * (S.L : ℝ)^4)) * (Nc * Ch^2 * (S.L : ℝ)^2 * E) :=
        mul_le_mul_of_nonneg_right (by linarith only [hPadding]) (by positivity)
      _ = _ := by unfold Cn retainedVectorUnitConstant; dsimp only [Nc, E]; ring
  calc
    _ = (2 * B) * (B₀ + Bβ) * a * Z * Q * A := by dsimp only [C]; ring
    _ ≤ _ := by change _ ≤ Cn * (B₀ + Bβ) * a * Z * Q * A; gcongr

end

end CoreLean.WalkLocal
