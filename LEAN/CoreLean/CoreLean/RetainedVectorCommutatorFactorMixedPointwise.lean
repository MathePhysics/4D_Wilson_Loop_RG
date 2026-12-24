module

public import CoreLean.RetainedVectorCommutatorFactorHolder
public import CoreLean.RetainedVectorCommutatorFactor

@[expose] public section

/-! The principal mixed vector derivative and its source norms. -/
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

omit [NeZero N] in
/-- Cut off a vector source in the ambient frame and bound the reference
seminorm of each component by its original family block norm. -/
theorem retained_vector_cutoff_source_reference_holder
    {U V : Config N (SequenceAverages.N0 S)} {j : ℕ} {h : Fine → ℝ} {Ch α : ℝ}
    (y p : Bp S) (hProducts : RetainedWalkCubeProducts U V j h Ch y p)
    (hCh : 1 ≤ Ch) (hα : 0 ≤ α) (hα₁ : α ≤ 1)
    {ι : Type} [Fintype ι] (Λ : ι → Forms) (hΛ : ∀ i, VecUnits.SuppIn (walkCubeEnlargedBlock p) (Λ i)) :
    ∀ (i : ι) (μ : Fin 4), holderNorm S.L (S.toDomSeq.sc p.1) V α (fun (_ : Unit) => HL h (Λ i) μ) ≤
      6 * Ch * retainedVectorUnitHolder U α p Λ := by
  intro i μ
  let J := fun q : ι × Fin 4 => Λ q.1 q.2
  have hProd := ((hProducts.2.2 α hα hα₁).2 J (fun q => hΛ q.1 q.2))
  have hJ : ‖J‖ ≤ ‖Λ‖ := (pi_norm_le_iff_of_nonneg (norm_nonneg Λ)).2 fun q =>
    (norm_le_pi_norm (Λ q.1) q.2).trans (norm_le_pi_norm Λ q.1)
  let H := holderNorm S.L (S.toDomSeq.sc p.1) V α (fun q => hmulL h (J q))
  have hH : 0 ≤ H := holderNorm_nonneg
  have hSingle : holderNorm S.L (S.toDomSeq.sc p.1) V α (fun (_ : Unit) => HL h (Λ i) μ) ≤ H := by
    apply (holderNorm_le_iff hH).2
    intro u z z' γ hne hd hγ
    exact (holderNorm_le_iff hH).1 (show holderNorm S.L (S.toDomSeq.sc p.1) V α (fun q => hmulL h (J q)) ≤ H
      from le_rfl) (i, μ) z z' γ hne hd hγ
  have hBound : H ≤ 6 * Ch * (holderNorm S.L (S.toDomSeq.sc p.1) U α J + ‖J‖) :=
    (le_add_of_nonneg_right (norm_nonneg _)).trans (hProd.1.trans hProd.2)
  exact hSingle.trans (hBound.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl hJ) (by positivity)))

set_option maxHeartbeats 2000000 in
/-- The principal source remains in the clipped domain. Its correction
is supported on the same nearby blocks for all components of the family. -/
theorem retained_vector_mixed_source_data {G : GaugeGroup N}
    (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R)
    {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)
    {q : (toScales S hM hR).Idx} (hq : (toDomains S hM hR).InD q)
    {ΩD : Set (Tor (ellT S.L S.mT))}
    (hGeo : RetainedWalkCubeLocalGeometry hM hR hme heM hq ΩD)
    {U : Config N (SequenceAverages.N0 S)} {δ Ch : ℝ}
    (p : Bp S) (hp : p.1 ∈ tcube S q.1 (cubeC hM hR (q := q)) 0)
    (hNearP : RetainedWalkCubeNeighbourhood q.1 (cubeC hM hR (q := q)) δ Ch p p)
    (hLeib : RetainedWalkCubeLeibniz U q.1 (cubeC hM hR (q := q)))
    (h : Fine → ℝ) (hh : ∀ z, |h z| ≤ 1) (d : Bool) (ν : Fin 4)
    (hFirst : ∀ z, ‖walkCubeCutoffDifference d ν h z‖ ≤ Ch / sM S q.1)
    {ι : Type} [Fintype ι] (Λ : ι → Forms)
    (hΛ : retainedVectorUnitSource (G := G) (S.ef ⁻¹' ΩD) (walkCubeEnlargedBlock p) Λ) :
    let T := cubeT hM hR hq hme heM
    let Ω := cubeSmallFieldDomain hM hR hme heM (r := 0) hq ΩD
    let D := T.ef ⁻¹' Ω
    let J : ι → Forms := fun i => HL h (Λ i)
    let R : ι → Forms := fun i => -(fun μ => walkUnitSourceCorrection U h d ν (Λ i μ))
    let m := Ch / sM S q.1
    (∀ i, VecUnits.SuppIn D (J i)) ∧
    (∀ i μ z, ‖J i μ z‖ ≤ ‖Λ‖) ∧
    (∀ i μ z, S.L ^ S.toDomSeq.sc p.1 < Blocks.dinf z p.1 → R i μ z = 0) ∧
    (∀ i μ z, ‖R i μ z‖ ≤ 2 * m * ‖Λ‖) ∧
    (∀ i, HL h (vectorSignedDiff d (aC S) U ν (Λ i)) = vectorSignedDiff d (aC S) U ν (J i) + R i) := by
  intro T Ω D J R m
  have hBounds (i : ι) (μ : Fin 4) (z : Fine) :=
    retained_walk_unit_source_correction hp hNearP hLeib h d ν (Λ i μ) hFirst ((hΛ i).2 μ) z
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i μ z hz
    by_cases hzp : z ∈ walkCubeEnlargedBlock p
    · have hzdist : Blocks.dinf z p.1 < S.L ^ S.toDomSeq.sc p.1 := hzp
      have hzN : Blocks.dinf z p.1 ≤ 4 * S.L ^ S.toDomSeq.sc p.1 := by omega
      have hzC := walkCube_near_region hNearP p hp (z := z) hzN
      have hzC' := tcube_mono S q.1 (cubeC hM hR (q := q)) (by decide : 1 ≤ 3) hzC
      have hz' : z ∉ S.ef ⁻¹' ΩD := fun hz' => hz ((hGeo.clipped z hzC').mpr hz')
      change (h z : ℂ) • Λ i μ z = 0
      rw [(hΛ i).1.2 μ z (fun hz'' => hz' hz''.1), smul_zero]
    · exact VecUnits.HL_supp h (hΛ i).2 μ z hzp
  · intro i μ z
    change ‖(h z : ℂ) • Λ i μ z‖ ≤ ‖Λ‖
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
    have hΛ' := (norm_le_pi_norm (Λ i μ) z).trans ((norm_le_pi_norm (Λ i) μ).trans (norm_le_pi_norm Λ i))
    exact (mul_le_mul (hh z) hΛ' (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
  · intro i μ z hz
    change -walkUnitSourceCorrection U h d ν (Λ i μ) z = 0
    rw [(hBounds i μ z).1 hz, neg_zero]
  · intro i μ z
    change ‖-walkUnitSourceCorrection U h d ν (Λ i μ) z‖ ≤ _
    rw [norm_neg]
    have hm : 0 ≤ m := (norm_nonneg _).trans (hFirst z)
    exact (hBounds i μ z).2.trans (mul_le_mul_of_nonneg_left
      ((norm_le_pi_norm (Λ i) μ).trans (norm_le_pi_norm Λ i)) (by positivity))
  · intro i
    rw [retained_vector_walk_unit_source_split hLeib h d ν (Λ i), sub_eq_add_neg]

set_option maxHeartbeats 3400000 in
/-- The mixed source derivative and undifferentiated value at a block
site, using the same vector inverse and the exponent-zero cutoff bound. -/
theorem retained_vector_factor_mixed_pointwise_principal {G : GaugeGroup N} (hG : G.LieInput)
    (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R)
    {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)
    {q : (toScales S hM hR).Idx} (hq : (toDomains S hM hR).InD q)
    {ΩD : Set (Tor (ellT S.L S.mT))}
    (hGeo : RetainedWalkCubeLocalGeometry hM hR hme heM hq ΩD)
    {U V W : Config N (SequenceAverages.N0 S)}
    {δ β₀ β₀zero ε B₀ Bβ B'₀ B'β Bβzero B'βzero : ℝ}
    (hδ : 0 ≤ δ) (hβ₀zero : 0 ≤ β₀zero) (hBβzero : 0 ≤ Bβzero) (hB'₀ : 0 ≤ B'₀)
    (y p : Bp S) (hy : y.1 ∈ tcube S q.1 (cubeC hM hR (q := q)) 3)
    (hp : p.1 ∈ tcube S q.1 (cubeC hM hR (q := q)) 0) (x : Fine) (hx : x ∈ block[y])
    (J : Forms) {A H : ℝ} (hA : 0 ≤ A) (hH : 0 ≤ H) (hJ : VecUnits.SuppIn (walkCubeEnlargedBlock p) J)
    (hJV : ∀ μ z, ‖J μ z‖ ≤ A)
    (hJH : ∀ i, holderNorm S.L (S.toDomSeq.sc p.1) V ε (fun (_ : Unit) => J i) ≤ H)
    (b d : Bool) (κ ν μ : Fin 4) :
    let T := cubeT hM hR hq hme heM
    let Ω := cubeSmallFieldDomain hM hR hme heM (r := 0) hq ΩD
    let D := T.ef ⁻¹' Ω
    (∀ ρ z, z ∈ nearD T D → U ρ z = W ρ z) →
    CubeSmallFieldOperatorAgreement (S := T) hG D U W →
    VectorPhysicalPropagatorClaims (S := T) hG Ω V W δ β₀ ε B₀ Bβ B'₀ B'β →
    VectorPhysicalPropagatorClaims (S := T) hG Ω V W δ β₀zero ε B₀ Bβzero B'₀ B'βzero →
    VecUnits.SuppIn D J →
    let K : Module.End ℂ Forms := GsD T hG (fun _ => True) logM U 1 D (aC_ne T)
    let v := K (vectorSignedDiff (T := S) d (aC S) U ν J)
    let Q := Real.exp (-(δ * dB S y p))
    ‖v μ x‖ ≤ 2 * Bβzero * Q * (a0 S * aB S y) * A ∧
    ‖vectorSignedDiff (T := S) b (aC S) U κ v μ x‖ ≤ B'₀ * Q * (H + A) := by
  classical
  intro T Ω D hUW hOp hPhys hZero hJD K v Q
  let c := cubeC hM hR (q := q)
  have hBox := tcube_mono S q.1 c (by decide : 0 ≤ 3)
  obtain ⟨yT, hyT, hyScale, hyBlock⟩ := retained_walk_unit_local_block hGeo y hy
  obtain ⟨pT, hpT, hpScale, _⟩ := retained_walk_unit_local_block hGeo p (hBox hp)
  have hxT : x ∈ Blk T.toDomSeq (T.toDomSeq.sc yT.1) yT.1 := hyBlock ▸ hx
  have hpSc : T.toDomSeq.sc pT.1 = S.toDomSeq.sc p.1 := hpT ▸ hGeo.scale p.1 (hBox hp)
  let Js : Fin 4 → Forms := fun i => if i = ν then J else 0
  have hJT (i j : Fin 4) (z : Fine) (hz : aB T pT ≤ (Blocks.dinf z pT.1 : ℝ)) : Js i j z = 0 := by
    by_cases hi : i = ν
    · rw [show Js i = J from ite_eq_left hi]
      rw [hpT, hpScale] at hz
      apply hJ j z
      unfold aB at hz
      exact not_lt_of_ge (by exact_mod_cast hz)
    · rw [show Js i = 0 from ite_eq_right hi]
      rfl
  have hJsV (i j : Fin 4) (z : Fine) : ‖Js i j z‖ ≤ A := by
    by_cases hi : i = ν
    · simpa only [Js, ite_eq_left hi] using hJV j z
    · simpa only [Js, ite_eq_right hi, Pi.zero_apply, norm_zero] using hA
  have hJsH (i j : Fin 4) : holderNorm T.L (T.toDomSeq.sc pT.1) V ε (fun (_ : Unit) z => Js i j z) ≤ H := by
    rw [hpSc]
    by_cases hi : i = ν
    · simpa only [Js, ite_eq_left hi] using hJH j
    · rw [show Js i = 0 from ite_eq_right hi]
      refine (holderNorm_le_iff hH).2 ?_
      intro _ z z' γ hne hd hγ
      simp only [Pi.zero_apply, Ad, mul_zero, zero_mul, sub_zero, norm_zero]
      exact hH
  let K' : Module.End ℂ Forms := GsD T hG (fun _ => True) logM W 1 D (aC_ne T)
  let w := K' (physicalVectorDivergence (S := S) d (aC S) W Js)
  have hvw : v = w := by
    have hSource : vectorSignedDiff (T := S) d (aC S) U ν J = vectorSignedDiff (T := S) d (aC S) W ν J :=
      retained_vector_signedDiff_frame (S := T) d ν hUW J hJD
    have hK : K = K' := hOp.vector
    dsimp only [v, w]
    rw [hK, hSource, retained_vector_signed_source_one W d ν J]
  have hwSupp : VecUnits.SuppIn D w := fun i z hz => GsD_out hG T W 1 D (aC_ne T) _ i hz
  have hFrame : vectorSignedDiff (T := S) b (aC S) U κ w = vectorSignedDiff (T := S) b (aC S) W κ w :=
    retained_vector_signedDiff_frame (S := T) b κ hUW w hwSupp
  let a := a0 S * aB S y
  have ha : a0 T * aB T yT = a := congrArg (a0 S * ·) hyScale
  have hDist : dB S y p ≤ dB T yT pT := by
    change S.dF y.1 p.1 ≤ T.dF yT.1 pT.1
    rw [hyT, hpT]
    exact hGeo.distance _ _
  have hExp := Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left hDist hδ))
  rw [hvw, hFrame]
  constructor
  · let ζ (z : Fine) : ℝ := if z = x then 1 else 0
    have hPoint (z : Fine) : |ζ z| ≤ 1 := by
      by_cases hz : z = x <;> simp [ζ, hz]
    have hMod (z z' : Fine) : |ζ z' - ζ z| ≤ 1 := by
      by_cases hz : z = x <;> by_cases hz' : z' = x <;> norm_num [ζ, hz, hz']
    have hCut : BlockHolderCutoff T yT 0 ζ 1 1 := by
      constructor
      · intro z hz
        have hn : z ≠ x := by
          intro he
          subst z
          have hd := dinf_le_half T hxT
          have hHalf := Blocks.two_half_add_one T.L_odd (T.toDomSeq.sc yT.1)
          omega
        exact ite_eq_right hn
      · exact hPoint
      · intro z z' _
        simpa only [Real.rpow_zero, mul_one] using hMod z z'
    have hV := (hZero.sourceHolder yT pT 0 le_rfl hβ₀zero ζ 1 1 zero_le_one zero_le_one hCut b d μ κ Js A hA hJT hJsV).1.1
    let g : Fine → Mat := hmulL ζ (w μ)
    have hg : ‖w μ x‖ ≤ ‖g‖ := by
      have H := norm_le_pi_norm g x
      have hx' : g x = w μ x := by change (ζ x : ℂ) • w μ x = w μ x; simp [ζ]
      rwa [hx'] at H
    have H := hg.trans ((le_add_of_nonneg_left (holderNorm_nonneg (U := W))).trans hV)
    change ‖w μ x‖ ≤ (Bβzero * Real.exp (-(δ * dB T yT pT))) * ((a0 T * aB T yT) * ((1 + 1) * A)) at H
    rw [ha] at H
    refine H.trans ?_
    calc
      _ ≤ (Bβzero * Q) * (a * ((1 + 1) * A)) := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hExp hBβzero) (mul_nonneg (mul_nonneg (a0_pos S).le (aB_pos S y).le) (by positivity))
      _ = _ := by ring
  · have H' := (hPhys.sourcePointwise yT pT x hxT b d μ κ Js A hA hJsV).2 hJT H hH hJsH
    change ‖vectorSignedDiff (T := S) b (aC S) W κ w μ x‖ ≤
      (B'₀ * Real.exp (-(δ * dB T yT pT))) * (H + A) at H'
    exact H'.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hExp hB'₀) (add_nonneg hH hA))

set_option maxHeartbeats 4800000 in
/-- The mixed pointwise inequality on the physical vector factor with
the common manuscript constant. -/
theorem retained_vector_factor_DFD_pointwise {G : GaugeGroup N} (hG : G.LieInput)
    (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R)
    {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)
    {q : (toScales S hM hR).Idx} (hq : (toDomains S hM hR).InD q)
    {ΩD : Set (Tor (ellT S.L S.mT))}
    (hGeo : RetainedWalkCubeLocalGeometry hM hR hme heM hq ΩD)
    {U V W : Config N (SequenceAverages.N0 S)} {δ Ch β₀ ε B₀ Bβ B'₀ B'β Bβzero B'βzero : ℝ}
    (hδ : 0 ≤ δ) (hCh : 1 ≤ Ch) (hε : 0 ≤ ε) (hε₁ : ε ≤ 1)
    (hB₀ : 0 ≤ B₀) (hBβzero : 0 ≤ Bβzero) (hB'₀ : 0 ≤ B'₀) :
    let T := cubeT hM hR hq hme heM
    let Ω := cubeSmallFieldDomain hM hR hme heM (r := 0) hq ΩD
    let D := T.ef ⁻¹' Ω
    let c := cubeC hM hR (q := q)
    let K : Module.End ℂ Forms := GsD T hG (fun _ => True) logM U 1 D (aC_ne T)
    (∀ ν z, z ∈ nearD T D → U ν z = W ν z) →
    CubeSmallFieldOperatorAgreement (S := T) hG D U W →
    VectorPhysicalPropagatorClaims (S := T) hG Ω V W δ β₀ ε B₀ Bβ B'₀ B'β →
    VectorPhysicalPropagatorClaims (S := T) hG Ω V W δ 0 ε B₀ Bβzero B'₀ B'βzero →
    RetainedWalkCubeLeibniz U q.1 c →
    ∀ h : Fine → ℝ, (∀ z, |h z| ≤ 1) → (∀ b κ z, ‖walkCubeCutoffDifference b κ h z‖ ≤ Ch / sM S q.1) →
    ∀ y p : Bp S, y.1 ∈ tcube S q.1 c 0 → p.1 ∈ tcube S q.1 c 0 →
      RetainedWalkCubeNeighbourhood q.1 c δ Ch y p → RetainedWalkCubeNeighbourhood q.1 c δ Ch p p →
      RetainedWalkCubeProducts U V q.1 h Ch y p →
      ∀ (ι : Type) [Fintype ι] (Λ : ι → Forms),
      retainedVectorUnitSource (G := G) (S.ef ⁻¹' ΩD) (walkCubeEnlargedBlock p) Λ →
      ∀ (b d : Bool) (κ ν : Fin 4) (i : ι) (μ : Fin 4) (x : Fine), x ∈ block[y] →
      let F : Module.End ℂ Forms := HL (N := N) h * K * HL h
      ‖vectorSignedDiff b (aC S) U κ (F (vectorSignedDiff d (aC S) U ν (Λ i))) μ x‖ ≤
        retainedVectorUnitConstant S.L N Ch δ * (B₀ + Bβzero + B'₀ + B'₀) * Real.exp (-(δ * dB S y p)) *
          retainedVectorUnitHolder U ε p Λ := by
  intro T Ω D c K hUW hOp hPhys hZero hLeib h hh hFirst y p hy hp hNear hNearP hProducts ι _ Λ hΛ b d κ ν i μ x hx F
  let J : ι → Forms := fun j => HL h (Λ j)
  let R : ι → Forms := fun j => -(fun ρ => walkUnitSourceCorrection U h d ν (Λ j ρ))
  let D₁ := vectorSignedDiff (T := S) b (aC S) U κ
  let D₂ := vectorSignedDiff (T := S) d (aC S) U ν
  let v := K (D₂ (J i))
  let w := K (R i)
  let a := a0 S * aB S y
  let Q := Real.exp (-(δ * dB S y p))
  let E := Real.exp (34 * (S.L : ℝ) * δ)
  let Nc := 3 * (8 * (S.L : ℝ) + 2)^4
  let m := Ch / sM S q.1
  let A := ‖Λ‖
  let Γ := retainedVectorUnitHolder U ε p Λ
  let H := 6 * Ch * Γ
  have hA : 0 ≤ A := norm_nonneg _
  have hAΓ : A ≤ Γ := le_add_of_nonneg_left holderNorm_nonneg
  have hΓ : 0 ≤ Γ := hA.trans hAΓ
  have hQ : 0 ≤ Q := Real.exp_nonneg _
  have hE : 1 ≤ E := Real.one_le_exp (by positivity)
  have ha : 0 ≤ a := mul_nonneg (a0_pos S).le (aB_pos S y).le
  have hm : 0 ≤ m := div_nonneg (zero_le_one.trans hCh) (sM_pos (S := S) q.1).le
  have hL : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have hL₂ : 1 ≤ (S.L : ℝ)^2 := one_le_pow₀ hL
  have hLp : (S.L : ℝ) ≤ (S.L : ℝ)^2 := le_self_pow₀ hL (by omega)
  have hNc : 1 ≤ Nc := one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ (by linarith : 1 ≤ 8 * (S.L : ℝ) + 2))
  have hCh₀ := zero_le_one.trans hCh
  have hRoom : m * a ≤ Ch := hNear.2.2.2.2.2
  have hy3 := tcube_mono S q.1 c (by decide : 0 ≤ 3) hy
  obtain ⟨hJD, hJV, hRS, hRV, hSplit⟩ := retained_vector_mixed_source_data hM hR hme heM hq hGeo
    p hp hNearP hLeib h hh d ν (hFirst d ν) Λ hΛ
  have hJH : ∀ j ρ, holderNorm S.L (S.toDomSeq.sc p.1) V ε (fun (_ : Unit) => J j ρ) ≤ H :=
    retained_vector_cutoff_source_reference_holder y p hProducts hCh hε hε₁ Λ (fun j => (hΛ j).2)
  obtain ⟨hv, hDv⟩ := retained_vector_factor_mixed_pointwise_principal hG hM hR hme heM hq hGeo
    hδ (le_refl (0 : ℝ)) hBβzero hB'₀ y p hy3 hp x hx (J i) hA (by dsimp only [H]; positivity)
    (VecUnits.HL_supp h (hΛ i).2) (hJV i) (hJH i) b d κ ν μ hUW hOp hPhys hZero (hJD i)
  change ‖v μ x‖ ≤ 2 * Bβzero * Q * a * A at hv
  change ‖D₁ v μ x‖ ≤ B'₀ * Q * (H + A) at hDv
  let Rw (r : Bp S) : Forms := fun ρ => Set.indicator (↑block[r] : Set Fine) (R i ρ)
  have hBlocks : ∑ r ∈ walkCubeNearBlocks p, Rw r = R i := by
    funext ρ
    rw [Finset.sum_apply]
    exact retained_walk_unit_source_blocks p (R i ρ) (hRS i ρ)
  have hCard : ((walkCubeNearBlocks p).card : ℝ) ≤ Nc := by
    dsimp only [Nc]
    exact_mod_cast (hNear.1 p hp).2.1
  have hSum (P : Module.End ℂ Forms) (B : ℝ) (hB : 0 ≤ B)
      (hP : ∀ r ∈ walkCubeNearBlocks p, ‖P (Rw r) μ x‖ ≤ B) : ‖P (R i) μ x‖ ≤ Nc * B := by
    calc
      _ = ‖∑ r ∈ walkCubeNearBlocks p, P (Rw r) μ x‖ := by rw [← Finset.sum_apply, ← Finset.sum_apply, ← map_sum, hBlocks]
      _ ≤ ∑ r ∈ walkCubeNearBlocks p, ‖P (Rw r) μ x‖ := norm_sum_le _ _
      _ ≤ ∑ _r ∈ walkCubeNearBlocks p, B := Finset.sum_le_sum hP
      _ = ((walkCubeNearBlocks p).card : ℝ) * B := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right hCard hB
  have hxL := dinf_le_half S hx
  have hxN : Blocks.dinf x y.1 ≤ 4 * S.L ^ S.toDomSeq.sc y.1 := by
    have hHalf := Blocks.two_half_add_one S.L_odd (S.toDomSeq.sc y.1)
    omega
  have hvR (r : Bp S) (hr : r ∈ walkCubeNearBlocks p) :
      ‖K (Rw r) μ x‖ ≤ B₀ * (S.L * a)^2 * (E * Q) * (2 * m * A) ∧
      ‖D₁ (K (Rw r)) μ x‖ ≤ B₀ * (S.L * a) * (E * Q) * (2 * m * A) := by
    have hrV (ρ : Fin 4) (z : Fine) : ‖Rw r ρ z‖ ≤ 2 * m * A := by
      simp only [Rw, Set.indicator_apply]
      split
      · exact hRV i ρ z
      · rw [norm_zero]; positivity
    have hrS : VecUnits.SuppIn (↑block[r] : Set Fine) (Rw r) := fun ρ z hz => Set.indicator_of_notMem hz _
    have H' := retained_vector_green_near_block hG hM hR hme heM hq hGeo hδ hB₀ y p hy hp hNear r hr
      (Rw r) (by positivity : 0 ≤ 2 * m * A) hrS hrV hUW hOp hPhys x hxN μ
    exact ⟨H'.1, H'.2 b κ⟩
  have hw : ‖w μ x‖ ≤ Nc * (B₀ * (S.L * a)^2 * (E * Q) * (2 * m * A)) :=
    hSum K _ (by positivity) (fun r hr => (hvR r hr).1)
  have hDw : ‖D₁ w μ x‖ ≤ Nc * (B₀ * (S.L * a) * (E * Q) * (2 * m * A)) :=
    hSum (D₁ * K) _ (by positivity) (fun r hr => (hvR r hr).2)
  let C := 8 * Nc * Ch^2 * (S.L : ℝ)^2 * E
  have hCCh : 8 * Ch ≤ C := by
    have H' : 1 ≤ Nc * Ch * (S.L : ℝ)^2 * E := one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hNc hCh) hL₂) hE
    have H'' := le_mul_of_one_le_right (show 0 ≤ 8 * Ch by positivity) H'
    dsimp only [C]; nlinarith only [H'']
  have hC₀ : 0 ≤ C := by dsimp only [C]; positivity
  have hBoundV : m * ‖v μ x‖ ≤ C * Bβzero * Q * Γ := by
    refine (mul_le_mul_of_nonneg_left hv hm).trans ?_
    calc
      _ = 2 * (m * a) * Bβzero * Q * A := by ring
      _ ≤ 2 * Ch * Bβzero * Q * Γ := by gcongr
      _ ≤ _ := by gcongr; linarith only [hCCh, hCh]
  have hBoundD : ‖D₁ v μ x‖ ≤ C * B'₀ * Q * Γ := by
    refine hDv.trans ?_
    calc
      _ ≤ B'₀ * Q * (H + Γ) := by gcongr
      _ = (6 * Ch + 1) * B'₀ * Q * Γ := by dsimp only [H]; ring
      _ ≤ _ := by gcongr; linarith only [hCCh, hCh]
  have hBoundW : m * ‖w μ x‖ + ‖D₁ w μ x‖ ≤ C * B₀ * Q * Γ := by
    refine (add_le_add (mul_le_mul_of_nonneg_left hw hm) hDw).trans ?_
    let X := B₀ * Q * A
    have hX : 0 ≤ X := by dsimp only [X]; positivity
    calc
      _ = (2 * Nc * (m * a)^2 * (S.L : ℝ)^2 * E + 2 * Nc * (m * a) * S.L * E) * X := by
        dsimp only [X]; ring
      _ ≤ (2 * Nc * Ch^2 * (S.L : ℝ)^2 * E + 2 * Nc * Ch^2 * (S.L : ℝ)^2 * E) * X := by
        have hSquare := pow_le_pow_left₀ (mul_nonneg hm ha) hRoom 2
        have hCh' : Ch ≤ Ch^2 := le_self_pow₀ hCh (by omega)
        have hRoom' := hRoom.trans hCh'
        gcongr
      _ = (C / 2) * B₀ * Q * A := by dsimp only [C, X]; ring
      _ ≤ _ := by gcongr; linarith only [hC₀]
  have hEq : F (D₂ (Λ i)) = HL h (v + w) := by
    change HL h (K (HL h (D₂ (Λ i)))) = _
    rw [hSplit i, map_add]
  rw [hEq, vectorSignedDiff_apply]
  change ‖signedDiff (T := S) b (aC S) U κ (hmulL h ((v + w) μ)) x‖ ≤ _
  rw [(hLeib b κ x h ((v + w) μ)).1]
  have hSize : ‖signedDiff (T := S) b (aC S) U κ ((v + w) μ) x‖ ≤ ‖D₁ v μ x‖ + ‖D₁ w μ x‖ := by
    rw [← vectorSignedDiff_apply, map_add, Pi.add_apply, Pi.add_apply]
    exact norm_add_le _ _
  have hMain := (norm_add_le _ _).trans (add_le_add
    (show ‖(h (walkCubeShift b κ x) : ℂ) • signedDiff (T := S) b (aC S) U κ ((v + w) μ) x‖ ≤
        ‖D₁ v μ x‖ + ‖D₁ w μ x‖ from by
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
      exact (mul_le_mul (hh _) hSize (norm_nonneg _) zero_le_one).trans_eq (one_mul _))
    (show ‖walkCubeCutoffDifference b κ h x • (v + w) μ x‖ ≤ m * (‖v μ x‖ + ‖w μ x‖) from by
      rw [norm_smul, Pi.add_apply, Pi.add_apply]
      exact mul_le_mul (hFirst b κ x) (norm_add_le _ _) (norm_nonneg _) hm))
  have hCn : C ≤ retainedVectorUnitConstant S.L N Ch δ := by
    have hN : (1 : ℝ) ≤ N := by exact_mod_cast NeZero.pos N
    have hX : 1 ≤ N * (S.L : ℝ)^4 := one_le_mul_of_one_le_of_one_le hN (one_le_pow₀ hL)
    calc
      _ = 8 * (Nc * Ch^2 * (S.L : ℝ)^2 * E) := by dsimp only [C]; ring
      _ ≤ ((2^10 : ℝ) * (N * (S.L : ℝ)^4)) * (Nc * Ch^2 * (S.L : ℝ)^2 * E) :=
        mul_le_mul_of_nonneg_right (by linarith only [hX]) (by positivity)
      _ = _ := by unfold retainedVectorUnitConstant; dsimp only [Nc, E]; ring
  refine hMain.trans ?_
  calc
    _ = (m * ‖w μ x‖ + ‖D₁ w μ x‖) + m * ‖v μ x‖ + ‖D₁ v μ x‖ := by ring
    _ ≤ C * B₀ * Q * Γ + C * Bβzero * Q * Γ + C * B'₀ * Q * Γ :=
      add_le_add (add_le_add hBoundW hBoundV) hBoundD
    _ = C * (B₀ + Bβzero + B'₀) * Q * Γ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul hCn (le_add_of_nonneg_right hB'₀) (by positivity) (hC₀.trans hCn)) hQ) hΓ

end

end CoreLean.WalkLocal
