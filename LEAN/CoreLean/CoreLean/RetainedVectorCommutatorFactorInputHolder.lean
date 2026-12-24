module

public import CoreLean.RetainedVectorCommutatorFactorHolder

@[expose] public section

/-! The Hölder estimates for a single signed vector source. -/
namespace CoreLean.WalkLocal

open Lattices SeqDom WalkBridge SequenceAverages SequenceOperators PairConcrete SFBounds SmallFieldBlocks Transports
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {S : SeqDom} {N : ℕ} [NeZero N]
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "logM" => fun W : Matˣ => LogM (W : Mat)

set_option maxHeartbeats 3600000 in
/-- The principal signed source and its first output derivative in the
ambient Hölder norm. The supported source uses the same local frame as
the physical inverse. -/
theorem retained_vector_factor_source_holder_principal {G : GaugeGroup N} (hG : G.LieInput)
    (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R)
    {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)
    {q : (toScales S hM hR).Idx} (hq : (toDomains S hM hR).InD q)
    {ΩD : Set (Tor (ellT S.L S.mT))}
    (hGeo : RetainedWalkCubeLocalGeometry hM hR hme heM hq ΩD)
    {U V W : Config N (SequenceAverages.N0 S)} {c_sf δ β β₀ ε B₀ Bβ B'₀ B'β : ℝ}
    (hδ : 0 ≤ δ) (hβ : 0 ≤ β) (hβ₁ : β ≤ 1) (hβ₀ : β ≤ β₀) (hBβ : 0 ≤ Bβ) (hB'β : 0 ≤ B'β)
    (hTransport : RetainedWalkCubeTransport U V q.1 (cubeC hM hR (q := q)) c_sf)
    (y p : Bp S) (hy : y.1 ∈ tcube S q.1 (cubeC hM hR (q := q)) 0)
    (hp : p.1 ∈ tcube S q.1 (cubeC hM hR (q := q)) 0)
    (ζ : Fine → ℝ) (hζ : ∀ z ∉ walkCubeEnlargedBlock y, ζ z = 0)
    (J : Forms) {A : ℝ} (hA : 0 ≤ A) (hJ : VecUnits.SuppIn (walkCubeEnlargedBlock p) J)
    (hJV : ∀ μ z, ‖J μ z‖ ≤ A) (b d : Bool) (κ ν μ : Fin 4) :
    let T := cubeT hM hR hq hme heM
    let Ω := cubeSmallFieldDomain hM hR hme heM (r := 0) hq ΩD
    let D := T.ef ⁻¹' Ω
    (∀ ρ z, z ∈ nearD T D → U ρ z = W ρ z) →
    CubeSmallFieldOperatorAgreement (S := T) hG D U W →
    VectorPhysicalPropagatorClaims (S := T) hG Ω V W δ β₀ ε B₀ Bβ B'₀ B'β →
    VecUnits.SuppIn D J →
    let K : Module.End ℂ Forms := GsD T hG (fun _ => True) logM U 1 D (aC_ne T)
    let v := K (vectorSignedDiff (T := S) d (aC S) U ν J)
    let Z := ‖ζ‖ + walkCubeCutoffHolder (S.toDomSeq.sc y.1) β ζ
    let Q := Real.exp (-(δ * dB S y p))
    walkUnitHolder U y β (hmulL ζ (v μ)) ≤ 6 * (Bβ * Q) * ((a0 S * aB S y) * (Z * A)) ∧
    (β + ε ≤ 1 → ∀ H : ℝ, 0 ≤ H →
      (∀ i, holderNorm S.L (S.toDomSeq.sc p.1) V (β + ε) (fun (_ : Unit) => J i) ≤ H) →
      walkUnitHolder U y β (hmulL ζ (vectorSignedDiff (T := S) b (aC S) U κ v μ)) ≤
        6 * (B'β * Q) * (Z * (H + A))) := by
  intro T Ω D hUW hOp hPhys hJD K v Z Q
  let c := cubeC hM hR (q := q)
  have hBox := tcube_mono S q.1 c (by decide : 0 ≤ 3)
  obtain ⟨yT, hyT, hyScale, hCut⟩ := retained_vector_local_holder_cutoff hM hR hme heM hq hGeo y (hBox hy) β ζ hζ
  obtain ⟨pT, hpT, hpScale, _⟩ := retained_walk_unit_local_block hGeo p (hBox hp)
  have hpSc : T.toDomSeq.sc pT.1 = S.toDomSeq.sc p.1 := hpT ▸ hGeo.scale p.1 (hBox hp)
  let Js : Fin 4 → Forms := fun i => if i = ν then J else 0
  let Zβ := walkCubeCutoffHolder (S.toDomSeq.sc y.1) β ζ
  have hZβ : 0 ≤ Zβ := holderNorm_nonneg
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
  have h := hPhys.sourceHolder yT pT β hβ hβ₀ ζ ‖ζ‖ Zβ (norm_nonneg _) hZβ hCut b d μ κ Js A hA hJT hJsV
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
  have hCutSupp (u : Fine → Mat) (z : Fine) (hz : z ∉ walkCubeEnlargedBlock y) : hmulL ζ u z = 0 := by
    change (ζ z : ℂ) • u z = 0
    rw [hζ z hz, Complex.ofReal_zero, zero_smul]
  rw [hvw, hFrame]
  constructor
  · let g := hmulL ζ (w μ)
    let H := (Bβ * Real.exp (-(δ * dB T yT pT))) * (a * (Z * A))
    have hGlob := h.1.2
    rw [ha] at hGlob
    have hSup : ‖g‖ ≤ H := by
      have hLoc := h.1.1
      rw [ha] at hLoc
      exact (le_add_of_nonneg_left (holderNorm_nonneg (U := W))).trans hLoc
    have hVal := retained_walk_unit_holder_of_cutoff hTransport y hy hβ hβ₁ g (hCutSupp _) hGlob hSup
    have hNon : 0 ≤ a * (Z * A) := mul_nonneg (mul_nonneg (a0_pos S).le (aB_pos S y).le)
      (mul_nonneg (add_nonneg (norm_nonneg _) hZβ) hA)
    exact hVal.trans ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hExp hBβ) hNon) (by norm_num : (0 : ℝ) ≤ 6)).trans_eq
      (by dsimp only [Q, a]; ring))
  · intro hβε H hH hJH
    have hJsH (i j : Fin 4) :
        holderNorm T.L (T.toDomSeq.sc pT.1) V (β + ε) (fun (_ : Unit) z => Js i j z) ≤ H := by
      rw [hpSc]
      by_cases hi : i = ν
      · simpa only [Js, ite_eq_left hi] using hJH j
      · rw [show Js i = 0 from ite_eq_right hi]
        refine (holderNorm_le_iff hH).2 ?_
        intro _ x x' γ hne hd hγ
        simp only [Pi.zero_apply, Ad, mul_zero, zero_mul, sub_zero, norm_zero]
        exact hH
    have hD := h.2 hβε H hH hJsH
    let g := hmulL ζ (vectorSignedDiff (T := S) b (aC S) W κ w μ)
    let L' := (B'β * Real.exp (-(δ * dB T yT pT))) * (Z * (H + A))
    have hGlob := hD.2
    rw [ha] at hGlob
    have hSup : ‖g‖ ≤ L' := (le_add_of_nonneg_left (holderNorm_nonneg (U := W))).trans hD.1
    have hDeriv := retained_walk_unit_holder_of_cutoff hTransport y hy hβ hβ₁ g (hCutSupp _) hGlob hSup
    have hNon : 0 ≤ Z * (H + A) := mul_nonneg (add_nonneg (norm_nonneg _) hZβ) (add_nonneg hH hA)
    exact hDeriv.trans ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hExp hB'β) hNon) (by norm_num : (0 : ℝ) ≤ 6)).trans_eq
      (by dsimp only [Q]; ring))

end

end CoreLean.WalkLocal
