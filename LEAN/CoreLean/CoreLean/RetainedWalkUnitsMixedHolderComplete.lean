module

public import CoreLean.RetainedWalkUnitsMixedHolderSource
public import CoreLean.RetainedWalkUnitsMixedFactor

@[expose] public section

/-! The cutoff estimate for differences on both sides of the scalar factor. -/

namespace CoreLean.WalkLocal

open Lattices WalkBridge SmallFieldBlocks SequenceAverages Transports SFBounds SequenceOperators PairConcrete
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {S : SeqDom} {N : ℕ} [NeZero N]
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "J" => Form0 N (SequenceAverages.N0 S)
local notation "Cfg" => Config N (SequenceAverages.N0 S)
local notation "logM" => fun W : Matˣ => LogM (W : Mat)

set_option maxHeartbeats 3900000 in
-- The cutoff bounds for the principal term, source correction and output error share one frame.
/-- The mixed Hölder estimate of clause (iii) with the common constant
and the manuscript's input exponent. -/
theorem retained_walk_unit_mixed_holder_local {G : GaugeGroup N} (hG : G.LieInput)
    (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R)
    {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)
    {q : (toScales S hM hR).Idx} (hq : (toDomains S hM hR).InD q)
    {ΩD : Set (Tor (ellT S.L S.mT))}
    (hGeo : RetainedWalkCubeLocalGeometry hM hR hme heM hq ΩD)
    {U V W : Cfg} {δ Ch c_sf β β₀ ε B₀ Bβ Bε₀ Bεβ : ℝ}
    (hδ : 0 ≤ δ) (hCh : 1 ≤ Ch) (hβ : 0 ≤ β) (hβ₀ : β ≤ β₀)
    (hε : 0 ≤ ε) (hβε : β + ε ≤ 1)
    (hB₀ : 0 ≤ B₀) (hBβ : 0 ≤ Bβ) (hBε₀ : 0 ≤ Bε₀) (hBεβ : 0 ≤ Bεβ)
    (hLeibniz : RetainedWalkCubeLeibniz U q.1 (cubeC hM hR (q := q)))
    (hTransport : RetainedWalkCubeTransport U V q.1 (cubeC hM hR (q := q)) c_sf)
    (hDiff : RetainedWalkCubeFirstDifferences U ΩD q.1 (cubeC hM hR (q := q)))
    (hUc : ∀ i z, U i z ∈ G.complexified)
    (y p : Bp S) (hy : y.1 ∈ tcube S q.1 (cubeC hM hR (q := q)) 0)
    (hp : p.1 ∈ tcube S q.1 (cubeC hM hR (q := q)) 0)
    (hNear : RetainedWalkCubeNeighbourhood q.1 (cubeC hM hR (q := q)) δ Ch y p)
    (hNearP : RetainedWalkCubeNeighbourhood q.1 (cubeC hM hR (q := q)) δ Ch p p)
    (h : Fine → ℝ) (hh : ∀ z, |h z| ≤ 1) (hProducts : RetainedWalkCubeProducts U V q.1 h Ch y p)
    (hFirst : ∀ b i z, ‖walkCubeCutoffDifference b i h z‖ ≤ Ch / sM S q.1)
    (hSecond : ∀ b i b' i' z, S.ef z ∈ ΩD →
      ‖walkCubeCutoffDifference b' i' (walkUnitRealCutoffDifference b i h) z‖ ≤ Ch / (sM S q.1)^2)
    (ζ : Fine → ℝ) (hζ : ∀ z ∉ walkCubeEnlargedBlock y, ζ z = 0)
    (f : J) (hfLie : ∀ z, f z ∈ G.lieC) (hf : ∀ z ∉ walkCubeEnlargedBlock p, f z = 0)
    (hfDom : ∀ z ∉ S.ef ⁻¹' ΩD, f z = 0) (b d : Bool) (κ i : Fin 4) :
    let T := cubeT hM hR hq hme heM
    let Ω := cubeSmallFieldDomain hM hR hme heM (r := 0) hq ΩD
    let D := T.ef ⁻¹' Ω
    (∀ κ z, z ∈ nearD T D → U κ z = W κ z) →
    CubeSmallFieldOperatorAgreement (S := T) hG D U W →
    ScalarPhysicalPropagatorClaims (S := T) hG Ω V W δ β₀ ε B₀ Bβ Bε₀ Bεβ →
    let K : Module.End ℂ J := Gp T hG (fun _ => True) logM U 1 D
    let v := K (hmulL h (signedDiff (T := S) d (aC S) U i f))
    let R := Real.exp (-(δ * dB S y p))
    let E := Real.exp (34 * (S.L : ℝ) * δ)
    let n := 3 * (8 * (S.L : ℝ) + 2)^4
    let Cn := 2^10 * (N : ℝ) * n * Ch^2 * (S.L : ℝ)^6 * E
    let Z := walkCubeCutoffHolder (S.toDomSeq.sc y.1) β ζ + ‖ζ‖
    walkUnitHolder U y β (hmulL ζ (signedDiff (T := S) b (aC S) U κ (hmulL h v))) ≤
      Cn * (B₀ + Bβ + Bε₀ + Bεβ) * Z * R * walkUnitHolder U p (β + ε) f := by
  intro T Ω D hUW hOps hBounds K v R E n Cn Z
  let a := a0 S * aB S y
  let H := walkUnitHolder U p (β + ε) f
  let φ := walkUnitRealCutoffDifference b κ h
  let step := if b then unit (SequenceAverages.N0 S) κ else -unit (SequenceAverages.N0 S) κ
  let ζ₁ : Fine → ℝ := fun z => ζ z * h (z + step)
  let v₁ := K (signedDiff (T := S) d (aC S) U i (hmulL h f))
  let v₂ := K (-walkUnitSourceCorrection U h d i f)
  let f₅ := hmulL ζ₁ (signedDiff (T := S) b (aC S) U κ v₁)
  let f₆ := hmulL ζ₁ (signedDiff (T := S) b (aC S) U κ v₂)
  let f₇ := hmulL ζ (hmulL φ v)
  have hβ₁ : β ≤ 1 := by linarith only [hε, hβε]
  have hε₁ : ε ≤ 1 := by linarith only [hβ, hβε]
  have hζ₁ (z : Fine) (hz : z ∉ walkCubeEnlargedBlock y) : ζ₁ z = 0 := by
    simp only [ζ₁, hζ z hz, zero_mul]
  have hZ₁ : ‖ζ₁‖ + walkCubeCutoffHolder (S.toDomSeq.sc y.1) β ζ₁ ≤ (1 + Ch) * Z := by
    rw [add_comm]
    exact ((hProducts.2.2 β hβ hβ₁).1 ζ step hζ)
  have hDecay : 0 ≤ R := (Real.exp_pos _).le
  have hE : 1 ≤ E := by rw [← Real.exp_zero]; exact Real.exp_le_exp.mpr (by positivity)
  have hZ : 0 ≤ Z := add_nonneg holderNorm_nonneg (norm_nonneg _)
  have hA : ‖f‖ ≤ H := le_add_of_nonneg_left holderNorm_nonneg
  have hH : 0 ≤ H := (norm_nonneg f).trans hA
  have hL : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have hn : 1 ≤ n := by
    dsimp only [n]
    have h' := one_le_pow₀ (show 1 ≤ 8 * (S.L : ℝ) + 2 by linarith only [hL]) (n := 4)
    linarith
  have ha : 0 ≤ a := mul_nonneg (a0_pos S).le (aB_pos S y).le
  have hCh₂ : 1 + Ch ≤ 2 * Ch := by linarith only [hCh]
  have hΖ : ‖ζ₁‖ + walkCubeCutoffHolder (S.toDomSeq.sc y.1) β ζ₁ ≤ 2 * Ch * Z :=
    hZ₁.trans (mul_le_mul_of_nonneg_right hCh₂ hZ)
  have hSources := retained_walk_unit_mixed_holder_sources hG hM hR hme heM hq hGeo hδ hCh hβ hβ₀
    hε hβε hBβ hBεβ hLeibniz hTransport hUc y p hy hp hNear hNearP h hProducts hFirst ζ₁ hζ₁ f
    hfLie hf hfDom b d κ i hUW hOps hBounds
  have h5 : walkUnitHolder U y β f₅ ≤ 72 * Ch^2 * Bεβ * Z * (R * H) := by
    have h' := hSources.1
    change walkUnitHolder U y β f₅ ≤ 36 * Ch * Bεβ * R *
      (‖ζ₁‖ + walkCubeCutoffHolder (S.toDomSeq.sc y.1) β ζ₁) * H at h'
    exact h'.trans ((mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hΖ (by positivity)) hH).trans_eq (by ring))
  have h6 : walkUnitHolder U y β f₆ ≤ 24 * n * Ch^2 * Bβ * E * Z * (R * H) := by
    have h₆ := hSources.2
    change walkUnitHolder U y β f₆ ≤ 12 * n * Ch * Bβ * (E * R) *
      (‖ζ₁‖ + walkCubeCutoffHolder (S.toDomSeq.sc y.1) β ζ₁) * ‖f‖ at h₆
    have h' := mul_le_mul hΖ hA (norm_nonneg _) (by positivity : 0 ≤ 2 * Ch * Z)
    calc
      _ ≤ 12 * n * Ch * Bβ * (E * R) *
        ((‖ζ₁‖ + walkCubeCutoffHolder (S.toDomSeq.sc y.1) β ζ₁) * ‖f‖) := h₆.trans_eq (by ring)
      _ ≤ (12 * n * Ch * Bβ * (E * R)) * ((2 * Ch * Z) * H) := mul_le_mul_of_nonneg_left h' (by positivity)
      _ = _ := by ring
  have hProfile := retained_walk_unit_mixed_response_bounds hG hM hR hme heM hq hGeo hδ hCh hε hε₁
    hB₀ hBε₀ hLeibniz hUc y p hy hp hNear hNearP h hh hProducts hFirst f hfLie hf hfDom d i hUW hOps hBounds
  have hMono : walkUnitHolder U p ε f ≤ H := walkUnitHolder_mono_exponent U p f (by linarith only [hβ])
  have hvDom (z : Fine) (hz : z ∉ S.ef ⁻¹' ΩD) : v z = 0 := by
    let zT : Site (SequenceAverages.N0 T) := z
    have hzD : zT ∉ D := fun h => hz h.1
    have hvFix : piF0 hG D v = v :=
      (Gp_supp T hG U 1 D (fun _ => True) logM (hmulL h (signedDiff (T := S) d (aC S) U i f))).1
    let P : Site (SequenceAverages.N0 T) → Mat := fun t => piProj hG (v t)
    have hvz : D.indicator P zT = v z := congrFun hvFix zT
    exact hvz.symm.trans (Set.indicator_of_notMem hzD P)
  have hφ (z : Fine) : |φ z| ≤ Ch / sM S q.1 := by
    have h := hFirst b κ z
    rwa [← walkUnitRealCutoffDifference_cast, Complex.norm_real, Real.norm_eq_abs] at h
  have hφD (d' : Bool) (i' : Fin 4) (z : Fine) (hz : v z ≠ 0) :
      ‖walkCubeCutoffDifference d' i' φ z‖ ≤ Ch / (sM S q.1)^2 :=
    hSecond b κ d' i' z (not_not.mp (fun hz' => hz (hvDom z hz')))
  have haM : a ≤ sM S q.1 := by
    have hRoom := hNear.2.2.2.2.2
    rw [div_mul_eq_mul_div, div_le_iff₀ (sM_pos (S := S) q.1)] at hRoom
    exact le_of_mul_le_mul_left hRoom (zero_lt_one.trans_le hCh)
  have hVal (z : Fine) (hz : Blocks.dinf z y.1 ≤ 2 * S.L ^ S.toDomSeq.sc y.1) :
      ‖v z‖ ≤ 3 * n * Ch * (S.L : ℝ)^2 * B₀ * a * E * (R * ‖f‖) :=
    ((hProfile z (hz.trans (by omega))).1).trans_eq (by ring)
  have hD (b' : Bool) (i' : Fin 4) (z : Fine)
      (hz : Blocks.dinf z y.1 ≤ 2 * S.L ^ S.toDomSeq.sc y.1) :
      ‖signedDiff (T := S) b' (aC S) U i' v z‖ ≤ 8 * n * Ch * S.L * (B₀ + Bε₀) * E * (R * H) := by
    refine ((hProfile z (hz.trans (by omega))).2 b' i').trans ?_
    have h' := mul_le_mul_of_nonneg_left hMono
      (by positivity : 0 ≤ 8 * n * Ch * S.L * (B₀ + Bε₀) * (E * R))
    exact h'.trans_eq (by ring)
  have h7 := retained_walk_unit_mixed_holder_error hDiff hLeibniz y hy hβ hβ₁ ζ φ v
    hCh (zero_le_one.trans hn) (zero_le_one.trans hE) hDecay hB₀ (le_add_of_nonneg_right hBε₀)
    (norm_nonneg f) hA haM hζ hvDom hφ hφD hVal hD
  have hSplit : hmulL ζ (signedDiff (T := S) b (aC S) U κ (hmulL h v)) = (f₅ + f₆) + f₇ := by
    have hv : v = v₁ + v₂ := by
      change K (hmulL h (signedDiff (T := S) d (aC S) U i f)) = _
      rw [retained_walk_unit_source_split hLeibniz h d i f, map_sub]
      change K (signedDiff (T := S) d (aC S) U i (hmulL h f)) - K (walkUnitSourceCorrection U h d i f) =
        K (signedDiff (T := S) d (aC S) U i (hmulL h f)) + K (-walkUnitSourceCorrection U h d i f)
      rw [map_neg, sub_eq_add_neg]
    have hLinear : hmulL ζ₁ (signedDiff (T := S) b (aC S) U κ v) = f₅ + f₆ := by
      have hPhys (u : J) : physicalScalarDifference S U b κ u = signedDiff (T := S) b (aC S) U κ u :=
        physicalScalarDifference_apply (S := S) U b κ u
      rw [hv, ← hPhys, map_add, map_add, hPhys, hPhys]
    rw [← hLinear]
    funext z
    change (ζ z : ℂ) • signedDiff (T := S) b (aC S) U κ (hmulL h v) z =
      (ζ₁ z : ℂ) • signedDiff (T := S) b (aC S) U κ v z + (ζ z : ℂ) • ((φ z : ℂ) • v z)
    rw [(hLeibniz b κ z h v).1, ← walkUnitRealCutoffDifference_cast, smul_add]
    have hStep : walkCubeShift (S := S) b κ z = z + step := by cases b <;> simp [step, walkCubeShift, sub_eq_add_neg]
    rw [hStep, smul_smul]
    exact congrArg (fun c : ℂ => c • signedDiff (T := S) b (aC S) U κ v z +
      (ζ z : ℂ) • ((φ z : ℂ) • v z)) (Complex.ofReal_mul _ _).symm
  let P := n * Ch^2 * (S.L : ℝ)^2 * E
  have hP : 0 ≤ P := by dsimp only [P]; positivity
  have hN : (1 : ℝ) ≤ N := by exact_mod_cast NeZero.pos N
  have hPow : 1 ≤ (S.L : ℝ)^2 := one_le_pow₀ hL
  have hPC : 72 * P ≤ Cn := by
    have hG := one_le_mul_of_one_le_of_one_le hN (one_le_pow₀ hL (n := 4))
    calc
      _ ≤ 1024 * P := mul_le_mul_of_nonneg_right (by norm_num) hP
      _ ≤ ((N : ℝ) * (S.L : ℝ)^4) * (1024 * P) :=
        le_mul_of_one_le_left (by positivity) hG
      _ = _ := by dsimp only [P, Cn]; ring
  have h5' : 72 * Ch^2 ≤ Cn := by
    have h' := one_le_mul_of_one_le_of_one_le hn (one_le_mul_of_one_le_of_one_le hPow hE)
    refine (le_mul_of_one_le_left (by positivity : 0 ≤ 72 * Ch^2) h').trans ?_
    exact (show (n * ((S.L : ℝ)^2 * E)) * (72 * Ch^2) = 72 * P by dsimp only [P]; ring).trans_le hPC
  have h6' : 24 * n * Ch^2 * E ≤ Cn := by
    refine (le_mul_of_one_le_left (by positivity : 0 ≤ 24 * n * Ch^2 * E) hPow).trans ?_
    have h' : (S.L : ℝ)^2 * (24 * n * Ch^2 * E) = 24 * P := by dsimp only [P]; ring
    exact h'.trans_le ((mul_le_mul_of_nonneg_right (by norm_num) hP).trans hPC)
  have h7' : 44 * P ≤ Cn := (mul_le_mul_of_nonneg_right (by norm_num) hP).trans hPC
  rw [hSplit]
  refine (walkUnitHolder_add_le U y β (f₅ + f₆) f₇).trans
    (add_le_add ((walkUnitHolder_add_le U y β f₅ f₆).trans (add_le_add h5 h6)) h7) |>.trans ?_
  have h₁ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h5' hBεβ)
    (mul_nonneg hZ (mul_nonneg hDecay hH))
  have h₂ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h6' hBβ)
    (mul_nonneg hZ (mul_nonneg hDecay hH))
  have h₃ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h7' (add_nonneg hB₀ hBε₀))
    (mul_nonneg hZ (mul_nonneg hDecay hH))
  dsimp only [P] at h₃
  linarith only [h₁, h₂, h₃]

end

end CoreLean.WalkLocal
