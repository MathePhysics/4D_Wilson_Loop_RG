module

public import CoreLean.RetainedWalkUnitsHolder

@[expose] public section

/-! The input signed difference in the scalar walk-factor Hölder estimate. -/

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
set_option quotPrecheck false in
local notation "block[" p "]" => Blk S.toDomSeq (S.toDomSeq.sc (p : Bp S).1) p.1

set_option maxHeartbeats 3900000 in
-- The principal term and the source correction use the same clipped Green operator.
/-- The input-difference Hölder estimate in clause (ii), including the
translated correction source. -/
theorem retained_walk_unit_FD_holder_local {G : GaugeGroup N} (hG : G.LieInput)
    (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R)
    {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)
    {q : (toScales S hM hR).Idx} (hq : (toDomains S hM hR).InD q)
    {ΩD : Set (Tor (ellT S.L S.mT))}
    (hGeo : RetainedWalkCubeLocalGeometry hM hR hme heM hq ΩD)
    {U V W : Cfg} {c_sf δ Ch β β₀ ε B₀ Bβ Bε₀ Bεβ : ℝ}
    (hδ : 0 ≤ δ) (hCh : 1 ≤ Ch) (hβ : 0 ≤ β) (hβ₁ : β ≤ 1) (hβ₀ : β ≤ β₀)
    (hB₀ : 0 ≤ B₀) (hBβ : 0 ≤ Bβ) (hBεβ : 0 ≤ Bεβ)
    (hTransport : RetainedWalkCubeTransport U V q.1 (cubeC hM hR (q := q)) c_sf)
    (hLeibniz : RetainedWalkCubeLeibniz U q.1 (cubeC hM hR (q := q)))
    (hDiff : RetainedWalkCubeFirstDifferences U ΩD q.1 (cubeC hM hR (q := q)))
    (hUc : ∀ i z, U i z ∈ G.complexified)
    (y p : Bp S) (hy : y.1 ∈ tcube S q.1 (cubeC hM hR (q := q)) 0)
    (hp : p.1 ∈ tcube S q.1 (cubeC hM hR (q := q)) 0)
    (hNear : RetainedWalkCubeNeighbourhood q.1 (cubeC hM hR (q := q)) δ Ch y p)
    (hNearP : RetainedWalkCubeNeighbourhood q.1 (cubeC hM hR (q := q)) δ Ch p p)
    (h : Fine → ℝ) (hh : ∀ z, |h z| ≤ 1) (hProducts : RetainedWalkCubeProducts U V q.1 h Ch y p)
    (hFirst : ∀ b i z, ‖walkCubeCutoffDifference b i h z‖ ≤ Ch / sM S q.1)
    (ζ : Fine → ℝ) (hζ : ∀ z ∉ walkCubeEnlargedBlock y, ζ z = 0)
    (f : J) (hfLie : ∀ z, f z ∈ G.lieC) (hfBlock : ∀ z, z ∉ block[p] → f z = 0)
    (hfDom : ∀ z ∉ S.ef ⁻¹' ΩD, f z = 0) (b : Bool) (i : Fin 4) :
    let T := cubeT hM hR hq hme heM
    let Ω := cubeSmallFieldDomain hM hR hme heM (r := 0) hq ΩD
    let D := T.ef ⁻¹' Ω
    (∀ κ z, z ∈ nearD T D → U κ z = W κ z) →
    CubeSmallFieldOperatorAgreement (S := T) hG D U W →
    ScalarPhysicalPropagatorClaims (S := T) hG Ω V W δ β₀ ε B₀ Bβ Bε₀ Bεβ →
    let K : Module.End ℂ J := Gp T hG (fun _ => True) logM U 1 D
    let a := a0 S * aB S y
    let R := Real.exp (-(δ * dB S y p))
    let E := Real.exp (34 * (S.L : ℝ) * δ)
    let n := 3 * (8 * (S.L : ℝ) + 2)^4
    let Cn := 2^10 * (N : ℝ) * n * Ch^2 * (S.L : ℝ)^6 * E
    let Z := walkCubeCutoffHolder (S.toDomSeq.sc y.1) β ζ + ‖ζ‖
    walkUnitHolder U y β (hmulL ζ (hmulL h (K (hmulL h (signedDiff (T := S) b (aC S) U i f))))) ≤
      Cn * (B₀ + Bβ) * a * Z * (R * ‖f‖) := by
  intro T Ω D hUW hOps hBounds K a R E n Cn Z
  let g : J := hmulL h f
  let μ : J := walkUnitSourceCorrection U h b i f
  let ζ₁ : Fine → ℝ := fun z => ζ z * h z
  let v₁ : J := K (signedDiff (T := S) b (aC S) U i g)
  let v₂ : J := K μ
  have hζ₁ (z : Fine) (hz : z ∉ walkCubeEnlargedBlock y) : ζ₁ z = 0 := by
    simp only [ζ₁, hζ z hz, zero_mul]
  have hProd : walkCubeCutoffHolder (S.toDomSeq.sc y.1) β ζ₁ + ‖ζ₁‖ ≤ (1 + Ch) * Z := by
    simpa only [ζ₁, Z, add_zero] using ((hProducts.2.2 β hβ hβ₁).1 ζ 0 hζ)
  have hfEnlarged (z : Fine) (hz : z ∉ walkCubeEnlargedBlock p) : f z = 0 := by
    apply hfBlock
    intro hz'
    have hdist := dinf_le_half S hz'
    have hHalf := Blocks.two_half_add_one S.L_odd (S.toDomSeq.sc p.1)
    exact hz (show Blocks.dinf z p.1 < S.L ^ S.toDomSeq.sc p.1 by omega)
  have hgSupp (z : Fine) (hz : z ∉ walkCubeEnlargedBlock p) : g z = 0 := by
    change (h z : ℂ) • f z = 0
    rw [hfEnlarged z hz, smul_zero]
  have hgDom (z : Fine) (hz : z ∉ D) : g z = 0 := by
    change (h z : ℂ) • f z = 0
    by_cases hz' : z ∈ block[p]
    · have hpz := ((hNearP.1 p hp).2.2 p (retained_walk_unit_near_self p)).2 hz'
      have hpz₃ := tcube_mono S q.1 (cubeC hM hR (q := q)) (by decide : 1 ≤ 3) hpz
      have hzD : z ∉ S.ef ⁻¹' ΩD := fun hz'' => hz ((hGeo.clipped z hpz₃).mpr hz'')
      rw [hfDom z hzD, smul_zero]
    · rw [hfBlock z hz', smul_zero]
  have hgLie (z : Fine) : g z ∈ G.lieC := (G.lieCSubmodule hG).smul_mem _ (hfLie z)
  have hgVal (z : Fine) : ‖g z‖ ≤ ‖f‖ := by
    change ‖(h z : ℂ) • f z‖ ≤ ‖f‖
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
    exact ((mul_le_mul_of_nonneg_right (hh z) (norm_nonneg _)).trans_eq (one_mul _)).trans
      (norm_le_pi_norm f z)
  have hμLie (z : Fine) : μ z ∈ G.lieC := by
    have hB : U.val ⟨z, i, b⟩ ∈ G.complexified := by
      cases b
      · exact G.complexified.inv_mem (hUc i (z - unit _ i))
      · exact hUc i z
    exact (G.lieCSubmodule hG).smul_mem _
      (GaugeGroup.Ad_mem_lieC hG hB (hfLie (walkCubeShift b i z)))
  have hMpos := sM_pos (S := S) q.1
  let m := Ch / sM S q.1
  have hm : 0 ≤ m := div_nonneg (zero_le_one.trans hCh) hMpos.le
  have hRoom : m * a ≤ Ch := hNear.2.2.2.2.2
  have ha : 0 ≤ a := mul_nonneg (a0_pos S).le (aB_pos S y).le
  have hR₀ : 0 ≤ R := (Real.exp_pos _).le
  have hL : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have hE : 1 ≤ E := by
    rw [← Real.exp_zero]
    exact Real.exp_le_exp.mpr (by positivity)
  have hZ : 0 ≤ Z := add_nonneg holderNorm_nonneg (norm_nonneg _)
  have hFirstTerm := (retained_walk_unit_FD_holder_principal hG hM hR hme heM hq hGeo
    hδ hβ hβ₁ hβ₀ hBβ hBεβ hTransport y p hy hp ζ₁ hζ₁ g (norm_nonneg f) hgLie hgSupp hgVal
    b b i i hgDom hUW hOps hBounds).1
  have h1 : walkUnitHolder U y β (hmulL ζ₁ v₁) ≤ 6 * (1 + Ch) * Bβ * a * Z * (R * ‖f‖) := by
    have hProd' : ‖ζ₁‖ + walkCubeCutoffHolder (S.toDomSeq.sc y.1) β ζ₁ ≤ (1 + Ch) * Z := by
      rw [add_comm]
      exact hProd
    calc
      _ ≤ 6 * (Bβ * R) * (a * ((‖ζ₁‖ + walkCubeCutoffHolder (S.toDomSeq.sc y.1) β ζ₁) * ‖f‖)) :=
        hFirstTerm
      _ ≤ 6 * (Bβ * R) * (a * (((1 + Ch) * Z) * ‖f‖)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hProd' (norm_nonneg f)) ha) (by positivity)
      _ = _ := by ring
  have hμSupp (z : Fine) (hz : S.L ^ S.toDomSeq.sc p.1 < Blocks.dinf z p.1) : μ z = 0 :=
    (retained_walk_unit_source_correction hp hNearP hLeibniz h b i f (hFirst b i) hfEnlarged z).1 hz
  have hμVal (z : Fine) : ‖μ z‖ ≤ 2 * m * ‖f‖ :=
    (retained_walk_unit_source_correction hp hNearP hLeibniz h b i f (hFirst b i) hfEnlarged z).2
  have h₂Profile := retained_walk_unit_green_near_sum hG hM hR hme heM hq hGeo hδ hB₀ y p hy hp hNear
    μ (by positivity : 0 ≤ 2 * m * ‖f‖) hμLie hμSupp hμVal hUW hOps hBounds
  let P := 2 * n * B₀ * E * (R * ‖f‖)
  let t := Ch * (S.L : ℝ)^2 * a * P
  have hn : 0 ≤ n := by dsimp only [n]; positivity
  have hP : 0 ≤ P := by dsimp only [P]; positivity
  have ht : 0 ≤ t := by dsimp only [t]; positivity
  have hv₂Dom (z : Fine) (hz : z ∉ S.ef ⁻¹' ΩD) : v₂ z = 0 := by
    let zT : Site (SequenceAverages.N0 T) := z
    have hzD : zT ∉ D := fun hz' => hz hz'.1
    have hFixed : piF0 hG D v₂ = v₂ := (Gp_supp T hG U 1 D (fun _ => True) logM μ).1
    let P₀ : Site (SequenceAverages.N0 T) → Mat := fun s => piProj hG (v₂ s)
    have hVal : D.indicator P₀ zT = v₂ z := congrFun hFixed zT
    exact hVal.symm.trans (Set.indicator_of_notMem hzD P₀)
  have hVal (z : Fine) (hz : Blocks.dinf z y.1 ≤ 2 * S.L ^ S.toDomSeq.sc y.1) : ‖(-v₂) z‖ ≤ t := by
    have h' := (h₂Profile z (hz.trans (by omega))).1
    calc
      _ = ‖v₂ z‖ := norm_neg _
      _ ≤ (m * a) * ((S.L : ℝ)^2 * a * P) := h'.trans_eq (by dsimp only [P, E, R]; ring)
      _ ≤ Ch * ((S.L : ℝ)^2 * a * P) := mul_le_mul_of_nonneg_right hRoom (by positivity)
      _ = _ := by dsimp only [t]; ring
  have hGrad (b' : Bool) (i' : Fin 4) (z : Fine)
      (hz : Blocks.dinf z y.1 ≤ 2 * S.L ^ S.toDomSeq.sc y.1) :
      a * ‖signedDiff (T := S) b' (aC S) U i' (-v₂) z‖ ≤ t := by
    have he (g : J) : physicalScalarDifference S U b' i' g = signedDiff (T := S) b' (aC S) U i' g :=
      physicalScalarDifference_apply (S := S) U b' i' g
    rw [← he, map_neg, Pi.neg_apply, norm_neg, he]
    have h' := (h₂Profile z (hz.trans (by omega))).2 b' i'
    have hL₂ : (S.L : ℝ) ≤ (S.L : ℝ)^2 := by nlinarith only [hL, sq_nonneg ((S.L : ℝ) - 1)]
    calc
      _ ≤ (m * a) * ((S.L : ℝ) * a * P) :=
        (mul_le_mul_of_nonneg_left h' ha).trans_eq (by dsimp only [P, E, R]; ring)
      _ ≤ Ch * ((S.L : ℝ) * a * P) := mul_le_mul_of_nonneg_right hRoom (by positivity)
      _ ≤ Ch * ((S.L : ℝ)^2 * a * P) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hL₂ ha) hP) (zero_le_one.trans hCh)
      _ = _ := by dsimp only [t]; ring
  have h2 : walkUnitHolder U y β (hmulL ζ₁ (-v₂)) ≤
      16 * n * Ch^2 * (S.L : ℝ)^2 * E * B₀ * a * Z * (R * ‖f‖) := by
    have h' := retained_walk_unit_holder_from_differences hDiff y hy hβ hβ₁ ζ₁ (-v₂) ht
      hζ₁ (fun z hz => by simp only [Pi.neg_apply, hv₂Dom z hz, neg_zero]) hVal (fun _ => hGrad)
    have hProd' := hProd.trans (mul_le_mul_of_nonneg_right (by linarith only [hCh] : 1 + Ch ≤ 2 * Ch) hZ)
    exact h'.trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hProd'
      (by norm_num)) ht).trans_eq (by dsimp only [t, P]; ring))
  have hSplit : hmulL ζ (hmulL h (K (hmulL h (signedDiff (T := S) b (aC S) U i f)))) =
      hmulL ζ₁ v₁ + hmulL ζ₁ (-v₂) := by
    rw [retained_walk_unit_source_split hLeibniz h b i f, map_sub]
    funext z
    change (ζ z : ℂ) • ((h z : ℂ) • (v₁ z - v₂ z)) =
      (ζ₁ z : ℂ) • v₁ z + (ζ₁ z : ℂ) • (-v₂ z)
    rw [smul_smul, smul_sub, smul_neg, sub_eq_add_neg]
    simp only [ζ₁, Complex.ofReal_mul]
  have hN : (1 : ℝ) ≤ N := by exact_mod_cast NeZero.pos N
  have hn₁ : 1 ≤ n := by
    dsimp only [n]
    have h := one_le_pow₀ (show 1 ≤ 8 * (S.L : ℝ) + 2 by linarith) (n := 4)
    linarith
  have hCn := consts_le_Cn hN hn₁ hCh hL hE
  let B := 1 + Ch + 5 * S.L * E + 16 * n * Ch^2 * (S.L : ℝ)^2 * E
  have hB : B ≤ Cn := hCn.2.2.2.2.1
  have hMain : 6 * (1 + Ch) ≤ B := by
    have h1 := one_le_mul_of_one_le_of_one_le hL hE
    have h2 := le_mul_of_one_le_left (zero_le_one.trans hCh)
      (one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le hn₁ hCh)
        (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hL (n := 2)) hE))
    dsimp only [B]
    nlinarith only [h1, h2, hCh]
  have hErr : 16 * n * Ch^2 * (S.L : ℝ)^2 * E ≤ B := by
    dsimp only [B]
    linarith only [hCh, mul_nonneg (Nat.cast_nonneg S.L) (zero_le_one.trans hE)]
  have hCoeff₁ := mul_le_mul_of_nonneg_right (hMain.trans hB) hBβ
  have hCoeff₂ := mul_le_mul_of_nonneg_right (hErr.trans hB) hB₀
  have hCoeff := mul_le_mul_of_nonneg_right (add_le_add hCoeff₁ hCoeff₂)
    (mul_nonneg (mul_nonneg ha hZ) (mul_nonneg hR₀ (norm_nonneg f)))
  rw [hSplit]
  refine (walkUnitHolder_add_le U y β _ _).trans ((add_le_add h1 h2).trans ?_)
  linarith only [hCoeff]

end

end CoreLean.WalkLocal
