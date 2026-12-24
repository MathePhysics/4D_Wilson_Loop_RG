module

public import CoreLean.RetainedWalkUnitsMixedResponse
public import CoreLean.VecWalkUnits

@[expose] public section

/-! Profiles of the Green response to the cut off signed source. -/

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

set_option maxHeartbeats 1400000 in
-- Use the same signed source splitting for all output sites and both signs.
/-- Exact value and gradient profiles of the mixed walk-factor response,
before applying the output cutoff or commutator. -/
theorem retained_walk_unit_mixed_response_bounds {G : GaugeGroup N} (hG : G.LieInput)
    (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R)
    {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)
    {q : (toScales S hM hR).Idx} (hq : (toDomains S hM hR).InD q)
    {ΩD : Set (Tor (ellT S.L S.mT))}
    (hGeo : RetainedWalkCubeLocalGeometry hM hR hme heM hq ΩD)
    {U V W : Cfg} {δ Ch β ε B₀ Bβ Bε₀ Bεβ : ℝ}
    (hδ : 0 ≤ δ) (hCh : 1 ≤ Ch) (hε : 0 ≤ ε) (hε₁ : ε ≤ 1)
    (hB₀ : 0 ≤ B₀) (hBε₀ : 0 ≤ Bε₀)
    (hLeibniz : RetainedWalkCubeLeibniz U q.1 (cubeC hM hR (q := q)))
    (hUc : ∀ i z, U i z ∈ G.complexified)
    (y p : Bp S) (hy : y.1 ∈ tcube S q.1 (cubeC hM hR (q := q)) 0)
    (hp : p.1 ∈ tcube S q.1 (cubeC hM hR (q := q)) 0)
    (hNear : RetainedWalkCubeNeighbourhood q.1 (cubeC hM hR (q := q)) δ Ch y p)
    (hNearP : RetainedWalkCubeNeighbourhood q.1 (cubeC hM hR (q := q)) δ Ch p p)
    (h : Fine → ℝ) (hh : ∀ z, |h z| ≤ 1) (hProducts : RetainedWalkCubeProducts U V q.1 h Ch y p)
    (hFirst : ∀ b i z, ‖walkCubeCutoffDifference b i h z‖ ≤ Ch / sM S q.1)
    (f : J) (hfLie : ∀ z, f z ∈ G.lieC) (hf : ∀ z ∉ walkCubeEnlargedBlock p, f z = 0)
    (hfDom : ∀ z ∉ S.ef ⁻¹' ΩD, f z = 0) (d : Bool) (i : Fin 4) :
    let T := cubeT hM hR hq hme heM
    let Ω := cubeSmallFieldDomain hM hR hme heM (r := 0) hq ΩD
    let D := T.ef ⁻¹' Ω
    (∀ κ z, z ∈ nearD T D → U κ z = W κ z) →
    CubeSmallFieldOperatorAgreement (S := T) hG D U W →
    ScalarPhysicalPropagatorClaims (S := T) hG Ω V W δ β ε B₀ Bβ Bε₀ Bεβ →
    let K : Module.End ℂ J := Gp T hG (fun _ => True) logM U 1 D
    let v := K (hmulL h (signedDiff (T := S) d (aC S) U i f))
    let a := a0 S * aB S y
    let E := Real.exp (34 * S.L * δ) * Real.exp (-(δ * dB S y p))
    let n := 3 * (8 * (S.L : ℝ) + 2)^4
    ∀ z : Fine, Blocks.dinf z y.1 ≤ 4 * S.L ^ S.toDomSeq.sc y.1 →
      ‖v z‖ ≤ 3 * n * Ch * (S.L : ℝ)^2 * B₀ * a * E * ‖f‖ ∧
      ∀ b κ, ‖signedDiff (T := S) b (aC S) U κ v z‖ ≤
        8 * n * Ch * S.L * (B₀ + Bε₀) * E * walkUnitHolder U p ε f := by
  intro T Ω D hUW hOps hBounds K v a E n z hz
  let g : J := hmulL h f
  let correction : J := walkUnitSourceCorrection U h d i f
  let v₁ := K (signedDiff (T := S) d (aC S) U i g)
  let v₂ := K correction
  let m := Ch / sM S q.1
  let H := holderNorm S.L (S.toDomSeq.sc p.1) V ε (fun (_ : Unit) => g)
  let Hf := walkUnitHolder U p ε f
  have hH : 0 ≤ H := holderNorm_nonneg
  have hHf : 0 ≤ Hf := add_nonneg holderNorm_nonneg (norm_nonneg _)
  have hA : ‖f‖ ≤ Hf := le_add_of_nonneg_left holderNorm_nonneg
  have hInputBound : H + ‖g‖ ≤ 6 * Ch * Hf :=
    retained_walk_unit_cutoff_input_size hProducts hε hε₁ f hf
  have hgSupp (x : Fine) (hx : x ∉ walkCubeEnlargedBlock p) : g x = 0 := by
    change (h x : ℂ) • f x = 0
    rw [hf x hx, smul_zero]
  have hgDom (x : Fine) (hx : x ∉ D) : g x = 0 := by
    by_cases hx' : x ∈ walkCubeEnlargedBlock p
    · have ht : Blocks.dinf x p.1 < S.L ^ S.toDomSeq.sc p.1 := hx'
      have hxQ := walkCube_near_region hNearP p hp (show Blocks.dinf x p.1 ≤
        4 * S.L ^ S.toDomSeq.sc p.1 by omega)
      have hx₃ := tcube_mono S q.1 (cubeC hM hR (q := q)) (by decide : 1 ≤ 3) hxQ
      have hxΩ : x ∉ S.ef ⁻¹' ΩD := fun hxΩ => hx ((hGeo.clipped x hx₃).mpr hxΩ)
      change (h x : ℂ) • f x = 0
      rw [hfDom x hxΩ, smul_zero]
    · exact hgSupp x hx'
  have hgLie (x : Fine) : g x ∈ G.lieC := (G.lieCSubmodule hG).smul_mem _ (hfLie x)
  have hgVal : ‖g‖ ≤ ‖f‖ := by
    apply (pi_norm_le_iff_of_nonneg (norm_nonneg f)).mpr
    intro x
    change ‖(h x : ℂ) • f x‖ ≤ ‖f‖
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
    exact ((mul_le_mul_of_nonneg_right (hh x) (norm_nonneg _)).trans_eq (one_mul _)).trans
      (norm_le_pi_norm f x)
  have hPrincipal := retained_walk_unit_mixed_principal_near hG hM hR hme heM hq hGeo
    hδ hB₀ hBε₀ y p hy hp hNear g hH hgLie hgSupp (show _ ≤ H from le_rfl)
    d i hgDom hUW hOps hBounds z hz
  have hm : 0 ≤ m := div_nonneg (zero_le_one.trans hCh) (sM_pos (S := S) q.1).le
  have hCorrLie (x : Fine) : correction x ∈ G.lieC := by
    have hB : U.val ⟨x, i, d⟩ ∈ G.complexified := by
      cases d
      · exact G.complexified.inv_mem (hUc i (x - unit _ i))
      · exact hUc i x
    exact (G.lieCSubmodule hG).smul_mem _
      (GaugeGroup.Ad_mem_lieC hG hB (hfLie (walkCubeShift d i x)))
  have hCorrSupp (x : Fine) (hx : S.L ^ S.toDomSeq.sc p.1 < Blocks.dinf x p.1) : correction x = 0 :=
    (retained_walk_unit_source_correction hp hNearP hLeibniz h d i f (hFirst d i) hf x).1 hx
  have hCorrVal (x : Fine) : ‖correction x‖ ≤ 2 * m * ‖f‖ :=
    (retained_walk_unit_source_correction hp hNearP hLeibniz h d i f (hFirst d i) hf x).2
  have hCorrection := retained_walk_unit_green_near_sum hG hM hR hme heM hq hGeo hδ hB₀ y p hy hp hNear
    correction (by positivity : 0 ≤ 2 * m * ‖f‖) hCorrLie hCorrSupp hCorrVal hUW hOps hBounds z hz
  have hv : v = v₁ - v₂ := by
    change K (hmulL h (signedDiff (T := S) d (aC S) U i f)) = _
    rw [retained_walk_unit_source_split hLeibniz h d i f, map_sub]
  have ha : 0 ≤ a := mul_nonneg (a0_pos S).le (aB_pos S y).le
  have hE : 0 ≤ E := by dsimp only [E]; positivity
  have hL : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have hL₂ : (S.L : ℝ) ≤ (S.L : ℝ)^2 := by nlinarith only [hL, sq_nonneg ((S.L : ℝ) - 1)]
  have hn : 1 ≤ n := by
    dsimp only [n]
    have h' := one_le_pow₀ (show 1 ≤ 8 * (S.L : ℝ) + 2 by linarith) (n := 4)
    linarith
  have hRoom : m * a ≤ Ch := hNear.2.2.2.2.2
  have hV₁ : ‖v₁ z‖ ≤ n * Ch * (S.L : ℝ)^2 * B₀ * a * E * ‖f‖ := by
    have h' : ‖v₁ z‖ ≤ n * B₀ * (S.L * a) * E * ‖f‖ :=
      hPrincipal.1.trans (mul_le_mul_of_nonneg_left hgVal (by positivity))
    have hLCh : (S.L : ℝ) ≤ Ch * (S.L : ℝ)^2 := hL₂.trans
      (le_mul_of_one_le_left (sq_nonneg _) hCh)
    have hj := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hLCh ha) hE) (norm_nonneg f)
    calc
      _ ≤ n * B₀ * (S.L * a) * E * ‖f‖ := h'
      _ = (n * B₀) * (S.L * a * E * ‖f‖) := by ring
      _ ≤ (n * B₀) * (Ch * (S.L : ℝ)^2 * a * E * ‖f‖) := mul_le_mul_of_nonneg_left hj (by positivity)
      _ = _ := by ring
  have hV₂ : ‖v₂ z‖ ≤ 2 * n * Ch * (S.L : ℝ)^2 * B₀ * a * E * ‖f‖ := by
    refine hCorrection.1.trans ?_
    calc
      _ = (m * a) * (2 * n * (S.L : ℝ)^2 * B₀ * a * E * ‖f‖) := by ring
      _ ≤ Ch * (2 * n * (S.L : ℝ)^2 * B₀ * a * E * ‖f‖) :=
        mul_le_mul_of_nonneg_right hRoom (by positivity)
      _ = _ := by ring
  constructor
  · rw [hv, Pi.sub_apply]
    exact ((norm_sub_le _ _).trans (add_le_add hV₁ hV₂)).trans_eq (by ring)
  · intro b κ
    have hD₁ : ‖signedDiff (T := S) b (aC S) U κ v₁ z‖ ≤ 6 * Ch * Bε₀ * E * Hf := by
      exact (hPrincipal.2 b κ).trans
        ((mul_le_mul_of_nonneg_left hInputBound (mul_nonneg hBε₀ hE)).trans_eq (by ring))
    have hD₂ : ‖signedDiff (T := S) b (aC S) U κ v₂ z‖ ≤ 2 * n * Ch * S.L * B₀ * E * Hf := by
      refine (hCorrection.2 b κ).trans ?_
      calc
        _ = (m * a) * (2 * n * S.L * B₀ * E * ‖f‖) := by ring
        _ ≤ Ch * (2 * n * S.L * B₀ * E * ‖f‖) := mul_le_mul_of_nonneg_right hRoom (by positivity)
        _ = (2 * n * Ch * S.L * B₀ * E) * ‖f‖ := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hA (by positivity)
    have hD (g : J) :
        physicalScalarDifference S U b κ g = signedDiff (T := S) b (aC S) U κ g :=
      physicalScalarDifference_apply (S := S) U b κ g
    rw [hv, ← hD, map_sub, Pi.sub_apply, hD, hD]
    refine (norm_sub_le _ _).trans ((add_le_add hD₁ hD₂).trans ?_)
    have hBig : 1 ≤ n * S.L := one_le_mul_of_one_le_of_one_le hn hL
    have hB₁ := le_mul_of_one_le_left (by positivity : 0 ≤ 6 * Ch * Bε₀ * E * Hf) hBig
    nlinarith only [hB₁, mul_nonneg (show 0 ≤ n * Ch * S.L * E * Hf by positivity) hB₀,
      mul_nonneg (show 0 ≤ n * Ch * S.L * E * Hf by positivity) hBε₀]

end

end CoreLean.WalkLocal
