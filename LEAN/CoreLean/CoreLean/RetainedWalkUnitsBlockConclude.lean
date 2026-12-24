module

public import CoreLean.RetainedWalkUnitsBlockFactorsL2

@[expose] public section

/-! The nine scalar block estimates at the common walk coefficient. -/
namespace CoreLean.WalkLocal

open Lattices WalkBridge SmallFieldBlocks SmallFieldDecay SequenceAverages SFBounds SequenceOperators PairConcrete
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {S : SeqDom} {N : ℕ} [NeZero N]
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "J" => Form0 N (SequenceAverages.N0 S)
local notation "Cfg" => Config N (SequenceAverages.N0 S)
local notation "logM" => fun W : Matˣ => LogM (W : Mat)
set_option quotPrecheck false in
local notation "block[" y "]" => Blk S.toDomSeq (S.toDomSeq.sc (y : Bp S).1) y.1

set_option maxHeartbeats 4400000 in
/-- Clause (iv) of the walk-units lemma, with physical scalar operators. -/
theorem retained_walk_units_blockL2_local {G : GaugeGroup N} (hG : G.LieInput)
    (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R)
    {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)
    {q : (toScales S hM hR).Idx} {hq : (toDomains S hM hR).InD q}
    {ΩD : Set (Tor (ellT S.L S.mT))}
    (hGeo : RetainedWalkCubeLocalGeometry hM hR hme heM hq ΩD)
    {U V W : Cfg} {δ β ε Ch B₀ Bβ Bε₀ Bεβ : ℝ} (hδ : 0 ≤ δ) (hB₀ : 0 ≤ B₀) (hCh : 1 ≤ Ch)
    (hUc : ∀ i z, U i z ∈ G.complexified) (hW : WBound S (Wf S U))
    (y p : Bp S) (hy : y.1 ∈ tcube S q.1 (cubeC hM hR (q := q)) 0)
    (hp : p.1 ∈ tcube S q.1 (cubeC hM hR (q := q)) 0)
    (hNear : ∀ x z : Bp S, x.1 ∈ tcube S q.1 (cubeC hM hR (q := q)) 0 →
      z.1 ∈ tcube S q.1 (cubeC hM hR (q := q)) 0 →
      RetainedWalkCubeNeighbourhood q.1 (cubeC hM hR (q := q)) δ Ch x z)
    (hLeib : RetainedWalkCubeLeibniz U q.1 (cubeC hM hR (q := q)))
    (hU : ∀ i z (w : Bp S), w.1 ∈ tcube S q.1 (cubeC hM hR (q := q)) 0 → z ∈ block[w] →
      ∀ Z, hs (Ad (U i z) Z) ≤ 2 * hs Z)
    (h : Fine → ℝ) (hh : ∀ z, |h z| ≤ 1)
    (hFirst : ∀ b κ z, ‖walkCubeCutoffDifference b κ h z‖ ≤ Ch / sM S q.1)
    (hVar : ∀ (w : Bp S) x, x ∈ block[w] → ∀ z ∈ block[w],
      |h x - h z| ≤ (Ch / sM S q.1) * (a0 S * aB S w))
    (hSecond : ∀ b d κ ν z, S.ef z ∈ ΩD →
      ‖walkCubeCutoffDifference b κ (walkUnitRealCutoffDifference d ν h) z‖ ≤ Ch / (sM S q.1)^2)
    (g : Fine → ℝ) (hg : ∀ z, z ∉ block[y] → g z = 0)
    (f : J) (hfLie : ∀ z, f z ∈ G.lieC) (hf : ∀ z, z ∉ block[p] → f z = 0)
    (hfDom : ∀ z ∉ S.ef ⁻¹' ΩD, f z = 0) (b d : Bool) (κ ν : Fin 4) :
    let T := cubeT hM hR hq hme heM
    let Ω := cubeSmallFieldDomain hM hR hme heM (r := 0) hq ΩD
    let D := T.ef ⁻¹' Ω
    (∀ i z, z ∈ nearD T D → U i z = W i z) →
    (∀ i z, z ∉ nearD T D → (W i z : Mat) ∈ Matrix.unitaryGroup (Fin N) ℂ) →
    CubeSmallFieldOperatorAgreement (S := T) hG D U W →
    ScalarPhysicalPropagatorClaims (S := T) hG Ω V W δ β ε B₀ Bβ Bε₀ Bεβ →
    IsUnit (CompressedInverse.ckern (piF0 hG D) (DeltaP T (fun _ => True) logM U 1)) →
    let a := a0 S * aB S y
    let M := (S.L : ℝ)^S.mM
    let n := 3 * (8 * (S.L : ℝ) + 2)^4
    let E_u := Real.exp (34 * (S.L : ℝ) * δ)
    let Cn := 2^10 * (N : ℝ) * n * Ch^2 * (S.L : ℝ)^6 * E_u
    let Λ₂ := Cn * B₀ * Real.exp (-(δ * dB S y p)) * ‖g‖ * physicalScalarBlockL2 p f
    let K : Module.End ℂ J := Gp T hG (fun _ => True) logM U 1 D
    let H : Module.End ℂ J := hmulL h
    let P := WalksG.Kp (DeltaP S (fun _ => True) logM U 1) H
    let F := H * K * H
    let E := P * K * H
    let Ep := H * K * P
    let Δ := fun (b : Bool) (i : Fin 4) => signedDiff (T := S) b (aC S) U i
    let Z := physicalScalarBlockL2 y ∘ hmulL g
    Z (F f) ≤ Λ₂ * a^2 ∧ Z (Δ b κ (F f)) ≤ Λ₂ * a ∧ Z (F (Δ b κ f)) ≤ Λ₂ * a ∧
    Z (Δ b κ (Δ d ν (F f))) ≤ Λ₂ ∧ Z (Δ b κ (F (Δ d ν f))) ≤ Λ₂ ∧
    Z (F (Δ b κ (Δ d ν f))) ≤ Λ₂ ∧ Z (E f) ≤ Λ₂ / M ∧ Z (Ep f) ≤ Λ₂ / M ∧
    Z (E (Δ d ν f)) ≤ Λ₂ / (a * M) := by
  intro T Ω D hUW hWU hOps hBounds hInv a M n E_u Cn Λ₂ K H P F E Ep Δ Z
  let R := Real.exp (-(δ * dB S y p))
  let Q := B₀ * R * (‖g‖ * physicalScalarBlockL2 p f)
  let P₁ := 1 + 2 * n * Ch * E_u
  let C_E := (12 + 4 * (N : ℝ)) * Ch * S.L
  have hL : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have hN : (1 : ℝ) ≤ N := by exact_mod_cast NeZero.pos N
  have hn : 1 ≤ n := by
    dsimp only [n]
    have H := one_le_pow₀ (show (1 : ℝ) ≤ 8 * S.L + 2 by linarith only [hL]) (n := 4)
    linarith only [H]
  have hEu : 1 ≤ E_u := by rw [← Real.exp_zero]; exact Real.exp_le_exp.mpr (by positivity)
  obtain ⟨hC₀, hC₁, hC₂, hC₃, hC₄, hC₅, hC₆⟩ := retained_walk_unit_blockL2_coefficients hN hn hCh hL hEu
  have ha : 0 ≤ a := mul_nonneg (a0_pos S).le (aB_pos S y).le
  have hMpos : 0 < M := by dsimp only [M]; positivity
  have hQ : 0 ≤ Q := mul_nonneg (mul_nonneg hB₀ (Real.exp_pos _).le)
    (mul_nonneg (norm_nonneg _) (retained_walk_unit_blockL2_nonneg p f))
  have hΛ : Cn * Q = Λ₂ := by dsimp only [Q, R, Λ₂]; ac_rfl
  have hScale {c : ℝ} (hc : c ≤ Cn) : c * Q ≤ Λ₂ := (mul_le_mul_of_nonneg_right hc hQ).trans_eq hΛ
  have hLScale {c : ℝ} (hc : c ≤ Cn) {t : ℝ} (ht : 0 ≤ t) : c * (Q * t) ≤ Λ₂ * t :=
    (show c * (Q * t) = (c * Q) * t by ac_rfl).trans_le (mul_le_mul_of_nonneg_right (hScale hc) ht)
  have hDivScale {c : ℝ} (hc : c ≤ Cn) {t : ℝ} (ht : 0 ≤ t) : c * (Q / t) ≤ Λ₂ / t :=
    (show c * (Q / t) = (c * Q) / t by ring).trans_le (div_le_div_of_nonneg_right (hScale hc) ht)
  have hOU (x z : Bp S) (hx : x.1 ∈ tcube S q.1 (cubeC hM hR (q := q)) 0)
      (hz : z.1 ∈ tcube S q.1 (cubeC hM hR (q := q)) 0) (w : Fine → ℝ) (u : J)
      (hu : ∀ t, u t ∈ G.lieC) (hus : ∀ t, t ∉ block[z] → u t = 0) (bs ds : Bool) (i j : Fin 4) :=
    retained_walk_unit_DF_DDF_blockL2 hG hM hR hme heM hGeo hδ hB₀ hCh x z hx hz (hNear x z hx hz)
      hLeib h hh hFirst hSecond w u hu hus bs ds i j hUW (fun t ht => hU i t x hx ht)
      (fun t _ => hWU i t) hOps hBounds
  have hLap (z : Fine) (hz : S.ef z ∈ ΩD) :
      ‖WalkCommutators.lapF (aC S) (fun t => (h t : ℂ)) z‖ ≤ 4 * Ch / (sM S q.1)^2 :=
    (retained_walk_unit_cutoff_laplacian h z (fun i => hSecond false true i i z hz)).trans_eq (by ring)
  have hOE (x z : Bp S) (hx : x.1 ∈ tcube S q.1 (cubeC hM hR (q := q)) 0)
      (hz : z.1 ∈ tcube S q.1 (cubeC hM hR (q := q)) 0) (w : Fine → ℝ)
      (hw : ∀ t, t ∉ block[x] → w t = 0) (u : J)
      (hu : ∀ t, u t ∈ G.lieC) (hus : ∀ t, t ∉ block[z] → u t = 0) :=
    retained_walk_unit_E_ED_blockL2 hG hM hR hme heM hGeo hδ hB₀ hCh hUc hW x z hx hz
      (hNear x z hx hz) (hNear z z hz hz) hLeib h hh hFirst (hVar x) hLap w hw u hu hus d ν hUW hOps hBounds
  have hF₀ := retained_walk_unit_F_blockL2 hG hM hR hme heM hq hGeo hδ hB₀ y p hy hp h g hh f hfLie hf hOps hBounds
  have hDF := hOU y p hy hp g f hfLie hf b d κ ν
  have hFD (d' : Bool) (ν' : Fin 4) := retained_walk_unit_FD_DFD_blockL2 hG hM hR hme heM hGeo hδ hB₀ hCh hUc
    y p hy hp (hNear y p hy hp) (hNear p p hp hp) hLeib h hh hFirst g f hfLie hf hfDom b d' κ ν' hUW hOps hBounds
  have hE := hOE y p hy hp g hg f hfLie hf
  have hKsymm := (retained_walk_unit_trace_symmetries (S := T) hG U D hInv).2
  have hAmbient (u v : J) : P0 (DeltaP S (fun _ => True) logM U 1 u) v =
      P0 u (DeltaP S (fun _ => True) logM U 1 v) := by
    let dS : Data S N := ⟨fun _ => True, logM, U, 0, 1, Set.univ⟩
    have H : pairForm0 (aC S) (DeltaP S (fun _ => True) logM U 1 u) v =
        pairForm0 (aC S) u (DeltaP S (fun _ => True) logM U 1 v) := SequenceSymmetry.DeltaP_symm S dS u v
    rw [pairForm0_eq_P0, pairForm0_eq_P0] at H
    exact mul_left_cancel₀ (pow_ne_zero 4 (aC_ne S)) H
  have hPair := retained_walk_unit_trace_factors h (DeltaP S (fun _ => True) logM U 1) K hAmbient hKsymm
  have hKL (u : J) (z : Fine) : K u z ∈ G.lieC := by
    let zT : Site (SequenceAverages.N0 T) := z
    have he : piF0 hG D (K u) zT = K u z := congrFun (Gp_supp T hG U 1 D (fun _ => True) logM u).1 zT
    rw [← he]
    change D.indicator (fun t => piProj hG (K u t)) zT ∈ G.lieC
    by_cases hz : zT ∈ D
    · rw [Set.indicator_of_mem hz]
      exact proj_mem hG _
    · rw [Set.indicator_of_notMem hz]
      exact (G.lieCSubmodule hG).zero_mem
  have hFL (u : J) (z : Fine) : F u z ∈ G.lieC := (G.lieCSubmodule hG).smul_mem _ (hKL (H u) z)
  have hPL (u : J) (z : Fine) : Ep u z ∈ G.lieC := (G.lieCSubmodule hG).smul_mem _ (hKL (P u) z)
  have hSymm : dB S p y = dB S y p := S.dF_comm _ _
  let oneF : Fine → ℝ := fun _ => 1
  have hOne : ‖oneF‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).2 (fun _ => by simp [oneF])
  have hOneMul (u : J) : hmulL oneF u = u := by
    funext z
    change ((1 : ℝ) : ℂ) • u z = u z
    simp
  have hFDD (u : J) (hu : ∀ z, u z ∈ G.lieC) (hus : ∀ z, z ∉ block[y] → u z = 0) :
      physicalScalarBlockL2 p (physicalScalarDifference S U (!d) ν (physicalScalarDifference S U (!b) κ (F u))) ≤
        (5 * Ch * B₀ * R) * physicalScalarBlockL2 y u := by
    rw [physicalScalarDifference_apply, physicalScalarDifference_apply]
    have H' := (hOU p y hp hy oneF u hu hus (!d) (!b) ν κ).2
    change physicalScalarBlockL2 p (hmulL oneF (Δ (!d) ν (Δ (!b) κ (F u)))) ≤ _ at H'
    rw [hOneMul, hSymm] at H'
    have hb := mul_le_mul_of_nonneg_right hOne (retained_walk_unit_blockL2_nonneg y u)
    have H := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ B₀ * R))
      (by positivity : 0 ≤ 5 * Ch)
    exact H'.trans (H.trans_eq (by ring))
  have hDDin := retained_walk_unit_blockL2_second_input hG y p U F g f hf b d κ ν hPair.1 hFL
    (by positivity : 0 ≤ 5 * Ch * B₀ * R) hFDD
  rw [physicalScalarDifference_apply, physicalScalarDifference_apply] at hDDin
  classical
  let χ : Fine → ℝ := fun z => if z ∈ block[p] then 1 else 0
  have hχ : ‖χ‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).2 (fun z => by dsimp only [χ]; split <;> norm_num)
  have hχg (z : Fine) (hz : z ∉ block[p]) : χ z = 0 := ite_eq_right hz
  have hCE : 0 ≤ C_E := by dsimp only [C_E]; positivity
  have hEpE (u : J) (hu : ∀ z, u z ∈ G.lieC) (hus : ∀ z, z ∉ block[y] → u z = 0) :
      physicalScalarBlockL2 p (E u) ≤ (C_E * B₀ * R / M) * physicalScalarBlockL2 y u := by
    have H' := (hOE p y hp hy χ hχg u hu hus).1
    change physicalScalarBlockL2 p (hmulL χ (E u)) ≤ _ at H'
    have he : physicalScalarBlockL2 p (hmulL χ (E u)) = physicalScalarBlockL2 p (E u) := by
      unfold physicalScalarBlockL2 nrm2
      refine congrArg (fun z : ℝ => (a0 S)^2 * Real.sqrt z) (Finset.sum_congr rfl fun z hz => ?_)
      change hs2 ((χ z : ℂ) • E u z) = _
      simp [χ, hz]
    rw [he, hSymm] at H'
    have hb := mul_le_mul_of_nonneg_right hχ (retained_walk_unit_blockL2_nonneg y u)
    refine H'.trans ((mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ B₀ * R)) hMpos.le) hCE).trans_eq ?_)
    dsimp only [C_E, R]
    ring
  have hC_E : 0 ≤ C_E * B₀ * R / M := by dsimp only [C_E]; positivity
  have hTp := retained_walk_unit_blockL2_transposed_commutator hG y p E Ep g f hf (fun z _ => hPL _ z)
    (fun u => hPair.2 u f) hC_E hEpE
  have hFD₁ : Z (F (Δ b κ f)) ≤ P₁ * (Q * a) :=
    (hFD b κ).1.trans_eq (show (P₁ * B₀ * R * (‖g‖ * physicalScalarBlockL2 p f)) * a = P₁ * (Q * a) by
      dsimp only [Q]; ring)
  refine ⟨hF₀.trans ?_, hDF.1.trans (hLScale hC₁ ha), hFD₁.trans (hLScale hC₃ ha),
    hDF.2.trans (hScale hC₂), (hFD d ν).2.trans ?_, hDDin.trans ?_,
    hE.1.trans (hDivScale hC₅ hMpos.le), hTp.trans ?_, (hE.2 hfDom).trans (hDivScale hC₆ (mul_nonneg ha hMpos.le))⟩
  · exact (show B₀ * R * a^2 * ‖g‖ * physicalScalarBlockL2 p f = 1 * (Q * a^2) by dsimp only [Q]; ring).trans_le
      (hLScale hC₀ (sq_nonneg a))
  · exact (show (1 + Ch) * (P₁ * B₀ * R * (‖g‖ * physicalScalarBlockL2 p f)) = ((1 + Ch) * P₁) * Q by
      dsimp only [Q]; ring).trans_le (hScale hC₄)
  · exact (show (5 * Ch * B₀ * R * ‖g‖) * physicalScalarBlockL2 p f = (5 * Ch) * Q by dsimp only [Q]; ring).trans_le
      (hScale hC₂)
  · exact (show (C_E * B₀ * R / M * ‖g‖) * physicalScalarBlockL2 p f = C_E * (Q / M) by dsimp only [Q]; ring).trans_le
      (hDivScale hC₅ hMpos.le)

end

end CoreLean.WalkLocal
