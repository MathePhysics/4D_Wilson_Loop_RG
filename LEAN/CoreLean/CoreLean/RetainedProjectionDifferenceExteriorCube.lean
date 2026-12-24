module

public import CoreLean.RetainedProjectionDifferenceExteriorProducts
public import CoreLean.RetainedProjectionDifferenceBlockInverse

@[expose] public section

/-! The given and clipped exterior projection contributions on the inner blocks. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom WalkBridge SmallFieldBlocks SFBounds BlockCalc SequenceOperators
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {S : SeqDom} {G : GaugeGroup N} (hG : G.LieInput)
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Form" => Fine → Mat
local notation "Op" => Module.End ℂ Form
local notation "logM" => fun W : Matˣ => LogM (W : Mat)
local notation "a" => SequenceAverages.a0 S
local notation "spacing[" y "]" => (a * aB S y)
local notation "gap" => ((S.L : ℝ)^S.mM / (S.L : ℝ)^3)
set_option quotPrecheck false in
local notation "blk[" p "]" => Blk S.toDomSeq (S.toDomSeq.sc (p : Bp S).1) p.1

set_option maxHeartbeats 2300000 in
set_option maxRecDepth 5000 in
/-- The two exterior products of each sequence at the rates and
gap of the original cube. -/
theorem retained_projection_exterior_cube_terms
    (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R)
    {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)
    {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD)
    (U : Config N (SequenceAverages.N0 S))
    (q : (toScales S hM hR).Idx) (hq : (toDomainsDirichlet S hM hR hD).InD q)
    (hML : 6 * S.L + 12 ≤ S.L ^ S.mM)
    (l r : Option (Bool × Fin 4)) (y p : Bp S)
    (hy : y ∈ inF hM hR (q := q)) (hp : p ∈ inF hM hR (q := q))
    (hNear : y ∈ projectionNearF hM hR q ∨ p ∈ projectionNearF hM hR q)
    (g : Form) (hg : ∀ z, g z ∈ G.lieC) (hs : ∀ z ∉ blk[p], g z = 0)
    {δ Bsf Bg Bc cSum : ℝ}
    (hδ : 0 ≤ δ) (hB : 0 ≤ Bsf) (hBg : 0 ≤ Bg) (hBc : 0 ≤ Bc)
    (hε : 6 * (Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ)) ≤ δ / 32 / 4)
    (hSum : ∀ u : Bp S, ∑ v : Bp S, Real.exp (-(δ / 32 / 4 * dB S u v)) ≤ cSum)
    (hW : ∀ u ∈ detB S.toDomSeq, ∀ x ∈ Blk S.toDomSeq (S.toDomSeq.sc u) u,
      Wf S U u x ∈ G.complexified ∧
      ∀ Z : Mat, ‖Ad (Wf S U u x) Z‖ ≤ 2 * ‖Z‖ ∧ ‖Ad (Wf S U u x)⁻¹ Z‖ ≤ 2 * ‖Z‖) :
    let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
    let D := S.ef ⁻¹' ΩD
    let Dl := scalarCubeDir (S := S) hM hR hme heM hD q
    let F : Op := Gp S hG (fun _ => True) logM U 1 D
    let Fl : Op := Gp T hG (fun _ => True) logM U 1 Dl
    let C : Op := blockSiteInverse hG S D U
    let Cl : Op := blockSiteInverse hG T Dl U
    let J : Op := hmulL (inC hM hR (q := q))
    let Qt' : Op := Qsd T U
    let Q' : Op := Qd T U
    RetainedProjectionScalarFactors G U F Bg (δ / 2) →
    RetainedProjectionScalarFactors (S := T) G U Fl Bsf δ →
    BB (fun u => spacing[u]) (dB S) C (nrmD S) (nrmD S) Finset.univ Finset.univ Bc (-4) (δ / 32) →
    BB (fun u => SequenceAverages.a0 T * aB T u) (dB T) (blockSiteInverse hG T Dl U)
      (nrmD T) (nrmD T) Finset.univ Finset.univ Bsf (-4) δ →
    6 * (Real.log T.L / ((T.R * T.L ^ T.mM : ℕ) : ℝ)) ≤ δ / 4 →
    (∀ u : Bp T, ∑ v : Bp T, Real.exp (-(δ / 4 * dB T u v)) ≤ cSum) →
    (∀ u ∈ detB T.toDomSeq, ∀ x ∈ Blk T.toDomSeq (T.toDomSeq.sc u) u,
      Wf T U u x ∈ G.complexified ∧
      ∀ Z : Mat, ‖Ad (Wf T U u x) Z‖ ≤ 2 * ‖Z‖ ∧ ‖Ad (Wf T U u x)⁻¹ Z‖ ≤ 2 * ‖Z‖) →
    let L : Op := projectionDifference S U l
    let R : Op := projectionDifference S U r
    let E := Real.exp (-(δ / 512 * gap)) * spacing[y]^(retainedProjectionOrder l r) *
      Real.exp (-(δ / 512 * dB S y p)) * ‖g‖
    let A := 8 * cSum^2 * (S.L : ℝ)^6
    nrmB S (((L * F) * (Qsd S U * ((1 - J) * C + J * C * (1 - J)) * Qd S U) * (F * R)) g) y ≤
      A * (Bg^2 * Bc) * E ∧
    nrmB S (((L * Fl) * (Qt' * ((1 - J) * Cl + J * Cl * (1 - J)) * Q') * (Fl * R)) g) y ≤
      A * Bsf^3 * E := by
  classical
  intro T D Dl F Fl C Cl J Qt' Q' hF hFl hC hCl hεT hSumT hWT L R E A
  let χ := inC hM hR (q := q)
  let D₀ := (S.L : ℝ)^S.mM / (4 * (S.L : ℝ)^3)
  let kl : ℤ := projectionSpacingPower l
  let kr : ℤ := projectionSpacingPower r
  have hkr : kr.natAbs ≤ 2 := by cases r <;> simp [kr, projectionSpacingPower]
  have hOrder : kl + (-4 + kr) = retainedProjectionOrder l r := by
    unfold retainedProjectionOrder
    dsimp only [kl, kr]
    ring
  have hq' := inD_of_inDdir S hM hR hD hq
  have hsep : (∀ u : Bp S, 1 - χ u.1 ≠ 0 → D₀ ≤ dB S y u) ∨
      (∀ u : Bp S, 1 - χ u.1 ≠ 0 → D₀ ≤ dB S u p) := by
    rcases hNear with hyN | hpN
    · exact Or.inl fun u hu => (projectionNearF_distance hM hR hq' hML y hyN).2 u.1
        (one_sub_inC_ne hM hR hu)
    · exact Or.inr fun u hu => ((projectionNearF_distance hM hR hq' hML p hpN).2 u.1
        (one_sub_inC_ne hM hR hu)).trans_eq (S.dF_comm _ _)
  have hD₀ : D₀ = gap / 4 := by dsimp only [D₀]; ring
  have hD₀' : 0 ≤ D₀ := by dsimp only [D₀]; positivity
  have hGoalDecay : 0 ≤ δ / 512 := by positivity
  have hRowDecay : δ / 512 ≤ δ / 32 / 4 := by linarith only [hδ]
  have hFieldRate : δ / 32 ≤ δ / 2 := by linarith only [hδ]
  have h1 := retained_projection_exterior_products hG U (L * F) C (F * R) χ
    (inC_abs hM hR) (one_sub_inC_abs hM hR) y p g hg hs hBg hBc hBg (by positivity) hkr
    hε hSum hW (retained_projection_inverse_lie hG S D U) hC
    ((hF l).1.rate_mono hBg hFieldRate) ((hF r).2.rate_mono hBg hFieldRate) hsep
  have hNear' (v : Bp S) (hv : v ∈ inF hM hR (q := q)) :
      dist (S.ef v.1) (cubeC hM hR (q := q)) ≤ 3 * sM S q.1 := by
    have h := inF_near hM hR hq' v hv
    linarith only [h, sM_pos (S := S) q.1]
  have hyT := (detB_near_iff hM hR hq' hme heM (hNear' y hy)).mpr y.2
  have hpT := (detB_near_iff hM hR hq' hme heM (hNear' p hp)).mpr p.2
  let yT : Bp T := ⟨y.1, hyT⟩
  let pT : Bp T := ⟨p.1, hpT⟩
  have hsT : ∀ z ∉ Blk T.toDomSeq (T.toDomSeq.sc pT.1) pT.1, g z = 0 := by
    intro z hz
    apply hs z
    change z ∉ Blk S.toDomSeq (T.toDomSeq.sc p.1) p.1 at hz
    rwa [sc_near_eq hM hR hq' hme heM (hNear' p hp)] at hz
  have hTdist (u v : Fine) : S.dF u v ≤ T.dF u v :=
    dF_cube_ge hM hR hme heM hq' (r := 0) (by norm_num) u v
  have hsepT : (∀ u : Bp T, 1 - χ u.1 ≠ 0 → D₀ ≤ dB T yT u) ∨
      (∀ u : Bp T, 1 - χ u.1 ≠ 0 → D₀ ≤ dB T u pT) := by
    rcases hNear with hyN | hpN
    · exact Or.inl fun u hu => ((projectionNearF_distance hM hR hq' hML y hyN).2 u.1
        (one_sub_inC_ne hM hR hu)).trans (hTdist _ _)
    · exact Or.inr fun u hu => (((projectionNearF_distance hM hR hq' hML p hpN).2 u.1
        (one_sub_inC_ne hM hR hu)).trans_eq (S.dF_comm _ _)).trans (hTdist _ _)
  let Work := Module.End ℂ (Site (SequenceAverages.N0 T) → Mat)
  let FlT : Work := Fl
  let ClT : Work := Cl
  let JT : Work := hmulL χ
  let LT : Work := projectionDifference T U l * FlT
  let RT : Work := FlT * projectionDifference T U r
  let MT : Work := Qsd T U * ((1 - JT) * ClT + JT * ClT * (1 - JT)) * Qd T U
  have h2 := retained_projection_exterior_products (S := T) hG U
    LT ClT RT χ
    (inC_abs hM hR) (one_sub_inC_abs hM hR) yT pT g hg hsT hB hB hB hδ hkr
    hεT hSumT hWT (retained_projection_inverse_lie hG T Dl U) hCl (hFl l).1 (hFl r).2 hsepT
  change nrmB T ((LT * MT * RT) g) yT ≤ _ at h2
  have hvT : (LT * MT * RT) g = LT (MT (RT g)) := rfl
  rw [hvT] at h2
  have hSpacing : SequenceAverages.a0 T * aB T yT = spacing[y] := by
    change a * (S.L : ℝ)^T.toDomSeq.sc y.1 = a * (S.L : ℝ)^S.toDomSeq.sc y.1
    rw [sc_near_eq hM hR hq' hme heM (hNear' y hy)]
  have h0 : δ / 32 / 4 * D₀ = δ / 512 * gap := by rw [hD₀]; ring
  have hdif : δ / 512 * gap ≤ δ / 4 * D₀ := by
    rw [hD₀]
    have h := mul_nonneg hδ (show 0 ≤ gap by positivity)
    nlinarith only [h]
  have hExp1 := Real.exp_le_exp.mpr
    (neg_le_neg (mul_le_mul_of_nonneg_right hRowDecay (dB_nonneg S y p)))
  have hExp2 := Real.exp_le_exp.mpr (neg_le_neg ((mul_le_mul_of_nonneg_left (hTdist y.1 p.1) hGoalDecay).trans
    (mul_le_mul_of_nonneg_right (show δ / 512 ≤ δ / 4 by linarith only [hδ]) (dB_nonneg T yT pT))))
  have hExp3 := Real.exp_le_exp.mpr (neg_le_neg hdif)
  have hPos := (zpow_pos (mul_pos (SequenceAverages.a0_pos S) (aB_pos S y)) (retainedProjectionOrder l r)).le
  constructor
  · rw [hOrder, h0] at h1
    have hn : 0 ≤ 8 * cSum^2 * (S.L : ℝ)^6 * (Bg * Bc * Bg) *
        Real.exp (-(δ / 512 * gap)) * spacing[y]^(retainedProjectionOrder l r) := by positivity
    exact h1.trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hExp1 hn) (norm_nonneg _)).trans_eq
      (by dsimp only [A, E]; ring))
  · let V : Op := (L * Fl) * (Qt' * ((1 - J) * Cl + J * Cl * (1 - J)) * Q') * (Fl * R)
    have hLocal : nrmB T (V g) yT ≤
        A * (Bsf * Bsf * Bsf) * Real.exp (-(δ / 4 * D₀)) *
          spacing[y]^(retainedProjectionOrder l r) * Real.exp (-(δ / 4 * dB T yT pT)) * ‖g‖ := by
      have hV : V g = LT (MT (RT g)) := by cases l <;> cases r <;> rfl
      rw [hV]
      have hO : (projectionSpacingPower l : ℤ) + (-4 + kr) = retainedProjectionOrder l r := hOrder
      rw [hO, hSpacing, show T.L = S.L from rfl] at h2
      exact h2
    have hN : nrmB T (V g) yT = nrmB S (V g) y :=
      nrmB_local_eq hM hR hq' hme heM (hNear' y hy) y.2 hyT (V g)
    rw [hN] at hLocal
    refine hLocal.trans ?_
    have hpA : 0 ≤ A * (Bsf * Bsf * Bsf) := by dsimp only [A]; positivity
    have hp1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hExp3 hpA) hPos
    have hp2 := mul_le_mul hp1 hExp2 (Real.exp_pos _).le (by positivity)
    exact (mul_le_mul_of_nonneg_right hp2 (norm_nonneg _)).trans_eq (by dsimp only [A, E, dB]; ring)

end

end CoreLean.WalkLocal
