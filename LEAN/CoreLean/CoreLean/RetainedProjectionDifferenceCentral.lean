module

public import CoreLean.RetainedProjectionDifferenceProducts
public import CoreLean.RetainedProjectionDifferenceLocal
public import CoreLean.RetainedProjectionDifferenceBlockInverse
public import CoreLean.WalkDirichletProjectionMiddle

@[expose] public section

/-! The three central products of the retained projection comparison. -/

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

omit [NeZero N] in
private theorem retained_projection_single_lower
    {H : Op} {B ρ ρ' : ℝ} {k : ℤ} {y p : Bp S} {g : Form}
    (hB : 0 ≤ B) (hρ : ρ' ≤ ρ)
    (h : nrmB S (H g) y ≤ B * spacing[y]^k * Real.exp (-(ρ * dB S y p)) * ‖g‖) :
    nrmB S (H g) y ≤ B * spacing[y]^k * Real.exp (-(ρ' * dB S y p)) * ‖g‖ := by
  have ha := mul_pos (SequenceAverages.a0_pos S) (aB_pos S y)
  exact h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right hρ (dB_nonneg S y p))))
    (mul_nonneg hB (zpow_pos ha _).le)) (norm_nonneg _))

set_option maxHeartbeats 2800000 in
set_option maxRecDepth 5000 in
/-- The three products through the retained cube, using the same
cut-off physical inverse estimates as clause (ii). -/
theorem retained_projection_central_terms
    (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R)
    {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)
    {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD)
    (U : Config N (SequenceAverages.N0 S))
    (q : (toScales S hM hR).Idx) (hq : (toDomainsDirichlet S hM hR hD).InD q)
    (l r : Option (Bool × Fin 4)) (y p : Bp S)
    (hy : y ∈ inF hM hR (q := q)) (hp : p ∈ inF hM hR (q := q))
    (g : Form) (hg : ∀ z, g z ∈ G.lieC) (hs : ∀ z ∉ blk[p], g z = 0)
    {δ Bsf Bg Bc Kd Kc cSum : ℝ}
    (hδ : 0 ≤ δ) (hB : 0 ≤ Bsf) (hBg : 0 ≤ Bg) (hBc : 0 ≤ Bc) (hKd : 0 ≤ Kd) (hKc : 0 ≤ Kc)
    (hε : 6 * (Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ)) ≤ δ / 128 / 4)
    (hSum : ∀ u : Bp S, ∑ v : Bp S, Real.exp (-(δ / 128 / 4 * dB S u v)) ≤ cSum)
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
    let I := inF hM hR (q := q)
    RetainedProjectionScalarFactors G U F Bg (δ / 2) →
    RetainedProjectionScalarFactors (S := T) G U Fl Bsf δ →
    RetainedDomainDifferenceEstimates G U F Fl q.1 (cubeC hM hR (q := q)) δ Kd →
    BB (fun u => spacing[u]) (dB S) (J * C * J : Op) (nrmD S) (nrmD S) I I Bc (-4) (δ / 32) →
    BB (fun u => spacing[u]) (dB S) (J * (C - Cl) * J : Op) (nrmD S) (nrmD S) I I
      (Kc * Real.exp (-(δ / 128 * gap))) (-4) (δ / 128) →
    BB (fun u => spacing[u]) (dB S) (J * Cl * J : Op) (nrmD S) (nrmD S) I I Bsf (-4) δ →
    let L : Op := projectionDifference S U l
    let R : Op := projectionDifference S U r
    let Q : Op := Qd S U
    let Qt : Op := Qsd S U
    let E := spacing[y]^(retainedProjectionOrder l r) * Real.exp (-(δ / 512 * dB S y p)) * ‖g‖
    let A := 4 * cSum^2 * (S.L : ℝ)^6
    nrmB S (((L * (F - Fl)) * (Qt * (J * C * J) * Q) * (F * R)) g) y ≤
      A * (Kd * Bc * Bg) * Real.exp (-(δ / 4 * gap)) * E ∧
    nrmB S (((L * Fl) * (Qt * (J * (C - Cl) * J) * Q) * (F * R)) g) y ≤
      A * (Bsf * Kc * Bg) * Real.exp (-(δ / 128 * gap)) * E ∧
    nrmB S (((L * Fl) * (Qt * (J * Cl * J) * Q) * ((F - Fl) * R)) g) y ≤
      A * (Bsf * Bsf * Kd) * Real.exp (-(δ / 4 * gap)) * E := by
  classical
  intro T D Dl F Fl C Cl J I hF hFl hDef hMid1 hMid2 hMid3 L R Q Qt E A
  let ρ := δ / 128
  let kl : ℤ := projectionSpacingPower l
  let kr : ℤ := projectionSpacingPower r
  let Kd' := Kd * Real.exp (-(δ / 4 * gap))
  let Kc' := Kc * Real.exp (-(δ / 128 * gap))
  have hρ : 0 ≤ ρ := by dsimp only [ρ]; positivity
  have hKd' : 0 ≤ Kd' := by dsimp only [Kd']; positivity
  have hKc' : 0 ≤ Kc' := by dsimp only [Kc']; positivity
  have hkr : kr.natAbs ≤ 2 := by cases r <;> simp [kr, projectionSpacingPower]
  have hOrd : kl + (-4 + kr) = retainedProjectionOrder l r := by
    unfold retainedProjectionOrder
    dsimp only [kl, kr]
    ring
  have h0 : ρ / 4 = δ / 512 := by dsimp only [ρ]; ring
  have hq' := inD_of_inDdir S hM hR hD hq
  have hc1 (u : Bp S) (hu : u ∈ I) : u.1 ∈ tcube S q.1 (cubeC hM hR (q := q)) 1 := by
    change dist (S.ef u.1) (cubeC hM hR (q := q)) ≤ (((1 : ℕ) : ℝ) + 1) * sM S q.1
    rw [Nat.cast_one]
    have h := inF_near hM hR hq' u hu
    linarith only [h]
  have hc3 (u : Bp S) (hu : u ∈ I) : u.1 ∈ tcube S q.1 (cubeC hM hR (q := q)) 3 := by
    have h := hc1 u hu
    exact tcube_mono S q.1 _ (by decide : 1 ≤ 3) h
  have hLa (u : Bp S) (hu : u ∈ I) (f : Form) (hf : ∀ z, f z ∈ G.lieC)
      (hsf : ∀ z ∉ blk[u], f z = 0) :
      nrmB S ((L * (F - Fl)) f) y ≤ Kd' * spacing[y]^kl * Real.exp (-(ρ * dB S y u)) * ‖f‖ :=
    retained_projection_single_lower hKd' (by dsimp only [ρ]; linarith only [hδ])
      (retained_projection_defect_factors U F Fl q.1 _ hKd hDef y u (hc3 y hy) (hc1 u hu) f hf hsf l).1
  have hLb (u : Bp S) (hu : u ∈ I) (f : Form) (hf : ∀ z, f z ∈ G.lieC)
      (hsf : ∀ z ∉ blk[u], f z = 0) :
      nrmB S ((L * Fl) f) y ≤ Bsf * spacing[y]^kl * Real.exp (-(ρ * dB S y u)) * ‖f‖ := by
    let LT : Op := projectionDifference T U l
    have hL : L = LT := by cases l <;> rfl
    have hLocal : RetainedProjectionSourceBound (S := T) G (L * Fl : Op) Bsf δ kl := by
      rw [hL]
      exact (hFl l).1
    exact retained_projection_single_lower (ρ := δ) hB (by dsimp only [ρ]; linarith only [hδ])
      (retained_projection_local_single hM hR hme heM hq' (L * Fl) hB hδ hLocal y u hy hu f hf hsf)
  have hRa (v : Bp S) (_ : v ∈ I) :
      nrmB S ((F * R) g) v ≤ Bg * spacing[v]^kr * Real.exp (-(ρ * dB S v p)) * ‖g‖ := by
    have ht := (hF r).2.rate_mono hBg (show ρ ≤ δ / 2 by dsimp only [ρ]; linarith only [hδ])
    have hh := zpow_pos (mul_pos (SequenceAverages.a0_pos S) (aB_pos S v)) kr
    refine nrmB_le_of (by positivity) fun x hx => ?_
    exact RetainedProjectionSourceBound.single_block hBg ht v p x hx g hg hs
  have hRb (v : Bp S) (hv : v ∈ I) :
      nrmB S (((F - Fl) * R) g) v ≤ Kd' * spacing[v]^kr * Real.exp (-(ρ * dB S v p)) * ‖g‖ :=
    retained_projection_single_lower hKd' (by dsimp only [ρ]; linarith only [hδ])
      (retained_projection_defect_factors U F Fl q.1 _ hKd hDef v p (hc3 v hv) (hc1 p hp) g hg hs r).2
  have hfar (u : Bp S) (_ : u ∈ I) (v : Bp S) (_ : v ∈ I) :
      0 ≤ dB S y u + dB S u v + dB S v p :=
    add_nonneg (add_nonneg (dB_nonneg S y u) (dB_nonneg S u v)) (dB_nonneg S v p)
  have hLie (M : Op) (hRange : ∀ f : Form, ∀ z, M f z ∈ G.lieC) (f : Form) (x : Fine) :
      (J * M * J) f x ∈ G.lieC :=
    (G.lieCSubmodule hG).smul_mem ((inC hM hR (q := q) x : ℝ) : ℂ) (hRange (J f) x)
  have hMidLower {B s : ℝ} (V : Op) (hB : 0 ≤ B) (h : ρ ≤ s)
      (hV : BB (fun u => spacing[u]) (dB S) V (nrmD S) (nrmD S) I I B (-4) s) :=
    BB_rate_mono (dB_nonneg S) (nrmD_nonneg S) (fun z _ => mul_nonneg hB
      (zpow_pos (mul_pos (SequenceAverages.a0_pos S) (aB_pos S z)) _).le) h hV
  have h1 := retained_projection_product_term hG U (L * (F - Fl)) (J * C * J) (F * R) I I y p g
    hKd' hBc hBg hρ hkr hε hSum hfar hW (hLie C (retained_projection_inverse_lie hG S D U))
    (hMidLower _ hBc (by dsimp only [ρ]; linarith only [hδ]) hMid1) hLa hRa
  have h2 := retained_projection_product_term hG U (L * Fl) (J * (C - Cl) * J) (F * R) I I y p g
    hB hKc' hBg hρ hkr hε hSum hfar hW (hLie (C - Cl) fun f z =>
      (G.lieCSubmodule hG).sub_mem (retained_projection_inverse_lie hG S D U f z)
        (retained_projection_inverse_lie hG T Dl U f z)) hMid2 hLb hRa
  have h3 := retained_projection_product_term hG U (L * Fl) (J * Cl * J) ((F - Fl) * R) I I y p g
    hB hB hKd' hρ hkr hε hSum hfar hW (hLie Cl (retained_projection_inverse_lie hG T Dl U))
    (hMidLower _ hB (by dsimp only [ρ]; linarith only [hδ]) hMid3) hLb hRb
  simp only [hOrd, h0, mul_zero, neg_zero, Real.exp_zero, mul_one] at h1 h2 h3
  exact ⟨h1.trans_eq (by dsimp only [A, E, Kd']; ring),
    h2.trans_eq (by dsimp only [A, E, Kc']; ring),
    h3.trans_eq (by dsimp only [A, E, Kd']; ring)⟩

end

end CoreLean.WalkLocal
