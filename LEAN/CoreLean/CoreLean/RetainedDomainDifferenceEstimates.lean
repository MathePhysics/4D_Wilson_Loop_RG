module

public import CoreLean.RetainedDomainDifferenceComposition
public import CoreLean.WalkDomDiffDsrc

@[expose] public section

/-! The four physical comparison estimates for the clipped scalar Green operator. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom WalkBridge SmallFieldBlocks SFBounds SequenceAverages
  SequenceOperators RelativeAverage CompressedInverse
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {S : SeqDom} {G : GaugeGroup N} (hG : G.LieInput)
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Form" => Fine → Mat
local notation "Op" => Module.End ℂ Form
local notation "logM" => fun W : Matˣ => LogM (W : Mat)
local notation "spacing[" p "]" => (SequenceAverages.a0 S * aB S p)
local notation "gap" => ((S.L : ℝ)^S.mM / (S.L : ℝ)^3)
set_option quotPrecheck false in
local notation "blk[" p "]" => Blk S.toDomSeq (S.toDomSeq.sc (p : Bp S).1) p.1

variable (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R)
variable {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)
variable {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD)
variable (U : Config N (SequenceAverages.N0 S))
variable (q : (toScales S hM hR).Idx) (hq : (toDomainsDirichlet S hM hR hD).InD q)
local notation "hqt" => inD_of_inDdir S hM hR hD hq
local notation "Tq" => cubeT hM hR hqt hme heM
local notation "D" => S.ef ⁻¹' ΩD
local notation "C" => scalarCubeDir (S := S) hM hR hme heM hD q
local notation "Q" => cubeD (S := S) hM hR hqt hme heM
local notation "F" => Gp S hG (fun _ => True) logM U 1 D
local notation "Fq" => Gp Tq hG (fun _ => True) logM U 1 C
local notation "Z" => blockScalarDefect hM hR hme heM hD hG U q hq
local notation "c" => cubeC hM hR (q := q)
set_option quotPrecheck false in
local notation "localSpacing[" z "]" => (SequenceAverages.a0 S * (S.L : ℝ) ^ (Tq).toDomSeq.sc z)

omit [NeZero N] in
private theorem piF0_value_mem (E : Set Fine) (f : Form) (z : Fine) :
    piF0 hG E f z ∈ G.lieC := by
  change E.indicator (fun u => piProj hG (f u)) z ∈ G.lieC
  by_cases hz : z ∈ E
  · rw [Set.indicator_of_mem hz]
    exact proj_mem hG _
  · rw [Set.indicator_of_notMem hz]
    exact (G.lieCSubmodule hG).zero_mem

omit [NeZero N] in
private theorem piF0_value_zero {E : Set Fine} (f : Form) {z : Fine} (hz : z ∉ E) :
    piF0 hG E f z = 0 := by
  change E.indicator (fun u => piProj hG (f u)) z = 0
  exact Set.indicator_of_notMem hz _

/-- A source supported in the geometric cube can meet the ambient
Dirichlet boundary. Both inverses discard its exterior sites. -/
theorem retained_domain_difference_resolvent
    (hId : RetainedDomainDifferenceIdentity hG C (F : Op) (Fq : Op) Z q.1 c)
    (f : Form) (hf : ∀ x ∉ Q, f x = 0) :
    let Fr : Op := F
    let Fl : Op := Fq
    Fr f - Fl f = -Fr (Z (Fl f)) := by
  intro Fr Fl
  classical
  have hC : C = D ∩ Q := by simp only [scalarCubeDir, dite_eq_left hq, cubeD]
  have he : piF0 hG D f = piF0 hG C f := by
    funext x
    change Set.indicator D (fun z => piProj hG (f z)) x =
      Set.indicator C (fun z => piProj hG (f z)) x
    rw [hC]
    by_cases hx : x ∈ D
    · rw [Set.indicator_of_mem hx]
      by_cases hxQ : x ∈ Q
      · rw [Set.indicator_of_mem (show x ∈ D ∩ Q from ⟨hx, hxQ⟩)]
      · rw [Set.indicator_of_notMem (fun h : x ∈ D ∩ Q => hxQ h.2), hf x hxQ,
          piProj_self hG (G.lieCSubmodule hG).zero_mem]
    · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem (fun h : x ∈ D ∩ Q => hx h.1)]
  have hF : Fr (piF0 hG C f) = Fr f := (congrArg (fun v : Form => Fr v) he.symm).trans
    (Gp_supp S hG U 1 D _ _ f).2
  have hFl : Fl (piF0 hG C f) = Fl f := (Gp_supp Tq hG U 1 C _ _ f).2
  have hQf : piF0 hG C (piF0 hG C f) = piF0 hG C f := piF0_idem hG C f
  have h := hId.1 (piF0 hG C f) hQf
  change Fr (piF0 hG C f) - Fl (piF0 hG C f) = -Fr (Z (Fl (piF0 hG C f))) at h
  rw [hF, hFl] at h
  exact h

/-- The normalized local profiles needed for the three resolvent sources.
The square profile includes the composition factor of the local sequence. -/
def RetainedDomainDifferenceLocalProfiles
    (δ Bsf cSum : ℝ) (p : Bp S) (g : Form) : Prop :=
  let aj := sp S.L S.k q.1
  (∀ z, ‖(Fq : Op) g z‖ ≤ localSpacing[z]^2 *
      ((Bsf * ‖g‖) * Real.exp (-(δ * S.dF (bc (Tq).toDomSeq z) p.1)))) ∧
  (∀ b μ z, ‖(Fq : Op) (physicalScalarDifference S U b μ g) z‖ ≤ localSpacing[z]^2 *
      (((S.L : ℝ) * spacing[p]⁻¹ * Bsf * ‖g‖) *
        Real.exp (-(δ / 2 * S.dF (bc (Tq).toDomSeq z) p.1)))) ∧
  ∀ z, ‖(Fq : Op) ((Fq : Op) g) z‖ ≤ localSpacing[z]^2 *
    ((cSum * (S.L : ℝ)^4 * Bsf^2 * aj^2 * ‖g‖) *
      Real.exp (-(δ / 2 * S.dF (bc (Tq).toDomSeq z) p.1)))

set_option maxHeartbeats 1300000 in
set_option maxRecDepth 5000 in
omit [NeZero N] in
private theorem estimates_from_blocks
    (U : Config N (SequenceAverages.N0 S)) (Fr Fl : Op)
    {j : ℕ} {cen : Tor (ellT S.L S.mT)} {δ Bsf Cn : ℝ}
    (hδ₀ : 0 ≤ δ) (hB : 0 ≤ Bsf) (hCn : 0 ≤ Cn)
    (hBlock : ∀ (y p : Bp S), y.1 ∈ tcube S j cen 3 → p.1 ∈ tcube S j cen 1 →
      ∀ g : Form, (∀ z, g z ∈ G.lieC) → (∀ z ∉ blk[p], g z = 0) →
      let cSum := projectionSummationConstant S δ
      let Ka := 32 * Real.exp (5 * δ) * cSum * (96 * Bsf) * Bsf
      let Ka' := 32 * Real.exp (5 * δ) * cSum * (2304 * Cn * Bsf) * Bsf
      let Kc := 32 * (S.L : ℝ)^3 * Real.exp (3 * δ) * cSum * (96 * Bsf) * Bsf
      let K₁ := (S.L : ℝ)^2 * cSum * (96 * Bsf) * Ka
      let K₂ := 32 * cSum^2 * (S.L : ℝ)^6 * Real.exp (3 * δ) * (96 * Bsf) * Bsf^2
      let w₁ := Real.exp (-(δ / 2 * gap)) * Real.exp (-(δ / 4 * dB S y p)) * ‖g‖
      let w₂ := Real.exp (-(δ / 4 * gap)) * Real.exp (-(δ / 8 * dB S y p)) * ‖g‖
      nrmB S (Fr g - Fl g) y ≤ Ka * spacing[y]^2 * w₁ ∧
      (∀ b μ, nrmB S (physicalScalarDifference S U b μ (Fr g - Fl g)) y ≤ Ka' * spacing[y] * w₁) ∧
      (∀ b μ, let f := physicalScalarDifference S U b μ g
        nrmB S (Fr f - Fl f) y ≤ Kc * spacing[y] * w₂) ∧
      nrmB S (Fr (Fr g) - Fl (Fl g)) y ≤ (K₁ + K₂) * spacing[y]^4 * w₂) :
    RetainedDomainDifferenceEstimates G U Fr Fl j cen δ
      (retainedDomainDifferenceCoefficient S.L δ (projectionSummationConstant S δ) Bsf Cn) := by
  intro y p hy hp x hx g hg hgs goalWeight
  obtain ⟨hVal, hGrad, hSrcBound, hSq⟩ := hBlock y p hy hp g hg hgs
  let cSum := projectionSummationConstant S δ
  let Kd := retainedDomainDifferenceCoefficient S.L δ cSum Bsf Cn
  let Ka := 32 * Real.exp (5 * δ) * cSum * (96 * Bsf) * Bsf
  let Ka' := 32 * Real.exp (5 * δ) * cSum * (2304 * Cn * Bsf) * Bsf
  let Kc := 32 * (S.L : ℝ)^3 * Real.exp (3 * δ) * cSum * (96 * Bsf) * Bsf
  let K₁ := (S.L : ℝ)^2 * cSum * (96 * Bsf) * Ka
  let K₂ := 32 * cSum^2 * (S.L : ℝ)^6 * Real.exp (3 * δ) * (96 * Bsf) * Bsf^2
  let w₁ := Real.exp (-(δ / 2 * gap)) * Real.exp (-(δ / 4 * dB S y p)) * ‖g‖
  let w₂ := Real.exp (-(δ / 4 * gap)) * Real.exp (-(δ / 8 * dB S y p)) * ‖g‖
  have hSum₀ : 0 ≤ cSum := by dsimp only [cSum, projectionSummationConstant]; positivity

  let extra := (S.L : ℝ)^2 * cSum * (96 * Bsf) * (96 * Bsf + Real.exp (4 * δ) * Bsf)
  have hKd : Kd = Ka + Ka' + Kc + K₁ + K₂ + extra := by
    dsimp only [Kd, Ka, Ka', Kc, K₁, K₂, extra, retainedDomainDifferenceCoefficient]
    ring
  have hKa₀ : 0 ≤ Ka := by dsimp only [Ka]; positivity
  have hKa₀' : 0 ≤ Ka' := by dsimp only [Ka']; positivity
  have hKc₀ : 0 ≤ Kc := by dsimp only [Kc]; positivity
  have hK₁ : 0 ≤ K₁ := by dsimp only [K₁]; positivity
  have hK₂ : 0 ≤ K₂ := by dsimp only [K₂]; positivity
  have hExtra : 0 ≤ extra := by dsimp only [extra]; positivity
  have hKa : Ka ≤ Kd := by linarith only [hKd, hKa₀', hKc₀, hK₁, hK₂, hExtra]
  have hKa' : Ka' ≤ Kd := by linarith only [hKd, hKa₀, hKc₀, hK₁, hK₂, hExtra]
  have hKc : Kc ≤ Kd := by linarith only [hKd, hKa₀, hKa₀', hK₁, hK₂, hExtra]
  have hKs : K₁ + K₂ ≤ Kd := by linarith only [hKd, hKa₀, hKa₀', hKc₀, hExtra]
  have hKd₀ : 0 ≤ Kd := hKa₀.trans hKa
  have hw₁ : 0 ≤ w₁ := by dsimp only [w₁]; positivity
  have hw₂ : 0 ≤ w₂ := by dsimp only [w₂]; positivity
  have hw : w₁ ≤ w₂ := by
    dsimp only [w₁, w₂]
    have h₁ : Real.exp (-(δ / 2 * gap)) ≤ Real.exp (-(δ / 4 * gap)) :=
      Real.exp_le_exp.mpr (by linarith only [mul_nonneg hδ₀ (by positivity : 0 ≤ gap)])
    have h₂ : Real.exp (-(δ / 4 * dB S y p)) ≤ Real.exp (-(δ / 8 * dB S y p)) :=
      Real.exp_le_exp.mpr (by
        have hd : 0 ≤ δ * dB S y p := mul_nonneg hδ₀ (S.dF_nonneg _ _)
        linarith only [hd])
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul h₁ h₂ (Real.exp_pos _).le (Real.exp_pos _).le) (norm_nonneg _)
  have hySp : 0 ≤ spacing[y] := mul_nonneg (a0_pos S).le (aB_pos S y).le
  have hWeight : goalWeight = Kd * w₂ := by
    dsimp only [goalWeight, Kd, w₂, cSum]
    ring
  rw [hWeight]
  refine ⟨(norm_le_nrmB (Fr g - Fl g) y hx).trans (hVal.trans ?_), ?_, ?_,
    (norm_le_nrmB (Fr (Fr g) - Fl (Fl g)) y hx).trans (hSq.trans ?_)⟩
  · change Ka * spacing[y]^2 * w₁ ≤ spacing[y]^2 * (Kd * w₂)
    exact (mul_le_mul (mul_le_mul_of_nonneg_right hKa (sq_nonneg _)) hw
      hw₁ (mul_nonneg hKd₀ (sq_nonneg _))).trans_eq (by ring)
  · intro b μ
    refine (norm_le_nrmB (physicalScalarDifference S U b μ (Fr g - Fl g)) y hx).trans
      ((hGrad b μ).trans ?_)
    change Ka' * spacing[y] * w₁ ≤ spacing[y] * (Kd * w₂)
    exact (mul_le_mul (mul_le_mul_of_nonneg_right hKa' hySp) hw
      hw₁ (mul_nonneg hKd₀ hySp)).trans_eq (by ring)
  · intro b μ
    let f := physicalScalarDifference S U b μ g
    refine (norm_le_nrmB (Fr f - Fl f) y hx).trans ((hSrcBound b μ).trans ?_)
    change Kc * spacing[y] * w₂ ≤ spacing[y] * (Kd * w₂)
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hKc hySp) hw₂).trans_eq (by ring)
  · change (K₁ + K₂) * spacing[y]^4 * w₂ ≤ spacing[y]^4 * (Kd * w₂)
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hKs (by positivity))
      hw₂).trans_eq (by ring)

set_option maxHeartbeats 6500000 in
set_option maxRecDepth 5000 in
/-- The normalized profiles give every comparison in clause (iii),
with the original and clipped physical operators from clause (ii). -/
theorem retained_domain_difference_estimates
    {δ Bsf Cn : ℝ} (hδ : 0 < δ) (hB : 0 ≤ Bsf) (hCn : 0 ≤ Cn)
    (hSep : S.toContSeq.r1 (1 / 4) (δ / 2 ^ (14 : ℕ)) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (hRatio : 16 / δ * Real.log S.L ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (hGlobal : RetainedDomainDifferenceGlobalBounds G U (F : Op) δ Bsf Cn)
    (hId : RetainedDomainDifferenceIdentity hG C (F : Op) (Fq : Op) Z q.1 c)
    (hUN : ∀ μ x (X : Mat), ‖Ad (U μ x) X‖ ≤ 2 * ‖X‖ ∧ ‖Ad (U μ x)⁻¹ X‖ ≤ 2 * ‖X‖)
    (hWS : ∀ y ∈ detB S.toDomSeq, ∀ x ∈ Blk S.toDomSeq (S.toDomSeq.sc y) y, ∀ X : Mat,
      ‖Ad (Wf S U y x) X‖ ≤ 2 * ‖X‖ ∧ ‖Ad (Wf S U y x)⁻¹ X‖ ≤ 2 * ‖X‖)
    (hWT : ∀ y ∈ detB (Tq).toDomSeq, ∀ x ∈ Blk (Tq).toDomSeq ((Tq).toDomSeq.sc y) y, ∀ X : Mat,
      ‖Ad (Wf Tq U y x) X‖ ≤ 2 * ‖X‖ ∧ ‖Ad (Wf Tq U y x)⁻¹ X‖ ≤ 2 * ‖X‖)
    (hU : ∀ μ x, U μ x ∈ G.complexified)
    (hGS : ∀ y ∈ detB S.toDomSeq, ∀ x ∈ Blk S.toDomSeq (S.toDomSeq.sc y) y,
      Wf S U y x ∈ G.complexified)
    (hGT : ∀ y ∈ detB (Tq).toDomSeq, ∀ x ∈ Blk (Tq).toDomSeq ((Tq).toDomSeq.sc y) y,
      Wf Tq U y x ∈ G.complexified)
    (hLocal : ∀ (p : Bp S), p.1 ∈ tcube S q.1 c 1 → ∀ g : Form,
      (∀ z, g z ∈ G.lieC) → (∀ z ∉ blk[p], g z = 0) →
      RetainedDomainDifferenceLocalProfiles hG hM hR hme heM hD U q hq
        δ Bsf (projectionSummationConstant S δ) p g) :
    RetainedDomainDifferenceEstimates G U (F : Op) (Fq : Op) q.1 c δ
      (retainedDomainDifferenceCoefficient S.L δ (projectionSummationConstant S δ) Bsf Cn) := by
  let Fr : Op := F
  let Fl : Op := Fq
  let defect : Op := Z
  refine estimates_from_blocks U Fr Fl hδ.le hB hCn ?_
  intro y p hy hp g hg hgs
  let cSum := projectionSummationConstant S δ
  let aj := sp S.L S.k q.1
  let Kc := 32 * (S.L : ℝ)^3 * Real.exp (3 * δ) * cSum * (96 * Bsf) * Bsf
  let w₂ := Real.exp (-(δ / 4 * gap)) * Real.exp (-(δ / 8 * dB S y p)) * ‖g‖
  let Bsrc := (S.L : ℝ) * spacing[p]⁻¹ * Bsf * ‖g‖
  let Bsq := cSum * (S.L : ℝ)^4 * Bsf^2 * aj^2 * ‖g‖
  have hSum₀ : 0 ≤ cSum := by dsimp only [cSum, projectionSummationConstant]; positivity
  have hδ₀ := hδ.le
  have hQuarter := retained_domain_difference_summation hδ hSep (by linarith only [hδ] : δ/128 ≤ δ/4)
  have hEighth := retained_domain_difference_summation hδ hSep (by linarith only [hδ] : δ/128 ≤ δ/8)
  have hps : S.toDomSeq.sc p.1 ≤ q.1 + 1 := by
    apply sc_le_of_near hM hR hqt
    change dist (S.ef p.1) c ≤ (((1 : ℕ) : ℝ) + 1) * sM S q.1 at hp
    rw [Nat.cast_one] at hp
    linarith only [hp, sM_pos (S := S) q.1]
  have hpC : dist (S.ef p.1) c ≤ 2 * sM S q.1 := by
    change dist (S.ef p.1) c ≤ (((1 : ℕ) : ℝ) + 1) * sM S q.1 at hp
    rw [Nat.cast_one] at hp
    linarith only [hp]
  have hSrc : ∀ z ∉ Q, g z = 0 := fun z hz => hgs z fun hzB =>
    hz (blk_near_cubeD hM hR hqt hme heM hpC hzB)
  have hSrcDiff (b : Bool) (μ : Fin 4) : ∀ z ∉ Q, physicalScalarDifference S U b μ g z = 0 := by
    intro z hz
    have h := Dd_zero_out hM hR hqt hme heM U g hpC hgs b μ z hz
    change ((SequenceAverages.a0 S : ℂ)⁻¹) • Dd b U μ g z = 0
    rw [h, smul_zero]
  have hFlProj (f : Form) : piF0 hG C (Fl f) = Fl f :=
    (Gp_supp Tq hG U 1 C _ _ f).1
  have hFlG (f : Form) (z : Fine) : Fl f z ∈ G.lieC :=
    congrFun (hFlProj f) z ▸ piF0_value_mem hG C (Fl f) z
  have hFlC (f : Form) (z : Fine) (hz : z ∉ C) : Fl f z = 0 :=
    congrFun (hFlProj f) z ▸ piF0_value_zero hG (Fl f) hz
  have hZLie (v : Form) (z : Fine) : defect v z ∈ G.lieC := by
    let ps : Op := DeltaP S (fun _ => True) logM U 1
    let pt : Op := DeltaP Tq (fun _ => True) logM U 1
    change piF0 hG D (ps v) z - piF0 hG C (pt v) z ∈ G.lieC
    exact (G.lieCSubmodule hG).sub_mem (piF0_value_mem hG D _ z) (piF0_value_mem hG C _ z)
  have hDiffLie (z : Fine) : (Fr g - Fl g) z ∈ G.lieC := by
    have hFg := congrFun (Gp_supp S hG U 1 D (fun _ => True) logM g).1 z
    have hFgL : Fr g z ∈ G.lieC := hFg ▸ piF0_value_mem hG D (Fr g) z
    exact (G.lieCSubmodule hG).sub_mem hFgL (hFlG g z)
  have hZero (f : Form) : ∀ z ∈ tcube S q.1 c 2, defect (Fl f) z = 0 :=
    hId.2 (Fl f)
  have hDef (r : ℝ) (hr : 0 ≤ r) (m : ℝ) (hm : 0 ≤ m) (f : Form)
      (hf : ∀ z, ‖Fl f z‖ ≤ localSpacing[z]^2 *
        (m * Real.exp (-(r * S.dF (bc (Tq).toDomSeq z) p.1)))) :
      ∀ z, ‖defect (Fl f) z‖ ≤
        32 * Real.exp (4 * r) * m * Real.exp (-(r * S.dF (bc S.toDomSeq z) p.1)) :=
    retained_domain_difference_defect_profile hG hM hR hme heM hD U q hq
      hUN hWS hWT hU hGS hGT p.1 hr hm (Fl f) (hFlG f) (hFlC f) hf
  obtain ⟨hLocalVal, hLocalSrc, hLocalSq⟩ := hLocal p hp g hg hgs
  have hVal := retained_domain_difference_value_output_exact Fr Fl defect p hp hps hδ₀ hB hCn
    hGlobal hQuarter g (retained_domain_difference_resolvent hG hM hR hme heM hD U q hq hId g hSrc)
    (hZero g) (hZLie (Fl g)) (hDef δ hδ₀ _ (by positivity) g hLocalVal)
  have hRatio' : Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ) ≤ δ / 16 := by
    have h₁ := (mul_le_mul_of_nonneg_left hRatio hδ.le)
    rw [show δ * (16 / δ * Real.log S.L) = 16 * Real.log S.L by field_simp [hδ.ne']] at h₁
    apply (div_le_iff₀ S.RMS_pos).mpr
    linarith only [h₁]
  have hyc : dist (S.ef y.1) c ≤ 10 * sM S q.1 := by
    change dist (S.ef y.1) c ≤ (((3 : ℕ) : ℝ) + 1) * sM S q.1 at hy
    rw [Nat.cast_ofNat] at hy
    linarith only [hy, sM_pos (S := S) q.1]
  have hpc : dist (S.ef p.1) c ≤ 10 * sM S q.1 := by
    linarith only [hpC, sM_pos (S := S) q.1]
  have hyHi := sc_le_of_near hM hR hqt hyc
  have hyLo := sc_ge_of_near hM hR hqt hyc
  have hpLo := sc_ge_of_near hM hR hqt hpc
  have hL : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have hP : 0 < spacing[p] := mul_pos (a0_pos S) (aB_pos S p)
  have hScale : spacing[y] ≤ (S.L : ℝ)^2 * spacing[p] := by
    unfold aB
    have he : S.toDomSeq.sc y.1 ≤ 2 + S.toDomSeq.sc p.1 := by omega
    calc
      _ ≤ SequenceAverages.a0 S * (S.L : ℝ)^(2 + S.toDomSeq.sc p.1) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL he) (a0_pos S).le
      _ = _ := by rw [pow_add]; ring
  have hScaleJ : aj ≤ S.L * spacing[y] := by
    unfold aj sp aB
    calc
      _ ≤ (S.L : ℝ)^(S.toDomSeq.sc y.1 + 1) * SequenceAverages.a0 S :=
        mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hL hyLo) (a0_pos S).le
      _ = _ := by rw [pow_succ]; ring
  have hRate : 4 * (δ / 2) = 2 * δ := by ring
  have hSrcBound (b : Bool) (μ : Fin 4) :
      let f := physicalScalarDifference S U b μ g
      nrmB S (Fr f - Fl f) y ≤ Kc * spacing[y] * w₂ := by
    intro f
    have hBsrc : 0 ≤ Bsrc := by dsimp only [Bsrc]; positivity
    have hsrc := hDef (δ / 2) (by positivity) Bsrc hBsrc f (hLocalSrc b μ)
    simp only [hRate] at hsrc
    exact retained_domain_difference_source_exact Fr Fl defect p hp hps hδ₀ hB
      hGlobal hEighth g b μ
      (retained_domain_difference_resolvent hG hM hR hme heM hD U q hq hId _ (hSrcDiff b μ))
      (hZero _) (hZLie (Fl (physicalScalarDifference S U b μ g)))
      hsrc y hScale
  have hFlQ (z : Fine) (hz : z ∉ Q) : Fl g z = 0 := by
    refine hFlC g z fun hc' => hz ?_
    have hC : C = D ∩ Q := by simp only [scalarCubeDir, dite_eq_left hq, cubeD]
    exact (hC ▸ hc').2
  have hBsq : 0 ≤ Bsq := by dsimp only [Bsq]; positivity
  have hSqDef := hDef (δ / 2) (by positivity) Bsq hBsq (Fl g) hLocalSq
  simp only [hRate] at hSqDef
  have hSq := retained_domain_difference_square_exact Fr Fl defect p hp hps hδ₀ hB
    hGlobal hRatio' hEighth g
    (retained_domain_difference_resolvent hG hM hR hme heM hD U q hq hId _ hFlQ)
    (hZero _) (hZLie (Fl (Fl g))) hDiffLie (fun z => (hVal z).1)
    hSqDef y (Lattices.sp_pos S.Lpos _).le hScaleJ
  exact ⟨(hVal y).1, (hVal y).2, hSrcBound, hSq⟩

end

end CoreLean.WalkLocal
