module

public import CoreLean.RetainedProjectionDifferenceExterior
public import CoreLean.RetainedProjectionDifferenceBlocks

@[expose] public section

/-! The local scalar factors in the projection comparison. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom WalkBridge SmallFieldBlocks SFBounds SequenceOperators RelativeAverage
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {S : SeqDom} {G : GaugeGroup N} (hG : G.LieInput)
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Form" => Fine → Mat
local notation "Op" => Module.End ℂ Form
local notation "logM" => fun W : Matˣ => LogM (W : Mat)
local notation "spacing[" y "]" => (SequenceAverages.a0 S * aB S y)

omit [NeZero N] in
/-- The covariant differences of an output supported in the retained
domain only need agreement of the fields in its one-step neighbourhood. -/
theorem retained_projection_difference_agree_output
    (D : Set Fine) (U V : Config N (SequenceAverages.N0 S))
    (hAgree : ∀ μ z, z ∈ nearD S D → U μ z = V μ z)
    (f : Form) (hf : ∀ z ∉ D, f z = 0) (b : Bool) (μ : Fin 4) :
    physicalScalarDifference S U b μ f = physicalScalarDifference S V b μ f := by
  funext z
  rw [physicalScalarDifference_apply, physicalScalarDifference_apply]
  cases b
  · simp only [Bool.false_eq_true, ite_false]
    by_cases hz : z - unit _ μ ∈ D
    · simp [Dbw, Config.val, hAgree μ _ (mem_nearD_of_mem hz)]
    · simp [Dbw, hf _ hz, Ad]
  · simp only [ite_true]
    by_cases hz : z + unit _ μ ∈ D
    · have hNear : z ∈ nearD S D := ⟨z + unit _ μ, hz,
        by rw [Blocks.dinf_comm]; exact SFBounds.dinf_add_unit' S z μ⟩
      simp only [Dfw, hAgree μ z hNear]
    · simp [Dfw, hf _ hz, Ad]

/-- The three scalar factors at rate δ come from the small-field
completion and pass to the original field on the clipped domain. -/
theorem retained_projection_local_scalar_factors
    {ΩD : Set (Tor (ellT S.L S.mT))} (U U₀ V : Config N (SequenceAverages.N0 S))
    {δ β ε Bsf Bβ B'₀ B'β : ℝ} (hB : 0 ≤ Bsf)
    (hConc : ScalarPhysicalPropagatorClaims hG ΩD U₀ V δ β ε Bsf Bβ B'₀ B'β)
    (hAgree : ∀ μ z, z ∈ nearD S (S.ef ⁻¹' ΩD) → U μ z = V μ z)
    (hEq : Gp S hG (fun _ => True) logM U 1 (S.ef ⁻¹' ΩD) =
      Gp S hG (fun _ => True) logM V 1 (S.ef ⁻¹' ΩD)) :
    RetainedProjectionScalarFactors G U (Gp S hG (fun _ => True) logM U 1 (S.ef ⁻¹' ΩD)) Bsf δ := by
  let D := S.ef ⁻¹' ΩD
  let F : Op := Gp S hG (fun _ => True) logM U 1 D
  have hLoc := retained_domain_difference_local_bounds hG U U₀ V hConc hAgree hEq
  have hSpacing (y : Bp S) : 0 ≤ spacing[y] :=
    (mul_pos (SequenceAverages.a0_pos S) (aB_pos S y)).le
  have hRate : 2 * δ / 2 = δ := by ring
  have hValue : RetainedProjectionSourceBound G F Bsf δ 2 := by
    intro f hf y
    have h := retained_domain_difference_sum_kernel F (2 * δ) (fun z => Bsf * spacing[z]^2)
      (fun z => mul_nonneg hB (sq_nonneg _)) ?_ f hf y
    · simpa only [hRate, zpow_ofNat] using h
    · intro z p g hg hs m hm hmg x hx
      rw [hRate]
      simpa only [F, D, mul_assoc, mul_left_comm, mul_comm] using
        (hLoc z p g hg hs m hm hmg x hx).1
  rintro (_ | ⟨b, μ⟩)
  · simpa only [projectionDifference, projectionSpacingPower, Nat.cast_ofNat, one_mul, mul_one]
      using And.intro hValue hValue
  · constructor
    · intro f hf y
      let A := physicalScalarDifference S U b μ * F
      have h := retained_domain_difference_sum_kernel A (2 * δ) (fun z => Bsf * spacing[z])
        (fun z => mul_nonneg hB (hSpacing z)) ?_ f hf y
      · simpa only [hRate, projectionDifference, projectionSpacingPower, Nat.cast_one, zpow_one] using h
      · intro z p g hg hs m hm hmg x hx
        have hSupp (v : Fine) (hv : v ∉ D) : F g v = 0 := by
          have h := congrFun (Gp_supp S hG U 1 D (fun _ => True) logM g).1 v
          change D.indicator (fun t => piProj hG (F g t)) v = F g v at h
          rwa [Set.indicator_of_notMem hv, eq_comm] at h
        have hDiff := retained_projection_difference_agree_output D U V hAgree (F g) hSupp b μ
        change ‖physicalScalarDifference S U b μ (F g) x‖ ≤ _
        rw [hRate, hDiff, show F = Gp S hG (fun _ => True) logM V 1 D from hEq]
        simpa only [D, mul_assoc, mul_left_comm, mul_comm] using
          ((hConc.pointwise z p x hx g m hm hg hs hmg).2.1 b μ)
    · intro f hf y
      let A := F * physicalScalarDifference S U b μ
      have h := retained_domain_difference_sum_kernel A (2 * δ) (fun z => Bsf * spacing[z])
        (fun z => mul_nonneg hB (hSpacing z)) ?_ f hf y
      · simpa only [hRate, projectionDifference, projectionSpacingPower, Nat.cast_one, zpow_one] using h
      · intro z p g hg hs m hm hmg x hx
        rw [hRate]
        simpa only [A, F, D, mul_apply_eq_comp, mul_assoc, mul_left_comm, mul_comm] using
          ((hLoc z p g hg hs m hm hmg x hx).2 b μ)

omit [NeZero N] in
/-- On inner determining blocks the local norm and spacing agree
with the given ones, and the local distance dominates the given distance. -/
theorem retained_projection_local_single
    (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R)
    {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)
    {q : (toScales S hM hR).Idx} (hq : (toDomains S hM hR).InD q)
    (A : Op) {B ρ : ℝ} {k : ℤ} (hB : 0 ≤ B) (hρ : 0 ≤ ρ)
    (hA : let T := cubeT hM hR hq hme heM
      RetainedProjectionSourceBound (S := T) G A B ρ k)
    (y p : Bp S) (hy : y ∈ inF hM hR (q := q)) (hp : p ∈ inF hM hR (q := q))
    (g : Form) (hg : ∀ z, g z ∈ G.lieC)
    (hs : ∀ z ∉ Blk S.toDomSeq (S.toDomSeq.sc p.1) p.1, g z = 0) :
    nrmB S (A g) y ≤ B * spacing[y]^k * Real.exp (-(ρ * dB S y p)) * ‖g‖ := by
  classical
  let T := cubeT hM hR hq hme heM
  have hNear (v : Bp S) (hv : v ∈ inF hM hR (q := q)) :
      dist (S.ef v.1) (cubeC hM hR (q := q)) ≤ 3 * sM S q.1 := by
    have h := inF_near hM hR hq v hv
    linarith only [h, sM_pos (S := S) q.1]
  have hyT := (detB_near_iff hM hR hq hme heM (hNear y hy)).mpr y.2
  have hpT := (detB_near_iff hM hR hq hme heM (hNear p hp)).mpr p.2
  let yT : Bp T := ⟨y.1, hyT⟩
  let pT : Bp T := ⟨p.1, hpT⟩
  have hsT : ∀ z ∉ Blk T.toDomSeq (T.toDomSeq.sc pT.1) pT.1, g z = 0 := by
    intro z hz
    apply hs z
    change z ∉ Blk S.toDomSeq (T.toDomSeq.sc p.1) p.1 at hz
    rwa [sc_near_eq hM hR hq hme heM (hNear p hp)] at hz
  have ha : SequenceAverages.a0 T * aB T yT = spacing[y] := by
    change SequenceAverages.a0 S * (S.L : ℝ)^T.toDomSeq.sc y.1 =
      SequenceAverages.a0 S * (S.L : ℝ)^S.toDomSeq.sc y.1
    rw [sc_near_eq hM hR hq hme heM (hNear y hy)]
  have hd : dB S y p ≤ dB T yT pT := dF_cube_ge hM hR hme heM hq (r := 0) (by norm_num) _ _
  rw [← nrmB_local_eq hM hR hq hme heM (hNear y hy) y.2 hyT]
  have hPos : 0 ≤ B * spacing[y]^k := mul_nonneg hB
    (zpow_pos (mul_pos (SequenceAverages.a0_pos S) (aB_pos S y)) _).le
  refine nrmB_le_of (by positivity) fun x hx => ?_
  have h := RetainedProjectionSourceBound.single_block (S := T) hB hA yT pT x hx g hg hsT
  rw [ha] at h
  exact h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left hd hρ))) hPos) (norm_nonneg _))

end

end CoreLean.WalkLocal
