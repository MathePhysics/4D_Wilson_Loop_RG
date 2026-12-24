module

public import CoreLean.RetainedDomainDifferenceLocal

@[expose] public section

/-! Assembly of the three domain-difference clauses at the retained operators. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom WalkBridge SmallFieldBlocks SFBounds SFBox
  SequenceOperators CompressedInverse
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {S : SeqDom} {G : GaugeGroup N} (hG : G.LieInput)
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "logM" => fun W : Matˣ => LogM (W : Mat)

set_option maxHeartbeats 2200000 in
/-- A cube small-field witness provides the local inverse and both
local block bounds, with its own rate and coefficient. -/
theorem retained_domain_difference_local_data
    (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R)
    {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)
    {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD)
    (U : Config N (SequenceAverages.N0 S))
    (q : (toScales S hM hR).Idx) (hq : (toDomainsDirichlet S hM hR hD).InD q)
    {δ Bsf β ε Bβ B'₀ B'β : ℝ}
    (B : Form1 N (SequenceAverages.N0 S)) (u : Site (SequenceAverages.N0 S) → Matˣ) :
    let hqt := inD_of_inDdir S hM hR hD hq
    let T := cubeT hM hR hqt hme heM
    let Ω := cubeSmallFieldDomain hM hR hme heM (r := 0) hqt ΩD
    let E := T.ef ⁻¹' Ω
    let V₀ : Config N (SequenceAverages.N0 T) := RelativeAverage.oneC.gauge u
    let X := AdF1 u B
    let V := AverageHolo.moveC V₀ (truncD T E X)
    let Q := tcube S q.1 (cubeC hM hR (q := q)) 5
    (∀ i x, x ∈ Q → x + unit _ i ∈ Q → U i x = (cfgX B).gauge u i x) →
    RetainedPropagatorConclusion (S := T) hG Ω V₀ X δ β ε Bsf Bβ B'₀ B'β →
    CubeSmallFieldOperatorAgreement (S := T) hG E U V →
    let C := scalarCubeDir (S := S) hM hR hme heM hD q
    IsUnit (ckern (piF0 hG C) (DeltaP T (fun _ => True) logM U 1)) ∧
      RetainedDomainDifferenceLocalBounds (S := T) G U (Gp T hG (fun _ => True) logM U 1 C) δ Bsf := by
  intro hqt T Ω E V₀ X V Q hGauge hSmall hOps C
  have hC : C = E := by
    simp only [C, scalarCubeDir, dite_eq_left hq, E, Ω, cubeSmallFieldDomain]
    rfl
  have hN := cube_small_field_clipped_near hM hR hme heM (r := 0) hqt ΩD
  have hAgree (i : Fin 4) (x : Site (SequenceAverages.N0 T)) (hx : x ∈ nearD T E) :
      U i x = V i x := by
    have hx₀ := hN x hx x (by have := dinf_self'' T x; omega)
    have hx₁ := hN x hx (x + unit _ i) ((dinf_add_unit x i).trans (by decide))
    have hMove := truncated_moveC_gauge T E RelativeAverage.oneC B u
    have hCfg : (AverageHolo.moveC RelativeAverage.oneC (truncD T E B)).gauge u i x =
        (cfgX B).gauge u i x := by
      have hTr : truncD T E B i x = B i x := truncD_of_mem hx
      simp only [Config.gauge, AverageHolo.moveC, RelativeAverage.oneC, cfgX, hTr, mul_one]
      rfl
    exact (hGauge i x hx₀ hx₁).trans
      (hCfg.symm.trans (congrFun (congrFun hMove i) x))
  have hUnit := hSmall.invertible.1
  change IsUnit (ckern (piF0 hG E) (DeltaP T (fun _ => True) logM V 1)) at hUnit
  have hKernel :
      ckern (piF0 hG E) (DeltaP T (fun _ => True) logM U 1) =
        ckern (piF0 hG E) (DeltaP T (fun _ => True) logM V 1) := by
    unfold ckern
    rw [hOps.scalarPrecision]
  have hBound := retained_domain_difference_local_bounds (S := T) hG U V₀ V
    hSmall.bounds.scalar hAgree hOps.scalar
  exact ⟨hC.symm ▸ (hKernel.symm ▸ hUnit), hC.symm ▸ hBound⟩

set_option maxHeartbeats 2100000 in
/-- The domain-difference lemma at the shared retained walk and local
small-field estimates and the manuscript's two separation bounds. -/
theorem retained_domain_difference
    (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R)
    {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM) (hM₃ : 3 ≤ S.mM)
    {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD)
    (U : Config N (SequenceAverages.N0 S))
    {δ Bsf Cn Cw : ℝ} (hδ : 0 < δ) (hB : 0 ≤ Bsf) (hCn : 0 ≤ Cn) (hCw : 0 ≤ Cw)
    (hSep : S.toContSeq.r1 (1 / 4) (δ / 2 ^ (14 : ℕ)) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (hRatio : 16 / δ * Real.log S.L ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (hSepLocal : S.toContSeq.r1 (1 / 4) (δ / 4) ≤ ((S.L ^ e : ℕ) : ℝ))
    (hSeries : RetainedWalkSeriesClaims S.L S hG hM hR hme heM hD U δ Bsf Cw)
    (hPoint : ScalarWalkPlainPointwiseClaims hM hR hme heM hD U Cw Bsf (24 * Cn * Bsf) (δ / 2))
    (hU : ∀ μ x, U μ x ∈ G.complexified)
    (hUN : ∀ μ x (X : Mat), ‖Ad (U μ x) X‖ ≤ 2 * ‖X‖ ∧ ‖Ad (U μ x)⁻¹ X‖ ≤ 2 * ‖X‖)
    (hWS : ∀ y ∈ detB S.toDomSeq, ∀ x ∈ Blk S.toDomSeq (S.toDomSeq.sc y) y,
      Wf S U y x ∈ G.complexified ∧
      ∀ X : Mat, ‖Ad (Wf S U y x) X‖ ≤ 2 * ‖X‖ ∧ ‖Ad (Wf S U y x)⁻¹ X‖ ≤ 2 * ‖X‖)
    (hLocal : ∀ (q : (toScales S hM hR).Idx) (hq : (toDomainsDirichlet S hM hR hD).InD q),
      let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
      let C := scalarCubeDir (S := S) hM hR hme heM hD q
      let Fq := Gp T hG (fun _ => True) logM U 1 C
      IsUnit (ckern (piF0 hG C) (DeltaP T (fun _ => True) logM U 1)) ∧
      RetainedDomainDifferenceLocalBounds (S := T) G U Fq δ Bsf ∧
      ∀ y ∈ detB T.toDomSeq, ∀ x ∈ Blk T.toDomSeq (T.toDomSeq.sc y) y,
        Wf T U y x ∈ G.complexified ∧
        ∀ X : Mat, ‖Ad (Wf T U y x) X‖ ≤ 2 * ‖X‖ ∧ ‖Ad (Wf T U y x)⁻¹ X‖ ≤ 2 * ‖X‖) :
    RetainedDomainDifferenceClaims hG hM hR hme heM hD U δ Bsf Cn := by
  have hGlobal := retained_domain_difference_global_bounds hG U hM hR hme heM hM₃ hD
    hB hCn hCw hSeries hPoint hU (fun y hy x hx => (hWS y hy x hx).1)
  refine ⟨hGlobal, ?_⟩
  intro q hq
  let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
  obtain ⟨hLocalInv, hLocalBounds, hWT⟩ := hLocal q hq
  have hLocalSep : T.toContSeq.r1 (1 / 4) (δ / 4) ≤ ((T.R * T.L ^ T.mM : ℕ) : ℝ) := by
    change S.toContSeq.r1 (1 / 4) (δ / 4) ≤ ((S.L ^ (e - m') * S.L ^ m' : ℕ) : ℝ)
    rwa [← pow_add, Nat.sub_add_cancel (by omega : m' ≤ e)]
  have hId := retained_domain_difference_identity hG hM hR hme heM hD U q hq
    hSeries.units.1 hLocalInv
  refine ⟨hId, retained_domain_difference_estimates hG hM hR hme heM hD U q hq hδ hB hCn
    hSep hRatio hGlobal hId hUN (fun y hy x hx => (hWS y hy x hx).2)
    (fun y hy x hx => (hWT y hy x hx).2) hU (fun y hy x hx => (hWS y hy x hx).1)
    (fun y hy x hx => (hWT y hy x hx).1) ?_⟩
  exact retained_domain_difference_local_profiles hG hM hR hme heM hD U q hq
    hδ hB hLocalSep hLocalBounds

end

end CoreLean.WalkLocal
