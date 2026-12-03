import CoreLean.WalkDirichletScalarSourceDiff
import CoreLean.WalkProjIIIT5

/-! Localized scalar derivative bounds for the projection comparison. -/

namespace CoreLean
namespace WalkLocal

open Lattices WalkBridge PartitionUnity SmallFieldBlocks SmallFieldDecay SFBounds SFBox
  CompressedInverse SequenceOperators BlockCalc
open scoped Matrix.Norms.L2Operator

variable {S : SeqDom} (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R)
variable {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)
variable {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD)
variable {N : ℕ} [NeZero N] {G : GaugeGroup N} (hG : G.LieInput)
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Form" => Fine → Mat
local notation "Op" => Module.End ℂ Form

open scoped Classical in
set_option maxHeartbeats 3800000 in
-- The projection of the source to the local domain uses agreement of the inner blocks.
/-- The forward scalar Green difference on an inner source block has
one output spacing and an exponential gain in the large-block size. -/
theorem block_green_clip_Dfw_inner_values (U : Config N (SequenceAverages.N0 S))
    (hM3 : 3 ≤ S.mM) {α C1 C2 : ℝ} (hC10 : 0 ≤ C1)
    (hC1 : ∀ x y, |prof x - prof y| ≤ C1 * |x - y|) (hC20 : 0 ≤ C2)
    (hC2 : ∀ x a b, |prof (x + a + b) - prof (x + a) - prof (x + b) + prof x| ≤
      C2 * (|a| * |b|))
    (hsum : (S.toContSeq).r1 (7 / 16) (dsf0 S) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (hframe : ∀ q (hq : (toDomainsDirichlet S hM hR hD).InD q),
      let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
      let D := scalarCubeDir (S := S) hM hR hme heM hD q
      ∃ F : ClippedScalarFrame T D U α (dsf0 S), ∀ μ z, z ∈ nearD T D →
        U μ z = (cfgX (truncD T D F.field)).gauge F.gauge μ z)
    (hK : ∀ q, (toDomainsDirichlet S hM hR hD).InD q →
      IsUnit (ckern (piD (scalarCubeDir hM hR hme heM hD q))
        (scalarCubeOp hM hR hme heM hD U q)))
    (hsmall : 48 * (Cw S N (dsf0 S) α C1 C2 / (S.L : ℝ) ^ S.mM) *
      (S.toContSeq).c1 (7 / 16) (dsf0 S) < 1)
    (hgroup : ∀ μ x, U μ x ∈ G.complexified)
    (hcomm : ∀ f, SequenceOperators.piF0 hG Set.univ (DeltaS S.toDomSeq U (Wf S U) f) =
      DeltaS S.toDomSeq U (Wf S U) (SequenceOperators.piF0 hG Set.univ f))
    (q : (WalkBridge.toScales S hM hR).Idx) (hq : (toDomainsDirichlet S hM hR hD).InD q)
    (hU : ∀ μ x (Z : Mat), ‖Ad (U μ x) Z‖ ≤ 2 * ‖Z‖ ∧ ‖Ad (U μ x)⁻¹ Z‖ ≤ 2 * ‖Z‖)
    (hWS : ∀ y ∈ detB S.toDomSeq, ∀ x ∈ Blk S.toDomSeq (S.toDomSeq.sc y) y, ∀ Z : Mat,
      ‖Ad (Wf S U y x) Z‖ ≤ 2 * ‖Z‖ ∧ ‖Ad (Wf S U y x)⁻¹ Z‖ ≤ 2 * ‖Z‖)
    (hWT : let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
      ∀ y ∈ detB T.toDomSeq, ∀ x ∈ Blk T.toDomSeq (T.toDomSeq.sc y) y, ∀ Z : Mat,
        ‖Ad (Wf T U y x) Z‖ ≤ 2 * ‖Z‖ ∧ ‖Ad (Wf T U y x)⁻¹ Z‖ ≤ 2 * ‖Z‖)
    (hcommT : let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
      ∀ f, piF0 hG Set.univ (DeltaS T.toDomSeq U (Wf T U) f) =
        DeltaS T.toDomSeq U (Wf T U) (piF0 hG Set.univ f))
    (y₀ : Bp S) (hy : y₀ ∈ inF hM hR (q := q))
    (f : Form) {m : ℝ} (hm : 0 ≤ m) (hf : ∀ z, ‖f z‖ ≤ m)
    (hsupp : ∀ z, z ∉ Blk S.toDomSeq (S.toDomSeq.sc y₀.1) y₀.1 → f z = 0)
    (κ : Fin 4) (y : Bp S) :
    let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
    let C := scalarCubeDir (S := S) hM hR hme heM hD q
    let F := Gp S hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 (S.ef ⁻¹' ΩD)
    let Fl : Op := Gp T hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 C
    let c := (S.toContSeq).c1 (7 / 16) (dsf0 S)
    let r := 48 * max 0 (Cw S N (dsf0 S) α C1 C2 / (S.L : ℝ) ^ S.mM) * c
    let Bl := SequenceAverages.a0 T ^ 2 * Real.sqrt N * max 0 (scalarValueCoeff T N (dsf0 S))
    let A := SequenceAverages.a0 S ^ 2 * Real.sqrt N *
      (48 * scalarFirstGradientCoeff S N α (dsf0 S) C1 * c / (1 - r))
    let d := (SequenceAverages.a0 S ^ 2)⁻¹ * Real.sqrt N * 32 * Real.exp (6 * (7 / 16 * dsf0 S))
    let E := Real.exp (-(7 / 32 * dsf0 S * ((S.L : ℝ) ^ S.mM / (S.L : ℝ) ^ 3 - 2)))
    nrmB S ((DfwL S U κ * (F - Fl) : Op) f) y ≤
      (A * d * Bl * Real.sqrt N * E) * aB S y ^ (1 : ℤ) *
        Real.exp (-(7 / 32 * dsf0 S * dB S y y₀)) * m := by
  classical
  dsimp only
  let hqt := inD_of_inDdir S hM hR hD hq
  let T := cubeT hM hR hqt hme heM
  let C := scalarCubeDir (S := S) hM hR hme heM hD q
  let D := S.ef ⁻¹' ΩD
  let F : Op := Gp S hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 D
  let Fl : Op := Gp T hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 C
  let Q : Op := piF0 hG C
  let c := (S.toContSeq).c1 (7 / 16) (dsf0 S)
  let k := Cw S N (dsf0 S) α C1 C2 / (S.L : ℝ) ^ S.mM
  let r := 48 * max 0 k * c
  let Bl := SequenceAverages.a0 T ^ 2 * Real.sqrt N * max 0 (scalarValueCoeff T N (dsf0 S))
  let A := SequenceAverages.a0 S ^ 2 * Real.sqrt N *
    (48 * scalarFirstGradientCoeff S N α (dsf0 S) C1 * c / (1 - r))
  let d := (SequenceAverages.a0 S ^ 2)⁻¹ * Real.sqrt N * 32 * Real.exp (6 * (7 / 16 * dsf0 S))
  let σ := 7 / 32 * dsf0 S
  let E := Real.exp (-(σ * ((S.L : ℝ) ^ S.mM / (S.L : ℝ) ^ 3 - 2)))
  let m' := Real.sqrt N * m
  have hm' : 0 ≤ m' := by dsimp only [m']; positivity
  have hynear := inF_near hM hR hqt y₀ hy
  have hyT : y₀.1 ∈ detB T.toDomSeq := by
    apply (detB_near_iff hM hR hqt hme heM _).mpr y₀.2
    linarith [sM_pos (S := S) q.1]
  have hbc (z : Fine) (hz : bc S.toDomSeq z = y₀.1) : bc T.toDomSeq z = y₀.1 := by
    have hi : blkI S (inF hM hR (q := q)) z ≠ 0 := by
      have hh : (⟨bc S.toDomSeq z, bc_mem_detB S z⟩ : Bp S) = y₀ := Subtype.ext hz
      simp [blkI, hh, hy]
    exact (bc_local_eq hM hR hqt hme heM
      (blkI_ne_near hM hR hqt (inF_near hM hR hqt) hi)).trans hz
  have hC : C = D ∩ cubeD (S := S) hM hR hqt hme heM := by
    simp only [C, scalarCubeDir, dite_eq_left hq, D, cubeD]
  have hcover (z : Fine) (hzD : z ∈ D) (hz : bc S.toDomSeq z = y₀.1) : z ∈ C := by
    have hyBD := BD_near hM hR hqt hme heM hynear hyT
    have hzB : z ∈ Blk T.toDomSeq (T.toDomSeq.sc y₀.1) y₀.1 :=
      hbc z hz ▸ mem_blk_bc T z
    rw [hC]
    exact ⟨hzD, (Finset.mem_filter.mp hyBD).2 z hzB⟩
  have hproj : piF0 hG D f = Q f := by
    funext z
    change D.indicator (fun v => piProj hG (f v)) z = C.indicator (fun v => piProj hG (f v)) z
    by_cases hzC : z ∈ C
    · have hzD : z ∈ D := (hC ▸ hzC).1
      rw [Set.indicator_of_mem hzD, Set.indicator_of_mem hzC]
    · rw [Set.indicator_of_notMem hzC]
      by_cases hzD : z ∈ D
      · have h0 : f z = 0 := hsupp z fun h => hzC (hcover z hzD (bc_of_mem_blk S.toDomSeq y₀.2 h))
        rw [Set.indicator_of_mem hzD, h0]
        simpa using proj_smul hG (0 : ℂ) (0 : Mat)
      · exact Set.indicator_of_notMem hzD _
  have hQf (z : Fine) : ‖Q f z‖ ≤ m' := by
    change ‖C.indicator (fun v => piProj hG (f v)) z‖ ≤ m'
    by_cases hz : z ∈ C
    · rw [Set.indicator_of_mem hz]
      exact (WalkGSeries.norm_piProj_le hG _).trans (mul_le_mul_of_nonneg_left (hf z) (Real.sqrt_nonneg _))
    · rwa [Set.indicator_of_notMem hz, norm_zero]
  have hsQ (z : Fine) (hz : bc T.toDomSeq z ≠ y₀.1) : Q f z = 0 := by
    have h0 : f z = 0 := hsupp z fun h => hz (hbc z (bc_of_mem_blk S.toDomSeq y₀.2 h))
    change C.indicator (fun v => piProj hG (f v)) z = 0
    by_cases hzC : z ∈ C
    · rw [Set.indicator_of_mem hzC, h0]
      simpa using proj_smul hG (0 : ℂ) (0 : Mat)
    · exact Set.indicator_of_notMem hzC _
  have hKT : IsUnit (ckern (piD C) (DeltaS T.toDomSeq U (Wf T U))) := by
    have hop : scalarCubeOp hM hR hme heM hD U q = (show Op from DeltaS T.toDomSeq U (Wf T U)) := by
      simp only [scalarCubeOp, dite_eq_left hq]
      rfl
    have hk := hK q hq
    rwa [hop] at hk
  obtain ⟨hKl, hv⟩ := clipped_green_values_at_given_distance hM hR hme heM hD hG U q hq
    (hframe q hq).choose hcommT hKT y₀.1 hyT (Q f) hm' hQf hsQ
  have hBl : 0 ≤ Bl := by dsimp only [Bl]; positivity
  have hF : F (Q f) = F f := hproj ▸ (Gp_supp S hG U 1 D _ _ f).2
  have hFl : Fl (Q f) = Fl f := (Gp_supp T hG U 1 C _ _ f).2
  have hc : 0 ≤ c := (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le).trans (hsum_inst S hsum y)
  have hr : r < 1 := by
    by_cases hk : 0 ≤ k
    · simpa only [r, max_eq_right hk] using hsmall
    · simp [r, max_eq_left (le_of_not_ge hk)]
  have hgrad := scalarFirstGradientCoeff_nonneg S N α (dsf0 S) C1
  change nrmB S ((DfwL S U κ * (F - Fl) : Op) f) y ≤
    (A * d * Bl * Real.sqrt N * E) * aB S y ^ (1 : ℤ) * Real.exp (-(σ * dB S y y₀)) * m
  refine nrmB_le_of (by dsimp only [A, d, E]; have := aB_pos S y; positivity) fun x hx => ?_
  have hh := block_green_clip_gradient_quantitative hM hR hme heM hD hG U hM3 hC10 hC1 hC20
    hC2 hsum hframe hK hsmall hgroup hcomm q hq hU hWS hWT hKl y₀.1 hynear (Q f)
    (piF0_idem hG C f) (mul_nonneg hBl hm') hv κ x
  change ‖Dfw 1 U κ (F (Q f)) x - Dfw 1 U κ (Fl (Q f)) x‖ ≤ _ at hh
  rw [hF, hFl] at hh
  change ‖DfwL S U κ (F f - Fl f) x‖ ≤ _
  rw [map_sub, Pi.sub_apply, DfwL_apply, DfwL_apply]
  refine hh.trans_eq ?_
  rw [bc_of_mem_blk S.toDomSeq y.2 hx, sc_of_mem_blk S y.2 hx]
  dsimp only [A, d, E, σ, r, k, c, m']
  simp only [aB, dB, zpow_one]
  ring

open scoped Classical in
set_option maxHeartbeats 5400000 in
-- The inner cutoff supplies blocks on which the scalar difference estimate applies.
/-- The first term of the differentiated retained projection comparison
has an order-minus-two block bound with the scalar difference gain. -/
theorem block_dirichlet_projection_first_term_bound (U : Config N (SequenceAverages.N0 S))
    (hM3 : 3 ≤ S.mM) {α C1 C2 : ℝ} (hC10 : 0 ≤ C1)
    (hC1 : ∀ x y, |prof x - prof y| ≤ C1 * |x - y|) (hC20 : 0 ≤ C2)
    (hC2 : ∀ x a b, |prof (x + a + b) - prof (x + a) - prof (x + b) + prof x| ≤
      C2 * (|a| * |b|))
    (hsum : (S.toContSeq).r1 (7 / 16) (dsf0 S) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (hframe : ∀ q (hq : (toDomainsDirichlet S hM hR hD).InD q),
      let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
      let D := scalarCubeDir (S := S) hM hR hme heM hD q
      ∃ F : ClippedScalarFrame T D U α (dsf0 S), ∀ μ z, z ∈ nearD T D →
        U μ z = (cfgX (truncD T D F.field)).gauge F.gauge μ z)
    (hK : ∀ q, (toDomainsDirichlet S hM hR hD).InD q →
      IsUnit (ckern (piD (scalarCubeDir hM hR hme heM hD q))
        (scalarCubeOp hM hR hme heM hD U q)))
    (hsmall : 48 * (Cw S N (dsf0 S) α C1 C2 / (S.L : ℝ) ^ S.mM) *
      (S.toContSeq).c1 (7 / 16) (dsf0 S) < 1)
    (hgroup : ∀ μ x, U μ x ∈ G.complexified)
    (hcomm : ∀ f, piF0 hG Set.univ (DeltaS S.toDomSeq U (Wf S U) f) =
      DeltaS S.toDomSeq U (Wf S U) (piF0 hG Set.univ f))
    (hU : ∀ μ x (Z : Mat), ‖Ad (U μ x) Z‖ ≤ 2 * ‖Z‖ ∧ ‖Ad (U μ x)⁻¹ Z‖ ≤ 2 * ‖Z‖)
    (hWS : ∀ y ∈ detB S.toDomSeq, ∀ x ∈ Blk S.toDomSeq (S.toDomSeq.sc y) y, ∀ Z : Mat,
      ‖Ad (Wf S U y x) Z‖ ≤ 2 * ‖Z‖ ∧ ‖Ad (Wf S U y x)⁻¹ Z‖ ≤ 2 * ‖Z‖)
    (hWT : ∀ q (hq : (toDomainsDirichlet S hM hR hD).InD q),
      let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
      ∀ y ∈ detB T.toDomSeq, ∀ x ∈ Blk T.toDomSeq (T.toDomSeq.sc y) y, ∀ Z : Mat,
        ‖Ad (Wf T U y x) Z‖ ≤ 2 * ‖Z‖ ∧ ‖Ad (Wf T U y x)⁻¹ Z‖ ≤ 2 * ‖Z‖)
    (hcommT : ∀ q (hq : (toDomainsDirichlet S hM hR hD).InD q),
      let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
      ∀ f, piF0 hG Set.univ (DeltaS T.toDomSeq U (Wf T U) f) =
        DeltaS T.toDomSeq U (Wf T U) (piF0 hG Set.univ f))
    (hεT : ∀ q (hq : (toDomainsDirichlet S hM hR hD).InD q),
      let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
      Real.log T.L / ((T.R * T.L ^ T.mM : ℕ) : ℝ) ≤ 7 / 16 * dsf0 S)
    (q : (WalkBridge.toScales S hM hR).Idx) (hq : (toDomainsDirichlet S hM hR hD).InD q)
    (Yin : Finset (Bp S)) (κ ν : Fin 4) {bC ρ cSigma : ℝ}
    (hbC : 0 ≤ bC) (hρ : 0 ≤ ρ) (hρd : ρ ≤ 7 / 64 * dsf0 S)
    (hC : BB (aB S) (dB S) (blockSiteInverse hG S (S.ef ⁻¹' ΩD) U)
      (nrmD S) (nrmD S) Finset.univ Finset.univ bC (-4) ρ)
    (hε : 32 * (Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ)) ≤ ρ)
    (hsumSigma : ∀ y : Bp S, ∑ z : Bp S, Real.exp (-(ρ / 8 * dB S y z)) ≤ cSigma) :
    let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
    let D := S.ef ⁻¹' ΩD
    let C := scalarCubeDir (S := S) hM hR hme heM hD q
    let F := Gp S hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 D
    let Fl : Op := Gp T hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 C
    let J : Op := hmulL (inC hM hR (q := q))
    let Cg := blockSiteInverse hG S D U
    let c := (S.toContSeq).c1 (7 / 16) (dsf0 S)
    let r := 48 * max 0 (Cw S N (dsf0 S) α C1 C2 / (S.L : ℝ) ^ S.mM) * c
    let Bl := SequenceAverages.a0 T ^ 2 * Real.sqrt N * max 0 (scalarValueCoeff T N (dsf0 S))
    let A := SequenceAverages.a0 S ^ 2 * Real.sqrt N *
      (48 * scalarFirstGradientCoeff S N α (dsf0 S) C1 * c / (1 - r))
    let d := (SequenceAverages.a0 S ^ 2)⁻¹ * Real.sqrt N * 32 * Real.exp (6 * (7 / 16 * dsf0 S))
    let E := Real.exp (-(7 / 32 * dsf0 S * ((S.L : ℝ) ^ S.mM / (S.L : ℝ) ^ 3 - 2)))
    let K1 := A * d * Bl * Real.sqrt N * E
    let bG := scalarSourceGradientCoeff S N α C1 C2
    let Term : Op := DfwL S U κ * (F - Fl) * Qsd S U * (J * Cg * J) * Qd S U * F * DbwL S U ν
    let I := inF hM hR (q := q)
    BB (aB S) (dB S) (fun f => hmul (blkI S I) (Term (hmul (blkI S Yin) f)))
      (nrmB S) (nrmB S) I Yin
      (cSigma * (S.L : ℝ) ^ 3 * (2 * K1 * (cSigma * (S.L : ℝ) * (bC * (2 * bG))))) (-2) (ρ / 4) := by
  dsimp only
  let D := S.ef ⁻¹' ΩD
  let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
  let C := scalarCubeDir (S := S) hM hR hme heM hD q
  let F := Gp S hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 D
  let Fl : Op := Gp T hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 C
  let R : Op := F * DbwL S U ν
  let c := (S.toContSeq).c1 (7 / 16) (dsf0 S)
  let k := Cw S N (dsf0 S) α C1 C2 / (S.L : ℝ) ^ S.mM
  let r := 48 * max 0 k * c
  let Bl := SequenceAverages.a0 T ^ 2 * Real.sqrt N * max 0 (scalarValueCoeff T N (dsf0 S))
  let A := SequenceAverages.a0 S ^ 2 * Real.sqrt N *
    (48 * scalarFirstGradientCoeff S N α (dsf0 S) C1 * c / (1 - r))
  let d := (SequenceAverages.a0 S ^ 2)⁻¹ * Real.sqrt N * 32 * Real.exp (6 * (7 / 16 * dsf0 S))
  let E := Real.exp (-(7 / 32 * dsf0 S * ((S.L : ℝ) ^ S.mM / (S.L : ℝ) ^ 3 - 2)))
  let K1 := A * d * Bl * Real.sqrt N * E
  let bG := scalarSourceGradientCoeff S N α C1 C2
  have hc₀ : 0 ≤ c := (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le).trans
    (hsum_inst S hsum ⟨bc S.toDomSeq 0, bc_mem_detB S 0⟩)
  have hr : r < 1 := by
    by_cases hk : 0 ≤ k
    · simpa only [r, max_eq_right hk] using hsmall
    · simp [r, max_eq_left (le_of_not_ge hk)]
  have hbG : 0 ≤ bG := by dsimp only [bG, scalarSourceGradientCoeff]; positivity
  have hgrad := scalarFirstGradientCoeff_nonneg S N α (dsf0 S) C1
  have hK1 : 0 ≤ K1 := by dsimp only [K1, A, d, Bl, E]; positivity
  have hεS : Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ) ≤ 7 / 64 * dsf0 S := by
    linarith only [hε, hρ, hρd]
  have hA (f : Form) : R f = F (Dbw 1 U ν f) := congrArg F (funext (DbwL_apply S U ν f))
  have hGp₀ : BB (aB S) (dB S) R (nrmB S) (nrmB S) Finset.univ Finset.univ bG 1 (7 / 64 * dsf0 S) := by
    intro f y
    simpa only [hA, bG, F, D] using
      block_scalar_green_Dbw_kernel hG hM hR hme heM hD U hM3 hC10 hC1 hC20 hC2
        hsum hframe hK hsmall hgroup hcomm hU hWS hWT hcommT hεS hεT ν f y
  have hGp := BB_rate_mono (dB_nonneg S) (fun f y => nrmB_nonneg f y)
    (fun y _ => mul_nonneg hbG (zpow_pos (aB_pos S y) _).le) hρd hGp₀
  have hκ1 : ρ / 2 ≤ 7 / 32 * dsf0 S := by linarith [dsf0_pos S]
  have hD1 (g : Form) (z : Bp S) (hz : z ∈ inF hM hR (q := q)) {m : ℝ}
      (hm : 0 ≤ m) (hs : ∀ x, x ∉ Blk S.toDomSeq (S.toDomSeq.sc z.1) z.1 → g x = 0)
      (hf : ∀ x, ‖g x‖ ≤ m) (y : Bp S) (_ : y ∈ inF hM hR (q := q)) :
      nrmB S ((DfwL S U κ * (F - Fl) : Op) g) y ≤
        K1 * aB S y ^ (1 : ℤ) * Real.exp (-(7 / 32 * dsf0 S * dB S y z)) * m :=
    block_green_clip_Dfw_inner_values hM hR hme heM hD hG U hM3 hC10 hC1 hC20 hC2
      hsum hframe hK hsmall hgroup hcomm q hq hU hWS (hWT q hq) (hcommT q hq) z hz g hm hf hs κ y
  have hL1 : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have hε0 : 0 ≤ Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ) :=
    div_nonneg (Real.log_nonneg hL1) (by positivity)
  have hnD : ∀ (v : Site (SequenceAverages.N0 S) → Mat) y, 0 ≤ nrmD S v y := fun v y => nrmD_nonneg _ v y
  have hnB : ∀ (v : Site (SequenceAverages.N0 S) → Mat) y, 0 ≤ nrmB S v y := fun v y => nrmB_nonneg v y
  have hd : ∀ y z : Bp S, 0 ≤ dB S y z := fun y z => dB_nonneg _ y z
  have hcSigma : 0 ≤ cSigma := (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le).trans
    (hsumSigma ⟨bc S.toDomSeq 0, bc_mem_detB S 0⟩)
  have hsum4 : ∀ y : Bp S, ∑ z : Bp S, Real.exp (-(1 / 2 * ρ / 2 * dB S y z)) ≤ cSigma := fun y =>
    (Finset.sum_le_sum fun z _ => Real.exp_le_exp.2 (by nlinarith [hd y z])).trans (hsumSigma y)
  have hGb := BB_blk_in (Ys := Yin) hbG hGp
  have hQd := BB_diag_left (by norm_num : (0 : ℝ) ≤ 2) (Qd_le S U hWS) hGb hnD
  have r0 := BB_hmul_out' S (φ := inC hM hR (q := q)) (inC_abs hM hR) hQd
  have r1 := BB_comp (aB_pos S) hd (fun x y z => S.dF_triangle x.1 y.1 z.1) hL1 hε0 (aB_up S) (aB_dn S) hnB hnD
    hbC (by positivity) hρ (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1)
    (by rw [show ((1 : ℤ).natAbs) = 1 by norm_num, Nat.cast_one]; linarith) hsum4 hC r0
  rw [show (1 - 1 / 2 : ℝ) * ρ = ρ / 2 by ring, show ((1 : ℤ).natAbs) = 1 by norm_num, pow_one] at r1
  have r2 := BB_hmul_out' S (φ := inC hM hR (q := q)) (inC_abs hM hR) r1
  have l1 := BB_Qsd_pieces U hWS (DfwL S U κ * (F - Fl) : Op) hK1 (inF hM hR (q := q))
    (inF hM hR (q := q)) hD1
  have l1' := BB_rate_mono hd hnD (fun y _ => mul_nonneg (by positivity) (zpow_pos (aB_pos S y) _).le) hκ1 l1
  have r3 := BB_comp (aB_pos S) hd (fun x y z => S.dF_triangle x.1 y.1 z.1) hL1 hε0 (aB_up S) (aB_dn S) hnB hnD
    (by positivity : (0 : ℝ) ≤ 2 * K1) (by positivity) (by positivity : (0 : ℝ) ≤ ρ / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1)
    (by rw [show ((-4 + 1 : ℤ).natAbs) = 3 by norm_num, Nat.cast_ofNat]; linarith)
    (fun y => by rw [show (1 : ℝ) / 2 * (ρ / 2) / 2 = ρ / 8 by ring]; exact hsumSigma y) l1' r2
  rw [show (1 - 1 / 2 : ℝ) * (ρ / 2) = ρ / 4 by ring, show ((-4 + 1 : ℤ).natAbs) = 3 by norm_num] at r3
  rw [show (1 : ℤ) + (-4 + 1) = -2 by norm_num] at r3
  refine BB_congr (fun f => ?_) r3
  simp only [Function.comp_apply]
  rw [Qsd_ptI_chi' hM hR U]
  rfl

end WalkLocal
end CoreLean
