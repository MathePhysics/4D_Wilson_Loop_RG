import CoreLean.WalkDirichletRemainder
import CoreLean.WalkScalarDirichlet
import CoreLean.WalkTheorem

/-! The strict scalar remainder estimate for clipped Dirichlet walk cubes. -/

namespace CoreLean
namespace WalkLocal

open Lattices WalkBridge PartitionUnity SmallFieldDecay SmallFieldBlocks SFBounds SFBox
  CompressedInverse
open scoped Matrix.Norms.L2Operator

variable {N : ℕ} [NeZero N]
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => Matˣ

/-- A local small-field frame for a scalar Green operator on a clipped cube. -/
structure ClippedScalarFrame (T : SeqDom) (D : Set (Site (SequenceAverages.N0 T)))
    (U : Config N (SequenceAverages.N0 T)) (α δ : ℝ) where
  field : Form1 N (SequenceAverages.N0 T)
  gauge : Site (SequenceAverages.N0 T) → GLN
  unitary : ∀ x, (gauge x : Mat) ∈ Matrix.unitaryGroup (Fin N) ℂ
  η : ℝ
  estimate : ScalarHyp T (truncD T D field) α (Wf T (cfgX (truncD T D field))) η D δ
  inverse_cov : Gp' T.toDomSeq U (Wf T U) D = SFCov.AdL0 T gauge *
    Gp' T.toDomSeq (cfgX (truncD T D field)) (Wf T (cfgX (truncD T D field))) D *
      SFCov.AdL0 T (fun x => (gauge x)⁻¹)
  locality : piD D * DeltaS T.toDomSeq U (Wf T U) = piD D *
    DeltaS T.toDomSeq ((cfgX (truncD T D field)).gauge gauge)
      (Wf T ((cfgX (truncD T D field)).gauge gauge))
  operator_cov : DeltaS T.toDomSeq ((cfgX (truncD T D field)).gauge gauge)
      (Wf T ((cfgX (truncD T D field)).gauge gauge)) * SFCov.AdL0 T gauge =
    SFCov.AdL0 T gauge * DeltaS T.toDomSeq (cfgX (truncD T D field))
      (Wf T (cfgX (truncD T D field)))

variable {S : SeqDom} (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R)
variable {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)
variable {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD)

local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Form" => Fine → Mat

/-- The scalar cutoff commutator vanishes outside the blocks meeting its stencil. -/
lemma dirichlet_scalar_commutator_vanish (U : Config N (SequenceAverages.N0 S))
    (q : (WalkBridge.toScales S hM hR).Idx)
    (f : Form) (x : Fine) (hx : bc S.toDomSeq x ∉ ptsQ hM hR (q := q)) :
    commE S.toDomSeq U (Wf S U) (hWDir S hM hR hD q) x f = 0 := by
  classical
  have hy := bc_mem_detB S x
  have hz (x₀ x' : Fine) (he : bc S.toDomSeq x₀ = bc S.toDomSeq x)
      (hd : Blocks.dinf x' x₀ ≤ 1) : hWDir S hM hR hD q x' = 0 := by
    by_contra hh
    exact hx (Finset.mem_filter.mpr ⟨hy, x₀, he, x', hd, dir_cutoff_ne_zero hM hR hD hh⟩)
  refine commE_vanish S.toDomSeq U (Wf S U) (hWDir S hM hR hD q) x f
    (hz x x rfl (by rw [dinf_self'' S x]; omega)) ?_ ?_
  · intro i
    refine ⟨hz x _ rfl (dinf_add_unit _ _), hz x _ rfl ?_⟩
    have h := dinf_add_unit (x - unit (SequenceAverages.N0 S) i) i
    simpa only [sub_add_cancel, Blocks.dinf_comm] using h
  · intro o ho
    let y := bc S.toDomSeq x
    have ht := phi_mem (S := S.toDomSeq) _ ((S.toDomSeq).sc_le y)
      ((S.mem_detB_iff_inLat y).mp hy) ho
    have hb := bc_of_mem_blk S.toDomSeq hy ht
    exact hz _ _ hb (by rw [dinf_self'' S]; omega)

set_option maxHeartbeats 3200000 in
-- The local and global weights are identified through the cube scale.
private lemma clipped_factor_kernel (U : Config N (SequenceAverages.N0 S)) (hM3 : 3 ≤ S.mM)
    {q : (WalkBridge.toScales S hM hR).Idx} (hq : (toDomainsDirichlet S hM hR hD).InD q) {α C1 C2 : ℝ}
    (F : ClippedScalarFrame (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM)
      (scalarCubeDir (S := S) hM hR hme heM hD q) U α (dsf0 S))
    (hC10 : 0 ≤ C1) (hC1 : ∀ x y, |prof x - prof y| ≤ C1 * |x - y|) (hC20 : 0 ≤ C2)
    (hC2 : ∀ x a b, |prof (x + a + b) - prof (x + a) - prof (x + b) + prof x| ≤ C2 * (|a| * |b|))
    (f : Form) (ν : Fine → ℝ) (hν₀ : ∀ z, 0 ≤ ν z)
    (hν : ∀ x, ‖f x‖ ≤ ν (bc S.toDomSeq x))
    (x : Fine) (hx : S.ef x ∈ ΩD)
    (hy : bc S.toDomSeq x ∈ ptsQ hM hR (q := q)) :
    let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
    ‖commE S.toDomSeq U (Wf S U) (hWDir S hM hR hD q) x
      (Gp' T.toDomSeq U (Wf T U) (scalarCubeDir (S := S) hM hR hme heM hD q)
        (hmul (hWDir S hM hR hD q) f))‖ ≤
      ∑ z ∈ ptsQ hM hR (q := q),
        max 0 (Cw S N (dsf0 S) α C1 C2 / (S.L : ℝ) ^ S.mM) *
          (Real.exp (-(7 / 8 * dsf0 S * S.dF (bc S.toDomSeq x) z)) * ν z) := by
  classical
  let hq' := inD_of_inDdir S hM hR hD hq
  let T := cubeT hM hR hq' hme heM
  let D : Set Fine := scalarCubeDir (S := S) hM hR hme heM hD q
  let y := bc S.toDomSeq x
  let δ := dsf0 S
  have hδ : 0 < δ := dsf0_pos S
  have hxD : x ∈ D := by
    simp only [D, scalarCubeDir, dite_eq_left hq, Set.mem_inter_iff]
    refine ⟨hx, ?_⟩
    have hd := near_of_ptsQ hM hR hq' hM3 hy (x := x) rfl
    have hpos := sM_pos (S := S) q.1
    show dist (S.ef x) (cubeC (S := S) hM hR (q := q)) ≤
      (5 + 0 : ℝ) * sM S q.1 + 2 * ((S.L ^ e : ℕ) : ℝ) * ∑ i ∈ Finset.Ico 0 (q.1 : ℕ), sp S.L S.k i
    have hsum₀ : 0 ≤ 2 * ((S.L ^ e : ℕ) : ℝ) * ∑ i ∈ Finset.Ico 0 (q.1 : ℕ), sp S.L S.k i :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => (sp_pos (k := S.k) S.Lpos i).le)
    nlinarith
  have hfac := factor_dirichlet hM hR hD hq' hme heM hM3 U D F.field F.gauge F.unitary
    F.estimate F.inverse_cov F.locality F.operator_cov hC10 hC1 hC20 hC2 hy rfl hxD hx f
    ν hν₀ (fun z _ x hz => hz ▸ hν x)
  have hnear := near_of_ptsQ hM hR hq' hM3 hy (x := x) rfl
  have hscale : S.toDomSeq.sc y ≤ (q.1 : ℕ) + 1 := by
    have hs := sM_pos (S := S) q.1
    have h := sc_le_of_near hM hR hq' (x := x) (by linarith)
    simpa only [y, sc_bc] using h
  obtain ⟨hCv, hCg⟩ := CoreLean.WalkLocal.consts_nonneg (N := N) F.estimate
  have hKle := Kfac_le hM hR (q := q) T N δ α rfl hδ.le hCv hCg hC10 hC20 hscale
  change _ ≤ Cw T N δ α C1 C2 / (S.L : ℝ) ^ S.mM at hKle
  have hCeq : Cw T N δ α C1 C2 = Cw S N δ α C1 C2 := by
    have hL : T.L = S.L := rfl
    have hc (T₀ : SeqDom) : T₀.toContSeq.L = T₀.L := rfl
    simp only [Cw, Cg, Cd, Cv, SFBounds.C2, CTh, CF, Csc, Summation.ContSeq.c1, hc, hL]
  rw [hCeq] at hKle
  have hk := hKle.trans (le_max_right 0 (Cw S N δ α C1 C2 / (S.L : ℝ) ^ S.mM))
  refine hfac.trans (Finset.sum_le_sum fun z _ => ?_)
  exact mul_le_mul_of_nonneg_right hk (mul_nonneg (Real.exp_pos _).le (hν₀ z))

set_option maxHeartbeats 2200000 in
/-- A scalar factor has an exponential block profile and is zero when
the observation block misses the cutoff stencil. -/
theorem scalar_factor_cubes_profile (U : Config N (SequenceAverages.N0 S))
    (hM3 : 3 ≤ S.mM) {α C1 C2 : ℝ} (hC10 : 0 ≤ C1)
    (hC1 : ∀ x y, |prof x - prof y| ≤ C1 * |x - y|) (hC20 : 0 ≤ C2)
    (hC2 : ∀ x a b, |prof (x + a + b) - prof (x + a) - prof (x + b) + prof x| ≤
      C2 * (|a| * |b|))
    (hframe : ∀ q (hq : (toDomainsDirichlet S hM hR hD).InD q),
      Nonempty (ClippedScalarFrame (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM)
        (scalarCubeDir (S := S) hM hR hme heM hD q) U α (dsf0 S)))
    (q : (WalkBridge.toScales S hM hR).Idx) (f : Form) (ν : Fine → ℝ)
    (hν₀ : ∀ z, 0 ≤ ν z) (hν : ∀ x, ‖f x‖ ≤ ν (bc S.toDomSeq x))
    (x : Fine) (hx : x ∈ S.ef ⁻¹' ΩD) :
    let Δ := DeltaS S.toDomSeq U (Wf S U)
    let H := hCDir (N := N) S hM hR hD q
    let G := cinv (piD (scalarCubeDir (S := S) hM hR hme heM hD q))
      (scalarCubeOp hM hR hme heM hD U q)
    let y : Bp S := ⟨bc S.toDomSeq x, bc_mem_detB S x⟩
    ‖(WalksG.Kp Δ H * G * H) f x‖ ≤ if y ∈ ptsB hM hR q then
      max 0 (Cw S N (dsf0 S) α C1 C2 / (S.L : ℝ) ^ S.mM) *
        ∑ z : Bp S, Real.exp (-(7 / 8 * dsf0 S * S.dF y.1 z.1)) * ν z.1 else 0 := by
  classical
  dsimp only
  let y : Bp S := ⟨bc S.toDomSeq x, bc_mem_detB S x⟩
  let k := max 0 (Cw S N (dsf0 S) α C1 C2 / (S.L : ℝ) ^ S.mM)
  let G := cinv (piD (scalarCubeDir (S := S) hM hR hme heM hD q))
    (scalarCubeOp hM hR hme heM hD U q)
  change ‖commE S.toDomSeq U (Wf S U) (hWDir S hM hR hD q) x
    (G (hmul (hWDir S hM hR hD q) f))‖ ≤ if y ∈ ptsB hM hR q then _ else 0
  by_cases hy : y ∈ ptsB hM hR q
  · rw [ite_eq_left hy]
    by_cases hq : (toDomainsDirichlet S hM hR hD).InD q
    · obtain ⟨F⟩ := hframe q hq
      let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
      have hg : G = Gp' T.toDomSeq U (Wf T U) (scalarCubeDir (S := S) hM hR hme heM hD q) := by
        simp only [G, scalarCubeOp, dite_eq_left hq]
        rfl
      rw [hg]
      refine (clipped_factor_kernel hM hR hme heM hD U hM3 hq F hC10 hC1 hC20 hC2
        f ν hν₀ hν x hx ((mem_ptsB hM hR).mp hy)).trans ?_
      rw [← Finset.mul_sum, sum_ptsQ_eq hM hR]
      exact mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          (fun z _ _ => mul_nonneg (Real.exp_pos _).le (hν₀ z.1))) (le_max_left _ _)
    · have hz (z : Fine) : hWDir S hM hR hD q z = 0 := by simp [hWDir, Domains.hpu, hq]
      rw [commE_vanish S.toDomSeq U (Wf S U) _ _ _ (hz x)
        (fun i => ⟨hz _, hz _⟩) (fun o _ => hz _), norm_zero]
      exact mul_nonneg (le_max_left _ _) (Finset.sum_nonneg
        (fun z _ => mul_nonneg (Real.exp_pos _).le (hν₀ z.1)))
  · rw [dirichlet_scalar_commutator_vanish hM hR hD _ _ _ _
      (fun hh => hy ((mem_ptsB hM hR).mpr hh)), norm_zero, ite_eq_right hy]

set_option maxHeartbeats 4000000 in
-- The norm is estimated at each fine site using the block of its centre.
/-- The compressed scalar remainder is bounded by the convolution of
the input profile and the exponential kernel. -/
theorem scalar_remainder_cubes_convolution (U : Config N (SequenceAverages.N0 S))
    (hM3 : 3 ≤ S.mM) {α C1 C2 : ℝ} (hC10 : 0 ≤ C1)
    (hC1 : ∀ x y, |prof x - prof y| ≤ C1 * |x - y|) (hC20 : 0 ≤ C2)
    (hC2 : ∀ x a b, |prof (x + a + b) - prof (x + a) - prof (x + b) + prof x| ≤
      C2 * (|a| * |b|))
    (hframe : ∀ q (hq : (toDomainsDirichlet S hM hR hD).InD q),
      Nonempty (ClippedScalarFrame (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM)
        (scalarCubeDir (S := S) hM hR hme heM hD q) U α (dsf0 S)))
    (f : Form) (ν : Fine → ℝ)
    (hν₀ : ∀ z, 0 ≤ ν z) (hν : ∀ x, ‖f x‖ ≤ ν (bc S.toDomSeq x))
    (x : Fine) :
    let P : Module.End ℂ Form := piD (S.ef ⁻¹' ΩD)
    let Δ := DeltaS S.toDomSeq U (Wf S U)
    let H : (WalkBridge.toScales S hM hR).Idx → Module.End ℂ Form := hCDir S hM hR hD
    let G : (WalkBridge.toScales S hM hR).Idx → Module.End ℂ Form := fun q => cinv
      (piD (scalarCubeDir (S := S) hM hR hme heM hD q)) (scalarCubeOp hM hR hme heM hD U q)
    ‖((P * WalksG.Rp Δ H G) * P) f x‖ ≤
      48 * max 0 (Cw S N (dsf0 S) α C1 C2 / (S.L : ℝ) ^ S.mM) *
        ∑ z : Bp S, Real.exp (-(7 / 8 * dsf0 S * S.dF (bc S.toDomSeq x) z.1)) * ν z.1 := by
  classical
  dsimp only
  let P : Module.End ℂ Form := piD (S.ef ⁻¹' ΩD)
  let Δ := DeltaS S.toDomSeq U (Wf S U)
  let H : (WalkBridge.toScales S hM hR).Idx → Module.End ℂ Form := hCDir S hM hR hD
  let G : (WalkBridge.toScales S hM hR).Idx → Module.End ℂ Form := fun q => cinv
    (piD (scalarCubeDir (S := S) hM hR hme heM hD q)) (scalarCubeOp hM hR hme heM hD U q)
  let R := (P * WalksG.Rp Δ H G) * P
  let E (q : (WalkBridge.toScales S hM hR).Idx) := WalksG.Kp Δ (H q) * G q * H q
  let k := max 0 (Cw S N (dsf0 S) α C1 C2 / (S.L : ℝ) ^ S.mM)
  have hk : 0 ≤ k := le_max_left _ _
  let V := ∑ z : Bp S, Real.exp (-(7 / 8 * dsf0 S * S.dF (bc S.toDomSeq x) z.1)) * ν z.1
  have hV : 0 ≤ V := Finset.sum_nonneg fun z _ => mul_nonneg (Real.exp_pos _).le (hν₀ z.1)
  let fD := P f
  have hf (z : Fine) : ‖fD z‖ ≤ ν (bc S.toDomSeq z) := by
    change ‖piD (S.ef ⁻¹' ΩD) f z‖ ≤ _
    rw [piD_apply]
    split_ifs
    · exact hν z
    · simpa only [norm_zero] using hν₀ (bc S.toDomSeq z)
  change ‖R f x‖ ≤ _
  by_cases hx : x ∈ S.ef ⁻¹' ΩD
  · have hcalc : R f x = ∑ q, E q fD x := by
      simp only [R, WalksG.Rp, mul_apply_eq_comp, P, piD_apply, ite_eq_left hx,
        LinearMap.sum_apply, Finset.sum_apply, E, fD]
    rw [hcalc]
    let y : Bp S := ⟨bc S.toDomSeq x, bc_mem_detB S x⟩
    have he (q : (WalkBridge.toScales S hM hR).Idx) :
        ‖E q fD x‖ ≤ if y ∈ ptsB hM hR q then k * V else 0 :=
      scalar_factor_cubes_profile hM hR hme heM hD U hM3 hC10 hC1 hC20 hC2
        hframe q fD ν hν₀ hf x hx
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun q _ => he q).trans ?_)
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have hcount : (((Finset.univ.filter fun q : (WalkBridge.toScales S hM hR).Idx =>
        y ∈ ptsB hM hR q).card : ℕ) : ℝ) ≤ 48 := by
      exact_mod_cast card_ptsB_le hM hR hM3 y
    exact (mul_le_mul_of_nonneg_right hcount (mul_nonneg hk hV)).trans
      (le_of_eq (by ring))
  · have hz : R f x = 0 := by simp [R, P, mul_apply_eq_comp, piD_apply, hx]
    rw [hz, norm_zero]
    exact mul_nonneg (mul_nonneg (by norm_num) hk) hV

/-- A bound on the convolution gives a scalar remainder estimate in
the same block profile. -/
theorem scalar_remainder_cubes_profile (U : Config N (SequenceAverages.N0 S))
    (hM3 : 3 ≤ S.mM) {α C1 C2 : ℝ} (hC10 : 0 ≤ C1)
    (hC1 : ∀ x y, |prof x - prof y| ≤ C1 * |x - y|) (hC20 : 0 ≤ C2)
    (hC2 : ∀ x a b, |prof (x + a + b) - prof (x + a) - prof (x + b) + prof x| ≤
      C2 * (|a| * |b|))
    (hframe : ∀ q (hq : (toDomainsDirichlet S hM hR hD).InD q),
      Nonempty (ClippedScalarFrame (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM)
        (scalarCubeDir (S := S) hM hR hme heM hD q) U α (dsf0 S)))
    {c : ℝ} (_hc : 0 ≤ c) (f : Form) (ν : Fine → ℝ)
    (hν₀ : ∀ z, 0 ≤ ν z) (hν : ∀ x, ‖f x‖ ≤ ν (bc S.toDomSeq x))
    (hsumν : ∀ y : Bp S, (∑ z : Bp S, Real.exp (-(7 / 8 * dsf0 S * S.dF y.1 z.1)) * ν z.1) ≤
      c * ν y.1) (x : Fine) :
    let P : Module.End ℂ Form := piD (S.ef ⁻¹' ΩD)
    let Δ := DeltaS S.toDomSeq U (Wf S U)
    let H : (WalkBridge.toScales S hM hR).Idx → Module.End ℂ Form := hCDir S hM hR hD
    let G : (WalkBridge.toScales S hM hR).Idx → Module.End ℂ Form := fun q => cinv
      (piD (scalarCubeDir (S := S) hM hR hme heM hD q)) (scalarCubeOp hM hR hme heM hD U q)
    ‖((P * WalksG.Rp Δ H G) * P) f x‖ ≤
      48 * max 0 (Cw S N (dsf0 S) α C1 C2 / (S.L : ℝ) ^ S.mM) * c * ν (bc S.toDomSeq x) := by
  dsimp only
  refine (scalar_remainder_cubes_convolution hM hR hme heM hD U hM3 hC10 hC1 hC20 hC2
    hframe f ν hν₀ hν x).trans ?_
  rw [mul_assoc (48 * _)]
  exact mul_le_mul_of_nonneg_left (hsumν ⟨_, bc_mem_detB S x⟩)
    (mul_nonneg (by norm_num) (le_max_left _ _))

/-- Pointwise kernel bounds for the individual scalar walk factors
and their compressed sum on the retained domain. -/
def ScalarWalkBlockKernels (U : Config N (SequenceAverages.N0 S)) (B : ℝ) : Prop :=
    let P : Module.End ℂ Form := piD (S.ef ⁻¹' ΩD)
    let Δ := DeltaS S.toDomSeq U (Wf S U)
    let H := hCDir (N := N) S hM hR hD
    let Gq := fun q => cinv (piD (scalarCubeDir (S := S) hM hR hme heM hD q))
      (scalarCubeOp hM hR hme heM hD U q)
    ∀ (p : Bp S) (f : Form) {m : ℝ}, 0 ≤ m → (∀ z, ‖f z‖ ≤ m) →
      (∀ z, bc S.toDomSeq z ≠ p.1 → f z = 0) → ∀ x : Fine,
      let E := Real.exp (-(7 / 8 * dsf0 S * S.dF (bc S.toDomSeq x) p.1))
      (∀ q, x ∈ S.ef ⁻¹' ΩD → ‖(WalksG.Kp Δ (H q) * Gq q * H q) f x‖ ≤
        (B / (S.L : ℝ) ^ S.mM) * E * m) ∧
      ‖(P * WalksG.Rp Δ H Gq * P) f x‖ ≤
        (48 * B / (S.L : ℝ) ^ S.mM) * E * m

set_option maxHeartbeats 2600000 in
/-- A single input block gives the scalar factor kernel and the scalar
remainder kernel, with the factor 48 from the overlap. -/
theorem scalar_factor_and_remainder_block (U : Config N (SequenceAverages.N0 S))
    (hM3 : 3 ≤ S.mM) {α C1 C2 B : ℝ} (hC10 : 0 ≤ C1)
    (hC1 : ∀ x y, |prof x - prof y| ≤ C1 * |x - y|) (hC20 : 0 ≤ C2)
    (hC2 : ∀ x a b, |prof (x + a + b) - prof (x + a) - prof (x + b) + prof x| ≤
      C2 * (|a| * |b|))
    (hframe : ∀ q (hq : (toDomainsDirichlet S hM hR hD).InD q),
      Nonempty (ClippedScalarFrame (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM)
        (scalarCubeDir (S := S) hM hR hme heM hD q) U α (dsf0 S)))
    (hB : 0 ≤ B) (hCw : Cw S N (dsf0 S) α C1 C2 ≤ B) :
    ScalarWalkBlockKernels hM hR hme heM hD U B := by
  classical
  intro p f m hm hf hsupp x
  let ν (z : Fine) := if z = p.1 then m else 0
  have hν₀ (z) : 0 ≤ ν z := by by_cases hz : z = p.1 <;> simp [ν, hz, hm]
  have hν (z : Fine) : ‖f z‖ ≤ ν (bc S.toDomSeq z) := by
    by_cases hz : bc S.toDomSeq z = p.1
    · simpa only [ν, ite_eq_left hz] using hf z
    · simp [ν, hz, hsupp z hz]
  have hSum (y : Bp S) : (∑ z : Bp S, Real.exp (-(7 / 8 * dsf0 S * S.dF y.1 z.1)) * ν z.1) =
      Real.exp (-(7 / 8 * dsf0 S * S.dF y.1 p.1)) * m := by
    rw [Finset.sum_eq_single p]
    · simp [ν]
    · intro q _ hq
      have hq' : q.1 ≠ p.1 := fun h => hq (Subtype.ext h)
      simp [ν, hq']
    · simp
  let Δ := DeltaS S.toDomSeq U (Wf S U)
  let H := hCDir (N := N) S hM hR hD
  let Gq := fun q => cinv (piD (scalarCubeDir (S := S) hM hR hme heM hD q))
    (scalarCubeOp hM hR hme heM hD U q)
  let E := Real.exp (-(7 / 8 * dsf0 S * S.dF (bc S.toDomSeq x) p.1))
  let M := (S.L : ℝ) ^ S.mM
  have hM₀ : 0 < M := pow_pos (by exact_mod_cast S.Lpos) _
  have hB' : max 0 (Cw S N (dsf0 S) α C1 C2 / M) ≤ B / M :=
    max_le (div_nonneg hB hM₀.le) (div_le_div_of_nonneg_right hCw hM₀.le)
  have hEm : 0 ≤ E * m := mul_nonneg (Real.exp_pos _).le hm
  constructor
  · intro q hx
    change ‖(WalksG.Kp Δ (H q) * Gq q * H q) f x‖ ≤ B / M * E * m
    refine (scalar_factor_cubes_profile hM hR hme heM hD U hM3 hC10 hC1 hC20 hC2
      hframe q f ν hν₀ hν x hx).trans ?_
    rw [hSum]
    split_ifs
    · change max 0 (Cw S N (dsf0 S) α C1 C2 / M) * (E * m) ≤ B / M * E * m
      rw [mul_assoc (B / M) E m]
      exact mul_le_mul_of_nonneg_right hB' hEm
    · exact mul_nonneg (mul_nonneg (div_nonneg hB hM₀.le) (Real.exp_pos _).le) hm
  refine (scalar_remainder_cubes_convolution hM hR hme heM hD U hM3 hC10 hC1 hC20 hC2
    hframe f ν hν₀ hν x).trans ?_
  rw [show (∑ z : Bp S, Real.exp (-(7 / 8 * dsf0 S * S.dF (bc S.toDomSeq x) z.1)) * ν z.1) =
    E * m from hSum ⟨_, bc_mem_detB S x⟩]
  change 48 * max 0 (Cw S N (dsf0 S) α C1 C2 / M) * (E * m) ≤ (48 * B / M) * E * m
  rw [mul_assoc (48 * B / M) E m, mul_div_assoc 48 B M]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hB' (by norm_num)) hEm

set_option maxHeartbeats 4000000 in
-- The operator norm is estimated pointwise on the fine torus and summed on its block grid.
/-- The scalar remainder of the clipped Dirichlet cubes has norm strictly
less than one under the scalar small-field estimates and the walk size
threshold. The proof uses the same `48`, `Cw`, and summation constant as the
torus estimate. -/
theorem scalar_remainder_cubes_norm_lt_one (U : Config N (SequenceAverages.N0 S))
    (hM3 : 3 ≤ S.mM) {α C1 C2 : ℝ} (hC10 : 0 ≤ C1)
    (hC1 : ∀ x y, |prof x - prof y| ≤ C1 * |x - y|) (hC20 : 0 ≤ C2)
    (hC2 : ∀ x a b, |prof (x + a + b) - prof (x + a) - prof (x + b) + prof x| ≤
      C2 * (|a| * |b|))
    (hsum : (S.toContSeq).r1 (7 / 16) (dsf0 S) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (hframe : ∀ q (hq : (toDomainsDirichlet S hM hR hD).InD q),
      Nonempty (ClippedScalarFrame (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM)
        (scalarCubeDir (S := S) hM hR hme heM hD q) U α (dsf0 S)))
    (hsmall : 48 * (Cw S N (dsf0 S) α C1 C2 / (S.L : ℝ) ^ S.mM) *
      (S.toContSeq).c1 (7 / 16) (dsf0 S) < 1) :
    let P : Module.End ℂ Form := piD (S.ef ⁻¹' ΩD)
    let Δ := DeltaS S.toDomSeq U (Wf S U)
    let H : (WalkBridge.toScales S hM hR).Idx → Module.End ℂ Form := hCDir S hM hR hD
    let G : (WalkBridge.toScales S hM hR).Idx → Module.End ℂ Form := fun q => cinv (piD (scalarCubeDir (S := S) hM hR hme heM hD q))
      (scalarCubeOp hM hR hme heM hD U q)
    ‖LinearMap.toContinuousLinearMap ((P * WalksG.Rp Δ H G) * P)‖ < 1 := by
  let c := (S.toContSeq).c1 (7 / 16) (dsf0 S)
  let k₀ := Cw S N (dsf0 S) α C1 C2 / (S.L : ℝ) ^ S.mM
  let k := max 0 k₀
  have hk : 0 ≤ k := le_max_left _ _
  have hc : 0 ≤ c := (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le).trans
    (hsum_inst S hsum ⟨bc S.toDomSeq 0, bc_mem_detB S 0⟩)
  have hsmall' : 48 * k * c < 1 := by
    by_cases h : 0 ≤ k₀
    · simpa only [k, max_eq_right h] using hsmall
    · simp [k, max_eq_left (le_of_not_ge h)]
  refine (ContinuousLinearMap.opNorm_le_bound _ (by positivity : 0 ≤ 48 * k * c) ?_).trans_lt hsmall'
  intro f
  apply (pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ 48 * k * c * ‖f‖)).2
  intro x
  refine scalar_remainder_cubes_profile hM hR hme heM hD U hM3 hC10 hC1 hC20 hC2 hframe
    hc f (fun _ => ‖f‖) (fun _ => norm_nonneg _) (fun z => norm_le_pi_norm f z) ?_ x
  intro y
  have hδ := (dsf0_pos S).le
  rw [← Finset.sum_mul]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg f)
  refine (Finset.sum_le_sum fun z _ => Real.exp_le_exp.2 ?_).trans (hsum_inst S hsum y)
  nlinarith only [mul_nonneg hδ (S.dF_nonneg y.1 z.1)]

end WalkLocal
end CoreLean
