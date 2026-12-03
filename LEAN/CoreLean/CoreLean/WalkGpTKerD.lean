/-
The block bounds of `D_νG'_□` and `G'_□D^*_ν` at the walk configuration on the blocks of the local sequence
(BALABAN_CORE.tex, `lem:cube-small-field`(iii) and `thm:propagators`(vii), (viii) for the local sequence; the local bounds
of `𝒟G'_□` and `G'_□𝒟'` used by `lem:projection-difference`): in the frame of the cube, `𝐔 = V^u` on the bonds which
begin within the distance `1` of the Dirichlet domain and `G'_□(𝐔) = Ad_uG'_□(V)Ad_{u⁻¹}` (`cube_fine_ops_U`); the
differences are carried to `V` by `Dfw_gauge_at`, `AdInv_Dbw`, the source of `G'_□` matters on the Dirichlet domain only
(`cinv_P`), and at `V` the values are bounded block by block by `ScalarHyp.gradient`, `ScalarHyp.Dstar_values`.

* `grad_frame`, `dstar_frame`, `piD_congr'`, `Gp'_out`; `GpT_ker_Dfw`, `GpT_ker_Dbw`.
-/
import CoreLean.WalkGpTKer
import CoreLean.WalkUnitsU

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkLocal

open Lattices SeqDom SmallFieldBlocks SmallFieldDecay SFBounds SequenceOperators SFBox WalkBridge PartitionUnity
  CompressedInverse

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

set_option maxHeartbeats 3200000 in
/-- **`D_νG'λ` at a site for every argument**, in the frame of `ScalarHyp`. -/
theorem grad_frame [NeZero N] {T : SeqDom} {X : Fin 4 → Site (SequenceAverages.N0 T) → Mat} {α₁ : ℝ}
    {W : Site (SequenceAverages.N0 T) → Site (SequenceAverages.N0 T) → GLN} {η : ℝ}
    {ΩD : Set (Site (SequenceAverages.N0 T))} {δ : ℝ} (H : ScalarHyp T X α₁ W η ΩD δ)
    {y x : Site (SequenceAverages.N0 T)} (hy : y ∈ detB T.toDomSeq)
    (hx : x ∈ Blk T.toDomSeq ((T.toDomSeq).sc y) y) (κ : Fin 4)
    (lam : Site (SequenceAverages.N0 T) → Mat) (Λ : Site (SequenceAverages.N0 T) → ℝ) (hΛ : ∀ z, 0 ≤ Λ z)
    (hbd : ∀ z ∈ detB T.toDomSeq, ∀ x' ∈ Blk T.toDomSeq ((T.toDomSeq).sc z) z, hs (lam x') ≤ Λ z) :
    ‖Dfw 1 (cfgX X) κ (Gp' T.toDomSeq (cfgX X) W ΩD lam) x‖ ≤
      ∑ z ∈ detB T.toDomSeq, (Real.sqrt N * (Cg T δ (Csc T N) (4 * N * (T.L : ℝ) ^ 4) α₁ *
        (T.L : ℝ) ^ (T.toDomSeq).sc y)) * (Real.exp (-(7 / 8 * δ * T.dF y z)) * Λ z) := by
  have e : Dfw 1 (cfgX X) κ (Gp' T.toDomSeq (cfgX X) W ΩD lam) x =
      ∑ z ∈ detB T.toDomSeq, Dfw 1 (cfgX X) κ (Gp' T.toDomSeq (cfgX X) W ΩD (blkPart T.toDomSeq z lam)) x := by
    rw [← DfwL_apply T (cfgX X) κ]
    conv_lhs => rw [← sum_blkPart T.toDomSeq lam, map_sum, map_sum]
    rw [Finset.sum_apply]
    exact Finset.sum_congr rfl fun z _ => DfwL_apply T (cfgX X) κ _ x
  rw [e]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun z hz => ?_)
  have hsupp := blkPart_supp T.toDomSeq hz lam
  have hbd' : ∀ x', hs (blkPart T.toDomSeq z lam x') ≤ Λ z := by
    intro x'
    simp only [blkPart]
    split_ifs with hb
    · refine hbd z hz x' ?_
      rw [← hb]; exact Finset.mem_filter.2 ⟨Finset.mem_univ _, by rw [sc_bc]; rfl⟩
    · simp [hs, hs2, ntr, hΛ z]
  have h1 := H.gradient hy hz hx (hΛ z) hsupp hbd' κ
  refine (norm_le_sqrt_hs _).trans ((mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg _)).trans (le_of_eq ?_))
  ring

set_option maxHeartbeats 3200000 in
/-- **`G'D^*_νλ` at a site for every argument**, in the frame of `ScalarHyp`. -/
theorem dstar_frame [NeZero N] {T : SeqDom} {X : Fin 4 → Site (SequenceAverages.N0 T) → Mat} {α₁ : ℝ}
    {W : Site (SequenceAverages.N0 T) → Site (SequenceAverages.N0 T) → GLN} {η : ℝ}
    {ΩD : Set (Site (SequenceAverages.N0 T))} {δ : ℝ} (H : ScalarHyp T X α₁ W η ΩD δ)
    {y x : Site (SequenceAverages.N0 T)} (hy : y ∈ detB T.toDomSeq)
    (hx : x ∈ Blk T.toDomSeq ((T.toDomSeq).sc y) y) (ν : Fin 4)
    (lam : Site (SequenceAverages.N0 T) → Mat) (Λ : Site (SequenceAverages.N0 T) → ℝ) (hΛ : ∀ z, 0 ≤ Λ z)
    (hbd : ∀ z ∈ detB T.toDomSeq, ∀ x' ∈ Blk T.toDomSeq ((T.toDomSeq).sc z) z, hs (lam x') ≤ Λ z) :
    ‖Gp' T.toDomSeq (cfgX X) W ΩD (Dbw 1 (cfgX X) ν lam) x‖ ≤
      ∑ z ∈ detB T.toDomSeq, (Real.sqrt N * (Cv T δ (Csc T N) (4 * N * (T.L : ℝ) ^ 4) *
        (T.L : ℝ) ^ (T.toDomSeq).sc y)) * (Real.exp (-(7 / 8 * δ * T.dF y z)) * Λ z) := by
  have e : Gp' T.toDomSeq (cfgX X) W ΩD (Dbw 1 (cfgX X) ν lam) x =
      ∑ z ∈ detB T.toDomSeq, Gp' T.toDomSeq (cfgX X) W ΩD (Ds1L a1 (cfgX X)
        (Pi.single (M := fun _ : Fin 4 => Site (SequenceAverages.N0 T) → Mat) ν (blkPart T.toDomSeq z lam))) x := by
    rw [← Ds1L_single (cfgX X) ν lam]
    conv_lhs => rw [← sum_blkPart T.toDomSeq lam]
    rw [show (Pi.single (M := fun _ : Fin 4 => Site (SequenceAverages.N0 T) → Mat) ν
          (∑ z ∈ detB T.toDomSeq, blkPart T.toDomSeq z lam)) =
        ∑ z ∈ detB T.toDomSeq, Pi.single (M := fun _ : Fin 4 => Site (SequenceAverages.N0 T) → Mat) ν
          (blkPart T.toDomSeq z lam) from by
        funext μ'
        by_cases hμ : μ' = ν
        · subst hμ; simp [Finset.sum_apply]
        · simp [Pi.single_eq_of_ne hμ, Finset.sum_apply], map_sum, map_sum,
      Finset.sum_apply]
  rw [e]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun z hz => ?_)
  have hsupp : ∀ μ x', x' ∉ Blk T.toDomSeq ((T.toDomSeq).sc z) z →
      Pi.single (M := fun _ : Fin 4 => Site (SequenceAverages.N0 T) → Mat) ν (blkPart T.toDomSeq z lam) μ x' = 0 := by
    intro μ x' hx'
    by_cases hμ : μ = ν
    · subst hμ; rw [Pi.single_eq_same]; exact blkPart_supp T.toDomSeq hz lam x' hx'
    · rw [Pi.single_eq_of_ne hμ]; rfl
  have hbd' : ∀ μ x', hs (Pi.single (M := fun _ : Fin 4 => Site (SequenceAverages.N0 T) → Mat) ν
      (blkPart T.toDomSeq z lam) μ x') ≤ Λ z := by
    intro μ x'
    by_cases hμ : μ = ν
    · subst hμ
      rw [Pi.single_eq_same]
      simp only [blkPart]
      split_ifs with hb
      · refine hbd z hz x' ?_
        rw [← hb]; exact Finset.mem_filter.2 ⟨Finset.mem_univ _, by rw [sc_bc]; rfl⟩
      · simp [hs, hs2, ntr, hΛ z]
    · rw [Pi.single_eq_of_ne hμ]; simp [hs, hs2, ntr, hΛ z]
  have h1 := H.Dstar_values hy hz hx (hΛ z) hsupp hbd'
  refine (norm_le_sqrt_hs _).trans ((mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg _)).trans (le_of_eq ?_))
  ring

lemma piD_congr' {n : ℕ} [NeZero n] (ΩD : Set (Site n)) {f g : Site n → Mat} (h : ∀ z ∈ ΩD, f z = g z) :
    piD ΩD f = piD ΩD g := by
  funext z
  rw [piD_apply, piD_apply]
  split_ifs with hz
  · exact h z hz
  · rfl

/-- **`G'` vanishes outside the Dirichlet domain.** -/
lemma Gp'_out {n : ℕ} [NeZero n] (S : Blocks.DomSeq n) (U : Config N n) (W : Site n → Site n → GLN)
    (ΩD : Set (Site n)) (f : Site n → Mat) {x : Site n} (hx : x ∉ ΩD) : Gp' S U W ΩD f x = 0 := by
  show piD ΩD (Ring.inverse (ckern (piD ΩD) (DeltaS S U W)) f) x = 0
  rw [piD_apply, if_neg hx]

variable {S : SeqDom} (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R) {q : (WalkBridge.toScales S hM hR).Idx}
  (hq : (WalkBridge.toDomains S hM hR).InD q) {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)

/-- The local sequence of the cube (a notation, so that its terms stay syntactic). -/
local notation "TT" => cubeT hM hR hq hme heM

open scoped Classical in
set_option maxHeartbeats 3200000 in
/-- The forward derivative of the scalar Green operator on a clipped domain. -/
theorem Gp_clip_ker_Dfw [NeZero N] (T : SeqDom)
    (D : Set (Site (SequenceAverages.N0 T))) (U : Config N (SequenceAverages.N0 T)) (B : Fin 4 → Site (SequenceAverages.N0 T) → Mat)
    (u : Site (SequenceAverages.N0 T) → GLN) (hu : ∀ x, ((u x : GLN) : Mat) ∈ Matrix.unitaryGroup (Fin N) ℂ)
    {α₁ η δ : ℝ}
    (H : ScalarHyp T (truncD T D B) α₁
      (Wf T (cfgX (truncD T D B))) η
      D δ)
    (hGp : Gp' T.toDomSeq U (Wf T U) D =
      SFCov.AdL0 T u *
        Gp' T.toDomSeq
          (cfgX (truncD T D B))
          (Wf T (cfgX (truncD T D B)))
          D * SFCov.AdL0 T (fun x => (u x)⁻¹))
    (hbond : ∀ μ z, z ∈ nearD T D →
      U μ z = (cfgX (truncD T D B)).gauge u μ z)
    (κ : Fin 4) (μ : Site (SequenceAverages.N0 T) → Mat) (y : Bp T) :
    nrmB T (Dfw 1 U κ (Gp' T.toDomSeq U (Wf T U)
        D μ)) y ≤
      Real.sqrt N * Cg T δ (Csc T N)
          (4 * N * (T.L : ℝ) ^ 4) α₁ *
        (T.L : ℝ) ^ (T.toDomSeq).sc y.1 *
        ∑ y' : Bp T,
          Real.exp (-(7 / 8 * δ * T.dF y.1 y'.1)) * nrmB T μ y' := by
  set Λ : Site (SequenceAverages.N0 T) → ℝ := fun z => if hz : z ∈ detB T.toDomSeq then nrmB T μ ⟨z, hz⟩ else 0
    with hΛd
  have hΛ0 : ∀ z, 0 ≤ Λ z := fun z => by
    simp only [hΛd]; split_ifs
    · exact nrmB_nonneg _ _
    · exact le_rfl
  have hK0 : 0 ≤ ∑ y' : Bp T, Real.exp (-(7 / 8 * δ * T.dF y.1 y'.1)) * nrmB T μ y' :=
    Finset.sum_nonneg fun _ _ => mul_nonneg (Real.exp_pos _).le (nrmB_nonneg _ _)
  have hCg0 : 0 ≤ Real.sqrt N * Cg T δ (Csc T N) (4 * N * (T.L : ℝ) ^ 4) α₁ *
      (T.L : ℝ) ^ (T.toDomSeq).sc y.1 := by
    have := (consts_nonneg H).2
    positivity
  refine nrmB_le_of (mul_nonneg hCg0 hK0) fun x hx => ?_
  by_cases hxN : x ∈ nearD T D
  · -- the frame
    have hval : Dfw 1 U κ (Gp' T.toDomSeq U (Wf T U) D μ) x =
        Ad (u x) (Dfw 1 (cfgX (truncD T D B)) κ
          (Gp' T.toDomSeq (cfgX (truncD T D B))
            (Wf T (cfgX (truncD T D B))) D
            (fun x' => Ad (u x')⁻¹ (μ x'))) x) := by
      rw [hGp]
      exact Dfw_gauge_at U _ u κ x (hbond κ x hxN) _
    refine Eq.trans_le (congrArg norm hval) ?_
    rw [SupportCont.opNorm_Ad_unitary (hu x)]
    have hbd : ∀ z ∈ detB T.toDomSeq, ∀ x' ∈ Blk T.toDomSeq ((T.toDomSeq).sc z) z,
        hs ((fun x' => Ad (u x')⁻¹ (μ x')) x') ≤ Λ z := fun z hz x' hx' => by
      show hs (Ad (u x')⁻¹ (μ x')) ≤ Λ z
      rw [SFBounds.hs_Ad_unitary (SupportCont.unitary_inv (hu x'))]
      simp only [hΛd, dif_pos hz]
      exact (hs_le_opNorm (Nat.pos_of_ne_zero (NeZero.ne N)) _).trans (norm_le_nrmB μ ⟨z, hz⟩ hx')
    refine (grad_frame H y.2 hx κ _ Λ hΛ0 hbd).trans (le_of_eq ?_)
    rw [← Finset.sum_coe_sort (detB T.toDomSeq), Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    simp only [hΛd, dif_pos z.2]
    ring
  · -- outside the neighbourhood of the Dirichlet domain the difference vanishes
    have hx0 : x ∉ D := fun h => hxN (mem_nearD_of_mem h)
    have hx1 : x + unit _ κ ∉ D := fun h =>
      hxN ⟨_, h, by have := SFBounds.dinf_add_unit' T x κ; rwa [Blocks.dinf_comm] at this⟩
    have e0 : Gp' T.toDomSeq U (Wf T U) D μ x = 0 := Gp'_out _ _ _ _ _ hx0
    have e1 : Gp' T.toDomSeq U (Wf T U) D μ (x + unit _ κ) = 0 :=
      Gp'_out _ _ _ _ _ hx1
    have h0 : Dfw (n := SequenceAverages.N0 T) 1 U κ
        (Gp' T.toDomSeq U (Wf T U) D μ) x = 0 := by
      simp only [Dfw, inv_one, one_smul]
      rw [e0, e1, sub_zero]
      simp [Ad]
    refine Eq.trans_le (congrArg norm h0) ?_
    rw [norm_zero]
    exact mul_nonneg hCg0 hK0

open scoped Classical in
set_option maxHeartbeats 3200000 in
/-- The scalar Green operator applied to a backward derivative on a clipped domain. -/
theorem Gp_clip_ker_Dbw [NeZero N] (T : SeqDom)
    (D : Set (Site (SequenceAverages.N0 T))) (U : Config N (SequenceAverages.N0 T)) (B : Fin 4 → Site (SequenceAverages.N0 T) → Mat)
    (u : Site (SequenceAverages.N0 T) → GLN) (hu : ∀ x, ((u x : GLN) : Mat) ∈ Matrix.unitaryGroup (Fin N) ℂ)
    {α₁ η δ : ℝ}
    (H : ScalarHyp T (truncD T D B) α₁
      (Wf T (cfgX (truncD T D B))) η
      D δ)
    (hGp : Gp' T.toDomSeq U (Wf T U) D =
      SFCov.AdL0 T u *
        Gp' T.toDomSeq
          (cfgX (truncD T D B))
          (Wf T (cfgX (truncD T D B)))
          D * SFCov.AdL0 T (fun x => (u x)⁻¹))
    (hbond : ∀ μ z, z ∈ nearD T D →
      U μ z = (cfgX (truncD T D B)).gauge u μ z)
    (ν : Fin 4) (μ : Site (SequenceAverages.N0 T) → Mat) (y : Bp T) :
    nrmB T (Gp' T.toDomSeq U (Wf T U)
        D (Dbw 1 U ν μ)) y ≤
      Real.sqrt N * Cv T δ (Csc T N)
          (4 * N * (T.L : ℝ) ^ 4) *
        (T.L : ℝ) ^ (T.toDomSeq).sc y.1 *
        ∑ y' : Bp T,
          Real.exp (-(7 / 8 * δ * T.dF y.1 y'.1)) * nrmB T μ y' := by
  set V := cfgX (truncD T D B) with hV
  set Λ : Site (SequenceAverages.N0 T) → ℝ := fun z => if hz : z ∈ detB T.toDomSeq then nrmB T μ ⟨z, hz⟩ else 0
    with hΛd
  have hΛ0 : ∀ z, 0 ≤ Λ z := fun z => by
    simp only [hΛd]; split_ifs
    · exact nrmB_nonneg _ _
    · exact le_rfl
  have hK0 : 0 ≤ ∑ y' : Bp T, Real.exp (-(7 / 8 * δ * T.dF y.1 y'.1)) * nrmB T μ y' :=
    Finset.sum_nonneg fun _ _ => mul_nonneg (Real.exp_pos _).le (nrmB_nonneg _ _)
  have hCv0 : 0 ≤ Real.sqrt N * Cv T δ (Csc T N) (4 * N * (T.L : ℝ) ^ 4) *
      (T.L : ℝ) ^ (T.toDomSeq).sc y.1 := by
    have := ScalarHyp.Cv_nonneg H
    positivity
  refine nrmB_le_of (mul_nonneg hCv0 hK0) fun x hx => ?_
  -- the source at `V` agrees with the transformed one on the Dirichlet domain
  have hsrc : piD D (SFCov.AdL0 T (fun x => (u x)⁻¹) (Dbw 1 U ν μ)) =
      piD D (Dbw 1 V ν (SFCov.AdL0 T (fun x => (u x)⁻¹) μ)) :=
    piD_congr' _ fun z hz => AdInv_Dbw (T := T) U V u ν z (hbond ν _ (mem_nearD_sub hz ν)) μ
  have key : Gp' T.toDomSeq V (Wf T V) D
        (SFCov.AdL0 T (fun x => (u x)⁻¹) (Dbw 1 U ν μ)) =
      Gp' T.toDomSeq V (Wf T V) D
        (Dbw 1 V ν (SFCov.AdL0 T (fun x => (u x)⁻¹) μ)) := by
    have h1 := cinv_P (P := piD D) (T := DeltaS T.toDomSeq V (Wf T V))
      (piD_idem _) (SFCov.AdL0 T (fun x => (u x)⁻¹) (Dbw 1 U ν μ))
    have h2 := cinv_P (P := piD D) (T := DeltaS T.toDomSeq V (Wf T V))
      (piD_idem _) (Dbw 1 V ν (SFCov.AdL0 T (fun x => (u x)⁻¹) μ))
    exact h1.symm.trans ((congrArg _ hsrc).trans h2)
  have hval : Gp' T.toDomSeq U (Wf T U) D (Dbw 1 U ν μ) x =
      Ad (u x) (Gp' T.toDomSeq V (Wf T V) D
        (SFCov.AdL0 T (fun x => (u x)⁻¹) (Dbw 1 U ν μ)) x) := by
    rw [hGp]; rfl
  rw [key] at hval
  refine Eq.trans_le (congrArg norm hval) ?_
  rw [SupportCont.opNorm_Ad_unitary (hu x)]
  have hbd : ∀ z ∈ detB T.toDomSeq, ∀ x' ∈ Blk T.toDomSeq ((T.toDomSeq).sc z) z,
      hs ((fun x' => Ad (u x')⁻¹ (μ x')) x') ≤ Λ z := fun z hz x' hx' => by
    show hs (Ad (u x')⁻¹ (μ x')) ≤ Λ z
    rw [SFBounds.hs_Ad_unitary (SupportCont.unitary_inv (hu x'))]
    simp only [hΛd, dif_pos hz]
    exact (hs_le_opNorm (Nat.pos_of_ne_zero (NeZero.ne N)) _).trans (norm_le_nrmB μ ⟨z, hz⟩ hx')
  refine (dstar_frame H y.2 hx ν _ Λ hΛ0 hbd).trans (le_of_eq ?_)
  rw [← Finset.sum_coe_sort (detB T.toDomSeq), Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  simp only [hΛd, dif_pos z.2]
  ring

set_option maxHeartbeats 3200000 in
/-- **The block bound of `D_κG'_□` at the walk configuration** on the blocks of the local sequence. -/
theorem GpT_ker_Dfw [NeZero N] (U : Config N (SequenceAverages.N0 S)) (B : Fin 4 → Site (SequenceAverages.N0 S) → Mat)
    (u : Site (SequenceAverages.N0 S) → GLN) (hu : ∀ x, ((u x : GLN) : Mat) ∈ Matrix.unitaryGroup (Fin N) ℂ)
    {α₁ η δ : ℝ}
    (H : ScalarHyp (cubeT hM hR hq hme heM) (truncD (cubeT hM hR hq hme heM) (cubeD (S := S) hM hR hq hme heM) B) α₁
      (Wf (cubeT hM hR hq hme heM) (cfgX (truncD (cubeT hM hR hq hme heM) (cubeD (S := S) hM hR hq hme heM) B))) η
      (cubeD (S := S) hM hR hq hme heM) δ)
    (hGp : Gp' (cubeT hM hR hq hme heM).toDomSeq U (Wf (cubeT hM hR hq hme heM) U) (cubeD (S := S) hM hR hq hme heM) =
      SFCov.AdL0 (cubeT hM hR hq hme heM) u *
        Gp' (cubeT hM hR hq hme heM).toDomSeq
          (cfgX (truncD (cubeT hM hR hq hme heM) (cubeD (S := S) hM hR hq hme heM) B))
          (Wf (cubeT hM hR hq hme heM) (cfgX (truncD (cubeT hM hR hq hme heM) (cubeD (S := S) hM hR hq hme heM) B)))
          (cubeD (S := S) hM hR hq hme heM) * SFCov.AdL0 (cubeT hM hR hq hme heM) (fun x => (u x)⁻¹))
    (hbond : ∀ μ z, z ∈ nearD (cubeT hM hR hq hme heM) (cubeD (S := S) hM hR hq hme heM) →
      U μ z = (cfgX (truncD (cubeT hM hR hq hme heM) (cubeD (S := S) hM hR hq hme heM) B)).gauge u μ z)
    (κ : Fin 4) (μ : Site (SequenceAverages.N0 (cubeT hM hR hq hme heM)) → Mat) (y : Bp (cubeT hM hR hq hme heM)) :
    nrmB (cubeT hM hR hq hme heM) (Dfw 1 U κ (Gp' (cubeT hM hR hq hme heM).toDomSeq U (Wf (cubeT hM hR hq hme heM) U)
        (cubeD (S := S) hM hR hq hme heM) μ)) y ≤
      Real.sqrt N * Cg (cubeT hM hR hq hme heM) δ (Csc (cubeT hM hR hq hme heM) N)
          (4 * N * ((cubeT hM hR hq hme heM).L : ℝ) ^ 4) α₁ *
        ((cubeT hM hR hq hme heM).L : ℝ) ^ ((cubeT hM hR hq hme heM).toDomSeq).sc y.1 *
        ∑ y' : Bp (cubeT hM hR hq hme heM),
          Real.exp (-(7 / 8 * δ * (cubeT hM hR hq hme heM).dF y.1 y'.1)) * nrmB (cubeT hM hR hq hme heM) μ y' :=
  Gp_clip_ker_Dfw (cubeT hM hR hq hme heM) (cubeD (S := S) hM hR hq hme heM)
    U B u hu H hGp hbond κ μ y

open scoped Classical in
set_option maxHeartbeats 3200000 in
/-- **The block bound of `G'_□D^*_ν` at the walk configuration** on the blocks of the local sequence. -/
theorem GpT_ker_Dbw [NeZero N] (U : Config N (SequenceAverages.N0 S)) (B : Fin 4 → Site (SequenceAverages.N0 S) → Mat)
    (u : Site (SequenceAverages.N0 S) → GLN) (hu : ∀ x, ((u x : GLN) : Mat) ∈ Matrix.unitaryGroup (Fin N) ℂ)
    {α₁ η δ : ℝ}
    (H : ScalarHyp (cubeT hM hR hq hme heM) (truncD (cubeT hM hR hq hme heM) (cubeD (S := S) hM hR hq hme heM) B) α₁
      (Wf (cubeT hM hR hq hme heM) (cfgX (truncD (cubeT hM hR hq hme heM) (cubeD (S := S) hM hR hq hme heM) B))) η
      (cubeD (S := S) hM hR hq hme heM) δ)
    (hGp : Gp' (cubeT hM hR hq hme heM).toDomSeq U (Wf (cubeT hM hR hq hme heM) U) (cubeD (S := S) hM hR hq hme heM) =
      SFCov.AdL0 (cubeT hM hR hq hme heM) u *
        Gp' (cubeT hM hR hq hme heM).toDomSeq
          (cfgX (truncD (cubeT hM hR hq hme heM) (cubeD (S := S) hM hR hq hme heM) B))
          (Wf (cubeT hM hR hq hme heM) (cfgX (truncD (cubeT hM hR hq hme heM) (cubeD (S := S) hM hR hq hme heM) B)))
          (cubeD (S := S) hM hR hq hme heM) * SFCov.AdL0 (cubeT hM hR hq hme heM) (fun x => (u x)⁻¹))
    (hbond : ∀ μ z, z ∈ nearD (cubeT hM hR hq hme heM) (cubeD (S := S) hM hR hq hme heM) →
      U μ z = (cfgX (truncD (cubeT hM hR hq hme heM) (cubeD (S := S) hM hR hq hme heM) B)).gauge u μ z)
    (ν : Fin 4) (μ : Site (SequenceAverages.N0 (cubeT hM hR hq hme heM)) → Mat) (y : Bp (cubeT hM hR hq hme heM)) :
    nrmB (cubeT hM hR hq hme heM) (Gp' (cubeT hM hR hq hme heM).toDomSeq U (Wf (cubeT hM hR hq hme heM) U)
        (cubeD (S := S) hM hR hq hme heM) (Dbw 1 U ν μ)) y ≤
      Real.sqrt N * Cv (cubeT hM hR hq hme heM) δ (Csc (cubeT hM hR hq hme heM) N)
          (4 * N * ((cubeT hM hR hq hme heM).L : ℝ) ^ 4) *
        ((cubeT hM hR hq hme heM).L : ℝ) ^ ((cubeT hM hR hq hme heM).toDomSeq).sc y.1 *
        ∑ y' : Bp (cubeT hM hR hq hme heM),
          Real.exp (-(7 / 8 * δ * (cubeT hM hR hq hme heM).dF y.1 y'.1)) * nrmB (cubeT hM hR hq hme heM) μ y' :=
  Gp_clip_ker_Dbw (cubeT hM hR hq hme heM) (cubeD (S := S) hM hR hq hme heM)
    U B u hu H hGp hbond ν μ y

end WalkLocal
end CoreLean

end
