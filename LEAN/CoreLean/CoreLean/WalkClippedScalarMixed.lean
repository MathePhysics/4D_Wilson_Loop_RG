import CoreLean.WalkScalarRemainderNorm
import CoreLean.WalkGpTKerD
import CoreLean.WalkUnitsL2SW2

/-! The mixed derivative of a scalar factor on a clipped cube. -/

namespace CoreLean.WalkLocal

open Lattices SmallFieldBlocks SmallFieldDecay SFBounds SFBox CompressedInverse

variable {N : ℕ} [NeZero N] {T : SeqDom}
local notation "Fine" => Site (SequenceAverages.N0 T)
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

omit [NeZero N] in
private theorem Dd_gauge_of_support (D : Set Fine) (U V : Config N (SequenceAverages.N0 T))
    (u : Fine → Matˣ) (hbond : ∀ μ z, z ∈ nearD T D → U μ z = V.gauge u μ z)
    (b : Bool) (κ : Fin 4) (w : Fine → Mat) (hw : ∀ x ∉ D, w x = 0) (x : Fine) :
    Dd b U κ (fun z => Ad (u z) (w z)) x = Ad (u x) (Dd b V κ w x) := by
  by_cases hx : x ∈ D
  · exact Dd_gauge_at b U V u κ x (hbond κ x (mem_nearD_of_mem hx))
      (hbond κ _ (mem_nearD_sub hx κ)) w
  by_cases hs : x + sh b κ ∈ D
  · cases b
    · have hsub : x - unit _ κ ∈ D := by simpa [sh, sub_eq_add_neg] using hs
      exact Dbw_gauge_at U V u κ x (hbond κ _ (mem_nearD_of_mem hsub)) w
    · have hnear : x ∈ nearD T D := ⟨_, hs, by
        rw [Blocks.dinf_comm]
        exact dinf_sh_le true κ x⟩
      exact Dfw_gauge_at U V u κ x (hbond κ x hnear) w
  have hv := Dd_congr_at b V κ (l' := 0) (hw x hx) (hw _ hs)
  have hu := Dd_congr_at b U κ (l := fun z => Ad (u z) (w z)) (l' := 0) (w := x)
    (show Ad (u x) (w x) = 0 by simp [hw x hx, Ad])
    (show Ad (u (x + sh b κ)) (w (x + sh b κ)) = 0 by simp [hw _ hs, Ad])
  rw [hu, hv]
  cases b <;> simp [Dd, Dfw, Dbw, Ad]

/-- The signed derivative on the source of a clipped Green factor
agrees in the frame after the input is restricted to the domain. -/
theorem clipped_scalar_source_in_frame (D : Set Fine)
    (U : Config N (SequenceAverages.N0 T)) {α δ : ℝ} (F : ClippedScalarFrame T D U α δ)
    (hbond : ∀ μ z, z ∈ nearD T D →
      U μ z = (cfgX (truncD T D F.field)).gauge F.gauge μ z)
    (h : Fine → ℝ) (b : Bool) (ν : Fin 4) (f : Fine → Mat) :
    let V := cfgX (truncD T D F.field)
    let A := SFCov.AdL0 T (fun z => (F.gauge z)⁻¹)
    let G := Gp' T.toDomSeq V (Wf T V) D
    G (hmul h (A (Dd b U ν f))) = G (hmul h (Dd b V ν (A f))) := by
  dsimp only
  let V := cfgX (truncD T D F.field)
  let u := F.gauge
  let A := SFCov.AdL0 T (fun z => (u z)⁻¹)
  let G := Gp' T.toDomSeq V (Wf T V) D
  let a := A (Dd b U ν f)
  let a' := Dd b V ν (A f)
  have hsrc : piD D (hmul h a) = piD D (hmul h a') := by
    apply piD_congr'
    intro z hz
    exact congrArg (fun Z : Mat => (h z : ℂ) • Z)
      (AdInv_Dd (T := T) b U V u ν z (hbond ν z (mem_nearD_of_mem hz))
        (hbond ν _ (mem_nearD_sub hz ν)) f)
  have hG (w : Fine → Mat) : G (piD D w) = G w := cinv_P (piD_idem D) w
  exact (hG (hmul h a)).symm.trans ((congrArg G hsrc).trans (hG (hmul h a')))

/-- The output derivative of the clipped scalar factor transforms
in the frame, including at the boundary stencil. -/
theorem clipped_scalar_factor_Dd_gauge (D : Set Fine)
    (U : Config N (SequenceAverages.N0 T)) {α δ : ℝ} (F : ClippedScalarFrame T D U α δ)
    (hbond : ∀ μ z, z ∈ nearD T D →
      U μ z = (cfgX (truncD T D F.field)).gauge F.gauge μ z)
    (h : Fine → ℝ) (b : Bool) (κ : Fin 4) (f : Fine → Mat) (x : Fine) :
    let V := cfgX (truncD T D F.field)
    let v := SFCov.AdL0 T (fun z => (F.gauge z)⁻¹) f
    Dd b U κ (FL T U (Wf T U) D h f) x =
      Ad (F.gauge x) (Dd b V κ (FL T V (Wf T V) D h v) x) := by
  dsimp only
  let V := cfgX (truncD T D F.field)
  let u := F.gauge
  rw [FL_gauge D U V u F.inverse_cov h f]
  exact Dd_gauge_of_support D U V u hbond b κ _ (fun z hz => by
    rw [FL_apply]
    unfold hmul
    rw [Gp'_out _ _ _ _ _ hz, smul_zero]) x

/-- The mixed scalar factor transforms in the frame with either sign
at either end. -/
theorem clipped_scalar_mixed_factor_gauge (D : Set Fine)
    (U : Config N (SequenceAverages.N0 T)) {α δ : ℝ} (F : ClippedScalarFrame T D U α δ)
    (hbond : ∀ μ z, z ∈ nearD T D →
      U μ z = (cfgX (truncD T D F.field)).gauge F.gauge μ z)
    (h : Fine → ℝ) (b : Bool) (κ : Fin 4) (b' : Bool) (ν : Fin 4) (f : Fine → Mat) (x : Fine) :
    let V := cfgX (truncD T D F.field)
    let v := SFCov.AdL0 T (fun z => (F.gauge z)⁻¹) f
    Dd b U κ (FL T U (Wf T U) D h (Dd b' U ν f)) x =
      Ad (F.gauge x) (Dd b V κ (FL T V (Wf T V) D h (Dd b' V ν v)) x) := by
  dsimp only
  rw [clipped_scalar_factor_Dd_gauge D U F hbond h b κ (Dd b' U ν f) x]
  simp only [FL_apply]
  exact congrArg (fun w => Ad (F.gauge x)
    (Dd b (cfgX (truncD T D F.field)) κ (hmul h w) x))
    (clipped_scalar_source_in_frame D U F hbond h b' ν f)

set_option maxHeartbeats 2400000 in
/-- The mixed local factor has the small-field L² estimate on the
actual clipped domain. The cutoff may meet its boundary. -/
theorem clipped_scalar_mixed_factor_L2 (D : Set Fine)
    (U : Config N (SequenceAverages.N0 T)) {α δ : ℝ} (F : ClippedScalarFrame T D U α δ)
    (hbond : ∀ μ z, z ∈ nearD T D →
      U μ z = (cfgX (truncD T D F.field)).gauge F.gauge μ z)
    (h : Fine → ℝ) (hh : ∀ z, |h z| ≤ 1) {m : ℝ}
    (hm : ∀ μ z, |h (z + unit _ μ) - h z| ≤ m ∧ |h (z - unit _ μ) - h z| ≤ m)
    (b : Bool) (κ : Fin 4) (b' : Bool) (ν : Fin 4)
    {y y' : Fine} (hy : y ∈ detB T.toDomSeq) (hy' : y' ∈ detB T.toDomSeq)
    (g : Fine → ℝ) {B : ℝ} (hB : 0 ≤ B)
    (hg : ∀ x, x ∉ Blk T.toDomSeq (T.toDomSeq.sc y) y → g x = 0) (hgB : ∀ x, |g x| ≤ B)
    {f : Fine → Mat} (hf : ∀ x, x ∉ Blk T.toDomSeq (T.toDomSeq.sc y') y' → f x = 0) :
    Real.sqrt (∑ x, hs2 (hmul g (Dd b U κ (FL T U (Wf T U) D h (Dd b' U ν f))) x)) ≤
      B * (Real.exp (2 * δ) * (Real.exp (δ * (T.L + 2)) * Real.exp (-(δ * T.dF y y')))) *
        ((12 * T.L + m * (T.L : ℝ) ^ T.toDomSeq.sc y) *
          (4 * Csc T N * (1 + m * (T.L : ℝ) ^ 2 * (T.L : ℝ) ^ T.toDomSeq.sc y'))) *
        Real.sqrt (∑ x, hs2 (f x)) := by
  let V := cfgX (truncD T D F.field)
  let v := SFCov.AdL0 T (fun z => (F.gauge z)⁻¹) f
  have hv : ∀ x, x ∉ Blk T.toDomSeq (T.toDomSeq.sc y') y' → v x = 0 := by
    intro x hx
    simp [v, SFCov.AdL0_apply, hf x hx, Ad]
  have hin : (∑ x, hs2 (v x)) = ∑ x, hs2 (f x) := by
    apply Finset.sum_congr rfl
    intro x _
    rw [← hs_sq, ← hs_sq]
    exact congrArg (· ^ 2) (hs_Ad_unitary (SupportCont.unitary_inv (F.unitary x)) (f x))
  have hout : (∑ x, hs2 (hmul g (Dd b U κ (FL T U (Wf T U) D h (Dd b' U ν f))) x)) =
      ∑ x, hs2 (hmul g (Dd b V κ (FL T V (Wf T V) D h (Dd b' V ν v))) x) := by
    apply Finset.sum_congr rfl
    intro x _
    rw [hmul, clipped_scalar_mixed_factor_gauge D U F hbond h b κ b' ν f x, ← Ad_smul,
      ← hs_sq, ← hs_sq, hs_Ad_unitary (F.unitary x)]
    rfl
  rw [hout, ← hin]
  exact L2_DFD F.estimate h hh hm b κ b' ν hy hy' g hB hg hgB hv

section Walk

open WalkBridge PartitionUnity

variable {S : SeqDom} (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R)
variable {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)
variable {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD)

local notation "Ambient" => Site (SequenceAverages.N0 S)
set_option quotPrecheck false in
local notation "Cube" => (WalkBridge.toScales S hM hR).Idx

set_option maxHeartbeats 3600000 in
/-- The one-cube retained scalar walk satisfies the mixed L² estimate
at the scales and distance of the given sequence. -/
theorem scalar_dirichlet_walk_single_mixed_L2 (U : Config N (SequenceAverages.N0 S))
    (hM₃ : 3 ≤ S.mM) {q : Cube} (hq : (toDomainsDirichlet S hM hR hD).InD q)
    {α δ C : ℝ} (hC : 0 ≤ C) (hLip : ∀ a b, |prof a - prof b| ≤ C * |a - b|)
    (F : ClippedScalarFrame (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM)
      (scalarCubeDir (S := S) hM hR hme heM hD q) U α δ)
    (hbond : let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
      let D := scalarCubeDir (S := S) hM hR hme heM hD q
      ∀ μ z, z ∈ nearD T D → U μ z = (cfgX (truncD T D F.field)).gauge F.gauge μ z)
    (b : Bool) (κ : Fin 4) (b' : Bool) (ν : Fin 4)
    {y y' : Ambient} (hy : y ∈ ptsQ hM hR (q := q)) (hy' : y' ∈ ptsQ hM hR (q := q))
    (g : Ambient → ℝ) {B : ℝ} (hB : 0 ≤ B)
    (hg : ∀ x, x ∉ Blk S.toDomSeq (S.toDomSeq.sc y) y → g x = 0)
    (hgB : ∀ x, |g x| ≤ B) {f : Ambient → Mat}
    (hf : ∀ x, x ∉ Blk S.toDomSeq (S.toDomSeq.sc y') y' → f x = 0) :
    let H := hCDir (N := N) S hM hR hD q
    let K := cinv (piD (scalarCubeDir (S := S) hM hR hme heM hD q))
      (scalarCubeOp hM hR hme heM hD U q)
    Real.sqrt (∑ x, hs2 (hmul g (Dd b U κ ((H * K * H) (Dd b' U ν f))) x)) ≤
      B * Csc S N * Real.exp (2 * δ) * Real.exp (δ * (S.L + 2)) * KDFD S C *
        Real.exp (-(δ * S.dF y y')) * Real.sqrt (∑ x, hs2 (f x)) := by
  dsimp only
  let hqt := inD_of_inDdir S hM hR hD hq
  let T := cubeT hM hR hqt hme heM
  let D : Set Ambient := scalarCubeDir (S := S) hM hR hme heM hD q
  let h := hWDir S hM hR hD q
  let H := hCDir (N := N) S hM hR hD q
  let K := cinv (piD D) (scalarCubeOp hM hR hme heM hD U q)
  let m := mh1 hM hR (q := q) C
  have hTL : T.L = S.L := rfl
  have hK : K = Gp' T.toDomSeq U (Wf T U) D := by
    simp only [K, scalarCubeOp, dite_eq_left hq]
    rfl
  have hF : H * K * H = FL T U (Wf T U) D h := by rw [hK]; rfl
  have hh (z : Ambient) : |h z| ≤ 1 := by
    obtain ⟨h₀, h₁⟩ := (toDomainsDirichlet S hM hR hD).pu_mem q (lift S z)
    exact (abs_of_nonneg h₀).trans_le h₁
  obtain ⟨hyT, hsy⟩ := ptsQ_T hM hR hqt hme heM hM₃ hy
  obtain ⟨hy'T, hsy'⟩ := ptsQ_T hM hR hqt hme heM hM₃ hy'
  have hvg := clipped_scalar_mixed_factor_L2 (T := T) D U F hbond h hh
    (m := m) (fun i z => dir_cutoff_first hM hR hD hC hLip q z i)
    b κ b' ν hyT hy'T g hB (by rw [show T.toDomSeq.sc y = _ from hsy]; exact hg) hgB
    (f := f) (by rw [show T.toDomSeq.sc y' = _ from hsy']; exact hf)
  change Real.sqrt (∑ x, hs2 (hmul g (Dd b U κ ((H * K * H) (Dd b' U ν f))) x)) ≤ _
  rw [hF]
  refine hvg.trans ?_
  rw [hsy, hsy', hTL, show Csc T N = Csc S N from rfl]
  let k := (776 * max C 3 * S.L + 3) * S.L / (S.L : ℝ) ^ S.mM
  have hk₁ : m * (S.L : ℝ) ^ S.toDomSeq.sc y ≤ k :=
    mh1_le hM hR q C (ptsQ_scale hM hR hqt hM₃ hy).2
  have hk₂ : m * (S.L : ℝ) ^ S.toDomSeq.sc y' ≤ k :=
    mh1_le hM hR q C (ptsQ_scale hM hR hqt hM₃ hy').2
  have hm₀ : 0 ≤ m := (abs_nonneg _).trans (dir_cutoff_first hM hR hD hC hLip q y 0).1
  have hδ := F.estimate.hδ0.le
  have hdist : S.dF y y' ≤ T.dF y y' :=
    dF_cube_ge hM hR hme heM hqt (r := 0) (by norm_num) y y'
  have hE : Real.exp (-(δ * T.dF y y')) ≤ Real.exp (-(δ * S.dF y y')) :=
    Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_left hdist hδ))
  have hCsc : 0 ≤ Csc S N := by unfold Csc; positivity
  calc
    _ ≤ B * (Real.exp (2 * δ) * (Real.exp (δ * (S.L + 2)) * Real.exp (-(δ * S.dF y y')))) *
          ((12 * S.L + k) * (4 * Csc S N * (1 + (S.L : ℝ) ^ 2 * k))) *
          Real.sqrt (∑ x, hs2 (f x)) := by
        have h₂ : m * (S.L : ℝ) ^ 2 * (S.L : ℝ) ^ S.toDomSeq.sc y' ≤ (S.L : ℝ) ^ 2 * k := by
          rw [mul_comm m, mul_assoc]
          exact mul_le_mul_of_nonneg_left hk₂ (by positivity)
        have hcoef₁ : 12 * (S.L : ℝ) + m * (S.L : ℝ) ^ S.toDomSeq.sc y ≤ 12 * S.L + k := by
          linarith only [hk₁]
        have hcoef₂ := mul_le_mul_of_nonneg_left
          (show 1 + m * (S.L : ℝ) ^ 2 * (S.L : ℝ) ^ S.toDomSeq.sc y' ≤
            1 + (S.L : ℝ) ^ 2 * k by linarith only [h₂])
          (show 0 ≤ 4 * Csc S N by positivity)
        have hcoef := mul_le_mul hcoef₁ hcoef₂ (by positivity)
          ((by positivity : 0 ≤ 12 * (S.L : ℝ) + m * (S.L : ℝ) ^ S.toDomSeq.sc y).trans hcoef₁)
        have hexp := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hE (Real.exp_pos (δ * (S.L + 2))).le)
          (Real.exp_pos (2 * δ)).le
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul (mul_le_mul_of_nonneg_left hexp hB) hcoef (by positivity) (by positivity))
          (Real.sqrt_nonneg _)
    _ = _ := by unfold KDFD KFD2 k; ring

set_option maxHeartbeats 3600000 in
/-- The differentiated first scalar factor gains one spacing in the
weighted block L² norm. -/
theorem scalar_dirichlet_walk_first_Dd_L2 (U : Config N (SequenceAverages.N0 S))
    (hM₃ : 3 ≤ S.mM) {q : Cube} (hq : (toDomainsDirichlet S hM hR hD).InD q)
    {α δ C : ℝ} (hC : 0 ≤ C) (hLip : ∀ a b, |prof a - prof b| ≤ C * |a - b|)
    (F : ClippedScalarFrame (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM)
      (scalarCubeDir (S := S) hM hR hme heM hD q) U α δ)
    (hbond : let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
      let D := scalarCubeDir (S := S) hM hR hme heM hD q
      ∀ μ z, z ∈ nearD T D → U μ z = (cfgX (truncD T D F.field)).gauge F.gauge μ z)
    (b : Bool) (κ : Fin 4)
    {y y' : Ambient} (hy : y ∈ ptsQ hM hR (q := q)) (hy' : y' ∈ ptsQ hM hR (q := q))
    (g : Ambient → ℝ) {B : ℝ} (hB : 0 ≤ B)
    (hg : ∀ x, x ∉ Blk S.toDomSeq (S.toDomSeq.sc y) y → g x = 0)
    (hgB : ∀ x, |g x| ≤ B) {f : Ambient → Mat}
    (hf : ∀ x, x ∉ Blk S.toDomSeq (S.toDomSeq.sc y') y' → f x = 0) :
    let H := hCDir (N := N) S hM hR hD q
    let K := cinv (piD (scalarCubeDir (S := S) hM hR hme heM hD q))
      (scalarCubeOp hM hR hme heM hD U q)
    let k := (776 * max C 3 * S.L + 3) * S.L / (S.L : ℝ) ^ S.mM
    Real.sqrt (∑ x, hs2 (hmul g (Dd b U κ ((H * K * H) f)) x)) ≤
      (12 * S.L + k) * (Real.exp (2 * δ) * Real.exp (-(δ * S.dF y y')) * B) *
        (Csc S N * Real.exp (2 * δ) *
          ((S.L : ℝ) ^ S.toDomSeq.sc y' * Real.sqrt (∑ x, hs2 (f x)))) := by
  dsimp only
  let hqt := inD_of_inDdir S hM hR hD hq
  let T := cubeT hM hR hqt hme heM
  let D : Set Ambient := scalarCubeDir (S := S) hM hR hme heM hD q
  let h := hWDir S hM hR hD q
  let H := hCDir (N := N) S hM hR hD q
  let K := cinv (piD D) (scalarCubeOp hM hR hme heM hD U q)
  let V := cfgX (truncD T D F.field)
  let v := SFCov.AdL0 T (fun z => (F.gauge z)⁻¹) f
  let m := mh1 hM hR (q := q) C
  have hTL : T.L = S.L := rfl
  have hK : K = Gp' T.toDomSeq U (Wf T U) D := by
    simp only [K, scalarCubeOp, dite_eq_left hq]
    rfl
  have hF : H * K * H = FL T U (Wf T U) D h := by rw [hK]; rfl
  have hh (z : Ambient) : |h z| ≤ 1 := by
    obtain ⟨h₀, h₁⟩ := (toDomainsDirichlet S hM hR hD).pu_mem q (lift S z)
    exact (abs_of_nonneg h₀).trans_le h₁
  obtain ⟨hyT, hsy⟩ := ptsQ_T hM hR hqt hme heM hM₃ hy
  obtain ⟨hy'T, hsy'⟩ := ptsQ_T hM hR hqt hme heM hM₃ hy'
  change T.toDomSeq.sc y = _ at hsy
  change T.toDomSeq.sc y' = _ at hsy'
  have hv (x : Ambient) (hx : x ∉ Blk T.toDomSeq (T.toDomSeq.sc y') y') : v x = 0 := by
    rw [hsy'] at hx
    change Ad (F.gauge x)⁻¹ (f x) = 0
    simp [hf x hx, Ad]
  have hin : (∑ x, hs2 (v x)) = ∑ x, hs2 (f x) :=
    Finset.sum_congr rfl fun x _ => hs2_Ad_unitary (SupportCont.unitary_inv (F.unitary x)) (f x)
  have hout : (∑ x, hs2 (hmul g (Dd b U κ ((H * K * H) f)) x)) =
      ∑ x, hs2 (hmul g (Dd b V κ (FL T V (Wf T V) D h v)) x) := by
    rw [hF]
    apply Finset.sum_congr rfl
    intro x _
    have hval := clipped_scalar_factor_Dd_gauge (T := T) D U F hbond h b κ f x
    change hs2 ((g x : ℂ) • Dd b U κ (FL T U (Wf T U) D h f) x) =
      hs2 ((g x : ℂ) • Dd b V κ (FL T V (Wf T V) D h v) x)
    calc
      _ = hs2 ((g x : ℂ) • Ad (F.gauge x) (Dd b V κ (FL T V (Wf T V) D h v) x)) :=
        congrArg (fun A : Mat => hs2 ((g x : ℂ) • A)) hval
      _ = _ := by rw [← Ad_smul, hs2_Ad_unitary (F.unitary x)]
  have hb := L2_DF (T := T) F.estimate h hh (m1 := m)
    (fun i z => dir_cutoff_first hM hR hD hC hLip q z i) b κ hyT hy'T
    g hB (by rw [hsy]; exact hg) hgB (lam := v) hv
  change Real.sqrt (∑ x, hs2 (hmul g (Dd b U κ ((H * K * H) f)) x)) ≤ _
  rw [hout]
  refine hb.trans ?_
  rw [hin, hsy, hsy', hTL, show Csc T N = Csc S N from rfl]
  have hm₀ : 0 ≤ m := (abs_nonneg _).trans (dir_cutoff_first hM hR hD hC hLip q y 0).1
  have hCsc : 0 ≤ Csc S N := by unfold Csc; positivity
  have hk := mh1_le hM hR q C (ptsQ_scale hM hR hqt hM₃ hy).2
  have hd := dF_cube_ge hM hR hme heM hqt (r := 0) (by norm_num) y y'
  have he := Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_left hd F.estimate.hδ0.le))
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul (by linarith only [hk])
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he (Real.exp_pos (2 * δ)).le) hB)
      (by positivity) (by positivity)) (by positivity)

end Walk

end CoreLean.WalkLocal
