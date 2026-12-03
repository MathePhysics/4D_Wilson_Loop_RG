import CoreLean.WalkScalarDirichletCovariance
import CoreLean.SFAnalyticGp
import CoreLean.WalkTermProps
import CoreLean.CloseTransports

/-! Analyticity of scalar operators and the local factors of a retained walk. -/

namespace CoreLean.WalkLocal

open Lattices WalkBridge PartitionUnity SmallFieldBlocks SmallFieldDecay
  SFBounds SFAnalytic SFBox RelativeAverage CompressedInverse
open scoped Matrix.Norms.L2Operator
open Filter Topology

variable {N : ℕ} [NeZero N]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

set_option maxHeartbeats 2600000 in
-- The matrix-valued links and the transports appear in finite sums.
/-- The scalar operator is analytic where the links and the averaging
transports used in its blocks are analytic. -/
theorem scalar_delta_analyticAt_of_links (S : SeqDom)
    (U : E → Config N (SequenceAverages.N0 S))
    (W : E → Site (SequenceAverages.N0 S) → Site (SequenceAverages.N0 S) → Matˣ)
    (p₀ : E)
    (hU : ∀ μ x, AnalyticAt ℂ (fun p => (U p μ x : Mat)) p₀)
    (hW : ∀ y ∈ detB S.toDomSeq, ∀ x ∈ Blk S.toDomSeq (S.toDomSeq.sc y) y,
      AnalyticAt ℂ (fun p => (W p y x : Mat)) p₀) :
    AnalyticAt ℂ (fun p => eclm (DeltaS S.toDomSeq (U p) (W p))) p₀ := by
  apply eclm_analyticAt
  intro f
  apply SFBounds.pi_analyticAt
  intro x
  have he (p : E) : DeltaS S.toDomSeq (U p) (W p) f x =
      Lap 1 (U p) f x + Ncon S.toDomSeq (W p) f x := by
    rw [DeltaS_eq, Pi.add_apply, ← LapL_apply S (U p)]
    rfl
  simp only [he]
  apply AnalyticAt.add
  · have hfw (μ : Fin 4) (z : Site (SequenceAverages.N0 S)) :
        AnalyticAt ℂ (fun p => Dfw 1 (U p) μ f z) p₀ := by
      simp only [Dfw, _root_.inv_one, one_smul]
      exact (SFBounds.Ad_analyticAt (hU μ z) analyticAt_const).sub analyticAt_const
    unfold Lap
    refine Finset.analyticAt_fun_sum _ fun μ _ => ?_
    have hlink (p : E) : (U p).val ⟨x, μ, false⟩ = (U p μ (x - unit _ μ))⁻¹ := rfl
    simp only [Dbw, hlink, _root_.inv_one, one_smul]
    exact (SFBounds.Ad_analyticAt (inv_analyticAt (hU μ (x - unit _ μ))) (hfw μ _)).sub (hfw μ x)
  · let y := bc S.toDomSeq x
    have hy : y ∈ detB S.toDomSeq := bc_mem_detB S x
    have hx : x ∈ Blk S.toDomSeq (S.toDomSeq.sc y) y := mem_blk_bc S x
    have hw (p : E) := avgW_blk S.toDomSeq (W p) hy f
    have ha : AnalyticAt ℂ (fun p => avgW S.toDomSeq (W p) y f) p₀ := by
      simp only [hw]
      refine AnalyticAt.fun_const_smul (Finset.analyticAt_fun_sum _ fun z hz => ?_)
      exact SFBounds.Ad_analyticAt (hW y hy z hz) analyticAt_const
    change AnalyticAt ℂ (fun p => _ • Ad (W p y x)⁻¹ (avgW S.toDomSeq (W p) y f)) p₀
    exact (SFBounds.Ad_analyticAt (inv_analyticAt (hW y hy x hx)) ha).fun_const_smul

variable {S : SeqDom}
variable (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R)
variable {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)
variable {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD)

local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Form" => Fine → Mat
local notation "Op" => Module.End ℂ Form
set_option quotPrecheck false in
local notation "Cube" => (WalkBridge.toScales S hM hR).Idx

set_option maxHeartbeats 2800000 in
-- The global commutator is restricted to the sites where its cutoff stencil can contribute.
/-- The retained commutator factor is the local commutator restricted
to its output blocks. -/
theorem scalar_dirichlet_commutator_local_expression (U : Config N (SequenceAverages.N0 S))
    (hM₃ : 3 ≤ S.mM) {q : Cube} (hq : (toDomainsDirichlet S hM hR hD).InD q) :
    let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
    let P : Op := piD (S.ef ⁻¹' ΩD)
    let Q : Op := piD {x | S.ef x ∈ ΩD ∧ bc S.toDomSeq x ∈ ptsQ hM hR (q := q)}
    let H := hCDir (N := N) S hM hR hD q
    let K := cinv (piD (scalarCubeDir (S := S) hM hR hme heM hD q))
      (scalarCubeOp hM hR hme heM hD U q)
    P * (WalksG.Kp (DeltaS S.toDomSeq U (Wf S U)) H * K * H) =
      Q * (WalksG.Kp (show Op from DeltaS T.toDomSeq U (Wf T U)) H * K * H) := by
  classical
  dsimp only
  let hqt := inD_of_inDdir S hM hR hD hq
  let spec := cubeLoc hM hR hme heM (r := 0) hqt
  let T := cubeT hM hR hqt hme heM
  let h := hWDir S hM hR hD q
  let H := hCDir (N := N) S hM hR hD q
  let K := cinv (piD (scalarCubeDir (S := S) hM hR hme heM hD q))
    (scalarCubeOp hM hR hme heM hD U q)
  apply LinearMap.ext
  intro f
  funext x
  let w := K (H f)
  change piD (S.ef ⁻¹' ΩD) (fun z => commE S.toDomSeq U (Wf S U) h z w) x =
    piD {x | S.ef x ∈ ΩD ∧ bc S.toDomSeq x ∈ ptsQ hM hR (q := q)}
      (fun z => commE T.toDomSeq U (Wf T U) h z w) x
  rw [piD_apply, piD_apply]
  by_cases hR_x : S.ef x ∈ ΩD
  · have hk : x ∈ S.ef ⁻¹' ΩD := hR_x
    rw [ite_eq_left hk]
    by_cases hQ : bc S.toDomSeq x ∈ ptsQ hM hR (q := q)
    · have hm : x ∈ {x | S.ef x ∈ ΩD ∧ bc S.toDomSeq x ∈ ptsQ hM hR (q := q)} := ⟨hR_x, hQ⟩
      rw [ite_eq_left hm]
      have hsc : spec.toSeqDom.toDomSeq.sc x = S.toDomSeq.sc x :=
        sc_local_eq spec fun n => agree hR hme heM (by norm_num)
          (isWalkCube_of_InD hM hR hqt) x
          ((near_of_ptsQ hM hR hqt hM₃ hQ rfl).trans
            (by push_cast; linarith [sM_pos (S := S) q.1])) n
      exact commE_local spec U h hsc w
    · rw [ite_eq_right (show x ∉ {x | S.ef x ∈ ΩD ∧ bc S.toDomSeq x ∈ ptsQ hM hR (q := q)} from
        fun hx => hQ hx.2)]
      exact dirichlet_scalar_commutator_vanish hM hR hD U q w x hQ
  · have hn : x ∉ S.ef ⁻¹' ΩD := hR_x
    have hn' : x ∉ {x | S.ef x ∈ ΩD ∧ bc S.toDomSeq x ∈ ptsQ hM hR (q := q)} := fun hx => hR_x hx.1
    rw [ite_eq_right hn, ite_eq_right hn']

omit [NeZero N] [NormedSpace ℂ E] in
set_option maxHeartbeats 2900000 in
-- One uniform neighbourhood controls the finitely many values and difference stencils.
private theorem regFieldOn_eventually_of_continuous (T : SeqDom)
    (D : Set (Site (SequenceAverages.N0 T))) (Y : E → Form1 N (SequenceAverages.N0 T)) (p₀ : E)
    {a b : ℝ} (hab : a < b) (hY : ∀ μ x, ContinuousAt (fun p => Y p μ x) p₀)
    (h₀ : RegFieldOn T D (Y p₀) a) : ∀ᶠ p in 𝓝 p₀, RegFieldOn T D (Y p) b := by
  have hL : (0 : ℝ) < T.L := by exact_mod_cast T.Lpos
  have hL₁ : (1 : ℝ) ≤ T.L := by exact_mod_cast T.Lpos
  let θ := (b - a) / (2 * (T.L : ℝ) ^ (2 * T.k))
  have hθ : 0 < θ := div_pos (sub_pos.mpr hab) (by positivity)
  have hClose : ∀ᶠ p in 𝓝 p₀, ∀ μ x, ‖Y p μ x - Y p₀ μ x‖ < θ := by
    refine Filter.eventually_all.2 fun μ => Filter.eventually_all.2 fun x => ?_
    have hball := (hY μ x).eventually (Metric.ball_mem_nhds (Y p₀ μ x) hθ)
    simpa only [Metric.mem_ball, dist_eq_norm] using hball
  have hθi (i : ℕ) (hi : i ≤ 2 * T.k) : 2 * θ ≤ (b - a) * ((T.L : ℝ) ^ i)⁻¹ := by
    have hd := pow_le_pow_right₀ hL₁ hi
    have hInv : ((T.L : ℝ) ^ (2 * T.k))⁻¹ ≤ ((T.L : ℝ) ^ i)⁻¹ :=
      inv_anti₀ (pow_pos hL _) hd
    calc
      _ = (b - a) * ((T.L : ℝ) ^ (2 * T.k))⁻¹ := by dsimp only [θ]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hInv (sub_nonneg.mpr hab.le)
  have hscale (i : ℕ) (x : Site (SequenceAverages.N0 T)) (hx : T.ef x ∈ T.Ω i) : i ≤ T.k :=
    (((T.toDomSeq.mem_iff x i).1 (T.mem_toDomSeq_Ω.2 hx)).trans (T.toDomSeq.sc_le x))
  filter_upwards [hClose] with p hp
  constructor
  · intro i x μ hx hxi hxi'
    have hr := h₀.hA i x μ hx hxi hxi'
    have hd := hθi i (by have := hscale i x hxi; omega)
    have hv : ‖Y p μ x‖ ≤ ‖Y p₀ μ x‖ + ‖Y p μ x - Y p₀ μ x‖ := by
      rw [add_comm]
      exact norm_le_norm_sub_add _ _
    linarith only [hv, hr, hd, hp μ x, hθ]
  · intro i x μ ν hx hx' hxi hxi'
    have hr := h₀.hdA i x μ ν hx hx' hxi hxi'
    have hd := hθi (2 * i) (by have := hscale i x hxi; omega)
    have hh : Y p μ (x + unit _ ν) - Y p μ x =
        ((Y p μ (x + unit _ ν) - Y p₀ μ (x + unit _ ν)) +
          (Y p₀ μ (x + unit _ ν) - Y p₀ μ x)) - (Y p μ x - Y p₀ μ x) := by abel
    rw [hh]
    refine (norm_sub_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans ?_)
    linarith only [hr, hd, hp μ x, hp μ (x + unit _ ν)]

omit [NeZero N] in
set_option maxHeartbeats 4100000 in
-- The local logarithm is the BCH chart applied after undoing the fixed unitary gauge.
/-- Represent a relative holomorphic perturbation of a configuration
in the fixed small-field chart of its clipped cube. -/
private theorem clipped_relative_chart (G : GaugeGroup N) (hGc : IsClosed G.mats)
    (hG : G.LieInput) (hconn : IsConnected (G.carrier : Set Matˣ))
    (T : SeqDom) (D : Set (Site (SequenceAverages.N0 T)))
    (U₀ : Config N (SequenceAverages.N0 T))
    (B : Form1 N (SequenceAverages.N0 T))
    (u : Site (SequenceAverages.N0 T) → Matˣ) (hu : ∀ x, u x ∈ G.carrier)
    (hU₀ : ∀ μ x, x ∈ nearD T D → U₀ μ x = (SFBox.cfgX B).gauge u μ x)
    (hB : ∀ μ x, x ∈ nearD T D → ‖B μ x‖ ≤ 1 / 20)
    (hBc : ∀ μ x, B μ x ∈ G.lieC)
    (A : E → Form1 N (SequenceAverages.N0 T)) (p₀ : E) (hA₀ : A p₀ = 0)
    (hA : ∀ μ x, AnalyticAt ℂ (fun p => A p μ x) p₀)
    (hAc : ∀ p μ x, A p μ x ∈ G.lieC) :
    ∃ X : E → Form1 N (SequenceAverages.N0 T),
      X p₀ = truncD T D B ∧ (∀ μ x, AnalyticAt ℂ (fun p => X p μ x) p₀) ∧
      ∀ᶠ p in 𝓝 p₀, (∀ μ x, X p μ x ∈ G.lieC) ∧
        ∀ μ x, x ∈ nearD T D →
          expU (Complex.I • A p μ x) * U₀ μ x = (SFBox.cfgX (X p)).gauge u μ x := by
  classical
  let Y (p : E) (μ : Fin 4) (x : Site (SequenceAverages.N0 T)) := Ad (u x)⁻¹ (A p μ x)
  let X (p : E) (μ : Fin 4) (x : Site (SequenceAverages.N0 T)) :=
    if x ∈ nearD T D then psi (Y p μ x) (B μ x) else 0
  have hY₀ (μ : Fin 4) (x : Site (SequenceAverages.N0 T)) : Y p₀ μ x = 0 := by
    simp [Y, hA₀, Ad]
  have hY (μ : Fin 4) (x : Site (SequenceAverages.N0 T)) :
      AnalyticAt ℂ (fun p => Y p μ x) p₀ :=
    SFBounds.Ad_analyticAt (W := fun _ => (u x)⁻¹) analyticAt_const (hA μ x)
  have hlog : (1 : ℝ) / 10 < Real.log 2 := by linarith [log_two_gt_eighth]
  refine ⟨X, ?_, ?_, ?_⟩
  · funext μ x
    by_cases hx : x ∈ nearD T D
    · simp only [X, truncD, ite_eq_left hx, hY₀]
      exact psi_zero_left ((hB μ x hx).trans_lt (by norm_num))
    · simp [X, truncD, hx]
  · intro μ x
    by_cases hx : x ∈ nearD T D
    · simp only [X, ite_eq_left hx]
      let g (p : E) : Mat × Mat := (Y p μ x, B μ x)
      have hpair : AnalyticAt ℂ g p₀ := (hY μ x).prod analyticAt_const
      have hp : (Y p₀ μ x, B μ x) ∈ {z : Mat × Mat | ‖z.1‖ + ‖z.2‖ < Real.log 2} := by
        change ‖Y p₀ μ x‖ + ‖B μ x‖ < Real.log 2
        rw [hY₀, norm_zero, zero_add]
        exact (hB μ x hx).trans_lt (by linarith only [hlog])
      have hpsi : AnalyticAt ℂ (fun z : Mat × Mat => psi z.1 z.2) (g p₀) :=
        analyticOnNhd_psi (N := N) (g p₀) hp
      change AnalyticAt ℂ (fun p => psi (g p).1 (g p).2) p₀
      exact hpsi.comp hpair
    · simp only [X, ite_eq_right hx]
      exact analyticAt_const
  · have hsize : ∀ᶠ p in 𝓝 p₀, ∀ μ x, x ∈ nearD T D → ‖Y p μ x‖ + ‖B μ x‖ < 1 / 10 := by
      refine Filter.eventually_all.2 fun μ => Filter.eventually_all.2 fun x => ?_
      by_cases hx : x ∈ nearD T D
      · have h₀ : ‖Y p₀ μ x‖ + ‖B μ x‖ < (1 / 10 : ℝ) := by
          rw [hY₀, norm_zero, zero_add]
          exact (hB μ x hx).trans_lt (by norm_num)
        have hC : ContinuousAt (fun p => ‖Y p μ x‖ + ‖B μ x‖) p₀ :=
          (hY μ x).continuousAt.norm.add continuousAt_const
        exact (hC.eventually (Iio_mem_nhds h₀)).mono (fun p hp _ => hp)
      · exact Filter.Eventually.of_forall fun p hp => (hx hp).elim
    filter_upwards [hsize] with p hp
    constructor
    · intro μ x
      by_cases hx : x ∈ nearD T D
      · have huC := AverageHolo.carrier_le_complexified G hGc hconn (hu x)
        have hYc : Y p μ x ∈ G.lieC := GaugeGroup.Ad_mem_lieC hG
          (G.complexified.inv_mem huC) (hAc p μ x)
        simpa only [X, ite_eq_left hx] using psi_mem hG hYc (hBc μ x) (hp μ x hx)
      · simpa only [X, ite_eq_right hx] using GaugeGroup.lie_subset_lieC (G.zero_mem_lie)
    · intro μ x hx
      rw [hU₀ μ x hx]
      change expU (Complex.I • A p μ x) * (u x * expU (Complex.I • B μ x) * (u (x + unit _ μ))⁻¹) =
        u x * expU (Complex.I • X p μ x) * (u (x + unit _ μ))⁻¹
      rw [show X p μ x = psi (Y p μ x) (B μ x) from ite_eq_left hx,
        ← LatticeKappa.expU_mul_expU ((hp μ x hx).trans hlog)]
      have he : expU (Complex.I • Y p μ x) =
          (u x)⁻¹ * expU (Complex.I • A p μ x) * u x := by
        change expU (Complex.I • Ad (u x)⁻¹ (A p μ x)) = _
        simpa only [Ad_smul, inv_inv] using
          (expU_conj ((u x)⁻¹) (Complex.I • A p μ x)).symm
      rw [he]
      simp only [← mul_assoc, mul_inv_cancel, one_mul]

omit [NeZero N] in
private lemma eclm_sub_scalar (A B : Op) : eclm (A - B) = eclm A - eclm B := by
  ext f
  rfl

set_option maxHeartbeats 3300000 in
-- Product analyticity is applied after replacing the commutator by its local expression.
/-- A clipped inverse and its retained commutator are analytic when
the scalar operator of the local sequence is analytic at an invertible kernel. -/
theorem scalar_dirichlet_factors_analyticAt_of_local (U : E → Config N (SequenceAverages.N0 S))
    (p₀ : E) (hM₃ : 3 ≤ S.mM) {q : Cube} (hq : (toDomainsDirichlet S hM hR hD).InD q)
    (hΔ : let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
      AnalyticAt ℂ (fun p => eclm (show Op from DeltaS T.toDomSeq (U p) (Wf T (U p)))) p₀)
    (hK : IsUnit (ckern (piD (scalarCubeDir (S := S) hM hR hme heM hD q))
      (scalarCubeOp hM hR hme heM hD (U p₀) q))) :
    let H := hCDir (N := N) S hM hR hD q
    let P : Op := piD (S.ef ⁻¹' ΩD)
    let K := fun p => cinv (piD (scalarCubeDir (S := S) hM hR hme heM hD q))
      (scalarCubeOp hM hR hme heM hD (U p) q)
    let E := fun p => P * (WalksG.Kp (DeltaS S.toDomSeq (U p) (Wf S (U p))) H * K p * H)
    AnalyticAt ℂ (fun p => eclm (H * K p * H)) p₀ ∧ AnalyticAt ℂ (fun p => eclm (E p)) p₀ := by
  dsimp only
  let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
  let D : Set Fine := scalarCubeDir (S := S) hM hR hme heM hD q
  let H := hCDir (N := N) S hM hR hD q
  let P : Op := piD (S.ef ⁻¹' ΩD)
  let Q : Op := piD {x | S.ef x ∈ ΩD ∧ bc S.toDomSeq x ∈ ptsQ hM hR (q := q)}
  let T₀ (p : E) : Op := DeltaS T.toDomSeq (U p) (Wf T (U p))
  let K (p : E) : Op := cinv (piD D) (scalarCubeOp hM hR hme heM hD (U p) q)
  let E₀ (p : E) : Op := P * (WalksG.Kp (DeltaS S.toDomSeq (U p) (Wf S (U p))) H * K p * H)
  have hOp (p : E) : scalarCubeOp hM hR hme heM hD (U p) q = T₀ p := by
    simp only [scalarCubeOp, dite_eq_left hq]
    rfl
  rw [hOp] at hK
  have hKa : AnalyticAt ℂ (fun p => eclm (K p)) p₀ := by
    simp only [K, hOp]
    exact eclm_analyticAt (cinv_analyticAt (piD D) (apply_analyticAt hΔ) hK)
  change AnalyticAt ℂ (fun p => eclm (H * K p * H)) p₀ ∧ AnalyticAt ℂ (fun p => eclm (E₀ p)) p₀
  constructor
  · simp only [eclm_mul]
    exact (analyticAt_const.mul hKa).mul analyticAt_const
  · have hLocal (p : E) : E₀ p = Q * (WalksG.Kp (T₀ p) H * K p * H) :=
      scalar_dirichlet_commutator_local_expression hM hR hme heM hD (U p) hM₃ hq
    simp only [hLocal, WalksG.Kp, eclm_mul, eclm_sub_scalar]
    exact analyticAt_const.mul
      (((analyticAt_const.mul hΔ).sub (hΔ.mul analyticAt_const)).mul hKa |>.mul analyticAt_const)

set_option maxHeartbeats 7400000 in
-- The relative chart and the reference cube use the same fixed gauge near the clip.
/-- A scalar walk factor is holomorphic in relative exponential
coordinates at a configuration small on its enlarged cube. -/
theorem scalar_dirichlet_factors_analyticAt_relative (G : GaugeGroup N) (hGc : IsClosed G.mats)
    (hG : G.LieInput) (hconn : IsConnected (G.carrier : Set Matˣ)) (L : ℕ) (hL : 3 ≤ L) :
    ∃ m₀ : ℕ, 2 ≤ m₀ ∧ ∃ a : ℝ, 0 < a ∧
      ∀ (S : SeqDom), S.L = L → ∀ (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R)
        {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM),
        3 ≤ S.mM → 2 ≤ e → m₀ ≤ m' → 21 * L ≤ S.L ^ (e - m') →
        ∀ {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD),
          WideDom S (S.ef ⁻¹' ΩD) →
        ∀ (U₀ : Config N (SequenceAverages.N0 S)) (A : E → Form1 N (SequenceAverages.N0 S))
          (p₀ : E), A p₀ = 0 →
          (∀ μ x, AnalyticAt ℂ (fun p => A p μ x) p₀) → (∀ p μ x, A p μ x ∈ G.lieC) →
        ∀ α₀ α₁ : ℝ, 0 ≤ α₀ → 0 ≤ α₁ → α₀ + α₁ ≤ 1 / 32 →
          18 * (S.L : ℝ) ^ 2 * (α₀ + α₁) ≤ a →
        ∀ q : (WalkBridge.toScales S hM hR).Idx,
          ((toDomainsDirichlet S hM hR hD).InD q →
            SmallOn G S q.1 (tcube S q.1 (cubeC (S := S) hM hR (q := q)) 5) U₀ α₀ α₁) →
          let U (p : E) : Config N (SequenceAverages.N0 S) :=
            fun μ x => expU (Complex.I • A p μ x) * U₀ μ x
          let H := hCDir (N := N) S hM hR hD q
          let P : Module.End ℂ (Site (SequenceAverages.N0 S) → Mat) := piD (S.ef ⁻¹' ΩD)
          let K := fun p => cinv (piD (scalarCubeDir (S := S) hM hR hme heM hD q))
            (scalarCubeOp hM hR hme heM hD (U p) q)
          let E₀ := fun p => P * (WalksG.Kp (DeltaS S.toDomSeq (U p) (Wf S (U p))) H * K p * H)
          AnalyticAt ℂ (fun p => eclm (H * K p * H)) p₀ ∧ AnalyticAt ℂ (fun p => eclm (E₀ p)) p₀ := by
  classical
  obtain ⟨m₀, hm₀, a₀, _, _, ha₀, hOps⟩ := fine_ops_sfG G hGc hG (NeZero.pos N) hconn L hL
  obtain ⟨c, hc, hWan⟩ := Wf_analyticAt_torus ((L - 1) / 2) (by omega) G hGc (NeZero.pos N)
  have hL₀ : 0 < (L : ℝ) := by exact_mod_cast (show 0 < L by omega)
  let a := min (a₀ / 2) (min (1 / 20 : ℝ) (c / (L : ℝ)))
  refine ⟨m₀, hm₀, a, lt_min (by positivity) (lt_min (by norm_num) (div_pos hc hL₀)), ?_⟩
  intro S hSL hM hR e m' hme heM hM₃ he hm hR₀ ΩD hD hwide U₀ A p₀ hA₀ hA hAc
    α₀ α₁ hα₀ hα₁ hα hsmall q hsmallq
  dsimp only
  let U (p : E) : Config N (SequenceAverages.N0 S) := fun μ x => expU (Complex.I • A p μ x) * U₀ μ x
  let H := hCDir (N := N) S hM hR hD q
  let O := Module.End ℂ (Site (SequenceAverages.N0 S) → Mat)
  let P : O := piD (S.ef ⁻¹' ΩD)
  let D : Set (Site (SequenceAverages.N0 S)) := scalarCubeDir (S := S) hM hR hme heM hD q
  let K (V : Config N (SequenceAverages.N0 S)) : O := cinv (piD D) (scalarCubeOp hM hR hme heM hD V q)
  let F (V : Config N (SequenceAverages.N0 S)) : O := H * K V * H
  let E₀ (V : Config N (SequenceAverages.N0 S)) : O := P * (WalksG.Kp (DeltaS S.toDomSeq V (Wf S V)) H * K V * H)
  change AnalyticAt ℂ (fun p => eclm (F (U p))) p₀ ∧ AnalyticAt ℂ (fun p => eclm (E₀ (U p))) p₀
  by_cases hq : (toDomainsDirichlet S hM hR hD).InD q
  swap
  · have hH : H = 0 := inactive_scalar_cutoff hM hR hD q hq
    simp only [F, E₀, hH, zero_mul, mul_zero]
    exact ⟨analyticAt_const, analyticAt_const⟩
  let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
  let α := 18 * (S.L : ℝ) ^ 2 * (α₀ + α₁)
  have hαp : 0 ≤ α := by dsimp only [α]; positivity
  have hα_lt : α < a₀ := (hsmall.trans (min_le_left _ _)).trans_lt (by linarith only [ha₀])
  have hα₀₂ : α ≤ 1 / 20 := hsmall.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hα_W : α * (T.L : ℝ) ≤ c := by
    change α * (S.L : ℝ) ≤ c
    rw [hSL]
    exact (le_div_iff₀ hL₀).mp (hsmall.trans ((min_le_right _ _).trans (min_le_right _ _)))
  obtain ⟨hWide, B, u, hu, hBc, hReg, hU₀⟩ :=
    clipped_cube_data_of_agree hM hR hme heM hD G hG hwide he hq U₀ U₀
      (fun _ _ _ => rfl) hα₀ hα₁ hα (hsmallq hq)
  have hL_T : T.L = L := hSL
  have hB (μ : Fin 4) (x : Site (SequenceAverages.N0 T)) (hx : x ∈ nearD T D) : ‖B μ x‖ ≤ 1 / 20 := by
    have h0 (y : Site (SequenceAverages.N0 T)) : T.ef y ∈ T.Ω 0 := by simp [T.Ω_zero]
    have hb := hReg.hA 0 x μ hx (h0 x) (h0 _)
    simp only [pow_zero, _root_.inv_one, mul_one] at hb
    exact hb.trans hα₀₂
  obtain ⟨X, hX₀, hXan, hRep⟩ :=
    clipped_relative_chart G hGc hG hconn T D U₀ B u hu hU₀ hB hBc A p₀ hA₀ hA hAc
  obtain ⟨hMC, _, _, hHyp, _, _⟩ := hOps T hL_T hm hR₀ B α D hWide hReg hαp hα_lt.le hBc u hu U₀ hU₀
  have hReg₀ : RegFieldOn T D (X p₀) α := by
    rw [hX₀]
    exact ⟨fun i x μ _ => hHyp.hX.hA i x μ, fun i x μ ν _ _ => hHyp.hX.hdA i x μ ν⟩
  have hRegE := regFieldOn_eventually_of_continuous T D X p₀ hα_lt
    (fun μ x => (hXan μ x).continuousAt) hReg₀
  let Y (p : E) := truncD T D (X p)
  let V (p : E) : Config N (SequenceAverages.N0 S) := cfgX (Y p)
  have hY₀ : Y p₀ = truncD T D B := by
    funext μ x
    by_cases hx : x ∈ nearD T D <;> simp [Y, hX₀, truncD, hx]
  have hYan (μ : Fin 4) (x : Site (SequenceAverages.N0 T)) :
      AnalyticAt ℂ (fun p => Y p μ x) p₀ := by
    by_cases hx : x ∈ nearD T D
    · simpa only [Y, truncD, ite_eq_left hx] using hXan μ x
    · simp only [Y, truncD, ite_eq_right hx]
      exact analyticAt_const
  have hYall : AnalyticAt ℂ Y p₀ := analyticAt_pi_iff.2 fun μ => analyticAt_pi_iff.2 (hYan μ)
  have hT_h : SequenceAverages.hS T = (L - 1) / 2 := by simp [SequenceAverages.hS, hL_T]
  have hWV (y : Site (SequenceAverages.N0 T)) (hy : y ∈ detB T.toDomSeq) (x : Site (SequenceAverages.N0 T)) :
      AnalyticAt ℂ (fun p => (Wf T (V p) y x : Mat)) p₀ :=
    (hWan T hT_h hMC.hRM2' hMC.hn hHyp.hX hαp hα_W y hy x).comp_of_eq hYall hY₀
  have hlink (μ : Fin 4) (x : Site (SequenceAverages.N0 T)) : AnalyticAt ℂ (fun p => (V p μ x : Mat)) p₀ :=
    (NormedSpace.exp_analytic _).comp_of_eq ((hYan μ x).fun_const_smul (c := Complex.I)) rfl
  have hDelta := scalar_delta_analyticAt_of_links T V (fun p => Wf T (V p)) p₀ hlink
    (fun y hy x _ => hWV y hy x)
  have hV₀ : V p₀ = cfgX (truncD T D B) := congrArg cfgX hY₀
  have hUnit : IsUnit (ckern (piD D) (scalarCubeOp hM hR hme heM hD (V p₀) q)) := by
    simp only [scalarCubeOp, dite_eq_left hq, hV₀]
    exact hHyp.hK
  have hVan : AnalyticAt ℂ (fun p => eclm (F (V p))) p₀ ∧
      AnalyticAt ℂ (fun p => eclm (E₀ (V p))) p₀ :=
    scalar_dirichlet_factors_analyticAt_of_local hM hR hme heM hD V p₀ hM₃ hq hDelta hUnit
  let C := SFCov.AdL0 S u
  let C' := SFCov.AdL0 S (fun x => (u x)⁻¹)
  have hHC : H * C = C * H := LinearMap.ext fun f =>
    hmul_AdL0 (S := S) u (hWDir S hM hR hD q) f
  have hC : C * C' = 1 := SFCov.AdL0_mul_inv S u
  have hEv : ∀ᶠ p in 𝓝 p₀, F (U p) = C * F (V p) * C' ∧ E₀ (U p) = C * E₀ (V p) * C' := by
    filter_upwards [hRep, hRegE] with p hp hr
    obtain ⟨_, _, hGp, _, hDl, hDg⟩ :=
      hOps T hL_T hm hR₀ (X p) a₀ D hWide hr ha₀.le le_rfl hp.1 u hu (U p) hp.2
    have hI : K (U p) * C = C * K (V p) ∧ E₀ (U p) * C = C * E₀ (V p) :=
      scalar_dirichlet_factor_intertwines_frame hM hR hme heM hD hq (U p) (V p) u hM₃ hGp hDl hDg
    have hF : F (U p) * C = C * F (V p) := by
      calc
        _ = H * K (U p) * (C * H) := by rw [← hHC]; simp only [F, mul_assoc]
        _ = (H * (K (U p) * C)) * H := by noncomm_ring
        _ = (H * (C * K (V p))) * H := by rw [hI.1]
        _ = (C * H) * K (V p) * H := by rw [← hHC]; simp only [mul_assoc]
        _ = _ := by simp only [F, mul_assoc]
    exact ⟨by simpa only [mul_assoc, hC, mul_one] using congrArg (· * C') hF,
      by simpa only [mul_assoc, hC, mul_one] using congrArg (· * C') hI.2⟩
  have hC_an : AnalyticAt ℂ (fun _ : E => eclm C) p₀ := analyticAt_const
  have hC'_an : AnalyticAt ℂ (fun _ : E => eclm C') p₀ := analyticAt_const
  have hProduct (X Y : O) (h : X = C * Y * C') : eclm C * eclm Y * eclm C' = eclm X := by
    calc
      _ = eclm (C * Y) * eclm C' := congrArg (· * eclm C') (eclm_mul C Y).symm
      _ = eclm (C * Y * C') := (eclm_mul (C * Y) C').symm
      _ = _ := congrArg (fun T : O => eclm T) h.symm
  exact ⟨((hC_an.mul hVan.1).mul hC'_an).congr (hEv.mono fun p hp => hProduct _ _ hp.1),
    ((hC_an.mul hVan.2).mul hC'_an).congr (hEv.mono fun p hp => hProduct _ _ hp.2)⟩

private lemma applyE_linear_prod {D V : Type*} [AddCommGroup V] [Module ℂ V]
    (E : D → Module.End ℂ V) (l : List D) (v : V) :
    WalksG.applyE (fun q w => E q w) l v = (l.map E).prod v := by
  induction l with
  | nil => rfl
  | cons q l ih =>
      simp only [WalksG.applyE, List.map_cons, List.prod_cons, mul_apply_eq_comp]
      rw [ih]

private lemma eclm_list_prod_scalar {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [FiniteDimensional ℂ V] (l : List (Module.End ℂ V)) :
    eclm l.prod = (l.map eclm).prod := by
  induction l with
  | nil => exact eclm_one
  | cons q l ih =>
      simp only [List.map_cons, List.prod_cons, eclm_mul, ih]

set_option maxHeartbeats 3900000 in
-- The word is a finite product of analytic operators read on its enlarged cubes.
/-- The concrete retained scalar walk is holomorphic in relative
exponential coordinates at every configuration small on its cubes. -/
theorem scalar_dirichlet_walk_analyticAt_relative (G : GaugeGroup N) (hGc : IsClosed G.mats)
    (hG : G.LieInput) (hconn : IsConnected (G.carrier : Set Matˣ)) (L : ℕ) (hL : 3 ≤ L) :
    ∃ m₀ : ℕ, 2 ≤ m₀ ∧ ∃ a : ℝ, 0 < a ∧
      ∀ (S : SeqDom), S.L = L → ∀ (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R)
        {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM),
        3 ≤ S.mM → 2 ≤ e → m₀ ≤ m' → 21 * L ≤ S.L ^ (e - m') →
        ∀ {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD),
          WideDom S (S.ef ⁻¹' ΩD) →
        ∀ (U₀ : Config N (SequenceAverages.N0 S)) (A : E → Form1 N (SequenceAverages.N0 S))
          (p₀ : E), A p₀ = 0 →
          (∀ μ x, AnalyticAt ℂ (fun p => A p μ x) p₀) → (∀ p μ x, A p μ x ∈ G.lieC) →
        ∀ α₀ α₁ : ℝ, 0 ≤ α₀ → 0 ≤ α₁ → α₀ + α₁ ≤ 1 / 32 →
          18 * (S.L : ℝ) ^ 2 * (α₀ + α₁) ≤ a →
        ∀ (q : (WalkBridge.toScales S hM hR).Idx) (l : List (WalkBridge.toScales S hM hR).Idx),
          (∀ z ∈ q :: l, (toDomainsDirichlet S hM hR hD).InD z →
            SmallOn G S z.1 (tcube S z.1 (cubeC (S := S) hM hR (q := z)) 5) U₀ α₀ α₁) →
          let U (p : E) : Config N (SequenceAverages.N0 S) :=
            fun μ x => expU (Complex.I • A p μ x) * U₀ μ x
          let H := hCDir (N := N) S hM hR hD
          let K := fun p q => cinv (piD (scalarCubeDir (S := S) hM hR hme heM hD q))
            (scalarCubeOp hM hR hme heM hD (U p) q)
          let Δ := fun p => DeltaS S.toDomSeq (U p) (Wf S (U p))
          AnalyticAt ℂ (fun p => eclm (WalksG.walkTerm (Δ p) H (K p) q l)) p₀ := by
  classical
  obtain ⟨m₀, hm₀, a, ha, hFac⟩ :=
    scalar_dirichlet_factors_analyticAt_relative (E := E) G hGc hG hconn L hL
  refine ⟨m₀, hm₀, a, ha, ?_⟩
  intro S hSL hM hR e m' hme heM hM₃ he hm hR₀ ΩD hD hwide U₀ A p₀ hA₀ hA hAc
    α₀ α₁ hα₀ hα₁ hα hsmall q l hlocal
  dsimp only
  let U (p : E) : Config N (SequenceAverages.N0 S) := fun μ x => expU (Complex.I • A p μ x) * U₀ μ x
  let H := hCDir (N := N) S hM hR hD
  let O := Module.End ℂ (Site (SequenceAverages.N0 S) → Mat)
  let P : O := piD (S.ef ⁻¹' ΩD)
  let K (p : E) (q : (WalkBridge.toScales S hM hR).Idx) : O :=
    cinv (piD (scalarCubeDir (S := S) hM hR hme heM hD q)) (scalarCubeOp hM hR hme heM hD (U p) q)
  let Δ (p : E) : O := DeltaS S.toDomSeq (U p) (Wf S (U p))
  let F (p : E) (q : (WalkBridge.toScales S hM hR).Idx) : O := H q * K p q * H q
  let I (p : E) (q : (WalkBridge.toScales S hM hR).Idx) : O :=
    P * (WalksG.Kp (Δ p) (H q) * K p q * H q)
  have hlocalA (z : (WalkBridge.toScales S hM hR).Idx) (hz : z ∈ q :: l) :
      AnalyticAt ℂ (fun p => eclm (F p z)) p₀ ∧ AnalyticAt ℂ (fun p => eclm (I p z)) p₀ :=
    hFac S hSL hM hR hme heM hM₃ he hm hR₀ hD hwide U₀ A p₀ hA₀ hA hAc
      α₀ α₁ hα₀ hα₁ hα hsmall z (hlocal z hz)
  have hTail : AnalyticAt ℂ (fun p => (l.map (fun z => eclm (I p z))).prod) p₀ := by
    have hp := WalkTermProps.prod_analytic (l.map (fun z p => eclm (I p z))) p₀ (by
      intro f hf
      obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hf
      exact (hlocalA z (List.mem_cons_of_mem _ hz)).2)
    simpa only [List.map_map, Function.comp_def] using hp
  have hWalk (p : E) : WalksG.walkTerm (Δ p) H (K p) q l = F p q * (l.map (I p)).prod := by
    apply LinearMap.ext
    intro f
    rw [scalar_dirichlet_walk_apply_with_compression hM hR hme heM hD (U p)]
    exact congrArg (F p q) (applyE_linear_prod (I p) l f)
  change AnalyticAt ℂ (fun p => eclm (WalksG.walkTerm (Δ p) H (K p) q l)) p₀
  have heq : (fun p => eclm (WalksG.walkTerm (Δ p) H (K p) q l)) =
      (fun p => eclm (F p q) * (l.map fun z => eclm (I p z)).prod) := by
    funext p
    calc
      _ = eclm (F p q * (l.map (I p)).prod) := congrArg (fun A : O => eclm A) (hWalk p)
      _ = eclm (F p q) * eclm (l.map (I p)).prod := eclm_mul _ _
      _ = _ := congrArg (fun A => eclm (F p q) * A) (by
        simpa only [List.map_map, Function.comp_def] using eclm_list_prod_scalar (l.map (I p)))
  rw [heq]
  exact (hlocalA q List.mem_cons_self).1.mul hTail

end CoreLean.WalkLocal
