module

public import CoreLean.BlockFormBumpSameScale
public import CoreLean.BlockFormWideTorusPositivity
public import CoreLean.SFAnalyticGp
public import CoreLean.PropagatorsCorCovarianceCone
public import CoreLean.UnitLocalField

@[expose] public section

/-! Analyticity of the vector average in a fixed gauge on one averaging box. -/

namespace CoreLean.BlockFormDirichlet.LayerBump

open Lattices SeqDom SequenceAverages SequenceIndex SFBounds SFBox MultiscaleAverages
  WalkLocal BlockHolonomies UnitLocalField
open Filter Topology
open scoped Matrix.Norms.L2Operator

variable {N : ℕ} [NeZero N]
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- Extending the relative field by zero keeps every link analytic in the
fine bond variables. -/
theorem truncated_moveC_analyticAt (S : SeqDom) (D : Set (Site (SequenceAverages.N0 S)))
    (U : Config N (SequenceAverages.N0 S)) (A : Form1 N (SequenceAverages.N0 S)) (ρ : Fin 4)
    (y : Site (SequenceAverages.N0 S)) :
    AnalyticAt ℂ (fun p => (AverageHolo.moveC U (truncD S D p) ρ y : Mat)) A := by
  have hTr : AnalyticAt ℂ (truncD S D (N := N)) A := by
    refine analyticAt_pi_iff.2 fun i => analyticAt_pi_iff.2 fun x => ?_
    simp only [truncD]
    split_ifs
    · exact ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Site (SequenceAverages.N0 S) => Mat) x).comp
        (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 4 => Site (SequenceAverages.N0 S) → Mat) i)).analyticAt A
    · exact analyticAt_const
  exact (RelativeAverage.moveC_analyticAt U (truncD S D A) ρ y).comp hTr

-- Restrict the analytic family before invoking the averaging-cone theorem.
/-- The vector average at a layer bond is analytic if the links in its
averaging box are analytic and admit small logarithms in a fixed gauge
at the parameter in question. -/
theorem Qseq_analyticAt_and_good_of_box_logs_uniform (G : GaugeGroup N) (hGc : IsClosed G.mats)
    (L : ℕ) (hL : 3 ≤ L) :
    ∃ δ : ℝ, 0 < δ ∧
    ∀ (S : SeqDom), S.L = L → ∀ (hn : ∀ l, 4 * hS S + 4 ≤ nn (hS S) S.mT S.k l)
      (b : LBond S),
      ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
      (U : E → Config N (SequenceAverages.N0 S)) (p₀ : E)
      (u : Site (SequenceAverages.N0 S) → Matˣ), (∀ x, u x ∈ G.carrier) →
      (∀ e ∈ Bq S b.scale (initialFine S b) b.1.2.2,
        AnalyticAt ℂ (fun p => (U p e.2 e.1 : Mat)) p₀) →
      (∀ e ∈ Bq S b.scale (initialFine S b) b.1.2.2,
        ∃ X : Mat, ((U p₀).gauge u) e.2 e.1 = expU (Complex.I • X) ∧
          ‖X‖ < δ * ((S.L : ℝ) ^ b.scale)⁻¹) →
      SFCov.QGood1 (hS S) S.mT S.k (U p₀) b.scale b.1.2.2 (crd S b.scale b.1.2.1) ∧
      ∀ A : Form1 N (SequenceAverages.N0 S),
        AnalyticAt ℂ (fun p => Qseq S (fun _ => True) (fun W => LogM (W : Mat)) (U p) A b) p₀ := by
  classical
  obtain ⟨c, hc, hGood⟩ := QGood1_of_region ((L - 1) / 2) (by omega) G hGc (NeZero.pos N)
  obtain ⟨c', hc', hCov⟩ := Qseq_gauge_of_box_logs_uniform G hGc (NeZero.pos N) L hL
  let δ := min (min c c') (1 / 8)
  have hδ : 0 < δ := lt_min (lt_min hc hc') (by norm_num)
  refine ⟨δ, hδ, ?_⟩
  intro S hSL hn b E _ _ U p₀ u hu hU hlog
  let B := Bq S b.scale (initialFine S b) b.1.2.2
  let V (p : E) : Config N (SequenceAverages.N0 S) :=
    fun i x => if (x, i) ∈ B then ((U p).gauge u) i x else 1
  have hLink (e : Site (SequenceAverages.N0 S) × Fin 4) (he : e ∈ B) :
      AnalyticAt ℂ (fun p => (((U p).gauge u) e.2 e.1 : Mat)) p₀ := by
    simp only [Config.gauge, Units.val_mul]
    exact (analyticAt_const.fun_mul (hU e he)).fun_mul analyticAt_const
  have hV (i : Fin 4) (x : Site (SequenceAverages.N0 S)) :
      AnalyticAt ℂ (fun p => (V p i x : Mat)) p₀ := by
    dsimp only [V]
    split_ifs with hx
    · exact hLink (x, i) hx
    · exact analyticAt_const
  obtain ⟨X, hX, hXzero, hXnorm⟩ := exists_config_log_of_box S (rowIndex_mem S b)
    ((U p₀).gauge u) (ε := δ) fun e he => by
      obtain ⟨Y, hY, hnY⟩ := hlog e he
      exact ⟨Y, hY, hnY.le⟩
  have hV₀ : V p₀ = cfgX X := by
    funext i x
    by_cases hx : (x, i) ∈ B
    · exact (if_pos hx).trans (hX (x, i) hx).1
    · simp only [V, if_neg hx, cfgX, hXzero (x, i) hx, smul_zero, expU_zero]
  have hδc : δ ≤ c := (min_le_left _ _).trans (min_le_left _ _)
  have hδc' : δ ≤ c' := (min_le_left _ _).trans (min_le_right _ _)
  have hδ₈ : δ ≤ 1 / 8 := min_le_right _ _
  have hCone := hGood S (by simp [hS, hSL]) hn (rowIndex_mem S b) hδ.le hδc hXnorm
  rw [← hV₀, ef_initialFine S b] at hCone
  have hLocal := coneB_Xc S hn (P := fun i x => V p₀ i x = ((U p₀).gauge u) i x)
    (rowIndex_mem S b) fun i x hx hx' => by
      have he : (x, i) ∈ B := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx, hx'⟩
      simp only [V, ite_eq_left he]
  rw [ef_initialFine S b] at hLocal
  have hGauged := SFCov.QGood1_local hn _ _ _ hLocal hCone
  have hOriginal : ((U p₀).gauge u).gauge (fun x => (u x)⁻¹) = U p₀ := by
    funext i x
    simp only [Config.gauge, inv_inv]
    group
  have hUngauged := SFCov.QGood1_gauge_unitary ((U p₀).gauge u) (fun x => (u x)⁻¹)
    (fun x => G.unitary _ (G.carrier.inv_mem (hu x))) b.scale b.property.1 _ _ hGauged
  rw [hOriginal] at hUngauged
  refine ⟨hUngauged, fun A => ?_⟩
  let T (p : E) := Qseq S (fun _ => True) (fun W => LogM (W : Mat)) (V p) (AdF1 u A) b
  have hT : AnalyticAt ℂ T p₀ :=
    SFAnalytic.Qcomp_analyticAt V hV hn (AdF1 u A) b.scale b.property.1 _ _ hCone
  have hNear : ∀ᶠ p in 𝓝 p₀, ∀ e ∈ B, ∃ Y : Mat, ((U p).gauge u) e.2 e.1 = expU (Complex.I • Y) ∧
      ‖Y‖ ≤ δ * ((S.L : ℝ) ^ b.scale)⁻¹ := by
    refine Filter.eventually_all.2 fun e => ?_
    by_cases he : e ∈ B
    · obtain ⟨Y, hY, hYn⟩ := hlog e he
      have hPow : ((S.L : ℝ) ^ b.scale)⁻¹ ≤ 1 :=
        inv_le_one_of_one_le₀ (one_le_pow₀ (by exact_mod_cast S.Lpos))
      have hYlog : ‖Complex.I • Y‖ < Real.log 2 := by
        rw [norm_smul, Complex.norm_I, one_mul]
        have hlimit := mul_le_of_le_one_right hδ.le hPow
        linarith only [hYn, hlimit, hδ₈, log_two_gt_eighth]
      let W (p : E) : Mat := (((U p).gauge u) e.2 e.1 : Mat)
      have hW := hLink e he
      have hNear₀ : ‖W p₀ - 1‖ < 1 := by
        dsimp only [W]
        rw [hY, expU_val]
        exact norm_exp_sub_one_lt_one hYlog
      let Z (p : E) : Mat := -Complex.I • LogM (W p)
      have hZ : AnalyticAt ℂ Z p₀ :=
        ((analyticOnNhd_LogM (W p₀) hNear₀).comp hW).fun_const_smul
      have hZ₀ : Z p₀ = Y := by
        simp only [Z, W, hY, expU_val, LogM_exp hYlog, smul_smul, neg_mul,
          Complex.I_mul_I, neg_neg, one_smul]
      have hNearW := (hW.continuousAt.sub continuousAt_const).norm.eventually (Iio_mem_nhds hNear₀)
      have hNearZ := hZ.continuousAt.norm.eventually (Iio_mem_nhds (show ‖Z p₀‖ < δ * ((S.L : ℝ) ^ b.scale)⁻¹ by rw [hZ₀]; exact hYn))
      filter_upwards [hNearW, hNearZ] with p hpW hpZ _
      refine ⟨Z p, ?_, hpZ.le⟩
      apply Units.ext
      rw [expU_val, show Complex.I • Z p = LogM (W p) by
        simp only [Z, smul_smul, mul_neg, Complex.I_mul_I, neg_neg, one_smul], exp_LogM hpW]
    · exact Filter.Eventually.of_forall fun p hp => False.elim (he hp)
  have hOut := Ad_analyticAt (W := fun _ => (u (initialFine S b))⁻¹) analyticAt_const hT
  apply hOut.congr
  filter_upwards [hNear] with p hp
  have hVQ : T p = Qseq S (fun _ => True) (fun W => LogM (W : Mat)) ((U p).gauge u) (AdF1 u A) b := by
    simp only [T, qseq_rowIndex]
    exact Qat_congr_config S hn (AdF1 u A) (rowIndex_mem S b) fun e he =>
      if_pos (show e ∈ B from he)
  rw [hVQ, hCov S hSL hn (U p) b u hu hδ.le hδc' hp A, Ad_inv_Ad]

/-- Analyticity of the vector average in the fixed-gauge box chart. -/
theorem Qseq_analyticAt_of_box_logs_uniform (G : GaugeGroup N) (hGc : IsClosed G.mats)
    (L : ℕ) (hL : 3 ≤ L) :
    ∃ δ : ℝ, 0 < δ ∧
    ∀ (S : SeqDom), S.L = L → ∀ (hn : ∀ l, 4 * hS S + 4 ≤ nn (hS S) S.mT S.k l)
      (b : LBond S),
      ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
      (U : E → Config N (SequenceAverages.N0 S)) (p₀ : E)
      (u : Site (SequenceAverages.N0 S) → Matˣ), (∀ x, u x ∈ G.carrier) →
      (∀ e ∈ Bq S b.scale (initialFine S b) b.1.2.2,
        AnalyticAt ℂ (fun p => (U p e.2 e.1 : Mat)) p₀) →
      (∀ e ∈ Bq S b.scale (initialFine S b) b.1.2.2,
        ∃ X : Mat, ((U p₀).gauge u) e.2 e.1 = expU (Complex.I • X) ∧
          ‖X‖ < δ * ((S.L : ℝ) ^ b.scale)⁻¹) →
      ∀ A : Form1 N (SequenceAverages.N0 S),
        AnalyticAt ℂ (fun p => Qseq S (fun _ => True) (fun W => LogM (W : Mat)) (U p) A b) p₀ := by
  obtain ⟨δ, hδ, h⟩ := Qseq_analyticAt_and_good_of_box_logs_uniform G hGc L hL
  refine ⟨δ, hδ, ?_⟩
  intro S hSL hn b E _ _ U p₀ u hu hU hlog
  exact (h S hSL hn b U p₀ u hu hU hlog).2

-- A single scaled logarithm bound controls the local charts at every layer bond.
/-- The actual vector average is holomorphic in the retained relative
field at each configuration under wide-field regularity. -/
theorem Qseq_analyticAt_and_good_of_wide_regular (G : GaugeGroup N) (hGc : IsClosed G.mats)
    (L : ℕ) (hL : 3 ≤ L) :
    ∃ a : ℝ, 0 < a ∧ ∀ S : SeqDom, S.L = L →
      21 * S.L ≤ S.R →
      (∀ l, 4 * hS S + 4 ≤ nn (hS S) S.mT S.k l) →
      ∀ {ΩD : Set (Tor (ellT S.L S.mT))},
        WideDom S (S.ef ⁻¹' ΩD) →
      ∀ (U : Config N (SequenceAverages.N0 S)) (α₀ : ℝ), 0 ≤ α₀ →
        LatticeKappa.IsGField G U →
        S.toDomSeq.RegWide G S.mM U α₀ (dirichletRegularSites S ΩD) →
      ∀ (A : Form1 N (SequenceAverages.N0 S)) (α₁ : ℝ), 0 ≤ α₁ →
        RegCovFieldOn S (nearD S (S.ef ⁻¹' ΩD)) U A α₁ →
        (S.L : ℝ) ^ S.mM * α₀ + α₁ ≤ a →
      let V (p : Form1 N (SequenceAverages.N0 S)) := AverageHolo.moveC U (truncD S (S.ef ⁻¹' ΩD) p)
      (∀ b : LBond S, SFCov.QGood1 (hS S) S.mT S.k (V A) b.scale b.1.2.2
        (crd S b.scale b.1.2.1)) ∧
      (∀ F : Form1 N (SequenceAverages.N0 S),
        AnalyticAt ℂ (fun p => Qseq S (fun _ => True) (fun W => LogM (W : Mat)) (V p) F) A) := by
  classical
  obtain ⟨δ, hδ, hChart⟩ := Qseq_analyticAt_and_good_of_box_logs_uniform G hGc L hL
  let d := min (1 / 256) (δ / 4)
  let C : ℝ := L + 19 * Real.sqrt N * (L : ℝ) ^ 2 * (30 * (L : ℝ) ^ 3)
  have hLp : (0 : ℝ) < L := by exact_mod_cast (show 0 < L by omega)
  have hC : 0 < C := by dsimp only [C]; positivity
  have hd : 0 < d := lt_min (by norm_num) (by positivity)
  refine ⟨min (1 / (320 * (L : ℝ))) (d / C), lt_min (by positivity) (div_pos hd hC), ?_⟩
  intro S hSL hR hn ΩD hWide U α₀ hα₀ hU hReg A α₁ hα₁ hA hSmall V
  let D := S.ef ⁻¹' ΩD
  let ε := 30 * (S.L : ℝ) ^ 3 * (S.L : ℝ) ^ S.mM * α₀
  let k := 19 * Real.sqrt N * (S.L : ℝ) ^ 2
  have hSLp : (0 : ℝ) < S.L := Nat.cast_pos.mpr S.Lpos
  have hε : 0 ≤ ε := by dsimp only [ε]; positivity
  have hSize₀ : (S.L : ℝ) ^ S.mM * α₀ ≤ 1 / (320 * (S.L : ℝ)) := by
    rw [hSL] at hSmall ⊢
    exact (le_add_of_nonneg_right hα₁).trans (hSmall.trans (min_le_left _ _))
  have h320 : 320 * (S.L : ℝ) * (S.L : ℝ) ^ S.mM * α₀ ≤ 1 := by
    have h := (le_div_iff₀ (mul_pos (by norm_num : 0 < (320 : ℝ)) hSLp)).mp hSize₀
    linarith only [h, show 320 * (S.L : ℝ) * (S.L : ℝ) ^ S.mM * α₀ =
      ((S.L : ℝ) ^ S.mM * α₀) * (320 * (S.L : ℝ)) by ring]
  have hSize : (S.L : ℝ) * α₁ + k * ε ≤ d := by
    have hb := (le_div_iff₀ hC).mp (hSmall.trans (min_le_right _ _))
    have he : ((S.L : ℝ) ^ S.mM * α₀ + α₁) * C =
        (S.L : ℝ) * α₁ + k * ε + (S.L : ℝ) * ((S.L : ℝ) ^ S.mM * α₀) +
          k * (30 * (S.L : ℝ) ^ 3) * α₁ := by
      dsimp only [C, k, ε]
      rw [hSL]
      ring
    rw [he] at hb
    linarith only [hb, show 0 ≤ (S.L : ℝ) * ((S.L : ℝ) ^ S.mM * α₀) by positivity,
      show 0 ≤ k * (30 * (S.L : ℝ) ^ 3) * α₁ by dsimp only [k]; positivity]
  have hkε : k * ε ≤ d := by linarith only [hSize, mul_nonneg hSLp.le hα₁]
  have hd₁ : d ≤ 1 / 256 := min_le_left _ _
  have hdδ : d ≤ δ / 4 := min_le_right _ _
  have hsmall : 12 * Real.sqrt N * (S.L : ℝ) ^ 2 * ε ≤ 1 / 4 := by
    have hle : 12 * Real.sqrt N * (S.L : ℝ) ^ 2 * ε ≤ k * ε := by
      dsimp only [k]; gcongr; norm_num
    linarith only [hle, hkε, hd₁]
  have hRM : 21 * (S.L : ℝ) * (S.L : ℝ) ^ S.mM ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) := by
    exact_mod_cast Nat.mul_le_mul_right (S.L ^ S.mM) hR
  have hRM₄ : 4 * S.L ≤ S.R * S.L ^ S.mM :=
    (show 4 * S.L ≤ S.R by omega).trans (Nat.le_mul_of_pos_right _ (pow_pos S.Lpos _))
  have hPlaq := wide_scaled_plaquettes hWide hRM hα₀ h320 hReg
  have hAt (b : LBond S) :
      SFCov.QGood1 (hS S) S.mT S.k (V A) b.scale b.1.2.2 (crd S b.scale b.1.2.1) ∧
      ∀ F : Form1 N (SequenceAverages.N0 S),
        AnalyticAt ℂ (fun p => Qseq S (fun _ => True) (fun W => LogM (W : Mat)) (V p) F b) A := by
    by_cases hb : b.scale = 0
    · refine ⟨?_, fun F => ?_⟩
      · have hzero (n : ℕ) (hn₀ : n = 0) (z : Site (nn (hS S) S.mT S.k n)) :
            SFCov.QGood1 (hS S) S.mT S.k (V A) n b.1.2.2 z := by
          subst n
          trivial
        exact hzero _ hb _
      · simp only [Qseq_scale_zero _ _ _ _ _ _ hb]
        exact analyticAt_const
    have hbpos := Nat.pos_of_ne_zero hb
    have hBox (x : Site (SequenceAverages.N0 S)) (hx : x ∈ rowBox S b) :
        x ∈ (S.toDomSeq).Ω (b.scale - 1) ∩ D :=
      ⟨rowBox_mem_prev S hRM₄ b hx, rowBox_subset_wide hWide hRM₄ b hbpos hx⟩
    obtain ⟨u, hu, hLogs⟩ := rowBox_gauge_logs_on_box S U hU hε hsmall b hbpos fun i j x hx =>
      hPlaq _ ((Nat.sub_le _ _).trans b.property.1) i j x
        ⟨hBox _ hx.1, hBox _ hx.2.1, hBox _ hx.2.2.1, hBox _ hx.2.2.2⟩
    refine hChart S hSL hn b V A u hu (fun e _ =>
      truncated_moveC_analyticAt S D U A e.2 e.1) ?_
    intro e he
    obtain ⟨_, hx, hx'⟩ := Finset.mem_filter.mp he
    have hRow := Xc_subset_rowBox S b hx
    have hRow' := Xc_subset_rowBox S b hx'
    have hNear := mem_nearD_of_mem (hBox _ hRow).2
    obtain ⟨Z, hZ, hZn⟩ := hLogs ⟨e.1, e.2, true⟩ hRow hRow'
    change (U.gauge u) e.2 e.1 = expU (Complex.I • Z) at hZ
    let Y := Ad (u e.1) (A e.2 e.1)
    have hYeq : ‖Y‖ = ‖A e.2 e.1‖ := SupportCont.opNorm_Ad_unitary (G.unitary _ (hu e.1)) _
    have hYprev := hA.value (b.scale - 1) e.2 e.1 hNear
      (S.mem_toDomSeq_Ω.mp (hBox _ hRow).1) (S.mem_toDomSeq_Ω.mp (hBox _ hRow').1)
    have hr : 0 < (S.L : ℝ) ^ b.scale := pow_pos hSLp _
    have hYn : ‖Y‖ ≤ ((S.L : ℝ) * α₁) * ((S.L : ℝ) ^ b.scale)⁻¹ := by
      rw [hYeq, ← div_eq_mul_inv, le_div_iff₀ hr]
      have hpow : (S.L : ℝ) ^ b.scale = (S.L : ℝ) * (S.L : ℝ) ^ (b.scale - 1) := by
        rw [← pow_succ', Nat.sub_add_cancel hbpos]
      rw [hpow, mul_left_comm]
      exact mul_le_mul_of_nonneg_left (by simpa only [mul_comm] using hYprev) hSLp.le
    have hSum : ‖Y‖ + ‖Z‖ ≤ d * ((S.L : ℝ) ^ b.scale)⁻¹ := by
      refine (add_le_add hYn hZn).trans ?_
      rw [← add_mul]
      exact mul_le_mul_of_nonneg_right hSize (inv_nonneg.mpr hr.le)
    have hPow : ((S.L : ℝ) ^ b.scale)⁻¹ ≤ 1 :=
      inv_le_one_of_one_le₀ (one_le_pow₀ (by exact_mod_cast (show 1 ≤ S.L by omega)))
    have hTotal : ‖Y‖ + ‖Z‖ ≤ 1 / 256 :=
      (hSum.trans (mul_le_of_le_one_right hd.le hPow)).trans hd₁
    have hpsi := psi_norm_le (Y := Y) (Y' := Z)
      (by linarith only [hTotal, norm_nonneg Z]) (by linarith only [hTotal, norm_nonneg Y])
      (by linarith only [hTotal, norm_nonneg Z])
    refine ⟨psi Y Z, ?_, ?_⟩
    · have hBCH : ‖Y‖ + ‖Z‖ < Real.log 2 := by linarith only [hTotal, log_two_gt_eighth]
      have hConj : expU (Complex.I • Y) =
          u e.1 * expU (Complex.I • A e.2 e.1) * (u e.1)⁻¹ := by
        simp only [expU_conj, Ad_smul, Y]
      change u e.1 * (expU (Complex.I • truncD S D A e.2 e.1) * U e.2 e.1) *
        (u (e.1 + unit _ e.2))⁻¹ = _
      rw [truncD_of_mem hNear, ← LatticeKappa.expU_mul_expU hBCH, ← hZ, hConj]
      simp only [Config.gauge]
      group
    · refine hpsi.trans_lt ((mul_le_mul_of_nonneg_left hSum (by norm_num : 0 ≤ (2 : ℝ))).trans_lt ?_)
      rw [← mul_assoc]
      exact mul_lt_mul_of_pos_right (by linarith only [hδ, hdδ]) (inv_pos.mpr hr)
  exact ⟨fun b => (hAt b).1, fun F => analyticAt_pi_iff.2 fun b => (hAt b).2 F⟩

/-- The retained vector average is analytic under wide-field regularity. -/
theorem Qseq_analyticAt_of_wide_regular (G : GaugeGroup N) (hGc : IsClosed G.mats)
    (L : ℕ) (hL : 3 ≤ L) :
    ∃ a : ℝ, 0 < a ∧ ∀ S : SeqDom, S.L = L →
      21 * S.L ≤ S.R →
      (∀ l, 4 * hS S + 4 ≤ nn (hS S) S.mT S.k l) →
      ∀ {ΩD : Set (Tor (ellT S.L S.mT))},
        WideDom S (S.ef ⁻¹' ΩD) →
      ∀ (U : Config N (SequenceAverages.N0 S)) (α₀ : ℝ), 0 ≤ α₀ →
        LatticeKappa.IsGField G U →
        S.toDomSeq.RegWide G S.mM U α₀ (dirichletRegularSites S ΩD) →
      ∀ (A : Form1 N (SequenceAverages.N0 S)) (α₁ : ℝ), 0 ≤ α₁ →
        RegCovFieldOn S (nearD S (S.ef ⁻¹' ΩD)) U A α₁ →
        (S.L : ℝ) ^ S.mM * α₀ + α₁ ≤ a →
      ∀ F : Form1 N (SequenceAverages.N0 S),
        AnalyticAt ℂ (fun p : Form1 N (SequenceAverages.N0 S) =>
          Qseq S (fun _ => True) (fun W => LogM (W : Mat))
            (AverageHolo.moveC U (truncD S (S.ef ⁻¹' ΩD) p)) F) A := by
  obtain ⟨a, ha, h⟩ := Qseq_analyticAt_and_good_of_wide_regular G hGc L hL
  refine ⟨a, ha, ?_⟩
  intro S hSL hR hn ΩD hWide U α₀ hα₀ hU hReg A α₁ hα₁ hA hSmall
  exact (h S hSL hR hn hWide U α₀ hα₀ hU hReg A α₁ hα₁ hA hSmall).2

end CoreLean.BlockFormDirichlet.LayerBump

namespace CoreLean.WalkLocal

open Lattices SeqDom SequenceAverages SmallFieldBlocks SFBounds
  BlockFormDirichlet.LayerBump
open scoped Matrix.Norms.L2Operator

variable {N : ℕ} [NeZero N]
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

-- Apply the regional logarithm conditions to the same truncated parameter family.
/-- Wide-field regularity gives the scalar averaging conditions,
analyticity, and bounded complexified transports. -/
theorem Wf_analyticAt_and_good_of_wide_regular (G : GaugeGroup N) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set Matˣ)) (L : ℕ) (hL : 3 ≤ L) :
    ∃ a : ℝ, 0 < a ∧ ∀ S : SeqDom, S.L = L →
      21 * S.L ≤ S.R →
      (∀ l, 4 * hS S + 4 ≤ MultiscaleAverages.nn (hS S) S.mT S.k l) →
      ∀ {ΩD : Set (Tor (ellT S.L S.mT))},
        WideDom S (S.ef ⁻¹' ΩD) →
      ∀ (U : Config N (SequenceAverages.N0 S)) (α₀ : ℝ), 0 ≤ α₀ →
        LatticeKappa.IsGField G U →
        S.toDomSeq.RegWide G S.mM U α₀ (dirichletRegularSites S ΩD) →
      ∀ (A : Form1 N (SequenceAverages.N0 S)),
        (∀ μ x, x ∈ nearD S (S.ef ⁻¹' ΩD) → A μ x ∈ G.lieC) →
      ∀ α₁ : ℝ, 0 ≤ α₁ →
        RegCovFieldOn S (nearD S (S.ef ⁻¹' ΩD)) U A α₁ →
        (S.L : ℝ) ^ S.mM * α₀ + α₁ ≤ a →
      let V (p : Form1 N (SequenceAverages.N0 S)) := AverageHolo.moveC U (truncD S (S.ef ⁻¹' ΩD) p)
      (∀ μ x, V A μ x ∈ G.complexified) ∧
      ∀ y ∈ detB S.toDomSeq,
        let j := S.toDomSeq.sc y
        SFCov.QGood (hS S) S.mT S.k (V A) j (crd S j (S.ef y)) ∧
        (∀ x, AnalyticAt ℂ (fun p => (Wf S (V p) y x : Mat)) A) ∧
        ∀ x, Wf S (V A) y x ∈ G.complexified ∧
          ∀ Z : Mat, ‖Ad (Wf S (V A) y x) Z‖ ≤ 2 * ‖Z‖ ∧
            ‖Ad (Wf S (V A) y x)⁻¹ Z‖ ≤ 2 * ‖Z‖ := by
  obtain ⟨c, hc, hBoxes⟩ := Wlev_bounds_and_boxes_good_dirichlet ((L - 1) / 2)
    (by omega) G hGc (NeZero.pos N)
  let a := c / (2 * (L : ℝ) ^ 5)
  have hL₁ : (1 : ℝ) ≤ L := by exact_mod_cast (show 1 ≤ L by omega)
  have hL₅ := one_le_pow₀ hL₁ (n := 5)
  have ha : 0 < a := div_pos hc (by linarith only [hL₅])
  have hEa : (L : ℝ) ^ 5 * a = c / 2 := by
    have hne : (L : ℝ) ^ 5 ≠ 0 := by linarith only [hL₅]
    dsimp only [a]
    field_simp
  refine ⟨a, ha, ?_⟩
  intro S hSL hR hn ΩD hWide U α₀ hα₀ hU hReg A hAc α₁ hα₁ hA hSmall V
  let D := S.ef ⁻¹' ΩD
  let Y := truncD S D A
  have hRM : 21 * (S.L : ℝ) * (S.L : ℝ) ^ S.mM ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) := by
    exact_mod_cast Nat.mul_le_mul_right (S.L ^ S.mM) hR
  have hsize₀ : (S.L : ℝ) ^ 5 * (S.L : ℝ) ^ S.mM * α₀ ≤ c := by
    have h := mul_le_mul_of_nonneg_left ((le_add_of_nonneg_right hα₁).trans hSmall)
      (show 0 ≤ (L : ℝ) ^ 5 by positivity)
    rw [hSL, hEa] at h
    rw [mul_assoc, hSL]
    exact h.trans (by linarith only [hc])
  have hsize₁ : α₁ * S.L < c := by
    have hle : (L : ℝ) ≤ (L : ℝ) ^ 5 := le_self_pow₀ hL₁ (by norm_num)
    have hα := (le_add_of_nonneg_left (show 0 ≤ (S.L : ℝ) ^ S.mM * α₀ by positivity)).trans hSmall
    calc
      α₁ * S.L = (L : ℝ) * α₁ := by rw [hSL, mul_comm]
      _ ≤ (L : ℝ) * a := mul_le_mul_of_nonneg_left hα (zero_le_one.trans hL₁)
      _ ≤ (L : ℝ) ^ 5 * a := mul_le_mul_of_nonneg_right hle ha.le
      _ < c := by rw [hEa]; linarith only [hc]
  have hYc (μ : Fin 4) (z : Site (SequenceAverages.N0 S)) : Y μ z ∈ G.lieC := by
    change truncD S D A μ z ∈ G.lieC
    by_cases hz : z ∈ nearD S D
    · rw [truncD_of_mem hz]
      exact hAc μ z hz
    · rw [truncD_of_not_mem hz]
      exact GaugeGroup.lie_subset_lieC G.zero_mem_lie
  have hY := regCovField_truncD G hU hα₁ hWide hA
  have hGG := AverageHolo.carrier_le_complexified G hGc hconn
  refine ⟨fun μ x => G.complexified.mul_mem (Subgroup.subset_closure ⟨Y μ x, hYc μ x, rfl⟩)
    (hGG (hU μ x)), ?_⟩
  intro y hy j
  obtain ⟨hyLat, hj, -⟩ := detB_facts S hy
  let h := hS S
  let base := LevelsBridge.baseOf h S.mT S.k (c0Of S hyLat) j
  have hS₀ : h = (L - 1) / 2 := by simp [h, hS, hSL]
  have hBoxesAt := hBoxes S hS₀ hRM hn hGG hWide
    U α₀ hα₀ hReg hU hsize₀ Y hYc α₁ hα₁
    (fun i μ z hz hz' _ _ => hY.value i μ z (Set.mem_univ z) hz hz') hsize₁ (V A)
    (fun _ _ _ _ => rfl) j y hyLat hj (S.toDomSeq.mem_sc y)
  have hGood := (hBoxesAt y).2.2
  have hup (l : ℕ) (hl : l < j) : MultiscaleAverages.up h S.mT S.k l (base (l + 1)) = base l :=
    LevelsBridge.base_up h S.mT S.k (c0Of S hyLat) j l hl (hl.trans_le hj)
  have hBaseZero : AxialStraightLattice.img h (base j) j 0 = base j := by
    have hz : AxialStraightLattice.qt h j 0 = 0 := AxialStraightLattice.qt_eq (by simp)
    rw [AxialStraightLattice.img, hz, LatticePaths.ofs_zero]
  have hW (p : Form1 N (SequenceAverages.N0 S)) (x : Site (SequenceAverages.N0 S)) :
      Wf S (V p) y x = Wlev S (V p) j y hyLat x := dite_eq_left hyLat
  refine ⟨?_, ?_, fun x => ?_⟩
  · rw [crd_ef S hj hyLat]
    have h := SFAnalytic.QGood_of_boxes hj base hup (V A) hGood j le_rfl 0
      (fun _ => dvd_zero _) (RB_top S j 0).2.1
    rwa [hBaseZero] at h
  · intro x
    have hAnalytic := SFAnalytic.WB_analyticAt_of_boxes hj hn base hup V A
      (truncated_moveC_analyticAt S D U A) hGood j le_rfl 0
      (fun _ => dvd_zero _) (RB_top S j 0).2.1
    change AnalyticAt ℂ (fun p => (Wf S (V p) y x : Mat)) A
    simp only [hW]
    exact hAnalytic _
  · rw [hW A x]
    exact ⟨(hBoxesAt x).1, (hBoxesAt x).2.1⟩

/-- The scalar transports are analytic under wide-field regularity. -/
theorem Wf_analyticAt_of_wide_regular (G : GaugeGroup N) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set Matˣ)) (L : ℕ) (hL : 3 ≤ L) :
    ∃ a : ℝ, 0 < a ∧ ∀ S : SeqDom, S.L = L →
      21 * S.L ≤ S.R →
      (∀ l, 4 * hS S + 4 ≤ MultiscaleAverages.nn (hS S) S.mT S.k l) →
      ∀ {ΩD : Set (Tor (ellT S.L S.mT))},
        WideDom S (S.ef ⁻¹' ΩD) →
      ∀ (U : Config N (SequenceAverages.N0 S)) (α₀ : ℝ), 0 ≤ α₀ →
        LatticeKappa.IsGField G U →
        S.toDomSeq.RegWide G S.mM U α₀ (dirichletRegularSites S ΩD) →
      ∀ (A : Form1 N (SequenceAverages.N0 S)),
        (∀ μ x, x ∈ nearD S (S.ef ⁻¹' ΩD) → A μ x ∈ G.lieC) →
      ∀ α₁ : ℝ, 0 ≤ α₁ →
        RegCovFieldOn S (nearD S (S.ef ⁻¹' ΩD)) U A α₁ →
        (S.L : ℝ) ^ S.mM * α₀ + α₁ ≤ a →
      ∀ y ∈ detB S.toDomSeq, ∀ x,
        AnalyticAt ℂ (fun p : Form1 N (SequenceAverages.N0 S) =>
          (Wf S (AverageHolo.moveC U (truncD S (S.ef ⁻¹' ΩD) p)) y x : Mat)) A := by
  obtain ⟨a, ha, h⟩ := Wf_analyticAt_and_good_of_wide_regular G hGc hconn L hL
  refine ⟨a, ha, ?_⟩
  intro S hSL hR hn ΩD hWide U α₀ hα₀ hU hReg A hAc α₁ hα₁ hA hSmall y hy
  exact ((h S hSL hR hn hWide U α₀ hα₀ hU hReg A hAc α₁ hα₁ hA hSmall).2 y hy).2.1

end CoreLean.WalkLocal
