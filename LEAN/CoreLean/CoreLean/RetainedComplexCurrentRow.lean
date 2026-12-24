module

public import CoreLean.RetainedComplexCurrent
public import CoreLean.UnitLocalField

@[expose] public section

/-! The moved configurations enter each local averaging chart at the scale
of that row. -/

namespace CoreLean.RetainedVariational

open Lattices SeqDom SequenceAverages SequenceIndex
  BlockFormDirichlet LayerBump SFBounds WalkLocal UnitLocalField PairConcrete
  BlockHolonomies RelativeAverage LatticePaths
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} (S : SeqDom)
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Cfg" => Config N (SequenceAverages.N0 S)
local notation "Form" => Form1 N (SequenceAverages.N0 S)
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => Matˣ
local notation "logUnit" => (fun W : GLN => LogM (W : Mat))
local notation "Q[" S "," V "]" => Qseq S (fun _ => True) logUnit V

/-- On a positive averaging row, the physical value bound yields the
dimensionless link bound for its exponential perturbation. -/
theorem complexCurrent_moved_row_size (hRM : 4 * S.L ≤ S.R * S.L ^ S.mM)
    (b : LBond S) (hb : 0 < b.scale) (A : Form)
    {t : ℝ} (ht : 0 ≤ t)
    (hA : ∀ i x, vectorBlockSpacing S x * ‖A i x‖ ≤ t)
    (e : Fine × Fin 4) (he : e ∈ Bq S b.scale (initialFine S b) b.val.2.2) :
    ‖(aC S • A) e.2 e.1‖ ≤ (S.L : ℝ) * t * ((S.L : ℝ)^b.scale)⁻¹ := by
  have hx := (Finset.mem_filter.mp he).2.1
  have hprev := rowBox_mem_prev S hRM b (Xc_subset_rowBox S b hx)
  have hj := (S.toDomSeq.mem_iff e.1 (b.scale - 1)).mp hprev
  have hL : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have hLpos : (0 : ℝ) < S.L := by linarith
  have hr : 0 < (S.L : ℝ)^b.scale := pow_pos hLpos _
  have hp : (S.L : ℝ)^(b.scale - 1) ≤ (S.L : ℝ)^S.toDomSeq.sc e.1 :=
    pow_le_pow_right₀ hL hj
  have hn : 0 ≤ a0 S * ‖A e.2 e.1‖ := mul_nonneg (a0_pos S).le (norm_nonneg _)
  have hle : (S.L : ℝ)^(b.scale - 1) * (a0 S * ‖A e.2 e.1‖) ≤ t := by
    refine (mul_le_mul_of_nonneg_right hp hn).trans ?_
    calc
      _ = vectorBlockSpacing S e.1 * ‖A e.2 e.1‖ := by unfold vectorBlockSpacing; ring
      _ ≤ t := hA _ _
  rw [Pi.smul_apply, Pi.smul_apply, norm_smul, aC, Complex.norm_real,
    Real.norm_of_nonneg (a0_pos S).le, ← div_eq_mul_inv]
  apply (le_div_iff₀ hr).mpr
  have hPow : (S.L : ℝ)^b.scale = (S.L : ℝ)^(b.scale - 1) * S.L := by
    rw [← pow_succ, Nat.sub_add_cancel hb]
  rw [hPow]
  calc
    _ = (S.L : ℝ) * ((S.L : ℝ)^(b.scale - 1) * (a0 S * ‖A e.2 e.1‖)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hle hLpos.le

/-- A local perturbation of one real averaging row stays in its existing
gauge chart. The bound depends only on the links that the row reads. -/
theorem complexCurrent_moved_row_logs (U : Cfg) (b : LBond S)
    (u : Fine → GLN) (hu : ∀ x, u x ∈ G.carrier) (A : Form)
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hle : s + t ≤ 1 / 256)
    (hOld : ∀ e ∈ Bq S b.scale (initialFine S b) b.val.2.2,
      ∃ X : Mat, (U.gauge u) e.2 e.1 = expU (Complex.I • X) ∧ ‖X‖ ≤ s * ((S.L : ℝ)^b.scale)⁻¹)
    (hA : ∀ e ∈ Bq S b.scale (initialFine S b) b.val.2.2,
      ‖A e.2 e.1‖ ≤ t * ((S.L : ℝ)^b.scale)⁻¹)
    (e : Fine × Fin 4) (he : e ∈ Bq S b.scale (initialFine S b) b.val.2.2) :
    ∃ X : Mat, ((AverageHolo.moveC U A).gauge u) e.2 e.1 = expU (Complex.I • X) ∧
      ‖X‖ ≤ (2 * (s + t)) * ((S.L : ℝ)^b.scale)⁻¹ := by
  obtain ⟨Z, hZ, hZn⟩ := hOld e he
  let Y := Ad (u e.1) (A e.2 e.1)
  have hYeq : ‖Y‖ = ‖A e.2 e.1‖ :=
    SupportCont.opNorm_Ad_unitary (G.unitary _ (hu e.1)) _
  have hSum : ‖Y‖ + ‖Z‖ ≤ (s + t) * ((S.L : ℝ)^b.scale)⁻¹ := by
    rw [hYeq, add_mul]
    exact (add_le_add (hA e he) hZn).trans_eq (add_comm _ _)
  have hL : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have hPow := inv_le_one_of_one_le₀ (one_le_pow₀ (n := b.scale) hL)
  have hSmall : ‖Y‖ + ‖Z‖ ≤ 1 / 256 :=
    (hSum.trans (mul_le_of_le_one_right (add_nonneg hs ht) hPow)).trans hle
  have hp := psi_norm_le (Y := Y) (Y' := Z)
    (by linarith only [hSmall, norm_nonneg Z]) (by linarith only [hSmall, norm_nonneg Y])
    (by linarith only [hSmall, norm_nonneg Z])
  refine ⟨psi Y Z, ?_, hp.trans ((mul_le_mul_of_nonneg_left hSum (by norm_num)).trans_eq (by ring))⟩
  have hBCH : ‖Y‖ + ‖Z‖ < Real.log 2 := by linarith only [hSmall, log_two_gt_eighth]
  have hConj : expU (Complex.I • Y) =
      u e.1 * expU (Complex.I • A e.2 e.1) * (u e.1)⁻¹ := by
    simp only [expU_conj, Ad_smul, Y]
  change u e.1 * (expU (Complex.I • A e.2 e.1) * U e.2 e.1) *
    (u (e.1 + unit _ e.2))⁻¹ = _
  rw [← LatticeKappa.expU_mul_expU hBCH, ← hZ, hConj]
  simp only [Config.gauge]
  group

/-- The base plaquettes actually read by the positive-scale rows. -/
def ComplexCurrentRowPlaquettes (S : SeqDom) (U : Config N (SequenceAverages.N0 S)) (ε : ℝ) : Prop :=
  ∀ c : LBond S, 0 < c.scale → PlaqBoundHS U (rowBox S c)
    (ε*(a0 S/sp S.L S.k (c.scale-1))^2)

theorem complexCurrent_row_plaquettes_of_region (S : SeqDom)
    {F : Set (Site (SequenceAverages.N0 S))} (U : Config N (SequenceAverages.N0 S)) {ε : ℝ}
    (hRM : 4*S.L ≤ S.R*S.L^S.mM)
    (hF : ∀ c : LBond S, 0 < c.scale → rowBox S c ⊆ F)
    (hP : ∀ j ≤ S.k, PlaqBoundHS U (S.toDomSeq.Ω j ∩ F) (ε*(a0 S/sp S.L S.k j)^2)) :
    ComplexCurrentRowPlaquettes S U ε := by
  intro c hc i j x hx
  exact hP _ ((Nat.sub_le _ _).trans c.property.1) i j x
    ⟨⟨rowBox_mem_prev S hRM c hx.1,hF c hc hx.1⟩,⟨rowBox_mem_prev S hRM c hx.2.1,hF c hc hx.2.1⟩,
      ⟨rowBox_mem_prev S hRM c hx.2.2.1,hF c hc hx.2.2.1⟩,
      ⟨rowBox_mem_prev S hRM c hx.2.2.2,hF c hc hx.2.2.2⟩⟩

theorem complexCurrent_row_plaquettes_of_global (S : SeqDom)
    (U : Config N (SequenceAverages.N0 S)) {ε : ℝ} (hRM : 4*S.L ≤ S.R*S.L^S.mM)
    (hP : ∀ j ≤ S.k, PlaqBoundHS U (S.toDomSeq.Ω j) (ε*(a0 S/sp S.L S.k j)^2)) :
    ComplexCurrentRowPlaquettes S U ε := by
  intro c hc i j x hx
  exact hP _ ((Nat.sub_le _ _).trans c.property.1) i j x
    ⟨rowBox_mem_prev S hRM c hx.1,rowBox_mem_prev S hRM c hx.2.1,
      rowBox_mem_prev S hRM c hx.2.2.1,rowBox_mem_prev S hRM c hx.2.2.2⟩

/-- The physical complex average has a uniform local row bound. Its
difference from the real row is small on the same chart. -/
theorem complexCurrent_moved_average_bounds_of_row_plaquettes (hGc : IsClosed G.mats) (L : ℕ) (hL : 3 ≤ L) :
    ∃ r D : ℝ, 0 < r ∧ 0 ≤ D ∧
    ∀ S : SeqDom, S.L = L → 4 * S.L ≤ S.R * S.L ^ S.mM →
    ∀ U : Config N (SequenceAverages.N0 S), LatticeKappa.IsGField G U →
    ∀ {εp α : ℝ}, 0 ≤ εp → εp ≤ r → 0 ≤ α → α ≤ r →
      ComplexCurrentRowPlaquettes S U εp →
      ∀ A : Form1 N (SequenceAverages.N0 S),
        (∀ i x, vectorBlockSpacing S x * ‖A i x‖ ≤ α) →
      let V := AverageHolo.moveC U (aC S • A)
      ∀ (c : LBond S) (B : Form1 N (SequenceAverages.N0 S)),
        let m := (((S.L : ℝ)^c.scale)^4)⁻¹ *
          ∑ e ∈ Bq S c.scale (initialFine S c) c.val.2.2, ‖B e.2 e.1‖
        ‖Q[S, V] B c‖ ≤ 3 * m ∧ ‖Q[S, V] B c - Q[S, U] B c‖ ≤ D * (εp + α) * m := by
  obtain ⟨d₁, C, hd₁, hC, hdiff⟩ := Qat_diff_le_of_box_logs_uniform_active G hGc (NeZero.pos N) L hL
  obtain ⟨d₂, hd₂, hcov⟩ := Qseq_gauge_of_box_logs_uniform_active G hGc (NeZero.pos N) L hL
  let K := 19 * Real.sqrt N * (L : ℝ)^2
  let d := min (min (d₁ / 2) (d₂ / 2)) (min (1 / 256) (1 / (2 * (C + 1))))
  let r := d / (K + L + 1)
  let D := 3 * C * (K + L)
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hd : 0 < d := lt_min (lt_min (by positivity) (by positivity)) (lt_min (by norm_num) (by positivity))
  have hr : 0 < r := div_pos hd (by positivity)
  have hD : 0 ≤ D := by dsimp [D]; positivity
  refine ⟨r, D, hr, hD, ?_⟩
  intro S hSL hRM U hU εp α hεp hεpr hα hαr hP A hA V c B m
  let s := K * εp
  let t := (L : ℝ) * α
  let p := 2 * (s + t)
  have hs : 0 ≤ s := mul_nonneg hK hεp
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have hp : 0 ≤ p := by dsimp [p]; positivity
  have hst : s + t ≤ d := by
    have hrmul := (le_div_iff₀ (show 0 < K + (L : ℝ) + 1 by positivity)).mp (le_rfl : r ≤ r)
    change r * (K + (L : ℝ) + 1) ≤ d at hrmul
    dsimp only [s, t]
    have hε := mul_le_mul_of_nonneg_left hεpr hK
    have ha := mul_le_mul_of_nonneg_left hαr (Nat.cast_nonneg L : (0 : ℝ) ≤ L)
    linarith only [hrmul, hε, ha, hr.le]
  have hpd₁ : p ≤ d₁ := by
    have hle := hst.trans ((min_le_left _ _).trans (min_le_left _ _))
    dsimp [p]
    linarith only [hle]
  have hpd₂ : p ≤ d₂ := by
    have hle := hst.trans ((min_le_left _ _).trans (min_le_right _ _))
    dsimp [p]
    linarith only [hle]
  have hsp : s ≤ p := by dsimp [p]; linarith only [hs, ht]
  have hδ : s + t ≤ 1 / 256 := hst.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hCε : C * p ≤ 1 := by
    have hle := (le_div_iff₀ (show 0 < 2 * (C + 1) by positivity)).mp
      (hst.trans ((min_le_right _ _).trans (min_le_right _ _)))
    dsimp [p]
    nlinarith only [hle, add_nonneg hs ht]
  have hn (l : ℕ) (hl : l < S.k) : 4 * hS S + 4 ≤ MultiscaleAverages.nn (hS S) S.mT S.k l :=
    RetainedInteriorAveragesStep.level_size S hl
  have hm : 0 ≤ m := by
    have hLp : (0 : ℝ) < S.L := by exact_mod_cast S.Lpos
    dsimp [m]
    positivity
  by_cases h₀ : c.scale = 0
  · have hEq (W : Config N (SequenceAverages.N0 S)) :
        Q[S, W] B c = Q[S, oneC] B c := by rw [Qseq_scale_zero _ _ _ _ _ _ h₀, Qseq_scale_zero _ _ _ _ _ _ h₀]
    rw [hEq V, hEq U, sub_self, norm_zero]
    have hF := Qat_one_le_active S B (rowIndex_mem S c) hn
    change ‖Qat S oneC B (rowIndex S c)‖ ≤ _ at hF
    rw [qseq_rowIndex S oneC B c]
    refine ⟨hF.trans ?_, by positivity⟩
    change 2 * (((S.L : ℝ)^c.scale)^4)⁻¹ *
      (∑ e ∈ Bq S c.scale (initialFine S c) c.val.2.2, ‖B e.2 e.1‖) ≤ 3 * m
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_right (by norm_num) hm
  have hpos := Nat.pos_of_ne_zero h₀
  have hSmall : 12 * Real.sqrt N * (S.L : ℝ)^2 * εp ≤ 1 / 4 := by
    rw [hSL]
    have h0 : 19 * Real.sqrt N * (L : ℝ)^2 * εp ≤ 1 / 256 := le_trans (le_add_of_nonneg_right ht) hδ
    nlinarith only [h0, show 0 ≤ Real.sqrt N * (L : ℝ)^2 * εp by positivity]
  obtain ⟨u, hu, hlogs⟩ := rowBox_gauge_logs_on_box S U hU hεp hSmall c hpos (hP c hpos)
  have hUlog (e : Site (SequenceAverages.N0 S) × Fin 4)
      (he : e ∈ Bq S c.scale (initialFine S c) c.val.2.2) :
      ∃ X : Mat, (U.gauge u) e.2 e.1 = expU (Complex.I • X) ∧ ‖X‖ ≤ s * ((S.L : ℝ)^c.scale)⁻¹ := by
    have h := (Finset.mem_filter.mp he).2
    obtain ⟨X, hX, hnX⟩ := hlogs ⟨e.1, e.2, true⟩ (Xc_subset_rowBox S c h.1) (Xc_subset_rowBox S c h.2)
    exact ⟨X, hX, by simpa only [s, K, hSL] using hnX⟩
  have hVlog (e : Site (SequenceAverages.N0 S) × Fin 4)
      (he : e ∈ Bq S c.scale (initialFine S c) c.val.2.2) :
      ∃ X : Mat, (V.gauge u) e.2 e.1 = expU (Complex.I • X) ∧ ‖X‖ ≤ p * ((S.L : ℝ)^c.scale)⁻¹ :=
    complexCurrent_moved_row_logs S U c u hu (aC S • A) hs ht hδ hUlog
      (fun e he => by simpa only [t, hSL] using complexCurrent_moved_row_size S hRM c hpos A hα hA e he)
      e he
  have hUcov := hcov S hSL hn U c u hu hs (hsp.trans hpd₂) hUlog
  have hVcov := hcov S hSL hn V c u hu hp hpd₂ hVlog
  have hUdiff := hdiff S hSL hn (rowIndex_mem S c) (U.gauge u) hs (hsp.trans hpd₁) hUlog
  have hVdiff := hdiff S hSL hn (rowIndex_mem S c) (V.gauge u) hp hpd₁ hVlog
  have hBsum : (∑ e ∈ Bq S c.scale (initialFine S c) c.val.2.2, ‖AdF1 u B e.2 e.1‖) =
      ∑ e ∈ Bq S c.scale (initialFine S c) c.val.2.2, ‖B e.2 e.1‖ :=
    Finset.sum_congr rfl fun e _ => SupportCont.opNorm_Ad_unitary (G.unitary _ (hu e.1)) _
  constructor
  · have hdiff' (F : Form1 N (SequenceAverages.N0 S)) :
        ‖Q[S, V.gauge u] F c - Q[S, oneC] F c‖ ≤ C * p * (((S.L : ℝ)^c.scale)^4)⁻¹ *
          ∑ e ∈ Bq S c.scale (initialFine S c) c.val.2.2, ‖F e.2 e.1‖ := by
      simpa only [qseq_rowIndex, rowIndex] using hVdiff F
    have h := supportedRow_norm S hn V c u hu hCε hdiff' hVcov B
    simpa only [m, mul_assoc] using h
  have hDiff : ‖Q[S, V] B c - Q[S, U] B c‖ =
      ‖Q[S, V.gauge u] (AdF1 u B) c - Q[S, U.gauge u] (AdF1 u B) c‖ := by
    rw [hVcov, hUcov, ← Ad_sub, SupportCont.opNorm_Ad_unitary (G.unitary _ (hu (initialFine S c)))]
  rw [hDiff]
  let f := Q[S, oneC] (AdF1 u B) c
  have htri : ‖Q[S, V.gauge u] (AdF1 u B) c - Q[S, U.gauge u] (AdF1 u B) c‖ ≤
      ‖Q[S, V.gauge u] (AdF1 u B) c - f‖ + ‖Q[S, U.gauge u] (AdF1 u B) c - f‖ := by
    simpa only [dist_eq_norm, norm_sub_rev f] using
      dist_triangle (Q[S, V.gauge u] (AdF1 u B) c) f (Q[S, U.gauge u] (AdF1 u B) c)
  have hv := hVdiff (AdF1 u B)
  have hf := hUdiff (AdF1 u B)
  change ‖Qat S (V.gauge u) (AdF1 u B) (rowIndex S c) - Qat S oneC (AdF1 u B) (rowIndex S c)‖ ≤
    C * p * (((S.L : ℝ)^c.scale)^4)⁻¹ *
      ∑ e ∈ Bq S c.scale (initialFine S c) c.val.2.2, ‖AdF1 u B e.2 e.1‖ at hv
  change ‖Qat S (U.gauge u) (AdF1 u B) (rowIndex S c) - Qat S oneC (AdF1 u B) (rowIndex S c)‖ ≤
    C * s * (((S.L : ℝ)^c.scale)^4)⁻¹ *
      ∑ e ∈ Bq S c.scale (initialFine S c) c.val.2.2, ‖AdF1 u B e.2 e.1‖ at hf
  rw [← qseq_rowIndex, ← qseq_rowIndex, hBsum, mul_assoc (C * p)] at hv
  rw [← qseq_rowIndex, ← qseq_rowIndex, hBsum, mul_assoc (C * s)] at hf
  refine htri.trans ((add_le_add hv hf).trans ?_)
  change C * p * m + C * s * m ≤ D * (εp + α) * m
  rw [← add_mul]
  apply mul_le_mul_of_nonneg_right _ hm
  dsimp [D, p, s, t]
  nlinarith only [mul_nonneg (mul_nonneg hC hK) hα,
    mul_nonneg (mul_nonneg hC (Nat.cast_nonneg L)) hεp,
    mul_nonneg (mul_nonneg hC (Nat.cast_nonneg L)) hα]

/-- The physical complex average has a uniform local row bound. Its
difference from the real row is small on the same chart. -/
theorem complexCurrent_moved_average_bounds (hGc : IsClosed G.mats) (L : ℕ) (hL : 3 ≤ L) :
    ∃ r D : ℝ, 0 < r ∧ 0 ≤ D ∧
    ∀ S : SeqDom, S.L = L → 4 * S.L ≤ S.R * S.L ^ S.mM →
    ∀ U : Config N (SequenceAverages.N0 S), LatticeKappa.IsGField G U →
    ∀ {εp α : ℝ}, 0 ≤ εp → εp ≤ r → 0 ≤ α → α ≤ r →
      (∀ j ≤ S.k, PlaqBoundHS U (S.toDomSeq.Ω j) (εp * (a0 S / sp S.L S.k j)^2)) →
      ∀ A : Form1 N (SequenceAverages.N0 S),
        (∀ i x, vectorBlockSpacing S x * ‖A i x‖ ≤ α) →
      let V := AverageHolo.moveC U (aC S • A)
      ∀ (c : LBond S) (B : Form1 N (SequenceAverages.N0 S)),
        let m := (((S.L : ℝ)^c.scale)^4)⁻¹ *
          ∑ e ∈ Bq S c.scale (initialFine S c) c.val.2.2, ‖B e.2 e.1‖
        ‖Q[S, V] B c‖ ≤ 3 * m ∧ ‖Q[S, V] B c - Q[S, U] B c‖ ≤ D * (εp + α) * m := by
  obtain ⟨r,D,hr,hD,h⟩ := complexCurrent_moved_average_bounds_of_row_plaquettes hGc L hL
  refine ⟨r,D,hr,hD,?_⟩
  intro S hSL hRM U hU εp α hεp hεr hα hαr hP
  exact h S hSL hRM U hU hεp hεr hα hαr (complexCurrent_row_plaquettes_of_global S U hRM hP)
end

end CoreLean.RetainedVariational
