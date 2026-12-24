module

public import CoreLean.PropagatorsCorGaugeTrivialVectorL2

@[expose] public section

/-! Second-order vector Green estimates at a gauge-trivial background. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom SFBounds SFBox SFLocal SequenceAverages SequenceOperators SmallFieldBlocks
  VecUnits RegularAverages
open scoped Matrix.Norms.L2Operator

variable {N : ℕ} [NeZero N] {S : SeqDom}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Site[" T "]" => Site (SequenceAverages.N0 T)
local notation "Forms[" T "]" => Form1 N (SequenceAverages.N0 T)
local notation "oneC" => RelativeAverage.oneC (N := N)
set_option quotPrecheck false in
local notation "block[" T "," y "]" =>
  Blk (T).toDomSeq ((T).toDomSeq.sc (Subtype.val y)) (Subtype.val y)

private noncomputable def blockIndicator (Y : Finset Site[S]) (x : Site[S]) : ℝ :=
  if x ∈ Y then 1 else 0

private lemma blockIndicator_off (Y : Finset Site[S]) (x : Site[S]) (hx : x ∉ Y) :
    blockIndicator Y x = 0 := by simp [blockIndicator, hx]

private lemma blockIndicator_bound (Y : Finset Site[S]) (x : Site[S]) :
    |blockIndicator Y x| ≤ 1 := by
  by_cases hx : x ∈ Y <;> simp [blockIndicator, hx]

private lemma sum_blockIndicator (Y : Finset Site[S]) (f : Site[S] → ℝ) :
    (∑ x, blockIndicator Y x ^ 2 * f x) = ∑ x ∈ Y, f x := by
  have he : Finset.univ.filter (fun x => x ∈ Y) = Y := by ext x; simp
  rw [← he, Finset.sum_filter]
  exact Finset.sum_congr rfl fun x _ => by by_cases hx : x ∈ Y <;> simp [blockIndicator, hx]

omit [NeZero N] in
private lemma vectorSqrtNorm (J : Forms[S]) :
    √(∑ x : Site[S], nsq fun i => J i x) = n2 J := by
  unfold nsq n2
  rw [Fintype.sum_prod_type, Finset.sum_comm]

omit [NeZero N] in
private lemma vectorRestrictedSqrtNorm (Y : Finset Site[S]) (J : Forms[S]) :
    √(∑ x, blockIndicator Y x ^ 2 * nsq fun i => J i x) =
      n2 (restr (↑Y : Set Site[S]) J) := by
  rw [sum_blockIndicator, n2_restr_finset]
  rfl

omit [NeZero N] in
private lemma vectorSecondOutput_of_square (Y : Finset Site[S])
    (J : Fin 4 → Fin 4 → Forms[S]) (κ ν : Fin 4) :
    n2 (restr (↑Y : Set Site[S]) (J κ ν)) ≤
      √(∑ x, blockIndicator Y x ^ 2 * ∑ k, ∑ l, nsq fun i => J k l i x) := by
  rw [← vectorRestrictedSqrtNorm]
  refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun x _ =>
    mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
  exact (Finset.single_le_sum (fun l _ => nsq_nonneg (fun i => J κ l i x))
    (Finset.mem_univ ν)).trans
    (Finset.single_le_sum
      (fun k _ => Finset.sum_nonneg fun l _ => nsq_nonneg (fun i => J k l i x))
      (Finset.mem_univ κ))

private def singleVectorSource (κ ν : Fin 4) (J : Forms[S]) (k l : Fin 4) : Forms[S] :=
  if k = κ ∧ l = ν then J else 0

private lemma sum_direction_pair {M : Type*} [AddCommMonoid M]
    (f : Fin 4 → Fin 4 → M) (κ ν : Fin 4)
    (hoff : ∀ k l, (k ≠ κ ∨ l ≠ ν) → f k l = 0) :
    (∑ k, ∑ l, f k l) = f κ ν := by
  rw [Finset.sum_eq_single κ]
  · rw [Finset.sum_eq_single ν]
    · intro l _ hl
      exact hoff κ l (Or.inr hl)
    · simp
  · intro k _ hk
    exact Finset.sum_eq_zero fun l _ => hoff k l (Or.inl hk)
  · simp

omit [NeZero N] in
private lemma singleVectorSource_norm (κ ν : Fin 4) (J : Forms[S]) :
    √(∑ x : Site[S], ∑ k, ∑ l, nsq fun i => singleVectorSource κ ν J k l i x) = n2 J := by
  rw [← vectorSqrtNorm]
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  refine (sum_direction_pair _ κ ν ?_).trans ?_
  · intro k l h
    have hh : ¬ (k = κ ∧ l = ν) := fun he => h.elim (fun hk => hk he.1) (fun hl => hl he.2)
    simp [singleVectorSource, hh, nsq, hs2, ntr]
  · simp [singleVectorSource]

private lemma singleVectorSource_apply (V : Config N (SequenceAverages.N0 S))
    (b d : Bool) (κ ν : Fin 4) (J : Forms[S]) :
    (∑ k, ∑ l, vectorSignedDiff b (a0 S : ℂ) V k
      (vectorSignedDiff d (a0 S : ℂ) V l (singleVectorSource κ ν J k l))) =
      vectorSignedDiff b (a0 S : ℂ) V κ (vectorSignedDiff d (a0 S : ℂ) V ν J) := by
  refine (sum_direction_pair _ κ ν ?_).trans ?_
  · intro k l h
    have hh : ¬ (k = κ ∧ l = ν) := fun he => h.elim (fun hk => hk he.1) (fun hl => hl he.2)
    simp [singleVectorSource, hh]
  · simp [singleVectorSource]

/-- The small-field coefficient for vector Green estimates. -/
noncomputable def vectorCoefficient (T : SeqDom) (N : ℕ)
    (c KoW CW' Koₜ Cₜ : ℝ) : ℝ :=
  CsV T N (dsf0 T) c (cDec T N (dsf0 T) c (etaW T N KoW CW' c) Cₜ Koₜ (dsf1 T N))

/-- The vector coefficient depends on a sequence only through its scale base. -/
lemma vectorCoefficient_congr {T R : SeqDom} (h : T.L = R.L) (N : ℕ)
    (c KoW CW' Koₜ Cₜ : ℝ) :
    vectorCoefficient T N c KoW CW' Koₜ Cₜ = vectorCoefficient R N c KoW CW' Koₜ Cₜ := by
  have hd₀ := dsf0_congr h
  have hd₁ := dsf1_congr h N
  unfold vectorCoefficient CsV etaW cDec Econj epsQ Kcomp KDL KPL ScalarHyp.CPd ScalarHyp.CPdA
    ScalarHyp.CPdB1 ScalarHyp.CPdB2 ScalarHyp.CPdB3 ScalarHyp.CPdB4 CTd CD CPvU ScalarHyp.CPg
    CPk Cg Cd Cv C2 CTh CF Ksf Ksfb Csc
  simp only [hd₀, hd₁, c1_congr h, thetaB_congr h, h]

private noncomputable def vectorSecondCoefficient (T : SeqDom) (N : ℕ)
    (backward : Bool) (c KoW CW' Koₜ Cₜ : ℝ) : ℝ :=
  (if backward then K2Lb else K2L) T (dsf1 T N) (vectorCoefficient T N c KoW CW' Koₜ Cₜ)
    (864 * Real.sqrt 8 * N * (T.L : ℝ) ^ 8)

private lemma vectorSecondCoefficient_congr {T R : SeqDom} (h : T.L = R.L) (N : ℕ)
    (backward : Bool) (c KoW CW' Koₜ Cₜ : ℝ) :
    vectorSecondCoefficient T N backward c KoW CW' Koₜ Cₜ =
      vectorSecondCoefficient R N backward c KoW CW' Koₜ Cₜ := by
  cases backward <;> simp only [vectorSecondCoefficient, Bool.false_eq_true, ite_false, ite_true,
    K2L, K2Lb, Kdd, KddSh, K2b, CF, dsf1_congr h N, vectorCoefficient_congr h N,
    c1_congr h, h]
-- Use one pullback and the same block-norm conversion for both second-order profiles.
/-- The physical second-output and double-source block bounds on the
gauge-trivial vector Green operator, with either sign at both stencils. -/
theorem retained_vector_second_l2_of_gauge_trivial (R : SeqDom) (G : GaugeGroup N)
    (hGc : IsClosed G.mats) (hG : G.LieInput) (hconn : IsConnected (G.carrier : Set Matˣ)) :
    ∃ m : ℕ, 2 ≤ m ∧ ∃ αmax r B : ℝ, 0 < αmax ∧ 0 < r ∧ 0 ≤ B ∧
      ∀ S : SeqDom, S.L = R.L → m ≤ S.mM → 21 * R.L ≤ S.R →
      ∀ ΩD : Set (Tor (ellT S.L S.mT)), WideDom S (S.ef ⁻¹' ΩD) →
      ∀ u : Site[S] → Matˣ, (∀ x, u x ∈ G.carrier) →
      ∀ (A : Forms[S]) (α : ℝ), 0 ≤ α → α ≤ αmax →
        (∀ μ x, x ∈ nearD S (S.ef ⁻¹' ΩD) → A μ x ∈ G.lieC) →
        RegCovFieldOn S (nearD S (S.ef ⁻¹' ΩD)) ((oneC).gauge u) A α →
        let D := S.ef ⁻¹' ΩD
        let V := AverageHolo.moveC ((oneC).gauge u) (truncD S D A)
        let F := GsD S hG (fun _ => True) (fun W => LogM (W : Mat)) V 1 D (PairConcrete.aC_ne S)
        ∀ (y p : Bp S) (b d : Bool) (κ ν : Fin 4) (J : Forms[S]),
          SuppIn (↑block[S,p] : Set Site[S]) J →
          let out (v : Forms[S]) := n2 (restr (↑block[S,y] : Set Site[S]) v)
          let diff (s : Bool) := vectorSignedDiff s (a0 S : ℂ) V
          let E := B * Real.exp (-(r * dB S y p)) * n2 J
          out (diff b κ (diff d ν (F J))) ≤ E ∧ out (F (diff b κ (diff d ν J))) ≤ E := by
  classical
  obtain ⟨m_ff, hm_ff, a_ff, ha_ff, w_ff, W_ff, t_ff, T_ff, h_ff⟩ :=
    Gs_l2_second_sfG G hGc hG (NeZero.pos N) hconn R.L R.three_le_L
  obtain ⟨m_bw, hm_bw, a_bw, ha_bw, w_bw, W_bw, t_bw, T_bw, h_bw⟩ :=
    Gs_l2_second_bw_sfG G hGc hG (NeZero.pos N) hconn R.L R.three_le_L
  obtain ⟨m_srcBB, hm_srcBB, a_srcBB, ha_srcBB, w_srcBB, W_srcBB, t_srcBB, T_srcBB, h_srcBB⟩ :=
    Gs_l2_dual_sfG G hGc hG (NeZero.pos N) hconn R.L R.three_le_L
  obtain ⟨m_srcBF, hm_srcBF, a_srcBF, ha_srcBF, w_srcBF, W_srcBF, t_srcBF, T_srcBF, h_srcBF⟩ :=
    Gs_l2_dual_bwfw_sfG G hGc hG (NeZero.pos N) hconn R.L R.three_le_L
  obtain ⟨m_srcFB, hm_srcFB, a_srcFB, ha_srcFB, w_srcFB, W_srcFB, t_srcFB, T_srcFB, h_srcFB⟩ :=
    Gs_l2_dual_fwbw_sfG G hGc hG (NeZero.pos N) hconn R.L R.three_le_L
  obtain ⟨m_srcFF, hm_srcFF, a_srcFF, ha_srcFF, w_srcFF, W_srcFF, t_srcFF, T_srcFF, h_srcFF⟩ :=
    Gs_l2_dual_fwfw_sfG G hGc hG (NeZero.pos N) hconn R.L R.three_le_L
  let m := max m_ff (max m_bw (max m_srcBB (max m_srcBF (max m_srcFB m_srcFF))))
  let c := min a_ff (min a_bw (min a_srcBB (min a_srcBF (min a_srcFB a_srcFF))))
  have hc : 0 < c := by simp only [c, lt_min_iff]; exact ⟨ha_ff, ha_bw, ha_srcBB, ha_srcBF, ha_srcFB, ha_srcFF⟩
  let coeff (T : SeqDom) : Fin 6 → ℝ :=
    ![vectorSecondCoefficient T N false c w_ff W_ff t_ff T_ff,
      vectorSecondCoefficient T N true c w_bw W_bw t_bw T_bw,
      vectorSecondCoefficient T N false c w_srcBB W_srcBB t_srcBB T_srcBB,
      vectorSecondCoefficient T N true c w_srcBF W_srcBF t_srcBF T_srcBF,
      vectorSecondCoefficient T N true c w_srcFB W_srcFB t_srcFB T_srcFB,
      vectorSecondCoefficient T N true c w_srcFF W_srcFF t_srcFF T_srcFF]
  let B := ∑ i, |coeff R i|
  have hB : 0 ≤ B := Finset.sum_nonneg fun _ _ => abs_nonneg _
  let r := 7 / 8 * dsf1 R N
  refine ⟨m, hm_ff.trans (le_max_left _ _), c / (R.L : ℝ) ^ 2, r, B,
    div_pos hc (pow_pos (CoreLean.SFBox.SeqDomBox.L_pos' R) _), mul_pos (by norm_num) (dsf1_pos R N), hB, ?_⟩
  intro S hSL hm hR ΩD hWide u hu A α hα hSmall hAc hA Ω V F
  have hm' : m_ff ≤ S.mM ∧ m_bw ≤ S.mM ∧ m_srcBB ≤ S.mM ∧ m_srcBF ≤ S.mM ∧
      m_srcFB ≤ S.mM ∧ m_srcFF ≤ S.mM := by simpa only [m, max_le_iff] using hm
  obtain ⟨hm_ff, hm_bw, hm_srcBB, hm_srcBF, hm_srcFB, hm_srcFF⟩ := hm'
  have hc' : c ≤ a_ff ∧ c ≤ a_bw ∧ c ≤ a_srcBB ∧ c ≤ a_srcBF ∧ c ≤ a_srcFB ∧
      c ≤ a_srcFF := by simpa only [c, le_min_iff] using (le_refl c)
  obtain ⟨hc_ff, hc_bw, hc_srcBB, hc_srcBF, hc_srcFB, hc_srcFF⟩ := hc'
  have hCoeff (i : Fin 6) : coeff S i ≤ B := by
    have he : coeff S = coeff R := by simp only [coeff, vectorSecondCoefficient_congr hSL N]
    rw [he]
    exact (le_abs_self _).trans
      (Finset.single_le_sum (fun j _ => abs_nonneg (coeff R j)) (Finset.mem_univ i))
  let v (x : Site[S]) := (u x)⁻¹
  let X := truncD S Ω (AdF1 v A)
  obtain ⟨hX, hXc, hCfg⟩ := gauge_trivial_relative_field G hGc hG hconn Ω u hu A hα hAc hA
  have hα' : (S.L : ℝ) ^ 2 * α ≤ c := by
    rw [hSL, mul_comm]
    exact (le_div_iff₀ (pow_pos (CoreLean.SFBox.SeqDomBox.L_pos' R) _)).mp hSmall
  have hReg : RegFieldOn S Ω X c := ⟨fun j x i hx h₀ h₁ =>
    (hX.hA j x i hx h₀ h₁).trans (mul_le_mul_of_nonneg_right hα' (by positivity)),
    fun j x i k hx hx' h₀ h₁ =>
      (hX.hdA j x i k hx hx' h₀ h₁).trans (mul_le_mul_of_nonneg_right hα' (by positivity))⟩
  have row_ff := @h_ff S hSL hm_ff hR X c Ω hWide.hwide hReg hc.le hc_ff hXc u hu
  have row_bw := @h_bw S hSL hm_bw hR X c Ω hWide.hwide hReg hc.le hc_bw hXc u hu
  have row_srcBB := @h_srcBB S hSL hm_srcBB hR X c Ω hWide.hwide hReg hc.le hc_srcBB hXc u hu
  have row_srcBF := @h_srcBF S hSL hm_srcBF hR X c Ω hWide.hwide hReg hc.le hc_srcBF hXc u hu
  have row_srcFB := @h_srcFB S hSL hm_srcFB hR X c Ω hWide.hwide hReg hc.le hc_srcFB hXc u hu
  have row_srcFF := @h_srcFF S hSL hm_srcFF hR X c Ω hWide.hwide hReg hc.le hc_srcFF hXc u hu
  let U := (cfgX (truncD S Ω X)).gauge u
  have hU : U = V := hCfg
  dsimp only [F]
  rw [← hU]
  let P := GsD S hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 Ω (PairConcrete.aC_ne S)
  intro y p b d κ ν J hJ
  let out (w : Forms[S]) := n2 (restr (↑block[S,y] : Set Site[S]) w)
  let diff (s : Bool) := vectorSignedDiff s (a0 S : ℂ) U
  let E := B * Real.exp (-(r * dB S y p)) * n2 J
  change out (diff b κ (diff d ν (P J))) ≤ E ∧ out (P (diff b κ (diff d ν J))) ≤ E
  let Y := block[S,y]
  let h := blockIndicator Y
  have hOff : ∀ x, x ∉ block[S,y] → h x = 0 := blockIndicator_off Y
  have hBound : ∀ x, |h x| ≤ 1 := blockIndicator_bound Y
  have hOne : (0 : ℝ) ≤ 1 := by norm_num
  have hAd (J : Forms[S]) : AdF1 u (AdF1 v J) = J := AdF1_inv u J
  have hPull (J : Forms[S]) (hJ : SuppIn (↑block[S,p] : Set Site[S]) J) :
      ∀ i x, x ∉ block[S,p] → AdF1 v J i x = 0 := fun i x hx => by simp [AdF1, Ad, hJ i x hx]
  have hZero (U' : Config N (SequenceAverages.N0 S)) :
      DsUc U' (0 : Fin 4 → Forms[S]) = 0 := by
    funext i x
    simp [DsUc, Dbw, Ad]
  have hDiff (s : Bool) (i k : Fin 4) (w : Forms[S]) :
      diff s i w k = signedDiff s (a0 S : ℂ) U i (w k) :=
    funext (vectorSignedDiff_apply s (a0 S : ℂ) U i w k)
  let w := Real.exp (-(r * dB S y p))
  have hRate : Real.exp (-(7 / 8 * dsf1 S N * S.dF y.1 p.1)) = w := by
    simp only [dsf1_congr hSL N, w, r, dB]
  have coeff_ff : K2L S (dsf1 S N) (vectorCoefficient S N c w_ff W_ff t_ff T_ff)
      (864 * Real.sqrt 8 * N * (S.L : ℝ) ^ 8) = coeff S 0 := rfl
  have coeff_bw : K2Lb S (dsf1 S N) (vectorCoefficient S N c w_bw W_bw t_bw T_bw)
      (864 * Real.sqrt 8 * N * (S.L : ℝ) ^ 8) = coeff S 1 := rfl
  have coeff_srcBB : K2L S (dsf1 S N) (vectorCoefficient S N c w_srcBB W_srcBB t_srcBB T_srcBB)
      (864 * Real.sqrt 8 * N * (S.L : ℝ) ^ 8) = coeff S 2 := rfl
  have coeff_srcBF : K2Lb S (dsf1 S N) (vectorCoefficient S N c w_srcBF W_srcBF t_srcBF T_srcBF)
      (864 * Real.sqrt 8 * N * (S.L : ℝ) ^ 8) = coeff S 3 := rfl
  have coeff_srcFB : K2Lb S (dsf1 S N) (vectorCoefficient S N c w_srcFB W_srcFB t_srcFB T_srcFB)
      (864 * Real.sqrt 8 * N * (S.L : ℝ) ^ 8) = coeff S 4 := rfl
  have coeff_srcFF : K2Lb S (dsf1 S N) (vectorCoefficient S N c w_srcFF W_srcFF t_srcFF T_srcFF)
      (864 * Real.sqrt 8 * N * (S.L : ℝ) ^ 8) = coeff S 5 := rfl
  have hEnlarge (i : Fin 6) (z : ℝ) (hz : z ≤ coeff S i * w * n2 J) : z ≤ E :=
    hz.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (hCoeff i) (Real.exp_pos _).le) (n2_nonneg _))
  constructor
  · have rawFF := @row_ff y.1 p.1 y.2 p.2 (AdF1 v J) (hPull J hJ) h 1 hOne hOff hBound
    obtain ⟨rawBF, rawFB, rawBB⟩ :=
      @row_bw y.1 p.1 y.2 p.2 (AdF1 v J) (hPull J hJ) h 1 hOne hOff hBound
    simp only [hAd, hZero, add_zero, vectorSqrtNorm, hRate, one_mul] at rawFF rawBF rawFB rawBB
    refine (vectorSecondOutput_of_square Y (fun k l => diff b k (diff d l (P J))) κ ν).trans ?_
    cases b <;> cases d
    all_goals simp only [hDiff, signedDiff, Bool.false_eq_true, ite_false, ite_true]
    · refine hEnlarge 1 _ ?_
      rw [← coeff_bw]
      exact rawBB
    · refine hEnlarge 1 _ ?_
      rw [← coeff_bw]
      exact rawBF
    · refine hEnlarge 1 _ ?_
      rw [← coeff_bw]
      exact rawFB
    · refine hEnlarge 0 _ ?_
      rw [← coeff_ff]
      exact rawFF
  · let K := singleVectorSource κ ν J
    have hK (k l : Fin 4) : SuppIn (↑block[S,p] : Set Site[S]) (K k l) := by
      intro i x hx
      by_cases he : k = κ ∧ l = ν <;> simp [K, singleVectorSource, he, hJ i x hx]
    let K' (k l : Fin 4) := AdF1 v (K k l)
    have hK' (k l i : Fin 4) (x : Site[S]) (hx : x ∉ block[S,p]) : K' k l i x = 0 :=
      hPull (K k l) (hK k l) i x hx
    have hK₂ (k l : Fin 4) : AdF1 u (K' k l) = K k l := hAd _
    have hKnorm : √(∑ x : Site[S], ∑ k, ∑ l, nsq fun i => K k l i x) = n2 J :=
      singleVectorSource_norm κ ν J
    have hSum :
        (fun i => ∑ k, ∑ l, signedDiff b (a0 S : ℂ) U k
          (signedDiff d (a0 S : ℂ) U l (K k l i))) = diff b κ (diff d ν J) := by
      rw [← singleVectorSource_apply U b d κ ν J]
      funext i x
      have hPoint (s : Bool) (j k : Fin 4) (f : Forms[S]) :
          vectorSignedDiff s (a0 S : ℂ) U j f k = signedDiff s (a0 S : ℂ) U j (f k) :=
        funext (vectorSignedDiff_apply s (a0 S : ℂ) U j f k)
      simp only [K, Finset.sum_apply, hPoint]
    have raw_srcBB := @row_srcBB y.1 p.1 y.2 p.2 h 1 hOne hOff hBound K' hK'
    have raw_srcBF := @row_srcBF y.1 p.1 y.2 p.2 h 1 hOne hOff hBound K' hK'
    have raw_srcFB := @row_srcFB y.1 p.1 y.2 p.2 h 1 hOne hOff hBound K' hK'
    have raw_srcFF := @row_srcFF y.1 p.1 y.2 p.2 h 1 hOne hOff hBound K' hK'
    simp only [hK₂, hKnorm, hRate, one_mul] at raw_srcBB raw_srcBF raw_srcFB raw_srcFF
    change n2 (restr (↑Y : Set Site[S]) (P (diff b κ (diff d ν J)))) ≤ _
    rw [← hSum, ← vectorRestrictedSqrtNorm]
    cases b <;> cases d
    all_goals simp only [signedDiff, Bool.false_eq_true, ite_false, ite_true]
    · refine hEnlarge 2 _ ?_
      rw [← coeff_srcBB]
      exact raw_srcBB
    · refine hEnlarge 3 _ ?_
      rw [← coeff_srcBF]
      exact raw_srcBF
    · refine hEnlarge 4 _ ?_
      rw [← coeff_srcFB]
      exact raw_srcFB
    · refine hEnlarge 5 _ ?_
      rw [← coeff_srcFF]
      exact raw_srcFF

omit [NeZero N] in
private lemma vectorL2Kernel_mono (V : Config N (SequenceAverages.N0 S))
    (F : Module.End ℂ (Forms[S])) {ρ C B : ℝ} (hCB : C ≤ B)
    (hF : ClippedVectorL2Kernel S V F ρ C) : ClippedVectorL2Kernel S V F ρ B := by
  intro y p hy hp s hs J K hJ hK h H hH hSupp hBound div v W
  obtain ⟨hv, hg⟩ := hF hy hp s hs J K hJ hK h H hH hSupp hBound
  have hW : (Real.exp (2 * ρ) * Real.exp (-(ρ * S.dF y p)) * H) *
      (C * Real.exp (2 * ρ) * (s * (S.L : ℝ) ^ S.toDomSeq.sc p *
        √(∑ x, nsq fun k => J k x) + √(∑ x, ∑ μ : Fin 4, nsq fun k => K μ k x))) ≤ W := by
    dsimp only [W]
    have hs₀ : 0 ≤ s := hs.le
    gcongr
  exact ⟨hv.trans (mul_le_mul_of_nonneg_left hW (by positivity)),
    hg.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hW (by positivity)) (by positivity))⟩

private lemma vector_spacing_decay (S : SeqDom) (ρ r : ℝ)
    (hRatio : Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ) ≤ ρ - r)
    (y p : Bp S) :
    aB S p * Real.exp (-(ρ * dB S y p)) ≤
      (S.L : ℝ) * aB S y * Real.exp (-(r * dB S y p)) := by
  let q := Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ)
  calc
    _ ≤ ((S.L : ℝ) * aB S y * Real.exp (q * dB S y p)) *
        Real.exp (-(ρ * dB S y p)) :=
      mul_le_mul_of_nonneg_right (aB_up S y p) (Real.exp_pos _).le
    _ = (S.L : ℝ) * aB S y * Real.exp ((q - ρ) * dB S y p) := by
      rw [mul_assoc, ← Real.exp_add]
      ring_nf
    _ ≤ _ := by
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_)
        (mul_nonneg (Nat.cast_nonneg _) (aB_pos S y).le)
      have hh := mul_le_mul_of_nonneg_right hRatio (dB_nonneg S y p)
      change q * dB S y p ≤ (ρ - r) * dB S y p at hh
      linarith
-- Choose the first and second block estimates with one rounding of the thresholds.
/-- All six directional block profiles for the gauge-trivial retained
vector inverse, at common coefficients and a common positive decay rate. -/
theorem retained_vector_l2_of_gauge_trivial (R : SeqDom) (G : GaugeGroup N)
    (hGc : IsClosed G.mats) (hG : G.LieInput) (hconn : IsConnected (G.carrier : Set Matˣ)) :
    ∃ m : ℕ, 2 ≤ m ∧ ∃ αmax r B : ℝ, 0 < αmax ∧ 0 < r ∧ 0 ≤ B ∧
      ∀ S : SeqDom, S.L = R.L → m ≤ S.mM → 21 * R.L ≤ S.R →
      ∀ ΩD : Set (Tor (ellT S.L S.mT)), WideDom S (S.ef ⁻¹' ΩD) →
      ∀ u : Site[S] → Matˣ, (∀ x, u x ∈ G.carrier) →
      ∀ (A : Forms[S]) (α : ℝ), 0 ≤ α → α ≤ αmax →
        (∀ μ x, x ∈ nearD S (S.ef ⁻¹' ΩD) → A μ x ∈ G.lieC) →
        RegCovFieldOn S (nearD S (S.ef ⁻¹' ΩD)) ((oneC).gauge u) A α →
        let V := AverageHolo.moveC ((oneC).gauge u) (truncD S (S.ef ⁻¹' ΩD) A)
        VectorWalkL2Claims S hG ΩD V B r := by
  obtain ⟨m₁, hm₁, a₁, c, KoW, CW', Koₜ, Cₜ, ha₁, _, hFirst⟩ :=
    vector_l2_kernel_of_gauge_trivial R G hGc hG hconn
  obtain ⟨m₂, _, a₂, r₂, B₂, ha₂, hr₂, hB₂, hSecond⟩ :=
    retained_vector_second_l2_of_gauge_trivial R G hGc hG hconn
  let ρ := dsf1 R N
  have hρ : 0 < ρ := dsf1_pos R N
  let r := min (ρ / 2) r₂
  have hr : 0 < r := lt_min (half_pos hρ) hr₂
  have hrρ : r ≤ ρ / 2 := min_le_left _ _
  have hrr₂ : r ≤ r₂ := min_le_right _ _
  obtain ⟨Rmin, Csum, _, hCsum, hSumm⟩ :=
    exists_vector_mixed_summation_threshold R.L R.three_le_L hρ hr
  have hL₁ : 1 < (R.L : ℝ) := by exact_mod_cast (show 1 < R.L by have := R.three_le_L; omega)
  obtain ⟨mSum, hmSum⟩ := pow_unbounded_of_one_lt Rmin hL₁
  let m := max m₁ (max m₂ mSum)
  let aLink := (1 / 32 : ℝ) / (R.L : ℝ) ^ 2
  let a := min a₁ (min a₂ aLink)
  let K := |vectorCoefficient R N c KoW CW' Koₜ Cₜ|
  let B₁ := vectorSignedL2Coefficient R.L ρ K Csum
  let B := max B₁ B₂
  refine ⟨m, hm₁.trans (le_max_left _ _), a, r, B,
    lt_min ha₁ (lt_min ha₂ (div_pos (by norm_num) (pow_pos (CoreLean.SFBox.SeqDomBox.L_pos' R) _))),
    hr, hB₂.trans (le_max_right _ _), ?_⟩
  intro S hSL hm hR ΩD hWide u hu A α hα hSmall hAc hA V
  have hm₁' : m₁ ≤ S.mM := (le_max_left _ _).trans hm
  have hm₂' : m₂ ≤ S.mM := ((le_max_left _ _).trans (le_max_right _ _)).trans hm
  have hmSum' : mSum ≤ S.mM := ((le_max_right _ _).trans (le_max_right _ _)).trans hm
  have hRm : 1 ≤ S.R * S.L ^ S.mM := Nat.mul_pos (by have := S.one_le_R; omega) (pow_pos S.Lpos _)
  have hSize : Rmin ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) := by
    have hp : Rmin ≤ (S.L : ℝ) ^ S.mM := by
      rw [hSL]
      exact hmSum.le.trans (pow_le_pow_right₀ hL₁.le hmSum')
    refine hp.trans ?_
    exact_mod_cast Nat.le_mul_of_pos_left _ (show 0 < S.R from S.one_le_R)
  have hs := hSumm S hSL hSize
  have hRatio : Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ) ≤ ρ - r := by
    have hq := hs.1.2
    norm_num at hq
    linarith
  have hαLink : (S.L : ℝ) ^ 2 * α ≤ 1 / 32 := by
    have h := hSmall.trans ((min_le_right _ _).trans (min_le_right _ _) : a ≤ aLink)
    rw [hSL, mul_comm]
    exact (le_div_iff₀ (pow_pos (CoreLean.SFBox.SeqDomBox.L_pos' R) _)).mp h
  unfold VectorWalkL2Claims
  intro Ω a₀ P Δ F y p J hJ b d κ ν Y D₁ D₂ E
  have hLinks := gauge_trivial_vector_link_hs_bounds G hGc hG hconn Ω u hu A hα hαLink hAc hA
  have hRaw : ClippedVectorL2Kernel S V F (dsf1 S N) (vectorCoefficient S N c KoW CW' Koₜ Cₜ) := by
    intro x z
    exact @hFirst S hSL hm₁' hR ΩD hWide u hu A α hα (hSmall.trans (min_le_left _ _)) hAc hA x z
  rw [dsf1_congr hSL N, vectorCoefficient_congr hSL N] at hRaw
  have hAbs : ClippedVectorL2Kernel S V F ρ K := by
    intro x z
    exact @vectorL2Kernel_mono N S V F ρ _ _ (le_abs_self _) hRaw x z
  have hFirst' := (vector_signed_l2_rows_of_kernel_at V F (abs_nonneg _) hr.le (by linarith)
    hCsum hRm (hs.2 r le_rfl) (fun i x Z => (hLinks i x Z).1) (fun i x Z => (hLinks i x Z).2)
    (vector_spacing_decay S ρ r hRatio) hAbs).2 y p b d κ ν J hJ
  have hB₁' : vectorSignedL2Coefficient S.L ρ K Csum ≤ B := by
    rw [hSL]
    exact le_max_left _ _
  have e₁ : vectorSignedL2Coefficient S.L ρ K Csum * Real.exp (-(r * dB S y p)) * n2 J ≤ E :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hB₁' (Real.exp_pos _).le) (n2_nonneg _)
  have e₂ : B₂ * Real.exp (-(r₂ * dB S y p)) * n2 J ≤ E := by
    refine mul_le_mul_of_nonneg_right (mul_le_mul (le_max_right _ _) (Real.exp_le_exp.mpr ?_)
      (Real.exp_pos _).le (hB₂.trans (le_max_right _ _))) (n2_nonneg _)
    exact neg_le_neg (mul_le_mul_of_nonneg_right hrr₂ (dB_nonneg S y p))
  have hSecond' := hSecond S hSL hm₂' hR ΩD hWide u hu A α hα
    (hSmall.trans ((min_le_right _ _).trans (min_le_left _ _))) hAc hA y p b d κ ν J hJ
  have hSpace := mul_nonneg (a0_pos S).le (aB_pos S y).le
  exact ⟨hFirst'.1.trans (mul_le_mul_of_nonneg_left e₁ (sq_nonneg _)),
    hFirst'.2.1.trans (mul_le_mul_of_nonneg_left e₁ hSpace),
    hFirst'.2.2.1.trans (mul_le_mul_of_nonneg_left e₁ hSpace), hSecond'.1.trans e₂,
    hFirst'.2.2.2.trans e₁, hSecond'.2.trans e₂⟩

/-- Clause (viii)'s six physical vector block L² estimates at a
gauge-trivial background, with the original cutoff and source families. -/
theorem retained_vector_block_l2_of_gauge_trivial (R : SeqDom) (G : GaugeGroup N)
    (hGc : IsClosed G.mats) (hG : G.LieInput) (hconn : IsConnected (G.carrier : Set Matˣ)) :
    ∃ m : ℕ, 2 ≤ m ∧ ∃ αmax r B : ℝ, 0 < αmax ∧ 0 < r ∧ 0 ≤ B ∧
      ∀ S : SeqDom, S.L = R.L → m ≤ S.mM → 21 * R.L ≤ S.R →
      ∀ ΩD : Set (Tor (ellT S.L S.mT)), WideDom S (S.ef ⁻¹' ΩD) →
      ∀ u : Site[S] → Matˣ, (∀ x, u x ∈ G.carrier) →
      ∀ (A : Forms[S]) (α : ℝ), 0 ≤ α → α ≤ αmax →
        (∀ μ x, x ∈ nearD S (S.ef ⁻¹' ΩD) → A μ x ∈ G.lieC) →
        RegCovFieldOn S (nearD S (S.ef ⁻¹' ΩD)) ((oneC).gauge u) A α →
        let V := AverageHolo.moveC ((oneC).gauge u) (truncD S (S.ef ⁻¹' ΩD) A)
        VectorPhysicalBlockL2Claims hG ΩD V r B := by
  obtain ⟨m, hm, a, r, C, ha, hr, hC, h⟩ := retained_vector_l2_of_gauge_trivial R G hGc hG hconn
  refine ⟨m, hm, a, r, 16 * C, ha, hr, mul_nonneg (by norm_num) hC, ?_⟩
  intro S hL hm hR ΩD hWide u hu A α hα hSmall hAc hA V
  exact vector_physical_propagator_block_l2 hG V hC le_rfl
    (h S hL hm hR ΩD hWide u hu A α hα hSmall hAc hA)

end CoreLean.WalkLocal
