module

public import CoreLean.PropagatorsCorGaugeTrivialPointwise
public import CoreLean.ShortestExists

@[expose] public section

/-! The scalar mixed pointwise bound in the gauge-trivial case. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom SFBounds SFBox SFLocal SequenceAverages SequenceOperators SmallFieldBlocks
  Transports
open scoped Matrix.Norms.L2Operator

variable {N : ℕ} [NeZero N]
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Site[" T "]" => Site (SequenceAverages.N0 T)
local notation "Form[" T "]" => Site[T] → Mat
local notation "oneC" => RelativeAverage.oneC (N := N)

theorem gauge_trivial_source_modulus {S : SeqDom} (G : GaugeGroup N)
    (u : Site[S] → Matˣ) (hu : ∀ x, u x ∈ G.carrier) (p : Bp S) (f : Form[S])
    {ε γ H : ℝ} (hγε : γ ≤ ε) (hγ : 0 < γ) (hH : 0 ≤ H)
    (h : holderNorm S.L (S.toDomSeq.sc p.1) ((oneC).gauge u) ε (fun (_ : Unit) z => f z) ≤ H)
    (x x' : Site[S]) (hxx' : (Blocks.d1 x x' : ℝ) ≤ aB S p) :
    hs (AdF0 (fun z => (u z)⁻¹) f x - AdF0 (fun z => (u z)⁻¹) f x') ≤
      H * ((Blocks.d1 x x' : ℝ) / aB S p) ^ γ := by
  let v (z : Site[S]) := (u z)⁻¹
  let g := AdF0 v f
  have hGauge := holderNorm_gauge_unitary S.L (S.toDomSeq.sc p.1) ((oneC).gauge u) v
    (fun z => G.unitary _ (G.carrier.inv_mem (hu z))) ε (fun (_ : Unit) z => f z)
  rw [show ((oneC).gauge u).gauge v = oneC from RelativeAverage.gauge_gauge_inv oneC u] at hGauge
  have hg : holderNorm S.L (S.toDomSeq.sc p.1) oneC ε (fun (_ : Unit) z => g z) ≤ H :=
    hGauge.le.trans h
  by_cases he : x = x'
  · subst x'
    rw [sub_self, CoreLean.SupportCont.hs_zero]
    exact mul_nonneg hH (Real.rpow_nonneg
      (div_nonneg (Nat.cast_nonneg _) (aB_pos S p).le) _)
  obtain ⟨path, hp⟩ := Transports.exists_shortest x x'
  have hDist : Blocks.d1 x x' ≤ S.L ^ S.toDomSeq.sc p.1 := by unfold aB at hxx'; exact_mod_cast hxx'
  have hPos : 0 < (Blocks.d1 x x' : ℝ) / aB S p :=
    div_pos (by exact_mod_cast d1_pos he) (aB_pos S p)
  have hR : (Blocks.d1 x x' : ℝ) / aB S p ≤ 1 := (div_le_one (aB_pos S p)).2 hxx'
  have hSub := norm_sub_le_holderNorm (U := oneC) (f := fun (_ : Unit) z => g z)
    (β := ε) S.Lpos () he hDist hp
  rw [RelativeAverage.hol_oneC, Ad_one, norm_sub_rev] at hSub
  exact (hs_le_opNorm (NeZero.pos N) _).trans (hSub.trans (calc
    _ ≤ ((Blocks.d1 x x' : ℝ) / aB S p) ^ ε * H := mul_le_mul_of_nonneg_left hg (by positivity)
    _ ≤ ((Blocks.d1 x x' : ℝ) / aB S p) ^ γ * H :=
      mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_ge hPos hR hγε) hH
    _ = _ := mul_comm _ _))
-- Compare the four existing signed estimates in the real-gauge modulus.
/-- The scalar mixed pointwise estimate in clause (v), for either
choice of output and source sign on the gauge-trivial background. -/
theorem scalar_propagator_mixed_pointwise_of_gauge_trivial (R : SeqDom) (G : GaugeGroup N)
    (hGc : IsClosed G.mats) (hG : G.LieInput) (hconn : IsConnected (G.carrier : Set Matˣ)) :
    ∃ m : ℕ, 2 ≤ m ∧ ∃ αmax r : ℝ, 0 < αmax ∧ 0 < r ∧
      ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∃ B : ℝ, 0 ≤ B ∧
      ∀ S : SeqDom, S.L = R.L → m ≤ S.mM → 21 * R.L ≤ S.R →
      ∀ ΩD : Set (Tor (ellT S.L S.mT)), WideDom S (S.ef ⁻¹' ΩD) →
      ∀ u : Site[S] → Matˣ, (∀ x, u x ∈ G.carrier) →
      ∀ (A : Form1 N (SequenceAverages.N0 S)) (α : ℝ), 0 ≤ α → α ≤ αmax →
        (∀ μ x, x ∈ nearD S (S.ef ⁻¹' ΩD) → A μ x ∈ G.lieC) →
        RegCovFieldOn S (nearD S (S.ef ⁻¹' ΩD)) ((oneC).gauge u) A α →
        let V := AverageHolo.moveC ((oneC).gauge u) (truncD S (S.ef ⁻¹' ΩD) A)
        let F := Gp S hG (fun _ => True) (fun W => LogM (W : Mat)) V 1 (S.ef ⁻¹' ΩD)
        ∀ (y p : Bp S) (x : Site[S]), x ∈ Blk S.toDomSeq (S.toDomSeq.sc y.1) y.1 →
          ∀ (b d : Bool) (κ : Fin 4) (f : Fin 4 → Form[S]) (M H : ℝ), 0 ≤ M → 0 ≤ H →
          (∀ ν z, ‖f ν z‖ ≤ M) →
          (∀ ν z, aB S p ≤ (Blocks.dinf z p.1 : ℝ) → f ν z = 0) →
          (∀ ν, holderNorm S.L (S.toDomSeq.sc p.1) ((oneC).gauge u) ε
            (fun (_ : Unit) z => f ν z) ≤ H) →
          ‖physicalScalarDifference S V b κ (F (physicalScalarDivergence S V d f)) x‖ ≤
            B * Real.exp (-(r * dB S y p)) * (H + M) := by
  have hN := NeZero.pos N
  have hL := R.three_le_L
  obtain ⟨m₁, hm₁, c₁, hc₁, hBB⟩ := Gp_second_bw_sfG G hGc hG hN hconn R.L hL
  obtain ⟨m₂, _, c₂, hc₂, hBF⟩ := Gp_second_bwfw_sfG G hGc hG hN hconn R.L hL
  obtain ⟨m₃, _, c₃, hc₃, hFF⟩ := Gp_second_fw_sfG G hGc hG hN hconn R.L hL
  obtain ⟨m₄, _, c₄, hc₄, hFB⟩ := Gp_second_sfG G hGc hG hN hconn R.L hL
  let m := max m₁ (max m₂ (max m₃ m₄))
  let c := min c₁ (min c₂ (min c₃ c₄))
  have hc : 0 < c := lt_min hc₁ (lt_min hc₂ (lt_min hc₃ hc₄))
  let r := (7 / 8 : ℝ) * dsf0 R
  have hr : 0 < r := mul_pos (by norm_num) (dsf0_pos R)
  refine ⟨m, hm₁.trans (le_max_left _ _), c / (R.L : ℝ) ^ 2, r,
    div_pos hc (pow_pos (CoreLean.SFBox.SeqDomBox.L_pos' R) _), hr, ?_⟩
  intro ε hε _
  let γ := min ε (1 / 2)
  have hγ : 0 < γ := lt_min hε (by norm_num)
  have hγ' : γ ≤ 1 / 2 := min_le_right _ _
  let T := max 0 (SFBHyp.C2nd R N 1 (dsf0 R) (Csc R N) (4 * N * (R.L : ℝ) ^ 4) c γ)
  let Eb := 2 * Real.exp (r * (R.L + 4))
  let Ef := NW R * Real.exp (r * (16 * (R.L : ℝ) ^ 2 + R.L))
  let Q := 2 ^ (16 : ℕ) * (R.L : ℝ) ^ 2 + 4 * (R.L : ℝ) ^ 3 + 16 * c * (R.L : ℝ) ^ 2 + 2
  let K := max T (max (Eb * T) (max (Ef * T * Q) (Eb * (Ef * T * Q))))
  have hT : 0 ≤ T := le_max_left _ _
  have hK : 0 ≤ K := hT.trans (le_max_left _ _)
  refine ⟨Real.sqrt N * K, mul_nonneg (Real.sqrt_nonneg _) hK, ?_⟩
  intro S hSL hm hR ΩD hWide u hu A α hα hSmall hAc hA V F y p x hx b d κ f M H hM hH hf hSupp hHolder
  obtain ⟨hm₁, hm₂, hm₃, hm₄⟩ :
      m₁ ≤ S.mM ∧ m₂ ≤ S.mM ∧ m₃ ≤ S.mM ∧ m₄ ≤ S.mM := by simpa only [m, max_le_iff] using hm
  let D := S.ef ⁻¹' ΩD
  let X := truncD S D (AdF1 (fun z => (u z)⁻¹) A)
  let g := AdF1 (fun z => (u z)⁻¹) f
  let E := Real.exp (-(r * dB S y p))
  let B := SFBHyp.C2nd S N 1 (dsf0 S) (Csc S N) (4 * N * (S.L : ℝ) ^ 4) c γ
  obtain ⟨hX, hXc, hCfg⟩ := gauge_trivial_relative_field G hGc hG hconn D u hu A hα hAc hA
  have hα' : (S.L : ℝ) ^ 2 * α ≤ c := by rw [hSL, mul_comm]; exact (le_div_iff₀ (pow_pos (CoreLean.SFBox.SeqDomBox.L_pos' R) _)).1 hSmall
  have hXr : RegFieldOn S D X c := ⟨fun j z i hz h₀ h₁ =>
    (hX.hA j z i hz h₀ h₁).trans (mul_le_mul_of_nonneg_right hα' (by positivity)),
    fun j z i k hz hz' h₀ h₁ =>
      (hX.hdA j z i k hz hz' h₀ h₁).trans (mul_le_mul_of_nonneg_right hα' (by positivity))⟩
  have hInv : AdF1 u g = f := AdF1_inv u f
  have hg₀ (i z) (hz : aB S p ≤ (Blocks.dinf z p.1 : ℝ)) : g i z = 0 := by
    change Ad (u z)⁻¹ (f i z) = 0
    rw [hSupp i z hz]
    simp [Ad]
  have hgM (i z) : hs (g i z) ≤ M := by
    refine (hs_le_opNorm hN _).trans ?_
    change ‖Ad (u z)⁻¹ (f i z)‖ ≤ M
    rw [SupportCont.opNorm_Ad_unitary (G.unitary _ (G.carrier.inv_mem (hu z)))]
    exact hf i z
  have hgH (i z z') (hzz' : (Blocks.d1 z z' : ℝ) ≤ aB S p) :
      hs (g i z - g i z') ≤ H * ((Blocks.d1 z z' : ℝ) / aB S p) ^ γ :=
    gauge_trivial_source_modulus G u hu p (f i) (min_le_left _ _) hγ hH (hHolder i) z z' hzz'
  have hB : B ≤ T := by
    dsimp only [B]
    simp only [SFBHyp.C2nd, Csc, C2, CTh, CF, dsf0_congr hSL, c1_congr hSL, hSL]
    exact le_max_right _ _
  have hr' : 7 / 8 * dsf0 S = r := by rw [dsf0_congr hSL]
  have hEf : 0 ≤ Ef := by dsimp only [Ef, NW]; positivity
  have hEb : 0 ≤ Eb := by dsimp only [Eb]; positivity
  have hQ : 0 ≤ Q := by dsimp only [Q]; positivity
  have hLw : Lw S c M H + 2 * M ≤ Q * (H + M) := by
    dsimp only [Lw, Q]
    rw [hSL]
    have hL0 : 0 ≤ (R.L : ℝ) := by positivity
    have hb := mul_nonneg
      (show 0 ≤ 2 ^ (16 : ℕ) * (R.L : ℝ) ^ 2 + 2 * (R.L : ℝ) ^ 3 + 16 * c * (R.L : ℝ) ^ 2 + 2 by positivity) hH
    apply sub_nonneg.mp
    calc
      0 ≤ (2 ^ (16 : ℕ) * (R.L : ℝ) ^ 2 + 2 * (R.L : ℝ) ^ 3 + 16 * c * (R.L : ℝ) ^ 2 + 2) * H := hb
      _ = _ := by ring
  have hForward : physicalScalarDivergence S V true f =
      fun z => ∑ μ, Dfw (a0 S : ℂ) V μ (f μ) z := by
    funext z
    simp only [physicalScalarDivergence, Finset.sum_apply, physicalScalarDifference_apply, ite_true]
  have hRaw : hs (physicalScalarDifference S V b κ (F (physicalScalarDivergence S V d f)) x) ≤
      K * E * (H + M) := by
    rw [physicalScalarDifference_apply]
    cases b <;> cases d
    · simp only [Bool.false_eq_true, ite_false, physicalScalarDivergence_backward]
      have h := hBB S hSL hm₁ hR X c D hWide.hwide hXr hc.le (min_le_left _ _) hXc u hu
        y.2 p.2 hx hM hH hγ hγ' hg₀ hgM hgH κ
      rw [hCfg, hInv, hr', hSL] at h
      refine h.trans ?_
      calc
        _ = Eb * (B * E * (H + M)) := by dsimp only [Eb, B, E, dB]; rw [hSL, dsf0_congr hSL]; ring
        _ ≤ (Eb * T) * E * (H + M) := by
          rw [← mul_assoc, ← mul_assoc]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hB hEb) (Real.exp_pos _).le) (add_nonneg hH hM)
        _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          ((le_max_left _ _).trans (le_max_right _ _)) (Real.exp_pos _).le) (add_nonneg hH hM)
    · simp only [Bool.false_eq_true, ite_false, hForward]
      have h := hBF S hSL hm₂ hR X c D hWide.hwide hXr hc.le
        ((min_le_right _ _).trans (min_le_left _ _)) hXc u hu y.2 p.2 hx hM hH hγ hγ' hg₀ hgM hgH κ
      rw [hCfg, hInv, hr'] at h
      refine h.trans ?_
      calc
        _ = Eb * ((Ef * B) * (Lw S c M H + 2 * M) * E) := by
          dsimp only [Eb, Ef, B, E, dB, NW]; rw [hSL]; ring
        _ ≤ Eb * ((Ef * T) * (Q * (H + M)) * E) := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_left hB hEf) hLw
            (by unfold Lw; positivity) (mul_nonneg hEf hT)) (Real.exp_pos _).le) hEb
        _ = (Eb * (Ef * T * Q)) * E * (H + M) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))) (Real.exp_pos _).le)
          (add_nonneg hH hM)
    · simp only [ite_true, physicalScalarDivergence_backward]
      have h := hFB S hSL hm₄ hR X c D hWide.hwide hXr hc.le
        ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))) hXc u hu
        y.2 p.2 hx hM hH hγ hγ' hg₀ hgM hgH κ
      rw [hCfg, hInv, hr'] at h
      exact h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (hB.trans (le_max_left _ _)) (Real.exp_pos _).le) (add_nonneg hH hM))
    · simp only [ite_true, hForward]
      have h := hFF S hSL hm₃ hR X c D hWide.hwide hXr hc.le
        ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))) hXc u hu
        y.2 p.2 hx hM hH hγ hγ' hg₀ hgM hgH κ
      rw [hCfg, hInv, hr'] at h
      refine h.trans ?_
      calc
        _ = (Ef * B) * (Lw S c M H + 2 * M) * E := by
          dsimp only [Ef, B, E, dB, NW]; rw [hSL]; ring
        _ ≤ (Ef * T) * (Q * (H + M)) * E := mul_le_mul_of_nonneg_right
          (mul_le_mul (mul_le_mul_of_nonneg_left hB hEf) hLw
            (by unfold Lw; positivity) (mul_nonneg hEf hT)) (Real.exp_pos _).le
        _ = (Ef * T * Q) * E * (H + M) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))) (Real.exp_pos _).le)
          (add_nonneg hH hM)
  exact ((opNorm_le_sqrt_mul_hs _).trans
    (mul_le_mul_of_nonneg_left hRaw (Real.sqrt_nonneg _))).trans_eq (by ring)

end CoreLean.WalkLocal
