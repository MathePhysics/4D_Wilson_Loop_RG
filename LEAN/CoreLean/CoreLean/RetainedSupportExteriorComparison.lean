module

public import CoreLean.RetainedSupportExteriorBounds
public import CoreLean.RetainedComparisonSegment

@[expose] public section

/-! The weighted comparison estimate for the explicit exterior move. -/

namespace CoreLean.RetainedVariational

open Lattices SeqDom SequenceAverages SequenceIndex PairConcrete WalkLocal SmallFieldBlocks
  RetainedGauge BlockFormDirichlet LayerBump LatticeKappa SFBounds
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {S : SeqDom}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "TorS" => Tor (ellT S.L S.mT)
local notation "Cfg" => Config N (SequenceAverages.N0 S)
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Rows" => LBond S → Mat

private theorem exterior_scaled_pi {ι : Type*} [Fintype ι] [Nonempty ι] (f : ι → Mat) {a M : ℝ}
    (ha : 0 ≤ a) (h : ∀ i, a * ‖f i‖ ≤ M) : a * ‖f‖ ≤ M := by
  rw [← Real.norm_of_nonneg ha, ← norm_smul]
  refine (pi_norm_le_iff_of_nonempty (a • f)).2 fun i => ?_
  rw [Pi.smul_apply, norm_smul, Real.norm_of_nonneg ha]
  exact h i

private theorem exterior_comparison_samples (W : Set Fine) (Ω : Set TorS) (hΩ : S.IsWide Ω)
    (U : Cfg) (hU : IsGField G U) (B : Rows) (y : Bp S) (x : Fine) (hx : bc S.toDomSeq x = y.val) :
    let A := retainedSupportExteriorForm W Ω hΩ B
    let a := sp S.L S.k (S.toDomSeq.sc y.val)
    (a * ‖fun i => A i x‖ + a^2 * ‖fun i => retainedBackgroundGradient U A i x‖ ≤ 4 * ‖B‖) ∧
    (a^3 * ‖fun i => Ds2 (aC S) U (D1 (aC S) U A) i x‖ +
      a^3 * ‖fun i => Lap (aC S) U (A i) x‖ ≤ 48 * ‖B‖) := by
  intro A a
  have ha : 0 < a := Lattices.sp_pos S.Lpos _
  have ha' : vectorBlockSpacing S x = a := by
    simp only [a, vectorBlockSpacing, sp, a0, ← sc_bc S.toDomSeq x, hx]
    ring
  have hFirst := retained_support_exterior_first_bounds W Ω hΩ U hU B
  have H := (max_le_iff.mp hFirst)
  have hRpow : a ^ (3 : ℝ) = a ^ (3 : ℕ) := by exact_mod_cast Real.rpow_natCast a 3
  have hv (i : Fin 4) : a * ‖A i x‖ ≤ 2 * ‖B‖ := by
    have h := (landauValue_sample_le (fun _ => 1) (-1) A i x).trans H.1
    simpa only [landauSiteWeight, one_mul, neg_neg, Real.rpow_one, ha'] using h
  have hg (i : Fin 4 × Fin 4) : a^2 * ‖retainedBackgroundGradient U A i x‖ ≤ 2 * ‖B‖ := by
    have h := (landauValue_sample_le (fun _ => 1) (-2) (retainedBackgroundGradient U A) i x).trans H.2
    simpa only [landauSiteWeight, one_mul, neg_neg, Real.rpow_two, ha'] using h
  obtain ⟨hCurl, hLap⟩ := retained_support_exterior_second_bounds W Ω hΩ U hU B
  have hc (i : Fin 4) : a^3 * ‖Ds2 (aC S) U (D1 (aC S) U A) i x‖ ≤ 32 * ‖B‖ := by
    have h := (landauValue_sample_le (fun _ => 1) (-3) (Ds2 (aC S) U (D1 (aC S) U A)) i x).trans hCurl
    simpa only [landauSiteWeight, one_mul, neg_neg, ha', hRpow] using h
  have hl (i : Fin 4) : a^3 * ‖Lap (aC S) U (A i) x‖ ≤ 16 * ‖B‖ := by
    have h := (landauValue_sample_le (fun _ => 1) (-3) (fun i => Lap (aC S) U (A i)) i x).trans hLap
    simpa only [landauSiteWeight, one_mul, neg_neg, ha', hRpow] using h
  exact ⟨(add_le_add (exterior_scaled_pi _ ha.le hv) (exterior_scaled_pi _ (sq_nonneg a) hg)).trans_eq (by ring),
    (add_le_add (exterior_scaled_pi _ (pow_nonneg ha.le _) hc)
      (exterior_scaled_pi _ (pow_nonneg ha.le _) hl)).trans_eq (by ring)⟩

/-- The exterior part of comparison uses the same weighted bond sum as
the interior. Its constant accounts only for the radius-two fine stencil. -/
theorem retained_support_exterior_comparison (W : Set Fine) (Ω : Set TorS) (hΩ : S.IsWide Ω)
    (U : Cfg) (hU : IsGField G U) (hRM : 2 * S.L ≤ S.R * S.L ^ S.mM)
    (B : Rows) (s : Finset (LBond S)) (hs : ∀ c ∉ s, B c = 0) (δ : ℝ) (hδ : 0 ≤ δ)
    (y : Bp S) (x : Fine) (hx : bc S.toDomSeq x = y.val) :
    let A := retainedSupportExteriorForm W Ω hΩ B
    let a := sp S.L S.k (S.toDomSeq.sc y.val)
    let M := Real.exp (4 * δ) * retainedComparisonMoment S δ s B y
    (a * ‖fun i => A i x‖ + a^2 * ‖fun i => retainedBackgroundGradient U A i x‖ ≤ 4 * M) ∧
    (a^3 * ‖fun i => Ds2 (aC S) U (D1 (aC S) U A) i x‖ +
      a^3 * ‖fun i => Lap (aC S) U (A i) x‖ ≤ 48 * M) := by
  classical
  intro A a M
  let Bnear : Rows := fun c => if S.dF y.val (initialFine S c) ≤ 4 then B c else 0
  let Anear := retainedSupportExteriorForm W Ω hΩ Bnear
  have hRM' : 2 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) := by exact_mod_cast hRM
  have hM : 0 ≤ M := by dsimp only [M]; unfold retainedComparisonMoment; positivity
  have hNorm : ‖Bnear‖ ≤ M := by
    refine (pi_norm_le_iff_of_nonneg hM).2 fun c => ?_
    unfold Bnear
    split_ifs with hc
    · by_cases hsc : c ∈ s
      · have hTerm : Real.exp (-δ * S.dF y.val (initialFine S c)) * ‖B c‖ ≤ retainedComparisonMoment S δ s B y :=
          Finset.single_le_sum (f := fun c => Real.exp (-δ * S.dF y.val (initialFine S c)) * ‖B c‖) (fun _ _ => mul_nonneg (Real.exp_pos _).le (norm_nonneg _)) hsc
        have hExp : 1 ≤ Real.exp (4 * δ) * Real.exp (-δ * S.dF y.val (initialFine S c)) := by
          rw [← Real.exp_add, ← Real.exp_zero, Real.exp_le_exp]
          nlinarith only [mul_nonneg hδ (sub_nonneg.mpr hc)]
        have h₁ := mul_le_mul_of_nonneg_right hExp (norm_nonneg (B c))
        exact (by simpa only [one_mul, mul_assoc] using h₁ :
          ‖B c‖ ≤ Real.exp (4 * δ) * (Real.exp (-δ * S.dF y.val (initialFine S c)) * ‖B c‖)).trans
          (mul_le_mul_of_nonneg_left hTerm (Real.exp_pos _).le)
      · rw [hs c hsc, norm_zero]; exact hM
    · rw [norm_zero]; exact hM
  have hCentre : S.dF y.val x ≤ 2 := by rw [← hx, S.dF_comm]; exact dF_bc_le S x
  have hLink (i : Fin 4) (z : Fine) (hz : S.dF x z ≤ 2) : A i z = Anear i z := by
    apply retained_support_exterior_form_local W Ω hΩ B Bnear i z
    intro c hc
    have hNear : S.dF y.val (initialFine S c) ≤ 4 := by
      rw [hc]
      linarith only [S.dF_triangle y.val x z, hCentre, hz]
    exact (ite_eq_left hNear).symm
  have hFwd (i μ : Fin 4) (z : Fine) (hz : S.dF x z ≤ 1) :
      Dfw (aC S) U μ (A i) z = Dfw (aC S) U μ (Anear i) z := by
    have hNext : S.dF x (z + unit _ μ) ≤ 2 := by
      linarith only [S.dF_triangle x z (z + unit _ μ), hz, (dF_nbr_le hRM' z μ).1]
    simp only [Dfw, hLink i z (hz.trans (by norm_num)), hLink i _ hNext]
  have hHere : S.dF x x ≤ 1 := by rw [S.dF_self]; norm_num
  have hPrev (μ : Fin 4) : S.dF x (x - unit _ μ) ≤ 1 := (dF_nbr_le hRM' x μ).2
  have hGrad (i : Fin 4 × Fin 4) : retainedBackgroundGradient U A i x = retainedBackgroundGradient U Anear i x :=
    hFwd i.2 i.1 x hHere
  have hCurl (i : Fin 4) : Ds2 (aC S) U (D1 (aC S) U A) i x = Ds2 (aC S) U (D1 (aC S) U Anear) i x := by
    simp only [Ds2, Dbw, D1, hFwd _ _ x hHere, hFwd _ _ _ (hPrev _)]
  have hLap (i : Fin 4) : Lap (aC S) U (A i) x = Lap (aC S) U (Anear i) x := by
    simp only [Lap, Dbw, hFwd _ _ x hHere, hFwd _ _ _ (hPrev _)]
  obtain ⟨h₁, h₂⟩ := exterior_comparison_samples W Ω hΩ U hU Bnear y x hx
  change (a * ‖fun i => A i x‖ + a^2 * ‖fun i => retainedBackgroundGradient U A i x‖ ≤ 4 * M) ∧
    (a^3 * ‖fun i => Ds2 (aC S) U (D1 (aC S) U A) i x‖ + a^3 * ‖fun i => Lap (aC S) U (A i) x‖ ≤ 48 * M)
  rw [funext (fun i => hLink i x (hHere.trans (by norm_num))), funext hGrad, funext hCurl, funext hLap]
  exact ⟨h₁.trans (mul_le_mul_of_nonneg_left hNorm (by norm_num)), h₂.trans (mul_le_mul_of_nonneg_left hNorm (by norm_num))⟩

end

end CoreLean.RetainedVariational
