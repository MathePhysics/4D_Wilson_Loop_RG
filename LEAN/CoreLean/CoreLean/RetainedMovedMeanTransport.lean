module

public import CoreLean.RetainedCloseTransports
public import CoreLean.RelativeAverageGc
public import CoreLean.RelativeAverageLevels
public import CoreLean.MovedTransportsII

@[expose] public section

/-! The mean transport of a complex move from a retained axial block. -/

namespace CoreLean.RetainedMovedMeanTransport

open LatticePaths LatticeKappa BlockPaths RelativeAverage MeanTransports
  AverageHolo AxialReference RegularAverages RetainedCloseTransports NormedSpace
open scoped Matrix.Norms.L2Operator

noncomputable section
variable {N n : ℕ} [NeZero n]
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => Matˣ

private theorem norm_psi_le_of_bounds {X Y : Mat} {a b : ℝ}
    (hX : ‖X‖ ≤ a) (hY : ‖Y‖ ≤ b) (ha : a ≤ 1 / 32) (hb : b ≤ 1 / 32) :
    ‖psi X Y‖ ≤ a + b + 256 * (a * b) := by
  have hProd := mul_le_mul hX hY (norm_nonneg Y) ((norm_nonneg X).trans hX)
  linarith [norm_psi_le' (hX.trans ha) (hY.trans hb)]

-- The transport definition uses the first path as anchor; the estimate
-- computes its exponent in the chart centered at the identity.
omit [NeZero n] in
theorem centered_mean_transport (W : Config N n) (y : Site n) (h : ℕ) (x : Pts h)
    (U : GLN)
    (X : Fin (nG h x) → Mat) (hX : ∀ i, ‖X i‖ ≤ 1 / 4096)
    (hHol : ∀ i, holG W y h x (enumG h x i) = expU (Complex.I • X i) * U) :
    trans W y h x = expU (Complex.I • meanV X) * U ∧
      (∀ i, ‖((quotG W y h x i : GLN) : Mat) - 1‖ < 1) ∧
      ‖expsG W y h x‖ ≤ 1 / 1536 := by
  let i₀ : Fin (nG h x) := ⟨0, card_ords_pos _⟩
  let Y := expsG W y h x
  have hn : 0 < nG h x := card_ords_pos _
  have hNeg : ‖-X i₀‖ ≤ 1 / 4096 := by simpa only [norm_neg] using hX i₀
  have hPsi (i : Fin (nG h x)) : ‖psi (X i) (-X i₀)‖ ≤ 1 / 1536 :=
    (norm_psi_le_of_bounds (hX i) hNeg (by norm_num) (by norm_num)).trans (by norm_num)
  have hProduct (i : Fin (nG h x)) :
      (expU (Complex.I • X i) * U) * (expU (Complex.I • X i₀) * U)⁻¹ =
        expU (Complex.I • psi (X i) (-X i₀)) := by
    rw [show (expU (Complex.I • X i) * U) * (expU (Complex.I • X i₀) * U)⁻¹ =
      expU (Complex.I • X i) * (expU (Complex.I • X i₀))⁻¹ by group]
    rw [← expU_I_neg, expU_mul_expU]
    linarith [hX i, hNeg, log_two_gt_eighth]
  have hYeq (i : Fin (nG h x)) : Y i = psi (X i) (-X i₀) := by
    change (1 / Complex.I : ℂ) • LogM
      ((holG W y h x (enumG h x i) * (holG W y h x (enumG h x i₀))⁻¹ : GLN) : Mat) = _
    rw [hHol i, hHol i₀, hProduct, expU_val, LogM_exp]
    · rw [smul_smul, one_div, inv_mul_cancel₀ Complex.I_ne_zero, one_smul]
    · rw [CoreLean.norm_I_smul]
      linarith [hPsi i, log_two_gt_eighth]
  have hY (i : Fin (nG h x)) : ‖Y i‖ ≤ 1 / 1024 :=
    hYeq i ▸ (hPsi i).trans (by norm_num)
  have hYsmall (i : Fin (nG h x)) : ‖Y i‖ ≤ 1 / 512 := (hY i).trans (by norm_num)
  have hXsmall (i : Fin (nG h x)) : ‖X i‖ ≤ 1 / 512 := (hX i).trans (by norm_num)
  have hQuot : ∀ i, ‖((quotG W y h x i : GLN) : Mat) - 1‖ < 1 := by
    intro i
    change ‖((holG W y h x (enumG h x i) * (holG W y h x (enumG h x i₀))⁻¹ : GLN) :
      Mat) - 1‖ < 1
    rw [hHol i, hHol i₀, hProduct, expU_val]
    exact (BakerCampbellHausdorff.norm_exp_sub_one_le ℂ _).trans_lt (by
      rw [CoreLean.norm_I_smul]
      exact sub_lt_iff_lt_add.mpr (by
        have h := Real.exp_lt_exp.mpr (show ‖psi (X i) (-X i₀)‖ < Real.log 2 by
          linarith [hPsi i, log_two_gt_eighth])
        rw [Real.exp_log (by norm_num : (0 : ℝ) < 2)] at h
        linarith))
  have hPi : ‖Y‖ ≤ 1 / 1536 :=
    (pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 1536)).2
      fun i => hYeq i ▸ hPsi i
  refine ⟨?_, hQuot, hPi⟩
  have hZ : ‖meanV Y‖ ≤ 1 / 512 := by
    have hm := norm_meanV_le hn hYsmall (1 / 1024) hY
    norm_num at hm ⊢
    exact hm
  let Z := psi (meanV Y) (X i₀)
  have hZbound : ‖Z‖ ≤ 1 / 256 :=
    (norm_psi_le_of_bounds hZ (hX i₀) (by norm_num) (by norm_num)).trans (by norm_num)
  have hM : trans W y h x = expU (Complex.I • Z) * U := by
    change expU (Complex.I • meanV Y) * holG W y h x (enumG h x i₀) = _
    rw [hHol i₀, ← mul_assoc, expU_mul_expU]
    linarith [hX i₀, log_two_gt_eighth]
  have hAnchor (i : Fin (nG h x)) :
      expU (Complex.I • Y i) * holG W y h x (firstG h x) = expU (Complex.I • X i) * U := by
    change expU (Complex.I • Y i) * holG W y h x (enumG h x i₀) = _
    rw [hYeq, ← hProduct, hHol i₀, inv_mul_cancel_right]
  have hStationary := mean_spec hn hYsmall (holG W y h x (firstG h x))
  change ∑ i, LogM (((expU (Complex.I • Y i) * holG W y h x (firstG h x)) *
      (trans W y h x)⁻¹ : GLN) : Mat) = 0 at hStationary
  simp only [hAnchor, hM] at hStationary
  rw [hM, mean_unique hn hXsmall U hZbound hStationary]

omit [NeZero n] in
theorem base_exponents_at_mean (V : Config N n) (y : Site n) (h : ℕ)
    (x : Pts h)
    (hQuot : ∀ i, ‖((quotG V y h x i : GLN) : Mat) - 1‖ ≤ 1 / 131072) :
    ∃ X : Fin (nG h x) → Mat, (∀ i, ‖X i‖ ≤ 1 / 16384) ∧
      (∀ i, holG V y h x (enumG h x i) = expU (Complex.I • X i) * trans V y h x) ∧
      meanV X = 0 := by
  let Y := expsG V y h x
  let W₀ := holG V y h x (firstG h x)
  have hn : 0 < nG h x := card_ords_pos _
  have hY (i : Fin (nG h x)) : ‖Y i‖ ≤ 1 / 65536 := by
    change ‖(1 / Complex.I : ℂ) • LogM ((quotG V y h x i : GLN) : Mat)‖ ≤ _
    rw [norm_smul, norm_div, norm_one, Complex.norm_I, div_one, one_mul]
    exact (norm_LogM_le ((hQuot i).trans (by norm_num))).trans (by linarith [hQuot i])
  have hYsmall (i : Fin (nG h x)) : ‖Y i‖ ≤ 1 / 512 := (hY i).trans (by norm_num)
  have hZ : ‖-meanV Y‖ ≤ 1 / 32768 := by
    rw [norm_neg]
    have hm := norm_meanV_le hn hYsmall (1 / 65536) hY
    norm_num at hm ⊢
    exact hm
  have hW : W₀ = expU (Complex.I • -meanV Y) * trans V y h x := by
    change W₀ = expU (Complex.I • -meanV Y) * (expU (Complex.I • meanV Y) * W₀)
    rw [expU_I_neg]
    group
  let X (i : Fin (nG h x)) := psi (Y i) (-meanV Y)
  have hX (i : Fin (nG h x)) : ‖X i‖ ≤ 1 / 16384 :=
    (norm_psi_le_of_bounds (hY i) hZ (by norm_num) (by norm_num)).trans (by norm_num)
  have hHol (i : Fin (nG h x)) :
      holG V y h x (enumG h x i) = expU (Complex.I • X i) * trans V y h x := by
    have hExp : expU (Complex.I • Y i) = quotG V y h x i := by
      apply Units.ext
      change exp (Complex.I • ((1 / Complex.I : ℂ) • LogM ((quotG V y h x i : GLN) : Mat))) = _
      rw [smul_smul, mul_one_div_cancel Complex.I_ne_zero, one_smul, exp_LogM]
      linarith [hQuot i]
    rw [← expU_mul_expU, mul_assoc, ← hW, hExp]
    · unfold quotG
      change _ = holG V y h x (enumG h x i) * W₀⁻¹ * W₀
      rw [inv_mul_cancel_right]
    · linarith [hY i, log_two_gt_eighth]
  have hCentered := (centered_mean_transport V y h x (trans V y h x) X
    (fun i => (hX i).trans (by norm_num)) hHol).1
  have hExpOne : expU (Complex.I • meanV X) = 1 := by
    apply mul_right_cancel (b := trans V y h x)
    simpa only [one_mul] using hCentered.symm
  have hMean : meanV X = 0 := by
    have hNorm : ‖meanV X‖ ≤ 1 / 8192 := by
      have h := norm_meanV_le hn (fun i => (hX i).trans (by norm_num)) (1 / 16384) hX
      norm_num at h ⊢
      exact h
    have hh := congrArg (fun W : GLN => LogM (W : Mat)) hExpOne
    simp only [expU_val, Units.val_one, LogM_one] at hh
    rw [LogM_exp (by rw [CoreLean.norm_I_smul]; linarith [log_two_gt_eighth]), smul_eq_zero] at hh
    exact hh.resolve_left Complex.I_ne_zero
  exact ⟨X, hX, hHol, hMean⟩
-- Construct the path exponent family and check the two anchors of the same mean.
/-- The change under a complex move has exponent bounded by
(96Lε), and its first-relative exponents are in the covariance domain. -/
theorem retained_moved_mean_transport_with_slack
    (G : GaugeGroup N) (V : Config N n) (hV : IsGField G V)
    (y : Site n) (h : ℕ) (hSize : 4 * h + 2 ≤ n) (B : Form1 N n) {β ε : ℝ}
    (hβ : 0 ≤ β) (hε : 0 ≤ ε) (hSmallβ : 6 * (h : ℝ) ^ 2 * β ≤ 1 / 131072)
    (hSmallε : 2 ^ 9 * ((2 * h + 1 : ℕ) : ℝ) * ε ≤ 1 / 4096)
    (hP : PlaqBound V (block y h) β)
    (hB : ∀ μ z, z ∈ block y h → z + unit n μ ∈ block y h → ‖B μ z‖ ≤ ε)
    (x : Pts h) :
    (∃ T : Mat, trans (moveC V B) y h x * (trans V y h x)⁻¹ = expU (Complex.I • T) ∧
      ‖T‖ ≤ 96 * ((2 * h + 1 : ℕ) : ℝ) * ε) ∧
    (∀ i, ‖((quotG (moveC V B) y h x i : GLN) : Mat) - 1‖ < 1) ∧
    ‖expsG (moveC V B) y h x‖ ≤ 1 / 1536 := by
  classical
  let L : ℝ := ((2 * h + 1 : ℕ) : ℝ)
  let B₀ : Form1 N n := fun μ z =>
    if z ∈ block y h ∧ z + unit n μ ∈ block y h then B μ z else 0
  have hB₀ : ‖B₀‖ ≤ ε := by
    refine (pi_norm_le_iff_of_nonneg hε).2 fun μ =>
      (pi_norm_le_iff_of_nonneg hε).2 fun z => ?_
    dsimp only [B₀]
    split_ifs with hz
    · exact hB _ _ hz.1 hz.2
    · simpa only [norm_zero] using hε
  have hLocal (μ : Fin 4) (z : Site n) (hz : Bm y h z) (hz' : Bm y h (z + unit n μ)) :
      moveC V B μ z = moveC V B₀ μ z := by
    have he : B₀ μ z = B μ z := ite_eq_left ⟨⟨_, hz, StraightExtension.ofs_rep _ _ _ |>.symm⟩,
      ⟨_, hz', StraightExtension.ofs_rep _ _ _ |>.symm⟩⟩
    simp only [moveC, he]
  have hQuotEq (i : Fin (nG h x)) : quotG (moveC V B) y h x i = quotG (moveC V B₀) y h x i := by
    simp only [quotG, holG_local hSize hLocal]
  simp only [trans_local hSize hLocal, expsG_local hSize hLocal, hQuotEq]
  have hQuot (i : Fin (nG h x)) :
      ‖((quotG V y h x i : GLN) : Mat) - 1‖ ≤ 1 / 131072 := by
    have hP' := pair_ratio_bound V V hV.gauge hV.gauge y h x hβ hP le_rfl
      (by intros; simp) (ordG h x (enumG h x i)) (ordG h x (firstG h x))
      (ordG_perm h x _) (ordG_perm h x _)
    exact (hP'.trans (by simpa using hSmallβ))
  obtain ⟨X, hX, hHol, hXzero⟩ := base_exponents_at_mean V y h x hQuot
  let γ (i : Fin (nG h x)) := stair y (offP h x) (ordG h x (enumG h x i)) 0
  choose Y hLen hYn _ hMove using fun i : Fin (nG h x) => hol_decomp hV B₀ (γ i)
  have hLen' (i : Fin (nG h x)) : ((Y i).length : ℝ) ≤ 2 * L := by
    rw [hLen]
    have hl : ((γ i).length : ℝ) ≤ 4 * (h : ℝ) := by
      exact_mod_cast length_stairG h y x (enumG h x i)
    dsimp only [L]
    push_cast
    linarith
  obtain ⟨Z, X', hZ, hX'⟩ := moved_exponents (show 0 ≤ L by positivity) hε
    (by norm_num : (1 / 4096 : ℝ) ≤ 1 / 32) hSmallε Y hLen'
    (fun i A hA => ((hYn i A hA).trans hB₀).trans (by linarith)) X
    (by norm_num; exact hX)
  have hHol' (i : Fin (nG h x)) :
      holG (moveC V B₀) y h x (enumG h x i) = expU (Complex.I • X' i) * trans V y h x := by
    have eZ : ((Y i).map fun A => expU (Complex.I • A)).prod = expU (Complex.I • Z i) := by
      apply Units.ext
      rw [val_prod_expU, expU_val, (hZ i).1]
    have eX : expU (Complex.I • X' i) = expU (Complex.I • Z i) * expU (Complex.I • X i) := by
      apply Units.ext
      simp only [expU_val, Units.val_mul]
      exact (hX' i).1
    change (moveC V B₀).hol (γ i) = _
    rw [hMove i, eZ, eX, mul_assoc, ← hHol]
    rfl
  have hX'bound (i : Fin (nG h x)) : ‖X' i‖ ≤ 1 / 4096 := (hX' i).2.2.trans (by norm_num)
  obtain ⟨hTrans, hExps⟩ :=
    centered_mean_transport (moveC V B₀) y h x (trans V y h x) X' hX'bound hHol'
  refine ⟨⟨meanV X', by rw [hTrans, mul_inv_cancel_right], ?_⟩, hExps⟩
  have h := meanV_lipschitz (card_ords_pos _)
    (fun i => (hX i).trans (by norm_num)) (fun i => (hX'bound i).trans (by norm_num))
    (fun i => (hX' i).2.1)
  rw [hXzero, sub_zero] at h
  exact h.trans (by dsimp only [L] at *; linarith)

/-- The moved transport and its open mean chart. -/
theorem retained_moved_mean_transport (G : GaugeGroup N) (V : Config N n) (hV : IsGField G V)
    (y : Site n) (h : ℕ) (hSize : 4 * h + 2 ≤ n) (B : Form1 N n) {β ε : ℝ}
    (hβ : 0 ≤ β) (hε : 0 ≤ ε) (hSmallβ : 6 * (h : ℝ) ^ 2 * β ≤ 1 / 131072)
    (hSmallε : 2 ^ 9 * ((2 * h + 1 : ℕ) : ℝ) * ε ≤ 1 / 4096)
    (hP : PlaqBound V (block y h) β)
    (hB : ∀ μ z, z ∈ block y h → z + unit n μ ∈ block y h → ‖B μ z‖ ≤ ε)
    (x : Pts h) :
    (∃ T : Mat, trans (moveC V B) y h x * (trans V y h x)⁻¹ = expU (Complex.I • T) ∧
      ‖T‖ ≤ 96 * ((2 * h + 1 : ℕ) : ℝ) * ε) ∧
    (∀ i, ‖((quotG (moveC V B) y h x i : GLN) : Mat) - 1‖ < 1) ∧
    ‖expsG (moveC V B) y h x‖ < 1 / 1024 := by
  obtain ⟨hT, hQ, hE⟩ := retained_moved_mean_transport_with_slack G V hV y h hSize B
    hβ hε hSmallβ hSmallε hP hB x
  exact ⟨hT, hQ, hE.trans_lt (by norm_num)⟩

end

end CoreLean.RetainedMovedMeanTransport
