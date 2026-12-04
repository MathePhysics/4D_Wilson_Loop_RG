import CoreLean.RetainedMovedMeanTransport

/-! Mean transports after two successive moves of a real configuration. -/

namespace CoreLean.RetainedAdmissiblePair

open LatticePaths LatticeKappa BlockPaths RelativeAverage MeanTransports
  AverageHolo AxialReference RegularAverages RetainedCloseTransports
  RetainedMovedMeanTransport NormedSpace GroupMean
open scoped Matrix.Norms.L2Operator

noncomputable section
variable {N n : ℕ} [NeZero n]
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => Matˣ

theorem norm_Ad_exp_le (X Z : Mat) :
    ‖Ad (expU (Complex.I • X)) Z‖ ≤ Real.exp (2 * ‖X‖) * ‖Z‖ := by
  have h₁ : ‖exp (Complex.I • X)‖ ≤ Real.exp ‖X‖ := by
    simpa only [norm_I_smul'] using norm_exp_le' (Complex.I • X)
  have h₂ : ‖exp (-(Complex.I • X))‖ ≤ Real.exp ‖X‖ := by
    simpa only [norm_neg, norm_I_smul'] using norm_exp_le' (-(Complex.I • X))
  simp only [Ad, expU_inv, expU_val]
  calc
    _ ≤ ‖exp (Complex.I • X)‖ * ‖Z‖ * ‖exp (-(Complex.I • X))‖ :=
      (norm_mul_le _ _).trans (by gcongr; exact norm_mul_le _ _)
    _ ≤ Real.exp ‖X‖ * ‖Z‖ * Real.exp ‖X‖ := by gcongr
    _ = _ := by rw [two_mul, Real.exp_add]; ring

private theorem norm_Ad_exp_list_le (l : List Mat) (ε : ℝ) (h : ∀ X ∈ l, ‖X‖ ≤ ε) (Z : Mat) :
    ‖Ad (l.map fun X => expU (Complex.I • X)).prod Z‖ ≤
      Real.exp (2 * l.length * ε) * ‖Z‖ := by
  induction l generalizing Z with
  | nil =>
    simp only [List.map_nil, List.prod_nil, List.length_nil, Nat.cast_zero,
      mul_zero, zero_mul, Real.exp_zero, one_mul, Ad_one, le_rfl]
  | cons X l ih =>
    simp only [List.map_cons, List.prod_cons, Ad_mul]
    have hX := h X (by simp)
    calc
      _ ≤ Real.exp (2 * ‖X‖) *
          ‖Ad (l.map fun Y => expU (Complex.I • Y)).prod Z‖ := norm_Ad_exp_le _ _
      _ ≤ Real.exp (2 * ε) * (Real.exp (2 * l.length * ε) * ‖Z‖) := by
        gcongr
        · exact ih (fun Y hY => h Y (by simp [hY])) Z
      _ = _ := by
        simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
        rw [← mul_assoc, ← Real.exp_add]
        congr 2
        ring

private theorem norm_Ad_moved_path_le (G : GaugeGroup N) (V : Config N n) (hV : IsGField G V)
    (A : Form1 N n) (γ : List (Bond n)) (Z : Mat) :
    ‖Ad ((moveC V A).hol γ) Z‖ ≤ Real.exp (2 * γ.length * ‖A‖) * ‖Z‖ := by
  obtain ⟨l, hl, hLn, _, he⟩ := hol_decomp hV A γ
  rw [he, Ad_mul, ← hl]
  exact (norm_Ad_exp_list_le l _ hLn _).trans (by rw [GaugeGroup.opNorm_Ad (hV.hol_mem γ)])

private def stepOfBond (V : Config N n) (H : Form1 N n) (b : Bond n) : Step N :=
  ⟨V.val b, H b.dir (if b.pos then b.site else b.site - unit n b.dir), b.pos⟩

private theorem stepOfBond_moved (V : Config N n) (H : Form1 N n) (b : Bond n) :
    (stepOfBond V H b).moved = (moveC V H).val b := by
  rcases b with ⟨x, μ, d⟩
  cases d <;>
    simp only [stepOfBond, Step.moved, Config.val, moveC, Bool.false_eq_true, ↓reduceIte,
      _root_.mul_inv_rev, expU_inv]

set_option maxHeartbeats 900000 in
-- Match the list of path bonds to the abstract list of moved steps.
private theorem moved_holonomy_exps {k : ℕ} (V : Config N n) (H : Form1 N n)
    (paths : Fin k → List (Bond n)) (U : GLN) (X : Fin k → Mat) {L ρ ε : ℝ}
    (hL : 0 ≤ L) (hε : 0 ≤ ε) (hH : ‖H‖ ≤ ε)
    (hρ : ρ ≤ 1 / 32) (hSmall : 2 ^ 9 * L * ε ≤ ρ)
    (hLen : ∀ i, ((paths i).length : ℝ) ≤ 2 * L)
    (hAd : ∀ i (l : ℕ), l ≤ (paths i).length → ∀ Z : Mat,
      ‖Ad (V.hol ((paths i).take l)) Z‖ ≤ 2 * ‖Z‖)
    (hX : ∀ i, ‖X i‖ ≤ ρ / 4) (hHol : ∀ i, V.hol (paths i) = expU (Complex.I • X i) * U) :
    ∃ X' : Fin k → Mat,
      (∀ i, (moveC V H).hol (paths i) = expU (Complex.I • X' i) * U) ∧
      (∀ i, ‖X' i - X i‖ ≤ 24 * L * ε ∧ ‖X' i‖ ≤ ρ / 2) := by
  let s := fun i => (paths i).map (stepOfBond V H)
  have hs (i : Fin k) : ((s i).length : ℝ) ≤ 2 * L := by simpa only [s, List.length_map] using hLen i
  have hAn (i : Fin k) (b : Step N) (hb : b ∈ s i) : ‖b.A‖ ≤ ε := by
    obtain ⟨b', _, rfl⟩ := List.mem_map.1 hb
    exact ((norm_le_pi_norm (H b'.dir) _).trans (norm_le_pi_norm H b'.dir)).trans hH
  have hSAd (i : Fin k) (l : ℕ) (hl : l ≤ (s i).length) (Z : Mat) :
      ‖Ad (((s i).take l).map Step.V).prod Z‖ ≤ 2 * ‖Z‖ := by
    simp only [s, List.length_map] at hl
    simpa only [s, ← List.map_take, List.map_map, Function.comp_def, stepOfBond, Config.hol] using
      hAd i l hl Z
  obtain ⟨Z, X', hZ, hX'⟩ := moved_exponents hL hε hρ hSmall
    (fun i => movedExps (s i)) (fun i => by rw [length_movedExps]; exact hs i)
    (fun i => norm_movedExps_le (s i) (hAn i) (hSAd i)) X hX
  refine ⟨X', ?_, fun i => ⟨(hX' i).2.1, (hX' i).2.2⟩⟩
  intro i
  have hMove : ((s i).map Step.moved).prod = (moveC V H).hol (paths i) := by
    simp only [s, Config.hol, List.map_map, Function.comp_def, stepOfBond_moved]
  have hBase : ((s i).map Step.V).prod = V.hol (paths i) := by
    simp only [s, Config.hol, List.map_map, Function.comp_def, stepOfBond]
  have hZ' : ((movedExps (s i)).map fun Y => expU (Complex.I • Y)).prod =
      expU (Complex.I • Z i) := by
    apply Units.ext
    rw [val_prod_expU, expU_val, (hZ i).1]
  have hEq : expU (Complex.I • X' i) = expU (Complex.I • Z i) * expU (Complex.I • X i) := by
    apply Units.ext
    simpa only [expU_val, Units.val_mul] using (hX' i).1
  rw [← hMove, moved_prod, hZ', hBase, hHol i, hEq, mul_assoc]

set_option maxHeartbeats 600000 in
-- Apply the product-chart inequality at equal exponents and at the moved exponent.
private theorem norm_psi_of_difference (A B : Mat) (hA : ‖A‖ ≤ 1 / 256)
    (hB : ‖B‖ ≤ 1 / 256) : ‖psi B (-A)‖ ≤ 2 * ‖B - A‖ := by
  have h := Phi_lip_left (X := A) (X' := B) (Y := -A)
    (hA.trans (by norm_num)) (hB.trans (by norm_num)) (by simpa using hA.trans (by norm_num : (1 : ℝ) / 256 ≤ 1 / 32))
  have h₀ : psi A (-A) = 0 := by
    rw [psi_eq_Log, smul_neg, BakerCampbellHausdorff.exp_mul_exp_neg ℂ, LogM_one, smul_zero]
  have he : psi B (-A) - (B - A) = Phi B (-A) - Phi A (-A) := by unfold Phi; rw [h₀]; abel
  have h1 : ‖psi B (-A) - (B - A)‖ ≤ ‖B - A‖ := by
    rw [he]
    have h2 : 256 * ‖-A‖ ≤ 1 := by rw [norm_neg]; linarith
    exact h.trans (mul_le_of_le_one_left (norm_nonneg _) h2)
  have h2 := norm_add_le (psi B (-A) - (B - A)) (B - A)
  rw [sub_add_cancel] at h2
  linarith

set_option maxHeartbeats 1400000 in
-- Express both path families in the same chart before applying mean Lipschitz continuity.
/-- The exponent of the transport change over a small complex base is
linear in the second move. Both mean charts have strict slack. -/
theorem pair_moved_mean_transport (G : GaugeGroup N) (V : Config N n) (hV : IsGField G V)
    (y : Site n) (h : ℕ) (x : Pts h) (A H : Form1 N n) {β t' t : ℝ}
    (hβ : 0 ≤ β) (ht' : 0 ≤ t') (ht : 0 ≤ t)
    (hP : PlaqBound V (block y h) β) (hSmallP : 6 * (h : ℝ) ^ 2 * β ≤ 1 / 131072)
    (hA : ‖A‖ ≤ t') (hH : ‖H‖ ≤ t)
    (hSmallA : 2 ^ 9 * ((2 * h + 1 : ℕ) : ℝ) * t' ≤ 1 / 4096)
    (hSmallH : 2 ^ 9 * ((2 * h + 1 : ℕ) : ℝ) * t ≤ 1 / 2048) :
    let U := moveC V A
    let W := moveC U H
    (∃ T : Mat, trans W y h x * (trans U y h x)⁻¹ = expU (Complex.I • T) ∧
      ‖T‖ ≤ 192 * ((2 * h + 1 : ℕ) : ℝ) * t) ∧
    ((∀ i, ‖((quotG U y h x i : GLN) : Mat) - 1‖ < 1) ∧ ‖expsG U y h x‖ ≤ 1 / 1536) ∧
    ((∀ i, ‖((quotG W y h x i : GLN) : Mat) - 1‖ < 1) ∧ ‖expsG W y h x‖ ≤ 1 / 1536) := by
  intro U W
  let L : ℝ := ((2 * h + 1 : ℕ) : ℝ)
  let γ (i : Fin (nG h x)) := stair y (offP h x) (ordG h x (enumG h x i)) 0
  have hQ (i : Fin (nG h x)) : ‖((quotG V y h x i : GLN) : Mat) - 1‖ ≤ 1 / 131072 := by
    have h := pair_ratio_bound V V hV.gauge hV.gauge y h x hβ hP le_rfl
      (by intros; simp) (ordG h x (enumG h x i)) (ordG h x (firstG h x))
      (ordG_perm h x _) (ordG_perm h x _)
    exact h.trans (by simpa using hSmallP)
  obtain ⟨X, hX, hHol, _⟩ := base_exponents_at_mean V y h x hQ
  have hLen (i : Fin (nG h x)) : ((γ i).length : ℝ) ≤ 2 * L := by
    have e : ((γ i).length : ℝ) ≤ 4 * (h : ℝ) := by exact_mod_cast length_stairG h y x (enumG h x i)
    dsimp only [L]
    push_cast
    linarith
  have hAd (i : Fin (nG h x)) (l : ℕ) (_ : l ≤ (γ i).length) (Z : Mat) :
      ‖Ad (V.hol ((γ i).take l)) Z‖ ≤ 2 * ‖Z‖ := by
    rw [GaugeGroup.opNorm_Ad (hV.hol_mem _)]
    linarith [norm_nonneg Z]
  obtain ⟨Y, hY, hYn⟩ := moved_holonomy_exps V A γ (trans V y h x) X
    (show 0 ≤ L by positivity) ht' hA (by norm_num) hSmallA hLen hAd
    (by norm_num; exact hX) hHol
  have hAd' (i : Fin (nG h x)) (l : ℕ) (hl : l ≤ (γ i).length) (Z : Mat) :
      ‖Ad (U.hol ((γ i).take l)) Z‖ ≤ 2 * ‖Z‖ := by
    have hlen : (((γ i).take l).length : ℝ) ≤ 2 * L := by
      simpa only [List.length_take, min_eq_left hl] using (show (l : ℝ) ≤ 2 * L from
        (by exact_mod_cast hl : (l : ℝ) ≤ ((γ i).length : ℝ)).trans (hLen i))
    have hN : 2 * (((γ i).take l).length : ℝ) * ‖A‖ < Real.log 2 := by
      have := mul_le_mul hlen hA (norm_nonneg A) (by positivity : 0 ≤ 2 * L)
      nlinarith only [this, hSmallA, log_two_gt_eighth]
    have hE := Real.exp_lt_exp.2 hN
    rw [Real.exp_log (by norm_num : (0 : ℝ) < 2)] at hE
    exact (norm_Ad_moved_path_le G V hV A _ Z).trans
      (mul_le_mul_of_nonneg_right hE.le (norm_nonneg Z))
  obtain ⟨Z, hZ, hZn⟩ := moved_holonomy_exps U H γ (trans V y h x) Y
    (show 0 ≤ L by positivity) ht hH (by norm_num) hSmallH hLen hAd'
    (fun i => (hYn i).2.trans (by norm_num)) hY
  have hYsmall (i : Fin (nG h x)) : ‖Y i‖ ≤ 1 / 4096 := (hYn i).2.trans (by norm_num)
  have hZsmall (i : Fin (nG h x)) : ‖Z i‖ ≤ 1 / 4096 := (hZn i).2.trans (by norm_num)
  obtain ⟨hU, hUchart⟩ := centered_mean_transport U y h x _ Y hYsmall hY
  obtain ⟨hW, hWchart⟩ := centered_mean_transport W y h x _ Z hZsmall hZ
  have hn : 0 < nG h x := card_ords_pos _
  have hYm := (meanV_spec hn (fun i => (hYsmall i).trans (by norm_num))).1
  have hZm := (meanV_spec hn (fun i => (hZsmall i).trans (by norm_num))).1
  refine ⟨⟨psi (meanV Z) (-meanV Y), ?_, ?_⟩, hUchart, hWchart⟩
  · rw [hW, hU, _root_.mul_inv_rev, ← mul_assoc, mul_inv_cancel_right,
      ← MeanTransports.expU_I_neg, expU_mul_expU]
    rw [norm_neg]
    linarith [log_two_gt_eighth]
  · have hLip := meanV_lipschitz hn (fun i => (hYsmall i).trans (by norm_num))
      (fun i => (hZsmall i).trans (by norm_num)) (fun i => (hZn i).1)
    exact (norm_psi_of_difference _ _ hYm hZm).trans (by nlinarith only [hLip])

set_option maxHeartbeats 850000 in
-- The two moves can be masked on the same one-step block.
/-- The two-move estimate depends only on the bonds of the one-step block. -/
theorem pair_moved_mean_transport_on_block (G : GaugeGroup N)
    (V U W : Config N n) (hV : IsGField G V)
    (y : Site n) (h : ℕ) (hSize : 4 * h + 2 ≤ n) (x : Pts h)
    (A H : Form1 N n) {β t' t : ℝ} (hβ : 0 ≤ β) (ht' : 0 ≤ t') (ht : 0 ≤ t)
    (hP : PlaqBound V (block y h) β) (hSmallP : 6 * (h : ℝ) ^ 2 * β ≤ 1 / 131072)
    (hLoc : ∀ μ z, Bm y h z → Bm y h (z + unit n μ) →
      U μ z = moveC V A μ z ∧ W μ z = moveC U H μ z ∧ ‖A μ z‖ ≤ t' ∧ ‖H μ z‖ ≤ t)
    (hSmallA : 2 ^ 9 * ((2 * h + 1 : ℕ) : ℝ) * t' ≤ 1 / 4096)
    (hSmallH : 2 ^ 9 * ((2 * h + 1 : ℕ) : ℝ) * t ≤ 1 / 2048) :
    (∃ T : Mat, trans W y h x * (trans U y h x)⁻¹ = expU (Complex.I • T) ∧
      ‖T‖ ≤ 192 * ((2 * h + 1 : ℕ) : ℝ) * t) ∧
    (‖expsG U y h x‖ ≤ 1 / 1536) ∧ (‖expsG W y h x‖ ≤ 1 / 1536) := by
  classical
  let mask (B : Form1 N n) : Form1 N n := fun μ z =>
    if Bm y h z ∧ Bm y h (z + unit n μ) then B μ z else 0
  have hNorm (B : Form1 N n) (s : ℝ) (hs : 0 ≤ s)
      (hB : ∀ μ z, Bm y h z → Bm y h (z + unit n μ) → ‖B μ z‖ ≤ s) : ‖mask B‖ ≤ s := by
    refine (pi_norm_le_iff_of_nonneg hs).2 fun μ => (pi_norm_le_iff_of_nonneg hs).2 fun z => ?_
    dsimp only [mask]
    split_ifs with hz
    · exact hB μ z hz.1 hz.2
    · simpa only [norm_zero] using hs
  let U' := moveC V (mask A)
  let W' := moveC U' (mask H)
  have hU (μ : Fin 4) (z : Site n) (hz : Bm y h z) (hz' : Bm y h (z + unit n μ)) :
      U μ z = U' μ z := by
    rw [(hLoc μ z hz hz').1]
    have he : mask A μ z = A μ z := ite_eq_left ⟨hz, hz'⟩
    simp only [U', moveC, he]
  have hW (μ : Fin 4) (z : Site n) (hz : Bm y h z) (hz' : Bm y h (z + unit n μ)) :
      W μ z = W' μ z := by
    rw [(hLoc μ z hz hz').2.1]
    have he : mask H μ z = H μ z := ite_eq_left ⟨hz, hz'⟩
    simp only [W', moveC, he, hU μ z hz hz']
  have hA := hNorm A t' ht' (fun μ z hz hz' => (hLoc μ z hz hz').2.2.1)
  have hH := hNorm H t ht (fun μ z hz hz' => (hLoc μ z hz hz').2.2.2)
  obtain ⟨hT, hUchart, hWchart⟩ := pair_moved_mean_transport G V hV y h x (mask A) (mask H)
    hβ ht' ht hP hSmallP hA hH hSmallA hSmallH
  rw [trans_local hSize hU, trans_local hSize hW,
    expsG_local hSize hU, expsG_local hSize hW]
  exact ⟨hT, hUchart.2, hWchart.2⟩

end
end CoreLean.RetainedAdmissiblePair
