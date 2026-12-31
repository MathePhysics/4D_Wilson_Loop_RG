module

public import CoreLean.GroupMeanII
public import CoreLean.WilsonLoop.Core.BaseStepProduct
public import CoreLean.WilsonLoop.Core.ChangeOfBackground
public import CoreLean.WilsonLoop.Core.ZoneReadSegment

/-!
# The Hölder bound of a pair over another real centre

Core, `prop:third-pair`, `prop:membership-chain`: the gauge field of the pair near the old region is a real third configuration `U₁`, with `U₁^{g⁻¹} = e^{ia₀H}U` for the gauge field `U` of the argument
and a small real form `H`, the excess of the pair `(U, J(U))`. The form of a configuration `e^{ia₀A}U` over `U₁` is `Ad_g A'` with `e^{ia₀A'} = e^{ia₀A}e^{-ia₀H}`. Its Hölder bound is that of `A` plus a
multiple of the bounds of `H`: the bound of `A` enters with the coefficient one, because the factors of the radii leave no room for a larger one.

* `psi_neg_right`: the symmetry of the product of two exponentials.
* `sq_mul_gradIncrement_changeCentre_le`: the bound at a site.
* `centreOuterHolder`: the bound in the layers.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SeqDom SequenceAverages Transports LatticePaths LatticeKappa Blocks WalkLocal PairConcrete RetainedSmallField RetainedVariational RetainedGauge PairTerms

variable {N : ℕ} {G : GaugeGroup N}

/-- **`log(e^{iY}e^{-iZ}) = -log(e^{iZ}e^{-iY})`** for small matrices. -/
theorem psi_neg_right {Y Z : Matrix (Fin N) (Fin N) ℂ} (hY : ‖Y‖ ≤ 1 / 16) (hZ : ‖Z‖ ≤ 1 / 16) : psi Y (-Z) = -psi Z (-Y) := by
  have hl := Real.log_two_gt_d9
  have hY' : ‖-Y‖ ≤ 1 / 16 := by rwa [norm_neg]
  have hZ' : ‖-Z‖ ≤ 1 / 16 := by rwa [norm_neg]
  have h₁ : expU (Complex.I • psi Y (-Z)) = expU (Complex.I • Y) * expU (Complex.I • -Z) :=
    Units.ext (by
      rw [Units.val_mul, expU_val, expU_val, expU_val]
      exact exp_I_psi (X := Y) (Y := -Z) (by linarith only [hY, hZ', hl]))
  have h₂ : expU (Complex.I • psi Z (-Y)) = expU (Complex.I • Z) * expU (Complex.I • -Y) :=
    Units.ext (by
      rw [Units.val_mul, expU_val, expU_val, expU_val]
      exact exp_I_psi (X := Z) (Y := -Y) (by linarith only [hZ, hY', hl]))
  have h₃ : expU (Complex.I • psi Y (-Z)) = expU (Complex.I • -psi Z (-Y)) := by
    have e₁ : expU (Complex.I • -Z) = (expU (Complex.I • Z))⁻¹ := by rw [expU_inv, smul_neg]
    have e₂ : expU (Complex.I • -Y) = (expU (Complex.I • Y))⁻¹ := by rw [expU_inv, smul_neg]
    rw [h₁, smul_neg Complex.I (psi Z (-Y)), ← expU_inv, h₂, e₁, e₂, mul_inv_rev, inv_inv]
  have n₁ : ‖psi Y (-Z)‖ ≤ 1 / 4 := norm_psi_le (X := Y) (Y := -Z) hY hZ'
  have n₂ : ‖psi Z (-Y)‖ ≤ 1 / 4 := norm_psi_le (X := Z) (Y := -Y) hZ hY'
  have k₁ : LogM (NormedSpace.exp (Complex.I • psi Y (-Z))) = Complex.I • psi Y (-Z) := LogM_exp (by rw [CoreLean.norm_I_smul]; linarith only [n₁, hl])
  have k₂ : LogM (NormedSpace.exp (Complex.I • -psi Z (-Y))) = Complex.I • -psi Z (-Y) := LogM_exp (by rw [CoreLean.norm_I_smul, norm_neg]; linarith only [n₂, hl])
  have h₄ : NormedSpace.exp (Complex.I • psi Y (-Z)) = NormedSpace.exp (Complex.I • -psi Z (-Y)) := by
    have h := congrArg (fun u : (Matrix (Fin N) (Fin N) ℂ)ˣ => (u : Matrix (Fin N) (Fin N) ℂ)) h₃
    simpa only [expU_val] using h
  exact smul_right_injective (Matrix (Fin N) (Fin N) ℂ) Complex.I_ne_zero (k₁.symm.trans ((congrArg LogM h₄).trans k₂))

variable {S : Scales} {U : Config N S.size} {A H : Form1 N S.size} {β h l : ℝ} {j : ℕ} {x z : Site S.size} {γ : List (Bond S.size)}

/-- The first differences of `log(e^{ia₀A}e^{-ia₀H})` and of `log(e^{ia₀H}e^{-ia₀A})` have the same increments, if the forms are small at the two sites. -/
private theorem gradIncrement_movedForm_neg {a : ℝ} (hU : IsGField G U) (ha : S.spacing 0 ≤ a) (hAx : unitNorm U A a x ≤ 1 / 16) (hAz : unitNorm U A a z ≤ 1 / 16)
    (hHx : unitNorm U H a x ≤ 1 / 16) (hHz : unitNorm U H a z ≤ 1 / 16) :
    gradIncrement U (movedForm (S.spacing 0) A (-H)) x z γ = gradIncrement U (movedForm (S.spacing 0) H (-A)) x z γ := by
  have h₀ := S.spacing_pos 0
  have ha' : 0 ≤ a := h₀.le.trans ha
  have small {M : Matrix (Fin N) (Fin N) ℂ} (hM : a * ‖M‖ ≤ 1 / 16) : ‖(S.spacing 0 : ℂ) • M‖ ≤ 1 / 16 := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg h₀.le]
    exact (mul_le_mul_of_nonneg_right ha (norm_nonneg _)).trans hM
  have aux (y : Site S.size) (hA : unitNorm U A a y ≤ 1 / 16) (hH : unitNorm U H a y ≤ 1 / 16) (i : Fin 4 × Fin 4) :
      gradU (S.spacing 0 : ℂ) U (movedForm (S.spacing 0) A (-H)) i y = gradU (S.spacing 0 : ℂ) U (-(movedForm (S.spacing 0) H (-A))) i y := by
    have eq (p : Site S.size) (h₁ : a * ‖A i.2 p‖ ≤ 1 / 16) (h₂ : a * ‖H i.2 p‖ ≤ 1 / 16) :
        movedForm (S.spacing 0) A (-H) i.2 p = (-(movedForm (S.spacing 0) H (-A))) i.2 p := by
      change (S.spacing 0 : ℂ)⁻¹ • psi ((S.spacing 0 : ℂ) • A i.2 p) ((S.spacing 0 : ℂ) • -(H i.2 p)) =
        -((S.spacing 0 : ℂ)⁻¹ • psi ((S.spacing 0 : ℂ) • H i.2 p) ((S.spacing 0 : ℂ) • -(A i.2 p)))
      rw [smul_neg, smul_neg, psi_neg_right (small h₁) (small h₂), smul_neg]
    unfold gradU Dfw
    rw [eq _ ((mul_norm_add_unit_le hU ha _ _).trans hA) ((mul_norm_add_unit_le hU ha _ _).trans hH), eq _ ((mul_norm_le_unitNorm ha' _).trans hA) ((mul_norm_le_unitNorm ha' _).trans hH)]
  rw [← gradIncrement_neg (c := movedForm (S.spacing 0) H (-A))]
  simp only [gradIncrement, aux x hAx hHx, aux z hAz hHz]

/-- **The Hölder bound over another centre, at a site**: over `e^{ia₀H}U` the form `log(e^{ia₀A}e^{-ia₀H})` has the bound of `A` over `U` plus a multiple of the bound of `H`. -/
theorem sq_mul_gradIncrement_changeCentre_le [NeZero N] (hU : IsGField G U) (hβ : β ≤ 1) (hH : IsLinkBound U (S.spacing j) j β x H l) (hl : l < 1 / 256) (hh : 0 ≤ h)
    (hA : ∀ y, d1 x y ≤ d1 x z → unitNorm U A (S.spacing j) y ≤ 1 / 128) (hz : d1 x z ≤ S.L ^ j) (hγ : IsShortest x z γ)
    (hi : S.spacing j ^ 2 * gradIncrement U A x z γ ≤ h * ((d1 x z : ℝ) / S.L ^ j) ^ β) :
    S.spacing j ^ 2 * gradIncrement (expMul (S.spacing 0 : ℂ) H U) (movedForm (S.spacing 0) A (-H)) x z γ ≤ (h + 600 * l * (1 + 20 * h)) * ((d1 x z : ℝ) / S.L ^ j) ^ β := by
  have ha : S.spacing 0 ≤ S.spacing j := S.spacing_monotone (Nat.zero_le j)
  have hj := S.spacing_pos j
  have hx : d1 x x ≤ S.L ^ j := by simp [d1_self]
  have hl₀ : 0 ≤ l := (unitNorm_nonneg hj.le).trans (hH.1 x hx)
  have hLj : (0 : ℝ) < (S.L : ℝ) ^ j := pow_pos (Nat.cast_pos.2 S.L_pos) j
  obtain ⟨W, hW⟩ : ∃ W : ℝ, W = ((d1 x z : ℝ) / S.L ^ j) ^ β := ⟨_, rfl⟩
  have hW₀ : 0 ≤ W := by rw [hW]; positivity
  have h₁ : S.spacing j ^ 2 * gradIncrement U (movedForm (S.spacing 0) A (-H)) x z γ ≤ (h + 512 * l * (1 + 20 * h)) * W := by
    rw [gradIncrement_movedForm_neg hU ha ((hA x (by simp [d1_self])).trans (by norm_num)) ((hA z le_rfl).trans (by norm_num)) ((hH.1 x hx).trans (by linarith only [hl])) ((hH.1 z hz).trans (by linarith only [hl])), hW]
    exact holderSingle (E := H) (B := -A) (h := h) (k := l) hU hβ hH hl (fun y hy => by rw [unitNorm_neg]; exact hA y hy) hz hγ (by rwa [gradIncrement_neg])
  have hm (p : Site S.size) (hp : d1 x p ≤ d1 x z) : unitNorm U (movedForm (S.spacing 0) A (-H)) (S.spacing j) p ≤ 1 / 32 := by
    have hA' := hA p hp
    have hH' : unitNorm U (-H) (S.spacing j) p ≤ l := by rw [unitNorm_neg]; exact hH.1 p (hp.trans hz)
    refine (unitNorm_movedForm_le_one_add_mul (S := S) (s := 1 / 128) hU ha (by norm_num) hA' (hH'.trans (by linarith only [hl]))).trans ?_
    linarith only [hA', hH', hl]
  have hd : S.spacing 0 * d1 x z ≤ S.spacing j := by
    rw [S.spacing_eq_pow_mul j, mul_comm (S.spacing 0)]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hz) (S.spacing_pos 0).le
  have hω : S.spacing 0 * d1 x z / S.spacing j ≤ W := by
    rw [hW, S.spacing_eq_pow_mul j, mul_comm (S.spacing 0), mul_div_mul_right _ _ (S.spacing_pos 0).ne']
    exact Real.self_le_rpow_of_le_one (by positivity) ((div_le_one hLj).2 (by exact_mod_cast hz)) hβ
  have h₂ := sq_mul_abs_gradIncrement_expMul_sub_le (S := S) (A := H) (c := movedForm (S.spacing 0) A (-H)) (a := S.spacing j) (τ := l) (m := 1 / 32) hU ha (by linarith only [hl]) hγ hd
    (fun p hp => hH.1 p (hp.trans hz)) hm
  have h₃ : S.spacing j ^ 2 * gradIncrement (expMul (S.spacing 0 : ℂ) H U) (movedForm (S.spacing 0) A (-H)) x z γ -
      S.spacing j ^ 2 * gradIncrement U (movedForm (S.spacing 0) A (-H)) x z γ ≤ 47 * l * (1 / 32) * W := by
    rw [← mul_sub]
    exact (mul_le_mul_of_nonneg_left (le_abs_self _) (sq_nonneg _)).trans (h₂.trans (mul_le_mul_of_nonneg_left hω (by positivity)))
  have h₄ : 0 ≤ l * W := mul_nonneg hl₀ hW₀
  have h₅ : 0 ≤ l * h * W := mul_nonneg (mul_nonneg hl₀ hh) hW₀
  have h₆ : (h + 600 * l * (1 + 20 * h)) * W = (h + 512 * l * (1 + 20 * h)) * W + 88 * (l * W) + 1760 * (l * h * W) := by ring
  rw [← hW, h₆]
  linarith only [h₁, h₃, h₄, h₅]

/-- **The Hölder bound over another centre, in the layers** (`prop:third-pair`, `prop:membership-chain`): let `U₁^{g⁻¹} = e^{ia₀H}U` on the bonds of `O`, with values of `g` in `G`. A form `A` over `U` with the numbers
`h_i` in the layers gives the form `Ad_g log(e^{ia₀A}e^{-ia₀H})` over `U₁` with the numbers `h_i + 600 l_i(1 + 20h_i)`, if `l_i` bounds `H` with its first differences and their modulus near the sites of the
layer `i`. -/
theorem centreOuterHolder [NeZero N] {C : CubeSystem} {R : ℕ} [NeZero R] {he : C.eM ≤ C.mT} (D : DomainSeq C.toScales C.eM he R) {n : ℕ} {O : Finset (Site C.size)} {U U₁ : Config N C.size}
    {g : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ} {Ω : ℕ → Set (Tor (ellT D.toSeqDom.L D.toSeqDom.mT))} {Y : Set (Tor (ellT D.toSeqDom.L D.toSeqDom.mT))} (hY : Y = C.toScales.toTorus O)
    {A H : Form1 N C.size} {h l : ℕ → ℝ} (hU : IsGField G U) (hg : ∀ x, g x ∈ G.carrier) (hβ : β ≤ 1)
    (heq : EqOnBondsIn O (U₁.gauge g⁻¹) (expMul (C.spacing 0 : ℂ) H U)) (hh : ∀ i, 0 ≤ h i) (hl : ∀ i ≤ n, l i < 1 / 256)
    (hs : ∀ i ≤ n, ∀ x ∈ O, InLayer D.toSeqDom Ω n i (Site.cast D.size_eq_N0 x) →
      IsLinkBound U (C.spacing i) i β x H (l i) ∧ ∀ y, d1 x y ≤ C.L ^ i → (∀ κ l, plaqCorners y κ l ⊆ O) → unitNorm U A (C.spacing i) y ≤ 1 / 128)
    (hA : HasHolderBound D.toSeqDom β Ω n Y h (U.cast D.size_eq_N0) (Form1.cast D.size_eq_N0 A)) :
    HasHolderBound D.toSeqDom β Ω n Y (fun i ↦ h i + 600 * l i * (1 + 20 * h i)) (U₁.cast D.size_eq_N0)
      (Form1.cast D.size_eq_N0 (AdF1 g (movedForm (C.spacing 0) A (-H)))) := by
  obtain ⟨V, hV⟩ : ∃ V : Config N C.size, V = expMul (C.spacing 0 : ℂ) H U := ⟨_, rfl⟩
  have hUV : EqOnBondsIn O (V.gauge g) U₁ := by
    intro a ha
    rw [hV, Config.gauge, ← heq a ha, Config.gauge]
    simp [mul_assoc]
  refine ZoneSetup.zoneReadCongr (S := D.toSeqDom) (Ω := Ω) (J := Y) (j := n) (β := β) (A := Form1.cast D.size_eq_N0 (AdF1 g (movedForm (C.spacing 0) A (-H))))
    (U := (V.gauge g).cast D.size_eq_N0) (V := U₁.cast D.size_eq_N0) (r := fun i ↦ h i + 600 * l i * (1 + 20 * h i)) ?_ (ZoneSetup.zoneReadCastBonds (X := O) D hY hUV)
  rw [ZoneSetup.zoneReadCast (S := D.toSeqDom) D.size_eq_N0] at hA ⊢
  intro i x hil μ ν z γ hall hne hd hγ
  have hb := fun jk : Fin 4 × Fin 4 => hA i x hil jk.1 jk.2 z γ hall hne hd hγ
  simp only [D.sp_toSeqDom, D.aC_toSeqDom] at hb ⊢
  have ha : 0 < C.spacing i := C.spacing_pos i
  have hcor (y : Site C.size) (hy : d1 x y ≤ d1 x z) (κ l : Fin 4) : plaqCorners y κ l ⊆ O := by
    have hx := hall y hy κ l
    rw [hY] at hx
    exact (plaqIn_fineSet_cast_iff (D.ef_preimage_toTorus O)).1 hx
  have hxO : x ∈ O := (plaqCorners_subset_iff.1 (hcor x (by simp [d1_self]) μ ν)).1
  obtain ⟨hH, hAs⟩ := hs i hil.le x hxO hil
  have hi : C.spacing i ^ 2 * gradIncrement U A x z γ ≤ h i * ((d1 x z : ℝ) / C.L ^ i) ^ β := by
    rw [gradIncrement, ← le_div_iff₀' (sq_pos_of_pos ha)]
    refine (pi_norm_le_iff_of_nonneg (div_nonneg (mul_nonneg (hh i) (by positivity)) (sq_nonneg _))).2 fun jk => (le_div_iff₀' (sq_pos_of_pos ha)).2 ?_
    rw [mul_comm (h i)]
    exact hb jk
  have key := sq_mul_gradIncrement_changeCentre_le (S := C.toScales) (j := i) (h := h i) (l := l i) hU hβ hH (hl i hil.le) (hh i) (fun y hy ↦ hAs y (hy.trans hd) (hcor y hy)) hd hγ hi
  rw [← hV, ← gradIncrement_gauge (u := g) (U := V) (c := movedForm (C.spacing 0) A (-H)) (G.unitary _ (hg x)) hγ, mul_comm (h i + _)] at key
  exact (mul_le_mul_of_nonneg_left (norm_le_pi_norm (fun jk ↦ Ad ((V.gauge g).hol γ) (gradU (C.spacing 0 : ℂ) (V.gauge g) (AdF1 g (movedForm (C.spacing 0) A (-H))) jk z) -
    gradU (C.spacing 0 : ℂ) (V.gauge g) (AdF1 g (movedForm (C.spacing 0) A (-H))) jk x) (μ, ν)) (sq_nonneg _)).trans key

end CoreLean.WilsonLoop

end
