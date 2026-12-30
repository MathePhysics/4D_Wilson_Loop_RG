module

public import CoreLean.WilsonLoop.Core.ComparisonMap
public import CoreLean.WilsonLoop.Core.CurrentTwoForms
public import CoreLean.WilsonLoop.Core.ExcessAtSite

/-!
# Moves with a bound of the currents

Two critical configurations whose data differ by little are smooth moves of each other (`IsComparisonMap.relative`).  This file adds that their currents differ by as little, in the units
of the layers: with `U_b = (e^{ia₀H(b)}V)^{w(b)}` the current of `U_{b₂}` is the transform by `w(b₂)w(b₁)⁻¹` of the current of `U_{b₁}`, up to `D^*_V D_V(H(b₂) - H(b₁))` and the
difference of the remainders of `eq:current-expansion`.  Both are bounded by the difference of the rows.  So the whole difference of the currents can be a part of the form `p` of
the second entry of a pair, and no modulus of the first differences of the relative form is needed.

## Main definitions

* `DomainSeq.IsCurrentMove`: a smooth move with this bound of the currents.

## Main statements

* `IsComparisonMap.norm_current_sub_le`: the currents at two rows.

## References

* Core `lem:two-moves-comparison`, `eq:current-expansion`, `prop:chain-excess`.
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks Lattices SeqDom SequenceIndex RetainedVariational AverageHolo Transports LatticePaths

variable {N : ℕ} {G : GaugeGroup N} {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ}

namespace DomainSeq

/-- **A smooth move with a bound of the currents** (Core, `lem:two-moves-comparison`, `prop:chain-excess`): `U = (e^{ia₀H}V)^w` on `W` with the bounds of `IsSmoothLayerMove`, and at every inner bond
`(μ, x)` of `W`, `x` in the layer `i`, `a_i³‖J(U)(x) - Ad_{w(x)}J(V)(x)‖` is at most every number which bounds `t` at `x` and at the sites `x - e_ν`, `ν ≠ μ`. -/
structure IsCurrentMove (hG : G.LieInput) (D : DomainSeq S e he R) (W : Finset (Site S.size)) (V : Config N S.size) (t : Site S.size → ℝ) (H : Form1 N S.size)
    (w : Site S.size → (Matrix (Fin N) (Fin N) ℂ)ˣ) (U : Config N S.size) : Prop extends D.IsSmoothLayerMove G W V t H w U where
  /-- The difference of the currents, in the unit of the layer. -/
  current_le : ∀ μ x, (μ, x) ∈ innerBondsIn W → ∀ s, t x ≤ s → (∀ ν, ν ≠ μ → t (x - unit _ ν) ≤ s) →
    S.spacing (D.toDomSeq.sc x) ^ 3 * ‖current (S.spacing 0 : ℂ) hG U μ x - Ad (w x) (current (S.spacing 0 : ℂ) hG V μ x)‖ ≤ s

variable {hG : G.LieInput} {D : DomainSeq S e he R} {W W' : Finset (Site S.size)} {V V' U U' : Config N S.size} {t t' : Site S.size → ℝ} {H : Form1 N S.size}
  {w : Site S.size → (Matrix (Fin N) (Fin N) ℂ)ˣ}

/-- Such a move on `W` is one on a smaller set, and with a larger bound there. -/
theorem IsCurrentMove.mono (h : D.IsCurrentMove hG W V t H w U) (hW : W' ⊆ W) (ht : ∀ x ∈ W', t x ≤ t' x) : D.IsCurrentMove hG W' V t' H w U where
  toIsSmoothLayerMove := h.toIsSmoothLayerMove.mono hW ht
  current_le μ x hb s hx hs := by
    have hsub {ν : Fin 4} (hν : ν ≠ μ) := plaqCorners_subset_iff.1 (mem_innerBondsIn.1 hb ν hν).2
    exact h.current_le μ x (innerBondsIn_mono hW hb) s ((ht x (mem_bondsIn.1 (innerBondsIn_subset_bondsIn W' hb)).1).trans hx) fun ν hν ↦ (ht _ (hsub hν).1).trans (hs ν hν)

/-- Such a move reads the two configurations on the bonds in `W`. -/
theorem IsCurrentMove.congr (h : D.IsCurrentMove hG W V t H w U) (hV : EqOnBondsIn W V V') (hU : EqOnBondsIn W U U') : D.IsCurrentMove hG W V' t H w U' where
  toIsSmoothLayerMove := h.toIsSmoothLayerMove.congr hV hU
  current_le μ x hb s hx hs := by
    rw [← current_congr_of_eqOnBondsIn (b := (μ, x)) _ hG hU hb, ← current_congr_of_eqOnBondsIn (b := (μ, x)) _ hG hV hb]
    exact h.current_le μ x hb s hx hs

end DomainSeq

/-- The norm `N(c; x)` from the bounds of the components. -/
theorem unitNorm_le_two_mul_of_forall {U : Config N S.size} {c : Form1 N S.size} {a q : ℝ} {x : Site S.size} (ha : 0 < a) (hq : 0 ≤ q)
    (h : ∀ μ ν, a * ‖c μ x‖ + a ^ 2 * ‖Dfw (S.spacing 0 : ℂ) U ν (c μ) x‖ ≤ q) : unitNorm U c a x ≤ 2 * q := by
  have h₁ : ‖fun μ ↦ c μ x‖ ≤ q / a := (pi_norm_le_iff_of_nonneg (by positivity)).2 fun μ ↦ (le_div_iff₀' ha).2 ((le_add_of_nonneg_right (by positivity)).trans (h μ 0))
  have h₂ : ‖fun i ↦ gradU (S.spacing 0 : ℂ) U c i x‖ ≤ q / a ^ 2 := (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i ↦
    (le_div_iff₀' (by positivity)).2 ((le_add_of_nonneg_left (by positivity)).trans (h i.2 i.1))
  rw [le_div_iff₀' ha] at h₁
  rw [le_div_iff₀' (by positivity)] at h₂
  rw [unitNorm]
  linarith only [h₁, h₂]

namespace IsComparisonMap

variable [NeZero N] [NeZero R] {D : DomainSeq S e he R} {W : Finset (Site S.size)} {F : SupportField G W} {δ C C' s t : ℝ} {U : (LBond D.toSeqDom → Matrix (Fin N) (Fin N) ℂ) → Config N S.size}
  {H : (LBond D.toSeqDom → Matrix (Fin N) (Fin N) ℂ) → Form1 N S.size} {w : (LBond D.toSeqDom → Matrix (Fin N) (Fin N) ℂ) → Site S.size → (Matrix (Fin N) (Fin N) ℂ)ˣ}

/-- **The currents of the configurations at two rows** (Core, `lem:two-moves-comparison` with `eq:current-expansion`), over a regular gauge field on `W`: at an inner bond `(μ, x)` of `W` they differ, after
the gauge transformation, by the difference of the rows seen from `x` and from the sites `x - e_ν`. -/
theorem norm_current_sub_le (hG : G.LieInput) (hGc : G.carrier ≤ G.complexified) (h : IsComparisonMap D W (F.extend 1) δ C C' s U H w) (hδ : 0 < δ) (hC : 0 ≤ C) (hC' : 0 ≤ C') (hRM : S.L ≤ R * S.L ^ e)
    (hr1 : summationR1 S.L (1 / 2) (δ / 2) ≤ ((R * S.L ^ e : ℕ) : ℝ)) (hs₀ : 0 ≤ s) (hs : (1 + C') * (C * (8 * summationC1 S.L (1 / 2) (δ / 2) * s)) ≤ 1 / 256)
    (hsL : 2 * ((S.L : ℝ) ^ 2 * (C * (8 * summationC1 S.L (1 / 2) (δ / 2) * s))) ≤ 1 / (48 * Real.sqrt N)) (ht : 0 ≤ t) (hF : F ∈ regularFields D W hG t) (htL : Real.sqrt N * ((S.L : ℝ) ^ 2 * t) ≤ 1 / 512)
    {b₁ b₂ : LBond D.toSeqDom → Matrix (Fin N) (Fin N) ℂ} (hb₁ : b₁ ∈ rowPolydiscC G (LBond D.toSeqDom) s) (hb₂ : b₂ ∈ rowPolydiscC G (LBond D.toSeqDom) s) {κ : Site S.size → ℝ} (hκ : ∀ x ∈ W, 0 ≤ κ x)
    (hg : ∀ x ∈ W, D.RowGrowthLE (b₂ - b₁) (δ / 2) (κ x) (SmallFieldBlocks.bc D.toDomSeq x)) {μ : Fin 4} {x : Site S.size} (hb : (μ, x) ∈ innerBondsIn W) {k : ℝ} (hx : κ x ≤ k)
    (hk : ∀ ν, ν ≠ μ → κ (x - unit _ ν) ≤ k) :
    S.spacing (D.toDomSeq.sc x) ^ 3 * ‖current (S.spacing 0 : ℂ) hG (U b₂) μ x - Ad (w b₂ x * (w b₁ x)⁻¹) (current (S.spacing 0 : ℂ) hG (U b₁) μ x)‖ ≤
      2 * ((1 + 4096 * N * (S.L : ℝ) ^ 2) * (C * (8 * summationC1 S.L (1 / 2) (δ / 2) * k))) := by
  have hc₁ := summationC1_nonneg S.L (1 / 2) (δ / 2)
  have hL : (1 : ℝ) ≤ S.L := by exact_mod_cast S.L_pos
  have hN : (1 : ℝ) ≤ Real.sqrt N := by
    rw [Real.one_le_sqrt]; exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne N)
  have hxW := (mem_bondsIn.1 (innerBondsIn_subset_bondsIn W hb)).1
  have hk₀ : 0 ≤ k := (hκ x hxW).trans hx
  have ha := S.spacing_pos (D.toDomSeq.sc x)
  -- the sites `x` and `x - e_ν`: they lie in `W`, and their units are comparable to that of `x`
  have hstar {ν : Fin 4} (hν : ν ≠ μ) {y : Site S.size} (hy : y ∈ ({x, x - unit _ ν} : Finset (Site S.size))) : y ∈ W ∧ κ y ≤ k ∧ D.spacingAt x ≤ S.L * D.spacingAt y ∧ x ∈ plaqCorners y ν μ := by
    rcases Finset.mem_insert.1 hy with rfl | hy
    · exact ⟨hxW, hx, le_mul_of_one_le_left ha.le hL, by simp [plaqCorners]⟩
    · rw [Finset.mem_singleton.1 hy]
      refine ⟨(plaqCorners_subset_iff.1 (mem_innerBondsIn.1 hb ν hν).2).1, hk ν hν, D.spacingAt_le_mul_spacingAt hRM ?_, by simp [plaqCorners]⟩
      exact ((dinf_le_d1 _ _).trans ((d1_comm _ _).trans_le (WalkLocal.d1_sub_unit_le x ν))).trans (Nat.one_le_iff_ne_zero.2 (pow_pos S.L_pos _).ne')
  -- the difference of the two forms
  have hm {y : Site S.size} (hy : y ∈ W) (hyk : κ y ≤ k) : C * retainedComparisonMoment D.toSeqDom δ univ (b₂ - b₁) (WalkFamilies.blockPoint (y.cast D.size_eq_N0)) ≤ C * (8 * summationC1 S.L (1 / 2) (δ / 2) * k) :=
    mul_le_mul_of_nonneg_left ((DomainSeq.retainedComparisonMoment_le_of_rowGrowthLE hδ hRM hr1 (hκ y hy) (hg y hy)).trans (mul_le_mul_of_nonneg_left hyk (by positivity))) hC
  have hd {ν : Fin 4} (hν : ν ≠ μ) {y : Site S.size} (hy : y ∈ ({x, x - unit _ ν} : Finset (Site S.size))) :
      unitNorm (F.extend 1).toConfig (H b₂ - H b₁) (S.spacing (D.toDomSeq.sc x)) y ≤ 2 * (S.L : ℝ) ^ 2 * (C * (8 * summationC1 S.L (1 / 2) (δ / 2) * k)) := by
    obtain ⟨hyW, hyk, hsp, -⟩ := hstar hν hy
    have hq : 0 ≤ C * (8 * summationC1 S.L (1 / 2) (δ / 2) * k) := by positivity
    have h₁ : unitNorm (F.extend 1).toConfig (H b₂ - H b₁) (D.spacingAt y) y ≤ 2 * (C * (8 * summationC1 S.L (1 / 2) (δ / 2) * k)) :=
      unitNorm_le_two_mul_of_forall (D.spacingAt_pos y) hq fun μ' ν' ↦ (h.sub_le b₁ hb₁ b₂ hb₂ μ' ν' y).trans (hm hyW hyk)
    have h₂ : unitNorm (F.extend 1).toConfig (H b₂ - H b₁) (S.spacing (D.toDomSeq.sc x)) y ≤ (S.L : ℝ) ^ 2 * unitNorm (F.extend 1).toConfig (H b₂ - H b₁) (D.spacingAt y) y :=
      unitNorm_le_sq_mul ha.le (D.spacingAt_pos y).le hL hsp
    have h₃ := mul_le_mul_of_nonneg_left h₁ (sq_nonneg (S.L : ℝ))
    linarith only [h₂, h₃]
  -- each of the two forms
  have hone {b : LBond D.toSeqDom → Matrix (Fin N) (Fin N) ℂ} (hbs : b ∈ rowPolydiscC G (LBond D.toSeqDom) s) {ν : Fin 4} (hν : ν ≠ μ) {y : Site S.size} (hy : y ∈ ({x, x - unit _ ν} : Finset (Site S.size))) :
      unitNorm (F.extend 1).toConfig (H b) (S.spacing (D.toDomSeq.sc x)) y ≤ (S.L : ℝ) ^ 2 * (C * (8 * summationC1 S.L (1 / 2) (δ / 2) * s)) := by
    obtain ⟨-, -, hsp, -⟩ := hstar hν hy
    refine (unitNorm_le_sq_mul ha.le (S.spacing_pos _).le hL hsp).trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
    refine (unitNorm_le_comparisonFieldSize _ _ (S.spacing_pos _).le y).trans (((h.isMove b hbs).size_le y).trans (mul_le_mul_of_nonneg_left ?_ hC))
    exact DomainSeq.retainedComparisonMoment_le_of_rowGrowthLE hδ hRM hr1 hs₀ fun c ↦
      ((norm_le_pi_norm b c).trans hbs.2).trans (le_mul_of_one_le_right hs₀ (Real.one_le_exp (mul_nonneg (by positivity) (D.siteDist_nonneg _ _))))
  -- the currents of the two moves over the gauge field
  have hU {b : LBond D.toSeqDom → Matrix (Fin N) (Fin N) ℂ} (hbs : b ∈ rowPolydiscC G (LBond D.toSeqDom) s) :
      current (S.spacing 0 : ℂ) hG (U b) μ x = Ad (w b x) (current (S.spacing 0 : ℂ) hG (expMul (S.spacing 0 : ℂ) (H b) (F.extend 1).toConfig) μ x) := by
    have e₁ : expMul (S.spacing 0 : ℂ) (H b) (F.extend 1).toConfig = moveC (F.extend 1).toConfig ((S.spacing 0 : ℂ) • H b) := by
      funext ν y
      simp only [expMul, moveC, Pi.smul_apply, mul_smul]
    rw [current_congr_of_eqOnBondsIn (b := (μ, x)) _ hG (h.isMove b hbs).eq_gauge_moveC hb, current_gauge _ hG _ (h.isMove b hbs).gauge_mem_complexified, ← e₁]
    rfl
  have key := pow_mul_norm_current_expMul_sub_le (U := (F.extend 1).toConfig) (A := 0) (c := H b₂) (c' := H b₁) (a := S.spacing (D.toDomSeq.sc x)) (τ := 0) (t := (S.L : ℝ) ^ 2 * t) (D := W) (μ := μ) (x := x) hG hGc
    (F.extend 1).isGField_toConfig (S.spacing_monotone (Nat.zero_le _)) (fun _ _ ↦ (G.lieCSubmodule hG).zero_mem) (fun b _ ↦ (h.isMove b₂ hb₂).mem_lieC _ _) (fun b _ ↦ (h.isMove b₁ hb₁).mem_lieC _ _) hb
    (fun _ _ _ _ ↦ unitNorm_zero.le) (fun _ hν _ hy ↦ hone hb₂ hν hy) (fun _ hν _ hy ↦ hone hb₁ hν hy) (fun _ hν _ hy ↦ hd hν hy)
    (fun ν hν y hy ↦ D.plaqDev_extend_le_of_mem_plaqCorners hG ht hF 1 (S.L_pos.trans_le hRM) hν ((Finset.mem_insert.1 hy).elim (fun e ↦ e ▸ (mem_innerBondsIn.1 hb ν hν).1)
      fun e ↦ (Finset.mem_singleton.1 e) ▸ (mem_innerBondsIn.1 hb ν hν).2) (hstar hν hy).2.2.2) htL (by norm_num) ?_ hsL
  swap
  · rw [mul_zero, add_zero, le_div_iff₀ (by positivity)]
    linarith only [htL]
  rw [expMul_zero_left] at key
  have hsec := (le_add_of_nonneg_right (by positivity)).trans ((h.sub_second_le b₁ hb₁ b₂ hb₂ μ x).trans (hm hxW hx))
  rw [hU hb₂, hU hb₁, Ad_mul, ← Ad_mul (w b₁ x)⁻¹, inv_mul_cancel, Ad_one, ← Ad_sub]
  have hw : ‖((w b₂ x : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ 1 / 4 :=
    ((le_add_of_nonneg_left (mul_nonneg (S.spacing_pos _).le (norm_nonneg _))).trans ((h.isSmoothLayerMove hδ hC hC' hRM hr1 hs₀ hb₂).size_le x hxW)).trans (hs.trans (by norm_num))
  have hAd := (norm_Ad_le_two_of_near hw (current (S.spacing 0 : ℂ) hG (expMul (S.spacing 0 : ℂ) (H b₂) (F.extend 1).toConfig) μ x -
    current (S.spacing 0 : ℂ) hG (expMul (S.spacing 0 : ℂ) (H b₁) (F.extend 1).toConfig) μ x)).1
  have h₁ := mul_le_mul_of_nonneg_left hAd (pow_pos ha 3).le
  linarith only [h₁, key, hsec]

end IsComparisonMap

end CoreLean.WilsonLoop
