module

public import CoreLean.CloseTransports
public import CoreLean.NearDataSecond
public import CoreLean.NearCancellationR
public import CoreLean.WilsonLoop.Core.BoxFrameField
public import CoreLean.WilsonLoop.Core.TwistBounds

/-!
# The logarithm on the transition

Core `prop:third-pair`, `eq:third-zone-field`. All four bonds are
transported to the same frame. The logarithm at the far end of a bond
is eliminated by the relation between the two charts. Subtract the
convex combination with the cut-off frozen at the first site before
estimating the mixed difference.
-/

@[expose] public section

open Metric
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

variable {N : ℕ}

/-- Outer form, inner form, transition logarithm and the two scalar
coordinates of the cut-off, in units given in `zoneLogBond`. -/
abbrev ZoneJet (N : ℕ) :=
  (Matrix (Fin N) (Fin N) ℂ × Matrix (Fin N) (Fin N) ℂ × Matrix (Fin N) (Fin N) ℂ) × ℂ × ℂ

/-- The logarithm in mesh units. Here `A,B` are the two bond logarithms
in mesh units, `X` is the logarithm of the change of chart at the start,
and the cut-off has values `s,s+d` at the ends. -/
def zoneFormula (A B X : Matrix (Fin N) (Fin N) ℂ) (s d : ℂ) :=
  psi (psi (s • X) A) (-((s + d) • psi (-B) (psi X A)))

/-- With `q = a₀/a_h`, `M` bounds the two forms in unit `a_h` and the
transition logarithm. The cut-off differs from `t` by at most `κ`
and its bond difference by at most `q κ`. -/
def zoneLogBond (q M κ t : ℝ) (w : ZoneJet N) :=
  zoneFormula ((↑(q * M) : ℂ) • w.1.1) ((↑(q * M) : ℂ) • w.1.2.1) ((M : ℂ) • w.1.2.2)
    ((t : ℂ) + (κ : ℂ) * w.2.1) ((↑(q * κ) : ℂ) * w.2.2)

/-- Mixed difference of four quantities transported to the first site. -/
def zoneMixed {E : Type*} [AddCommGroup E] (x y z w : E) := w - y - z + x

variable {q M κ t : ℝ}

private theorem zonePsi {X Y : Matrix (Fin N) (Fin N) ℂ}
    (hX : ‖X‖ ≤ 1 / 64) (hY : ‖Y‖ ≤ 1 / 64) :
    ‖psi X Y - X - Y‖ ≤ 64 * (‖X‖ * ‖Y‖) := by
  have h : ‖psi X Y - psi X 0 - (X - X) - (Y - 0)‖ ≤
      64 * (‖Y‖ * ‖X - X‖ + ‖X‖ * ‖Y - 0‖) :=
    norm_psi_sub_psi_sub_sub_le (hX.trans (by norm_num)) (by simp)
      (hX.trans (by norm_num)) (hY.trans (by norm_num))
  simpa only [psi_zero_right (hX.trans_lt (by norm_num)), sub_self, norm_zero,
    mul_zero, zero_add, sub_zero] using h

private theorem zonePsiNear {X Y : Matrix (Fin N) (Fin N) ℂ}
    (hX : ‖X‖ ≤ 1 / 64) (hY : ‖Y‖ ≤ 1 / 64) :
    ‖psi X Y - X‖ ≤ 2 * ‖Y‖ ∧ ‖psi X Y - Y‖ ≤ 2 * ‖X‖ := by
  have h : ‖psi X Y - X - Y‖ ≤ 64 * (‖X‖ * ‖Y‖) := zonePsi hX hY
  constructor
  · linarith only [norm_le_insert' (psi X Y - X) Y, h,
      mul_le_mul_of_nonneg_right hX (norm_nonneg Y)]
  · rw [sub_right_comm] at h
    linarith only [norm_le_insert' (psi X Y - Y) X, h,
      mul_le_mul_of_nonneg_left hY (norm_nonneg X)]

private theorem zonePsiCancel {X Y : Matrix (Fin N) (Fin N) ℂ}
    (hX : ‖X‖ ≤ 1 / 8) (hY : ‖Y‖ ≤ 1 / 8) :
    ‖psi X (-Y) - (X - Y)‖ ≤ 64 * (‖X‖ * ‖X - Y‖) := by
  have h : ‖psi X (-Y) - psi X (-X) - (X - X) - (-Y - -X)‖ ≤
      64 * (‖-Y‖ * ‖X - X‖ + ‖X‖ * ‖-Y - -X‖) :=
    norm_psi_sub_psi_sub_sub_le hX (by rwa [norm_neg]) hX (by rwa [norm_neg])
  simpa only [NearCancellationR.psi_neg_self, sub_self, norm_zero, mul_zero, zero_add,
    sub_zero, neg_sub_neg] using h

private def zoneFrozen (q M t : ℝ) (w : ZoneJet N) :=
  ((1 - t : ℝ) : ℂ) • ((↑(q * M) : ℂ) • w.1.1) +
    (t : ℂ) • ((↑(q * M) : ℂ) • w.1.2.1)

private def zoneResidual (q M κ t : ℝ) (w : ZoneJet N) :=
  zoneLogBond q M κ t w - zoneFrozen q M t w

private theorem zoneExpansion {A B X : Matrix (Fin N) (Fin N) ℂ} {s d : ℂ}
    (hq : q ∈ Set.Icc (0 : ℝ) 1) (hm : M ∈ Set.Icc (0 : ℝ) (1 / 4096))
    (hk : κ ∈ Set.Icc (0 : ℝ) 1) (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (hA : ‖A‖ ≤ 4 * (q * M)) (hB : ‖B‖ ≤ 4 * (q * M)) (hX : ‖X‖ ≤ 4 * M)
    (hs : ‖s - (t : ℂ)‖ ≤ 4 * κ) (hd : ‖d‖ ≤ 4 * (q * κ)) :
    ‖zoneFormula A B X s d - (((1 - t : ℝ) : ℂ) • A + (t : ℂ) • B)‖ ≤
      1000000 * q * M * (M + κ) := by
  have hqM : q * M ≤ M := mul_le_of_le_one_left hm.1 hq.2
  have hqk : q * κ ≤ κ := mul_le_of_le_one_left hk.1 hq.2
  have hs' : ‖s‖ ≤ 5 := by
    have htr : ‖(t : ℂ)‖ ≤ 1 := by rw [Complex.norm_real, Real.norm_of_nonneg ht.1]; exact ht.2
    linarith only [norm_le_insert' s (t : ℂ), hs, hk.2, htr]
  have ha : ‖A‖ ≤ 1 / 64 := by linarith only [hA, hqM, hm.2]
  have hb : ‖-B‖ ≤ 1 / 64 := by rw [norm_neg]; linarith only [hB, hqM, hm.2]
  have hx : ‖X‖ ≤ 1 / 64 := by linarith only [hX, hm.2]
  have hS : ‖s • X‖ ≤ 20 * M := by
    rw [norm_smul]
    exact (mul_le_mul hs' hX (norm_nonneg _) (by norm_num)).trans_eq (by ring)
  have hsx : ‖s • X‖ ≤ 1 / 64 := by linarith only [hS, hm.2]
  let Y := psi X A
  let P := psi (-B) Y
  let F := psi (s • X) A
  have hy : ‖Y‖ ≤ 12 * M := by
    linarith only [norm_le_insert' Y X, (zonePsiNear hx ha).1, hA, hX, hqM]
  have hy' : ‖Y‖ ≤ 1 / 64 := by linarith only [hy, hm.2]
  have hp : ‖P - X‖ ≤ 16 * (q * M) := by
    have h : ‖P - Y‖ ≤ 2 * ‖B‖ := by simpa only [norm_neg] using (zonePsiNear hb hy').2
    linarith only [norm_sub_le_norm_sub_add_norm_sub P Y X, h, (zonePsiNear hx ha).1, hA, hB]
  have hp' : ‖P‖ ≤ 20 * M := by linarith only [norm_le_insert' P X, hp, hqM, hX]
  have hf : ‖F - s • X‖ ≤ 8 * (q * M) := by linarith only [(zonePsiNear hsx ha).1, hA]
  have hf' : ‖F‖ ≤ 28 * M := by linarith only [norm_le_insert' F (s • X), hf, hS, hqM]
  have hsp : ‖(s + d) • P‖ ≤ 1 / 8 := by
    rw [norm_smul]
    exact (mul_le_mul ((norm_add_le s d).trans (by linarith only [hs', hd, hk.2, hqk] :
      ‖s‖ + ‖d‖ ≤ 9)) hp' (norm_nonneg _) (by norm_num)).trans (by linarith only [hm.2])
  have dp : ‖d • P‖ ≤ 80 * (q * M) * κ := by
    rw [norm_smul]
    exact (mul_le_mul hd hp' (norm_nonneg _) (mul_nonneg (by norm_num)
      (mul_nonneg hq.1 hk.1))).trans_eq (by ring)
  have diff : ‖F - (s + d) • P‖ ≤ 168 * (q * M) := by
    rw [show F - (s + d) • P = (F - s • X) - s • (P - X) - d • P by module]
    refine (norm_sub_le _ _).trans ((add_le_add (norm_sub_le _ _) dp).trans ?_)
    rw [norm_smul]
    linarith only [hf, mul_le_mul hs' hp (norm_nonneg _) (by norm_num),
      mul_le_of_le_one_right (mul_nonneg hq.1 hm.1) hk.2]
  have hrest : ‖psi F (-((s + d) • P)) - (F - (s + d) • P)‖ ≤
      301056 * q * M * M :=
    (zonePsiCancel (hf'.trans (by linarith only [hm.2])) hsp).trans
      ((mul_le_mul_of_nonneg_left (mul_le_mul hf' diff (norm_nonneg _)
        (mul_nonneg (by norm_num) hm.1)) (by norm_num)).trans_eq (by ring))
  have hpErr : ‖P - X - (A - B)‖ ≤ 4096 * q * M * M := by
    rw [show P - X - (A - B) = (P - -B - Y) + (Y - X - A) by abel]
    refine (norm_add_le _ _).trans ((add_le_add (zonePsi hb hy') (zonePsi hx ha)).trans ?_)
    rw [norm_neg]
    linarith only [mul_le_mul hB hy (norm_nonneg _) ((norm_nonneg _).trans hB),
      mul_le_mul hX hA (norm_nonneg _) ((norm_nonneg _).trans hX), mul_nonneg
        (mul_nonneg hq.1 hm.1) hm.1]
  have hlin : ‖F - (s + d) • P - (((1 - t : ℝ) : ℂ) • A + (t : ℂ) • B)‖ ≤
      25600 * q * M * M + 112 * q * M * κ := by
    rw [Complex.ofReal_sub, Complex.ofReal_one, show F - (s + d) • P -
      ((1 - (t : ℂ)) • A + (t : ℂ) • B) = (F - s • X - A) - s • (P - X - (A - B)) -
      (s - (t : ℂ)) • (A - B) - d • P by module]
    refine (norm_sub_le _ _).trans ((add_le_add ((norm_sub_le _ _).trans
      (add_le_add (norm_sub_le _ _) le_rfl)) dp).trans ?_)
    rw [norm_smul, norm_smul]
    refine (add_le_add (add_le_add (add_le_add (zonePsi hsx ha)
      (mul_le_mul hs' hpErr (norm_nonneg _) (by norm_num)))
      (mul_le_mul hs ((norm_sub_le _ _).trans (add_le_add hA hB)) (norm_nonneg _)
        ((norm_nonneg _).trans hs))) le_rfl).trans ?_
    linarith only [mul_le_mul hS hA (norm_nonneg _) ((norm_nonneg _).trans hS)]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (F - (s + d) • P) _).trans
    ((add_le_add hrest hlin).trans ?_)
  linarith only [mul_nonneg (mul_nonneg hq.1 hm.1) hm.1, mul_nonneg (mul_nonneg hq.1 hm.1) hk.1]

private theorem zoneCompose {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f g : E → Matrix (Fin N) (Fin N) ℂ} {x : E}
    (hf : AnalyticAt ℂ f x) (hg : AnalyticAt ℂ g x) (h : ‖f x‖ + ‖g x‖ ≤ 1 / 6) :
    AnalyticAt ℂ (fun y ↦ psi (f y) (g y)) x := by
  have key (Φ : Matrix (Fin N) (Fin N) ℂ × Matrix (Fin N) (Fin N) ℂ →
      Matrix (Fin N) (Fin N) ℂ) (hΦ : AnalyticAt ℂ Φ (f x, g x)) :
      AnalyticAt ℂ (fun z ↦ Φ (f z, g z)) x := AnalyticAt.comp hΦ (hf.prod hg)
  exact key (fun p ↦ psi p.1 p.2) (analyticOnNhd_psi (f x, g x)
    (h.trans_lt (by linarith only [Real.log_two_gt_d9] : (1 : ℝ) / 6 < Real.log 2)))

private theorem zoneUniform (hq : q ∈ Set.Icc (0 : ℝ) 1)
    (hm : M ∈ Set.Icc (0 : ℝ) (1 / 4096)) (hk : κ ∈ Set.Icc (0 : ℝ) 1)
    (ht : t ∈ Set.Icc (0 : ℝ) 1) (w : ZoneJet N) (hw : w ∈ ball (0 : ZoneJet N) 4) :
    AnalyticAt ℂ (zoneResidual q M κ t) w ∧
    ‖zoneResidual q M κ t w‖ ≤ 1000000 * q * M * (M + κ) := by
  let A := fun v : ZoneJet N ↦ ((↑(q * M) : ℂ) • v.1.1)
  let B := fun v : ZoneJet N ↦ ((↑(q * M) : ℂ) • v.1.2.1)
  let X := fun v : ZoneJet N ↦ (M : ℂ) • v.1.2.2
  let s := fun v : ZoneJet N ↦ (t : ℂ) + (κ : ℂ) * v.2.1
  let d := fun v : ZoneJet N ↦ (↑(q * κ) : ℂ) * v.2.2
  have h4 : ‖w‖ ≤ 4 := (mem_ball_zero_iff.1 hw).le
  have scaled {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {c : ℝ} (hc : 0 ≤ c)
      {u : E} (hu : ‖u‖ ≤ ‖w‖) : ‖(c : ℂ) • u‖ ≤ 4 * c := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hc, mul_comm]
    exact mul_le_mul_of_nonneg_right (hu.trans h4) hc
  have ha : ‖A w‖ ≤ 4 * (q * M) := scaled (u := w.1.1) (mul_nonneg hq.1 hm.1)
    ((norm_fst_le w.1).trans (norm_fst_le w))
  have hb : ‖B w‖ ≤ 4 * (q * M) := scaled (u := w.1.2.1) (mul_nonneg hq.1 hm.1)
    ((norm_fst_le w.1.2).trans ((norm_snd_le w.1).trans (norm_fst_le w)))
  have hx : ‖X w‖ ≤ 4 * M := scaled (u := w.1.2.2) hm.1
    ((norm_snd_le w.1.2).trans ((norm_snd_le w.1).trans (norm_fst_le w)))
  have hs : ‖s w - (t : ℂ)‖ ≤ 4 * κ := by
    rw [show s w - (t : ℂ) = (κ : ℂ) • w.2.1 by simp [s]]
    exact scaled (u := w.2.1) hk.1 ((norm_fst_le w.2).trans (norm_snd_le w))
  have hd : ‖d w‖ ≤ 4 * (q * κ) := scaled (u := w.2.2) (mul_nonneg hq.1 hk.1)
    ((norm_snd_le w.2).trans (norm_snd_le w))
  refine ⟨?_, zoneExpansion hq hm hk ht ha hb hx hs hd⟩
  have aa : AnalyticAt ℂ A w := (analyticAt_fst.comp analyticAt_fst).fun_const_smul
  have ab : AnalyticAt ℂ B w :=
    (analyticAt_fst.comp (analyticAt_snd.comp analyticAt_fst)).fun_const_smul
  have ax : AnalyticAt ℂ X w :=
    (analyticAt_snd.comp (analyticAt_snd.comp analyticAt_fst)).fun_const_smul
  have ast : AnalyticAt ℂ s w := analyticAt_const.add
    (analyticAt_const.mul (analyticAt_fst.comp analyticAt_snd))
  have ad : AnalyticAt ℂ d w := analyticAt_const.mul (analyticAt_snd.comp analyticAt_snd)
  have hqm : q * M ≤ M := mul_le_of_le_one_left hm.1 hq.2
  have hs' : ‖s w‖ ≤ 5 := by
    have htr : ‖(t : ℂ)‖ ≤ 1 := by rw [Complex.norm_real, Real.norm_of_nonneg ht.1]; exact ht.2
    linarith only [norm_le_insert' (s w) (t : ℂ), hs, hk.2, htr]
  have hx' : ‖s w • X w‖ ≤ 20 * M := by
    rw [norm_smul]
    exact (mul_le_mul hs' hx (norm_nonneg _) (by norm_num)).trans_eq (by ring)
  have h₁ : ‖X w‖ + ‖A w‖ ≤ 1 / 6 := by linarith only [hx, ha, hqm, hm.2]
  have h₂ : ‖-B w‖ + ‖psi (X w) (A w)‖ ≤ 1 / 6 := by
    rw [norm_neg]
    linarith only [norm_psi_le_mul h₁, hx, ha, hb, hqm, hm.2]
  have h₃ : ‖s w • X w‖ + ‖A w‖ ≤ 1 / 6 := by linarith only [hx', ha, hqm, hm.2]
  have h₄ : ‖psi (s w • X w) (A w)‖ + ‖-((s w + d w) • psi (-B w) (psi (X w) (A w)))‖ ≤
      1 / 6 := by
    have hs9 : ‖s w + d w‖ ≤ 9 := (norm_add_le _ _).trans
      (by linarith only [hs', hd, mul_le_of_le_one_left hk.1 hq.2, hk.2])
    have hP : ‖psi (-B w) (psi (X w) (A w))‖ ≤ 24 * M := by
      have h : ‖-B w‖ ≤ 4 * (q * M) := by rwa [norm_neg]
      linarith only [norm_psi_le_mul h₂, norm_psi_le_mul h₁, h, hx, ha, hqm]
    rw [norm_neg, norm_smul]
    exact (add_le_add (norm_psi_le_mul h₃) (mul_le_mul hs9 hP (norm_nonneg _) (by norm_num))).trans
      (by linarith only [hx', ha, hqm, hm.2])
  exact (zoneCompose (zoneCompose (ast.fun_smul ax) aa h₃)
    ((ast.add ad).fun_smul (zoneCompose ab.neg (zoneCompose ax aa h₁) h₂)).neg h₄).sub
      ((aa.fun_const_smul (c := ((1 - t : ℝ) : ℂ))).add (ab.fun_const_smul (c := (t : ℂ))))

/-- The increment of the first differences in `eq:third-zone-field`.
The four entries correspond to `x, x+μ, z, z+μ`. Take `ω = (|z-x|₁/a_h)^α`.
The factor `q²` on both sides cancels when passing to the gradient in
unit `a_h`. The old Hölder bound `u` enters with coefficient one. -/
theorem zoneHolderIncrement (hq : q ∈ Set.Icc (0 : ℝ) 1)
    (hm : M ∈ Set.Icc (0 : ℝ) (1 / 4096)) (hk : κ ∈ Set.Icc (0 : ℝ) 1)
    (ht : t ∈ Set.Icc (0 : ℝ) 1)
    {x y z w : ZoneJet N} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) (hz : ‖z‖ ≤ 1) (hw : ‖w‖ ≤ 1)
    {L D T ω u v : ℝ}
    (hstep : max ‖y - x‖ ‖w - z‖ ≤ q * L)
    (hfar : ‖w - y‖ ≤ ω * D) (hmix : ‖zoneMixed x y z w‖ ≤ q * ω * T)
    (ho : q * M * ‖(zoneMixed x y z w).1.1‖ ≤ q ^ 2 * ω * u)
    (hi : q * M * ‖(zoneMixed x y z w).1.2.1‖ ≤ q ^ 2 * ω * v) :
    ‖zoneMixed (zoneLogBond q M κ t x) (zoneLogBond q M κ t y)
      (zoneLogBond q M κ t z) (zoneLogBond q M κ t w)‖ ≤
        q ^ 2 * ω * (u + t * v + 500000 * M * (M + κ) * (L * D + T)) := by
  let F := zoneResidual (N := N) q M κ t
  let b := 1000000 * q * M * (M + κ)
  have hn : 0 ≤ b := mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hq.1) hm.1)
    (add_nonneg hm.1 hk.1)
  have hF : ‖zoneMixed (F x) (F y) (F z) (F w)‖ ≤
      8 * b / 4 ^ 2 * max ‖y - x‖ ‖w - z‖ * ‖w - y‖ + 2 * b / 4 * ‖zoneMixed x y z w‖ :=
    CauchyBanach.ball_second_diff_le (F := F) (R := 4) (M := b) (by norm_num)
      (fun p hp ↦ (zoneUniform hq hm hk ht p hp).1)
      (fun p hp ↦ (zoneUniform hq hm hk ht p hp).2)
      (hx.trans (by norm_num)) (hy.trans (by norm_num)) (hz.trans (by norm_num)) (hw.trans (by norm_num))
  have hres : ‖zoneMixed (F x) (F y) (F z) (F w)‖ ≤
      q ^ 2 * ω * (500000 * M * (M + κ) * (L * D + T)) := by
    refine hF.trans ((add_le_add (mul_le_mul (mul_le_mul_of_nonneg_left hstep
      (by positivity : 0 ≤ 8 * b / 4 ^ 2)) hfar (norm_nonneg _)
        (mul_nonneg (by positivity) ((le_max_of_le_left (norm_nonneg _)).trans hstep)))
      (mul_le_mul_of_nonneg_left hmix (by positivity))).trans_eq ?_)
    unfold b
    ring
  have he : zoneMixed (zoneLogBond q M κ t x) (zoneLogBond q M κ t y)
      (zoneLogBond q M κ t z) (zoneLogBond q M κ t w) =
      zoneFrozen q M t (zoneMixed x y z w) + zoneMixed (F x) (F y) (F z) (F w) := by
    simp only [F, zoneMixed, zoneResidual, zoneFrozen, Prod.fst_add, Prod.fst_sub,
      Prod.snd_add, Prod.snd_sub, smul_add, smul_sub]
    abel
  rw [he, mul_add]
  refine (norm_add_le _ _).trans (add_le_add ?_ hres)
  unfold zoneFrozen
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, norm_smul, norm_smul, Complex.norm_real, Complex.norm_real,
    Complex.norm_real, Real.norm_of_nonneg ht.1, Real.norm_of_nonneg (sub_nonneg.2 ht.2),
    Real.norm_of_nonneg (mul_nonneg hq.1 hm.1)]
  refine (add_le_add ((mul_le_of_le_one_left
    (mul_nonneg (mul_nonneg hq.1 hm.1) (norm_nonneg _)) (sub_le_self _ ht.1)).trans ho)
    (mul_le_mul_of_nonneg_left hi ht.1)).trans_eq ?_
  ring

open Blocks Transports LatticePaths LatticeKappa

/-- The two gauge identities on a single bond determine the small logarithm
of the interpolated configuration. All bond logarithms include the mesh. -/
theorem zoneBondIdentity {A B X Y J : Matrix (Fin N) (Fin N) ℂ}
    {U : (Matrix (Fin N) (Fin N) ℂ)ˣ} {s r : ℝ}
    (ha : ‖A‖ ≤ 1 / 4096) (hb : ‖B‖ ≤ 1 / 4096) (hx : ‖X‖ ≤ 1 / 4096)
    (hy : ‖Ad U Y‖ ≤ 1 / 4096) (hj : ‖J‖ ≤ 1 / 2)
    (hs : s ∈ Set.Icc (0 : ℝ) 1) (hr : r ∈ Set.Icc (0 : ℝ) 1)
    (he : expU (Complex.I • B) * U =
      expU (Complex.I • X) * (expU (Complex.I • A) * U) * (expU (Complex.I • Y))⁻¹)
    (hg : expU (Complex.I • J) * U =
      expU (Complex.I • (s : ℂ) • X) * (expU (Complex.I • A) * U) *
        (expU (Complex.I • (r : ℂ) • Y))⁻¹) :
    J = zoneFormula A B X (s : ℂ) ((r : ℂ) - (s : ℂ)) := by
  have unique {P Q : Matrix (Fin N) (Fin N) ℂ} (hp : ‖P‖ ≤ 1 / 2) (hq : ‖Q‖ ≤ 1 / 2)
      (h : expU (Complex.I • P) = expU (Complex.I • Q)) : P = Q :=
    eq_of_expU_I_smul_eq (a := 1) (by norm_num) (by simpa using hp) (by simpa using hq)
      (by simpa using h)
  have sm {r : ℝ} (h : r ∈ Set.Icc (0 : ℝ) 1) (Z : Matrix (Fin N) (Fin N) ℂ) :
      ‖(r : ℂ) • Z‖ ≤ ‖Z‖ := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg h.1]
    exact mul_le_of_le_one_left (norm_nonneg _) h.2
  have hsx : ‖(s : ℂ) • X‖ ≤ 1 / 4096 := (sm hs X).trans hx
  have hry : ‖(r : ℂ) • Ad U Y‖ ≤ 1 / 4096 := (sm hr _).trans hy
  have hxa : ‖psi X A‖ ≤ 1 / 1024 :=
    (norm_psi_le_mul (by linarith only [hx, ha])).trans (by linarith only [hx, ha])
  have hsa : ‖psi ((s : ℂ) • X) A‖ ≤ 1 / 1024 :=
    (norm_psi_le_mul (by linarith only [hsx, ha])).trans (by linarith only [hsx, ha])
  have hn : ‖-B‖ ≤ 1 / 4096 := by rwa [norm_neg]
  have hP : Ad U Y = psi (-B) (psi X A) := by
    refine unique (hy.trans (by norm_num)) ((norm_psi_le_mul
      (by linarith only [hn, hxa])).trans (by linarith only [hn, hxa])) ?_
    rw [← expU_mul_expU (by linarith only [hn, hxa, Real.log_two_gt_d9]),
      ← expU_mul_expU (by linarith only [hx, ha, Real.log_two_gt_d9]),
      smul_neg, ← expU_inv, ← Ad_smul, ← expU_conj]
    have eq : expU (Complex.I • X) * expU (Complex.I • A) =
        expU (Complex.I • B) * U * expU (Complex.I • Y) * U⁻¹ := by rw [he]; group
    rw [eq]
    group
  rw [zoneFormula, add_sub_cancel, ← hP]
  have hnr : ‖-((r : ℂ) • Ad U Y)‖ ≤ 1 / 4096 := by rwa [norm_neg]
  refine unique hj ((norm_psi_le_mul (by linarith only [hsa, hnr])).trans
    (by linarith only [hsa, hnr])) ?_
  rw [← expU_mul_expU (by linarith only [hsa, hnr, Real.log_two_gt_d9]),
    ← expU_mul_expU (by linarith only [hsx, ha, Real.log_two_gt_d9]), smul_neg, ← expU_inv,
    ← Ad_smul, ← Ad_smul, ← expU_conj]
  refine mul_right_cancel (b := U) ?_
  rw [hg]
  group

variable {S : Scales} {G : GaugeGroup N} {U : Config N S.size}
  {x z : Site S.size} {γ : List (Bond S.size)} {μ ν : Fin 4} {ω T : ℝ}

/-- Transported increment of the undivided forward difference. -/
def zoneMixedAt {n : ℕ} (W : Config N n) (γ : List (Bond n)) (μ : Fin 4)
    (x z : Site n) (F : Form0 N n) :=
  Ad (W.hol γ) (Ad (W μ z) (F (z + unit _ μ)) - F z) -
    (Ad (W μ x) (F (x + unit _ μ)) - F x)


private structure ZoneControl {E : Type} [NormedAddCommGroup E] (q ω T r : ℝ)
    (a b c d : E) : Prop where
  first : ‖a‖ ≤ r
  second : ‖b‖ ≤ r
  third : ‖c‖ ≤ r
  fourth : ‖d‖ ≤ r
  left : ‖b - a‖ ≤ q * r
  right : ‖d - c‖ ≤ q * r
  far : ‖d - b‖ ≤ ω * 3 * r
  mixed : ‖zoneMixed a b c d‖ ≤ q * ω * T * r

private theorem zoneControlOf {E : Type} [NormedAddCommGroup E] {a b c d : E} {r : ℝ}
    (hd : q ≤ ω) (ha : ‖a‖ ≤ r) (hb : ‖b‖ ≤ r) (hc : ‖c‖ ≤ r) (hd' : ‖d‖ ≤ r)
    (hl : ‖b - a‖ ≤ q * r) (hr : ‖d - c‖ ≤ q * r) (hf : ‖c - a‖ ≤ ω * r)
    (hm : ‖zoneMixed a b c d‖ ≤ q * ω * T * r) : ZoneControl q ω T r a b c d := by
  refine ⟨ha,hb,hc,hd',hl,hr,?_,hm⟩
  rw [show d - b = d - c + (c - a) - (b - a) by abel]
  refine (norm_sub_le _ _).trans ((add_le_add ((norm_add_le _ _).trans
    (add_le_add hr hf)) hl).trans ?_)
  linarith only [mul_le_mul_of_nonneg_right hd ((norm_nonneg _).trans ha)]

private theorem ZoneControl.pair {E F : Type} [NormedAddCommGroup E] [NormedAddCommGroup F]
    {a b c d : E} {a' b' c' d' : F}
    (h : ZoneControl q ω T 1 a b c d) (h' : ZoneControl q ω T 1 a' b' c' d') :
    ZoneControl q ω T 1 (a,a') (b,b') (c,c') (d,d') := by
  constructor <;> rw [Prod.norm_def]
  · exact max_le h.first h'.first
  · exact max_le h.second h'.second
  · exact max_le h.third h'.third
  · exact max_le h.fourth h'.fourth
  · exact max_le h.left h'.left
  · exact max_le h.right h'.right
  · exact max_le h.far h'.far
  · exact max_le h.mixed h'.mixed

private theorem ZoneControl.normalise {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {a b c d : E} {r : ℝ} (h : ZoneControl q ω T r a b c d) (hr : 0 < r) :
    ZoneControl q ω T 1 ((r : ℂ)⁻¹ • a) ((r : ℂ)⁻¹ • b) ((r : ℂ)⁻¹ • c) ((r : ℂ)⁻¹ • d) := by
  have key {v : E} {k : ℝ} (hv : ‖v‖ ≤ k * r) : ‖(r : ℂ)⁻¹ • v‖ ≤ k * 1 := by
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hr.le, mul_one,
      inv_mul_le_iff₀ hr, mul_comm]
    exact hv
  have val {v : E} (hv : ‖v‖ ≤ r) : ‖(r : ℂ)⁻¹ • v‖ ≤ 1 := by
    simpa only [one_mul, mul_one] using key (v := v) (k := 1) (by rwa [one_mul])
  refine ⟨val h.first, val h.second, val h.third, val h.fourth, ?_, ?_, ?_, ?_⟩
  · rw [← smul_sub]; exact key h.left
  · rw [← smul_sub]; exact key h.right
  · rw [← smul_sub]; exact key h.far
  · rw [zoneMixed, ← smul_sub, ← smul_sub, ← smul_add]; exact key h.mixed


private theorem zoneFormControl (hU : IsGField G U) (hγ : IsShortest x z γ)
    (hd : q ≤ ω) (hd' : d1 x z * q ≤ ω)
    {F : Form0 N S.size} {r : ℝ} (hr : 0 ≤ r)
    (hf : ∀ p, d1 x p ≤ d1 x z → ‖F p‖ ≤ r ∧ ‖F (p + unit _ μ)‖ ≤ r ∧
      ∀ i, ‖Ad (U i p) (F (p + unit _ i)) - F p‖ ≤ q * r)
    (hm : ‖zoneMixedAt U γ μ x z F‖ ≤ q * ω * T * r) :
    ZoneControl q ω T r (F x) (Ad (U μ x) (F (x + unit _ μ))) (Ad (U.hol γ) (F z))
      (Ad (U.hol γ) (Ad (U μ z) (F (z + unit _ μ)))) := by
  have hx : d1 x x ≤ d1 x z := by rw [d1_self]; exact Nat.zero_le _
  have hw : U.hol γ ∈ G.carrier := hU.hol_mem γ
  refine zoneControlOf hd (hf x hx).1 ?_ ?_ ?_ ((hf x hx).2.2 μ) ?_ ?_ ?_
  · rw [G.opNorm_Ad (hU _ _)]; exact (hf x hx).2.1
  · rw [G.opNorm_Ad hw]; exact (hf z le_rfl).1
  · rw [G.opNorm_Ad hw, G.opNorm_Ad (hU _ _)]; exact (hf z le_rfl).2.1
  · rw [← Ad_sub, G.opNorm_Ad hw]; exact (hf z le_rfl).2.2 μ
  · exact (norm_transport_sub_le (f := F) (δ := q * r) hU hγ
      (fun p hp ↦ (hf p hp).2.2)).trans (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hd' hr)
  · rw [zoneMixedAt, Ad_sub] at hm
    rw [zoneMixed, show ∀ a b c d : Matrix (Fin N) (Fin N) ℂ, a - b - c + d = (a - c) - (b - d) from fun _ _ _ _ ↦ by abel]
    exact hm

private theorem zoneCutControl {h : ℕ} (hq : q = 1 / (S.L : ℝ) ^ h)
    (hd : q ≤ ω) (hd' : d1 x z * q ≤ ω) (hw : ω ≤ 1) (hk : 0 < κ)
    (hT : 1 ≤ T) {χ : Site S.size → ℝ} (hχ : IsUnitCutoff S h (κ / 2) χ)
    (h₃ : let d := fun p ↦ χ (p + unit _ ν) - χ p
      |(d (z + unit _ μ) - d z) - (d (x + unit _ μ) - d x)| ≤ q ^ 2 * ω * κ) :
    let s := fun p ↦ ((χ p - χ x : ℝ) : ℂ)
    let d := fun p ↦ ((χ (p + unit _ ν) - χ p : ℝ) : ℂ)
    ZoneControl q ω T κ (s x) (s (x + unit _ μ)) (s z) (s (z + unit _ μ)) ∧
    ZoneControl q ω T (q * κ) (d x) (d (x + unit _ μ)) (d z) (d (z + unit _ μ)) := by
  intro s d
  have hL : 0 < (S.L : ℝ) ^ h := pow_pos (by exact_mod_cast S.L_pos) _
  have hq₀ : 0 < q := hq.symm ▸ div_pos one_pos hL
  have hω : 0 < ω := hq₀.trans_le hd
  have diff (y i) : |χ (y + unit _ i) - χ y| ≤ q * (κ / 2) := by
    rw [hq, one_div, ← div_eq_inv_mul, le_div_iff₀' hL]
    exact hχ.diff_le y i
  have step (y) : ‖s (y + unit _ μ) - s y‖ ≤ q * (κ / 2) := by
    simp only [s, ← Complex.ofReal_sub, sub_sub_sub_cancel_right, Complex.norm_real, Real.norm_eq_abs]
    exact diff y μ
  have far (i) : |(χ (z + unit _ i) - χ z) - (χ (x + unit _ i) - χ x)| ≤
      ω * (q * κ) / 2 := by
    rw [abs_sub_comm]
    refine (hχ.abs_diff_sub_diff_le x z i).trans ?_
    calc
      _ = (d1 x z * q) * (q * κ) / 2 := by rw [hq]; ring
      _ ≤ _ := by gcongr
  have sx : s x = 0 := by simp [s]
  have sz : ‖s z‖ ≤ ω * (κ / 2) := by
    rw [show s z = ((χ z - χ x : ℝ) : ℂ) from rfl, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm]
    refine (hχ.abs_sub_le x z).trans ?_
    exact (le_of_eq (show κ / 2 * ((d1 x z : ℝ) / (S.L : ℝ) ^ h) =
      (d1 x z * q) * (κ / 2) by rw [hq]; ring)).trans (mul_le_mul_of_nonneg_right hd' (by positivity))
  have dval (y) : ‖d y‖ ≤ q * κ := (Complex.norm_real _).trans_le
    ((diff y ν).trans (by linarith only [mul_nonneg hq₀.le hk.le]))
  have dstep (y) : ‖d (y + unit _ μ) - d y‖ ≤ q * (q * κ) := by
    simp only [d, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    have h2 : ((S.L : ℝ) ^ h) ^ 2 > 0 := pow_pos hL _
    refine ((le_div_iff₀' h2).2 (hχ.second_diff_le y μ ν)).trans ?_
    rw [hq]
    field_simp
    linarith only [hk]
  have hstep (y) : ‖s (y + unit _ μ) - s y‖ ≤ q * κ :=
    (step y).trans (mul_le_mul_of_nonneg_left (half_le_self hk.le) hq₀.le)
  have hqk : q * (κ / 2) ≤ κ / 2 := mul_le_of_le_one_left (by positivity) (hd.trans hw)
  have hwk : ω * (κ / 2) ≤ κ / 2 := mul_le_of_le_one_left (by positivity) hw
  constructor
  · refine zoneControlOf hd ?_ ?_ ?_ ?_ (hstep x) (hstep z) ?_ ?_
    · rw [sx, norm_zero]; exact hk.le
    · simpa only [sx, sub_zero] using (step x).trans (hqk.trans (half_le_self hk.le))
    · exact sz.trans (hwk.trans (half_le_self hk.le))
    · linarith only [norm_le_insert' (s (z + unit _ μ)) (s z), step z, sz, hqk, hwk]
    · rw [sx, sub_zero]
      exact sz.trans (mul_le_mul_of_nonneg_left (half_le_self hk.le) hω.le)
    · rw [zoneMixed, show ∀ a b c d : ℂ, a - b - c + d = (a - c) - (b - d) from
        fun _ _ _ _ ↦ by abel]
      simp only [s, ← Complex.ofReal_sub, sub_sub_sub_cancel_right, Complex.norm_real, Real.norm_eq_abs]
      exact (far μ).trans (by linarith only [le_mul_of_one_le_right (mul_nonneg (mul_nonneg hq₀.le hω.le) hk.le) hT, mul_nonneg (mul_nonneg hq₀.le hω.le) hk.le])
  · refine zoneControlOf hd (dval _) (dval _) (dval _) (dval _) (dstep x) (dstep z) ?_ ?_
    · simp only [d, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      exact (far ν).trans (half_le_self (by positivity))
    · rw [zoneMixed, show ∀ a b c d : ℂ, a - b - c + d = (a - c) - (b - d) from
        fun _ _ _ _ ↦ by abel]
      simp only [d, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      dsimp only at h₃
      exact h₃.trans (by linarith only [le_mul_of_one_le_right (show 0 ≤ q ^ 2 * ω * κ by positivity) hT])


private def zoneReadJet {n : ℕ} (q M κ t : ℝ) (A B l : Form0 N n)
    (χ : Site n → ℝ) (ν : Fin 4) (p : Site n)
    (f : Matrix (Fin N) (Fin N) ℂ → Matrix (Fin N) (Fin N) ℂ) : ZoneJet N :=
  ((((↑(q * M) : ℂ)⁻¹ • f (A p)), (↑(q * M) : ℂ)⁻¹ • f (B p), (M : ℂ)⁻¹ • f (l p)),
    (κ : ℂ)⁻¹ • ((χ p - t : ℝ) : ℂ),
    (↑(q * κ) : ℂ)⁻¹ • ((χ (p + unit _ ν) - χ p : ℝ) : ℂ))

private theorem zoneTransported {n : ℕ} (hq : 0 < q) (hm : 0 < M) (hk : 0 < κ)
    {A B J l : Form0 N n} {χ : Site n → ℝ} {p : Site n}
    {W : (Matrix (Fin N) (Fin N) ℂ)ˣ}
    (he : J p = zoneFormula (A p) (B p) (l p) (χ p : ℂ)
      ((χ (p + unit _ ν) : ℂ) - (χ p : ℂ))) :
    zoneLogBond q M κ t (zoneReadJet q M κ t A B l χ ν p (Ad W)) = Ad W (J p) := by
  have hqm : (↑(q * M) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (mul_pos hq hm).ne'
  have hqk : (↑(q * κ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (mul_pos hq hk).ne'
  rw [he]
  simp only [zoneLogBond, zoneReadJet, smul_inv_smul₀ hqm,
    smul_inv_smul₀ (Complex.ofReal_ne_zero.2 hm.ne'), smul_eq_mul,
    mul_inv_cancel_left₀ (Complex.ofReal_ne_zero.2 hk.ne'), mul_inv_cancel_left₀ hqk,
    Complex.ofReal_sub, add_sub_cancel, zoneFormula, Ad_psi, Ad_smul, Ad_neg]

private theorem zoneMixedNorm {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (hq : 0 < q) (hm : 0 < M) (a b c d : E) :
    q * M * ‖zoneMixed ((↑(q * M) : ℂ)⁻¹ • a) ((↑(q * M) : ℂ)⁻¹ • b)
      ((↑(q * M) : ℂ)⁻¹ • c) ((↑(q * M) : ℂ)⁻¹ • d)‖ = ‖d - c - (b - a)‖ := by
  rw [zoneMixed, ← smul_sub, ← smul_sub, ← smul_add, norm_smul, norm_inv, Complex.norm_real,
    Real.norm_of_nonneg (mul_pos hq hm).le, mul_inv_cancel_left₀ (mul_pos hq hm).ne',
    show d - b - c + a = d - c - (b - a) by abel]

/-- Hölder increment at a transition plaquette in a common real frame.
Use the mesh times the two first forms for `A,B`, and the mesh times the
glued first form for `J`. The last cut-off bound follows by summing third
differences. The hypotheses on `l` are the two differences of the
transition logarithm from `prop:third-pair`. -/
theorem zoneHolderSite (hU : IsGField G U) (hγ : IsShortest x z γ)
    {h : ℕ} (hq : q = 1 / (S.L : ℝ) ^ h)
    (hd : q ≤ ω) (hd' : d1 x z * q ≤ ω) (hw : ω ≤ 1)
    (hm : 0 < M) (hm' : M ≤ 1 / 4096) (hk : 0 < κ) (hk' : κ ≤ 1)
    (hT : 1 ≤ T) {u v : ℝ} (hu : u ≤ M * T) (hv : v ≤ M * T)
    {A B J l : Form0 N S.size} {χ : Site S.size → ℝ}
    (hχ : IsUnitCutoff S h (κ / 2) χ)
    (h₃ : let d := fun p ↦ χ (p + unit _ ν) - χ p
      |(d (z + unit _ μ) - d z) - (d (x + unit _ μ) - d x)| ≤ q ^ 2 * ω * κ)
    (hforms : ∀ p, d1 x p ≤ d1 x z → ∀ F ∈ ({A, B} : Set (Form0 N S.size)),
      ‖F p‖ ≤ q * M ∧ ‖F (p + unit _ μ)‖ ≤ q * M ∧
      ∀ i, ‖Ad (U i p) (F (p + unit _ i)) - F p‖ ≤ q * (q * M))
    (hl : ∀ p, d1 x p ≤ d1 x z →
      ‖l p‖ ≤ M ∧ ‖l (p + unit _ μ)‖ ≤ M ∧
      (∀ i, ‖Ad (U i p) (l (p + unit _ i)) - l p‖ ≤ q * M) ∧
      ∀ i, ‖Ad (U i p) (Ad (U μ (p + unit _ i)) (l (p + unit _ i + unit _ μ)) -
        l (p + unit _ i)) - (Ad (U μ p) (l (p + unit _ μ)) - l p)‖ ≤ q ^ 2 * M)
    (he : ∀ p, p = x ∨ p = x + unit _ μ ∨ p = z ∨ p = z + unit _ μ →
      ‖l (p + unit _ ν)‖ ≤ M ∧ ‖J p‖ ≤ 1 / 2 ∧
      expU (Complex.I • B p) * U ν p = expU (Complex.I • l p) *
        (expU (Complex.I • A p) * U ν p) * (expU (Complex.I • l (p + unit _ ν)))⁻¹ ∧
      expU (Complex.I • J p) * U ν p = expU (Complex.I • (χ p : ℂ) • l p) *
        (expU (Complex.I • A p) * U ν p) *
        (expU (Complex.I • (χ (p + unit _ ν) : ℂ) • l (p + unit _ ν)))⁻¹)
    (ho : ‖zoneMixedAt U γ μ x z A‖ ≤ q ^ 2 * ω * u)
    (hi : ‖zoneMixedAt U γ μ x z B‖ ≤ q ^ 2 * ω * v) :
    ‖zoneMixedAt U γ μ x z J‖ ≤
      q ^ 2 * ω * (u + χ x * v + 500000 * M * (M + κ) * (3 + T)) := by
  have hq₀ : 0 < q := hq.symm ▸ one_div_pos.2 (pow_pos (by exact_mod_cast S.L_pos) _)
  have hω : 0 < ω := hq₀.trans_le hd
  have hqm : 0 < q * M := mul_pos hq₀ hm
  have hqm' : q * M ≤ 1 / 4096 := (mul_le_of_le_one_left hm.le (hd.trans hw)).trans hm'
  have hmF {F : Form0 N S.size} {a : ℝ} (hf : F ∈ ({A,B} : Set (Form0 N S.size)))
      (ha : a ≤ M * T) (hf' : ‖zoneMixedAt U γ μ x z F‖ ≤ q ^ 2 * ω * a) :
      ZoneControl q ω T (q * M) (F x) (Ad (U μ x) (F (x + unit _ μ))) (Ad (U.hol γ) (F z))
        (Ad (U.hol γ) (Ad (U μ z) (F (z + unit _ μ)))) :=
    zoneFormControl hU hγ hd hd' hqm.le (fun p hp ↦ hforms p hp F hf)
      (hf'.trans ((mul_le_mul_of_nonneg_left ha (by positivity)).trans_eq (by ring)))
  have hl' : ZoneControl q ω T M (l x) (Ad (U μ x) (l (x + unit _ μ))) (Ad (U.hol γ) (l z))
      (Ad (U.hol γ) (Ad (U μ z) (l (z + unit _ μ)))) := by
    refine zoneFormControl hU hγ hd hd' hm.le
      (fun p hp ↦ ⟨(hl p hp).1, (hl p hp).2.1, (hl p hp).2.2.1⟩) ?_
    refine (norm_transport_sub_le hU hγ (f := fun p ↦ Ad (U μ p) (l (p + unit _ μ)) - l p)
      (δ := q ^ 2 * M) (fun p hp ↦ (hl p hp).2.2.2)).trans ?_
    calc
      _ = q * (d1 x z * q) * M := by ring
      _ ≤ q * ω * M := by gcongr
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by positivity) hT) hm.le
  let P := zoneReadJet q M κ (χ x) A B l χ ν
  let a := P x id
  let b := P (x + unit _ μ) (Ad (U μ x))
  let c := P z (Ad (U.hol γ))
  let d := P (z + unit _ μ) (Ad (U.hol γ) ∘ Ad (U μ z))
  have ctl : ZoneControl q ω T 1 a b c d := by
    apply And.elim _ (zoneCutControl (μ := μ) (ν := ν) hq hd hd' hw hk hT hχ h₃)
    intro hs hδ
    exact (((hmF (F := A) (by simp) hu ho).normalise hqm).pair
      (((hmF (F := B) (by simp) hv hi).normalise hqm).pair (hl'.normalise hm))).pair
      ((hs.normalise hk).pair (hδ.normalise (mul_pos hq₀ hk)))
  have ho' : q * M * ‖(zoneMixed a b c d).1.1‖ ≤ q ^ 2 * ω * u := by
    rw [zoneMixedAt, Ad_sub] at ho
    exact (zoneMixedNorm hq₀ hm (A x) (Ad (U μ x) (A (x + unit _ μ))) (Ad (U.hol γ) (A z))
      (Ad (U.hol γ) (Ad (U μ z) (A (z + unit _ μ))))).trans_le ho
  have hi' : q * M * ‖(zoneMixed a b c d).1.2.1‖ ≤ q ^ 2 * ω * v := by
    rw [zoneMixedAt, Ad_sub] at hi
    exact (zoneMixedNorm hq₀ hm (B x) (Ad (U μ x) (B (x + unit _ μ))) (Ad (U.hol γ) (B z))
      (Ad (U.hol γ) (Ad (U μ z) (B (z + unit _ μ))))).trans_le hi
  have bound (p) (hp : p = x ∨ p = x + unit _ μ ∨ p = z ∨ p = z + unit _ μ)
      (W : (Matrix (Fin N) (Fin N) ℂ)ˣ) :
      zoneLogBond q M κ (χ x) (P p (Ad W)) = Ad W (J p) := by
    have hx : d1 x x ≤ d1 x z := by rw [d1_self]; exact Nat.zero_le _
    have form (F) (hf : F ∈ ({A,B} : Set (Form0 N S.size))) : ‖F p‖ ≤ 1 / 4096 := by
      refine le_trans ?_ hqm'
      rcases hp with rfl | rfl | rfl | rfl
      · exact (hforms _ hx F hf).1
      · exact (hforms _ hx F hf).2.1
      · exact (hforms _ le_rfl F hf).1
      · exact (hforms _ le_rfl F hf).2.1
    have log : ‖l p‖ ≤ 1 / 4096 := by
      refine le_trans ?_ hm'
      rcases hp with rfl | rfl | rfl | rfl
      · exact (hl _ hx).1
      · exact (hl _ hx).2.1
      · exact (hl _ le_rfl).1
      · exact (hl _ le_rfl).2.1
    exact zoneTransported (ν := ν) (W := W) hq₀ hm hk
      (zoneBondIdentity (U := U ν p) (form A (by simp)) (form B (by simp)) log
        (by rw [G.opNorm_Ad (hU ν p)]; exact (he p hp).1.trans hm') (he p hp).2.1
        (hχ.mem_Icc p) (hχ.mem_Icc _) (he p hp).2.2.1 (he p hp).2.2.2)
  have eq : zoneMixedAt U γ μ x z J =
      zoneMixed (zoneLogBond q M κ (χ x) a) (zoneLogBond q M κ (χ x) b)
        (zoneLogBond q M κ (χ x) c) (zoneLogBond q M κ (χ x) d) := by
    have ha : zoneLogBond q M κ (χ x) a = J x := by
      simpa only [show Ad (1 : (Matrix (Fin N) (Fin N) ℂ)ˣ) = id from funext Ad_one, id_eq]
        using bound x (Or.inl rfl) 1
    have heq : Ad (U.hol γ) ∘ Ad (U μ z) = Ad (U.hol γ * U μ z) :=
      funext fun Z ↦ (Ad_mul _ _ Z).symm
    unfold zoneMixed b c d
    rw [ha, bound _ (Or.inr (Or.inl rfl)),
      bound _ (Or.inr (Or.inr (Or.inl rfl))),
      heq, bound _ (Or.inr (Or.inr (Or.inr rfl))),
      Ad_mul, zoneMixedAt, Ad_sub]
    abel
  rw [eq]
  rw [show (3 : ℝ) + T = 1 * 3 + T by ring]
  exact zoneHolderIncrement (L := 1) (D := 3) (T := T) (ω := ω) (κ := κ)
    ⟨hq₀.le,hd.trans hw⟩ ⟨hm.le,hm'⟩ ⟨hk.le,hk'⟩ (hχ.mem_Icc x)
    ctl.first ctl.second ctl.third ctl.fourth (max_le ctl.left ctl.right)
    (by simpa only [mul_one] using ctl.far) (by simpa only [mul_one] using ctl.mixed) ho' hi'

/-- Conversion between the four transported bond logarithms of
`zoneHolderSite` and the covariant gradient in the unit of the layer. -/
theorem zoneMixedGradient (S : Scales) (U : Config N S.size) (A : Form1 N S.size)
    (h : ℕ) (μ ν : Fin 4) (x z : Site S.size) (γ : List (Bond S.size)) :
    ‖zoneMixedAt U γ μ x z (fun p ↦ (S.spacing 0 : ℂ) • A ν p)‖ =
      (1 / (S.L : ℝ) ^ h) ^ 2 *
        (S.spacing h ^ 2 * ‖Ad (U.hol γ) (gradU (S.spacing 0 : ℂ) U A (μ,ν) z) -
          gradU (S.spacing 0 : ℂ) U A (μ,ν) x‖) := by
  have hL : 0 < (S.L : ℝ) ^ h := pow_pos (by exact_mod_cast S.L_pos) _
  rw [zoneMixedAt, Ad_smul, Ad_smul, ← smul_sub, ← smul_sub,
    ← spacing_smul_gradU (S := S) (U := U) (c := A) (x := z) μ ν,
    ← spacing_smul_gradU (S := S) (U := U) (c := A) (x := x) μ ν,
    Ad_smul, Ad_smul, ← smul_sub, ← smul_sub, norm_smul, norm_smul,
    Complex.norm_real, Real.norm_of_nonneg (S.spacing_pos 0).le, S.spacing_eq_pow_mul h]
  field_simp

/-- The transition estimate of `prop:third-pair` in layer units. The
outer and inner chart bounds are `u` and `v`. On a shortest path use
`ω = (d₁(x,z)/L^h)^α`. The variation of the second cut-off difference
is supplied by the third difference of the smoothed cut-off. -/
theorem zoneHolderGradient (hU : IsGField G U) (hγ : IsShortest x z γ)
    {h : ℕ} (hq : q = 1 / (S.L : ℝ) ^ h)
    (hd : q ≤ ω) (hd' : d1 x z * q ≤ ω) (hw : ω ≤ 1)
    (hm : 0 < M) (hm' : M ≤ 1 / 4096) (hk : 0 < κ) (hk' : κ ≤ 1)
    (hT : 1 ≤ T) {u v : ℝ} (hu : u ≤ M * T) (hv : v ≤ M * T)
    {A B J : Form1 N S.size} {l : Form0 N S.size} {χ : Site S.size → ℝ}
    {X : Finset (Site S.size)}
    (hχ : IsUnitCutoff S h (κ / 2) χ)
    (h₃ : let d := fun p ↦ χ (p + unit _ ν) - χ p
      |(d (z + unit _ μ) - d z) - (d (x + unit _ μ) - d x)| ≤ q ^ 2 * ω * κ)
    (hX : ∀ p, d1 x p ≤ d1 x z → ∀ i j, plaqCorners p i j ⊆ X)
    (hl : HasTwistBoundsOn (S.spacing 0) (S.spacing h) U X X M M l)
    (hforms : ∀ p, d1 x p ≤ d1 x z →
      unitNorm U A (S.spacing h) p ≤ M ∧ unitNorm U B (S.spacing h) p ≤ M)
    (hJ : ∀ b ∈ bondsIn X, S.spacing 0 * ‖J b.1 b.2‖ ≤ 1 / 2)
    (he : EqOnBondsIn X (expMul (S.spacing 0 : ℂ) B U)
      ((expMul (S.spacing 0 : ℂ) A U).gauge fun p ↦ expU (Complex.I • l p)))
    (hg : EqOnBondsIn X (expMul (S.spacing 0 : ℂ) J U)
      ((expMul (S.spacing 0 : ℂ) A U).gauge fun p ↦ expU (Complex.I • (χ p : ℂ) • l p)))
    (ho : S.spacing h ^ 2 * ‖Ad (U.hol γ) (gradU (S.spacing 0 : ℂ) U A (μ,ν) z) -
      gradU (S.spacing 0 : ℂ) U A (μ,ν) x‖ ≤ ω * u)
    (hi : S.spacing h ^ 2 * ‖Ad (U.hol γ) (gradU (S.spacing 0 : ℂ) U B (μ,ν) z) -
      gradU (S.spacing 0 : ℂ) U B (μ,ν) x‖ ≤ ω * v) :
    S.spacing h ^ 2 * ‖Ad (U.hol γ) (gradU (S.spacing 0 : ℂ) U J (μ,ν) z) -
      gradU (S.spacing 0 : ℂ) U J (μ,ν) x‖ ≤
      ω * (u + χ x * v + 500000 * M * (M + κ) * (3 + T)) := by
  let F := fun C : Form1 N S.size ↦ fun p ↦ (S.spacing 0 : ℂ) • C ν p
  have hL : 0 < (S.L : ℝ) ^ h := pow_pos (by exact_mod_cast S.L_pos) _
  have hq₀ : 0 < q := hq.symm ▸ div_pos one_pos hL
  have h₀ : 0 < S.spacing 0 := S.spacing_pos 0
  have ha : 0 < S.spacing h := S.spacing_pos h
  have hs : S.spacing 0 = q * S.spacing h := by
    rw [hq, S.spacing_eq_pow_mul h]
    field_simp
  have hn (Z : Matrix (Fin N) (Fin N) ℂ) : ‖(S.spacing 0 : ℂ) • Z‖ = S.spacing 0 * ‖Z‖ := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg h₀.le]
  have val {Z : Matrix (Fin N) (Fin N) ℂ} (hz : S.spacing h * ‖Z‖ ≤ M) :
      S.spacing 0 * ‖Z‖ ≤ q * M := by
    rw [hs, mul_assoc]
    exact mul_le_mul_of_nonneg_left hz hq₀.le
  have grad {Z : Matrix (Fin N) (Fin N) ℂ} (hz : S.spacing h ^ 2 * ‖Z‖ ≤ M) :
      S.spacing 0 * (S.spacing 0 * ‖Z‖) ≤ q ^ 2 * M := by
    rw [← mul_assoc, ← sq, hs, mul_pow, mul_assoc]
    exact mul_le_mul_of_nonneg_left hz (sq_nonneg _)
  have dif (f : Form0 N S.size) (p i) :
      Ad (U i p) (f (p + unit _ i)) - f p = (S.spacing 0 : ℂ) • Dfw (S.spacing 0 : ℂ) U i f p := by
    rw [Dfw, smul_inv_smul₀ (Complex.ofReal_ne_zero.2 h₀.ne')]
  have forms (p) (C : Form1 N S.size) (hc : unitNorm U C (S.spacing h) p ≤ M) :
      ‖F C p‖ ≤ q * M ∧ ‖F C (p + unit _ μ)‖ ≤ q * M ∧
      ∀ i, ‖Ad (U i p) (F C (p + unit _ i)) - F C p‖ ≤ q * (q * M) := by
    unfold F
    rw [hn, hn]
    refine ⟨val ((mul_norm_le_unitNorm ha.le ν).trans hc),
      val ((mul_norm_add_unit_le hU (S.spacing_monotone (Nat.zero_le h)) μ ν).trans hc), ?_⟩
    intro i
    rw [Ad_smul, ← smul_sub, dif (C ν) p i, hn, hn, ← mul_assoc q q M, ← sq]
    exact grad ((sq_mul_norm_gradU_le_unitNorm ha.le (i,ν)).trans hc)
  have hscale (C : Form1 N S.size) :
      ‖zoneMixedAt U γ μ x z (F C)‖ = q ^ 2 *
        (S.spacing h ^ 2 * ‖Ad (U.hol γ) (gradU (S.spacing 0 : ℂ) U C (μ,ν) z) -
          gradU (S.spacing 0 : ℂ) U C (μ,ν) x‖) := by
    rw [hq]
    exact zoneMixedGradient S U C h μ ν x z γ
  apply le_of_mul_le_mul_left _ (pow_pos hq₀ 2)
  rw [← hscale J, ← mul_assoc (q ^ 2) ω]
  refine zoneHolderSite (S := S) (x := x) (z := z) (U := U) (γ := γ)
    (u := u) (v := v) (q := q) (M := M) (κ := κ) (χ := χ) (ω := ω) (T := T) (h := h)
    (ν := ν) (μ := μ) (A := F A) (B := F B) (J := F J) (l := l)
    hU hγ hq hd hd' hw hm hm' hk hk' hT hu hv hχ h₃ ?_ ?_ ?_ ?_ ?_
  · intro p hp C hC
    rcases hC with rfl | hC
    · exact forms p A (hforms p hp).1
    rw [Set.mem_singleton_iff.1 hC]
    exact forms p B (hforms p hp).2
  · intro p hp
    have hx : p ∈ X := (plaqCorners_subset_iff.1 (hX p hp μ ν)).1
    have hμ : p + unit _ μ ∈ X := (plaqCorners_subset_iff.1 (hX p hp μ ν)).2.1
    refine ⟨hl.norm_le p hx, hl.norm_le _ hμ, fun i ↦ ?_, fun i ↦ ?_⟩
    · rw [dif l p i, hn]
      exact val (hl.mul_norm_D0_le (i,p)
        (mem_bondsIn.2 ⟨hx,(plaqCorners_subset_iff.1 (hX p hp i ν)).2.1⟩) hx)
    · rw [dif l _ μ, dif l p μ, Ad_smul, ← smul_sub, dif (Dfw _ U μ l) p i, hn, hn]
      exact grad (hl.mul_norm_grad_le p hx i μ (hX p hp i μ))
  · intro p hp
    have hx : d1 x x ≤ d1 x z := by rw [d1_self]; exact Nat.zero_le _
    have side (y) (hy : d1 x y ≤ d1 x z) :
        (ν,y) ∈ bondsIn X ∧ (ν,y + unit _ μ) ∈ bondsIn X := by
      rcases plaqCorners_subset_iff.1 (hX y hy μ ν) with ⟨h₁,h₂,h₃,h₄⟩
      exact ⟨mem_bondsIn.2 ⟨h₁,h₃⟩, mem_bondsIn.2 ⟨h₂,h₄⟩⟩
    have hb : (ν,p) ∈ bondsIn X := by
      rcases hp with h | h | h | h <;> rw [h]
      · exact (side x hx).1
      · exact (side x hx).2
      · exact (side z le_rfl).1
      · exact (side z le_rfl).2
    refine ⟨hl.norm_le _ (mem_bondsIn.1 hb).2, (hn (J ν p)).trans_le (hJ (ν,p) hb), ?_, ?_⟩
    · simpa only [Config.gauge, expMul, mul_smul, F] using he (ν,p) hb
    · simpa only [Config.gauge, expMul, mul_smul, F] using hg (ν,p) hb
  · rw [hscale, mul_assoc (q ^ 2) ω]
    exact mul_le_mul_of_nonneg_left ho (sq_nonneg _)
  · rw [hscale, mul_assoc (q ^ 2) ω]
    exact mul_le_mul_of_nonneg_left hi (sq_nonneg _)

end CoreLean.WilsonLoop
