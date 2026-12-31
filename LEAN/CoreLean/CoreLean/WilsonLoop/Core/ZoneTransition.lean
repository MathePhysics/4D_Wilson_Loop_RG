module

public import CoreLean.WilsonLoop.Core.AverageOrderMoved
public import CoreLean.WilsonLoop.Core.CurrentMove
public import CoreLean.WilsonLoop.Core.GluedFamily
public import CoreLean.WilsonLoop.Core.ProductForm
public import CoreLean.WilsonLoop.Core.TransitionGauge
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Analytic.Units
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Normed.Ring.UnitsConj

/-!
# The transition between the two representations of the third configuration

Core `prop:third-pair`(ii), (iii), `eq:third-gauge-relation`. The outer configuration
has already been transformed by the fixed real factor of the second gauge. The gauge
used by the cut-off takes this representative to the inner one.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop.ZoneSetup

open Lattices Transports LatticePaths LatticeKappa Blocks AverageHolo

variable {C : CubeSystem} {he : C.eM ≤ C.mT} {R : ℕ} [NeZero R]
  {D : DomainSeq C.toScales C.eM he R} {N : ℕ} [NeZero N] {G : GaugeGroup N}
  {P : ZoneSetup D G} {B : Values N C.size}
  {h k w k₂ : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ}

/-- The two representations and the bounds on the factors of the gauges give the
pointwise inputs of `gluedFamily` on the transition zone of `prop:third-pair`(iii).
Here `W` is the outer configuration before the fixed real transformation. -/
theorem inputs_of_moves {W c₁ : Config N C.size} {m : ℝ}
    (ho : P.Holds P.O P.dO B.Wo B.Ao B.Fo) (hi : P.Holds P.I P.d B.Wi B.Ai B.Fi)
    (hoZ : P.Holds P.E P.dOZ B.Wo B.Ao B.Fo) (hiZ : P.Holds P.Z P.dZ B.Wi B.Ai B.Fi)
    (hU : IsGField G P.U)
    (hAo : EqOnBondsIn P.E B.Wo (expMul (C.spacing 0 : ℂ) B.Ao P.U))
    (hAi : EqOnBondsIn P.E B.Wi (expMul (C.spacing 0 : ℂ) B.Ai P.U))
    (hmo : ∀ x ∈ P.E, unitNorm P.U B.Ao (C.spacing P.h) x ≤ m)
    (hmi : ∀ x ∈ P.E, unitNorm P.U B.Ai (C.spacing P.h) x ≤ m)
    (hm : m ≤ 1 / 1024) (hc : 2 ^ 8 * m ≤ P.c)
    (ho' : EqOnBondsIn P.E c₁ (W.gauge w)) (hi' : EqOnBondsIn P.E c₁ (B.Wi.gauge k))
    (hh : EqOnBondsIn P.E B.Wo (W.gauge h))
    (hv : ∀ x ∈ P.E, B.v x = (k x)⁻¹ * w x * (h x)⁻¹)
    {a b d : Site C.size → ℝ}
    (hk : ∀ x ∈ P.E, k x ∈ G.complexified ∧ ‖(k x : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ a x)
    (hw : ∀ x ∈ P.E, ∃ p ∈ G.complexified,
      ‖(p : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ b x ∧ w x = p * k₂ x)
    (h₂ : ∀ x ∈ P.E, ∃ l ∈ G.lieC, ‖l‖ ≤ d x ∧ k₂ x = expU (Complex.I • l) * h x)
    (hs : ∀ x ∈ P.E, a x ≤ 1 / 2 ∧ d x ≤ 1 ∧
      (1 + 2 * a x) * (1 + b x) * (1 + 2 * d x) - 1 ≤ P.c₀ / 2)
    (h₀ : P.c₀ ≤ 1 / 1024) (hr : P.c₀ / 2 < P.r) : P.Inputs B := by
  have hg : EqOnBondsIn P.E B.Wi (B.Wo.gauge B.v) := by
    intro q hq
    obtain ⟨hx, hy⟩ := mem_bondsIn.1 hq
    have e := (hi' q hq).symm.trans (ho' q hq)
    simp only [Config.gauge] at e
    rw [Config.gauge, hh q hq, Config.gauge, hv _ hx, hv _ hy]
    calc
      _ = (k q.2)⁻¹ * (k q.2 * B.Wi q.1 q.2 * (k (q.2 + unit _ q.1))⁻¹) *
          k (q.2 + unit _ q.1) := by group
      _ = _ := by rw [e]; group
  have near (x) (hx : x ∈ P.E) :
      B.v x ∈ G.complexified ∧ ‖(B.v x : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ P.c₀ / 2 := by
    obtain ⟨p, hp, hpb, ep⟩ := hw x hx
    obtain ⟨l, hl, hld, el⟩ := h₂ x hx
    obtain ⟨ha, hd, hsize⟩ := hs x hx
    rw [hv x hx, ep, el, ← mul_assoc, ← mul_assoc, mul_inv_cancel_right]
    refine ⟨mul_mem (mul_mem (inv_mem (hk x hx).1) hp)
      (Subgroup.subset_closure ⟨_, hl, rfl⟩), ?_⟩
    simp only [Units.val_mul]
    exact (norm_mul_mul_sub_one_le (Units.norm_inv_sub_one_le_two_mul _ (hk x hx).2 ha) hpb
      ((norm_expU_I_smul_sub_one_le_two_mul (hld.trans hd)).trans
        (mul_le_mul_of_nonneg_left hld (by norm_num)))).trans hsize
  refine ⟨ho, hi, hoZ, hiZ, hg, fun x hx ↦ ⟨(near x hx).1, (near x hx).2.trans_lt hr⟩, ?_⟩
  have heq (x) (hx : x ∈ P.E) :
      expU (Complex.I • zoneLog P.E B.v x) = B.v x := by
    rw [zoneLog, ite_eq_left hx]
    exact expU_I_smul_logM (((near x hx).2.trans_lt hr).trans_le P.chart.1)
  have hlog (x) (hx : x ∈ P.E) : ‖zoneLog P.E B.v x‖ ≤ P.c₀ := by
    have hn := (near x hx).2
    have hn' := (hn.trans_lt hr).trans_le P.chart.1
    have hp := (norm_nonneg _).trans hn
    rw [zoneLog, ite_eq_left hx, norm_smul_logM]
    refine (norm_logM_le_div hn').trans ((div_le_iff₀ (sub_pos.2 hn')).2 ?_)
    exact hn.trans (by
      rw [div_eq_mul_one_div]
      exact mul_le_mul_of_nonneg_left (by linarith only [hn, h₀]) (by linarith only [hp]))
  have ha := (C.spacing_pos P.h).le
  refine (hasTwistBoundsOn_of_gauge_eq (C.spacing_pos 0)
    (C.spacing_monotone (Nat.zero_le _)) hU hm hAo hAi ?_ hlog h₀ ?_ ?_ ?_ ?_).mono_const le_rfl hc
  · intro q hq
    rw [hg q hq, Config.gauge, Config.gauge, heq _ (mem_bondsIn.1 hq).1,
      heq _ (mem_bondsIn.1 hq).2]
  · exact fun q hq ↦ (mul_norm_le_unitNorm ha q.1).trans (hmo _ (mem_bondsIn.1 hq).1)
  · exact fun q hq ↦ (mul_norm_le_unitNorm ha q.1).trans (hmi _ (mem_bondsIn.1 hq).1)
  · exact fun x μ ν hp ↦ (sq_mul_norm_gradU_le_unitNorm ha (μ, ν)).trans
      (hmo x (plaqCorners_subset_iff.1 hp).1)
  · exact fun x μ ν hp ↦ (sq_mul_norm_gradU_le_unitNorm ha (μ, ν)).trans
      (hmi x (plaqCorners_subset_iff.1 hp).1)

/-- The concrete transition of the third link. The inner move supplies the configuration,
the gauge bound and both first form bounds. The fixed outer transformation has already
been applied in `B.Wo`. Its bounds are read after the change of gauge field. -/
theorem inputs_of_currentMove {e R' : ℕ} {he' : e ≤ C.mT}
    {D' : DomainSeq C.toScales e he' R'} {T : Finset (Site C.size)} {W c₁ : Config N C.size} {m : ℝ}
    (ho : P.Holds P.O P.dO B.Wo B.Ao B.Fo) (hi : P.Holds P.I P.d B.Wi B.Ai B.Fi)
    (hoZ : P.Holds P.E P.dOZ B.Wo B.Ao B.Fo) (hiZ : P.Holds P.Z P.dZ B.Wi B.Ai B.Fi)
    (hE : P.E ⊆ P.O)
    (hT : ∀ x ∈ P.E, ∀ μ, (μ, x) ∈ bondsIn T)
    (hsc : ∀ x ∈ P.E, P.h ≤ D'.toDomSeq.sc x)
    (hWi : B.Wi = expMul (C.spacing 0 : ℂ) B.Ai P.U)
    (hmo : ∀ x ∈ P.E, unitNorm P.U B.Ao (C.spacing P.h) x ≤ m)
    (hm : m ≤ 1 / 1024) (hc : 2 ^ 8 * m ≤ P.c)
    (ho' : EqOnBondsIn P.E c₁ (W.gauge w))
    (hh : EqOnBondsIn P.E B.Wo (W.gauge h))
    (hv : ∀ x ∈ P.E, B.v x = (k x)⁻¹ * w x * (h x)⁻¹)
    {a b d : Site C.size → ℝ}
    (hi' : D'.IsCurrentMove P.lie T P.U a B.Ai k c₁)
    (hw : ∀ x ∈ P.E, ∃ p ∈ G.complexified,
      ‖(p : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ b x ∧ w x = p * k₂ x)
    (h₂ : ∀ x ∈ P.E, ∃ l ∈ G.lieC, ‖l‖ ≤ d x ∧ k₂ x = expU (Complex.I • l) * h x)
    (hs : ∀ x ∈ P.E, 2 * a x ≤ m ∧ d x ≤ 1 ∧
      (1 + 2 * a x) * (1 + b x) * (1 + 2 * d x) - 1 ≤ P.c₀ / 2)
    (h₀ : P.c₀ ≤ 1 / 1024) (hr : P.c₀ / 2 < P.r) : P.Inputs B := by
  have hsub : P.E ⊆ T := fun x hx ↦ (mem_bondsIn.1 (hT x hx 0)).1
  have hU : IsGField G P.U := fun μ x ↦ by
    have hu := ho.real_mem μ (x.cast D.size_eq_N0)
    rwa [Config.cast_apply_cast] at hu
  have hAo : EqOnBondsIn P.E B.Wo (expMul (C.spacing 0 : ℂ) B.Ao P.U) := by
    intro q hq
    have e := ho.rep q.1 _ ((cast_mem_bondsOf_fineSet_iff (D.ef_preimage_toTorus P.O)).2
      (bondsIn_mono hE hq))
    rwa [D.aC_toSeqDom, Config.cast_apply_cast, Config.cast_apply_cast, Form1.cast_apply_cast] at e
  have hmi (x) (hx : x ∈ P.E) : unitNorm P.U B.Ai (C.spacing P.h) x ≤ m := by
    have hp := hi'.bound_nonneg (hsub hx)
    have ha := (D'.spacingAt_pos x).le
    refine (unitNorm_mono_unit (C.spacing_pos P.h).le (C.spacing_monotone (hsc x hx))).trans
      ((unitNorm_le_add ha hp hp (fun μ ↦ ?_) (fun i ↦ hi'.gradient_le i.1 i.2 x
        (hT x hx i.1))).trans ((two_mul _).symm.trans_le (hs x hx).1))
    exact (mul_le_mul_of_nonneg_left (norm_le_pi_norm (fun μ ↦ B.Ai μ x) μ) ha).trans
      (hi'.mul_norm_form_le (hsub hx))
  have hiW : EqOnBondsIn P.E c₁ (B.Wi.gauge k) := by
    intro q hq
    rw [hi'.eq_gauge_moveC q (bondsIn_mono hsub hq), hWi, Config.gauge, Config.gauge,
      moveC, Pi.smul_apply, Pi.smul_apply, expMul, mul_smul]
  exact inputs_of_moves ho hi hoZ hiZ hU hAo (fun q _ ↦ by rw [hWi]) hmo hmi hm hc ho' hiW hh hv
    (a := a) (fun x hx ↦ ⟨hi'.gauge_mem_complexified x, hi'.norm_gauge_sub_one_le (hsub hx)⟩)
    hw h₂ (fun x hx ↦ ⟨by linarith only [hm, (hs x hx).1], (hs x hx).2⟩) h₀ hr

omit [NeZero N] in
/-- The holomorphic transition uses the original gauges, without choosing the
pointwise logarithms of their factors as functions of the parameter. -/
theorem analyticInputs_of_moves {V : ℂ → Values N C.size} {z : ℂ}
    {ki wo : ℂ → Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ}
    (hv : ∀ t, ∀ x ∈ P.E, (V t).v x = (ki t x)⁻¹ * wo t x * (h x)⁻¹)
    (hk : ∀ x ∈ P.E, AnalyticAt ℂ (fun t ↦ (ki t x : Matrix (Fin N) (Fin N) ℂ)) z)
    (hw : ∀ x ∈ P.E, AnalyticAt ℂ (fun t ↦ (wo t x : Matrix (Fin N) (Fin N) ℂ)) z)
    (ho : ∀ b ∈ bondsIn P.O, AnalyticAt ℂ (fun t ↦ (V t).Ao b.1 b.2) z)
    (hi : ∀ b ∈ bondsIn P.I, AnalyticAt ℂ (fun t ↦ (V t).Ai b.1 b.2) z)
    (hFo : SecondEntryForms.IsAnalyticOn P.O (fun t ↦ (V t).Fo.offDiag) z)
    (hFi : SecondEntryForms.IsAnalyticOn P.I (fun t ↦ (V t).Fi.offDiag) z) :
    P.AnalyticInputs V z := by
  refine ⟨fun x hx ↦ ?_, ho, hi, hFo, hFi⟩
  simp only [fun t ↦ hv t x hx, Units.val_mul]
  exact ((hk x hx).val_units_inv.fun_mul (hw x hx)).fun_mul analyticAt_const

omit [NeZero N] in
/-- Reality of the transition at a real argument of `prop:third-pair`. -/
theorem realInputs_of_moves
    (hv : ∀ x ∈ P.E, B.v x = (k x)⁻¹ * w x * (h x)⁻¹)
    (hk : ∀ x ∈ P.E, k x ∈ G.carrier) (hw : ∀ x ∈ P.E, w x ∈ G.carrier)
    (hh : ∀ x ∈ P.E, h x ∈ G.carrier)
    (ho : ∀ b ∈ bondsIn P.O, B.Ao b.1 b.2 ∈ G.lie)
    (hi : ∀ b ∈ bondsIn P.I, B.Ai b.1 b.2 ∈ G.lie)
    (hFo : B.Fo.offDiag.IsRealOn G P.O) (hFi : B.Fi.offDiag.IsRealOn G P.I) :
    P.RealInputs B := by
  refine ⟨fun x hx ↦ ?_, ho, hi, hFo, hFi⟩
  rw [hv x hx]
  exact mul_mem (mul_mem (inv_mem (hk x hx)) (hw x hx)) (inv_mem (hh x hx))

end CoreLean.WilsonLoop.ZoneSetup
