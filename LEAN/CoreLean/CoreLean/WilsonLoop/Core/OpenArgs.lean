module

public import CoreLean.WilsonLoop.Core.ChartPart

@[expose] public section

/-!
# Open sets of arguments of boundary terms

A step forms its terms on a neighbourhood of an argument, so that it needs the terms of the earlier scales at all arguments near the one at which their domains are known.
The domains of the boundary terms are therefore open in the set of the arguments with values in `G^c` and `𝔤^c`, relative to a set of admissible arguments: the bounds of
the rotations are not strict. For the `𝐑`-terms the same is `PairOn.IsRelOpen`.

* `BdArgs.IsRelOpen.mono`, `BdArgs.IsRelOpen.inter`: elementary properties of the open sets (`BdArgs.IsRelOpen`).
* `BdArgs.exists_chart`: the arguments with values in `G^c` and `𝔤^c` near one of them are the values of a holomorphic map on a complex vector space.
* `isRelOpen_sysDat`: the set of the arguments of a part is open.
-/

open Finset Filter

open scoped Matrix Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean.WilsonLoop

open AverageHolo
open WalkFamilies (projC projC_of_mem)

variable {N n j : ℕ} [NeZero n] {G : GaugeGroup N} {Y W : Finset (Site n)} {P : Type*}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

namespace BdArgs

theorem IsRelOpen.mono {C C' D : Set (BdArgs N n j Y)} (h : IsRelOpen G C D) (hC : C' ⊆ C) : IsRelOpen G C' D := fun t ht hc =>
  (h t ht hc).mono fun _ ha t' e h1 h2 => ha t' e h1 (hC h2)

theorem IsRelOpen.inter {C D D' : Set (BdArgs N n j Y)} (h : IsRelOpen G C D) (h' : IsRelOpen G C D') : IsRelOpen G C (D ∩ D') := fun t ht hc =>
  ((h t ht.1 hc).and (h' t ht.2 hc)).mono fun _ ha t' e h1 h2 => ⟨ha.1 t' e h1 h2, ha.2 t' e h1 h2⟩

theorem IsRelOpen.iInter {ι : Type*} [Finite ι] {C : Set (BdArgs N n j Y)} {D : ι → Set (BdArgs N n j Y)} (h : ∀ i, IsRelOpen G C (D i)) :
    IsRelOpen G C (⋂ i, D i) := fun t ht hc =>
  (eventually_all.2 fun i => h i t (Set.mem_iInter.1 ht i) hc).mono fun _ ha t' e h1 h2 => Set.mem_iInter.2 fun i => ha i t' e h1 h2

/-- The parameters of the arguments near a point: the logarithms of the configuration and of the rotation, and the differences of the second entry and of the boundary field. -/
abbrev ChartSpace (hG : G.LieInput) (n j : ℕ) [NeZero n] (Y : Finset (Site n)) : Type :=
  (bondsIn Y → G.lieCSubmodule hG) × (bondsIn Y → G.lieCSubmodule hG) × (Site n → G.lieCSubmodule hG) × (Fin j → Fin 4 → Site n → G.lieCSubmodule hG)

/-- The arguments with the parameters `v` over `t`. -/
def chart (hG : G.LieInput) (t : BdArgs N n j Y) (v : ChartSpace hG n j Y) : BdArgs N n j Y :=
  (⟨fun b => expU (Complex.I • (v.1 b : Mat)) * t.1.U b, fun b => t.1.J b + (v.2.1 b : Mat)⟩, fun x => expU (Complex.I • (v.2.2.1 x : Mat)) * t.2.1 x,
    fun i μ x => t.2.2 i μ x + (v.2.2.2 i μ x : Mat))

theorem chart_zero (hG : G.LieInput) (t : BdArgs N n j Y) : t.chart hG 0 = t := by
  have e : expU (Complex.I • (0 : Mat)) = 1 := Units.ext (by rw [smul_zero, expU_val, NormedSpace.exp_zero, Units.val_one])
  refine Prod.ext (PairOn.ext (funext fun b => ?_) (funext fun b => add_zero _)) (Prod.ext (funext fun x => ?_) (funext fun i => funext fun μ => funext fun x => add_zero _))
  · show expU (Complex.I • (0 : Mat)) * t.1.U b = t.1.U b
    rw [e, one_mul]
  · show expU (Complex.I • (0 : Mat)) * t.2.1 x = t.2.1 x
    rw [e, one_mul]

theorem chart_complexified (hG : G.LieInput) {t : BdArgs N n j Y} (ht : t.Complexified G) (v : ChartSpace hG n j Y) : (t.chart hG v).Complexified G :=
  ⟨fun b => ⟨G.complexified.mul_mem (Subgroup.subset_closure ⟨_, (v.1 b).2, rfl⟩) (ht.1 b).1, (G.lieCSubmodule hG).add_mem (ht.1 b).2 (v.2.1 b).2⟩,
    fun x => G.complexified.mul_mem (Subgroup.subset_closure ⟨_, (v.2.2.1 x).2, rfl⟩) (ht.2.1 x),
    fun i μ x => (G.lieCSubmodule hG).add_mem (ht.2.2 i μ x) (v.2.2.2 i μ x).2⟩

theorem analyticAt_chart (hG : G.LieInput) (t : BdArgs N n j Y) (v₀ : ChartSpace hG n j Y) : AnalyticAt ℂ (fun v => (t.chart hG v).embed) v₀ := by
  have hsub : ∀ w : G.lieCSubmodule hG, AnalyticAt ℂ (fun w : G.lieCSubmodule hG => (w : Mat)) w := fun w => (G.lieCSubmodule hG).subtypeL.analyticAt w
  have h1 : AnalyticAt ℂ (fun v : ChartSpace hG n j Y => v.1) v₀ := analyticAt_fst
  have h2 : AnalyticAt ℂ (fun v : ChartSpace hG n j Y => v.2.1) v₀ := analyticAt_fst.comp analyticAt_snd
  have h3 : AnalyticAt ℂ (fun v : ChartSpace hG n j Y => v.2.2.1) v₀ := analyticAt_fst.comp (analyticAt_snd.comp analyticAt_snd)
  have h4 : AnalyticAt ℂ (fun v : ChartSpace hG n j Y => v.2.2.2) v₀ := analyticAt_snd.comp (analyticAt_snd.comp analyticAt_snd)
  have hexp : ∀ {f : ChartSpace hG n j Y → G.lieCSubmodule hG}, AnalyticAt ℂ f v₀ → AnalyticAt ℂ (fun v => NormedSpace.exp (Complex.I • (f v : Mat))) v₀ := fun hf =>
    (NormedSpace.exp_analytic (𝕂 := ℂ) _).comp (analyticAt_const.fun_smul ((hsub _).comp hf))
  refine AnalyticAt.prod (AnalyticAt.prod (AnalyticAt.pi fun b => ?_) (AnalyticAt.pi fun b => ?_)) (AnalyticAt.prod (AnalyticAt.pi fun x => ?_)
    (AnalyticAt.pi fun i => AnalyticAt.pi fun μ => AnalyticAt.pi fun x => ?_))
  · exact (hexp (analyticAt_pi_iff.1 h1 b)).mul analyticAt_const
  · exact analyticAt_const.add ((hsub _).comp (analyticAt_pi_iff.1 h2 b))
  · exact (hexp (analyticAt_pi_iff.1 h3 x)).mul analyticAt_const
  · exact analyticAt_const.add ((hsub _).comp (analyticAt_pi_iff.1 (analyticAt_pi_iff.1 (analyticAt_pi_iff.1 h4 i) μ) x))

/-- **The arguments near a point are values of the chart** at parameters near `0`. -/
theorem eventually_mem_chart [NeZero N] (hG : G.LieInput) (hGc : IsClosed G.mats) {t : BdArgs N n j Y} (ht : t.Complexified G) {O : Set (ChartSpace hG n j Y)} (hO : O ∈ 𝓝 0) :
    ∀ᶠ a in 𝓝 t.embed, ∀ t' : BdArgs N n j Y, t'.embed = a → t'.Complexified G → ∃ v ∈ O, t.chart hG v = t' := by
  haveI := RetainedUnit.compactSpace_carrier G hGc
  -- the logarithm of a quotient which is near `1`
  have hlog : ∀ᶠ M : Mat in 𝓝 1, ‖M - 1‖ < 1 ∧ ∀ g ∈ G.complexified ⊔ G.carrier, (g : Mat) = M → LogM M ∈ G.lieC := by
    have h0 : ∀ᶠ M : Mat in 𝓝 1, ‖M - 1‖ < 1 :=
      (isOpen_lt (continuous_id.sub continuous_const).norm continuous_const).mem_nhds (by change ‖(1 : Mat) - 1‖ < 1; rw [sub_self, norm_zero]; exact one_pos)
    refine h0.and ?_
    have h := GaugeGroup.eventually_logM_mem_lieC_nhds_exp G (G.lieCSubmodule hG).zero_mem (by rw [norm_zero]; norm_num)
    rwa [smul_zero, NormedSpace.exp_zero] at h
  -- the parameters of an argument
  obtain ⟨QU, hQU⟩ : ∃ Q : bondsIn Y → PairOn.Ambient N Y × (Site n → Mat) × (Fin j → Form1 N n) → Mat, Q = fun b a => a.1.1 b * (((t.1.U b)⁻¹ : GLN) : Mat) := ⟨_, rfl⟩
  obtain ⟨Qr, hQr⟩ : ∃ Q : Site n → PairOn.Ambient N Y × (Site n → Mat) × (Fin j → Form1 N n) → Mat, Q = fun x a => a.2.1 x * (((t.2.1 x)⁻¹ : GLN) : Mat) := ⟨_, rfl⟩
  have hQU₀ : ∀ b, QU b t.embed = 1 := fun b => by rw [hQU]; exact Units.mul_inv _
  have hQr₀ : ∀ x, Qr x t.embed = 1 := fun x => by rw [hQr]; exact Units.mul_inv _
  have hQUc : ∀ b, Continuous (QU b) := fun b => by rw [hQU]; fun_prop
  have hQrc : ∀ x, Continuous (Qr x) := fun x => by rw [hQr]; fun_prop
  let ψ : PairOn.Ambient N Y × (Site n → Mat) × (Fin j → Form1 N n) → ChartSpace hG n j Y := fun a =>
    (fun b => projC hG (-Complex.I • LogM (QU b a)), fun b => projC hG (a.1.2 b - t.1.J b), fun x => projC hG (-Complex.I • LogM (Qr x a)),
      fun i μ x => projC hG (a.2.2 i μ x - t.2.2 i μ x))
  have hL0 : LogM (1 : Mat) = 0 := by
    have h := LogM_exp (Z := (0 : Mat)) (by rw [norm_zero]; exact Real.log_pos (by norm_num))
    rwa [NormedSpace.exp_zero] at h
  have hψ₀ : ψ t.embed = 0 := by
    refine Prod.ext (funext fun b => ?_) (Prod.ext (funext fun b => ?_) (Prod.ext (funext fun x => ?_) (funext fun i => funext fun μ => funext fun x => ?_)))
    · show projC hG (-Complex.I • LogM (QU b t.embed)) = 0
      rw [hQU₀, hL0, smul_zero, map_zero]
    · show projC hG (t.1.J b - t.1.J b) = 0
      rw [sub_self, map_zero]
    · show projC hG (-Complex.I • LogM (Qr x t.embed)) = 0
      rw [hQr₀, hL0, smul_zero, map_zero]
    · show projC hG (t.2.2 i μ x - t.2.2 i μ x) = 0
      rw [sub_self, map_zero]
  have hLc : ContinuousAt (LogM : Mat → Mat) 1 := (analyticOnNhd_LogM _ (by show ‖(1 : Mat) - 1‖ < 1; rw [sub_self, norm_zero]; exact one_pos)).continuousAt
  have hψc : ContinuousAt ψ t.embed := by
    refine ContinuousAt.prodMk (continuousAt_pi.2 fun b => ?_) (ContinuousAt.prodMk (continuousAt_pi.2 fun b => ?_) (ContinuousAt.prodMk (continuousAt_pi.2 fun x => ?_)
      (continuousAt_pi.2 fun i => continuousAt_pi.2 fun μ => continuousAt_pi.2 fun x => ?_)))
    · exact (projC hG).continuous.continuousAt.comp ((ContinuousAt.comp_of_eq hLc (hQUc b).continuousAt (hQU₀ b)).fun_const_smul (-Complex.I))
    · exact (projC hG).continuous.continuousAt.comp (by fun_prop)
    · exact (projC hG).continuous.continuousAt.comp ((ContinuousAt.comp_of_eq hLc (hQrc x).continuousAt (hQr₀ x)).fun_const_smul (-Complex.I))
    · exact (projC hG).continuous.continuousAt.comp (by fun_prop)
  have h1 : ∀ᶠ a in 𝓝 t.embed, ψ a ∈ O := hψc.eventually (by rw [hψ₀]; exact hO)
  have h2 : ∀ᶠ a in 𝓝 t.embed, ∀ b, ‖QU b a - 1‖ < 1 ∧ ∀ g ∈ G.complexified ⊔ G.carrier, (g : Mat) = QU b a → LogM (QU b a) ∈ G.lieC :=
    eventually_all.2 fun b => (hQUc b).continuousAt.eventually (by rw [hQU₀]; exact hlog)
  have h3 : ∀ᶠ a in 𝓝 t.embed, ∀ x, ‖Qr x a - 1‖ < 1 ∧ ∀ g ∈ G.complexified ⊔ G.carrier, (g : Mat) = Qr x a → LogM (Qr x a) ∈ G.lieC :=
    eventually_all.2 fun x => (hQrc x).continuousAt.eventually (by rw [hQr₀]; exact hlog)
  have hexp : ∀ {M : Mat} (h : LogM M ∈ G.lieC) (_ : ‖M - 1‖ < 1), NormedSpace.exp (Complex.I • ((projC hG (-Complex.I • LogM M) : G.lieCSubmodule hG) : Mat)) = M := fun h h' => by
    rw [projC_of_mem hG ((G.lieCSubmodule hG).smul_mem _ h), smul_smul, mul_neg, Complex.I_mul_I, neg_neg, one_smul, exp_LogM h']
  filter_upwards [h1, h2, h3] with a k1 k2 k3 t' e hc
  subst e
  have eU : ∀ b, QU b t'.embed = ((t'.1.U b * (t.1.U b)⁻¹ : GLN) : Mat) := fun b => by rw [hQU]; rfl
  have er : ∀ x, Qr x t'.embed = ((t'.2.1 x * (t.2.1 x)⁻¹ : GLN) : Mat) := fun x => by rw [hQr]; rfl
  refine ⟨ψ t'.embed, k1, Prod.ext (PairOn.ext (funext fun b => Units.ext ?_) (funext fun b => ?_)) (Prod.ext (funext fun x => Units.ext ?_)
    (funext fun i => funext fun μ => funext fun x => ?_))⟩
  · have h := (k2 b).2 _ (Subgroup.mem_sup_left (G.complexified.mul_mem (hc.1 b).1 (G.complexified.inv_mem (ht.1 b).1))) (eU b).symm
    show ((expU (Complex.I • ((projC hG (-Complex.I • LogM (QU b t'.embed)) : G.lieCSubmodule hG) : Mat)) * t.1.U b : GLN) : Mat) = _
    rw [Units.val_mul, expU_val, hexp h (k2 b).1, eU, ← Units.val_mul, inv_mul_cancel_right]
  · show t.1.J b + ((projC hG (t'.1.J b - t.1.J b) : G.lieCSubmodule hG) : Mat) = t'.1.J b
    rw [projC_of_mem hG ((G.lieCSubmodule hG).sub_mem (hc.1 b).2 (ht.1 b).2), add_sub_cancel]
  · have h := (k3 x).2 _ (Subgroup.mem_sup_left (G.complexified.mul_mem (hc.2.1 x) (G.complexified.inv_mem (ht.2.1 x)))) (er x).symm
    show ((expU (Complex.I • ((projC hG (-Complex.I • LogM (Qr x t'.embed)) : G.lieCSubmodule hG) : Mat)) * t.2.1 x : GLN) : Mat) = _
    rw [Units.val_mul, expU_val, hexp h (k3 x).1, er, ← Units.val_mul, inv_mul_cancel_right]
  · show t.2.2 i μ x + ((projC hG (t'.2.2 i μ x - t.2.2 i μ x) : G.lieCSubmodule hG) : Mat) = t'.2.2 i μ x
    rw [projC_of_mem hG ((G.lieCSubmodule hG).sub_mem (hc.2.2 i μ x) (ht.2.2 i μ x)), add_sub_cancel]

end BdArgs

/-- **The set of the arguments of a part is open** in the set of the arguments with values in `G^c` and `𝔤^c`. -/
theorem isRelOpen_sysDat [NeZero N] {hG : G.LieInput} (hGc : IsClosed G.mats) {𝒮 : ScaleForms N n → P → RepArgs N n j → Set (RepCoords hG n j) → Prop} {a : ℂ} (ha : a ≠ 0)
    (F : ScaleForms N n) (p : P) : BdArgs.IsRelOpen G Set.univ (sysDat G Y W 𝒮 a F p) := by
  rintro t ⟨x, hx, x₀, O, z₀, hO, hr₀, hS, hz, hzs, e⟩ hc
  have hd : DifferentiableOn ℂ (BdArgs.embed ∘ t.chart hG) Set.univ := fun v _ => (BdArgs.analyticAt_chart hG t v).differentiableAt.differentiableWithinAt
  obtain ⟨y, hy₀, hy, hyr⟩ := RepArgs.exists_family (Y := Y) (W := W) hG hGc ha isOpen_univ hd (fun v _ => BdArgs.chart_complexified hG hc v) (Set.mem_univ 0)
    (x₀ := x) (by rw [BdArgs.chart_zero]; exact hx)
  obtain ⟨z, hza, hz0, hze⟩ := hy.exists_coords hG hGc hr₀.r_mem hzs (e.trans hy₀.symm)
  have h1 : ∀ᶠ v in 𝓝 (0 : BdArgs.ChartSpace hG n j Y), z v ∈ O := hza.continuousAt.eventually (by rw [hz0]; exact hO.mem_nhds hz)
  have h2 : ∀ᶠ v in 𝓝 (0 : BdArgs.ChartSpace hG n j Y), ∀ y, ‖((z v).2.2.1 y : Mat)‖ < 1 / 1024 := by
    refine eventually_all.2 fun y => ?_
    have h3 : Continuous fun z : RepCoords hG n j => ‖(z.2.2.1 y : Mat)‖ :=
      (continuous_subtype_val.comp ((continuous_apply y).comp (continuous_fst.comp (continuous_snd.comp continuous_snd)))).norm
    exact (h3.continuousAt.comp hza.continuousAt).eventually_lt continuousAt_const (by show ‖((z 0).2.2.1 y : Mat)‖ < _; rw [hz0]; exact hzs y)
  refine (BdArgs.eventually_mem_chart hG hGc hc ((h1.and h2).and (hyr.and hze))).mono fun a ha' t' et ht' _ => ?_
  obtain ⟨v, ⟨⟨v1, v2⟩, v3, v4⟩, rfl⟩ := ha' t' et ht'
  exact ⟨y v, v3, x₀, O, z v, hO, hr₀, hS, v1, v2, v4⟩

end CoreLean.WilsonLoop

end
