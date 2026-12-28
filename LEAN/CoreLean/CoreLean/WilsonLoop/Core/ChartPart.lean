module

public import CoreLean.WilsonLoop.Core.RepPart

@[expose] public section

/-!
# A part of a boundary term from its systems of holomorphic data

Core, the proof of `thm:step-density` ("The domains and part (iii)"): a new boundary term is formed on families over all the complex parameters, the forms `A'` and `p`
of the representative, the rotation, and the boundary field, at a fixed gauge field `U`.

* `RepCoords`: these parameters, with values in `𝔤^c`; `RepArgs.ofCoords x₀ z`: the arguments with the gauge field and the forms `K`, `ψ` of `x₀` and with the
  parameters `z`, the rotation being `e^R r₀`.
* `HasSystem 𝒮`: arguments which lie in an open set of parameters on which the data of a part is a system `𝒮`.
* `RepArgs.Rel`: two representatives of arguments which are related by a gauge transformation and a change of the rotation.
* `sysVal`: the value of a part at arguments, computed in a system; `isReadPart_ofSystems`: if the values are holomorphic on every system, bounded, and the same at
  related representatives, they are a part.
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

/-- **The complex parameters** `(A', p, R, h)` of the arguments of a part, with values in `𝔤^c`. -/
abbrev RepCoords (hG : G.LieInput) (n j : ℕ) :=
  (Fin 4 → Site n → G.lieCSubmodule hG) × (Fin 4 → Site n → G.lieCSubmodule hG) × (Site n → G.lieCSubmodule hG) ×
    (Fin j → Fin 4 → Site n → G.lieCSubmodule hG)

variable {hG : G.LieInput}

namespace RepArgs

/-- The arguments over the gauge field and the forms `K`, `ψ`, and the rotation of `x₀` with the parameters `z`. -/
def ofCoords (x₀ : RepArgs N n j) (z : RepCoords hG n j) : RepArgs N n j where
  U := x₀.U
  A μ y := (z.1 μ y : Mat)
  K := x₀.K
  ψ := x₀.ψ
  p μ y := (z.2.1 μ y : Mat)
  r y := expU (z.2.2.1 y : Mat) * x₀.r y
  h i μ y := (z.2.2.2 i μ y : Mat)

variable (G) in
/-- **A base of parameters**: a gauge field with values in `G`, the forms `K`, a `2`-form, and `ψ` with values in `𝔤^c`, and a rotation with values in `G^c`. -/
structure IsBase (x : RepArgs N n j) : Prop where
  U_mem : ∀ μ z, x.U μ z ∈ G.carrier
  K_mem : ∀ μ ν z, x.K μ ν z ∈ G.lieC
  ψ_mem : ∀ z, x.ψ z ∈ G.lieC
  skew : ∀ μ ν z, x.K ν μ z = -x.K μ ν z
  r_mem : ∀ z, x.r z ∈ G.complexified

/-- The configuration `e^{iaA'}U` of the arguments. -/
def config (a : ℂ) (x : RepArgs N n j) : Config N n := moveC x.U (a • x.A)

/-- The second entry `D^*_UK + D_Uψ + p` of the arguments. -/
def current (a : ℂ) (x : RepArgs N n j) : Form1 N n := Ds2 a x.U x.K + D0 a x.U x.ψ + x.p

/-- **Two arguments represent related pairs**: at the bonds of `D` the second configuration is the transform by `u` of the first, at its interior bonds so is the second
entry, the rotations are `r` and `urs` at the sites of `Y`, and the boundary fields are `h` and `Ad_uh` at the bonds of the sets `Rb i`. -/
structure Rel (a : ℂ) (Y D : Finset (Site n)) (Rb : Fin j → Set (Fin 4 × Site n)) (u s : Site n → GLN) (x x' : RepArgs N n j) : Prop where
  U : ∀ b ∈ bondsIn D, x'.config a b.1 b.2 = (x.config a).gauge u b.1 b.2
  J : ∀ b ∈ innerBondsIn D, x'.current a b.1 b.2 = Ad (u b.2) (x.current a b.1 b.2)
  r : ∀ z ∈ Y, x'.r z = u z * x.r z * s z
  h : ∀ i μ z, (μ, z) ∈ Rb i → x'.h i μ z = Ad (u z) (x.h i μ z)

variable (G) in
/-- The arguments represent a pair with values in `G` and `𝔤`, with a rotation in `G` and a boundary field in `𝔤`. -/
structure RealPair (a : ℂ) (Y D : Finset (Site n)) (Rb : Fin j → Set (Fin 4 × Site n)) (x : RepArgs N n j) : Prop where
  U : ∀ b ∈ bondsIn D, x.config a b.1 b.2 ∈ G.carrier
  J : ∀ b ∈ innerBondsIn D, x.current a b.1 b.2 ∈ G.lie
  r : ∀ z ∈ Y, x.r z ∈ G.carrier
  h : ∀ i μ z, (μ, z) ∈ Rb i → x.h i μ z ∈ G.lie

end RepArgs

variable (𝒮 : ScaleForms N n → P → RepArgs N n j → Set (RepCoords hG n j) → Prop)

/-- **The arguments which lie in a system**: an open set `O` of parameters over `x₀` with small logarithms of the rotations on which the data is a system. -/
def HasSystem (F : ScaleForms N n) (p : P) (x : RepArgs N n j) : Prop :=
  ∃ (x₀ : RepArgs N n j) (O : Set (RepCoords hG n j)) (z : RepCoords hG n j), IsOpen O ∧ x₀.IsBase G ∧ 𝒮 F p x₀ O ∧ z ∈ O ∧
    (∀ y, ‖(z.2.2.1 y : Mat)‖ < 1 / 1024) ∧ x₀.ofCoords z = x

variable {𝒮} {vl : ScaleForms N n → P → RepArgs N n j → ℂ} {a : ℂ} {Rb : Fin j → Set (Fin 4 × Site n)} {A : Finset (Site n)} {b : ℝ}

/-- **A family of representatives lies near a point in the coordinates over a base**. -/
theorem RepArgs.IsFamilyAt.exists_coords [NeZero N] (hG : G.LieInput) (hGc : IsClosed G.mats) {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
    {x : V → RepArgs N n j} {v₀ : V} (hx : RepArgs.IsFamilyAt G x v₀) {x₀ : RepArgs N n j} (hr₀ : ∀ y, x₀.r y ∈ G.complexified) {z₀ : RepCoords hG n j}
    (hz₀ : ∀ y, ‖(z₀.2.2.1 y : Mat)‖ < 1 / 1024) (e : x₀.ofCoords z₀ = x v₀) :
    ∃ z : V → RepCoords hG n j, AnalyticAt ℂ z v₀ ∧ z v₀ = z₀ ∧ ∀ᶠ v in 𝓝 v₀, x₀.ofCoords (z v) = x v := by
  haveI := RetainedUnit.compactSpace_carrier G hGc
  have hln : (1 / 1024 : ℝ) < Real.log 2 := by linarith only [Real.log_two_gt_d9]
  -- the quotients of the rotations
  obtain ⟨Q, hQ⟩ : ∃ Q : Site n → V → Mat, Q = fun y v => ((x v).r y : Mat) * (((x₀.r y)⁻¹ : GLN) : Mat) := ⟨_, rfl⟩
  have hQv : ∀ y v, Q y v = (((x v).r y * (x₀.r y)⁻¹ : GLN) : Mat) := fun y v => by rw [hQ]; rfl
  have hQa : ∀ y, AnalyticAt ℂ (Q y) v₀ := fun y => by rw [hQ]; exact (hx.r_an y).mul analyticAt_const
  have hQ₀ : ∀ y, Q y v₀ = NormedSpace.exp (z₀.2.2.1 y : Mat) := fun y => by
    rw [hQv, ← e]
    show ((expU (z₀.2.2.1 y : Mat) * x₀.r y * (x₀.r y)⁻¹ : GLN) : Mat) = _
    rw [mul_inv_cancel_right, expU_val]
  have h1 : ∀ y, ‖Q y v₀ - 1‖ < 1 := fun y => by rw [hQ₀ y]; exact norm_exp_sub_one_lt_one ((hz₀ y).trans hln)
  refine ⟨fun v => (fun μ y => projC hG ((x v).A μ y), fun μ y => projC hG ((x v).p μ y), fun y => projC hG (LogM (Q y v)),
    fun i μ y => projC hG ((x v).h i μ y)), ?_, ?_, ?_⟩
  · refine AnalyticAt.prod (AnalyticAt.pi fun μ => AnalyticAt.pi fun y => ?_) (AnalyticAt.prod (AnalyticAt.pi fun μ => AnalyticAt.pi fun y => ?_)
      (AnalyticAt.prod (AnalyticAt.pi fun y => ?_) (AnalyticAt.pi fun i => AnalyticAt.pi fun μ => AnalyticAt.pi fun y => ?_)))
    · exact ((projC hG).analyticAt _).comp (analyticAt_pi_iff.1 (analyticAt_pi_iff.1 hx.A_an μ) y)
    · exact ((projC hG).analyticAt _).comp (analyticAt_pi_iff.1 (analyticAt_pi_iff.1 hx.p_an μ) y)
    · exact ((projC hG).analyticAt _).comp ((analyticOnNhd_LogM _ (h1 y)).comp (hQa y))
    · exact ((projC hG).analyticAt _).comp (analyticAt_pi_iff.1 (analyticAt_pi_iff.1 (analyticAt_pi_iff.1 hx.h_an i) μ) y)
  · refine Prod.ext (funext fun μ => funext fun y => Subtype.ext ?_) (Prod.ext (funext fun μ => funext fun y => Subtype.ext ?_)
      (Prod.ext (funext fun y => Subtype.ext ?_) (funext fun i => funext fun μ => funext fun y => Subtype.ext ?_)))
    · show ((projC hG ((x v₀).A μ y) : G.lieCSubmodule hG) : Mat) = _
      rw [← e]
      exact projC_of_mem hG (z₀.1 μ y).2
    · show ((projC hG ((x v₀).p μ y) : G.lieCSubmodule hG) : Mat) = _
      rw [← e]
      exact projC_of_mem hG (z₀.2.1 μ y).2
    · show ((projC hG (LogM (Q y v₀)) : G.lieCSubmodule hG) : Mat) = _
      rw [hQ₀, LogM_exp ((hz₀ y).trans hln)]
      exact projC_of_mem hG (z₀.2.2.1 y).2
    · show ((projC hG ((x v₀).h i μ y) : G.lieCSubmodule hG) : Mat) = _
      rw [← e]
      exact projC_of_mem hG (z₀.2.2.2 i μ y).2
  · have h2 : ∀ᶠ v in 𝓝 v₀, ∀ y, ‖Q y v - 1‖ < 1 ∧ ∀ g ∈ G.complexified ⊔ G.carrier, (g : Mat) = Q y v → LogM (Q y v) ∈ G.lieC := by
      refine eventually_all.2 fun y => ?_
      have hcb := (hQa y).continuousAt
      refine (hcb.eventually ((isOpen_lt (continuous_id.sub continuous_const).norm continuous_const).mem_nhds (h1 y))).and
        (hcb.eventually (p := fun M => ∀ g ∈ G.complexified ⊔ G.carrier, (g : Mat) = M → LogM M ∈ G.lieC) ?_)
      have h3 : (z₀.2.2.1 y : Mat) = Complex.I • (-Complex.I • (z₀.2.2.1 y : Mat)) := by
        rw [smul_smul, mul_neg, Complex.I_mul_I, neg_neg, one_smul]
      rw [hQ₀ y, h3]
      refine GaugeGroup.eventually_logM_mem_lieC_nhds_exp G ((G.lieCSubmodule hG).smul_mem _ (z₀.2.2.1 y).2) ?_
      rw [norm_smul, norm_neg, Complex.norm_I, one_mul]
      exact (hz₀ y).le
    filter_upwards [h2, hx.mem] with v hv ⟨hA, hp, hr, hh⟩
    have e' : x₀.U = (x v₀).U ∧ x₀.K = (x v₀).K ∧ x₀.ψ = (x v₀).ψ := by rw [← e]; exact ⟨rfl, rfl, rfl⟩
    refine RepArgs.ext (e'.1.trans (hx.U_eq v).symm) (funext fun μ => funext fun y => projC_of_mem hG (hA μ y)) (e'.2.1.trans (hx.K_eq v).symm)
      (e'.2.2.trans (hx.ψ_eq v).symm) (funext fun μ => funext fun y => projC_of_mem hG (hp μ y)) (funext fun y => Units.ext ?_)
      (funext fun i => funext fun μ => funext fun y => projC_of_mem hG (hh i μ y))
    have h3 : LogM (Q y v) ∈ G.lieC := (hv y).2 _ (Subgroup.mem_sup_left (G.complexified.mul_mem (hr y) (G.complexified.inv_mem (hr₀ y)))) (hQv y v).symm
    show ((expU ((projC hG (LogM (Q y v)) : G.lieCSubmodule hG) : Mat) * x₀.r y : GLN) : Mat) = _
    rw [projC_of_mem hG h3, Units.val_mul, expU_val, exp_LogM (hv y).1, hQv, ← Units.val_mul, inv_mul_cancel_right]

/-- **A part from its systems**, for values which are given at the arguments. -/
theorem isReadPart_ofSystems_aux [NeZero N] (hG : G.LieInput) {𝒮 : ScaleForms N n → P → RepArgs N n j → Set (RepCoords hG n j) → Prop} (hGc : IsClosed G.mats)
    (ha : a ≠ 0) (hholo : ∀ F p x₀ O, IsOpen O → x₀.IsBase G → 𝒮 F p x₀ O → AnalyticOnNhd ℂ (fun z => vl F p (x₀.ofCoords z)) O)
    (hinv : IsRepInvariant G Y W (HasSystem 𝒮) vl a Rb A)
    (hb : ∀ F p x₀ O, IsOpen O → x₀.IsBase G → 𝒮 F p x₀ O → ∀ z ∈ O, ‖vl F p (x₀.ofCoords z)‖ ≤ b) :
    IsReadPart (Y := Y) G W Rb A (repDat G Y W (HasSystem 𝒮) a) (repVal G Y W (HasSystem 𝒮) vl a) b := by
  refine isReadPart_ofReps hG hGc ha (fun F p {m} v₀ x t hx _ hC => ?_) hinv fun F p t x _ hC => ?_
  · obtain ⟨x₀, O, z₀, hO, hr₀, hS, hz, hzs, e⟩ := hC
    obtain ⟨z, hza, hz₀, hze⟩ := hx.exists_coords hG hGc hr₀.r_mem hzs e
    have h1 : ∀ᶠ v in 𝓝 v₀, z v ∈ O := hza.continuousAt.eventually (by rw [hz₀]; exact hO.mem_nhds hz)
    have h2 : ∀ᶠ v in 𝓝 v₀, ∀ y, ‖((z v).2.2.1 y : Mat)‖ < 1 / 1024 := by
      refine eventually_all.2 fun y => ?_
      have h3 : Continuous fun z : RepCoords hG n j => ‖(z.2.2.1 y : Mat)‖ :=
        (continuous_subtype_val.comp ((continuous_apply y).comp (continuous_fst.comp (continuous_snd.comp continuous_snd)))).norm
      exact (h3.continuousAt.comp hza.continuousAt).eventually_lt continuousAt_const (by show ‖((z v₀).2.2.1 y : Mat)‖ < _; rw [hz₀]; exact hzs y)
    refine ⟨?_, ?_⟩
    · filter_upwards [h1, h2, hze] with v h3 h4 h5
      exact ⟨x₀, O, z v, hO, hr₀, hS, h3, h4, h5⟩
    · have h3 : AnalyticAt ℂ (fun v => vl F p (x₀.ofCoords (z v))) v₀ :=
        AnalyticAt.comp_of_eq (g := fun z => vl F p (x₀.ofCoords z)) (f := z) (hholo F p x₀ O hO hr₀ hS z₀ hz) hza hz₀
      exact h3.congr (hze.mono fun v hv => congrArg (vl F p) hv)
  · obtain ⟨x₀, O, z, hO, hr₀, hS, hz, -, rfl⟩ := hC
    exact hb F p x₀ O hO hr₀ hS z hz

variable (e : ∀ F p x₀ O, 𝒮 F p x₀ O → RepCoords hG n j → ℂ)

open Classical in
/-- **The value of a part at arguments**, computed in a system which contains them. -/
def sysVal (F : ScaleForms N n) (p : P) (x : RepArgs N n j) : ℂ :=
  if h : ∃ (y : RepArgs N n j × Set (RepCoords hG n j) × RepCoords hG n j) (_ : 𝒮 F p y.1 y.2.1), IsOpen y.2.1 ∧ y.1.IsBase G ∧ y.2.2 ∈ y.2.1 ∧ y.1.ofCoords y.2.2 = x then
    e F p h.choose.1 h.choose.2.1 h.choose_spec.choose h.choose.2.2 else 0

variable (Y W a Rb A) in
/-- **The values of the systems are the same at related representatives.** -/
def IsSystemInvariant : Prop :=
  ∀ F p x O (h : 𝒮 F p x O) x' O' (h' : 𝒮 F p x' O'), IsOpen O → IsOpen O' → x.IsBase G → x'.IsBase G → ∀ z ∈ O, ∀ z' ∈ O', ∀ u s : Site n → GLN,
    (∀ y, u y ∈ G.carrier) → (∀ y, s y ∈ G.carrier) → (u = 1 ∨ (x.ofCoords z).RealPair G a Y (Y ∩ W) Rb ∧ ∀ i μ y, F i μ y ∈ G.lie) →
      (∀ i, 1 ≤ i → i ≤ j → ∀ μ, ∀ y ∈ Y, Ad (s y) (F i μ y) = F i μ y) → (∀ y ∈ A, s y = 1) →
        (x.ofCoords z).Rel a Y (Y ∩ W) Rb u s (x'.ofCoords z') → e F p x' O' h' z' = e F p x O h z

variable {e}

theorem RepArgs.Rel.refl (x : RepArgs N n j) : x.Rel a Y (Y ∩ W) Rb 1 1 x :=
  ⟨fun b _ => (by show _ = 1 * _ * (1 : GLN)⁻¹; rw [one_mul, inv_one, mul_one]), fun b _ => (Ad_one _).symm, fun z _ => (by simp), fun i μ z _ => (Ad_one _).symm⟩

theorem sysVal_eq (hinv : IsSystemInvariant Y W a Rb A e) {F : ScaleForms N n} {p : P} {x₀ : RepArgs N n j} {O : Set (RepCoords hG n j)} (h : 𝒮 F p x₀ O)
    (hO : IsOpen O) (h₀ : x₀.IsBase G) {z : RepCoords hG n j} (hz : z ∈ O) : sysVal e F p (x₀.ofCoords z) = e F p x₀ O h z := by
  have hx : ∃ (y : RepArgs N n j × Set (RepCoords hG n j) × RepCoords hG n j) (_ : 𝒮 F p y.1 y.2.1), IsOpen y.2.1 ∧ y.1.IsBase G ∧ y.2.2 ∈ y.2.1 ∧
      y.1.ofCoords y.2.2 = x₀.ofCoords z := ⟨(x₀, O, z), h, hO, h₀, hz, rfl⟩
  refine (dite_eq_left hx).trans ?_
  obtain ⟨h1, h2, h3, h4⟩ := hx.choose_spec.choose_spec
  refine hinv F p x₀ O h _ _ hx.choose_spec.choose hO h1 h₀ h2 z hz _ h3 1 1 (fun _ => G.carrier.one_mem) (fun _ => G.carrier.one_mem) (.inl rfl)
    (fun _ _ _ _ _ _ => Ad_one _) (fun _ _ => rfl) ?_
  rw [h4]
  exact .refl _

variable (G Y W a 𝒮) in
/-- **The arguments of a part with the systems `𝒮`.** -/
def sysDat : ScaleForms N n → P → Set (BdArgs N n j Y) := repDat G Y W (HasSystem 𝒮) a

variable (G Y W a 𝒮 e) in
/-- **The values of a part with the systems `𝒮`.** -/
def sysPart : ScaleForms N n → P → BdArgs N n j Y → ℂ := repVal G Y W (HasSystem 𝒮) (sysVal e) a

variable (G Y W a 𝒮 e) in
/-- **The values of a part are those of its systems**: at arguments which are represented by a point of a system, with small logarithms of the rotation. -/
def HasSystemValues : Prop :=
  ∀ F p x₀ O (h : 𝒮 F p x₀ O), IsOpen O → x₀.IsBase G → ∀ z ∈ O, (∀ y, ‖(z.2.2.1 y : Mat)‖ < 1 / 1024) → ∀ t : BdArgs N n j Y, (x₀.ofCoords z).Represents G a W t →
    sysPart G Y W 𝒮 a e F p t = e F p x₀ O h z

/-- **A part from its systems** (see the module documentation), and its values. -/
theorem isReadPart_ofSystems [NeZero N] (hGc : IsClosed G.mats) (ha : a ≠ 0)
    (hholo : ∀ F p x₀ O (h : 𝒮 F p x₀ O), IsOpen O → x₀.IsBase G → AnalyticOnNhd ℂ (e F p x₀ O h) O) (hinv : IsSystemInvariant Y W a Rb A e)
    (hb : ∀ F p x₀ O (h : 𝒮 F p x₀ O), IsOpen O → x₀.IsBase G → ∀ z ∈ O, ‖e F p x₀ O h z‖ ≤ b) :
    IsReadPart (Y := Y) G W Rb A (sysDat G Y W 𝒮 a) (sysPart G Y W 𝒮 a e) b ∧ HasSystemValues G Y W 𝒮 a e := by
  have hrep : IsRepInvariant G Y W (HasSystem 𝒮) (sysVal e) a Rb A := by
    intro F p t t' x x' u s hx hx' hC hC' hu hs hr h1 h2 hag
    obtain ⟨x₀, O, z, hO, h₀, h, hz, -, rfl⟩ := hC
    obtain ⟨x₁, O', z', hO', h₀', h', hz', -, rfl⟩ := hC'
    rw [sysVal_eq hinv h hO h₀ hz, sysVal_eq hinv h' hO' h₀' hz']
    have hY : Y ∩ W ⊆ Y := inter_subset_left
    refine hinv F p x₀ O h x₁ O' h' hO hO' h₀ h₀' z hz z' hz' u s hu hs (hr.imp_right fun hr => ⟨⟨fun b hb => ?_, fun b hb => ?_, fun y hy => ?_, fun i μ y hy => ?_⟩, hr.2⟩)
      h1 h2 ⟨fun b hb => ?_, fun b hb => ?_, fun y hy => ?_, fun i μ y hy => ?_⟩
    · have e1 := hx.eq_U ⟨b, bondsIn_mono hY hb⟩ hb
      exact Set.mem_of_eq_of_mem e1.symm ((hr.1.1 ⟨b, bondsIn_mono hY hb⟩).1)
    · have hb' := innerBondsIn_subset_bondsIn _ hb
      have e1 := hx.eq_J ⟨b, bondsIn_mono hY hb'⟩ hb' hb
      exact Set.mem_of_eq_of_mem e1.symm ((hr.1.1 ⟨b, bondsIn_mono hY hb'⟩).2)
    · rw [hx.eq_r]; exact hr.1.2.1 y
    · rw [hx.eq_h]; exact hr.1.2.2 i μ y
    · have e1 := hx.eq_U ⟨b, bondsIn_mono hY hb⟩ hb
      have e2 := hx'.eq_U ⟨b, bondsIn_mono hY hb⟩ hb
      have e3 := hag.U ⟨b, bondsIn_mono hY hb⟩ hb
      refine e2.symm.trans (e3.symm.trans ?_)
      exact congrArg (fun V => u b.2 * V * (u (b.2 + unit n b.1))⁻¹) e1
    · have hb' := innerBondsIn_subset_bondsIn _ hb
      have e1 := hx.eq_J ⟨b, bondsIn_mono hY hb'⟩ hb' hb
      have e2 := hx'.eq_J ⟨b, bondsIn_mono hY hb'⟩ hb' hb
      have e3 := hag.J ⟨b, bondsIn_mono hY hb'⟩ hb' hb
      exact e2.symm.trans (e3.symm.trans (congrArg (Ad (u b.2)) e1))
    · rw [hx'.eq_r, hx.eq_r]
      exact (hag.r y hy).symm
    · rw [hx'.eq_h, hx.eq_h]
      exact (hag.h i μ y hy).symm
  refine ⟨isReadPart_ofSystems_aux hG hGc ha (fun F p x₀ O hO h₀ h => (hholo F p x₀ O h hO h₀).congr hO fun z hz => (sysVal_eq hinv h hO h₀ hz).symm) hrep
    fun F p x₀ O hO h₀ h z hz => (congrArg norm (sysVal_eq hinv h hO h₀ hz)).trans_le (hb F p x₀ O h hO h₀ z hz), ?_⟩
  exact fun F p x₀ O h hO h₀ z hz hlog t ht => (repVal_eq hrep ht ⟨x₀, O, z, hO, h₀, h, hz, hlog, rfl⟩).trans (sysVal_eq hinv h hO h₀ hz)

end CoreLean.WilsonLoop

end
