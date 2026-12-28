module

public import CoreLean.WilsonLoop.Core.ReadPart
public import CoreLean.StepArgs

@[expose] public section

/-!
# A part of a boundary term from its values on representatives

Core, `eq:new-boundary-term` with `def:pair-space-layers`: the parts of a new boundary term are formed from a representative of the pair, a gauge field `U` and forms
`A'`, `K`, `ψ`, `p` with `𝐔 = e^{iaA'}U` and `𝐉 = D^*_UK + D_Uψ + p`, from the rotation, and from the boundary field.

* `RepArgs`, `RepArgs.Represents`: the representatives of the arguments of a term.
* `RepArgs.IsFamilyAt`: a family of representatives with the gauge field and the forms `K`, `ψ` fixed, holomorphic at a point.
* `RepArgs.exists_family`: a holomorphic family of arguments has representatives near a point over the gauge field of a representative at the point.
* `isReadPart_ofReps`: a function on the representatives which is holomorphic along these families, and which takes the same value at two representatives of the same
  arguments, gives a part.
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

variable (N n j) in
/-- **The arguments from which a part is formed**: the gauge field `U`, the forms `A'`, `K`, `ψ`, `p`, the rotation, and the boundary field. -/
@[ext]
structure RepArgs where
  U : Config N n
  A : Form1 N n
  K : Form2 N n
  ψ : Form0 N n
  p : Form1 N n
  r : Site n → GLN
  h : Fin j → Form1 N n

namespace RepArgs

variable (G) in
/-- **`x` represents the arguments `t`** at the bonds of `Y ∩ W`, with the spacing `a`. -/
structure Represents (a : ℂ) (W : Finset (Site n)) (x : RepArgs N n j) (t : BdArgs N n j Y) : Prop where
  U_mem : ∀ μ z, x.U μ z ∈ G.carrier
  A_mem : ∀ μ z, x.A μ z ∈ G.lieC
  K_mem : ∀ μ ν z, x.K μ ν z ∈ G.lieC
  ψ_mem : ∀ z, x.ψ z ∈ G.lieC
  p_mem : ∀ μ z, x.p μ z ∈ G.lieC
  skew : ∀ μ ν z, x.K ν μ z = -x.K μ ν z
  small : ∀ b ∈ bondsIn (Y ∩ W), ‖a • x.A b.1 b.2‖ < 1 / 1024
  eq_U : ∀ b : bondsIn Y, b.1 ∈ bondsIn (Y ∩ W) → t.1.U b = moveC x.U (a • x.A) b.1.1 b.1.2
  eq_J : ∀ b : bondsIn Y, b.1 ∈ bondsIn (Y ∩ W) → b.1 ∈ innerBondsIn (Y ∩ W) → t.1.J b = (Ds2 a x.U x.K + D0 a x.U x.ψ + x.p) b.1.1 b.1.2
  eq_r : x.r = t.2.1
  eq_h : x.h = t.2.2

variable (G) in
/-- **A family of representatives which is holomorphic at `v₀`**: the gauge field and the forms `K` and `ψ` are constant, and near `v₀` the forms have their values
in `𝔤^c` and the rotations in `G^c`. -/
structure IsFamilyAt {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] (x : V → RepArgs N n j) (v₀ : V) : Prop where
  U_eq : ∀ v, (x v).U = (x v₀).U
  K_eq : ∀ v, (x v).K = (x v₀).K
  ψ_eq : ∀ v, (x v).ψ = (x v₀).ψ
  A_an : AnalyticAt ℂ (fun v => (x v).A) v₀
  p_an : AnalyticAt ℂ (fun v => (x v).p) v₀
  r_an : ∀ z, AnalyticAt ℂ (fun v => ((x v).r z : Mat)) v₀
  h_an : AnalyticAt ℂ (fun v => (x v).h) v₀
  mem : ∀ᶠ v in 𝓝 v₀, (∀ μ z, (x v).A μ z ∈ G.lieC) ∧ (∀ μ z, (x v).p μ z ∈ G.lieC) ∧ (∀ z, (x v).r z ∈ G.complexified) ∧ ∀ i μ z, (x v).h i μ z ∈ G.lieC

variable {a : ℂ} [NeZero N]

open Classical in
/-- **A holomorphic family of arguments has representatives near a point** over the gauge field of a representative at the point. -/
theorem exists_family (hG : G.LieInput) (hGc : IsClosed G.mats) (ha : a ≠ 0) {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    {φ : V → BdArgs N n j Y} {O : Set V} (hO : IsOpen O) (hφ : DifferentiableOn ℂ (BdArgs.embed ∘ φ) O) (hm : ∀ v ∈ O, (φ v).Complexified G) {v₀ : V}
    (hv₀ : v₀ ∈ O) {x₀ : RepArgs N n j} (h₀ : x₀.Represents G a W (φ v₀)) :
    ∃ x : V → RepArgs N n j, x v₀ = x₀ ∧ IsFamilyAt G x v₀ ∧ ∀ᶠ v in 𝓝 v₀, (x v).Represents G a W (φ v) := by
  haveI := RetainedUnit.compactSpace_carrier G hGc
  have ha0 : Complex.I * a ≠ 0 := mul_ne_zero Complex.I_ne_zero ha
  have hln : (1 / 1024 : ℝ) < Real.log 2 := by linarith only [Real.log_two_gt_d9]
  -- the components of the family
  have han : AnalyticAt ℂ (fun v => (φ v).embed) v₀ := HoloOsgood.analyticOnNhd_of_differentiableOn hO hφ v₀ hv₀
  have han1 : AnalyticAt ℂ (fun v => (φ v).embed.1) v₀ := analyticAt_fst.comp han
  have han2 : AnalyticAt ℂ (fun v => (φ v).embed.2) v₀ := analyticAt_snd.comp han
  have hU1 : AnalyticAt ℂ (fun v => (φ v).embed.1.1) v₀ := analyticAt_fst.comp han1
  have hJ1 : AnalyticAt ℂ (fun v => (φ v).embed.1.2) v₀ := analyticAt_snd.comp han1
  have hr1 : AnalyticAt ℂ (fun v => (φ v).embed.2.1) v₀ := analyticAt_fst.comp han2
  have hh : AnalyticAt ℂ (fun v => (φ v).embed.2.2) v₀ := analyticAt_snd.comp han2
  have hU : ∀ b, AnalyticAt ℂ (fun v => ((φ v).1.U b : Mat)) v₀ := fun b => analyticAt_pi_iff.1 hU1 b
  have hJ : ∀ b, AnalyticAt ℂ (fun v => (φ v).1.J b) v₀ := fun b => analyticAt_pi_iff.1 hJ1 b
  have hr : ∀ z, AnalyticAt ℂ (fun v => ((φ v).2.1 z : Mat)) v₀ := fun z => analyticAt_pi_iff.1 hr1 z
  -- the quotient of the configurations
  obtain ⟨Q, hQ⟩ : ∃ Q : bondsIn Y → V → Mat, Q = fun b v => ((φ v).1.U b : Mat) * (((x₀.U b.1.1 b.1.2)⁻¹ : GLN) : Mat) := ⟨_, rfl⟩
  have hQv : ∀ b v, Q b v = (((φ v).1.U b * (x₀.U b.1.1 b.1.2)⁻¹ : GLN) : Mat) := fun b v => by rw [hQ]; rfl
  have hQa : ∀ b, AnalyticAt ℂ (Q b) v₀ := fun b => by rw [hQ]; exact (hU b).mul analyticAt_const
  have hQ₀ : ∀ b : bondsIn Y, b.1 ∈ bondsIn (Y ∩ W) → Q b v₀ = NormedSpace.exp (Complex.I • (a • x₀.A b.1.1 b.1.2)) := fun b hb => by
    rw [hQv, h₀.eq_U b hb]
    show ((expU (Complex.I • (a • x₀.A b.1.1 b.1.2)) * x₀.U b.1.1 b.1.2 * (x₀.U b.1.1 b.1.2)⁻¹ : GLN) : Mat) = _
    rw [mul_inv_cancel_right, expU_val]
  have hs : ∀ b : bondsIn Y, b.1 ∈ bondsIn (Y ∩ W) → ‖Complex.I • (a • x₀.A b.1.1 b.1.2)‖ < Real.log 2 := fun b hb => by
    rw [norm_smul, Complex.norm_I, one_mul]
    exact (h₀.small b.1 hb).trans hln
  have h1 : ∀ b : bondsIn Y, b.1 ∈ bondsIn (Y ∩ W) → ‖Q b v₀ - 1‖ < 1 := fun b hb => by rw [hQ₀ b hb]; exact norm_exp_sub_one_lt_one (hs b hb)
  -- the family
  obtain ⟨A, hA⟩ : ∃ A : V → Form1 N n, A = fun v μ z => if hb : (μ, z) ∈ bondsIn Y ∧ (μ, z) ∈ bondsIn (Y ∩ W) then
    ((projC hG ((Complex.I * a)⁻¹ • LogM (Q ⟨(μ, z), hb.1⟩ v)) : G.lieCSubmodule hG) : Mat) else x₀.A μ z := ⟨_, rfl⟩
  obtain ⟨p, hp⟩ : ∃ p : V → Form1 N n, p = fun v μ z => if hb : (μ, z) ∈ bondsIn Y then x₀.p μ z + ((φ v).1.J ⟨(μ, z), hb⟩ - (φ v₀).1.J ⟨(μ, z), hb⟩)
    else x₀.p μ z := ⟨_, rfl⟩
  have hA₀ : A v₀ = x₀.A := by
    funext μ z
    rw [hA]
    beta_reduce
    split_ifs with hb
    · rw [hQ₀ _ hb.2, LogM_exp (hs _ hb.2), smul_smul, smul_smul, mul_assoc, inv_mul_cancel₀ ha0, one_smul]
      exact projC_of_mem hG (h₀.A_mem μ z)
    · rfl
  have hp₀ : p v₀ = x₀.p := by
    funext μ z
    rw [hp]
    beta_reduce
    split_ifs
    · rw [sub_self, add_zero]
    · rfl
  have hAa : AnalyticAt ℂ A v₀ := by
    refine AnalyticAt.pi fun μ => AnalyticAt.pi fun z => ?_
    rw [hA]
    by_cases hb : (μ, z) ∈ bondsIn Y ∧ (μ, z) ∈ bondsIn (Y ∩ W)
    · simp only [dite_eq_left hb]
      exact ((G.lieCSubmodule hG).subtypeL.analyticAt _).comp (((projC hG).analyticAt _).comp (analyticAt_const.fun_smul ((analyticOnNhd_LogM _ (h1 _ hb.2)).comp (hQa _))))
    · simp only [dite_eq_right hb]
      exact analyticAt_const
  have hpa : AnalyticAt ℂ p v₀ := by
    refine AnalyticAt.pi fun μ => AnalyticAt.pi fun z => ?_
    rw [hp]
    by_cases hb : (μ, z) ∈ bondsIn Y
    · simp only [dite_eq_left hb]
      exact analyticAt_const.add ((hJ _).sub analyticAt_const)
    · simp only [dite_eq_right hb]
      exact analyticAt_const
  have hAm : ∀ v μ z, A v μ z ∈ G.lieC := fun v μ z => by
    rw [hA]
    beta_reduce
    split_ifs
    exacts [(projC hG _).2, h₀.A_mem μ z]
  have hpm : ∀ v ∈ O, ∀ μ z, p v μ z ∈ G.lieC := fun v hv μ z => by
    rw [hp]
    beta_reduce
    split_ifs with hb
    · exact (G.lieCSubmodule hG).add_mem (h₀.p_mem μ z) ((G.lieCSubmodule hG).sub_mem ((hm v hv).1 _).2 ((hm v₀ hv₀).1 _).2)
    · exact h₀.p_mem μ z
  refine ⟨fun v => ⟨x₀.U, A v, x₀.K, x₀.ψ, p v, (φ v).2.1, (φ v).2.2⟩, ?_, ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, hAa, hpa, hr, hh, ?_⟩, ?_⟩
  · exact RepArgs.ext rfl hA₀ rfl rfl hp₀ h₀.eq_r.symm h₀.eq_h.symm
  · filter_upwards [hO.mem_nhds hv₀] with v hv
    exact ⟨hAm v, hpm v hv, (hm v hv).2.1, (hm v hv).2.2⟩
  · have h2 : ∀ᶠ v in 𝓝 v₀, ∀ b : bondsIn Y, b.1 ∈ bondsIn (Y ∩ W) → ‖Q b v - 1‖ < 1 ∧
        ∀ g ∈ G.complexified ⊔ G.carrier, (g : Mat) = Q b v → LogM (Q b v) ∈ G.lieC := by
      refine eventually_all.2 fun b => ?_
      by_cases hb : b.1 ∈ bondsIn (Y ∩ W)
      · have hcb := (hQa b).continuousAt
        have h3 := (hcb.eventually ((isOpen_lt (continuous_id.sub continuous_const).norm continuous_const).mem_nhds (h1 b hb))).and
          (hcb.eventually (p := fun M => ∀ g ∈ G.complexified ⊔ G.carrier, (g : Mat) = M → LogM M ∈ G.lieC) (by
            rw [hQ₀ b hb]
            exact GaugeGroup.eventually_logM_mem_lieC_nhds_exp G ((G.lieCSubmodule hG).smul_mem _ (h₀.A_mem _ _)) (h₀.small b.1 hb).le))
        exact h3.mono fun v hv _ => hv
      · exact Eventually.of_forall fun v hb' => absurd hb' hb
    have h4 : ∀ᶠ v in 𝓝 v₀, ∀ b ∈ bondsIn (Y ∩ W), ‖a • A v b.1 b.2‖ < 1 / 1024 := by
      refine (Filter.eventually_all_finset _).2 fun b hb => ?_
      have h5 : ContinuousAt (fun v => ‖a • A v b.1 b.2‖) v₀ :=
        ((continuousAt_pi.1 (continuousAt_pi.1 hAa.continuousAt b.1) b.2).const_smul a).norm
      exact h5.eventually_lt continuousAt_const (by rw [hA₀]; exact h₀.small b hb)
    filter_upwards [h2, h4, hO.mem_nhds hv₀] with v hv hv4 hvO
    refine ⟨h₀.U_mem, hAm v, h₀.K_mem, h₀.ψ_mem, hpm v hvO, h₀.skew, hv4, fun b hb => Units.ext ?_, fun b hb hi => ?_, rfl, rfl⟩
    · have h3 : LogM (Q b v) ∈ G.lieC := (hv b hb).2 _ (Subgroup.mul_mem _ (Subgroup.mem_sup_left ((hm v hvO).1 b).1)
        (Subgroup.mem_sup_right (G.carrier.inv_mem (h₀.U_mem _ _)))) (hQv b v).symm
      have h6 : A v b.1.1 b.1.2 = (Complex.I * a)⁻¹ • LogM (Q b v) := by
        rw [hA]
        exact (dite_eq_left ⟨b.2, hb⟩).trans (projC_of_mem hG ((G.lieCSubmodule hG).smul_mem _ h3))
      show _ = ((expU (Complex.I • (a • A v b.1.1 b.1.2)) * x₀.U b.1.1 b.1.2 : GLN) : Mat)
      rw [h6, smul_smul, smul_smul, mul_inv_cancel₀ ha0, one_smul, Units.val_mul, expU_val, exp_LogM (hv b hb).1, hQv, ← Units.val_mul,
        inv_mul_cancel_right]
    · have h6 : p v b.1.1 b.1.2 = x₀.p b.1.1 b.1.2 + ((φ v).1.J b - (φ v₀).1.J b) := by
        rw [hp]
        exact dite_eq_left b.2
      show _ = (Ds2 a x₀.U x₀.K + D0 a x₀.U x₀.ψ) b.1.1 b.1.2 + p v b.1.1 b.1.2
      rw [h6, h₀.eq_J b hb hi]
      show _ = (Ds2 a x₀.U x₀.K + D0 a x₀.U x₀.ψ) b.1.1 b.1.2 + (x₀.p b.1.1 b.1.2 + ((φ v).1.J b - ((Ds2 a x₀.U x₀.K + D0 a x₀.U x₀.ψ) b.1.1 b.1.2 + x₀.p b.1.1 b.1.2)))
      abel

end RepArgs

section Part

variable (G Y W) in
/-- The arguments which have a representative with the conditions `C`. -/
def repDat (C : ScaleForms N n → P → RepArgs N n j → Prop) (a : ℂ) (F : ScaleForms N n) (p : P) : Set (BdArgs N n j Y) :=
  {t | ∃ x : RepArgs N n j, x.Represents G a W t ∧ C F p x}

open Classical in
variable (G Y W) in
/-- The value at a representative with the conditions `C`. -/
def repVal (C : ScaleForms N n → P → RepArgs N n j → Prop) (vl : ScaleForms N n → P → RepArgs N n j → ℂ) (a : ℂ) (F : ScaleForms N n) (p : P)
    (t : BdArgs N n j Y) : ℂ := if h : ∃ x : RepArgs N n j, x.Represents G a W t ∧ C F p x then vl F p h.choose else 0

variable {C : ScaleForms N n → P → RepArgs N n j → Prop} {vl : ScaleForms N n → P → RepArgs N n j → ℂ} {a : ℂ} {Rb : Fin j → Set (Fin 4 × Site n)}
  {A : Finset (Site n)} {b : ℝ}

variable (G Y W C vl a Rb A) in
/-- **Two representatives of the same arguments give the same value**, up to a gauge transformation `u` with values in `G`, at real arguments, and a rotation `s`
with values in `G` which keeps the fluctuation fields and is `1` at the sites of `A`. -/
def IsRepInvariant : Prop :=
  ∀ F p (t t' : BdArgs N n j Y) (x x' : RepArgs N n j) (u s : Site n → GLN), x.Represents G a W t → x'.Represents G a W t' → C F p x → C F p x' →
    (∀ z, u z ∈ G.carrier) → (∀ z, s z ∈ G.carrier) → (u = 1 ∨ t.Real G ∧ ∀ i μ z, F i μ z ∈ G.lie) →
      (∀ i, 1 ≤ i → i ≤ j → ∀ μ, ∀ z ∈ Y, Ad (s z) (F i μ z) = F i μ z) → (∀ z ∈ A, s z = 1) →
        BdArgs.Agree W Rb (t.1.gauge u, u * t.2.1 * s, adForms u t.2.2) t' → vl F p x' = vl F p x

theorem repVal_eq (hinv : IsRepInvariant G Y W C vl a Rb A) {F : ScaleForms N n} {p : P} {t : BdArgs N n j Y} {x : RepArgs N n j} (hx : x.Represents G a W t)
    (hC : C F p x) : repVal G Y W C vl a F p t = vl F p x := by
  have h : ∃ x : RepArgs N n j, x.Represents G a W t ∧ C F p x := ⟨x, hx, hC⟩
  refine (dite_eq_left h).trans (hinv F p t t x h.choose 1 1 hx h.choose_spec.1 hC h.choose_spec.2 (fun _ => G.carrier.one_mem) (fun _ => G.carrier.one_mem)
    (.inl rfl) (fun _ _ _ _ _ _ => Ad_one _) (fun _ _ => rfl) ?_)
  have e : ((t.1.gauge 1, 1 * t.2.1 * 1, adForms 1 t.2.2) : BdArgs N n j Y) = t := by
    rw [mul_one]
    exact BdArgs.gauge_one t
  rw [e]
  exact .refl t

/-- **A part from its values on the representatives** (see the module documentation). -/
theorem isReadPart_ofReps [NeZero N] (hG : G.LieInput) (hGc : IsClosed G.mats) (ha : a ≠ 0)
    (hloc : ∀ F p {m : ℕ} (v₀ : Fin m → ℂ) (x : (Fin m → ℂ) → RepArgs N n j) (t : BdArgs N n j Y), RepArgs.IsFamilyAt G x v₀ → (x v₀).Represents G a W t →
      C F p (x v₀) → (∀ᶠ v in 𝓝 v₀, C F p (x v)) ∧ AnalyticAt ℂ (fun v => vl F p (x v)) v₀)
    (hinv : IsRepInvariant G Y W C vl a Rb A) (hb : ∀ F p (t : BdArgs N n j Y) (x : RepArgs N n j), x.Represents G a W t → C F p x → ‖vl F p x‖ ≤ b) :
    IsReadPart G W Rb A (repDat G Y W C a) (repVal G Y W C vl a) b where
  holo F p φ _ hφ hm v₀ hv₀ := by
    obtain ⟨x₀, h₀, hC₀⟩ := (hm hv₀).1
    obtain ⟨x, hx₀, hxf, hxr⟩ := RepArgs.exists_family hG hGc ha φ.isOpen_domain hφ (fun v hv => (hm hv).2) hv₀ h₀
    obtain ⟨h1, h2⟩ := hloc F p v₀ x (φ.toFun v₀) hxf (hx₀ ▸ h₀) (hx₀ ▸ hC₀)
    refine (h2.differentiableAt.congr_of_eventuallyEq ?_).differentiableWithinAt
    filter_upwards [h1, hxr] with v h3 h4
    exact repVal_eq hinv h4 h3
  gauge F p hF t ht hr u hu t' ht' h := by
    obtain ⟨x, hx, hC⟩ := ht
    obtain ⟨x', hx', hC'⟩ := ht'
    rw [repVal_eq hinv hx hC, repVal_eq hinv hx' hC']
    refine hinv F p t t' x x' u 1 hx hx' hC hC' hu (fun _ => G.carrier.one_mem) (.inr ⟨hr, hF⟩) (fun _ _ _ _ _ _ => Ad_one _) (fun _ _ => rfl) ?_
    rw [mul_one]
    exact h
  rotated F p q r s h hs ht ht' h1 h2 := by
    obtain ⟨x, hx, hC⟩ := ht
    obtain ⟨x', hx', hC'⟩ := ht'
    rw [repVal_eq hinv hx hC, repVal_eq hinv hx' hC']
    refine hinv F p (q, r, h) (q, r * s, h) x x' 1 s hx hx' hC hC' (fun _ => G.carrier.one_mem) hs (.inl rfl) h1 h2 ?_
    have e : ((q.gauge 1, 1 * r * s, adForms 1 h) : BdArgs N n j Y) = (q, r * s, h) := by
      rw [one_mul]
      exact Prod.ext (PairOn.gauge_one q) (Prod.ext rfl (congrArg (fun t => t.2.2) (BdArgs.gauge_one ((q, r, h) : BdArgs N n j Y))))
    rw [e]
    exact .refl _
  norm_le F p t ht := by
    obtain ⟨x, hx, hC⟩ := ht
    rw [repVal_eq hinv hx hC]
    exact hb F p t x hx hC

end Part

end CoreLean.WilsonLoop

end
