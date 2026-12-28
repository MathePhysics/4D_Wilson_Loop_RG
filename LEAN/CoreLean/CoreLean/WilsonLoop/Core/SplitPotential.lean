module

public import CoreLean.WilsonLoop.Core.ReadInner

@[expose] public section

/-!
# Potentials which are read through a splitting of the configuration

Core, `lem:component-weight`(iv), (v), and the proof of `thm:step-density`. The potentials of the weights are formed at a splitting `𝐔 = e^{ia₀A'}U` of the configuration of a
pair, at forms `(K, ψ, p)` for its second entry, and at two outer fields `φ` and `δ`.

* `SplitArgs`, `SplitArgs.Rel`: these data, and the relation of the data of two pairs which are transforms of each other on two sets of sites.
* `IsSplitPotential`: a function of the data which is holomorphic along families over one gauge field, has the same value at related data, and is bounded.
* `IsSplitPotential.add`, `.const_mul`, `.map`: the rules; `IsSplitPotential.schwarz`: the difference of the values at `φ + s₁δ` and `φ` is small if the values are bounded on a
  large disc of the line `φ + sδ`.
* `isReadPart_ofSplit`: such a function gives a part of a boundary term, at the outer field `σ(r, h)` of the rotation and the boundary field and at its difference `δ`.
-/

open Set

open scoped Classical Matrix Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SeqDom SequenceAverages SequenceIndex WalkBridge WalkLocal PartitionUnity MultiscaleAverages
  RetainedGauge RetainedUnit SequenceOperators CompressedInverse ConcretePairing RetainedSmallField Contracted Contracted.Grid GridMaps WalkFamilies
  WalkFamilies.ActStep

variable {N j : ℕ} [NeZero N]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

variable (N) in
/-- **The data of a potential**: a splitting `(U, A')`, the forms `(K, ψ, p)`, and two outer fields. -/
@[ext] structure SplitArgs (T : SeqDom) where
  U : Config N (SequenceAverages.N0 T)
  A : Form1 N (SequenceAverages.N0 T)
  K : Form2 N (SequenceAverages.N0 T)
  ψ : Form0 N (SequenceAverages.N0 T)
  p : Form1 N (SequenceAverages.N0 T)
  φ : LBond T → Matrix (Fin N) (Fin N) ℂ
  δ : LBond T → Matrix (Fin N) (Fin N) ℂ

variable {G : GaugeGroup N} {T : SeqDom}

namespace SplitArgs

/-- The configuration `e^{ia₀A'}U`. -/
def config (y : SplitArgs N T) : Config N (SequenceAverages.N0 T) := AverageHolo.moveC y.U (PairConcrete.aC T • y.A)

/-- The second entry `D^*_UK + D_Uψ + p`. -/
def current (y : SplitArgs N T) : Form1 N (SequenceAverages.N0 T) := Ds2 (PairConcrete.aC T) y.U y.K + D0 (PairConcrete.aC T) y.U y.ψ + y.p

/-- **The data of two pairs which are transforms of each other by `u`**: the configurations at the bonds of `D₁`, and the second entries at the interior bonds of `D₂` and the
fields at the bonds of `D₂`. -/
structure Rel (D₁ D₂ : Set (Site (SequenceAverages.N0 T))) (u : Site (SequenceAverages.N0 T) → GLN) (y y' : SplitArgs N T) : Prop where
  U : ∀ ν x, x ∈ D₁ → x + unit _ ν ∈ D₁ → y'.config ν x = (y.config.gauge u) ν x
  J : ∀ μ x, SupportCont.Six (LatticePaths.PlaqIn D₂) μ x → y'.current μ x = Ad (u x) (y.current μ x)
  φ : ∀ c : LBond T, WalkFamilies.cm c ∈ D₂ → y'.φ c = Ad (u (WalkFamilies.cm c)) (y.φ c)
  δ : ∀ c : LBond T, WalkFamilies.cm c ∈ D₂ → y'.δ c = Ad (u (WalkFamilies.cm c)) (y.δ c)

/-- **A holomorphic family of data** over one gauge field, with constant forms `K` and `ψ`. -/
structure IsHolo {Pr : Type} [NormedAddCommGroup Pr] [NormedSpace ℂ Pr] (O : Set Pr) (y : Pr → SplitArgs N T) : Prop where
  U_eq : ∀ l l', (y l).U = (y l').U
  A : ∀ l ∈ O, AnalyticAt ℂ (fun l => (y l).A) l
  K_eq : ∀ l l', (y l).K = (y l').K
  ψ_eq : ∀ l l', (y l).ψ = (y l').ψ
  p : ∀ l ∈ O, AnalyticAt ℂ (fun l => (y l).p) l
  φ : ∀ l ∈ O, AnalyticAt ℂ (fun l => (y l).φ) l
  δ : ∀ l ∈ O, AnalyticAt ℂ (fun l => (y l).δ) l

/-- The data with the field `φ + sδ`. -/
def line (s : ℂ) (y : SplitArgs N T) : SplitArgs N T := { y with φ := y.φ + s • y.δ }

omit [NeZero N] in
theorem Rel.line {D₁ D₂ : Set (Site (SequenceAverages.N0 T))} {u : Site (SequenceAverages.N0 T) → GLN} {y y' : SplitArgs N T} (h : y.Rel D₁ D₂ u y') (s : ℂ) :
    (y.line s).Rel D₁ D₂ u (y'.line s) := by
  refine ⟨h.U, h.J, fun c hc => ?_, h.δ⟩
  change y'.φ c + s • y'.δ c = Ad (u (WalkFamilies.cm c)) (y.φ c + s • y.δ c)
  rw [h.φ c hc, h.δ c hc, Ad_add, Ad_smul]

omit [NeZero N] in
theorem IsHolo.line {Pr : Type} [NormedAddCommGroup Pr] [NormedSpace ℂ Pr] {O : Set Pr} {y : Pr → SplitArgs N T} (h : IsHolo O y) (s : ℂ) : IsHolo O fun l => (y l).line s :=
  ⟨h.U_eq, h.A, h.K_eq, h.ψ_eq, h.p, fun l hl => (h.φ l hl).fun_add (analyticAt_const.fun_smul (h.δ l hl)), h.δ⟩

/-- The representative with these data, without rotation and boundary fields. -/
def rep (y : SplitArgs N T) : RepArgs N (SequenceAverages.N0 T) 0 := ⟨y.U, y.A, y.K, y.ψ, y.p, 1, fun i => i.elim0⟩

/-- The quadruple of the data (`RepArgs.quad`). -/
def quad (y : SplitArgs N T) : Quad T N := y.rep.quad

theorem quad_J (y : SplitArgs N T) (μ : Fin 4) (x : Site (SequenceAverages.N0 T)) : y.quad.J μ x = y.current μ x := y.rep.quad_J μ x

variable (G) in
/-- **The forms of the data**: a gauge field with values in `G`, and forms with values in `𝔤^c`. -/
structure IsForms (y : SplitArgs N T) : Prop where
  U : ∀ μ x, y.U μ x ∈ G.carrier
  A : ∀ μ x, y.A μ x ∈ G.lieC
  K : ∀ μ ν x, y.K μ ν x ∈ G.lieC
  ψ : ∀ x, y.ψ x ∈ G.lieC
  p : ∀ μ x, y.p μ x ∈ G.lieC
  skew : ∀ μ ν x, y.K ν μ x = -y.K μ ν x

omit [NeZero N] in
theorem IsForms.isBase {y : SplitArgs N T} (h : y.IsForms G) : y.rep.IsBase G := ⟨h.U, h.K, h.ψ, h.skew, fun _ => one_mem _⟩

theorem IsForms.vOk {y : SplitArgs N T} (hG : G.LieInput) (hle : G.carrier ≤ G.complexified) (h : y.IsForms G) : VOk G y.quad :=
  RepArgs.vOk_quad hG hle h.isBase ⟨h.A, h.p⟩

/-- **The quadruples of a holomorphic family have holomorphic coordinates.** -/
theorem IsHolo.exists_quadCoord (hG : G.LieInput) (hle : G.carrier ≤ G.complexified) {Pr : Type} [NormedAddCommGroup Pr] [NormedSpace ℂ Pr] {O : Set Pr} (hO : IsOpen O)
    {y : Pr → SplitArgs N T} (h : IsHolo O y) (hf : ∀ l ∈ O, (y l).IsForms G) {l₀ : Pr} (hl₀ : l₀ ∈ O) :
    ∃ w : Pr → QuadCoord hG (S := T), AnalyticAt ℂ w l₀ ∧ ∀ᶠ l in 𝓝 l₀, WalkFamilies.pt hG (y l₀).U (w l) = (y l).quad := by
  let z : Pr → RepCoords hG (SequenceAverages.N0 T) 0 := fun l => (fun μ x => WalkFamilies.projC hG ((y l).A μ x), fun μ x => WalkFamilies.projC hG ((y l).p μ x), 0, 0)
  have hz : AnalyticAt ℂ z l₀ := by
    refine AnalyticAt.prod (AnalyticAt.pi fun μ => AnalyticAt.pi fun x => ?_) (AnalyticAt.prod (AnalyticAt.pi fun μ => AnalyticAt.pi fun x => ?_) (analyticAt_const.prod analyticAt_const))
    · exact ((WalkFamilies.projC hG).analyticAt _).comp (analyticAt_pi_iff.1 (analyticAt_pi_iff.1 (h.A l₀ hl₀) μ) x)
    · exact ((WalkFamilies.projC hG).analyticAt _).comp (analyticAt_pi_iff.1 (analyticAt_pi_iff.1 (h.p l₀ hl₀) μ) x)
  have he : ∀ l ∈ O, ((y l₀).rep.ofCoords (z l)).quad = (y l).quad := fun l hl => by
    have h1 : (y l₀).rep.ofCoords (z l) = (y l).rep := by
      refine RepArgs.ext (h.U_eq _ _) (funext fun μ => funext fun x => WalkFamilies.projC_of_mem hG ((hf l hl).A μ x)) (h.K_eq _ _) (h.ψ_eq _ _)
        (funext fun μ => funext fun x => WalkFamilies.projC_of_mem hG ((hf l hl).p μ x)) (funext fun x => ?_) (funext fun i => i.elim0)
      change expU (((0 : Site (SequenceAverages.N0 T) → G.lieCSubmodule hG) x : G.lieCSubmodule hG) : Mat) * (1 : GLN) = 1
      rw [Pi.zero_apply, Submodule.coe_zero, expU_zero, mul_one]
    rw [h1]
    rfl
  refine ⟨fun l => ((y l₀).rep.ofCoords (z l)).quadCoord hG, AnalyticAt.comp_of_eq (g := fun z => ((y l₀).rep.ofCoords z).quadCoord hG) (f := z) (RepArgs.analyticAt_quadCoord (z l₀)) hz rfl, ?_⟩
  filter_upwards [hO.mem_nhds hl₀] with l hl
  exact (RepArgs.pt_quadCoord hG hle ((hf l₀ hl₀).isBase.ofCoords (z l)) (RepArgs.lieForms_ofCoords (z l))).trans (he l hl)

end SplitArgs

variable (G) in
/-- **A potential which is read through a splitting** (see the module documentation). -/
structure IsSplitPotential (D₁ D₂ : Set (Site (SequenceAverages.N0 T))) (𝒟 : Set (SplitArgs N T)) (V : SplitArgs N T → ℂ) (b : ℝ) : Prop where
  holo : ∀ {Pr : Type} [NormedAddCommGroup Pr] [NormedSpace ℂ Pr] {O : Set Pr}, IsOpen O → ∀ y : Pr → SplitArgs N T, SplitArgs.IsHolo O y → (∀ l ∈ O, y l ∈ 𝒟) →
    ∀ l ∈ O, AnalyticAt ℂ (fun l => V (y l)) l
  rel : ∀ y ∈ 𝒟, ∀ y' ∈ 𝒟, ∀ u : Site (SequenceAverages.N0 T) → (Matrix (Fin N) (Fin N) ℂ)ˣ, (∀ x, u x ∈ G.carrier) → y.Rel D₁ D₂ u y' → V y' = V y
  norm_le : ∀ y ∈ 𝒟, ‖V y‖ ≤ b

namespace IsSplitPotential

variable {D₁ D₂ : Set (Site (SequenceAverages.N0 T))} {𝒟 𝒟' : Set (SplitArgs N T)} {V V' : SplitArgs N T → ℂ} {b b' : ℝ}

omit [NeZero N] in
theorem mono (h : IsSplitPotential G D₁ D₂ 𝒟 V b) (h𝒟 : 𝒟' ⊆ 𝒟) (hb : b ≤ b') : IsSplitPotential G D₁ D₂ 𝒟' V b' :=
  ⟨fun hO y hy hm => h.holo hO y hy fun l hl => h𝒟 (hm l hl), fun y hy y' hy' => h.rel y (h𝒟 hy) y' (h𝒟 hy'), fun y hy => (h.norm_le y (h𝒟 hy)).trans hb⟩

omit [NeZero N] in
/-- The two sets on which the data are compared may be enlarged. -/
theorem mono_sets {D₁' D₂' : Set (Site (SequenceAverages.N0 T))} (h : IsSplitPotential G D₁ D₂ 𝒟 V b) (h₁ : D₁ ⊆ D₁') (h₂ : D₂ ⊆ D₂') : IsSplitPotential G D₁' D₂' 𝒟 V b :=
  ⟨h.holo, fun y hy y' hy' u hu hr => h.rel y hy y' hy' u hu ⟨fun ν x h1 h2 => hr.U ν x (h₁ h1) (h₁ h2),
    fun μ x hx => hr.J μ x fun ν hν => ⟨⟨h₂ (hx ν hν).1.1, h₂ (hx ν hν).1.2.1, h₂ (hx ν hν).1.2.2.1, h₂ (hx ν hν).1.2.2.2⟩,
      ⟨h₂ (hx ν hν).2.1, h₂ (hx ν hν).2.2.1, h₂ (hx ν hν).2.2.2.1, h₂ (hx ν hν).2.2.2.2⟩⟩, fun c hc => hr.φ c (h₂ hc), fun c hc => hr.δ c (h₂ hc)⟩, h.norm_le⟩

omit [NeZero N] in
theorem add (h : IsSplitPotential G D₁ D₂ 𝒟 V b) (h' : IsSplitPotential G D₁ D₂ 𝒟 V' b') : IsSplitPotential G D₁ D₂ 𝒟 (fun y => V y + V' y) (b + b') :=
  ⟨fun hO y hy hm l hl => (h.holo hO y hy hm l hl).fun_add (h'.holo hO y hy hm l hl), fun y hy y' hy' u hu hr => congrArg₂ (· + ·) (h.rel y hy y' hy' u hu hr) (h'.rel y hy y' hy' u hu hr),
    fun y hy => (norm_add_le _ _).trans (add_le_add (h.norm_le y hy) (h'.norm_le y hy))⟩

omit [NeZero N] in
theorem const_mul (h : IsSplitPotential G D₁ D₂ 𝒟 V b) (c : ℂ) : IsSplitPotential G D₁ D₂ 𝒟 (fun y => c * V y) (‖c‖ * b) :=
  ⟨fun hO y hy hm l hl => analyticAt_const.fun_mul (h.holo hO y hy hm l hl), fun y hy y' hy' u hu hr => congrArg (c * ·) (h.rel y hy y' hy' u hu hr),
    fun y hy => (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left (h.norm_le y hy) (norm_nonneg _))⟩

omit [NeZero N] in
/-- The value at the field `φ + sδ`. -/
theorem line (h : IsSplitPotential G D₁ D₂ 𝒟 V b) (s : ℂ) : IsSplitPotential G D₁ D₂ {y | y.line s ∈ 𝒟} (fun y => V (y.line s)) b :=
  ⟨fun hO y hy hm l hl => h.holo hO _ (hy.line s) hm l hl, fun y hy y' hy' u hu hr => h.rel _ hy _ hy' u hu (hr.line s), fun y hy => h.norm_le _ hy⟩

omit [NeZero N] in
/-- **The difference of the values at `φ + s₁δ` and `φ`**: it is at most `2b|s₁|/ρ` if the line `φ + sδ` stays in the domain for `|s| < ρ` (the lemma of Schwarz). -/
theorem schwarz (h : IsSplitPotential G D₁ D₂ 𝒟 V b) {ρ : ℝ} {s₁ : ℂ} (hs₁ : ‖s₁‖ < ρ) :
    IsSplitPotential G D₁ D₂ {y | ∀ s : ℂ, ‖s‖ < ρ → y.line s ∈ 𝒟} (fun y => V (y.line s₁) - V (y.line 0)) (2 * b / ρ * ‖s₁‖) := by
  have hρ : 0 < ρ := (norm_nonneg _).trans_lt hs₁
  have h0 : ‖(0 : ℂ)‖ < ρ := by rwa [norm_zero]
  have h1 := h.line s₁
  have h2 := h.line 0
  refine ⟨fun hO y hy hm l hl => (h1.holo hO y hy (fun l hl => hm l hl s₁ hs₁) l hl).fun_sub (h2.holo hO y hy (fun l hl => hm l hl 0 h0) l hl),
    fun y hy y' hy' u hu hr => congrArg₂ (· - ·) (h1.rel y (hy s₁ hs₁) y' (hy' s₁ hs₁) u hu hr) (h2.rel y (hy 0 h0) y' (hy' 0 h0) u hu hr), fun y hy => ?_⟩
  let f : ℂ → ℂ := fun s => V (y.line s)
  have hf : ∀ s ∈ Metric.ball (0 : ℂ) ρ, AnalyticAt ℂ f s := h.holo Metric.isOpen_ball (fun s => y.line s)
    ⟨fun _ _ => rfl, fun _ _ => analyticAt_const, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => analyticAt_const,
      fun s _ => analyticAt_const.fun_add (analyticAt_id.fun_smul analyticAt_const), fun _ _ => analyticAt_const⟩ fun s hs => hy s (mem_ball_zero_iff.1 hs)
  have hb : ∀ s ∈ Metric.ball (0 : ℂ) ρ, ‖f s‖ ≤ b := fun s hs => h.norm_le _ (hy s (mem_ball_zero_iff.1 hs))
  have hm : MapsTo f (Metric.ball 0 ρ) (Metric.closedBall (f 0) (2 * b)) := fun s hs => by
    rw [mem_closedBall_iff_norm]
    exact (norm_sub_le _ _).trans ((add_le_add (hb s hs) (hb 0 (Metric.mem_ball_self hρ))).trans_eq (two_mul b).symm)
  have h3 := Complex.dist_le_div_mul_dist_of_mapsTo_ball (fun s hs => (hf s hs).differentiableAt.differentiableWithinAt) hm (mem_ball_zero_iff.2 hs₁)
  rwa [dist_eq_norm, dist_zero_right] at h3

end IsSplitPotential

/-! ### The part of a boundary term -/

set_option hygiene false in
local notation "TT" => walkSeq S n mw hmw hC

variable {hG : G.LieInput} {rM : ℝ} {F : ActNums} {S : SeqDom} {n : ℕ} {hj : n + 1 ≤ S.k}
  {mw : ℕ} {hmw : mw ≤ (oldSeq S n).mM} {hC : RetainedBaseCells (oldSeq S n) mw} {γ CD : ℝ}
  {ΩD : Set (Tor (ellT S.L S.mT))} [Fact (S.IsWide ΩD)] (A : ActStep hG rM F hj hmw hC ΩD γ CD)

variable (hG hmw hC) in
/-- **The field `δ = σ(r, h) - Ad_r A'`** as a function on the bonds of the scale `n`. -/
def RepArgs.deltaFd (g ϑ : ℝ) (Sc Tc Bo : Set (Bd S n)) (i : Fin j) (f : ScaleForms N (SequenceAverages.N0 (TT))) (x : RepArgs N (SequenceAverages.N0 (TT)) j) : Fd N S n := fun μ y =>
  if (μ, y) ∈ Bo then x.deltaAt hG g ϑ Sc Tc i f (μ, y) (fineRec hmw hC (μ, y)) else 0

section Lif

/-- The lift of a field at a bond of the layers is its value at one bond of the scale `n`, or zero. -/
theorem lif_cases (c : LBond (TT)) : (∃ b : Bd S n, key S n b = c.1 ∧ ∀ B : Fd N S n, A.lif B c = B b.1 b.2) ∨ ∀ B : Fd N S n, A.lif B c = 0 := by
  by_cases hk : ∃ b : Bd S n, key S n b = c.1
  · obtain ⟨b, hb⟩ := hk
    exact Or.inl ⟨b, hb, fun B => A.lif_of_key _ hb⟩
  · exact Or.inr fun B => Finset.sum_eq_zero fun b _ => ite_eq_right fun hb => hk ⟨b, hb⟩

/-- A holomorphic family of fields has a holomorphic lift. -/
theorem analyticAt_lif {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] {B : V → Fd N S n} {v₀ : V} (hB : ∀ b : Bd S n, AnalyticAt ℂ (fun v => B v b.1 b.2) v₀) :
    AnalyticAt ℂ (fun v => A.lif (B v)) v₀ := by
  refine analyticAt_pi_iff.2 fun c => ?_
  rcases lif_cases (N := N) A c with ⟨b, -, h⟩ | h
  · exact (hB b).congr (Filter.Eventually.of_forall fun v => (h (B v)).symm)
  · exact (analyticAt_const (v := (0 : Mat))).congr (Filter.Eventually.of_forall fun v => (h (B v)).symm)

variable {g ϑ : ℝ} {Sc Tc Bo : Set (Bd S n)} {i : Fin j} {f : ScaleForms N (SequenceAverages.N0 (TT))} {x x' : RepArgs N (SequenceAverages.N0 (TT)) j}
  {Y D : Finset (Site (SequenceAverages.N0 (TT)))} {Rb : Fin j → Set (Fin 4 × Site (SequenceAverages.N0 (TT)))}
  {u s : Site (SequenceAverages.N0 (TT)) → (Matrix (Fin N) (Fin N) ℂ)ˣ}

/-- **The field `δ` is transformed by `Ad_u`** on every set of sites on which the pairs are related. -/
theorem lif_deltaFd_of_rel (h : x.Rel (PairConcrete.aC (TT)) Y D Rb u s x') (hs : ∀ y, s y ∈ G.carrier) (hF : ∀ b ∈ Bo, f (i + 1) b.1 (fineRec hmw hC b).2 ∈ G.lie)
    (hsF : ∀ μ, ∀ y ∈ Y, Ad (s y) (f (i + 1) μ y) = f (i + 1) μ y) {D' : Set (Site (SequenceAverages.N0 (TT)))} (hY : ∀ y ∈ D', y ∈ Y)
    (hR : ∀ b ∈ Bo, b ∈ Sc → (fineRec hmw hC b).2 ∈ D' → fineRec hmw hC b ∈ Rb i) {c : LBond (TT)} (hc : WalkFamilies.cm c ∈ D') :
    A.lif (x'.deltaFd hG hmw hC g ϑ Sc Tc Bo i f) c = Ad (u (WalkFamilies.cm c)) (A.lif (x.deltaFd hG hmw hC g ϑ Sc Tc Bo i f) c) := by
  rcases lif_cases (N := N) A c with ⟨b, hb, h0⟩ | h0
  · have h1 := cm_of_key hj hb
    rw [h0, h0]
    by_cases hbo : b ∈ Bo
    · have hy : (fineRec hmw hC b).2 ∈ D' := by
        show SFCov.ups (hS S) S.mT S.k n b.2 ∈ D'
        exact h1 ▸ hc
      have e1 : ∀ x : RepArgs N (SequenceAverages.N0 (TT)) j, x.deltaFd hG hmw hC g ϑ Sc Tc Bo i f b.1 b.2 = x.deltaAt hG g ϑ Sc Tc i f b (fineRec hmw hC b) :=
        fun x => ite_eq_left hbo
      rw [e1, e1, h1]
      exact h.deltaAt (hs _) (hF b hbo) (hsF b.1 _ (hY _ hy)) (hY _ hy) fun hSc => hR b hbo hSc hy
    · have e1 : ∀ x : RepArgs N (SequenceAverages.N0 (TT)) j, x.deltaFd hG hmw hC g ϑ Sc Tc Bo i f b.1 b.2 = 0 := fun x => ite_eq_right hbo
      rw [e1, e1]
      exact (map_zero (RelativeAverage.AdL _)).symm
  · rw [h0, h0]
    exact (map_zero (RelativeAverage.AdL _)).symm

end Lif

section Part

variable {P : Type*} (g ϑ : ℝ) (Sc Tc Bo : Set (Bd S n)) (i : Fin j)

/-- The data of a potential at the arguments of a boundary term. -/
def RepArgs.splitArgs (f : ScaleForms N (SequenceAverages.N0 (TT))) (x : RepArgs N (SequenceAverages.N0 (TT)) j) : SplitArgs N (TT) where
  U := x.U
  A := x.A
  K := x.K
  ψ := x.ψ
  p := x.p
  φ := A.lif (x.outerFd hG hmw hC g ϑ Sc Tc Bo i f)
  δ := A.lif (x.deltaFd hG hmw hC g ϑ Sc Tc Bo i f)

variable (𝒟 : ScaleForms N (SequenceAverages.N0 (TT)) → P → Set (SplitArgs N (TT)))

/-- **The systems of a potential which is read through a splitting**: an open set of parameters at which the data is in the domain and the outer fields are small. -/
structure SplitSys (f : ScaleForms N (SequenceAverages.N0 (TT))) (p : P) (x₀ : RepArgs N (SequenceAverages.N0 (TT)) j) (O : Set (RepCoords hG (SequenceAverages.N0 (TT)) j)) : Prop where
  small : ∀ z ∈ O, ∀ b ∈ Bo, (x₀.ofCoords z).SmallAt hG g i f (fineRec hmw hC b)
  mem : ∀ z ∈ O, (x₀.ofCoords z).splitArgs A g ϑ Sc Tc Bo i f ∈ 𝒟 f p

variable (V : ScaleForms N (SequenceAverages.N0 (TT)) → P → SplitArgs N (TT) → ℂ)

variable {A g ϑ Sc Tc Bo i 𝒟}

/-- The value of a potential in a system. -/
def splitSysE (f : ScaleForms N (SequenceAverages.N0 (TT))) (p : P) (x₀ : RepArgs N (SequenceAverages.N0 (TT)) j) (O : Set (RepCoords hG (SequenceAverages.N0 (TT)) j))
    (_ : SplitSys A g ϑ Sc Tc Bo i 𝒟 f p x₀ O) (z : RepCoords hG (SequenceAverages.N0 (TT)) j) : ℂ := V f p ((x₀.ofCoords z).splitArgs A g ϑ Sc Tc Bo i f)

variable {V}

/-- **A potential which is read through a splitting is a part of a boundary term** (see the module documentation). -/
theorem isReadPart_ofSplit (hGc : IsClosed G.mats) (hg : 0 < g) {D₁ D₂ : Set (Site (SequenceAverages.N0 (TT)))} {b : ℝ}
    (hV : ∀ f p, IsSplitPotential G D₁ D₂ (𝒟 f p) (V f p) b) {Y W : Finset (Site (SequenceAverages.N0 (TT)))} {Rb : Fin j → Set (Fin 4 × Site (SequenceAverages.N0 (TT)))}
    {An : Finset (Site (SequenceAverages.N0 (TT)))} (hD₁ : ∀ y ∈ D₁, y ∈ Y ∩ W) (hD₂ : ∀ y ∈ D₂, y ∈ Y ∩ W)
    (hR : ∀ b ∈ Bo, b ∈ Sc → (fineRec hmw hC b).2 ∈ D₂ → fineRec hmw hC b ∈ Rb i) :
    IsReadPart (Y := Y) (P := P) G W Rb An (sysDat G Y W (SplitSys A g ϑ Sc Tc Bo i 𝒟) (PairConcrete.aC (TT)))
      (sysPart G Y W (SplitSys A g ϑ Sc Tc Bo i 𝒟) (PairConcrete.aC (TT)) (splitSysE V)) b ∧
      HasSystemValues G Y W (SplitSys A g ϑ Sc Tc Bo i 𝒟) (PairConcrete.aC (TT)) (splitSysE V) := by
  refine isReadPart_ofSystems hGc (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos _).ne') (fun f p x₀ O h hO h₀ => ?_) ?_
    fun f p x₀ O h hO h₀ z hz => (hV f p).norm_le _ (h.mem z hz)
  · -- the holomorphy
    refine (hV f p).holo hO (fun z => (x₀.ofCoords z).splitArgs A g ϑ Sc Tc Bo i f) ⟨fun _ _ => rfl, fun z₀ _ => ?_, fun _ _ => rfl, fun _ _ => rfl,
      fun z₀ _ => ?_, fun z₀ hz₀ => analyticAt_lif A fun b => ?_, fun z₀ hz₀ => analyticAt_lif A fun b => ?_⟩ h.mem
    · have hA0 : AnalyticAt ℂ (fun z : RepCoords hG (SequenceAverages.N0 (TT)) j => z.1) z₀ := analyticAt_fst
      exact AnalyticAt.pi fun μ => AnalyticAt.pi fun y => ((G.lieCSubmodule hG).subtypeL.analyticAt _).comp (analyticAt_pi_iff.1 (analyticAt_pi_iff.1 hA0 μ) y)
    · have hp0 : AnalyticAt ℂ (fun z : RepCoords hG (SequenceAverages.N0 (TT)) j => z.2.1) z₀ := analyticAt_fst.comp analyticAt_snd
      exact AnalyticAt.pi fun μ => AnalyticAt.pi fun y => ((G.lieCSubmodule hG).subtypeL.analyticAt _).comp (analyticAt_pi_iff.1 (analyticAt_pi_iff.1 hp0 μ) y)
    · by_cases hb : b ∈ Bo
      · exact (RepArgs.analyticAt_outerAt hg (h.small z₀ hz₀ b hb)).congr (Filter.Eventually.of_forall fun z => (ite_eq_left hb).symm)
      · exact (analyticAt_const (v := (0 : Mat))).congr (Filter.Eventually.of_forall fun z => (ite_eq_right hb).symm)
    · by_cases hb : b ∈ Bo
      · exact (RepArgs.analyticAt_deltaAt hg (h.small z₀ hz₀ b hb)).congr (Filter.Eventually.of_forall fun z => (ite_eq_left hb).symm)
      · exact (analyticAt_const (v := (0 : Mat))).congr (Filter.Eventually.of_forall fun z => (ite_eq_right hb).symm)
  · -- the invariance
    intro f p x O h x' O' h' hO hO' hb hb' z hz z' hz' u s hu hs hr hF hs1 hrel
    have hY : ∀ y ∈ D₂, y ∈ Y := fun y hy => (Finset.mem_inter.1 (hD₂ y hy)).1
    have hFm : ∀ b ∈ Bo, f (i + 1) b.1 (fineRec hmw hC b).2 ∈ G.lie := fun b hbo => (h.small z hz b hbo).F_mem
    have hFs := hF (i + 1) (Nat.succ_le_succ (Nat.zero_le _)) i.2
    refine (hV f p).rel _ (h.mem z hz) _ (h'.mem z' hz') u hu ⟨fun ν y h1 h2 => hrel.quad_U (hD₁ y h1) (hD₁ _ h2), fun μ y hy => ?_,
      fun c hc => lif_outerFd_of_rel A hrel hs hFm hFs hY hR hc, fun c hc => lif_deltaFd_of_rel A hrel hs hFm hFs hY hR hc⟩
    have h1 := hrel.quad_J hD₂ μ y hy
    rw [RepArgs.quad_J, J_gauge] at h1
    exact h1.trans (congrArg (Ad (u y)) (RepArgs.quad_J _ μ y))

end Part

end CoreLean.WilsonLoop

end
