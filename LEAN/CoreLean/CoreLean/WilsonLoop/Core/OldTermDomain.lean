module

public import CoreLean.WilsonLoop.Core.RTermsLink
public import CoreLean.WilsonLoop.Core.PairPotentials
public import CoreLean.FieldBoundsCongr

@[expose] public section

/-!
# The domain of an old term near a pair

`thm:step-density`(iii) (Core, `BALABAN_CORE.tex`): the domain of a new term consists of the pairs over which every pair that the step forms lies in the
domain of the old term which is read at it. If the domains of the old terms are open, this condition holds in a neighbourhood of a pair as soon as it
holds at the pair, because the fields of the moves vary in a compact set.

* `IsOldTerm`: a term which is defined on an open set of pairs, reads the pair on its set, is bounded, and is holomorphic.
* `MovesInto`: the moved pairs over a pair, and over a family of pairs which joins it to real pairs (`BaseFam`), lie in the domain.
* `IsOldTerm.eventually_movesInto`: the condition holds for the forms near given forms.
* `IsOldTerm.pairFam`: the hypothesis on the term in `prop:r-potentials-pairs`(c).
-/

open Set Filter
open scoped Matrix.Norms.L2Operator NNReal Topology Matrix

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SeqDom SequenceAverages SequenceOperators RetainedGauge RetainedVariational PairConcrete LatticePaths
  SpaceStability MovedPlaquette RetainedSmallField

variable {N : ℕ} [NeZero N] {S : SeqDom} {G : GaugeGroup N} {hG : G.LieInput}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Cfg" => Config N (SequenceAverages.N0 S)
local notation "Forms" => Form1 N (SequenceAverages.N0 S)

/-! ### The moved pair as a function of the pair and the field -/

/-- The pair has its values in `G^c` and `𝔤^c`. -/
def IsComplexPair (G : GaugeGroup N) (q : Cfg × Forms) : Prop := ∀ μ x, q.1 μ x ∈ G.complexified ∧ q.2 μ x ∈ G.lieC

theorem IsComplexPair.pairMove {q : Cfg × Forms} (hq : IsComplexPair G q) {H : Forms} (hH : ∀ ν x, H ν x ∈ G.lieC) :
    IsComplexPair G (pairMove hG q H) := fun μ x => by
  have h1 := expMul_mem (aC S) hG (fun μ x => (hq μ x).1) hH
  refine ⟨h1 μ x, ?_⟩
  show movedSecond S hG q.1 q.2 H 0 μ x ∈ G.lieC
  rw [movedSecond_zero]
  exact (G.lieCSubmodule hG).add_mem (hq μ x).2 ((G.lieCSubmodule hG).sub_mem (current_mem_lieC (aC S) hG h1 μ x)
    (current_mem_lieC (aC S) hG (fun μ x => (hq μ x).1) μ x))

/-- The moved pairs over two pairs which agree on a set agree on it. -/
theorem pairMove_agree {X : Set (Tor (ellT S.L S.mT))} {q q' : Cfg × Forms} (h1 : ∀ μ, ∀ x ∈ bondsOf (fineSet S X) μ, q.1 μ x = q'.1 μ x)
    (h2 : ∀ μ x, IsInteriorBond S (fineSet S X) μ x → q.2 μ x = q'.2 μ x) (H : Forms) :
    (∀ μ, ∀ x ∈ bondsOf (fineSet S X) μ, (pairMove hG q H).1 μ x = (pairMove hG q' H).1 μ x) ∧
      ∀ μ x, IsInteriorBond S (fineSet S X) μ x → (pairMove hG q H).2 μ x = (pairMove hG q' H).2 μ x := by
  have e1 : ∀ μ, ∀ x ∈ bondsOf (fineSet S X) μ, expMul (aC S) H q.1 μ x = expMul (aC S) H q'.1 μ x := fun μ x hx => by
    show expU _ * q.1 μ x = expU _ * q'.1 μ x
    rw [h1 μ x hx]
  refine ⟨e1, fun μ x hx => ?_⟩
  show movedSecond S hG q.1 q.2 H 0 μ x = movedSecond S hG q'.1 q'.2 H 0 μ x
  rw [movedSecond_zero, movedSecond_zero, h2 μ x hx, current_congr_interior hG e1 hx, current_congr_interior hG h1 hx]

section Analytic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {e₀ : E}

theorem analyticAt_pairMove {q : E → Cfg × Forms} {H : E → Forms} (h1 : ∀ μ x, AnalyticAt ℂ (fun e => ((q e).1 μ x : Mat)) e₀)
    (h2 : ∀ μ x, AnalyticAt ℂ (fun e => (q e).2 μ x) e₀) (h3 : ∀ μ x, AnalyticAt ℂ (fun e => H e μ x) e₀) :
    (∀ μ x, AnalyticAt ℂ (fun e => ((pairMove hG (q e) (H e)).1 μ x : Mat)) e₀) ∧
      ∀ μ x, AnalyticAt ℂ (fun e => (pairMove hG (q e) (H e)).2 μ x) e₀ := by
  have hc : ∀ μ x, AnalyticAt ℂ (fun e => ((expMul (aC S) (H e) (q e).1 μ x : (Mat)ˣ) : Mat)) e₀ := fun μ x => analyticAt_expMul (h3 μ x) (h1 μ x)
  refine ⟨hc, fun μ x => ?_⟩
  show AnalyticAt ℂ (fun e => movedSecond S hG (q e).1 (q e).2 (H e) 0 μ x) e₀
  simp only [movedSecond_zero]
  exact (h2 μ x).add ((analyticAt_pi_iff.1 (analyticAt_pi_iff.1 (analyticAt_current (aC S) hG hc) μ) x).sub
    (analyticAt_pi_iff.1 (analyticAt_pi_iff.1 (analyticAt_current (aC S) hG h1) μ) x))

/-- The pair of the forms `(A', K, ψ, p)` over a fixed gauge field depends analytically on the forms. -/
theorem analyticAt_forms {P : E → BaseForms N S} (V : Cfg) (hA : ∀ μ x, AnalyticAt ℂ (fun e => (P e).A μ x) e₀)
    (hK : ∀ μ ν x, AnalyticAt ℂ (fun e => (P e).K μ ν x) e₀) (hψ : ∀ x, AnalyticAt ℂ (fun e => (P e).ψ x) e₀)
    (hp : ∀ μ x, AnalyticAt ℂ (fun e => (P e).p μ x) e₀) :
    (∀ μ x, AnalyticAt ℂ (fun e => ((P e).cfg V μ x : Mat)) e₀) ∧ ∀ μ x, AnalyticAt ℂ (fun e => (P e).second V μ x) e₀ :=
  ⟨fun μ x => analyticAt_expMul (a := aC S) (A := fun e => (P e).A) (U := fun _ => V) (hA μ x) analyticAt_const, fun μ x => by
    have h1 := analyticAt_Ds2 (a := aC S) (U := fun _ => V) (K := fun e => (P e).K) (e := e₀) (fun _ _ => analyticAt_const) hK μ x
    have h2 := analyticAt_D0 (a := aC S) (U := fun _ => V) (ψ := fun e => (P e).ψ) (e := e₀) (μ := μ) (x := x) analyticAt_const hψ
    exact (h1.add h2).add (hp μ x)⟩

end Analytic

/-! ### The forms with values in `𝔤^c` -/

/-- The forms have their values in `𝔤^c`. -/
structure BaseForms.IsLieC (G : GaugeGroup N) (P : BaseForms N S) : Prop where
  A : ∀ μ x, P.A μ x ∈ G.lieC
  K : ∀ μ ν x, P.K μ ν x ∈ G.lieC
  ψ : ∀ x, P.ψ x ∈ G.lieC
  p : ∀ μ x, P.p μ x ∈ G.lieC

theorem BaseForms.IsLieC.isComplexPair (hG : G.LieInput) (hc : G.carrier ≤ G.complexified) {P : BaseForms N S} (h : P.IsLieC G) {V : Cfg}
    (hV : ∀ μ x, V μ x ∈ G.carrier) : IsComplexPair G (P.cfg V, P.second V) := fun μ x =>
  ⟨expMul_mem (aC S) hG (fun μ x => hc (hV μ x)) h.A μ x,
    (G.lieCSubmodule hG).add_mem ((G.lieCSubmodule hG).add_mem (Ds2_mem (aC S) hG (fun μ x => hc (hV μ x)) h.K μ x)
      (PairTerms.D0_mem_at hG (aC S) (fun μ x => hc (hV μ x)) (h.ψ _) (h.ψ _))) (h.p μ x)⟩

/-! ### The fields with bounded numbers -/

/-- The fields with numbers at most `h` form a closed set. -/
theorem isClosed_fieldBounds (X : Set (Tor (ellT S.L S.mT))) (j : ℕ) (U : Cfg) (β h : ℝ) :
    IsClosed {H : Forms | FieldBounds S X j U β h H} := by
  obtain ⟨C, hC, hb⟩ := exists_fieldBounds_le (N := N) S X j U β
  refine isClosed_of_closure_subset fun H hH => ?_
  have key : ∀ ε : ℝ, 0 < ε → FieldBounds S X j U β (h + ε) H := fun ε hε => by
    obtain ⟨H', h1, h2⟩ := Metric.mem_closure_iff.1 hH (ε / (C + 1)) (by positivity)
    have h3 : C * ‖H - H'‖ ≤ ε := by
      rw [← dist_eq_norm]
      have h4 := (lt_div_iff₀ (by positivity : 0 < C + 1)).1 h2
      linarith only [h4, dist_nonneg (x := H) (y := H')]
    have h5 := FieldBounds.add (h1 : FieldBounds S X j U β h H') ((hb (H - H')).mono_h h3)
    rwa [add_sub_cancel] at h5
  exact ⟨le_of_forall_pos_le_add fun ε hε => (key ε hε).sup, le_of_forall_pos_le_add fun ε hε => (key ε hε).grad,
    le_of_forall_pos_le_add fun ε hε => (key ε hε).holder⟩

/-! ### Old terms -/

/-- **A term of a density on the set `X`** with an open domain `𝔇` of pairs: domain and function read the configuration on the bonds of `X` and the second
entry at its interior bonds, and the function is bounded by `ϱ` and holomorphic. -/
structure IsOldTerm (G : GaugeGroup N) (X : Set (Tor (ellT S.L S.mT))) (𝔇 : Set (Cfg × Forms)) (f : Cfg × Forms → ℂ) (ϱ : ℝ) : Prop where
  congr : ∀ q q' : Cfg × Forms, (∀ μ, ∀ x ∈ bondsOf (fineSet S X) μ, q.1 μ x = q'.1 μ x) →
    (∀ μ x, IsInteriorBond S (fineSet S X) μ x → q.2 μ x = q'.2 μ x) → (q ∈ 𝔇 ↔ q' ∈ 𝔇)
  reads : ReadsOn X f
  bound : ∀ q ∈ 𝔇, ‖f q‖ ≤ ϱ
  /-- the domain is open in the set of the pairs with values in `G^c` and `𝔤^c` -/
  nhds : ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] {φ : V → Cfg × Forms} {v₀ : V},
    (∀ μ x, AnalyticAt ℂ (fun v => ((φ v).1 μ x : Mat)) v₀) → (∀ μ x, AnalyticAt ℂ (fun v => (φ v).2 μ x) v₀) → φ v₀ ∈ 𝔇 →
      (∀ᶠ v in 𝓝 v₀, IsComplexPair G (φ v)) → ∀ᶠ v in 𝓝 v₀, φ v ∈ 𝔇
  holo : ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V] {φ : V → Cfg × Forms} {v₀ : V},
    (∀ μ x, AnalyticAt ℂ (fun v => ((φ v).1 μ x : Mat)) v₀) → (∀ μ x, AnalyticAt ℂ (fun v => (φ v).2 μ x) v₀) →
      (∀ᶠ v in 𝓝 v₀, φ v ∈ 𝔇 ∧ IsComplexPair G (φ v)) → AnalyticAt ℂ (fun v => f (φ v)) v₀

/-- **The moved pairs over the forms `P`, and over a family of forms through `P`, lie in `𝔇`**, for the complex fields with numbers at most `t` (Core,
`thm:step-density`(iii), "throughout the family of Definition `def:other-terms`"). If `j < n`, stated here as `Qj`, the numbers of the family are less than
`t_b`. -/
def MovesInto (hG : G.LieInput) (X : Set (Tor (ellT S.L S.mT))) (n : ℕ) (β t : ℝ) (Qj : Prop) (tb : ℝ) (V : Cfg) (𝔇 : Set (Cfg × Forms))
    (P : BaseForms N S) : Prop :=
  ∃ (t₁ ε : ℝ) (Pf : ℂ → BaseForms N S), (Qj → t₁ < tb) ∧ BaseFam G S X n β t₁ V P ε Pf ∧
    ∀ z ∈ segNhd ε, ∀ H : Forms, (∀ ν x, H ν x ∈ G.lieC) → FieldBounds S X n V β t H → pairMove hG ((Pf z).cfg V, (Pf z).second V) H ∈ 𝔇

theorem BaseNums.isLieC {X : Set (Tor (ellT S.L S.mT))} {n : ℕ} {β t : ℝ} {V : Cfg} {P : BaseForms N S} (h : BaseNums G S X n β t V P) : P.IsLieC G :=
  ⟨h.A_mem, h.K_mem, h.ψ_mem, h.p_mem⟩

/-- The moved pairs over the given forms themselves. -/
theorem MovesInto.mem {X : Set (Tor (ellT S.L S.mT))} {n : ℕ} {β t : ℝ} {Qj : Prop} {tb : ℝ} {V : Cfg} {𝔇 : Set (Cfg × Forms)} {P : BaseForms N S}
    (h : MovesInto hG X n β t Qj tb V 𝔇 P) {H : Forms} (hH : ∀ ν x, H ν x ∈ G.lieC) (hb : FieldBounds S X n V β t H) :
    pairMove hG (P.cfg V, P.second V) H ∈ 𝔇 := by
  obtain ⟨t₁, ε, Pf, -, hB, hm⟩ := h
  have h1 := hm Complex.I (I_mem_segNhd hB.pos) H hH hb
  rwa [hB.at_I] at h1

/-- **The numbers after a small change of the first and of the last form.** -/
theorem BaseNums.add_first_last {X : Set (Tor (ellT S.L S.mT))} {n : ℕ} {β t : ℝ} {V : Cfg} {P : BaseForms N S} (hG : G.LieInput) (h : BaseNums G S X n β t V P)
    (hV : ∀ μ x, V μ x ∈ G.carrier) {a b : Forms} (ha : ∀ μ x, a μ x ∈ G.lieC) (hb : ∀ μ x, b μ x ∈ G.lieC) {d : ℝ} (hd : 0 ≤ d)
    (had : ∀ μ x, ‖a μ x‖ ≤ d) (hbd : ∀ μ x, ‖b μ x‖ ≤ d) {t' : ℝ}
    (ht : t + (sp S.L S.k n + sp S.L S.k n ^ 2 * (2 * ‖(aC S)⁻¹‖) + sp S.L S.k n ^ 3) * d ≤ t') :
    BaseNums G S X n β t' V ⟨fun μ x => P.A μ x + a μ x, P.K, P.ψ, fun μ x => P.p μ x + b μ x, P.base⟩ := by
  have hsp := Lattices.sp_pos (k := S.k) S.Lpos n
  have k1 := mul_nonneg hsp.le hd
  have k2 : 0 ≤ sp S.L S.k n ^ 2 * (2 * ‖(aC S)⁻¹‖) * d := by positivity
  have k3 : 0 ≤ sp S.L S.k n ^ 3 * d := by positivity
  rw [add_mul, add_mul] at ht
  have h0 : t ≤ t' := by linarith only [ht, k1, k2, k3]
  refine ⟨fun μ x => (G.lieCSubmodule hG).add_mem (h.A_mem μ x) (ha μ x), h.K_mem, h.ψ_mem, fun μ x => (G.lieCSubmodule hG).add_mem (h.p_mem μ x) (hb μ x),
    h.skew, h.nonneg.trans h0, fun μ x hx => ?_, fun μ ν x hx => ?_, fun μ ν x hμν hx => (h.K_sup μ ν x hμν hx).trans h0,
    fun μ ν x x' γ h1 h2 h3 h4 h5 => (h.K_holder μ ν x x' γ h1 h2 h3 h4 h5).trans h0, fun x hx => (h.ψ_sup x hx).trans h0,
    fun x x' γ h1 h2 h3 h4 => (h.ψ_holder x x' γ h1 h2 h3 h4).trans h0, fun μ x hx => ?_⟩
  · have e1 := mul_le_mul_of_nonneg_left (norm_add_le (P.A μ x) (a μ x)) hsp.le
    have e2 := mul_le_mul_of_nonneg_left (had μ x) hsp.le
    have e3 := h.A_sup μ x hx
    rw [mul_add] at e1
    exact e1.trans (by linarith only [e2, e3, ht, k2, k3])
  · have e : Transports.gradU (aC S) V (fun μ x => P.A μ x + a μ x) (μ, ν) x =
        Transports.gradU (aC S) V P.A (μ, ν) x + (aC S)⁻¹ • (Ad (V μ x) (a ν (x + unit _ μ)) - a ν x) := by
      show (aC S)⁻¹ • (Ad (V μ x) (P.A ν (x + unit _ μ) + a ν (x + unit _ μ)) - (P.A ν x + a ν x)) =
        (aC S)⁻¹ • (Ad (V μ x) (P.A ν (x + unit _ μ)) - P.A ν x) + _
      rw [Ad_add, ← smul_add]
      congr 1
      abel
    have e1 : ‖(aC S)⁻¹ • (Ad (V μ x) (a ν (x + unit _ μ)) - a ν x)‖ ≤ 2 * ‖(aC S)⁻¹‖ * d := by
      rw [norm_smul]
      have h1 := norm_sub_le (Ad (V μ x) (a ν (x + unit _ μ))) (a ν x)
      rw [SmallPlaquettes.norm_Ad_unitary G (hV μ x)] at h1
      refine (mul_le_mul_of_nonneg_left (h1.trans (add_le_add (had _ _) (had _ _))) (norm_nonneg _)).trans_eq ?_
      ring
    have hs2 : (0 : ℝ) ≤ sp S.L S.k n ^ 2 := by positivity
    have e2 := mul_le_mul_of_nonneg_left ((norm_add_le (Transports.gradU (aC S) V P.A (μ, ν) x) _).trans (add_le_add_right e1 _)) hs2
    have e3 := h.A_grad μ ν x hx
    rw [e]
    rw [mul_add, ← mul_assoc] at e2
    exact e2.trans (by linarith only [e3, ht, k1, k3])
  · have hs3 : (0 : ℝ) ≤ sp S.L S.k n ^ 3 := by positivity
    have e1 := mul_le_mul_of_nonneg_left (norm_add_le (P.p μ x) (b μ x)) hs3
    have e2 := mul_le_mul_of_nonneg_left (hbd μ x) hs3
    have e3 := h.p_sup μ x hx
    rw [mul_add] at e1
    exact e1.trans (by linarith only [e2, e3, ht, k1, k2])

variable {X : Set (Tor (ellT S.L S.mT))} {𝔇 : Set (Config N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S))}
  {f : Config N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S) → ℂ} {ϱ β t : ℝ} {V : Config N (SequenceAverages.N0 S)}

/-- The function of an old term is analytic along the moved pairs over an analytic family of pairs. -/
theorem IsOldTerm.analyticAt_pairMove (h : IsOldTerm G X 𝔇 f ϱ) {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {q : E → Cfg × Forms} {H : E → Forms} {e₀ : E} (h1 : ∀ μ x, AnalyticAt ℂ (fun e => ((q e).1 μ x : Mat)) e₀)
    (h2 : ∀ μ x, AnalyticAt ℂ (fun e => (q e).2 μ x) e₀) (h3 : ∀ μ x, AnalyticAt ℂ (fun e => H e μ x) e₀)
    (hq : ∀ᶠ e in 𝓝 e₀, IsComplexPair G (q e)) (hH : ∀ e ν x, H e ν x ∈ G.lieC) (h0 : pairMove hG (q e₀) (H e₀) ∈ 𝔇) :
    AnalyticAt ℂ (fun e => f (pairMove hG (q e) (H e))) e₀ := by
  obtain ⟨a1, a2⟩ := WilsonLoop.analyticAt_pairMove (hG := hG) h1 h2 h3
  have hm : ∀ᶠ e in 𝓝 e₀, IsComplexPair G (pairMove hG (q e) (H e)) := hq.mono fun e he => he.pairMove (hH e)
  exact h.holo a1 a2 ((h.nhds a1 a2 h0 hm).and hm)

/-- **The hypothesis on the term in `prop:r-potentials-pairs`(c).** -/
theorem IsOldTerm.pairFam (h : IsOldTerm G X 𝔇 f ϱ) (hc : G.carrier ≤ G.complexified) (hV : ∀ μ x, V μ x ∈ G.carrier) {P : BaseForms N S} {n : ℕ}
    {Qj : Prop} {tb : ℝ} (hm : MovesInto hG X n β t Qj tb V 𝔇 P) : ∃ t₁, (Qj → t₁ ≤ tb) ∧ PairFam hG S X n β V P t₁ t 𝔇 f ϱ := by
  obtain ⟨t₁, ε, Pf, ht, hB, hD⟩ := id hm
  refine ⟨t₁, fun hj => (ht hj).le, ⟨ε, Pf, hB, fun A hA s hs hb z hz => ?_, fun A hA s hs hb r hr =>
    hD r hr A (fun ν x => G.lie_subset_lieC (hA ν x)) (hb.mono_h hs.le)⟩, fun A hA s hs hb => hm.mem hA (hb.mono_h hs.le),
    fun A hA s hs hb => h.bound _ (hm.mem hA (hb.mono_h hs.le))⟩
  have hsn : ∀ {g : ℂ → Mat}, AnalyticAt ℂ g z → AnalyticAt ℂ (fun e : Forms × ℂ => g e.2) (A, z) := fun {g} hg =>
    AnalyticAt.comp (x := (A, z)) (f := fun e : Forms × ℂ => e.2) hg analyticAt_snd
  obtain ⟨a1, a2⟩ := analyticAt_forms (E := Forms × ℂ) (e₀ := (A, z)) (P := fun e => Pf e.2) V
    (fun μ x => hsn (hB.anA z hz μ x)) (fun μ ν x => hsn (hB.anK z hz μ ν x)) (fun x => hsn (hB.anψ z hz x)) fun μ x => hsn (hB.anp z hz μ x)
  have hev : ∀ᶠ e : Forms × ℂ in 𝓝 (A, z), IsComplexPair G ((Pf e.2).cfg V, (Pf e.2).second V) :=
    (continuous_snd.continuousAt.eventually ((isOpen_segNhd ε).mem_nhds hz)).mono fun e he => (hB.nums _ he).isLieC.isComplexPair hG hc hV
  refine h.analyticAt_pairMove (E := Forms × ℂ) (q := fun e => ((Pf e.2).cfg V, (Pf e.2).second V)) (H := fun e => projF hG S e.1) a1 a2
    (fun μ x => ?_) hev (fun e ν x => (JacZ.projC hG (e.1 ν x)).2) ?_
  · exact analyticAt_pi_iff.1 (analyticAt_pi_iff.1 (((projF hG S).analyticAt _).comp analyticAt_fst) μ) x
  · show pairMove hG _ (projF hG S A) ∈ 𝔇
    rw [projF_of_mem hA]
    exact hD z hz A hA (hb.mono_h hs.le)

/-- **If the moved pairs over given forms lie in the domain, then those over all the forms near them do**, the second and the third form being fixed. -/
theorem IsOldTerm.eventually_movesInto (h : IsOldTerm G X 𝔇 f ϱ) (hc : G.carrier ≤ G.complexified) (hV : ∀ μ x, V μ x ∈ G.carrier) {n : ℕ}
    (hN : 2 * (S.L ^ n + 2) < SequenceAverages.N0 S) {T : Type*} [TopologicalSpace T] {A p : T → Forms} {K : Form2 N (SequenceAverages.N0 S)}
    {ψ : Form0 N (SequenceAverages.N0 S)} {t₀ : T} (hA : ContinuousAt A t₀) (hp : ContinuousAt p t₀)
    {B : Forms} (hP : ∀ s, (⟨A s, K, ψ, p s, B⟩ : BaseForms N S).IsLieC G) {Qj : Prop} {tb : ℝ}
    (h0 : MovesInto hG X n β t Qj tb V 𝔇 ⟨A t₀, K, ψ, p t₀, B⟩) : ∀ᶠ s in 𝓝 t₀, MovesInto hG X n β t Qj tb V 𝔇 ⟨A s, K, ψ, p s, B⟩ := by
  classical
  -- the fields, cut off outside `X`, and the numbers `z` form a compact set
  obtain ⟨cut, hcut⟩ : ∃ cut : Forms → Forms, cut = fun H μ x => if x ∈ bondsOf (fineSet S X) μ then H μ x else 0 := ⟨_, rfl⟩
  have hcut1 : ∀ H μ, ∀ x ∈ bondsOf (fineSet S X) μ, cut H μ x = H μ x := fun H μ x hx => by rw [hcut]; exact ite_eq_left hx
  have hsn := Lattices.sp_pos (k := S.k) S.Lpos n
  obtain ⟨𝒦, h𝒦⟩ : ∃ 𝒦 : Set Forms, 𝒦 = {H | FieldBounds S X n V β t H} ∩ ({H | ∀ ν x, H ν x ∈ G.lieC} ∩ Metric.closedBall 0 (|t| / sp S.L S.k n)) :=
    ⟨_, rfl⟩
  have hcl : IsClosed {H : Forms | ∀ ν x, H ν x ∈ G.lieC} := by
    have e : {H : Forms | ∀ ν x, H ν x ∈ G.lieC} = ⋂ ν, ⋂ x, (fun H : Forms => H ν x) ⁻¹' (G.lieCSubmodule hG : Set Mat) := by
      ext H; simp only [Set.mem_iInter]; rfl
    rw [e]
    exact isClosed_iInter fun ν => isClosed_iInter fun x => (Submodule.isClosed_of_finiteDimensional _).preimage
      ((continuous_apply x).comp (continuous_apply ν))
  have hcomp : IsCompact 𝒦 := by
    rw [h𝒦]
    exact ((isCompact_closedBall _ _).inter_left hcl).inter_left (isClosed_fieldBounds X n V β t)
  have hmem : ∀ H : Forms, (∀ ν x, H ν x ∈ G.lieC) → FieldBounds S X n V β t H → cut H ∈ 𝒦 := fun H hH hb => by
    rw [h𝒦]
    refine ⟨FieldBounds.congr hN (fun μ x hx => (hcut1 H μ x hx).symm) hb, fun ν x => ?_, ?_⟩
    · rw [hcut]
      show (if x ∈ bondsOf (fineSet S X) ν then H ν x else 0) ∈ G.lieC
      split_ifs
      · exact hH ν x
      · exact (G.lieCSubmodule hG).zero_mem
    · rw [mem_closedBall_zero_iff]
      refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun ν => (pi_norm_le_iff_of_nonneg (by positivity)).2 fun x => ?_
      rw [hcut]
      show ‖(if x ∈ bondsOf (fineSet S X) ν then H ν x else 0)‖ ≤ _
      split_ifs with hx
      · rw [le_div_iff₀ hsn, mul_comm]
        have h1 : ‖H ν x‖ ≤ sup1On S X H :=
          le_supOn (P := fun q : Fin 4 × Fine => q.2 ∈ bondsOf (fineSet S X) q.1) (f := fun q => ‖H q.1 q.2‖) (a := (ν, x)) hx
        exact ((mul_le_mul_of_nonneg_left h1 hsn.le).trans hb.sup).trans (le_abs_self t)
      · rw [norm_zero]; positivity
  -- the moved pair as a function of all the forms, on a normed space
  let W := (Forms × Form2 N (SequenceAverages.N0 S) × Form0 N (SequenceAverages.N0 S) × Forms) × Forms
  let pr : Mat → Mat := fun M => ((JacZ.projC hG M : G.lieCSubmodule hG) : Mat)
  have hpr : ∀ M ∈ G.lieC, pr M = M := fun M hM => congrArg Subtype.val (JacZ.projC_mem hG ⟨M, hM⟩)
  have hpa : ∀ (ℓ : W →L[ℂ] Mat) (w : W), AnalyticAt ℂ (fun w => pr (ℓ w)) w := fun ℓ w =>
    (((G.lieCSubmodule hG).subtypeL.comp ((JacZ.projC hG).comp ℓ))).analyticAt w
  let toF : W → BaseForms N S := fun w => ⟨fun μ x => pr (w.1.1 μ x), fun μ ν x => pr (w.1.2.1 μ ν x), fun x => pr (w.1.2.2.1 x),
    fun μ x => pr (w.1.2.2.2 μ x), 0⟩
  have hF : ∀ w, (toF w).IsLieC G := fun w =>
    ⟨fun _ _ => (JacZ.projC hG _).2, fun _ _ _ => (JacZ.projC hG _).2, fun _ => (JacZ.projC hG _).2, fun _ _ => (JacZ.projC hG _).2⟩
  let Φ : W → Cfg × Forms := fun w => pairMove hG ((toF w).cfg V, (toF w).second V) (projF hG S w.2)
  have hΦ : ∀ w, IsComplexPair G (Φ w) := fun w => ((hF w).isComplexPair hG hc hV).pairMove fun ν x => (JacZ.projC hG (w.2 ν x)).2
  let fst' := ContinuousLinearMap.fst ℂ (Forms × Form2 N (SequenceAverages.N0 S) × Form0 N (SequenceAverages.N0 S) × Forms) Forms
  have hopen : ∀ w, Φ w ∈ 𝔇 → ∀ᶠ w' in 𝓝 w, Φ w' ∈ 𝔇 := fun w hw => by
    obtain ⟨a1, a2⟩ := analyticAt_forms (E := W) (e₀ := w) (P := toF) V
      (fun μ x => hpa ((ContinuousLinearMap.proj x).comp ((ContinuousLinearMap.proj μ).comp ((ContinuousLinearMap.fst ℂ _ _).comp fst'))) w)
      (fun μ ν x => hpa ((ContinuousLinearMap.proj x).comp ((ContinuousLinearMap.proj ν).comp ((ContinuousLinearMap.proj μ).comp
        ((ContinuousLinearMap.fst ℂ _ _).comp ((ContinuousLinearMap.snd ℂ _ _).comp fst'))))) w)
      (fun x => hpa ((ContinuousLinearMap.proj x).comp ((ContinuousLinearMap.fst ℂ _ _).comp ((ContinuousLinearMap.snd ℂ _ _).comp
        ((ContinuousLinearMap.snd ℂ _ _).comp fst')))) w)
      (fun μ x => hpa ((ContinuousLinearMap.proj x).comp ((ContinuousLinearMap.proj μ).comp ((ContinuousLinearMap.snd ℂ _ _).comp
        ((ContinuousLinearMap.snd ℂ _ _).comp ((ContinuousLinearMap.snd ℂ _ _).comp fst'))))) w)
    obtain ⟨b1, b2⟩ := WilsonLoop.analyticAt_pairMove (hG := hG) (q := fun w => ((toF w).cfg V, (toF w).second V)) (H := fun w : W => projF hG S w.2)
      a1 a2 (fun μ x => analyticAt_pi_iff.1 (analyticAt_pi_iff.1 (((projF hG S).analyticAt _).comp analyticAt_snd) μ) x)
    exact h.nhds b1 b2 hw (Eventually.of_forall hΦ)
  -- the family
  obtain ⟨t₁, ε, Pf, ht₁, hB, hD⟩ := id h0
  obtain ⟨ε', hε'⟩ : ∃ ε', ε' = min (ε / 2) (1 / 4) := ⟨_, rfl⟩
  have hε0 : 0 < ε' := hε' ▸ lt_min (half_pos hB.pos) (by norm_num)
  have hε1 : ε' ≤ ε / 2 := hε' ▸ min_le_left _ _
  have hε2 : ε' ≤ 1 / 4 := hε' ▸ min_le_right _ _
  have hεp := hB.pos
  obtain ⟨Kb, hKb⟩ : ∃ Kb : Set ℂ, Kb = Metric.closedBall (0 : ℂ) 2 ∩ ({z | |z.re| ≤ ε'} ∩ {z | |z.im| ≤ 1 + ε'}) := ⟨_, rfl⟩
  have hKc : IsCompact Kb := by
    rw [hKb]
    exact (isCompact_closedBall _ _).inter_right ((isClosed_le Complex.continuous_re.abs continuous_const).inter
      (isClosed_le Complex.continuous_im.abs continuous_const))
  have hseg : segNhd ε' ⊆ Kb := fun z hz => by
    rw [hKb]
    refine ⟨mem_closedBall_zero_iff.2 ?_, hz.1.le, hz.2.le⟩
    have h1 := Complex.norm_le_abs_re_add_abs_im z
    linarith only [h1, hz.1, hz.2, hε2]
  have hKs : Kb ⊆ segNhd ε := fun z hz => by
    rw [hKb] at hz
    have h1 : |z.re| ≤ ε' := hz.2.1
    have h2 : |z.im| ≤ 1 + ε' := hz.2.2
    exact ⟨by linarith only [h1, hε1, hεp], by linarith only [h2, hε1, hεp]⟩
  have hK2 : ∀ z ∈ Kb, ‖z‖ ≤ 2 := fun z hz => by rw [hKb] at hz; exact mem_closedBall_zero_iff.1 hz.1
  have hAl : ∀ s μ x, A s μ x - A t₀ μ x ∈ G.lieC := fun s μ x => (G.lieCSubmodule hG).sub_mem ((hP s).A μ x) ((hP t₀).A μ x)
  have hpl : ∀ s μ x, p s μ x - p t₀ μ x ∈ G.lieC := fun s μ x => (G.lieCSubmodule hG).sub_mem ((hP s).p μ x) ((hP t₀).p μ x)
  obtain ⟨Pg, hPg⟩ : ∃ Pg : T → ℂ → BaseForms N S, ∀ s z, Pg s z = ⟨fun μ x => (Pf z).A μ x + matLine (A s μ x - A t₀ μ x) z, (Pf z).K, (Pf z).ψ,
      fun μ x => (Pf z).p μ x + matLine (p s μ x - p t₀ μ x) z, (Pf z).base⟩ := ⟨fun s z => _, fun _ _ => rfl⟩
  have hPgl : ∀ s, ∀ z ∈ segNhd ε, (Pg s z).IsLieC G := fun s z hz => by
    have h1 := (hB.nums z hz).isLieC
    rw [hPg]
    exact ⟨fun μ x => (G.lieCSubmodule hG).add_mem (h1.A μ x) (matLine_mem hG (hAl s μ x) z), h1.K, h1.ψ,
      fun μ x => (G.lieCSubmodule hG).add_mem (h1.p μ x) (matLine_mem hG (hpl s μ x) z)⟩
  have hPg0 : ∀ z, Pg t₀ z = Pf z := fun z => by
    have e0 : matLine (0 : Mat) z = 0 := by simp [matLine]
    rw [hPg]
    show BaseForms.mk _ _ _ _ _ = BaseForms.mk _ _ _ _ _
    congr 1
    · funext μ x; rw [sub_self, e0, add_zero]
    · funext μ x; rw [sub_self, e0, add_zero]
  let g : T × (ℂ × Forms) → W := fun s => (((Pg s.1 s.2.1).A, (Pg s.1 s.2.1).K, (Pg s.1 s.2.1).ψ, (Pg s.1 s.2.1).p), s.2.2)
  have hgΦ : ∀ s, ∀ z ∈ segNhd ε, ∀ H, (∀ ν x, H ν x ∈ G.lieC) → Φ (g (s, z, H)) = pairMove hG ((Pg s z).cfg V, (Pg s z).second V) H := fun s z hz H hH => by
    have hl := hPgl s z hz
    have e : toF (g (s, z, H)) = ⟨(Pg s z).A, (Pg s z).K, (Pg s z).ψ, (Pg s z).p, 0⟩ := by
      show BaseForms.mk _ _ _ _ _ = BaseForms.mk _ _ _ _ _
      congr 1
      · exact funext fun μ => funext fun x => hpr _ (hl.A μ x)
      · exact funext fun μ => funext fun ν => funext fun x => hpr _ (hl.K μ ν x)
      · exact funext fun x => hpr _ (hl.ψ x)
      · exact funext fun μ => funext fun x => hpr _ (hl.p μ x)
    show pairMove hG ((toF (g (s, z, H))).cfg V, (toF (g (s, z, H))).second V) (projF hG S H) = _
    rw [e, projF_of_mem hH]
    rfl
  have hline : ∀ {M : T × (ℂ × Forms) → Mat} {y : ℂ × Forms}, ContinuousAt M (t₀, y) → ContinuousAt (fun s => matLine (M s) s.2.1) (t₀, y) :=
    fun {M y} hM => by
      have h1 : Continuous fun p : Mat × ℂ => matLine p.1 p.2 := by
        have h2 : Continuous fun p : Mat × ℂ => p.1ᴴ := continuous_fst.matrix_conjTranspose
        show Continuous fun p : Mat × ℂ => (1 / 2 : ℂ) • (p.1 + p.1ᴴ) + p.2 • ((-Complex.I / 2) • (p.1 - p.1ᴴ))
        exact ((continuous_fst.add h2).const_smul (1 / 2 : ℂ)).add (continuous_snd.smul ((continuous_fst.sub h2).const_smul (-Complex.I / 2)))
      exact ContinuousAt.comp (f := fun s : T × (ℂ × Forms) => (M s, s.2.1)) (g := fun p : Mat × ℂ => matLine p.1 p.2) h1.continuousAt
        (hM.prodMk (continuous_fst.comp continuous_snd).continuousAt)
  have hzc : ∀ {M : ℂ → Mat} {y : ℂ × Forms}, AnalyticAt ℂ M y.1 → ContinuousAt (fun s : T × (ℂ × Forms) => M s.2.1) (t₀, y) := fun {M y} hM =>
    ContinuousAt.comp (x := (t₀, y)) (f := fun s : T × (ℂ × Forms) => s.2.1) hM.continuousAt (continuous_fst.comp continuous_snd).continuousAt
  have hgc : ∀ y : ℂ × Forms, y.1 ∈ segNhd ε → ContinuousAt g (t₀, y) := fun y hy => by
    have c1 : ContinuousAt (fun s : T × (ℂ × Forms) => s.1) (t₀, y) := continuous_fst.continuousAt
    have cf : ∀ {B : T → Forms}, ContinuousAt B t₀ → ∀ μ x, ContinuousAt (fun s : T × (ℂ × Forms) => B s.1 μ x) (t₀, y) := fun {B} hB μ x =>
      continuousAt_pi.1 (continuousAt_pi.1 (ContinuousAt.comp (x := (t₀, y)) (f := fun s : T × (ℂ × Forms) => s.1) hB c1) μ) x
    refine ContinuousAt.prodMk (ContinuousAt.prodMk ?_ (ContinuousAt.prodMk ?_ (ContinuousAt.prodMk ?_ ?_))) (continuous_snd.comp continuous_snd).continuousAt
    · simp only [hPg]
      exact continuousAt_pi.2 fun μ => continuousAt_pi.2 fun x => (hzc (hB.anA y.1 hy μ x)).add ((hline ((cf hA μ x).sub continuousAt_const)))
    · simp only [hPg]
      exact continuousAt_pi.2 fun μ => continuousAt_pi.2 fun ν => continuousAt_pi.2 fun x => hzc (hB.anK y.1 hy μ ν x)
    · simp only [hPg]
      exact continuousAt_pi.2 fun x => hzc (hB.anψ y.1 hy x)
    · simp only [hPg]
      exact continuousAt_pi.2 fun μ => continuousAt_pi.2 fun x => (hzc (hB.anp y.1 hy μ x)).add ((hline ((cf hp μ x).sub continuousAt_const)))
  have hev : ∀ᶠ s in 𝓝 t₀, ∀ y ∈ Kb ×ˢ 𝒦, Φ (g (s, y)) ∈ 𝔇 := by
    refine (hKc.prod hcomp).eventually_forall_of_forall_eventually (P := fun s y => Φ (g (s, y)) ∈ 𝔇) fun y hy => ?_
    obtain ⟨hz, hy2⟩ := hy
    rw [h𝒦] at hy2
    refine (hgc y (hKs hz)).eventually (hopen _ ?_)
    rw [show y = (y.1, y.2) from rfl, hgΦ t₀ y.1 (hKs hz) y.2 hy2.2.1, hPg0]
    exact hD y.1 (hKs hz) y.2 hy2.2.1 hy2.1
  -- the numbers of the family
  obtain ⟨e₁, he₁, hte⟩ : ∃ e₁ : ℝ, 0 < e₁ ∧ (Qj → t₁ + e₁ < tb) := by
    by_cases hj : Qj
    · have h1 := ht₁ hj
      exact ⟨(tb - t₁) / 2, by linarith only [h1], fun _ => by linarith only [h1]⟩
    · exact ⟨1, one_pos, fun h => absurd h hj⟩
  obtain ⟨Cn, hCn⟩ : ∃ Cn, Cn = sp S.L S.k n + sp S.L S.k n ^ 2 * (2 * ‖(aC S)⁻¹‖) + sp S.L S.k n ^ 3 := ⟨_, rfl⟩
  have hCn0 : 0 < Cn := by rw [hCn]; positivity
  have hd0 : 0 < e₁ / (3 * Cn) := by positivity
  have hnear : ∀ {B : T → Forms}, ContinuousAt B t₀ → ∀ᶠ s in 𝓝 t₀, ∀ μ x, ‖B s μ x - B t₀ μ x‖ ≤ e₁ / (3 * Cn) := fun {B} hB =>
    (hB.eventually (Metric.closedBall_mem_nhds (B t₀) hd0)).mono fun s hs μ x => by
      have hs : dist (B s) (B t₀) ≤ e₁ / (3 * Cn) := hs
      rw [dist_eq_norm] at hs
      exact ((norm_le_pi_norm ((B s - B t₀) μ) x).trans (norm_le_pi_norm (B s - B t₀) μ)).trans hs
  refine (hev.and ((hnear hA).and (hnear hp))).mono fun s hs => ?_
  obtain ⟨hs, hsA, hsp⟩ := hs
  refine ⟨t₁ + e₁, ε', Pg s, hte, ⟨hε0, fun z hz μ x => ?_, fun z hz μ ν x => ?_, fun z hz x => ?_, fun z hz μ x => ?_, ?_, fun r hr => ?_,
    fun z hz => ?_⟩, fun z hz H hH hb => ?_⟩
  · simp only [hPg]
    exact (hB.anA z (hKs (hseg hz)) μ x).add (analyticAt_matLine _ analyticAt_id)
  · simp only [hPg]; exact hB.anK z (hKs (hseg hz)) μ ν x
  · simp only [hPg]; exact hB.anψ z (hKs (hseg hz)) x
  · simp only [hPg]
    exact (hB.anp z (hKs (hseg hz)) μ x).add (analyticAt_matLine _ analyticAt_id)
  · rw [hPg, hB.at_I]
    show BaseForms.mk _ _ _ _ _ = BaseForms.mk _ _ _ _ _
    congr 1
    · funext μ x; rw [matLine_I hG (hAl s μ x), add_sub_cancel]
    · funext μ x; rw [matLine_I hG (hpl s μ x), add_sub_cancel]
  · have h1 := hB.real r (hKs (hseg hr))
    rw [hPg]
    exact ⟨fun μ x => hG.add_mem _ (h1.A μ x) _ (matLine_real hG (hAl s μ x) r), h1.K, h1.ψ,
      fun μ x => hG.add_mem _ (h1.p μ x) _ (matLine_real hG (hpl s μ x) r)⟩
  · have hz2 := hK2 z (hseg hz)
    have h3 : ∀ {M : Mat}, ‖M‖ ≤ e₁ / (3 * Cn) → ‖matLine M z‖ ≤ 3 * (e₁ / (3 * Cn)) := fun {M} hM =>
      (norm_matLine_le M hz2).trans (mul_le_mul_of_nonneg_left hM (by norm_num))
    rw [hPg]
    refine (hB.nums z (hKs (hseg hz))).add_first_last hG hV (fun μ x => matLine_mem hG (hAl s μ x) z) (fun μ x => matLine_mem hG (hpl s μ x) z)
      (by positivity) (fun μ x => h3 (hsA μ x)) (fun μ x => h3 (hsp μ x)) ?_
    rw [← hCn]
    refine le_of_eq ?_
    field_simp
  have hzs := hKs (hseg hz)
  have h1 := hmem H hH hb
  have h2 := hs (z, cut H) ⟨hseg hz, h1⟩
  rw [h𝒦] at h1
  rw [hgΦ s z hzs (cut H) h1.2.1] at h2
  have e1 : ∀ μ, ∀ x ∈ bondsOf (fineSet S X) μ, expMul (aC S) (cut H) ((Pg s z).cfg V) μ x = expMul (aC S) H ((Pg s z).cfg V) μ x :=
    fun μ x hx => expMul_congr (hcut1 H μ x hx)
  refine (h.congr _ _ e1 fun μ x hx => ?_).1 h2
  show movedSecond S hG _ _ (cut H) 0 μ x = movedSecond S hG _ _ H 0 μ x
  rw [movedSecond_zero, movedSecond_zero, current_congr_interior hG e1 hx]

end CoreLean.WilsonLoop

end
