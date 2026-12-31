module

public import CoreLean.WilsonLoop.Core.CurrentContinuity
public import CoreLean.WilsonLoop.Core.ExplicitOpen
public import CoreLean.WilsonLoop.Core.FinerGauge
public import CoreLean.WilsonLoop.Core.TrivialPairMembership

/-!
# A family over one gauge field and the families near it

Core, `prop:chain-membership`(iii): a holomorphic family over one gauge field with room in the explicit conditions gives such a family through every member near the segment, along the segment `ζ ↦ a + bζ` which joins the member `a + ib` to a real point.

* `ExplicitConditions.exists_open_family`: this statement.
-/

@[expose] public section

open Set Filter
open scoped Topology Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks Lattices SeqDom SequenceAverages SequenceOperators RetainedSmallField LatticePaths Transports PairConcrete AverageHolo ParamExp

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {S : SeqDom} {Ω : ℕ → Set (Tor (ellT S.L S.mT))} {j : ℕ} {X : Set (Tor (ellT S.L S.mT))}

/-- **The families near a family with room** (Core, `prop:chain-membership`(iii)). The members `V e z` agree at `e₀` with the family `W` on the bonds of `X`. The member at `(e, z)` near the segment is the value at `i` of the family `ζ ↦ V e (re z + im z · ζ)`. Its
forms are the logarithm over `U`, the forms `K`, `ψ` of the given family at `im · ζ`, and the remainder of the current. -/
theorem ExplicitConditions.exists_open_family (hG : G.LieInput) {βd CJ β : ℝ} (hCJ : 0 < CJ) {d' ρ₀' ρ₁' d ρ₀ ρ₁ : ℕ → ℝ} (h₀ : ∀ i ≤ j, d' i * ρ₀' i < d i * ρ₀ i) (h₁ : ∀ i ≤ j, d' i * ρ₁' i < d i * ρ₁ i)
    (hsm : ∀ i ≤ j, d' i * ρ₁' i ≤ 1 / 1024) (hΩ : Ω 0 = univ) (hN : 4 * S.L ^ j < SequenceAverages.N0 S) {W : ℂ → Config N (SequenceAverages.N0 S)} {F : ℂ → BaseForms N S} {U : Config N (SequenceAverages.N0 S)}
    (hF : ∀ y ∈ Icc (-1 : ℝ) 1, FormsAnalyticAt (S := S) X F (y * Complex.I)) (hreal : ∀ᶠ r : ℝ in 𝓝 0, FormsReal (S := S) G X (F r))
    (hE : ∀ y ∈ Icc (-1 : ℝ) 1, ExplicitConditions S G βd Ω j X d' ρ₀' ρ₁' CJ (W (y * Complex.I)) (current (aC S) hG (W (y * Complex.I))) U (F (y * Complex.I)).A (F (y * Complex.I)).K (F (y * Complex.I)).ψ (F (y * Complex.I)).p)
    (hH : ∀ y ∈ Icc (-1 : ℝ) 1, HasHolderBound S β Ω j X (fun i ↦ d' i * ρ₁' i) U (F (y * Complex.I)).A)
    {E : Type*} [TopologicalSpace E] {e₀ : E} {V : E → ℂ → Config N (SequenceAverages.N0 S)} (hVW : ∀ y ∈ Icc (-1 : ℝ) 1, ∀ μ, ∀ x ∈ bondsOf (fineSet S X) μ, W (y * Complex.I) μ x = V e₀ (y * Complex.I) μ x)
    (hVc : ∀ y ∈ Icc (-1 : ℝ) 1, ∀ μ x, ContinuousAt (fun q : E × ℂ ↦ (V q.1 q.2 μ x : Matrix (Fin N) (Fin N) ℂ)) (e₀, y * Complex.I))
    (hVa : ∀ y ∈ Icc (-1 : ℝ) 1, ∀ᶠ q : E × ℂ in 𝓝 (e₀, (y : ℂ) * Complex.I), ∀ μ x, AnalyticAt ℂ (fun z ↦ (V q.1 z μ x : Matrix (Fin N) (Fin N) ℂ)) q.2 ∧ V q.1 q.2 μ x ∈ G.complexified)
    (hVr : ∀ᶠ q : E × ℝ in 𝓝 (e₀, 0), ∀ μ x, V q.1 q.2 μ x ∈ G.carrier) :
    ∀ y ∈ Icc (-1 : ℝ) 1, ∀ᶠ q : E × ℂ in 𝓝 (e₀, (y : ℂ) * Complex.I), ∃ (W₁ : ℂ → Config N (SequenceAverages.N0 S)) (F₁ : ℂ → BaseForms N S), (∀ ζ, W₁ ζ = V q.1 ((q.2.re : ℂ) + (q.2.im : ℂ) * ζ)) ∧
      (∀ y' ∈ Icc (-1 : ℝ) 1, ∀ μ x, AnalyticAt ℂ (fun ζ ↦ (W₁ ζ μ x : Matrix (Fin N) (Fin N) ℂ)) (y' * Complex.I)) ∧ (∀ y' ∈ Icc (-1 : ℝ) 1, FormsAnalyticAt (S := S) X F₁ (y' * Complex.I)) ∧
      (∀ᶠ r : ℝ in 𝓝 0, (∀ μ x, W₁ r μ x ∈ G.carrier) ∧ FormsReal (S := S) G X (F₁ r)) ∧
      (∀ y' ∈ Icc (-1 : ℝ) 1, ExplicitConditions S G βd Ω j X d ρ₀ ρ₁ CJ (W₁ (y' * Complex.I)) (current (aC S) hG (W₁ (y' * Complex.I))) U (F₁ (y' * Complex.I)).A (F₁ (y' * Complex.I)).K (F₁ (y' * Complex.I)).ψ (F₁ (y' * Complex.I)).p) ∧
      ∀ y' ∈ Icc (-1 : ℝ) 1, HasHolderBound S β Ω j X (fun i ↦ d i * ρ₁ i) U (F₁ (y' * Complex.I)).A := by
  have h0m : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hUG (μ : Fin 4) (x : Site (SequenceAverages.N0 S)) : U μ x ∈ G.carrier := (hE 0 h0m).real_mem μ x
  have ha₀ : 0 < a0 S := a0_pos S
  have haC : aC S = ((a0 S : ℝ) : ℂ) := rfl
  have haCne : aC S ≠ 0 := by rw [haC]; exact Complex.ofReal_ne_zero.2 ha₀.ne'
  -- the logarithm of a member over the gauge field
  obtain ⟨Lg, hLg⟩ : ∃ Lg : E → ℂ → Form1 N (SequenceAverages.N0 S), ∀ e z μ x, Lg e z μ x = (1 / (Complex.I * aC S)) • LogM ((V e z μ x * (U μ x)⁻¹ : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) := ⟨_, fun _ _ _ _ ↦ rfl⟩
  have hlog (y : ℝ) (hy : y ∈ Icc (-1 : ℝ) 1) (μ : Fin 4) (x : Site (SequenceAverages.N0 S)) (hx : x ∈ bondsOf (fineSet S X) μ) :
      Lg e₀ (y * Complex.I) μ x = (F (y * Complex.I)).A μ x ∧ ContinuousAt (fun q : E × ℂ ↦ Lg q.1 q.2 μ x) (e₀, (y : ℂ) * Complex.I) ∧ ∀ᶠ q : E × ℂ in 𝓝 (e₀, (y : ℂ) * Complex.I),
        ‖((V q.1 q.2 μ x * (U μ x)⁻¹ : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) - 1‖ < 1 ∧ LogM ((V q.1 q.2 μ x * (U μ x)⁻¹ : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) ∈ G.lieC := by
    obtain ⟨i, hi, -⟩ := exists_inLayer (S := S) hΩ j x
    have hsp : 0 < sp S.L S.k i := Lattices.sp_pos S.Lpos i
    have hle : a0 S ≤ sp S.L S.k i := a0_le_sp (S := S) i
    have hn : ‖aC S • (F (y * Complex.I)).A μ x‖ ≤ 1 / 1024 := by
      rw [norm_smul, haC, Complex.norm_real, Real.norm_of_nonneg ha₀.le]
      exact (mul_le_mul_of_nonneg_right hle (norm_nonneg _)).trans (((hE y hy).form_sup i x hi μ hx).trans (hsm i hi.le))
    simp only [hLg]
    exact eventually_logForm (G := G) (T := E × ℂ) (a₀ := (e₀, (y : ℂ) * Complex.I)) (V := fun q ↦ V q.1 q.2 μ x) (U := U μ x) (A₀ := (F (y * Complex.I)).A μ x) (a := aC S) haCne (hUG μ x) (hVc y hy μ x)
      ((hVa y hy).mono fun q hq ↦ (hq μ x).2) (by rw [← hVW y hy μ x hx]; exact (hE y hy).rep μ x hx) ((GaugeGroup.lieCSubmodule hG).smul_mem _ ((hE y hy).form_mem μ x hx)) hn
  have hlogev (y : ℝ) (hy : y ∈ Icc (-1 : ℝ) 1) : ∀ᶠ q : E × ℂ in 𝓝 (e₀, (y : ℂ) * Complex.I), ∀ μ x, x ∈ bondsOf (fineSet S X) μ →
      ‖((V q.1 q.2 μ x * (U μ x)⁻¹ : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) - 1‖ < 1 ∧ LogM ((V q.1 q.2 μ x * (U μ x)⁻¹ : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) ∈ G.lieC :=
    eventually_all.2 fun μ ↦ eventually_all.2 fun x ↦ eventually_imp_distrib_left.2 fun hx ↦ (hlog y hy μ x hx).2.2
  -- the products of two points of the segment
  have hmul (y y' : ℝ) (hy : y ∈ Icc (-1 : ℝ) 1) (hy' : y' ∈ Icc (-1 : ℝ) 1) : y * y' ∈ Icc (-1 : ℝ) 1 :=
    abs_le.1 (by rw [abs_mul]; exact (mul_le_mul (abs_le.2 hy) (abs_le.2 hy') (abs_nonneg y') zero_le_one).trans_eq (one_mul 1))
  have hcast (y y' : ℝ) : (y : ℂ) * ((y' : ℂ) * Complex.I) = ((y * y' : ℝ) : ℂ) * Complex.I := by push_cast; ring
  have hJW (y : ℝ) (hy : y ∈ Icc (-1 : ℝ) 1) (μ : Fin 4) (x : Site (SequenceAverages.N0 S)) (hx : IsInteriorBond S (fineSet S X) μ x) : current (aC S) hG (W (y * Complex.I)) μ x = current (aC S) hG (V e₀ (y * Complex.I)) μ x :=
    current_congr_interior (S := S) hG (hVW y hy) hx
  have hVG₀ (y : ℝ) (hy : y ∈ Icc (-1 : ℝ) 1) (μ : Fin 4) (x : Site (SequenceAverages.N0 S)) : V e₀ (y * Complex.I) μ x ∈ G.complexified := ((hVa y hy).self_of_nhds μ x).2
  obtain ⟨pf, hpf⟩ : ∃ pf : ℝ → E × ℂ → ℂ → Form1 N (SequenceAverages.N0 S), ∀ y q ζ μ x, pf y q ζ μ x = (F (y * ζ)).p μ x + (current (aC S) hG (V q.1 ((q.2.re : ℂ) + (q.2.im : ℂ) * ζ)) μ x - current (aC S) hG (V e₀ (y * ζ)) μ x) := ⟨_, fun _ _ _ _ _ ↦ rfl⟩
  -- the bounds along the segments of the members
  have main (y : ℝ) (hy : y ∈ Icc (-1 : ℝ) 1) : ∀ᶠ q : E × ℂ in 𝓝 (e₀, (y : ℂ) * Complex.I), ∀ t ∈ (univ : Set (Icc (-1 : ℝ) 1)),
      ExplicitConditions S G βd Ω j X d ρ₀ ρ₁ CJ (V q.1 ((q.2.re : ℂ) + (q.2.im : ℂ) * (((t : ℝ) : ℂ) * Complex.I))) (current (aC S) hG (V q.1 ((q.2.re : ℂ) + (q.2.im : ℂ) * (((t : ℝ) : ℂ) * Complex.I)))) U
        (Lg q.1 ((q.2.re : ℂ) + (q.2.im : ℂ) * (((t : ℝ) : ℂ) * Complex.I))) (F (y * (((t : ℝ) : ℂ) * Complex.I))).K (F (y * (((t : ℝ) : ℂ) * Complex.I))).ψ (pf y q (((t : ℝ) : ℂ) * Complex.I)) ∧
      HasHolderBound S β Ω j X (fun i ↦ d i * ρ₁ i) U (Lg q.1 ((q.2.re : ℂ) + (q.2.im : ℂ) * (((t : ℝ) : ℂ) * Complex.I))) := by
    refine isCompact_univ.eventually_forall_of_forall_eventually (P := fun (q : E × ℂ) (t : Icc (-1 : ℝ) 1) ↦
      ExplicitConditions S G βd Ω j X d ρ₀ ρ₁ CJ (V q.1 ((q.2.re : ℂ) + (q.2.im : ℂ) * (((t : ℝ) : ℂ) * Complex.I))) (current (aC S) hG (V q.1 ((q.2.re : ℂ) + (q.2.im : ℂ) * (((t : ℝ) : ℂ) * Complex.I)))) U
        (Lg q.1 ((q.2.re : ℂ) + (q.2.im : ℂ) * (((t : ℝ) : ℂ) * Complex.I))) (F (y * (((t : ℝ) : ℂ) * Complex.I))).K (F (y * (((t : ℝ) : ℂ) * Complex.I))).ψ (pf y q (((t : ℝ) : ℂ) * Complex.I)) ∧
      HasHolderBound S β Ω j X (fun i ↦ d i * ρ₁ i) U (Lg q.1 ((q.2.re : ℂ) + (q.2.im : ℂ) * (((t : ℝ) : ℂ) * Complex.I)))) fun t₀ _ ↦ ?_
    obtain ⟨y₁, hy₁⟩ : ∃ y₁ : ℝ, y₁ = y * (t₀ : ℝ) := ⟨_, rfl⟩
    have hm₁ : y₁ ∈ Icc (-1 : ℝ) 1 := hy₁ ▸ hmul y t₀ hy t₀.2
    obtain ⟨m, hm⟩ : ∃ m : (E × ℂ) × Icc (-1 : ℝ) 1 → E × ℂ, ∀ a, m a = (a.1.1, (a.1.2.re : ℂ) + (a.1.2.im : ℂ) * (((a.2 : ℝ) : ℂ) * Complex.I)) := ⟨_, fun _ ↦ rfl⟩
    obtain ⟨l, hl⟩ : ∃ l : (E × ℂ) × Icc (-1 : ℝ) 1 → ℂ, ∀ a, l a = (y : ℂ) * (((a.2 : ℝ) : ℂ) * Complex.I) := ⟨_, fun _ ↦ rfl⟩
    obtain ⟨a₀, ha₀'⟩ : ∃ a₀ : (E × ℂ) × Icc (-1 : ℝ) 1, a₀ = ((e₀, (y : ℂ) * Complex.I), t₀) := ⟨_, rfl⟩
    have hmc : Continuous m := by rw [funext hm]; fun_prop
    have hlc : Continuous l := by rw [funext hl]; fun_prop
    have hre : ((y : ℂ) * Complex.I).re = 0 ∧ ((y : ℂ) * Complex.I).im = y := by simp
    have hma : m a₀ = (e₀, (y₁ : ℂ) * Complex.I) := by
      rw [hm, ha₀', hy₁, ← hcast]
      simp only [hre.1, hre.2, Complex.ofReal_zero, zero_add]
    have hla : l a₀ = (y₁ : ℂ) * Complex.I := by rw [hl, ha₀', hy₁, ← hcast]
    have hmt : Tendsto m (𝓝 a₀) (𝓝 (e₀, (y₁ : ℂ) * Complex.I)) := hma ▸ hmc.tendsto a₀
    have hlt : Tendsto l (𝓝 a₀) (𝓝 ((y₁ : ℂ) * Complex.I)) := hla ▸ hlc.tendsto a₀
    have hly (a : (E × ℂ) × Icc (-1 : ℝ) 1) : l a = ((y * (a.2 : ℝ) : ℝ) : ℂ) * Complex.I := by rw [hl, hcast]
    have hlm (a : (E × ℂ) × Icc (-1 : ℝ) 1) : y * (a.2 : ℝ) ∈ Icc (-1 : ℝ) 1 := hmul y a.2 hy a.2.2
    have config {f : (E × ℂ) × Icc (-1 : ℝ) 1 → Config N (SequenceAverages.N0 S)} (hf : ∀ μ x, ContinuousAt (fun a ↦ (f a μ x : Matrix (Fin N) (Fin N) ℂ)) a₀) : ContinuousAt f a₀ :=
      continuousAt_pi.2 fun μ ↦ continuousAt_pi.2 fun x ↦ Units.isOpenEmbedding_val.isInducing.continuousAt_iff.2 (hf μ x)
    have cV : ContinuousAt (fun a ↦ V (m a).1 (m a).2) a₀ := config fun μ x ↦ by
      have h := (hVc y₁ hm₁ μ x).tendsto.comp hmt
      rw [ContinuousAt, hma]
      exact h
    have cV₀ : ContinuousAt (fun a ↦ V e₀ (l a)) a₀ := config fun μ x ↦ by
      have h := (hVc y₁ hm₁ μ x).tendsto.comp ((tendsto_const_nhds (x := e₀)).prodMk_nhds hlt)
      rw [ContinuousAt, hla]
      exact h
    have cJ {f : (E × ℂ) × Icc (-1 : ℝ) 1 → Config N (SequenceAverages.N0 S)} (hf : ContinuousAt f a₀) (μ : Fin 4) (x : Site (SequenceAverages.N0 S)) : ContinuousAt (fun a ↦ current (aC S) hG (f a) μ x) a₀ :=
      ((continuous_apply x).comp ((continuous_apply μ).comp (_root_.CoreLean.continuous_current (aC S) hG (U := fun V' : Config N (SequenceAverages.N0 S) ↦ V') continuous_id))).continuousAt.comp hf
    have cL (μ : Fin 4) (x : Site (SequenceAverages.N0 S)) (hx : x ∈ bondsOf (fineSet S X) μ) : ContinuousAt (fun a ↦ Lg (m a).1 (m a).2 μ x) a₀ := by
      have h := (hlog y₁ hm₁ μ x hx).2.1.tendsto.comp hmt
      rw [ContinuousAt, hma]
      exact h
    have eL (μ : Fin 4) (x : Site (SequenceAverages.N0 S)) (hx : x ∈ bondsOf (fineSet S X) μ) : Lg (m a₀).1 (m a₀).2 μ x = (F (y₁ * Complex.I)).A μ x := by
      rw [hma]
      exact (hlog y₁ hm₁ μ x hx).1
    have hEv : ∀ᶠ a in 𝓝 a₀, ExplicitConditions S G βd Ω j X d ρ₀ ρ₁ CJ (V (m a).1 (m a).2) (current (aC S) hG (V (m a).1 (m a).2)) U (Lg (m a).1 (m a).2) (F (l a)).K (F (l a)).ψ
        (fun μ x ↦ (F (l a)).p μ x + (current (aC S) hG (V (m a).1 (m a).2) μ x - current (aC S) hG (V e₀ (l a)) μ x)) := by
      refine ExplicitConditions.eventually_of_family (S := S) (G := G) (Ω := Ω) (j := j) (X := X) (βd := βd) (d' := d') (ρ₀' := ρ₀') (ρ₁' := ρ₁') (Ub := fun a ↦ V (m a).1 (m a).2) (J := fun a ↦ current (aC S) hG (V (m a).1 (m a).2)) (A := fun a ↦ Lg (m a).1 (m a).2)
        (K := fun a ↦ (F (l a)).K) (ψ := fun a ↦ (F (l a)).ψ) (p := fun a μ x ↦ (F (l a)).p μ x + (current (aC S) hG (V (m a).1 (m a).2) μ x - current (aC S) hG (V e₀ (l a)) μ x))
        (J₀ := current (aC S) hG (W (y₁ * Complex.I))) (A₀ := (F (y₁ * Complex.I)).A) (p₀ := (F (y₁ * Complex.I)).p) hCJ h₀ h₁ ?_ eL ?_ ?_ cV cL ?_ ?_ ?_ ?_
      · rw [hma, hla]
        exact (hE y₁ hm₁).congr hN (hVW y₁ hm₁) (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl) hUG (hVG₀ y₁ hm₁)
      · intro μ x _
        rw [hma, hla, sub_self, add_zero]
      · refine Eventually.of_forall fun a ↦ ?_
        rw [hly]
        exact ⟨_, _, _, _, hE _ (hlm a)⟩
      · intro μ x hx
        have h : ContinuousAt (fun a ↦ (F (l a)).p μ x) a₀ := ((hF y₁ hm₁).p μ x hx).continuousAt.comp_of_eq hlc.continuousAt hla
        exact h.add ((cJ cV μ x).sub (cJ cV₀ μ x))
      · filter_upwards [hmt.eventually (hlogev y₁ hm₁)] with a ha μ x hx
        obtain ⟨k₁, k₂⟩ := ha μ x hx
        refine ⟨?_, ?_⟩
        · have e : expU ((Complex.I * aC S) • Lg (m a).1 (m a).2 μ x) = V (m a).1 (m a).2 μ x * (U μ x)⁻¹ := by
            refine Units.ext ?_
            rw [expU_val, hLg, smul_smul, mul_one_div_cancel (mul_ne_zero Complex.I_ne_zero haCne), one_smul, exp_LogM k₁]
          rw [e, inv_mul_cancel_right]
        · rw [hLg]
          exact (GaugeGroup.lieCSubmodule hG).smul_mem _ k₂
      · filter_upwards [hmt.eventually (hVa y₁ hm₁)] with a ha μ x
        exact (ha μ x).2
      · filter_upwards [hmt.eventually (hVa y₁ hm₁)] with a ha μ x hx
        have hE' := hE _ (hlm a)
        rw [← hly] at hE'
        have hV' (ν : Fin 4) (z : Site (SequenceAverages.N0 S)) : V e₀ (l a) ν z ∈ G.complexified := by rw [hly]; exact hVG₀ _ (hlm a) ν z
        have hJ' : current (aC S) hG (W (l a)) μ x = current (aC S) hG (V e₀ (l a)) μ x := by rw [hly]; exact hJW _ (hlm a) μ x hx
        refine ⟨(GaugeGroup.lieCSubmodule hG).add_mem (hE'.p_mem μ x hx) ((GaugeGroup.lieCSubmodule hG).sub_mem (current_mem (aC S) hG (fun ν z ↦ (ha ν z).2) μ x) (current_mem (aC S) hG hV' μ x)), ?_⟩
        have h := hE'.second μ x hx
        rw [hJ'] at h
        rw [← add_assoc, ← add_sub_assoc, ← h]
        abel
    have hHv : ∀ᶠ a in 𝓝 a₀, HasHolderBound S β Ω j X (fun i ↦ d i * ρ₁ i) U (Lg (m a).1 (m a).2) :=
      HasHolderBound.eventually (S := S) (t' := fun i ↦ d' i * ρ₁' i) (t := fun i ↦ d i * ρ₁ i) (A := fun a ↦ Lg (m a).1 (m a).2) h₁ (hH y₁ hm₁) eL cL
    rw [← ha₀']
    filter_upwards [hEv, hHv] with a k₁ k₂
    rw [hm, hl] at k₁
    rw [hm] at k₂
    refine ⟨?_, k₂⟩
    rw [show pf y a.1 (((a.2 : ℝ) : ℂ) * Complex.I) = _ from funext fun μ ↦ funext fun x ↦ hpf y a.1 _ μ x]
    exact k₁
  intro y hy
  -- the members and their logarithms near the segments
  have h₂ := eventually_along_segment (e₀ := e₀) (P := fun e z ↦ ∀ μ x, AnalyticAt ℂ (fun z ↦ (V e z μ x : Matrix (Fin N) (Fin N) ℂ)) z ∧ V e z μ x ∈ G.complexified) hVa y hy
  have h₃ := eventually_along_segment (e₀ := e₀) (P := fun e z ↦ ∀ᶠ z' in 𝓝 z, ∀ μ x, x ∈ bondsOf (fineSet S X) μ →
      ‖((V e z' μ x * (U μ x)⁻¹ : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) - 1‖ < 1 ∧ LogM ((V e z' μ x * (U μ x)⁻¹ : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) ∈ G.lieC)
    (fun y hy ↦ (hlogev y hy).eventually_nhds.mono fun q hq ↦ ((continuous_const (y := q.1)).prodMk continuous_id).tendsto q.2 |>.eventually hq) y hy
  -- the real points of the segments
  have h₄ : ∀ᶠ q : E × ℂ in 𝓝 (e₀, (y : ℂ) * Complex.I), ∀ᶠ r : ℝ in 𝓝 0, ∀ μ x, V q.1 ((q.2.re : ℂ) + (q.2.im : ℂ) * (r : ℂ)) μ x ∈ G.carrier := by
    have hk : Continuous fun z : (E × ℂ) × ℝ ↦ (z.1.1, z.1.2.re + z.1.2.im * z.2) := by fun_prop
    have ht := hk.tendsto ((e₀, (y : ℂ) * Complex.I), 0)
    simp only [Complex.re_ofReal_mul, Complex.I_re, mul_zero, add_zero] at ht
    refine (ht.eventually hVr).curry_nhds.mono fun q hq ↦ hq.mono fun r hr ↦ ?_
    push_cast at hr
    exact hr
  have h₅ : ∀ᶠ r : ℝ in 𝓝 0, FormsReal (S := S) G X (F (y * (r : ℂ))) ∧ ∀ μ x, V e₀ (y * (r : ℂ)) μ x ∈ G.carrier := by
    have ht : Tendsto (fun r : ℝ ↦ y * r) (𝓝 0) (𝓝 0) := (by fun_prop : Continuous fun r : ℝ ↦ y * r).tendsto' 0 0 (mul_zero y)
    filter_upwards [ht.eventually hreal, ((tendsto_const_nhds (x := e₀)).prodMk_nhds ht).eventually hVr] with r k₁ k₂
    push_cast at k₁ k₂
    exact ⟨k₁, k₂⟩
  filter_upwards [main y hy, h₂, h₃, h₄] with q m₁ m₂ m₃ m₄
  have hyl (y' : ℝ) : AnalyticAt ℂ (fun ζ : ℂ ↦ (y : ℂ) * ζ) (y' * Complex.I) := analyticAt_const.mul analyticAt_id
  have hZa (y' : ℝ) : AnalyticAt ℂ (fun ζ : ℂ ↦ (q.2.re : ℂ) + (q.2.im : ℂ) * ζ) (y' * Complex.I) := analyticAt_const.add (analyticAt_const.mul analyticAt_id)
  have hWa (y' : ℝ) (hy' : y' ∈ Icc (-1 : ℝ) 1) (μ : Fin 4) (x : Site (SequenceAverages.N0 S)) : AnalyticAt ℂ (fun ζ : ℂ ↦ (V q.1 ((q.2.re : ℂ) + (q.2.im : ℂ) * ζ) μ x : Matrix (Fin N) (Fin N) ℂ)) (y' * Complex.I) :=
    (m₂ y' hy' μ x).1.comp_of_eq (hZa y') rfl
  have hWa₀ (y' : ℝ) (hy' : y' ∈ Icc (-1 : ℝ) 1) (μ : Fin 4) (x : Site (SequenceAverages.N0 S)) : AnalyticAt ℂ (fun ζ : ℂ ↦ (V e₀ (y * ζ) μ x : Matrix (Fin N) (Fin N) ℂ)) (y' * Complex.I) :=
    ((hVa (y * y') (hmul y y' hy hy')).self_of_nhds μ x).1.comp_of_eq (hyl y') (hcast y y')
  have hF' (y' : ℝ) (hy' : y' ∈ Icc (-1 : ℝ) 1) := hF (y * y') (hmul y y' hy hy')
  refine ⟨fun ζ ↦ V q.1 ((q.2.re : ℂ) + (q.2.im : ℂ) * ζ), fun ζ ↦ ⟨Lg q.1 ((q.2.re : ℂ) + (q.2.im : ℂ) * ζ), (F (y * ζ)).K, (F (y * ζ)).ψ, pf y q ζ, (F (y * ζ)).base⟩, fun _ ↦ rfl, hWa, fun y' hy' ↦ ?_, ?_, fun y' hy' ↦ (m₁ ⟨y', hy'⟩ (mem_univ _)).1, fun y' hy' ↦ (m₁ ⟨y', hy'⟩ (mem_univ _)).2⟩
  · refine ⟨fun μ x hx ↦ ?_, fun μ ν x hμν hP ↦ ((hF' y' hy').K μ ν x hμν hP).comp_of_eq (hyl y') (hcast y y'), fun x hx ↦ ((hF' y' hy').ψ x hx).comp_of_eq (hyl y') (hcast y y'), fun μ x hx ↦ ?_, fun μ x hx ↦ ((hF' y' hy').base μ x hx).comp_of_eq (hyl y') (hcast y y')⟩
    · simp only [hLg]
      exact ((analyticOnNhd_LogM _ ((m₃ y' hy').self_of_nhds μ x hx).1).comp_of_eq ((hWa y' hy' μ x).mul analyticAt_const) rfl).fun_const_smul
    · simp only [hpf]
      exact (((hF' y' hy').p μ x hx).comp_of_eq (hyl y') (hcast y y')).add ((RetainedSmallField.current_family_analyticAt (aC S) hG _ (hWa y' hy') μ x).sub (RetainedSmallField.current_family_analyticAt (aC S) hG _ (hWa₀ y' hy') μ x))
  · have ht : Tendsto (fun r : ℝ ↦ (q.2.re : ℂ) + (q.2.im : ℂ) * (r : ℂ)) (𝓝 0) (𝓝 ((q.2.re : ℂ) + (q.2.im : ℂ) * (((0 : ℝ) : ℂ) * Complex.I))) := by
      refine (by fun_prop : Continuous fun r : ℝ ↦ (q.2.re : ℂ) + (q.2.im : ℂ) * (r : ℂ)).tendsto' 0 _ ?_
      rw [Complex.ofReal_zero, zero_mul]
    filter_upwards [m₄, h₅, ht.eventually (m₃ 0 h0m)] with r k₁ ⟨k₂, k₃⟩ k₄
    refine ⟨k₁, fun μ x hx ↦ ?_, k₂.K, k₂.ψ, fun μ x hx ↦ ?_, k₂.base⟩
    · change Lg q.1 _ μ x ∈ G.lie
      rw [hLg, haC]
      exact logForm_mem_lie hG (G.carrier.mul_mem (k₁ μ x) (G.carrier.inv_mem (hUG μ x))) (k₄ μ x hx).1 (k₄ μ x hx).2 (a0 S)
    · change pf y q _ μ x ∈ G.lie
      rw [hpf, sub_eq_add_neg]
      exact hG.add_mem _ (k₂.p μ x hx) _ (hG.add_mem _ (current_mem_lie hG (a0 S) k₁ μ x) _ (G.neg_mem_lie (current_mem_lie hG (a0 S) k₃ μ x)))

end CoreLean.WilsonLoop

end
