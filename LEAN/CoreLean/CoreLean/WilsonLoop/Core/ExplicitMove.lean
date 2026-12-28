module

public import CoreLean.WilsonLoop.Core.StepArgJoined
public import CoreLean.WilsonLoop.Core.NormsContinuous
public import CoreLean.WilsonLoop.Core.EvalPairGauge

@[expose] public section

/-!
# The explicit conditions of a transformed pair and of the pairs near a pair

Core, `def:evaluation-pairs`, (E1)–(E4). The conditions of a pair hold for its transforms by `G`, with the transformed forms; and they hold, with larger bounds, for the pairs
which have the same gauge field and the same forms `K`, `ψ`, and whose forms `A'` and `p` are close to those of the pair.

* The transforms by `G` are `ExplicitConditions.gauge` and `LayerGauges.gauge`
  (`Core/EvalPairGauge.lean`).
* `ExplicitConditions.eventually`: the pairs near a pair.
-/

open Set Filter

open scoped Classical Matrix Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators WalkLocal RetainedGauge RetainedUnit RetainedVariational RetainedSmallField WalkFamilies LatticePaths
  MovedPlaquette SpaceStability PairConcrete

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {S : SeqDom} {Ω : ℕ → Set (Tor (ellT S.L S.mT))} {j : ℕ} {X : Set (Tor (ellT S.L S.mT))} {βd CJ CJ' Br : ℝ}
  {d d' ρ₀ ρ₁ ρ₀' ρ₁' : ℕ → ℝ} {Ub U : Config N (SequenceAverages.N0 S)} {J A p : Form1 N (SequenceAverages.N0 S)} {K : Form2 N (SequenceAverages.N0 S)}
  {ψ : Form0 N (SequenceAverages.N0 S)}

/-- **The explicit conditions hold for the pairs near a pair**, with larger bounds: the gauge field and the forms `K`, `ψ` are those of the pair, and the forms `A'` and `p`
depend continuously on a parameter. -/
theorem ExplicitConditions.eventually {Λ : Type*} [TopologicalSpace Λ] {z₀ : Λ} (h : ExplicitConditions S G βd Ω j X d ρ₀ ρ₁ CJ Ub J U A K ψ p)
    (h₀ : ∀ i ≤ j, d i * ρ₀ i < d' i * ρ₀' i) (h₁ : ∀ i ≤ j, d i * ρ₁ i < d' i * ρ₁' i) (h₂ : ∀ i ≤ j, d i * (ρ₀ i / CJ) < d' i * (ρ₀' i / CJ'))
    {𝒰 : Λ → Config N (SequenceAverages.N0 S)} {𝒥 𝒜 𝓅 : Λ → Form1 N (SequenceAverages.N0 S)} (hU : ∀ z μ x, 𝒰 z μ x ∈ G.complexified)
    (hA : ∀ z μ x, x ∈ bondsOf (RetainedSmallField.fineSet S X) μ → 𝒜 z μ x ∈ G.lieC) (hp : ∀ z μ x, IsInteriorBond S (RetainedSmallField.fineSet S X) μ x → 𝓅 z μ x ∈ G.lieC)
    (hrep : ∀ z μ x, x ∈ bondsOf (RetainedSmallField.fineSet S X) μ → 𝒰 z μ x = expU ((Complex.I * aC S) • 𝒜 z μ x) * U μ x)
    (hsec : ∀ z μ x, IsInteriorBond S (RetainedSmallField.fineSet S X) μ x → 𝒥 z μ x = Ds2 (aC S) U K μ x + D0 (aC S) U ψ μ x + 𝓅 z μ x)
    (cA : ∀ μ x, ContinuousAt (fun z => 𝒜 z μ x) z₀) (cp : ∀ μ x, ContinuousAt (fun z => 𝓅 z μ x) z₀)
    (eA : ∀ μ x, x ∈ bondsOf (RetainedSmallField.fineSet S X) μ → 𝒜 z₀ μ x = A μ x) (ep : ∀ μ x, IsInteriorBond S (RetainedSmallField.fineSet S X) μ x → 𝓅 z₀ μ x = p μ x) :
    ∀ᶠ z in 𝓝 z₀, ExplicitConditions S G βd Ω j X d' ρ₀' ρ₁' CJ' (𝒰 z) (𝒥 z) U (𝒜 z) K ψ (𝓅 z) := by
  -- the configuration `e^{ia₀A'}U` on the whole lattice, whose plaquettes in `X` are those of the pair
  let 𝒱 : Λ → Config N (SequenceAverages.N0 S) := fun z μ x => expU ((Complex.I * aC S) • 𝒜 z μ x) * U μ x
  have cV : ∀ μ x, ContinuousAt (fun z => 𝒱 z μ x) z₀ := fun μ x =>
    ((continuous_expU.continuousAt (x := (Complex.I * aC S) • 𝒜 z₀ μ x)).comp (f := fun z => (Complex.I * aC S) • 𝒜 z μ x) ((cA μ x).fun_const_smul _)).mul continuousAt_const
  have hplaq : ∀ z μ ν x, PlaqIn (RetainedSmallField.fineSet S X) μ ν x → CoreLean.plaq (𝒰 z) μ ν x = CoreLean.plaq (𝒱 z) μ ν x := fun z μ ν x hP =>
    plaq_congr_in (fun κ y hy => hrep z κ y hy) hP
  have hplaq₀ : ∀ μ ν x, PlaqIn (RetainedSmallField.fineSet S X) μ ν x → CoreLean.plaq (𝒱 z₀) μ ν x = CoreLean.plaq Ub μ ν x := fun μ ν x hP =>
    plaq_congr_in (fun κ y hy => by rw [h.rep κ y hy, ← eA κ y hy]) hP
  have H1 : ∀ᶠ z in 𝓝 z₀, ∀ (i : Fin (j + 1)) x μ ν, InLayer S Ω j i x → PlaqIn (RetainedSmallField.fineSet S X) μ ν x → μ ≠ ν →
      hs (((CoreLean.plaq (𝒱 z) μ ν x : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) - 1) < d' i * ρ₀' i * (a0 S / sp S.L S.k i) ^ 2 := by
    refine eventually_all.2 fun i => eventually_all.2 fun x => eventually_all.2 fun μ => eventually_all.2 fun ν => eventually_imp_distrib_left.2 fun hi =>
      eventually_imp_distrib_left.2 fun hP => eventually_imp_distrib_left.2 fun hμ => ?_
    have c1 : ContinuousAt (fun z => CoreLean.plaq (𝒱 z) μ ν x) z₀ := by
      simp only [CoreLean.plaq_eq]
      exact (((cV μ x).mul (cV ν _)).mul (cV μ _).inv).mul (cV ν x).inv
    have c2 : ContinuousAt (fun z => hs (((CoreLean.plaq (𝒱 z) μ ν x : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) - 1)) z₀ :=
      continuous_hs.continuousAt.comp ((Units.continuous_val.continuousAt.comp c1).sub continuousAt_const)
    refine c2.tendsto.eventually_lt_const ?_
    rw [hplaq₀ μ ν x hP]
    exact (h.plaq_pair i x hi μ ν hμ hP).trans_lt (mul_lt_mul_of_pos_right (h₀ i (Nat.le_of_lt_succ i.2)) (pow_pos (div_pos (a0_pos S) (Lattices.sp_pos S.Lpos _)) 2))
  have H2 : ∀ᶠ z in 𝓝 z₀, ∀ (i : Fin (j + 1)) x μ, InLayer S Ω j i x → x ∈ bondsOf (RetainedSmallField.fineSet S X) μ → sp S.L S.k i * ‖𝒜 z μ x‖ < d' i * ρ₁' i := by
    refine eventually_all.2 fun i => eventually_all.2 fun x => eventually_all.2 fun μ => eventually_imp_distrib_left.2 fun hi => eventually_imp_distrib_left.2 fun hx => ?_
    have c1 : ContinuousAt (fun z => sp S.L S.k i * ‖𝒜 z μ x‖) z₀ := continuousAt_const.mul (cA μ x).norm
    refine c1.tendsto.eventually_lt_const ?_
    rw [eA μ x hx]
    exact (h.form_sup i x hi μ hx).trans_lt (h₁ i (Nat.le_of_lt_succ i.2))
  have H3 : ∀ᶠ z in 𝓝 z₀, ∀ (i : Fin (j + 1)) x μ ν, InLayer S Ω j i x → PlaqIn (RetainedSmallField.fineSet S X) μ ν x →
      sp S.L S.k i ^ 2 * ‖Transports.gradU (aC S) U (𝒜 z) (μ, ν) x‖ < d' i * ρ₁' i := by
    refine eventually_all.2 fun i => eventually_all.2 fun x => eventually_all.2 fun μ => eventually_all.2 fun ν => eventually_imp_distrib_left.2 fun hi =>
      eventually_imp_distrib_left.2 fun hP => ?_
    have c1 : ContinuousAt (fun z => Transports.gradU (aC S) U (𝒜 z) (μ, ν) x) z₀ :=
      (((continuousAt_const.mul (cA ν _)).mul continuousAt_const).sub (cA ν x)).const_smul (aC S)⁻¹
    have c2 : ContinuousAt (fun z => sp S.L S.k i ^ 2 * ‖Transports.gradU (aC S) U (𝒜 z) (μ, ν) x‖) z₀ := continuousAt_const.mul c1.norm
    refine c2.tendsto.eventually_lt_const ?_
    have e : Transports.gradU (aC S) U (𝒜 z₀) (μ, ν) x = Transports.gradU (aC S) U A (μ, ν) x := by
      change Dfw (aC S) U μ (𝒜 z₀ ν) x = Dfw (aC S) U μ (A ν) x
      unfold Dfw
      rw [eA ν x ⟨hP.1, hP.2.2.1⟩, eA ν _ ⟨hP.2.1, hP.2.2.2⟩]
    rw [e]
    exact (h.form_grad i x hi μ ν hP).trans_lt (h₁ i (Nat.le_of_lt_succ i.2))
  have H4 : ∀ᶠ z in 𝓝 z₀, ∀ (i : Fin (j + 1)) x μ, InLayer S Ω j i x → IsInteriorBond S (RetainedSmallField.fineSet S X) μ x →
      sp S.L S.k i ^ 3 * ‖𝓅 z μ x‖ < d' i * (ρ₀' i / CJ') := by
    refine eventually_all.2 fun i => eventually_all.2 fun x => eventually_all.2 fun μ => eventually_imp_distrib_left.2 fun hi => eventually_imp_distrib_left.2 fun hx => ?_
    have c1 : ContinuousAt (fun z => sp S.L S.k i ^ 3 * ‖𝓅 z μ x‖) z₀ := continuousAt_const.mul (cp μ x).norm
    refine c1.tendsto.eventually_lt_const ?_
    rw [ep μ x hx]
    exact (h.p_sup i x hi μ hx).trans_lt (h₂ i (Nat.le_of_lt_succ i.2))
  filter_upwards [H1, H2, H3, H4] with z k1 k2 k3 k4
  exact
    { rep := hrep z
      real_mem := h.real_mem
      pair_mem := hU z
      form_mem := hA z
      plaq_real := fun i x hi μ ν hμ hP => (h.plaq_real i x hi μ ν hμ hP).trans (mul_le_mul_of_nonneg_right (h₀ i hi.le).le (sq_nonneg _))
      plaq_pair := fun i x hi μ ν hμ hP => by
        rw [hplaq z μ ν x hP]
        exact (k1 ⟨i, Nat.lt_succ_of_le hi.le⟩ x μ ν hi hP hμ).le
      form_sup := fun i x hi μ hx => (k2 ⟨i, Nat.lt_succ_of_le hi.le⟩ x μ hi hx).le
      form_grad := fun i x hi μ ν hP => (k3 ⟨i, Nat.lt_succ_of_le hi.le⟩ x μ ν hi hP).le
      K_mem := h.K_mem
      ψ_mem := h.ψ_mem
      p_mem := hp z
      K_skew := h.K_skew
      second := hsec z
      K_sup := fun i x hi μ ν hμ hP => (h.K_sup i x hi μ ν hμ hP).trans (h₂ i hi.le).le
      K_holder := fun i x hi μ ν x' γ hμ hb hx hd hγ => (h.K_holder i x hi μ ν x' γ hμ hb hx hd hγ).trans (h₂ i hi.le).le
      ψ_sup := fun i x hi hx => (h.ψ_sup i x hi hx).trans (h₂ i hi.le).le
      ψ_holder := fun i x hi x' γ hb hx hd hγ => (h.ψ_holder i x hi x' γ hb hx hd hγ).trans (h₂ i hi.le).le
      p_sup := fun i x hi μ hx => (k4 ⟨i, Nat.lt_succ_of_le hi.le⟩ x μ hi hx).le }

end CoreLean.WilsonLoop

end
