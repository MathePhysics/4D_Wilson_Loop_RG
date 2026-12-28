module

public import CoreLean.PairTerms8
public import CoreLean.WilsonLoop.Core.PairSpaceChart
public import CoreLean.PairNear
public import CoreLean.StepActSpace

@[expose] public section

/-! # `thm:fluctuation-integral`(ii): the activities are holomorphic on the space of pairs

BALABAN_CORE.tex, proof of `thm:fluctuation-integral`: `𝖧(Z; ·)` is holomorphic along the families of representatives with one
real part (`Hp_holo`). The pairs `(e^{ia₀A''}U, 𝐉'')` with `(A'', 𝐉'')` near the data `(A', 𝐉)` of a representative are
representatives with the same `U`, `K`, `ψ`, with `p + 𝐉'' - 𝐉`, and with radii as close to the given ones as we please, by the
continuity of (i)-(iii) and `derived_near` for (iv); the radii of the theorem leave the room (`SpaceRadii.room`). So `𝖧(Z; ·)`
is holomorphic in `(A'', 𝐉'')`, and hence on the manifold of the pairs (`PairTerms.holo_of_coords`).
* `StepGeometry.stepRep_eventually`, `StepGeometry.exists_stepRep`, `FluctStep.SpaceRadii.room`, `FluctStep.Hp_analyticAt`,
  `Hp_coords`. -/

open Set MeasureTheory Filter
open scoped Classical Matrix Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkBridge WalkLocal PartitionUnity MultiscaleAverages
  RetainedGauge RetainedUnit SequenceOperators CompressedInverse ConcretePairing RetainedSmallField ComplexGauss
  ConjAlgebra ActStep Contracted Contracted.Grid RetainedVariational

variable {N : ℕ} [NeZero N]

variable {G : GaugeGroup N} {hG : G.LieInput} {R₀ : SeqDom} {P₀ : DerivedConstants hG R₀.L} {ν : SettingNumbers}
  {κ mm aV0 aV1 B₃ εBF cloc : ℝ} {k n mM : ℕ} {ρ : RefNumbers} {α₀ α₁ E₀ : ℝ}

namespace StepGeometry

variable {𝒢 : StepGeometry hG R₀ P₀ ν κ mm aV0 aV1 B₃ εBF cloc k n mM} {Z : Set 𝒢.Tr} {Br : ℝ} {hBr : 1 ≤ Br} {a₀ a₁ : ℝ}
  {q : PairOn (N := N) 𝒢.S Z} {U : SupportedConfig 𝒢.S (RetainedSmallField.fineSet 𝒢.S Z) N}
  {A' : XBonds 𝒢.S Z → Matrix (Fin N) (Fin N) ℂ} {K : Form2 N (SequenceAverages.N0 𝒢.S)}
  {ψ : Form0 N (SequenceAverages.N0 𝒢.S)} {p : Form1 N (SequenceAverages.N0 𝒢.S)}

/-- The coordinates of a representative. -/
def _root_.CoreLean.RetainedSmallField.PairSpaceRep.coord {S : SeqDom} {Q : PairSetting hG S} {j : ℕ} {Z : Set (Tor (ellT S.L S.mT))}
    {a₀ a₁ g₀ : ℝ} {q : PairOn (N := N) S Z} {U : SupportedConfig S (RetainedSmallField.fineSet S Z) N}
    {A' : XBonds S Z → Matrix (Fin N) (Fin N) ℂ} (h : PairSpaceRep Q j Z a₀ a₁ g₀ q U A') : PairTerms.PCX hG S Z :=
  (fun b => ⟨A' b, (GaugeGroup.mem_lieCSubmodule hG).2 (h.form_mem b)⟩,
    fun b => ⟨q.2 b, (GaugeGroup.mem_lieCSubmodule hG).2 (h.second_mem b)⟩)

lemma _root_.CoreLean.RetainedSmallField.PairSpaceRep.mkPair_coord {S : SeqDom} {Q : PairSetting hG S} {j : ℕ}
    {Z : Set (Tor (ellT S.L S.mT))} {a₀ a₁ g₀ : ℝ} {q : PairOn (N := N) S Z}
    {U : SupportedConfig S (RetainedSmallField.fineSet S Z) N} {A' : XBonds S Z → Matrix (Fin N) (Fin N) ℂ}
    (h : PairSpaceRep Q j Z a₀ a₁ g₀ q U A') : PairTerms.mkPair hG S U h.coord = q :=
  Prod.ext (funext fun b => (h.rep b).symm) rfl

/-- **The pairs near a representative are representatives** with the same real part and forms `K`, `ψ`. -/
theorem stepRep_eventually (h : 𝒢.StepRep Br hBr Z a₀ a₁ q U A' K ψ p) {ε : ℝ} (hε : 0 < ε)
    (hD : ∃ r : ℝ, 0 < r ∧ ∀ (A₂ : XBonds 𝒢.S Z → Matrix (Fin N) (Fin N) ℂ) (q₂ : PairOn (N := N) 𝒢.S Z), (∀ b, A₂ b ∈ G.lieC) →
      (∀ b, ‖A₂ b - A' b‖ ≤ r) → (∀ b, q₂.1 b = expU ((Complex.I * PairConcrete.aC 𝒢.S) • A₂ b) * U b) →
      DerivedBounds 𝒢.S 𝒢.Q.P 𝒢.Q.mc 𝒢.Q.mc_le 𝒢.Q.m₁_le (n + 1) Z (a₀ + ε)
        (supportedConfigValue 𝒢.S (RetainedSmallField.fineSet 𝒢.S Z) U) (pairConfig 𝒢.S q₂)) :
    ∀ᶠ z in 𝓝 h.rep.coord, 𝒢.StepRep Br hBr Z (a₀ + ε) (a₁ + ε) (PairTerms.mkPair hG 𝒢.S U z) U
      (PairTerms.coordA hG 𝒢.S Z z) K ψ (p + (formValue 𝒢.S Z (PairTerms.coordJ hG 𝒢.S Z z) - formValue 𝒢.S Z q.2)) := by
  have hsp := Lattices.sp_pos (k := 𝒢.S.k) 𝒢.S.Lpos (n + 1)
  have hm := h.rep.mono (le_add_of_nonneg_right hε.le : a₀ ≤ a₀ + ε) (le_add_of_nonneg_right hε.le : a₁ ≤ a₁ + ε)
    (le_add_of_nonneg_right hε.le : a₀ ≤ a₀ + ε)
  obtain ⟨r, hr, hD⟩ := hD
  have hA : Continuous fun z : PairTerms.PCX hG 𝒢.S Z => formValue 𝒢.S Z (PairTerms.coordA hG 𝒢.S Z z) :=
    ((PairTerms.formValueL 𝒢.S Z).comp (PairTerms.coordA hG 𝒢.S Z)).continuous
  have hJ : Continuous fun z : PairTerms.PCX hG 𝒢.S Z => formValue 𝒢.S Z (PairTerms.coordJ hG 𝒢.S Z z) :=
    ((PairTerms.formValueL 𝒢.S Z).comp (PairTerms.coordJ hG 𝒢.S Z)).continuous
  have hJ0 : formValue 𝒢.S Z (PairTerms.coordJ hG 𝒢.S Z h.rep.coord) = formValue 𝒢.S Z q.2 := rfl
  -- (ii)
  have F1 : ∀ᶠ z in 𝓝 h.rep.coord, sp 𝒢.S.L 𝒢.S.k (n + 1) * sup1On 𝒢.S Z (formValue 𝒢.S Z (PairTerms.coordA hG 𝒢.S Z z)) ≤ a₁ + ε :=
    PairTerms.ev_supOn_le (P := fun q : Fin 4 × Site (SequenceAverages.N0 𝒢.S) =>
        q.2 ∈ bondsOf (RetainedSmallField.fineSet 𝒢.S Z) q.1)
      (f := fun z q => ‖formValue 𝒢.S Z (PairTerms.coordA hG 𝒢.S Z z) q.1 q.2‖)
      (fun a => ((continuous_apply a.2).comp ((continuous_apply a.1).comp hA)).norm.continuousAt)
      (fun _ _ => norm_nonneg _) hsp h.rep.form_sup hε
  have F2 : ∀ᶠ z in 𝓝 h.rep.coord, sp 𝒢.S.L 𝒢.S.k (n + 1) ^ 2 *
      supGradOn 𝒢.S Z (supportedConfigValue 𝒢.S (RetainedSmallField.fineSet 𝒢.S Z) U)
        (formValue 𝒢.S Z (PairTerms.coordA hG 𝒢.S Z z)) ≤ a₁ + ε := by
    refine PairTerms.ev_supOn_le (P := fun q : Fin 4 × Fin 4 × Site (SequenceAverages.N0 𝒢.S) =>
        LatticePaths.PlaqIn (RetainedSmallField.fineSet 𝒢.S Z) q.1 q.2.1 q.2.2)
      (f := fun z q => ‖Transports.gradU (PairConcrete.aC 𝒢.S) (supportedConfigValue 𝒢.S (RetainedSmallField.fineSet 𝒢.S Z) U)
        (formValue 𝒢.S Z (PairTerms.coordA hG 𝒢.S Z z)) (q.1, q.2.1) q.2.2‖)
      (fun a => ?_) (fun _ _ => norm_nonneg _) (by positivity) h.rep.form_grad hε
    have hg : Continuous (fun F : Form1 N (SequenceAverages.N0 𝒢.S) => ‖Transports.gradU (PairConcrete.aC 𝒢.S)
        (supportedConfigValue 𝒢.S (RetainedSmallField.fineSet 𝒢.S Z) U) F (a.1, a.2.1) a.2.2‖) := by
      unfold Transports.gradU Dfw Ad
      fun_prop
    exact (hg.comp hA).continuousAt
  -- (iii)
  have F3 : ∀ᶠ z in 𝓝 h.rep.coord, ∀ μ ν x, μ ≠ ν → LatticePaths.PlaqIn (RetainedSmallField.fineSet 𝒢.S Z) μ ν x →
      hs ((plaq (pairConfig 𝒢.S (PairTerms.mkPair hG 𝒢.S U z)) μ ν x : Matrix (Fin N) (Fin N) ℂ) - 1) ≤
        (a₀ + ε) * (a0 𝒢.S / sp 𝒢.S.L 𝒢.S.k (n + 1)) ^ 2 := by
    have ha2 : 0 < (a0 𝒢.S / sp 𝒢.S.L 𝒢.S.k (n + 1)) ^ 2 := by
      have := SequenceAverages.a0_pos 𝒢.S; positivity
    refine Filter.eventually_all.2 fun μ => Filter.eventually_all.2 fun ν => Filter.eventually_all.2 fun x => ?_
    by_cases hp : μ ≠ ν ∧ LatticePaths.PlaqIn (RetainedSmallField.fineSet 𝒢.S Z) μ ν x
    · have hc : ContinuousAt (fun z => hs ((plaq (pairConfig 𝒢.S (PairTerms.mkPair hG 𝒢.S U z)) μ ν x :
          Matrix (Fin N) (Fin N) ℂ) - 1)) h.rep.coord := by
        simp only [plaq_eq, Units.val_mul]
        exact PairTerms.hs_cont.continuousAt.comp ((((
          (PairTerms.cfg_analyticAt U h.rep.coord μ x).1.continuousAt.mul
          (PairTerms.cfg_analyticAt U h.rep.coord ν (x + unit _ μ)).1.continuousAt).mul
          (PairTerms.cfg_analyticAt U h.rep.coord μ (x + unit _ ν)).2.continuousAt).mul
          (PairTerms.cfg_analyticAt U h.rep.coord ν x).2.continuousAt).sub continuousAt_const)
      have h0 := h.rep.plaq_bound μ ν x hp.1 hp.2
      rw [← h.rep.mkPair_coord] at h0
      have hlt := h0.trans_lt (mul_lt_mul_of_pos_right (lt_add_of_pos_right a₀ hε) ha2)
      exact (hc.eventually (gt_mem_nhds hlt)).mono fun z hz _ _ => hz.le
    · exact Eventually.of_forall fun z h1 h2 => absurd ⟨h1, h2⟩ hp
  have F4 : ∀ᶠ z in 𝓝 h.rep.coord, sp 𝒢.S.L 𝒢.S.k (n + 1) ^ 3 * supInteriorOn 𝒢.S Z
      (p + (formValue 𝒢.S Z (PairTerms.coordJ hG 𝒢.S Z z) - formValue 𝒢.S Z q.2)) ≤ a₀ + ε := by
    refine PairTerms.ev_supOn_le (P := fun q : Fin 4 × Site (SequenceAverages.N0 𝒢.S) =>
        IsInteriorBond 𝒢.S (RetainedSmallField.fineSet 𝒢.S Z) q.1 q.2)
      (f := fun z a => ‖(p + (formValue 𝒢.S Z (PairTerms.coordJ hG 𝒢.S Z z) - formValue 𝒢.S Z q.2)) a.1 a.2‖)
      (fun a => ?_) (fun _ _ => norm_nonneg _) (by positivity) ?_ hε
    · exact (continuous_const.add (((continuous_apply a.2).comp ((continuous_apply a.1).comp hJ)).sub
        continuous_const)).norm.continuousAt
    · have e : p + (formValue 𝒢.S Z (PairTerms.coordJ hG 𝒢.S Z h.rep.coord) - formValue 𝒢.S Z q.2) = p := by
        rw [hJ0, sub_self, add_zero]
      exact (congrArg (fun w => sp 𝒢.S.L 𝒢.S.k (n + 1) ^ 3 * supInteriorOn 𝒢.S Z w) e).le.trans h.div.p_sup
  -- (iv)
  have F5 : ∀ᶠ z in 𝓝 h.rep.coord, ∀ b, ‖PairTerms.coordA hG 𝒢.S Z z b - A' b‖ ≤ r := by
    refine Filter.eventually_all.2 fun b => ?_
    have hc : Continuous fun z => ‖PairTerms.coordA hG 𝒢.S Z z b - A' b‖ :=
      (((continuous_apply b).comp (PairTerms.coordA hG 𝒢.S Z).continuous).sub continuous_const).norm
    have h0 : ‖PairTerms.coordA hG 𝒢.S Z h.rep.coord b - A' b‖ < r := by
      rw [show PairTerms.coordA hG 𝒢.S Z h.rep.coord b = A' b from rfl, sub_self, norm_zero]; exact hr
    exact (hc.continuousAt.eventually (gt_mem_nhds h0)).mono fun z hz => hz.le
  filter_upwards [F1, F2, F3, F4, F5] with z h1 h2 h3 h4 h5
  have hdm := h.div.mono_size (le_add_of_nonneg_right hε.le : a₀ ≤ a₀ + ε)
  have hdiv : DivergenceFormsOn 𝒢.S hG 𝒢.Q.βd Z (supportedConfigValue 𝒢.S (RetainedSmallField.fineSet 𝒢.S Z) U) (n + 1) (a₀ + ε)
      (formValue 𝒢.S Z (PairTerms.mkPair hG 𝒢.S U z).2) K ψ
      (p + (formValue 𝒢.S Z (PairTerms.coordJ hG 𝒢.S Z z) - formValue 𝒢.S Z q.2)) :=
    { hdm with
      p_mem := fun μ x hx => (G.lieCSubmodule hG).add_mem (hdm.p_mem μ x hx)
        ((G.lieCSubmodule hG).sub_mem (PairTerms.formValue_mem (fun b => (z.2 b).2) μ x)
          (PairTerms.formValue_mem h.rep.second_mem μ x))
      eq := fun μ x hx => by
        have h' := hdm.eq μ x hx
        show formValue 𝒢.S Z (PairTerms.coordJ hG 𝒢.S Z z) μ x = _
        simp only [Pi.add_apply, Pi.sub_apply]
        rw [h']
        abel
      p_sup := h4 }
  exact
    { rep :=
        { second_mem := fun b => (z.2 b).2
          rep := fun _ => rfl
          real_mem := hm.real_mem
          real_plaq := hm.real_plaq
          real_boxes := hm.real_boxes
          form_mem := fun b => (z.1 b).2
          form_sup := h1
          form_grad := h2
          plaq_bound := h3
          second_size := ⟨h.rep.second_size.1.trans (le_add_of_nonneg_right hε.le), K, ψ, _, hdiv⟩
          derived := hD _ _ (fun b => (z.1 b).2) h5 fun _ => rfl }
      boxes := fun B hB => (h.boxes B hB).mono (boxBound_mono 𝒢.S (n + 1) B
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hε.le) (zero_le_one.trans hBr)))
      div := hdiv
      skew := h.skew }

/-- **The gauges of the boxes with a form in `𝔤`**: the form of `eq:pair-space-real` at a gauge field lies in `𝔤` if the bound
is small (`lem:logarithm`(ii)). -/
theorem boxGaugeG_of_boxGauge {S : SeqDom} {r : ℝ} (hr : G.IsLogRadius r) {U : Config N (SequenceAverages.N0 S)} {j : ℕ}
    {B : CoverGridBox} {K : ℝ} (hU : ∀ μ x, U μ x ∈ G.carrier) (hK : Real.exp (a0 S * (K / sp S.L S.k j)) - 1 ≤ r)
    (h : BoxGauge (G := G) S U j B K) : WalkFamilies.BoxGaugeG G S U j B K := by
  obtain ⟨v, A, h1, h2, h3, h4⟩ := h
  refine ⟨v, A, h1, fun μ x hx hx' => ?_, h2, h3, h4⟩
  have ha := SequenceAverages.a0_pos S
  have hsp := Lattices.sp_pos (k := S.k) S.Lpos j
  have hmem : expU (Complex.I • ((a0 S : ℂ) • A μ x)) ∈ G.carrier := by
    rw [← h2 μ x hx hx']
    exact G.carrier.mul_mem (G.carrier.mul_mem (h1 x hx) (hU _ _)) (G.carrier.inv_mem (h1 _ hx'))
  have hn : ‖(a0 S : ℂ) • A μ x‖ ≤ a0 S * (K / sp S.L S.k j) := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg ha.le]
    exact mul_le_mul_of_nonneg_left ((le_div_iff₀' hsp).2 (h3 μ x hx hx')) ha.le
  have hlie := hr.mem_lie_of_expU_mem hmem ((sub_le_sub_right (Real.exp_le_exp.2 hn) 1).trans hK)
  have h5 := G.smul_mem_lie hlie (a0 S)⁻¹
  rwa [smul_smul, ← Complex.ofReal_mul, inv_mul_cancel₀ ha.ne', Complex.ofReal_one, one_smul] at h5

/-- **A pair of the space has a representative** in the form `StepRep`, for small radii. -/
theorem exists_stepRep {r : ℝ} (hr : G.IsLogRadius r) (hK : Real.exp (20 * ((𝒢.S.L : ℝ) ^ 𝒢.S.mM * (Br * a₀))) - 1 ≤ r)
    (ha₀ : 0 ≤ a₀) (hN : 2 * (𝒢.S.L ^ (n + 1) + 2) < SequenceAverages.N0 𝒢.S)
    (h : PairSpaceRep (𝒢.Q.withBr Br hBr) (n + 1) Z a₀ a₁ a₀ q U A') : ∃ K ψ p, 𝒢.StepRep Br hBr Z a₀ a₁ q U A' K ψ p := by
  obtain ⟨-, K, ψ, p, hdiv⟩ := h.second_size
  have hU : ∀ μ x, supportedConfigValue 𝒢.S (RetainedSmallField.fineSet 𝒢.S Z) U μ x ∈ G.carrier := fun μ x => by
    unfold supportedConfigValue
    split_ifs with hb
    · exact h.real_mem _
    · exact G.carrier.one_mem
  refine ⟨restrK 𝒢.S Z K, restrψ 𝒢.S Z ψ, p, h, fun B hB => ?_,
    hdiv.congr_forms hN (restrK_agree K) (restrψ_agree ψ), fun μ ν x => ?_⟩
  · refine boxGaugeG_of_boxGauge hr hU ((sub_le_sub_right (Real.exp_le_exp.2 ?_) 1).trans hK) (h.real_boxes B hB)
    have hs := Lattices.sp_pos (k := 𝒢.S.k) 𝒢.S.Lpos (n + 1)
    have ha := SequenceAverages.a0_pos 𝒢.S
    have hL : (0 : ℝ) < 𝒢.S.L := by exact_mod_cast 𝒢.S.Lpos
    have hc : ((Finset.univ.sup B.cells : ℕ) : ℝ) ≤ 20 * 𝒢.S.L := by
      exact_mod_cast Finset.sup_le fun μ _ => hB.1 μ
    have e1 : boxSide 𝒢.S (n + 1) B / sp 𝒢.S.L 𝒢.S.k (n + 1) = ((Finset.univ.sup B.cells : ℕ) : ℝ) * (𝒢.S.L : ℝ) ^ 𝒢.S.mM := by
      unfold boxSide gridSide
      push_cast
      field_simp
    have h2 : (𝒢.S.L : ℝ) * a0 𝒢.S ≤ sp 𝒢.S.L 𝒢.S.k (n + 1) := by
      have h3 : sp 𝒢.S.L 𝒢.S.k 1 ≤ sp 𝒢.S.L 𝒢.S.k (n + 1) := SeqDom.sp_mono 𝒢.S (by omega)
      have h4 : sp 𝒢.S.L 𝒢.S.k 1 = (𝒢.S.L : ℝ) * a0 𝒢.S := by unfold sp a0; rw [pow_one]
      linarith only [h3, h4]
    have h0 : 0 ≤ (𝒢.S.L : ℝ) ^ 𝒢.S.mM * (Br * a₀) := by
      have := zero_le_one.trans hBr
      positivity
    show a0 𝒢.S * (boxSide 𝒢.S (n + 1) B / sp 𝒢.S.L 𝒢.S.k (n + 1) * Br * a₀ / sp 𝒢.S.L 𝒢.S.k (n + 1)) ≤ _
    rw [e1, ← mul_div_assoc, div_le_iff₀ hs]
    calc a0 𝒢.S * (((Finset.univ.sup B.cells : ℕ) : ℝ) * (𝒢.S.L : ℝ) ^ 𝒢.S.mM * Br * a₀)
        = a0 𝒢.S * ((Finset.univ.sup B.cells : ℕ) : ℝ) * ((𝒢.S.L : ℝ) ^ 𝒢.S.mM * (Br * a₀)) := by ring
      _ ≤ a0 𝒢.S * (20 * 𝒢.S.L) * ((𝒢.S.L : ℝ) ^ 𝒢.S.mM * (Br * a₀)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc ha.le) h0
      _ = 20 * ((𝒢.S.L : ℝ) ^ 𝒢.S.mM * (Br * a₀)) * (𝒢.S.L * a0 𝒢.S) := by ring
      _ ≤ 20 * ((𝒢.S.L : ℝ) ^ 𝒢.S.mM * (Br * a₀)) * sp 𝒢.S.L 𝒢.S.k (n + 1) :=
          mul_le_mul_of_nonneg_left h2 (mul_nonneg (by norm_num) h0)
  · unfold restrK
    by_cases hp : μ ≠ ν ∧ LatticePaths.PlaqIn (RetainedSmallField.fineSet 𝒢.S Z) μ ν x
    · rw [ite_eq_left hp, ite_eq_left ⟨Ne.symm hp.1, RetainedSmallField.plaqIn_swap hp.2⟩]
      exact hdiv.K_skew μ ν x hp.1 hp.2
    · have hp' : ¬ (ν ≠ μ ∧ LatticePaths.PlaqIn (RetainedSmallField.fineSet 𝒢.S Z) ν μ x) := fun h' =>
        hp ⟨Ne.symm h'.1, RetainedSmallField.plaqIn_swap h'.2⟩
      rw [ite_eq_right hp, ite_eq_right hp', neg_zero]

end StepGeometry

namespace FluctStep

variable {𝔫 : FluctNums} {𝒢 : StepGeometry hG R₀ P₀ ν κ mm aV0 aV1 B₃ εBF cloc k n mM} {𝒞 : StepCouplings ρ 𝒢 α₀ α₁ E₀}
  (X : FluctStep 𝔫 𝒢 𝒞) (𝒱 : LAPots 𝔫 hG R₀ P₀ ν κ mm aV0 aV1 B₃ εBF cloc k n mM ρ α₀ α₁ E₀)

/-- **The room of the radii**: `𝖧(Z; ·)` is formed at slightly larger radii than those of the theorem. -/
theorem SpaceRadii.room {X : FluctStep 𝔫 𝒢 𝒞} {Br a₀ a₁ : ℝ} (hBr : 1 ≤ Br) (h : X.SpaceRadii Br a₀ a₁) :
    ∃ ε : ℝ, 0 < ε ∧ X.Radii Br (a₀ + ε) (a₁ + ε) := by
  obtain ⟨g, hg⟩ : ∃ g, g = gamF 𝔫.CA 𝒢.S.L ((𝒢.S.L : ℝ) ^ 𝒢.S.mM) 𝔫.F.cGam' 𝔫.γ 𝔫.csp := ⟨_, rfl⟩
  have h0 := h.pos₀
  have h1 := h.pos₁
  have hs : Br * a₀ + a₁ ≤ g := hg ▸ h.sum
  have hB0 : 0 < Br := by linarith only [hBr]
  have hg0 : 0 < g := by have := mul_pos hB0 h0; linarith only [this, hs, h1]
  refine ⟨min (min (a₀ / 6) (a₁ / 2)) (g / (14 * Br + 1)), by positivity, ?_⟩
  obtain ⟨ε, hε⟩ : ∃ ε, ε = min (min (a₀ / 6) (a₁ / 2)) (g / (14 * Br + 1)) := ⟨_, rfl⟩
  rw [← hε]
  have hε0 : 0 < ε := by rw [hε]; positivity
  have e1 : ε ≤ a₀ / 6 := hε ▸ (min_le_left _ _).trans (min_le_left _ _)
  have e2 : ε ≤ a₁ / 2 := hε ▸ (min_le_left _ _).trans (min_le_right _ _)
  have e3 : ε * (14 * Br + 1) ≤ g := (le_div_iff₀ (by positivity)).1 (hε ▸ min_le_right _ _)
  have e4 : ε ≤ ε * Br := le_mul_of_one_le_right hε0.le hBr
  refine ⟨by linarith only [h0, hε0], by linarith only [h1, hε0], ?_, by linarith only [h.seven, e1],
    by linarith only [h.three, e2], ?_⟩
  · rw [← hg]
    have e5 : 7 * (Br * (a₀ + ε) + (a₁ + ε)) = 7 * (Br * a₀ + a₁) + 7 * (ε * Br) + 7 * ε := by ring
    rw [e5]
    linarith only [hs, e3, e4, hε0]
  · have h5 := h.five
    have hα₁ : 0 < α₁ := by
      have hL : (0 : ℝ) < R₀.L := by exact_mod_cast R₀.Lpos
      exact pos_of_mul_pos_right ((mul_pos (by norm_num) h1).trans_le h.three) hL.le
    obtain ⟨c, hc⟩ : ∃ c, c = 𝔫.C₁₈ * (R₀.L : ℝ) ^ mM := ⟨_, rfl⟩
    have h5' : 5 * (c * a₀) ≤ α₁ := by rw [hc]; linarith only [h5]
    have e6 : 4 * 𝔫.C₁₈ * (R₀.L : ℝ) ^ mM * (a₀ + ε) = 4 * (c * (a₀ + ε)) := by rw [hc]; ring
    rw [e6]
    rcases le_total 0 c with hc0 | hc0
    · have h7 := mul_le_mul_of_nonneg_left (by linarith only [e1, h0] : 4 * (a₀ + ε) ≤ 5 * a₀) hc0
      linarith only [h7, h5']
    · have h7 := mul_nonpos_of_nonpos_of_nonneg hc0 (by linarith only [h0, hε0] : 0 ≤ a₀ + ε)
      linarith only [h7, hα₁]

/-- The radii of the theorem are radii at which the activities are formed. -/
theorem SpaceRadii.radii_of {X : FluctStep 𝔫 𝒢 𝒞} {Br a₀ a₁ : ℝ} (hBr : 1 ≤ Br) (h : X.SpaceRadii Br a₀ a₁) : X.Radii Br a₀ a₁ := by
  obtain ⟨ε, hε, hR⟩ := h.room hBr
  have h0 := h.pos₀
  have h1 := h.pos₁
  have h2 : 0 < Br * ε := mul_pos (zero_lt_one.trans_le hBr) hε
  refine ⟨h0, h1, lt_of_le_of_lt ?_ hR.sum, by linarith only [h.seven, h0], by linarith only [h.three, h1], ?_⟩
  · have e : 7 * (Br * (a₀ + ε) + (a₁ + ε)) = 7 * (Br * a₀ + a₁) + 7 * (Br * ε) + 7 * ε := by ring
    rw [e]
    linarith only [h2, hε]
  · have hα₁ : 0 < α₁ := by
      have hL : (0 : ℝ) < R₀.L := by exact_mod_cast R₀.Lpos
      exact pos_of_mul_pos_right ((mul_pos (by norm_num) h1).trans_le h.three) hL.le
    linarith only [h.five, hα₁]

/-- The radii are small if the number `γ` of the walks is. -/
theorem SpaceRadii.le_gamma {X : FluctStep 𝔫 𝒢 𝒞} {Br a₀ a₁ : ℝ} (hBr : 1 ≤ Br) (hR : X.SpaceRadii Br a₀ a₁) :
    8 * ((𝒢.S.L : ℝ) ^ 𝒢.S.mM * (Br * a₀ + a₁)) ≤ 𝔫.γ ∧ 8 * (Br * a₀ + a₁) ≤ 𝔫.γ := by
  obtain ⟨M, hMd⟩ : ∃ M, M = (𝒢.S.L : ℝ) ^ 𝒢.S.mM := ⟨_, rfl⟩
  have hM1 : 1 ≤ M := hMd ▸ X.one_le_M
  have hB0 : 0 < Br := zero_lt_one.trans_le hBr
  have h0 := hR.pos₀
  have h1 := hR.pos₁
  have hs : 8 * (M * (Br * a₀ + a₁)) ≤ 𝔫.γ := by
    obtain ⟨D, hDd⟩ : ∃ D, D = 1 + 𝔫.CA * M ^ (4 : ℕ) := ⟨_, rfl⟩
    have hD1 : 1 ≤ D := by
      have := mul_nonneg X.CA_nonneg (by positivity : 0 ≤ M ^ (4 : ℕ))
      linarith only [this, hDd]
    have h2 : Br * a₀ + a₁ ≤ 𝔫.γ / (8 * M * D) := by
      refine hR.sum.trans ((min_le_left _ _).trans ?_)
      rw [← hMd, ← hDd]
      exact div_le_div_of_nonneg_right (min_le_right _ _) (by positivity)
    have h3 := (le_div_iff₀ (by positivity : 0 < 8 * M * D)).1 h2
    have h4 := mul_le_mul_of_nonneg_left hD1 (by positivity : 0 ≤ 8 * (M * (Br * a₀ + a₁)))
    linarith only [h3, h4]
  rw [← hMd]
  exact ⟨hs, (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (by positivity) hM1) (by norm_num)).trans hs⟩

/-- The forms `A'` of the space are small. -/
theorem SpaceRadii.form_small {X : FluctStep 𝔫 𝒢 𝒞} {Br a₀ a₁ : ℝ} (hBr : 1 ≤ Br) (hR : X.SpaceRadii Br a₀ a₁)
    (hγ : 𝔫.γ ≤ 1 / 128) {W : Set 𝒢.Tr} {g₀ : ℝ} {q : PairOn (N := N) 𝒢.S W}
    {U : SupportedConfig 𝒢.S (RetainedSmallField.fineSet 𝒢.S W) N} {A' : XBonds 𝒢.S W → Matrix (Fin N) (Fin N) ℂ}
    (h : PairSpaceRep (𝒢.Q.withBr Br hBr) (n + 1) W a₀ a₁ g₀ q U A') (b) : ‖PairConcrete.aC 𝒢.S • A' b‖ ≤ 1 / 1024 := by
  have hsp := Lattices.sp_pos (k := 𝒢.S.k) 𝒢.S.Lpos (n + 1)
  have ha0 := SequenceAverages.a0_pos 𝒢.S
  have h2 : sp 𝒢.S.L 𝒢.S.k (n + 1) * ‖A' b‖ ≤ a₁ := by
    refine (mul_le_mul_of_nonneg_left ?_ hsp.le).trans h.form_sup
    have h := le_supOn (P := fun q : Fin 4 × Site (SequenceAverages.N0 𝒢.S) =>
        q.2 ∈ bondsOf (RetainedSmallField.fineSet 𝒢.S W) q.1)
      (f := fun q => ‖formValue 𝒢.S W A' q.1 q.2‖) (a := b.val) b.2
    rwa [formValue_on 𝒢.S A' b.2] at h
  have h3 : a0 𝒢.S ≤ sp 𝒢.S.L 𝒢.S.k (n + 1) := by
    have h4 := SeqDom.sp_mono 𝒢.S (Nat.zero_le (n + 1))
    have h5 : sp 𝒢.S.L 𝒢.S.k 0 = a0 𝒢.S := by unfold sp a0; rw [pow_zero, one_mul]
    linarith only [h4, h5]
  rw [norm_smul, show ‖PairConcrete.aC 𝒢.S‖ = a0 𝒢.S from (Complex.norm_real _).trans (Real.norm_of_nonneg ha0.le)]
  have h6 := mul_le_mul_of_nonneg_right h3 (norm_nonneg (A' b))
  have h7 : 0 ≤ Br * a₀ := mul_nonneg (zero_le_one.trans hBr) hR.pos₀.le
  linarith only [h2, h6, (hR.le_gamma hBr).2, hγ, h7]

/-- The pairs of the space have representatives in the form `StepRep`. -/
theorem SpaceRadii.exists_stepRep {X : FluctStep 𝔫 𝒢 𝒞} {Br a₀ a₁ : ℝ} (hBr : 1 ≤ Br) (hR : X.SpaceRadii Br a₀ a₁) {r : ℝ}
    (hr : G.IsLogRadius r) (hγ : 𝔫.γ ≤ Real.log (1 + r) / 3) {W : Set 𝒢.Tr} {q : PairOn (N := N) 𝒢.S W}
    {U : SupportedConfig 𝒢.S (RetainedSmallField.fineSet 𝒢.S W) N} {A' : XBonds 𝒢.S W → Matrix (Fin N) (Fin N) ℂ}
    (h : PairSpaceRep (𝒢.Q.withBr Br hBr) (n + 1) W a₀ a₁ a₀ q U A') : ∃ K ψ p, 𝒢.StepRep Br hBr W a₀ a₁ q U A' K ψ p := by
  refine StepGeometry.exists_stepRep hr ?_ hR.pos₀.le X.two_lt h
  have hr0 : 0 < r := hr.pos
  obtain ⟨M, hMd⟩ : ∃ M, M = (𝒢.S.L : ℝ) ^ 𝒢.S.mM := ⟨_, rfl⟩
  have hM0 : 0 < M := zero_lt_one.trans_le (hMd ▸ X.one_le_M)
  have hs := (hR.le_gamma hBr).1
  rw [← hMd] at hs ⊢
  have h2 : 20 * (M * (Br * a₀)) ≤ Real.log (1 + r) := by
    have h3 : 0 < M * a₁ := mul_pos hM0 hR.pos₁
    have h4 : 0 < M * (Br * a₀) := mul_pos hM0 (mul_pos (zero_lt_one.trans_le hBr) hR.pos₀)
    linarith only [hs, hγ, h3, h4]
  have h5 := (Real.exp_le_exp.2 h2).trans_eq (Real.exp_log (by linarith only [hr0]))
  linarith only [h5]

variable {Z : Finset (scaleGrid 𝒢.S (n + 1)).Idx} (hZ : Z ⊆ X.ΛF) (hZc : (scaleGrid 𝒢.S (n + 1)).Conn Z)

/-- **`𝖧(Z; ·)` is holomorphic along a family of pairs over one gauge field**, given in the coordinates `(A', 𝐉)`, near a representative, if
the pairs of the family are arguments of the classes of the old terms. -/
theorem Hp_analyticAt {Br : ℝ} (hBr : 1 ≤ Br) (hQ : Br ≤ 𝒢.Q.Br) {a₀ a₁ : ℝ} (hr : X.SpaceRadii Br a₀ a₁)
    {q : PairOn (N := N) 𝒢.S (X.gs Z)} {U : SupportedConfig 𝒢.S (RetainedSmallField.fineSet 𝒢.S (X.gs Z)) N}
    {A' : XBonds 𝒢.S (X.gs Z) → Matrix (Fin N) (Fin N) ℂ} {K : Form2 N (SequenceAverages.N0 𝒢.S)}
    {ψ : Form0 N (SequenceAverages.N0 𝒢.S)} {p : Form1 N (SequenceAverages.N0 𝒢.S)}
    (h : 𝒢.StepRep Br hBr (X.gs Z) a₀ a₁ q U A' K ψ p)
    (hD : ∀ δ : ℝ, 0 < δ → ∃ r : ℝ, 0 < r ∧ ∀ (A₂ : XBonds 𝒢.S (X.gs Z) → Matrix (Fin N) (Fin N) ℂ)
      (q₂ : PairOn (N := N) 𝒢.S (X.gs Z)), (∀ b, A₂ b ∈ G.lieC) → (∀ b, ‖A₂ b - A' b‖ ≤ r) →
      (∀ b, q₂.1 b = expU ((Complex.I * PairConcrete.aC 𝒢.S) • A₂ b) * U b) →
      DerivedBounds 𝒢.S 𝒢.Q.P 𝒢.Q.mc 𝒢.Q.mc_le 𝒢.Q.m₁_le (n + 1) (X.gs Z) (a₀ + δ)
        (supportedConfigValue 𝒢.S (RetainedSmallField.fineSet 𝒢.S (X.gs Z)) U) (pairConfig 𝒢.S q₂))
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V] {e : V → PairTerms.PCX hG 𝒢.S (X.gs Z)} {v₀ : V}
    (he : AnalyticAt ℂ e v₀) (he₀ : e v₀ = h.rep.coord)
    (ha : ∀ᶠ v in 𝓝 v₀, PairArgs 𝒢.OD 𝒞.T (X.gs Z) (PairTerms.mkPair hG 𝒢.S U (e v)) U) :
    AnalyticAt ℂ (fun v => X.Hp 𝒱 hZ hZc (PairTerms.mkPair hG 𝒢.S U (e v))) v₀ := by
  obtain ⟨ε, hε, hR⟩ := hr.room hBr
  obtain ⟨W, hW, hWo, hWc⟩ := eventually_nhds_iff.1 (he.eventually_analyticAt.and
    ((he.continuousAt.eventually (he₀ ▸ StepGeometry.stepRep_eventually h hε (hD ε hε))).and ha))
  let E : (Fin (Module.finrank ℂ V) → ℂ) ≃L[ℂ] V :=
    ContinuousLinearEquiv.ofFinrankEq (Module.finrank_fin_fun ℂ)
  have hE : ∀ y, E y ∈ W → AnalyticAt ℂ (fun y => e (E y)) y := fun y hy => (hW _ hy).1.comp (E.toContinuousLinearMap.analyticAt y)
  let f : X.RepFam Z _ (E ⁻¹' W) :=
    { isOpen := hWo.preimage E.continuous
      Br := Br
      hBr := hBr
      le_Br := hQ
      a₀ := a₀ + ε
      a₁ := a₁ + ε
      radii := hR
      U := U
      q := fun y => PairTerms.mkPair hG 𝒢.S U (e (E y))
      A' := fun y => PairTerms.coordA hG 𝒢.S (X.gs Z) (e (E y))
      K := fun _ => K
      ψ := fun _ => ψ
      p := fun y => p + (formValue 𝒢.S (X.gs Z) (PairTerms.coordJ hG 𝒢.S (X.gs Z) (e (E y))) - formValue 𝒢.S (X.gs Z) q.2)
      hA := fun y hy => ((PairTerms.coordA hG 𝒢.S (X.gs Z)).analyticAt _).comp (hE y hy)
      hK := fun _ _ => analyticAt_const
      hψ := fun _ _ => analyticAt_const
      hp := fun y hy => analyticAt_const.add ((((PairTerms.formValueL 𝒢.S (X.gs Z)).comp
        (PairTerms.coordJ hG 𝒢.S (X.gs Z))).analyticAt _).comp (hE y hy) |>.sub analyticAt_const)
      rep := fun y hy => (hW _ hy).2.1
      args := fun y hy => (hW _ hy).2.2 }
  have h1 := X.Hp_holo 𝒱 hZ hZc f (E.symm v₀) (show E (E.symm v₀) ∈ W by rw [E.apply_symm_apply]; exact hWc)
  have h2 := h1.comp_of_eq (E.symm.toContinuousLinearMap.analyticAt v₀) rfl
  refine h2.congr (Eventually.of_forall fun z => ?_)
  show X.Hp 𝒱 hZ hZc (PairTerms.mkPair hG 𝒢.S U (e (E (E.symm z)))) = _
  rw [E.apply_symm_apply]

end FluctStep

/-- **`thm:fluctuation-integral`(ii), the holomorphy in the coordinates**: for a small number `γ` of the walks the activities
`𝖧(Z; ·)` are holomorphic along the families `v ↦ (A', 𝐉)(v)` of arguments of the old terms over one gauge field at the pairs of the space
`𝔘^c_{n+1}(Z; α'₀, α'₁)`, and the forms `A'` are small. -/
theorem Hp_coords (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (R₀ : SeqDom) (P₀ : DerivedConstants hG R₀.L)
    (hP₀ : P₀.Good) : ∃ γ₀ : ℝ, 0 < γ₀ ∧ ∀ {ν : SettingNumbers} {κ mm aV0 aV1 B₃ εBF cloc : ℝ} {k n mM : ℕ} {ρ : RefNumbers}
      {α₀ α₁ E₀ : ℝ} {𝔫 : FluctNums} {𝒢 : StepGeometry hG R₀ P₀ ν κ mm aV0 aV1 B₃ εBF cloc k n mM}
      {𝒞 : StepCouplings ρ 𝒢 α₀ α₁ E₀} (X : FluctStep 𝔫 𝒢 𝒞)
      (𝒱 : LAPots 𝔫 hG R₀ P₀ ν κ mm aV0 aV1 B₃ εBF cloc k n mM ρ α₀ α₁ E₀),
      𝔫.γ ≤ γ₀ → P₀.ϱ ≤ ν.layer.ϱb → 2 * (27 + R₀.L) * R₀.L ^ ν.mc ≤ R₀.L ^ mM →
      ∀ {Z : Finset (scaleGrid 𝒢.S (n + 1)).Idx} (hZ : Z ⊆ X.ΛF) (hZc : (scaleGrid 𝒢.S (n + 1)).Conn Z) {Br : ℝ} (hBr : 1 ≤ Br),
      Br ≤ 𝒢.Q.Br → ∀ {a₀ a₁ : ℝ}, X.SpaceRadii Br a₀ a₁ →
      ∀ {q : PairOn (N := N) 𝒢.S (X.gs Z)} {U : SupportedConfig 𝒢.S (RetainedSmallField.fineSet 𝒢.S (X.gs Z)) N}
        {A' : XBonds 𝒢.S (X.gs Z) → Matrix (Fin N) (Fin N) ℂ}
        (h : PairSpaceRep (𝒢.Q.withBr Br hBr) (n + 1) (X.gs Z) a₀ a₁ a₀ q U A'),
      (∀ b, ‖PairConcrete.aC 𝒢.S • A' b‖ ≤ 1 / 1024) ∧
        ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V] {e : V → PairTerms.PCX hG 𝒢.S (X.gs Z)} {v₀ : V},
          AnalyticAt ℂ e v₀ → e v₀ = h.coord → (∀ᶠ v in 𝓝 v₀, PairArgs 𝒢.OD 𝒞.T (X.gs Z) (PairTerms.mkPair hG 𝒢.S U (e v)) U) →
          AnalyticAt ℂ (fun v => X.Hp 𝒱 hZ hZc (PairTerms.mkPair hG 𝒢.S U (e v))) v₀ := by
  haveI := RetainedUnit.compactSpace_carrier G hGc
  obtain ⟨a, ha, Hd⟩ := derived_near G hG hGc hconn R₀ P₀ hP₀
  obtain ⟨r, hr⟩ := GaugeGroup.exists_isLogRadius G
  have hr0 : 0 < r := hr.pos
  refine ⟨min (min a (1 / 128)) (Real.log (1 + r) / 3), lt_min (lt_min ha (by norm_num))
    (div_pos (Real.log_pos (by linarith only [hr0])) (by norm_num)), ?_⟩
  intro ν κ mm aV0 aV1 B₃ εBF cloc k n mM ρ α₀ α₁ E₀ 𝔫 𝒢 𝒞 X 𝒱 hγ hϱ hM Z hZ hZc Br hBr hQ a₀ a₁ hR q U A' hrep
  have hγa : 𝔫.γ ≤ a := hγ.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hγ1 : 𝔫.γ ≤ 1 / 128 := hγ.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hγr : 𝔫.γ ≤ Real.log (1 + r) / 3 := hγ.trans (min_le_right _ _)
  have h0 := hR.pos₀
  have h1 := hR.pos₁
  have hBa : a₀ ≤ Br * a₀ := le_mul_of_one_le_left h0.le hBr
  have hs1 := (hR.le_gamma hBr).2
  obtain ⟨K, ψ, p, h⟩ := hR.exists_stepRep hBr hr hγr hrep
  refine ⟨hR.form_small hBr hγ1 hrep, fun {V} _ _ _ {e v₀} he he₀ ha => X.Hp_analyticAt 𝒱 hZ hZc hBr hQ hR h ?_ he he₀ ha⟩
  intro δ hδ
  have hL := 𝒢.L_eq
  have hmM := 𝒢.mM_eq
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, e_ϱ, -⟩ := id 𝒢.numbers.P_eq
  refine Hd 𝒢.S (𝒢.Q.withBr Br hBr) hL 𝒢.numbers.P_eq ?_ ?_ h.rep ?_ ?_ δ hδ
  · show 𝒢.Q.P.ϱ ≤ 𝒢.Q.layer.ϱb
    rw [𝒢.numbers.layer_eq, e_ϱ]
    exact hϱ
  · show 2 * (27 + 𝒢.S.L) * 𝒢.S.L ^ 𝒢.Q.mc ≤ 𝒢.S.L ^ 𝒢.S.mM
    rw [hL, hmM, 𝒢.numbers.mc_eq]
    exact hM
  · linarith only [hs1, hγa, hBa, h1, h0]
  · linarith only [hs1, hγa, hBa, h1, h0]

end WalkFamilies
end CoreLean
