module

public import CoreLean.RemCubeQuad
public import CoreLean.DetHolo

@[expose] public section

/-! # The cube terms are holomorphic at the quadruples of a family

`lem:remainder-local`(ii): the terms of the cubes are holomorphic in the quadruple and in `A`. Along a family
`w ↦ Quad.move U (v + φw)` with data `𝔟(w)` on the rows of `Z(σ)`, holomorphic, `𝔤^c`-valued and small on an open set
`O_q` of parameters at which the quadruple is admissible on `Y(σ)`:

* `cubeFun_rebase`: `Φ_□` at the field with parameters is holomorphic jointly in `(s, w, 𝔟)` at every `(t, w₁, 𝔟₁)`
  with `w₁` admissible (`cubeFun_quad_analyticAt` at the quadruple `v + φw₁`, shifted);
* `cube_term_quad`: the centred cube function `F(w, s) = Φ_□(ρs, w, 𝔟(w)) − Φ_□(ρs, w, 0)`, the parameters read
  through a linear map `ρ` preserving the polydisc, is holomorphic on the open set `{(w, s) | w ∈ O_q, |s| < e^κ}`,
  which is stable under changing one parameter to a number of modulus at most `1`, so each of its terms
  `w ↦ F_{σ'}(w)` is holomorphic at every `w₀ ∈ O_q` (`term_holo`).
* `cubeFun_rebase`, `cube_term_quad`. -/

open scoped Classical Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkBridge WalkLocal PartitionUnity SequenceOperators Transports
  ParamExp

variable {N : ℕ} [NeZero N] {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}
variable {ΩD : Set (Tor (ellT S.L S.mT))} {hD : GridDirichlet S hM hR ΩD} {RW : ℕ}

local notation "Torus" => Tor (ellT S.L S.mT)
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "F1" => Form1 N (SequenceAverages.N0 S)
local notation "Src" => Form2 N (SequenceAverages.N0 S) × Form0 N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S)
local notation "Q4" => Form1 N (SequenceAverages.N0 S) × Form2 N (SequenceAverages.N0 S) × Form0 N (SequenceAverages.N0 S) ×
  Form1 N (SequenceAverages.N0 S)

/-- **`Φ_□` at the field with parameters is holomorphic at every admissible member of a family.** -/
theorem cubeFun_rebase {G : GaugeGroup N} (hG : G.LieInput) {m n : ℕ} {Yc : Set Torus}
    {κp β B δ θ ccube cE γ : ℝ} {RX : ℕ} {IH I0 IT : Type} {ωH : IH → RWalk hD RW}
    {KH : IH → Quad S N → (LBond S → Mat) →L[ℂ] F1} {ω0 : I0 → RWalk hD RW}
    {K0 : I0 → Quad S N → (LBond S → Mat) →L[ℂ] F1} {ωT : IT → RWalk hD RW} {KT : IT → Quad S N → Src →L[ℂ] F1}
    {c₁₂ C₁₉ a₃ a₅ : ℝ}
    (hPF : PFConclusions hG m n Yc κp β B δ θ ccube cE γ RX ωH KH ω0 K0 ωT KT c₁₂ C₁₉ a₃ a₅)
    (σ : Finset Torus) (hσ : (σ : Set Torus) ⊆ paramCubes (S := S) m n Yc) (U : Config N (SequenceAverages.N0 S))
    (v : Q4) {W : Type} [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W] (φ : W →L[ℂ] Q4)
    (hφ : ∀ w, LieCQuad G (v + φ w)) (hφs : ∀ w μ ν x, (v + φ w).2.1 μ ν x = -(v + φ w).2.1 ν μ x)
    (C : Set Torus) (ζ : Site (SequenceAverages.N0 S) → ℝ) (η : ℝ) {w₁ : W}
    (hadm : Admissible hD RW (QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β) (YSigma (S := S) m n Yc σ)
      (Quad.move U (v + φ w₁)))
    (t : σ → ℂ) (ht : ∀ c, ‖t c‖ < Real.exp κp) (𝔟 : retainedTripleSetRows (ZSigma hD m n Yc σ) → Mat)
    (h𝔟 : ∀ c, 𝔟 c ∈ G.lieC)
    (h𝔟s : Real.exp (112 * κp) * retainedTripleSetLayerNorm (ZSigma hD m n Yc σ) (fun _ => 1) 𝔟 ≤ c₁₂) :
    AnalyticAt ℂ (fun q : (σ → ℂ) × W × (retainedTripleSetRows (ZSigma hD m n Yc σ) → Mat) =>
      DirectAction.phiBox ζ (Quad.move U (v + φ q.2.1)).U η
        (formP C (paramField hG m n Yc σ ωH KH ω0 K0 ωT KT a₃ a₅ (extendParam σ q.1) (Quad.move U (v + φ q.2.1))
          q.2.2).val)) (t, w₁, 𝔟) := by
  have hφ' : ∀ w, LieCQuad G ((v + φ w₁) + φ w) := fun w => by
    have h := hφ (w₁ + w)
    rwa [map_add, ← add_assoc] at h
  have hφs' : ∀ w μ ν x, ((v + φ w₁) + φ w).2.1 μ ν x = -((v + φ w₁) + φ w).2.1 ν μ x := fun w => by
    have h := hφs (w₁ + w)
    rwa [map_add, ← add_assoc] at h
  have H := cubeFun_quad_analyticAt hG hPF σ hσ U (v + φ w₁) (hφ w₁) (hφs w₁) hadm φ hφ' hφs' C ζ η t ht 𝔟 h𝔟 h𝔟s
  have hT : AnalyticAt ℂ (fun q : (σ → ℂ) × W × (retainedTripleSetRows (ZSigma hD m n Yc σ) → Mat) =>
      (q.1, q.2.1 - w₁, q.2.2)) (t, w₁, 𝔟) :=
    analyticAt_fst.prod ((analyticAt_fst.comp analyticAt_snd |>.sub analyticAt_const).prod
      (analyticAt_snd.comp analyticAt_snd))
  have hc := AnalyticAt.comp_of_eq H hT (by simp)
  refine hc.congr (Filter.Eventually.of_forall fun q => ?_)
  have e : v + φ w₁ + φ (q.2.1 - w₁) = v + φ q.2.1 := by rw [map_sub, add_assoc, add_sub_cancel]
  simp only [Function.comp_apply, e]

/-- **The terms of the centred cube function along a family are holomorphic** at every parameter of the open set
`O_q` at which the quadruple is admissible and the data are holomorphic, `𝔤^c`-valued and small; the parameters of the
field are read through a linear map `ρ` which preserves the polydisc of the radius `e^κ` (the restriction to the cells
of a subset of the parameters, or the identity). -/
theorem cube_term_quad {G : GaugeGroup N} (hG : G.LieInput) {m n : ℕ} {Yc : Set Torus}
    {κp β B δ θ ccube cE γ : ℝ} {RX : ℕ} {IH I0 IT : Type} {ωH : IH → RWalk hD RW}
    {KH : IH → Quad S N → (LBond S → Mat) →L[ℂ] F1} {ω0 : I0 → RWalk hD RW}
    {K0 : I0 → Quad S N → (LBond S → Mat) →L[ℂ] F1} {ωT : IT → RWalk hD RW} {KT : IT → Quad S N → Src →L[ℂ] F1}
    {c₁₂ C₁₉ a₃ a₅ : ℝ}
    (hPF : PFConclusions hG m n Yc κp β B δ θ ccube cE γ RX ωH KH ω0 K0 ωT KT c₁₂ C₁₉ a₃ a₅) (hκ : 0 < κp)
    (σ : Finset Torus) (hσ : (σ : Set Torus) ⊆ paramCubes (S := S) m n Yc) (U : Config N (SequenceAverages.N0 S))
    (v : Q4) {W : Type} [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W] (φ : W →L[ℂ] Q4)
    (hφ : ∀ w, LieCQuad G (v + φ w)) (hφs : ∀ w μ ν x, (v + φ w).2.1 μ ν x = -(v + φ w).2.1 ν μ x)
    (C : Set Torus) (ζ : Site (SequenceAverages.N0 S) → ℝ) (η : ℝ)
    (𝔟f : W → retainedTripleSetRows (ZSigma hD m n Yc σ) → Mat) {Oq : Set W} (hOq : IsOpen Oq)
    (hOa : ∀ w ∈ Oq, Admissible hD RW (QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β)
      (YSigma (S := S) m n Yc σ) (Quad.move U (v + φ w)))
    (h𝔟a : ∀ w ∈ Oq, AnalyticAt ℂ 𝔟f w) (h𝔟L : ∀ w ∈ Oq, ∀ c, 𝔟f w c ∈ G.lieC)
    (h𝔟s : ∀ w ∈ Oq,
      Real.exp (112 * κp) * retainedTripleSetLayerNorm (ZSigma hD m n Yc σ) (fun _ => 1) (𝔟f w) ≤ c₁₂)
    {ι : Type} [Fintype ι] [DecidableEq ι] (ρ : (ι → ℂ) →L[ℂ] (σ → ℂ))
    (hρ : ∀ s : ι → ℂ, (∀ i, ‖s i‖ < Real.exp κp) → ∀ c, ‖ρ s c‖ < Real.exp κp)
    (l : List ι) (σ' : Finset ι) {w₀ : W} (hw₀ : w₀ ∈ Oq) :
    AnalyticAt ℂ (fun w => term l σ' (fun s =>
      DirectAction.phiBox ζ (Quad.move U (v + φ w)).U η
        (formP C (paramField hG m n Yc σ ωH KH ω0 K0 ωT KT a₃ a₅ (extendParam σ (ρ s)) (Quad.move U (v + φ w))
          (𝔟f w)).val) -
      DirectAction.phiBox ζ (Quad.move U (v + φ w)).U η
        (formP C (paramField hG m n Yc σ ωH KH ω0 K0 ωT KT a₃ a₅ (extendParam σ (ρ s)) (Quad.move U (v + φ w))
          0).val)) 0) w₀ := by
  set O : Set (W × (ι → ℂ)) := {p | p.1 ∈ Oq ∧ ∀ i, ‖p.2 i‖ < Real.exp κp} with hOd
  have hO : IsOpen O := by
    have h2 : IsOpen {t : ι → ℂ | ∀ i, ‖t i‖ < Real.exp κp} := by
      simp only [Set.setOf_forall]
      exact isOpen_iInter_of_finite fun i => isOpen_lt ((continuous_apply i).norm) continuous_const
    exact (hOq.preimage continuous_fst).inter (h2.preimage continuous_snd)
  have hst : StableSet O := by
    intro p hp a z hz
    refine ⟨hp.1, fun i => ?_⟩
    by_cases h : i = a
    · subst h
      simp only [Function.update_self]
      exact hz.trans_lt (Real.one_lt_exp_iff.2 hκ)
    · simp only [Function.update_of_ne h]
      exact hp.2 i
  -- `c₁₂ ≥ 0`, for the zero data
  have hc₁₂ : 0 ≤ c₁₂ := by
    have h1 := h𝔟s w₀ hw₀
    have h2 := retainedTripleSetLayerNorm_nonneg (S := S) (ZSigma hD m n Yc σ) (fun _ => 1) (fun _ => zero_le_one)
      (𝔟f w₀)
    exact (mul_nonneg (Real.exp_pos _).le h2).trans h1
  have h0s : Real.exp (112 * κp) * retainedTripleSetLayerNorm (ZSigma hD m n Yc σ) (fun _ => 1)
      (0 : retainedTripleSetRows (ZSigma hD m n Yc σ) → Mat) ≤ c₁₂ := by
    have h : retainedTripleSetLayerNorm (ZSigma hD m n Yc σ) (fun _ => 1)
        (0 : retainedTripleSetRows (ZSigma hD m n Yc σ) → Mat) ≤ 0 :=
      (retainedTripleSetLayerNorm_le (S := S) _ _ _ le_rfl).2 fun c => by simp
    have h' := mul_le_mul_of_nonneg_left h (Real.exp_pos (112 * κp)).le
    linarith only [h', hc₁₂]
  set Φ : (σ → ℂ) × W × (retainedTripleSetRows (ZSigma hD m n Yc σ) → Mat) → ℂ := fun q =>
    DirectAction.phiBox ζ (Quad.move U (v + φ q.2.1)).U η
      (formP C (paramField hG m n Yc σ ωH KH ω0 K0 ωT KT a₃ a₅ (extendParam σ q.1) (Quad.move U (v + φ q.2.1))
        q.2.2).val) with hΦd
  have hF : AnalyticOnNhd ℂ (fun p : W × (ι → ℂ) =>
      DirectAction.phiBox ζ (Quad.move U (v + φ p.1)).U η
        (formP C (paramField hG m n Yc σ ωH KH ω0 K0 ωT KT a₃ a₅ (extendParam σ (ρ p.2)) (Quad.move U (v + φ p.1))
          (𝔟f p.1)).val) -
      DirectAction.phiBox ζ (Quad.move U (v + φ p.1)).U η
        (formP C (paramField hG m n Yc σ ωH KH ω0 K0 ωT KT a₃ a₅ (extendParam σ (ρ p.2)) (Quad.move U (v + φ p.1))
          0).val)) O := by
    intro p hp
    show AnalyticAt ℂ (fun p' : W × (ι → ℂ) => Φ (ρ p'.2, p'.1, 𝔟f p'.1) - Φ (ρ p'.2, p'.1, 0)) p
    have H1 : AnalyticAt ℂ Φ (ρ p.2, p.1, 𝔟f p.1) := cubeFun_rebase hG hPF σ hσ U v φ hφ hφs C ζ η (hOa p.1 hp.1)
      (ρ p.2) (hρ p.2 hp.2) (𝔟f p.1) (h𝔟L p.1 hp.1) (h𝔟s p.1 hp.1)
    have H0 : AnalyticAt ℂ Φ (ρ p.2, p.1, 0) := cubeFun_rebase hG hPF σ hσ U v φ hφ hφs C ζ η (hOa p.1 hp.1)
      (ρ p.2) (hρ p.2 hp.2) 0 (fun _ => (G.lieCSubmodule hG).zero_mem) h0s
    have hρa : AnalyticAt ℂ (fun p' : W × (ι → ℂ) => ρ p'.2) p := (ρ.analyticAt _).comp analyticAt_snd
    have hm1 : AnalyticAt ℂ (fun p' : W × (ι → ℂ) => (ρ p'.2, p'.1, 𝔟f p'.1)) p :=
      hρa.prod (analyticAt_fst.prod ((h𝔟a p.1 hp.1).comp analyticAt_fst))
    have hm0 : AnalyticAt ℂ (fun p' : W × (ι → ℂ) =>
        (ρ p'.2, p'.1, (0 : retainedTripleSetRows (ZSigma hD m n Yc σ) → Mat))) p :=
      hρa.prod (analyticAt_fst.prod analyticAt_const)
    have c1 : AnalyticAt ℂ (fun p' : W × (ι → ℂ) => Φ (ρ p'.2, p'.1, 𝔟f p'.1)) p :=
      AnalyticAt.comp (g := Φ) (f := fun p' : W × (ι → ℂ) => (ρ p'.2, p'.1, 𝔟f p'.1)) H1 hm1
    have c0 : AnalyticAt ℂ (fun p' : W × (ι → ℂ) => Φ (ρ p'.2, p'.1, 0)) p :=
      AnalyticAt.comp (g := Φ) (f := fun p' : W × (ι → ℂ) =>
        (ρ p'.2, p'.1, (0 : retainedTripleSetRows (ZSigma hD m n Yc σ) → Mat))) H0 hm0
    exact c1.sub c0
  exact term_holo hO hst l σ' hF ⟨hw₀, fun i => by simp [Real.exp_pos]⟩

end WalkFamilies
end CoreLean
