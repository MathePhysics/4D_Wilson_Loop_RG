module

public import CoreLean.LAIIFC17

@[expose] public section

/-! # `𝖪_□` along a family of critical pairs, at the fields with bounds read at a nearby configuration

BALABAN_CORE.tex, proof of `prop:localised-action`, "(ii): holomorphy": along a family `F(t)`, holomorphic at `t₀`, of
forms of critical pairs `(e^{ia₀F(t)}U₀, J)` with the data of the cube at every `t` (`CritCubeData`), there are a
neighbourhood `V'` of `t₀` and `ρ > 0` such that `(t, 𝓗) ↦ 𝖪_□(e^{ia₀F(t)}U₀; 𝓗)` is holomorphic at every `(t, 𝓗₁)` with
`t ∈ V'` and `𝓗₁` a `𝔤^c`-valued field with the bounds `eq:cube-field` at `η` read at the configuration of a form `F'`
within `ρ` of `F(t₀)` (`critK_family_near`): the fields `𝓗` with `K'‖P𝓗 − 𝓗₁‖ < η` have the bounds at `3η` at the
configuration of every `F(t)`, `t ∈ V'` (`fieldBounds_nbhd`, the configuration of the restriction being continuous in
the form, `restrictMoved_continuous`), and `critK_family_analyticAt` applies on `V' × {K'‖P𝓗 − 𝓗₁‖ < η}`, with the
smallness `C(3η + C₁₇L^{m_M}α'₀) ⩽ 1, min{α₀, α₁}` of `lem:cube-terms`.
* `critK_family_near`. -/

open Set Filter Topology
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators LatticePaths PairConcrete MultiscaleAverages
  RetainedVariational RetainedGauge WalkLocal StepCubes BlockFormDirichlet Transports RetainedAxialRepresentative

variable {N : ℕ} [NeZero N]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- **`𝖪_□` along a family of critical pairs, at the fields with bounds read at a nearby configuration** (see the module
documentation). -/
theorem critK_family_near (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (hN : 1 ≤ N) (R₀ : SeqDom)
    (hL11 : 11 ≤ R₀.L) (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good) :
    ∃ c₀ a Cct : ℝ, 0 < c₀ ∧ 0 < a ∧ 0 < Cct ∧
    ∀ (S : SeqDom) (Q : PairSetting hG S) (hSL : S.L = R₀.L) (hSame : Q.P.SameNumbers P₀) (hϱ : Q.P.ϱ ≤ Q.layer.ϱb)
      (hM : 2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM) (hβd : Q.βd ≤ Q.P.βb) (hβd0 : 0 ≤ Q.βd)
      (h10 : 10 * S.L ^ S.mM < S.L ^ S.mT)
      (hM6 : 6 ≤ S.L ^ S.mM) {n : ℕ} (hn : n + 1 ≤ S.k) (hR : 27 ≤ S.R) (hΩ : S.Ω (n + 2) = ∅) (hL : 15 ≤ S.L)
      (OD : OldTermData S n) (E : ℕ → TermFamily (N := N) S) (β : ℕ → ℝ)
      (cZ : ∀ (τ : OldTerm S) (hj : τ.scale ≤ S.k), ZoneChart S Q (box S n τ) τ.scale hj)
      (m : Fin (n + 1)) (hm : (m : ℕ) + 1 ≤ S.k) (hm1 : 1 ≤ (m : ℕ)) (k : {k : Fin 4 → Fin (stepQ S m) // IsGood S m k})
      (c : CubeChart Q m hm k.1) {α₀' α₁' : ℝ} (hα₀' : 0 ≤ α₀') (hα₁' : 0 ≤ α₁')
      (hsm : (S.L : ℝ) ^ S.mM * (α₀' + α₁') ≤ c₀) (C₁₇ : ℝ) (g : CubeGauge Q m hm k.1 α₀' α₁' (baseSite S m k.1))
      (hgw : ∀ q U A', g.w q U A' = c.w q U) (hC₁₇ : 0 ≤ C₁₇)
      (h16 : 16 * (C₁₇ * ((S.L : ℝ) ^ S.mM * (α₀' + α₁'))) ≤ 1)
      (hdec : ∀ q U A', CubePairRep Q (m + 1) hm (cube0 S m k.1) α₀' α₁' q U A' →
        ∃ wr wc : Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ, (∀ x, wr x ∈ G.carrier) ∧
          ∀ x ∈ fineSet S (cube0 S m k.1), g.w q U A' x = wr x * wc x ∧
            ‖((wc x : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Mat) - 1‖ ≤ C₁₇ * ((S.L : ℝ) ^ S.mM * (α₀' + α₁')))
      (hgh : ∀ q U A', g.h q U A' = c.h q)
      (hNm : 2 * (S.L ^ (m : ℕ) + 2) < SequenceAverages.N0 S)
      {T : Type} [NormedAddCommGroup T] [NormedSpace ℂ T] [FiniteDimensional ℂ T] (U₀ : Config N (SequenceAverages.N0 S))
      (Ff : T → Form1 N (SequenceAverages.N0 S)) {V : Set T} (hV : IsOpen V) {t₀ : T} (ht₀ : t₀ ∈ V)
      (hFf : AnalyticAt ℂ Ff t₀)
      (hD : ∀ t ∈ V, CritCubeData Q m hm k C₁₇ g U₀ (AverageHolo.moveC U₀ (aC S • Ff t)) (Ff t))
      {α₀ α₁ E₀ κ : ℝ}, 0 < α₀ → 0 < α₁ → α₀ ≤ a → α₁ ≤ a →
    ∀ (T' : ∀ j : ℕ, RegularTerms (S := S) Q j α₀ α₁ E₀ κ), (∀ j, E j = (T' j).E) →
    ∀ (η : ℝ), 0 < η →
      Cct * (3 * η + C₁₇ * (S.L : ℝ) ^ S.mM * α₀') ≤ 1 → 1 ≤ (S.L : ℝ) ^ OD.Nt * min α₀ α₁ →
    ∃ V' ∈ 𝓝 t₀, ∃ ρ > 0, ∀ t ∈ V', ∀ F' H₁ : Form1 N (SequenceAverages.N0 S), ‖F' - Ff t₀‖ < ρ →
      (∀ μ x, H₁ μ x ∈ G.lieC) →
      FieldBounds S (cube4 S m k.1) m (pairConfig S (restrictPair S (cube0 S m k.1) (AverageHolo.moveC U₀ (aC S • F'))
        (current (aC S) hG (AverageHolo.moveC U₀ (aC S • F'))))) Q.βd η H₁ →
      AnalyticAt ℂ (fun p : T × Form1 N (SequenceAverages.N0 S) =>
        critK Q OD E β m k cZ g (AverageHolo.moveC U₀ (aC S • Ff p.1)) U₀ (Ff p.1) p.2) (t, H₁) := by
  obtain ⟨c₀, a, Cct, hc₀, ha, hCct, hFam⟩ := critK_family_analyticAt G hG hGc hconn hN R₀ hL11 P₀ hP₀
  refine ⟨c₀, a, Cct, hc₀, ha, hCct, ?_⟩
  intro S Q hSL hSame hϱ hM hβd hβd0 h10 hM6 n hn hR hΩ hL OD E β cZ m hm hm1 k c α₀' α₁' hα₀' hα₁' hsm C₁₇ g hgw
    hC₁₇ h16 hdec hgh hNm T _ _ _ U₀ Ff V hV t₀ ht₀ hFf hD α₀ α₁ E₀ κ hα₀ hα₁ hα₀a hα₁a T' hET η hη hC1 hC2
  -- the configurations of the restrictions, continuous in the form
  set C : Form1 N (SequenceAverages.N0 S) → Config N (SequenceAverages.N0 S) := fun F =>
    pairConfig S (restrictPair S (cube0 S m k.1) (AverageHolo.moveC U₀ (aC S • F))
      (current (aC S) hG (AverageHolo.moveC U₀ (aC S • F)))) with hCdef
  have hC : ∀ μ x, ContinuousAt (fun F => C F μ x) (Ff t₀) := fun μ x =>
    (restrictMoved_continuous S (cube0 S m k.1) U₀ 0 μ x).continuousAt
  obtain ⟨ρ, hρ, K', hK'0, hnb⟩ := fieldBounds_nbhd (X := cube4 S m k.1) (j := m) hβd0 hNm C (Ff t₀) hC hη
  -- the neighbourhood of `t₀`
  have hev : ∀ᶠ t in 𝓝 t₀, t ∈ V ∧ dist (Ff t) (Ff t₀) < ρ ∧ AnalyticAt ℂ Ff t :=
    Filter.Eventually.and (hV.mem_nhds ht₀) (Filter.Eventually.and
      (hFf.continuousAt.eventually (Metric.ball_mem_nhds (Ff t₀) hρ)) hFf.eventually_analyticAt)
  obtain ⟨O, hOs, hO, ht₀O⟩ := mem_nhds_iff.1 hev
  refine ⟨O, hO.mem_nhds ht₀O, ρ, hρ, ?_⟩
  intro t ht F' H₁ hF' hH₁l hH₁
  have hP0 : formProj hG H₁ = H₁ := formProj_of_mem hG hH₁l
  set W : Set (Form1 N (SequenceAverages.N0 S)) := {H | K' * ‖formProj hG H - H₁‖ < η} with hWdef
  have hcont : Continuous fun H : Form1 N (SequenceAverages.N0 S) => K' * ‖formProj hG H - H₁‖ :=
    continuous_const.mul (continuous_norm.comp
      (((formProj hG).continuous.sub continuous_const : Continuous fun H : Form1 N (SequenceAverages.N0 S) =>
        formProj hG H - H₁)))
  have hW : IsOpen W := isOpen_lt hcont continuous_const
  have hH₁W : H₁ ∈ W := by
    show K' * ‖formProj hG H₁ - H₁‖ < η
    rw [hP0, sub_self, norm_zero, mul_zero]; exact hη
  have hF'd : dist F' (Ff t₀) < ρ := by rw [dist_eq_norm]; exact hF'
  have hHW : ∀ t' ∈ O, ∀ H ∈ W, (∀ μ x, formProj hG H μ x ∈ G.lieC) ∧
      FieldBounds S (cube4 S m k.1) m (C (Ff t')) Q.βd (3 * η) (formProj hG H) := fun t' ht' H hH =>
    ⟨formProj_mem hG H, hnb (Ff t') F' (hOs ht').2.1 hF'd H₁ (formProj hG H) hH₁ hH⟩
  exact (hFam S Q hSL hSame hϱ hM hβd h10 hM6 hn hR hΩ hL OD E β cZ m hm hm1 k c hα₀' hα₁' hsm C₁₇ g hgw hC₁₇ h16
    hdec hgh U₀ Ff hO (fun t' ht' => (hOs ht').2.2) hW (fun t' ht' => hD t' (hOs ht').1) hα₀ hα₁ hα₀a hα₁a T' hET
    (3 * η) (by linarith only [hη]) hHW hC1 hC2 ht hH₁W).1

end RetainedSmallField
end CoreLean
