module

public import CoreLean.LAIIFC3
public import CoreLean.LACritKFamily

@[expose] public section

/-! # `𝖪_□` at a critical pair is holomorphic at every field with the bounds `eq:cube-field`

BALABAN_CORE.tex, proof of `prop:localised-action`, "(ii): holomorphy": the functions `𝖪_𝔠` of the constituents of the
third kind are holomorphic at the fields of the lifts. `critK_analyticAt`: at the data of a cube at the restriction of
a critical pair `(e^{ia₀F}U₀, J)` to `□₀` (`CritCubeData`), the function `𝓗 ↦ critK(𝓗)` is holomorphic at every field
`𝓗₀` with values in `𝔤^c` and the bounds `FieldBounds` on `□^{∼4}` at `η`, with room for `2η` in the smallness conditions of
`lem:cube-terms`. The conjugations by the configuration `U = 𝐔^Y|_{□₀}` and by its short transports are bounded by
some `K` (`exists_Ad_bound`), so every field `𝓗` with `K_m(K)‖P𝓗 − 𝓗₀‖ < η` has `P𝓗` in `𝔤^c` with the bounds at `2η`
(`FieldBounds.of_near_K`); these fields form an open set, on which `critK_family_analyticAt` (the constant family) gives the
holomorphy, and the continuity in a parameter (`ParamCont`) at `𝓗₀`.
* `FieldBounds.mono_h`, `critK_analyticAt`. -/

open Set Filter Topology
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators LatticePaths PairConcrete MultiscaleAverages
  RetainedVariational RetainedGauge WalkLocal StepCubes BlockFormDirichlet Transports RetainedAxialRepresentative

variable {N : ℕ} [NeZero N]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- `FieldBounds` at `h` give `FieldBounds` at every `h' ≥ h`. -/
lemma FieldBounds.mono_h {S : SeqDom} {X : Set (Tor (ellT S.L S.mT))} {j : ℕ} {U : Config N (SequenceAverages.N0 S)}
    {β h h' : ℝ} {H : Form1 N (SequenceAverages.N0 S)} (hF : FieldBounds S X j U β h H) (hh : h ≤ h') :
    FieldBounds S X j U β h' H :=
  ⟨hF.sup.trans hh, hF.grad.trans hh, hF.holder.trans hh⟩

/-- **`𝖪_□` at a critical pair is holomorphic at every field with the bounds `eq:cube-field`** (see the module
documentation). -/
theorem critK_analyticAt (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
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
      (hgh : ∀ q U A', g.h q U A' = c.h q) (U₀ : Config N (SequenceAverages.N0 S)) (F : Form1 N (SequenceAverages.N0 S))
      (hD : CritCubeData Q m hm k C₁₇ g U₀ (AverageHolo.moveC U₀ (aC S • F)) F)
      {α₀ α₁ E₀ κ : ℝ}, 0 < α₀ → 0 < α₁ → α₀ ≤ a → α₁ ≤ a →
    ∀ (T' : ∀ j : ℕ, OldFamily (S := S) Q j α₀ α₁ E₀ κ), (∀ j, E j = (T' j).E) →
    ∀ (H₀ : Form1 N (SequenceAverages.N0 S)) (η : ℝ), 0 < η → (∀ μ x, H₀ μ x ∈ G.lieC) →
      FieldBounds S (cube4 S m k.1) m (pairConfig S (restrictPair S (cube0 S m k.1) (AverageHolo.moveC U₀ (aC S • F))
        (current (aC S) hG (AverageHolo.moveC U₀ (aC S • F))))) Q.βd η H₀ →
      Cct * (2 * η + C₁₇ * (S.L : ℝ) ^ S.mM * α₀') ≤ 1 → 1 ≤ (S.L : ℝ) ^ OD.Nt * min α₀ α₁ →
      AnalyticAt ℂ (fun H : Form1 N (SequenceAverages.N0 S) =>
        critK Q OD E β m k cZ g (AverageHolo.moveC U₀ (aC S • F)) U₀ F H) H₀ ∧
      ParamCont (fun j => (T' j).dom) E₀ κ (fun E' β' H => critK Q OD E' β' m k cZ g (AverageHolo.moveC U₀ (aC S • F)) U₀ F H) H₀ := by
  obtain ⟨c₀, a, Cct, hc₀, ha, hCct, hFam⟩ := critK_family_analyticAt G hG hGc hconn hN R₀ hL11 P₀ hP₀
  refine ⟨c₀, a, Cct, hc₀, ha, hCct, ?_⟩
  intro S Q hSL hSame hϱ hM hβd hβd0 h10 hM6 n hn hR hΩ hL OD E β cZ m hm hm1 k c α₀' α₁' hα₀' hα₁' hsm C₁₇ g hgw
    hC₁₇ h16 hdec hgh U₀ F hD α₀ α₁ E₀ κ hα₀ hα₁ hα₀a hα₁a T' hET H₀ η hη hH₀l hFB hC1 hC2
  set Uc := pairConfig S (restrictPair S (cube0 S m k.1) (AverageHolo.moveC U₀ (aC S • F))
    (current (aC S) hG (AverageHolo.moveC U₀ (aC S • F)))) with hUcdef
  obtain ⟨K, hK1, hAdU, hAdγ⟩ := exists_Ad_bound Uc (S.L ^ (m : ℕ))
  set K' := fbConstK K S m Q.βd with hK'def
  have hK'0 : 0 ≤ K' := fbConstK_nonneg (by linarith only [hK1]) S m Q.βd
  have hP0 : formProj hG H₀ = H₀ := formProj_of_mem hG hH₀l
  set W : Set (Form1 N (SequenceAverages.N0 S)) := {H | K' * ‖formProj hG H - H₀‖ < η} with hWdef
  have hcont : Continuous fun H : Form1 N (SequenceAverages.N0 S) => K' * ‖formProj hG H - H₀‖ :=
    continuous_const.mul (continuous_norm.comp
      (((formProj hG).continuous.sub continuous_const : Continuous fun H : Form1 N (SequenceAverages.N0 S) =>
        formProj hG H - H₀)))
  have hW : IsOpen W := isOpen_lt hcont continuous_const
  have hH₀W : H₀ ∈ W := by
    show K' * ‖formProj hG H₀ - H₀‖ < η
    rw [hP0, sub_self, norm_zero, mul_zero]; exact hη
  have hHW : ∀ t ∈ (Set.univ : Set ℂ), ∀ H ∈ W, (∀ μ x, formProj hG H μ x ∈ G.lieC) ∧
      FieldBounds S (cube4 S m k.1) m (pairConfig S (restrictPair S (cube0 S m k.1)
        (AverageHolo.moveC U₀ (aC S • (fun _ : ℂ => F) t))
        (current (aC S) hG (AverageHolo.moveC U₀ (aC S • (fun _ : ℂ => F) t))))) Q.βd (2 * η) (formProj hG H) := by
    intro t _ H hH
    refine ⟨formProj_mem hG H, ?_⟩
    have hnear := FieldBounds.of_near_K (H' := formProj hG H) hK1 hAdU hAdγ hβd0 hFB
    refine hnear.mono_h ?_
    have hH' : K' * ‖formProj hG H - H₀‖ < η := hH
    linarith only [hH']
  have hA := hFam S Q hSL hSame hϱ hM hβd h10 hM6 hn hR hΩ hL OD E β cZ m hm hm1 k c hα₀' hα₁' hsm C₁₇ g hgw hC₁₇ h16
    hdec hgh (T := ℂ) U₀ (fun _ => F) isOpen_univ (fun t _ => analyticAt_const) hW (fun t _ => hD) hα₀ hα₁ hα₀a hα₁a T'
    hET (2 * η) (by linarith only [hη]) hHW hC1 hC2 (t₀ := (0 : ℂ)) (Set.mem_univ _) hH₀W
  have hin : AnalyticAt ℂ (fun H : Form1 N (SequenceAverages.N0 S) => ((0 : ℂ), H)) H₀ :=
    analyticAt_const.prod analyticAt_id
  exact ⟨hA.1.comp hin, hA.2⟩

end RetainedSmallField
end CoreLean
