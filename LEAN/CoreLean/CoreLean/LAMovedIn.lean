module

public import CoreLean.LAFieldConfig
public import CoreLean.LAKBounds
public import CoreLean.DT4d
public import CoreLean.LACubeHolo
public import CoreLean.HoloOsgood5
public import CoreLean.LAKActionSum

@[expose] public section

/-! # The pairs at which a constituent of the first kind reads its term

BALABAN_CORE.tex, proof of `prop:localised-action`. The function `𝖪_𝔠(H) = ∫₀¹ ∂_τ 𝐄(X, e^{(t+τζ_□)·H|_X}q, z)|_{τ=0} dt`
reads the term at the moved pairs `e^{(t+τζ_□)·H|_X}q`, for `0 ⩽ t ⩽ 1` and `τ` near `0`. `KMoved` says that they lie in the
space `𝔘^c_j(X; α₀, α₁)` of the term; by `prop:space-stability`(ii) (`shifted_term`, `direct_line_mem`) it holds at a
representative of `𝔘^c_j(X; ½α₀, ½α₁)` and a field with the bounds of `cor:direct-terms`(i). It is needed where two
terms are known to correspond at the pairs of the space only, as in the last statement of
`prop:localised-action`(ii).
* `KMoved`, `kMoved_of_bounds`. -/

open Set Filter Topology
open scoped Classical Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators LatticePaths PairConcrete
  RetainedVariational RetainedGauge

variable {N : ℕ} [NeZero N]

/-- **The moved pairs read by `𝖪_𝔠` at the form `H` lie in the class of the term** over one gauge field (see the module documentation). -/
def KMoved {G : GaugeGroup N} (hG : G.LieInput) {S : SeqDom} {n : ℕ} {Q : PairSetting hG S} {j : ℕ} {α₀ α₁ : ℝ} (𝔡 : TermDomain Q j α₀ α₁)
    {X : Set (Tor (ellT S.L S.mT))} (i : GIdx S n) (q : PairOn (N := N) S X)
    (H : Form1 N (SequenceAverages.N0 S)) : Prop :=
  ∃ U : SupportedConfig S (fineSet S X) N, ∀ t : ℝ, t ∈ Icc (0 : ℝ) 1 → ∀ᶠ τ : ℂ in 𝓝 0,
    (movedPair S hG q ((t : ℂ) • restrictH X H + τ • zetaField S (zetaSite i) (restrictH X H)) 0, U) ∈ 𝔡.over X

/-- **The moved pairs lie in the space of the term** at a field with the bounds of `cor:direct-terms`(i). -/
theorem kMoved_of_bounds (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (R₀ : SeqDom) (P₀ : DerivedConstants hG R₀.L)
    (hP₀ : P₀.Good) :
    ∃ a₆ c₁₅ : ℝ, 0 < a₆ ∧ 0 < c₁₅ ∧ ∀ (S : SeqDom) (n : ℕ) (Q : PairSetting hG S), S.L = R₀.L →
      Q.P.SameNumbers P₀ → Q.P.ϱ ≤ Q.layer.ϱb → 2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM →
    ∀ {j : ℕ}, j ≤ S.k → ∀ {α₀ α₁ : ℝ}, 0 ≤ α₀ → 0 ≤ α₁ → α₀ ≤ a₆ → α₁ ≤ a₆ →
    ∀ {E₀ κ : ℝ} (T : OldFamily Q j α₀ α₁ E₀ κ) {X : Set (Tor (ellT S.L S.mT))}, IsLocDomain S j X →
    ∀ {z : Tor (ellT S.L S.mT)}, z ∈ S.TL j ∩ X → ∀ {h c : ℝ}, 0 < h → 0 ≤ c → h ≤ c₁₅ * min α₀ α₁ / 3 →
    ∀ (i : GIdx S n), ZetaBounds S X j c (zetaSite i) →
    ∀ {q : PairOn (N := N) S X} {U : SupportedConfig S (fineSet S X) N} {A' : XBonds S X → Matrix (Fin N) (Fin N) ℂ},
      T.dom.ArgRep X q U A' →
      2 * (S.L ^ j + 2) < SequenceAverages.N0 S → 4 * (S.L ^ j + 2) < SequenceAverages.N0 S →
    ∀ {Ub : Config N (SequenceAverages.N0 S)},
      (∀ μ x, x ∈ bondsOf (fineSet S X) μ → Ub μ x = supportedConfigValue S (fineSet S X) U μ x) →
    ∀ {η : ℝ}, η ≤ h → ∀ {H : Form1 N (SequenceAverages.N0 S)}, (∀ μ x, H μ x ∈ G.lieC) →
      FieldBounds S X j Ub Q.βd η H → KMoved hG T.dom i q (formProj hG H) := by
  obtain ⟨a₆, c₁₅, ha₆, hc₁₅, hST⟩ := shifted_term G hG hGc hconn R₀ P₀ hP₀
  refine ⟨a₆, c₁₅, ha₆, hc₁₅, ?_⟩
  intro S n Q hSL hSame hϱ hM j hj α₀ α₁ hα₀ hα₁ hα₀a hα₁a E₀ κ T X hX z hz h c hh hc hhα i hζ q U A' hq hN hN4 Ub
    hUU η hηh H hH hF
  obtain ⟨-, -, hB⟩ := hST S Q hSL hSame hϱ hM hj hα₀ hα₁ hα₀a hα₁a T hX hz
  rw [formProj_of_mem hG hH]
  have hF1 : FieldBounds S X j Ub Q.βd h H := ⟨hF.sup.trans hηh, hF.grad.trans hηh, hF.holder.trans hηh⟩
  have hF2 := (FieldBounds.congr_config hN4 hUU hF1).congr hN fun μ x hx => (restrictH_eq H hx).symm
  refine ⟨U, fun t ht => ?_⟩
  have ht1 : ‖(t : ℂ)‖ ≤ 1 := by rw [Complex.norm_real, Real.norm_of_nonneg ht.1]; exact ht.2
  obtain ⟨hr, hmem⟩ := direct_line_mem hj (PP := fun p => (p, U) ∈ T.dom.over X) (hB U) hq (restrictH_lie hG hH) hh hc hhα hF2 hζ ht1
  have h2r : (0 : ℝ) < 2 * (c₁₅ * min α₀ α₁ / (3 * (1 + 3 * c) * h)) := by linarith only [hr]
  exact eventually_of_mem (Metric.ball_mem_nhds 0 h2r) fun τ hτ => hmem τ (mem_ball_zero_iff.1 hτ)

end RetainedSmallField
end CoreLean
