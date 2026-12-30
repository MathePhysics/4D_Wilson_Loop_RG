module

public import CoreLean.WilsonLoop.Core.BackgroundGap

/-!
# The trivial configuration as a background of a step

The lower bound of the kernels (K5) in the proof of `prop:lumped-real` (Core, `BALABAN_CORE.tex`) replaces the gauge field on a cube by zero. At zero the form of the unit lattice is at least `γ₀` (`thm:unit-lattice`(i)). This file has the setting of the coordinates at the trivial configuration, and the
two properties of the quadruple `(1, 0, 0, 0)` which this argument uses.

* `trivialSetting`: the setting of the coordinates of a step at `V = 1`.
* `exists_trivial_background`: the quadruple `(1, 0, 0, 0)` is a background for every set of bonds, and the form of the unit lattice is there at least `γ₀`, with constants which do not depend on the sequence.
-/

@[expose] public section

open Set Filter
open scoped Classical Matrix Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean.WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkBridge WalkLocal PartitionUnity MultiscaleAverages
  RetainedGauge RetainedUnit SequenceOperators CompressedInverse ConcretePairing RetainedSmallField RelativeAverage

variable {N : ℕ} [NeZero N]

/-- **The setting of the coordinates at the trivial configuration** (Core, `def:coordinate-setting`): the fixed field, the reference configuration and the transformations are `1`, and the forms are `0`. -/
def trivialSetting (G : GaugeGroup N) (S : SeqDom) {n : ℕ} (hn : n < S.k) (rM : ℝ) : CoordSetting G (r0 (hS S) rM) (hS S) S.mT S.k n where
  cset := (Set.toFinite (cO S n)).toFinset
  bset := (Set.toFinite (bOext S n)).toFinset
  central_mem c hc := (Set.Finite.mem_toFinset _).2 (Or.inl (central_mem_bO S hn c ((Set.Finite.mem_toFinset _).1 hc)))
  fixed := oneC
  fixed_G _ _ := G.carrier.one_mem
  Vref := oneC
  Vref_fixed _ _ := rfl
  u _ _ := 1
  A _ := 0
  u_G _ _ _ _ := G.carrier.one_mem
  u_cm _ _ := rfl
  A_lieC _ _ _ _ _ := ⟨0, G.zero_mem_lie, 0, G.zero_mem_lie, by simp⟩
  A_small _ _ := by rw [normC_zero]; positivity
  gauge_eq _ _ ν z _ := by
    rw [RetainedVariational.cfg_gauge_one]
    show (1 : (Matrix (Fin N) (Fin N) ℂ)ˣ) = expU (Complex.I • (0 : Matrix (Fin N) (Fin N) ℂ))
    rw [smul_zero, expU_zero]

/-- The trivial configuration is regular on every set, with every constant. -/
theorem regularOn_oneC {G : GaugeGroup N} (S : SeqDom) (hG : G.LieInput) (W : Set (Site (SequenceAverages.N0 S))) {α : ℝ} (hα : 0 ≤ α) : RegularOn S hG W oneC α := by
  refine ⟨fun _ _ => G.carrier.one_mem, fun j _ => ⟨fun μ ν x _ => ?_, fun μ x _ _ _ => ?_⟩⟩
  · rw [plaq_oneC, Units.val_one, sub_self, show hs (0 : Matrix (Fin N) (Fin N) ℂ) = 0 by simp [hs, hs2, ntr]]
    positivity
  · rw [current_oneC]
    show ‖(0 : Matrix (Fin N) (Fin N) ℂ)‖ ≤ _
    rw [norm_zero]
    have := Lattices.sp_pos (k := S.k) S.Lpos j
    positivity

/-- **The trivial configuration is a background, and the form of the unit lattice is there at least `γ₀`** (Core, `thm:unit-lattice`(i)): there are `γ₀ > 0` and, for `M_w` large, a number `M₁` such that for every step of a sequence with `M ≥ M₁` the quadruple `(1, 0, 0, 0)` has the properties
`ActStep.Bg` for every set of bonds, and `⟨μ, Γμ⟩ ≥ γ₀ Σ_b |μ(b)|²`. -/
theorem exists_trivial_background {G : GaugeGroup N} (hG : G.LieInput) (hGc : IsClosed G.mats) (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (R₀ : SeqDom) (h28 : 28 ≤ R₀.L) {rM : ℝ} (hrM : 0 < rM) :
    ∃ γ₀ > 0, ∀ F : ActNums, 0 < F.aw → 0 < F.cGam' → F.cGam' ≤ F.cGam → F.cGam ≤ F.cE → F.cE ≤ F.ccube →
    ∃ mw₁ : ℕ, ∀ mw : ℕ, mw₁ ≤ mw → ∃ M₁ : ℝ, ∀ γ : ℝ, 0 < γ →
    ∀ (S : SeqDom) (n : ℕ), S.L = R₀.L → ∀ hj : n + 1 ≤ S.k, 10 * S.L ^ S.mM < S.L ^ S.mT → 27 ≤ S.R → S.Ω (n + 2) = ∅ → M₁ ≤ (S.L : ℝ) ^ S.mM →
    ∀ (hmw : mw ≤ (oldSeq S n).mM) (hC : RetainedBaseCells (oldSeq S n) mw) (CD : ℝ) {ΩD : Set (Tor (ellT S.L S.mT))} [Fact (S.IsWide ΩD)] (A : ActStep hG rM F hj hmw hC ΩD γ CD) {r : ℝ}, 0 < r →
      (∀ W : (Matrix (Fin N) (Fin N) ℂ)ˣ, W ∈ G.carrier → ‖(W : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ r → (1 / Complex.I : ℂ) • LogM (W : Matrix (Fin N) (Fin N) ℂ) ∈ G.lie) → rM ≤ r / (16 * Lr (hS S)) →
      (∀ Sb : Set (Bd S n), Sb ⊆ bStarO S n → A.Bg Sb ⟨oneC, 0, 0, 0⟩ (trivialSetting G S hj rM)) ∧
      ∀ μ ∈ realOn hG (ulpS S mw hmw hC (bStarO S n)), γ₀ * ∑ c, hs2 (μ c) ≤ formB (GB hG ΩD (⟨oneC, 0, 0, 0⟩ : Quad (walkSeq S n mw hmw hC) N) (trivialSetting G S hj rM) (bStarO S n) μ) μ := by
  obtain ⟨γ₀, hγ₀, Mc, M₂, a₂, ha₂, hgap⟩ := exists_gammaS_lower (hG := hG) hGc hconn R₀ hrM
  refine ⟨γ₀, hγ₀, fun F haw h1 h2 h3 h4 => ?_⟩
  obtain ⟨mw₁, H⟩ := step_bg hG hGc hconn R₀ h28 hrM F haw h1 h2 h3 h4
  refine ⟨max mw₁ Mc, fun mw hmw₁ => ?_⟩
  obtain ⟨M₁, a₁, ha₁, H⟩ := H mw ((le_max_left _ _).trans hmw₁)
  refine ⟨max M₁ M₂, fun γ hγ S n hSL hj h10 hR hΩ hM hmw hC CD ΩD hWd A r hr hLog hrMr => ?_⟩
  have hLM : 0 < (S.L : ℝ) ^ S.mM := pow_pos (by exact_mod_cast S.Lpos) _
  have hm : 0 < min 1 γ := lt_min one_pos hγ
  obtain ⟨α, hα, hα₁, hα₂⟩ : ∃ α : ℝ, 0 < α ∧ (S.L : ℝ) ^ S.mM * α ≤ a₁ * min 1 γ ∧ (S.L : ℝ) ^ S.mM * α ≤ a₂ :=
    ⟨min (a₁ * min 1 γ) a₂ / (S.L : ℝ) ^ S.mM, div_pos (lt_min (mul_pos ha₁ hm) ha₂) hLM,
      by rw [mul_div_cancel₀ _ hLM.ne']; exact min_le_left _ _, by rw [mul_div_cancel₀ _ hLM.ne']; exact min_le_right _ _⟩
  have hU : RegularOn S hG Set.univ (oneC : Config N (SequenceAverages.N0 S)) α := regularOn_oneC S hG _ hα.le
  have hq : pt hG (T := walkSeq S n mw hmw hC) oneC (bgW hG (T := walkSeq S n mw hmw hC) oneC) = ⟨oneC, 0, 0, 0⟩ := by
    refine (pt_bgW (T := walkSeq S n mw hmw hC) hG hU.1).trans ?_
    exact congrArg (fun J => (⟨oneC, 0, 0, J⟩ : Quad (walkSeq S n mw hmw hC) N)) (current_oneC _ hG)
  have hσ : (trivialSetting G S hj rM).Vref = averaged S oneC n := (averaged_oneC S n).symm
  have hcs : ∀ c, c ∈ (trivialSetting G S hj rM).cset ↔ c ∈ cO S n := fun c => Set.Finite.mem_toFinset _
  have hbs : ∀ b, b ∈ (trivialSetting G S hj rM).bset ↔ b ∈ bOext S n := fun b => Set.Finite.mem_toFinset _
  have hWs := isWalkSupport_univ S n mw F.RW ΩD
  rw [← hq]
  refine ⟨fun Sb hSb => ?_, fun μ hμ => ?_⟩
  · exact ((H γ hγ S n hSL hj h10 hR hΩ ((le_max_left _ _).trans hM) hmw hC CD A hWs oneC α hα hU (fun _ _ _ => rfl) hα₁ hr hLog hrMr).2 _ hσ hcs hbs Sb hSb).2
  · exact hgap.background_lower hSL hR hΩ ((le_max_right _ _).trans hM) ((((le_max_right _ _).trans hmw₁).trans (Nat.lt_pow_self (by have := S.three_le_L; omega : 1 < S.L)).le)) A hWs hα hU (fun _ _ _ => rfl) hα₂ hr hLog hrMr hσ hcs hbs hμ

end CoreLean.WalkFamilies

end
