/-
The background quadruple of the step (`thm:fluctuation-integral`(i) of BALABAN_CORE.tex): `(U, 0, 0, J(U))` is real and
admissible for the operators of the fluctuation activities, and `Γ_S` is there real, symmetric, and positive.
* `bgW`: its coordinates; `pt_bgW`, `stW_bgW`, `mixW_bgW`;
* `step_bg`: `ActStep.AdmT` and `ActStep.Bg` at the background, if its constant is small.
-/
module

public import CoreLean.LAStepBg
public import CoreLean.StepActBg
public import CoreLean.StepActPairForm

@[expose] public section

open Set Filter
open scoped Classical Matrix Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkBridge WalkLocal PartitionUnity MultiscaleAverages
  RetainedGauge RetainedUnit SequenceOperators CompressedInverse ConcretePairing RetainedSmallField ComplexGauss
  ConjAlgebra ActStep Contracted Contracted.Grid

variable {N : ℕ} [NeZero N]

section Coord

variable {G : GaugeGroup N} (hG : G.LieInput) {T : SeqDom}

/-- **The coordinates of the background quadruple** `(U, 0, 0, J(U))` over `U`. -/
def bgW (U : Config N (SequenceAverages.N0 T)) : QuadCoord hG (S := T) := projQC hG (bgV hG T U)

variable {U : Config N (SequenceAverages.N0 T)} (hU : ∀ μ x, U μ x ∈ G.carrier)

include hU in
lemma liftQ_bgW : liftQ hG (bgW hG U) = bgV hG T U :=
  liftQ_projQ hG ⟨fun _ _ => (GaugeGroup.mem_lieCSubmodule hG).1 (zero_mem _),
    fun _ _ _ => (GaugeGroup.mem_lieCSubmodule hG).1 (zero_mem _),
    fun _ => (GaugeGroup.mem_lieCSubmodule hG).1 (zero_mem _),
    fun μ x => G.lie_subset_lieC (current_mem_lie hG _ hU μ x)⟩

include hU in
lemma pt_bgW : pt hG U (bgW hG U) = ⟨U, 0, 0, current (PairConcrete.aC T) hG U⟩ := by
  unfold pt
  rw [liftQ_bgW hG hU]
  exact move_bgV hG T U

omit [NeZero N] in
/-- The second entry of `(U, 0, 0, J)` is `J`. -/
lemma quad_J (U : Config N (SequenceAverages.N0 T)) (J : Form1 N (SequenceAverages.N0 T)) :
    (⟨U, 0, 0, J⟩ : Quad T N).J = J := by
  funext i x
  simp [Quad.J, Ds2, Dbw, Dfw, Ad, D0]

include hU in
lemma stW_bgW : stW hG (bgW hG U) = bgW hG U := by
  unfold stW
  rw [liftQ_bgW hG hU]
  refine congrArg (projQC hG) ?_
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
  · funext μ x; exact Matrix.conjTranspose_zero
  · funext μ ν x; exact Matrix.conjTranspose_zero
  · funext x; exact Matrix.conjTranspose_zero
  · funext μ x; exact herm_of_lie (current_mem_lie hG _ hU μ x)

include hU in
lemma mixW_bgW (t : ℂ) : mixW hG t (bgW hG U) = bgW hG U := by
  unfold mixW
  rw [stW_bgW hG hU]
  module

end Coord

/-- **`ActStep.Bg` at the background of the step**: for a gauge field `U`, regular on a support of the step with a small
constant `α` and equal to `1` off its bonds, the quadruple
`(U, 0, 0, J(U))` is admissible for all quadruples `q_t`, and it is a background of the Gaussian integral. -/
theorem step_bg {G : GaugeGroup N} (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (R₀ : SeqDom) (h28 : 28 ≤ R₀.L) {rM : ℝ}
    (hrM : 0 < rM) (F : ActNums) (haw : 0 < F.aw) (hcG' : 0 < F.cGam') (hcGG : F.cGam' ≤ F.cGam) (hcGE : F.cGam ≤ F.cE)
    (hcEc : F.cE ≤ F.ccube) :
    ∃ mw₁ : ℕ, ∀ mw : ℕ, mw₁ ≤ mw → ∃ M₁ a₉ : ℝ, 0 < a₉ ∧ ∀ γ : ℝ, 0 < γ →
    ∀ (S : SeqDom) (n : ℕ), S.L = R₀.L → ∀ hj : n + 1 ≤ S.k, 10 * S.L ^ S.mM < S.L ^ S.mT → 27 ≤ S.R →
      S.Ω (n + 2) = ∅ → M₁ ≤ (S.L : ℝ) ^ S.mM →
    ∀ (hmw : mw ≤ (oldSeq S n).mM) (hC : RetainedBaseCells (oldSeq S n) mw) (CD : ℝ)
      {ΩD : Set (Tor (ellT S.L S.mT))} [Fact (S.IsWide ΩD)] (A : ActStep hG rM F hj hmw hC ΩD γ CD)
      {W : Set (Site (SequenceAverages.N0 S))}, IsWalkSupport S n mw F.RW ΩD W →
    ∀ (U : Config N (SequenceAverages.N0 S)) (α : ℝ), 0 < α → RegularOn S hG W U α →
      (∀ i x, ¬(x ∈ W ∧ x + unit _ i ∈ W) → U i x = 1) → (S.L : ℝ) ^ S.mM * α ≤ a₉ * min 1 γ →
    ∀ {r : ℝ}, 0 < r →
      (∀ W : (Matrix (Fin N) (Fin N) ℂ)ˣ, W ∈ G.carrier → ‖(W : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ r →
        (1 / Complex.I : ℂ) • LogM (W : Matrix (Fin N) (Fin N) ℂ) ∈ G.lie) → rM ≤ r / (16 * Lr (hS S)) →
    (∀ (W : Finset (scaleGrid S (n + 1)).Idx) (CA : ℝ),
      A.AdmT W CA U (bgW hG (T := walkSeq S n mw hmw hC) U)) ∧
    ∀ (σ : CoordSetting G (r0 (hS S) rM) (hS S) S.mT S.k n), σ.Vref = averaged S U n → (∀ c, c ∈ σ.cset ↔ c ∈ cO S n) →
      (∀ b, b ∈ σ.bset ↔ b ∈ bOext S n) → ∀ Sb : Set (Bd S n), Sb ⊆ bStarO S n →
        σ.IsReal ∧ A.Bg Sb (pt hG U (bgW hG (T := walkSeq S n mw hmw hC) U)) σ := by
  obtain ⟨mw₁, H⟩ := step_background_admΓ G hG hGc hconn R₀ h28 F.RW
  obtain ⟨Mc, M₂, a₂, ha₂, HΓ⟩ := gammaS_background hG hGc hconn R₀ hrM
  refine ⟨max mw₁ Mc, fun mw hmw₁ => ?_⟩
  obtain ⟨M₁, H1⟩ := H mw ((le_max_left _ _).trans hmw₁)
  obtain ⟨c, hc, H2⟩ := H1 F.aw F.ccube F.cE F.cGam F.cGam' haw hcG' hcGG hcGE hcEc
  refine ⟨max M₁ M₂, min a₂ c, lt_min ha₂ hc, ?_⟩
  intro γ hγ S n hSL hj h10 hR hΩ hM hmw hC CD ΩD hWd A W hWs U α hα hU hUW hMα r hr hLog hrMG
  have hm0 : 0 < min 1 γ := lt_min one_pos hγ
  have hM1 : (1 : ℝ) ≤ (S.L : ℝ) ^ S.mM := one_le_pow₀ (by exact_mod_cast S.Lpos)
  have hαc : α ≤ c * min 1 γ := (le_mul_of_one_le_left hα.le hM1).trans
    (hMα.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hm0.le))
  have hα2 : (S.L : ℝ) ^ S.mM * α ≤ a₂ := hMα.trans
    ((mul_le_of_le_one_right (lt_min ha₂ hc).le (min_le_left _ _)).trans (min_le_left _ _))
  obtain ⟨had, -, hWC⟩ := H2 γ hγ S n hSL hj h10 ((le_max_left _ _).trans hM) hmw hC A.hM A.hR A.hD F.β F.RX W hWs U α hα.le hU.1 hU.2 hαc
  have hUG : ∀ μ x, U μ x ∈ G.carrier := hU.1
  have hpt := pt_bgW (T := walkSeq S n mw hmw hC) hG hUG
  have had' : Admissible A.hD F.RW (F.dom G γ (T := walkSeq S n mw hmw hC) n (hM := A.hM) (hR := A.hR)) Set.univ
      (pt hG U (bgW hG (T := walkSeq S n mw hmw hC) U)) := by rw [hpt]; exact had
  refine ⟨fun W CA t _ => ?_, fun σ hσ hcs hbs Sb hSb => ?_⟩
  · rw [mixW_bgW (T := walkSeq S n mw hmw hC) hG hUG]
    exact had'.mono (Set.subset_univ _)
  · obtain ⟨g0, g1, g2, g3⟩ := HΓ S n hSL hj ((le_max_right _ _).trans hM) hR hΩ ΩD hWd.out mw hmw
      ((((le_max_right _ _).trans hmw₁).trans (Nat.lt_pow_self (by have := S.three_le_L; omega : 1 < S.L)).le))
      (cells_of_gridDirichlet (walkSeq S n mw hmw hC) A.hM A.hR A.hD) hWs U α hα hU hUW hα2 hr hLog hrMG σ hσ hcs hbs hSb
    have hΓ : GB hG ΩD (pt hG U (bgW hG (T := walkSeq S n mw hmw hC) U)) σ Sb =
        GammaS hG S n ΩD U (current (PairConcrete.aC (oldSeq S n)) hG U) σ Sb := by
      rw [hpt]
      exact congrArg (fun J => GammaS hG S n ΩD U J σ Sb) (quad_J (T := walkSeq S n mw hmw hC) U _)
    refine ⟨g0, ⟨had', ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hpt]; exact hWC
    · rw [hpt]; exact fun _ _ _ => neg_zero.symm
    · rw [hpt]; exact fun _ => (GaugeGroup.mem_lieCSubmodule hG).1 (zero_mem _)
    · exact (pt_conj (T := walkSeq S n mw hmw hC) hG hUG _).trans
        (congrArg (pt hG (T := walkSeq S n mw hmw hC) U) (stW_bgW (T := walkSeq S n mw hmw hC) hG hUG))
    · rw [hpt]; exact ⟨hσ, hcs, hbs⟩
    · exact fun μ hμ c => by rw [hΓ]; exact g1 μ hμ c
    · exact fun μ hμ ν hν => by rw [hΓ]; exact g2 μ hμ ν hν
    · exact fun μ hμ h0 => by rw [hΓ]; exact g3 μ hμ h0

end WalkFamilies
end CoreLean
