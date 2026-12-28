module

public import CoreLean.CubeContourBall

@[expose] public section

/-! # `prop:cube-gauge`, CG7c-a1: the operators at the trivial configuration under a constant transformation

Proof of `prop:cube-gauge`, "The covariance (iii)": "For `c ∈ G` this follows from Lemma `lem:problem-covariance`, the
operators at the trivial pair and the constraint field being covariant under constant transformations". The trivial
configuration is invariant under a constant transformation (`oneC_gauge_const`); its averages are trivial
(`mpow_oneC`), so that their transports and loops are `id` and the exponents vanish (`expsG_oneC`,
`goodAt_oneC`, `loopsGood_oneC`, existing), and the cone conditions hold (`qGood_oneC`), which are the hypotheses of the covariance lemmata of the operators. The
projections `π` on `0`- and `1`-forms commute with `Ad_c` for `c ∈ G^c` (`proj_Ad`): `piF0_AdF0`, `piF1_AdF1`. The
gauge-fixing operator `R(D^*·)` of the Landau gauge at `id` commutes with `Ad_c` (`Ds1_gauge`, `RsD_gauge_loc`):
`RD_AdF1`.
* `oneC_gauge_const`, `qGood_oneC`, `piF0_AdF0`, `piF1_AdF1`, `Ad_le_two_of_mem`, `fluctuationDs_AdF1`, `RD_AdF1`. -/

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators MultiscaleAverages RelativeAverage
  RetainedVariational BlockPaths LatticePaths LevelsBridge PairConcrete SFBounds

variable {N : ℕ}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => Matˣ

section Lattice

variable {n : ℕ} [NeZero n]

omit [NeZero n] in
/-- The trivial configuration is invariant under a constant transformation. -/
theorem oneC_gauge_const (c : GLN) : (oneC : Config N n).gauge (fun _ => c) = oneC := by
  funext μ x
  simp [Config.gauge, oneC]

end Lattice

/-- The averages of the trivial configuration lie in the charts of `Q'` at every point. -/
theorem qGood_oneC (h m k : ℕ) [∀ l, NeZero (nn h m k l)] :
    ∀ j (y : Site (nn h m k j)), SFCov.QGood h m k (oneC : Config N (nn h m k 0)) j y := by
  intro j
  induction j with
  | zero => intro _; trivial
  | succ j ih =>
    intro y
    refine ⟨fun x i => ?_, fun x => ih _⟩
    rw [mpow_oneC, WalkFamilies.expsG_oneC]
    simp

variable [NeZero N] {G : GaugeGroup N} (hG : G.LieInput)

/-- **`π(Ad_cλ) = Ad_cπλ`** on `0`-forms. -/
theorem piF0_AdF0 {n : ℕ} (D : Set (Site n)) {c : GLN} (hc : c ∈ G.complexified) (l : Form0 N n) :
    piF0 hG D (AdF0 (fun _ => c) l) = AdF0 (fun _ => c) (piF0 hG D l) := by
  funext x
  by_cases hx : x ∈ D
  · simp only [piF0, LinearMap.coe_mk, AddHom.coe_mk, AdF0, Set.indicator_of_mem hx]
    exact proj_Ad hG hc _
  · simp [piF0, AdF0, hx, Ad]

/-- **`π(Ad_cA) = Ad_cπA`** on `1`-forms. -/
theorem piF1_AdF1 {n : ℕ} (D : Set (Site n)) {c : GLN} (hc : c ∈ G.complexified) (A : Form1 N n) :
    piF1 hG D (AdF1 (fun _ => c) A) = AdF1 (fun _ => c) (piF1 hG D A) := by
  funext μ x
  by_cases hx : x ∈ bondsOf D μ
  · simp only [piF1, LinearMap.coe_mk, AddHom.coe_mk, AdF1, Set.indicator_of_mem hx]
    exact proj_Ad hG hc _
  · simp [piF1, AdF1, hx, Ad]

/-- `Ad_c` at most doubles norms for a unitary `c`. -/
theorem Ad_le_two_of_mem {c : GLN} (hc : c ∈ G.carrier) (X : Mat) : ‖Ad c X‖ ≤ 2 * ‖X‖ := by
  have hu := G.unitary _ hc
  have h := GroupMean.norm_Ad_le c X
  have h1 := norm_unit_le_one hu
  have h2 := norm_unit_inv_le_one hu
  have h3 : ‖((c : GLN) : Mat)‖ * ‖X‖ * ‖((c⁻¹ : GLN) : Mat)‖ ≤ 1 * ‖X‖ * 1 :=
    mul_le_mul (mul_le_mul_of_nonneg_right h1 (norm_nonneg _)) h2 (norm_nonneg _) (by positivity)
  linarith [norm_nonneg X]

/-- **`D^*_D(Ad_cA) = Ad_cD^*_DA` at `id`** (the projected divergence of the fluctuations). -/
theorem fluctuationDs_AdF1 (S : SeqDom) (ΩD : Set (Tor (ellT S.L S.mT))) {c : GLN} (hc : c ∈ G.complexified)
    (A : Form1 N (SequenceAverages.N0 S)) :
    WalkLocal.retainedFluctuationDs hG ΩD (oneC : Config N (SequenceAverages.N0 S)) (AdF1 (fun _ => c) A) =
      AdF0 (fun _ => c) (WalkLocal.retainedFluctuationDs hG ΩD oneC A) := by
  unfold WalkLocal.retainedFluctuationDs
  simp only [LinearMap.coe_comp, Function.comp_apply]
  rw [piF1_AdF1 hG _ hc]
  have hD : Ds1L (aC S) (oneC : Config N (SequenceAverages.N0 S)) (AdF1 (fun _ => c) (piF1 hG (SeqDom.ef S ⁻¹' ΩD) A)) =
      AdF0 (fun _ => c) (Ds1L (aC S) oneC (piF1 hG (SeqDom.ef S ⁻¹' ΩD) A)) := by
    have h := Ds1_gauge (a := aC S) (oneC : Config N (SequenceAverages.N0 S)) (fun _ => c)
      (piF1 hG (SeqDom.ef S ⁻¹' ΩD) A)
    rw [oneC_gauge_const] at h
    exact h
  rw [hD, piF0_AdF0 hG _ hc]

/-- **`R(D^*_D Ad_cA) = Ad_cR(D^*_DA)` at `id`**, for `c ∈ G`: the gauge-fixing operator of the Landau gauge. -/
theorem RD_AdF1 (S : SeqDom) (ΩD : Set (Tor (ellT S.L S.mT))) {c : GLN} (hcG : c ∈ G.carrier)
    (hc : c ∈ G.complexified) (A : Form1 N (SequenceAverages.N0 S)) :
    RsD S hG (fun _ => True) (fun W : GLN => LogM (W : Mat)) (oneC : Config N (SequenceAverages.N0 S)) 1
        (SeqDom.ef S ⁻¹' ΩD) (WalkLocal.retainedFluctuationDs hG ΩD oneC (AdF1 (fun _ => c) A)) =
      AdF0 (fun _ => c) (RsD S hG (fun _ => True) (fun W : GLN => LogM (W : Mat)) oneC 1 (SeqDom.ef S ⁻¹' ΩD)
        (WalkLocal.retainedFluctuationDs hG ΩD oneC A)) := by
  rw [fluctuationDs_AdF1 hG S ΩD hc]
  have h := SFBounds.RsD_gauge_loc S hG (oneC : Config N (SequenceAverages.N0 S)) (fun _ => c) (fun _ => hc)
    (fun _ X => Ad_le_two_of_mem hcG X) (fun y => qGood_oneC _ _ _ _ _) 1 (SeqDom.ef S ⁻¹' ΩD)
    (WalkLocal.retainedFluctuationDs hG ΩD oneC A)
  rw [oneC_gauge_const] at h
  exact h

end RetainedSmallField
end CoreLean

end
