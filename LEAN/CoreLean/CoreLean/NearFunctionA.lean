module

public import CoreLean.NearFnSum2
public import CoreLean.PolarisationCoeff
public import CoreLean.PolarisationCoefficients
public import CoreLean.NearDerivWard

@[expose] public section

/-! # The hypothesis (a) of `lem:near-cancellation` on the graph of the near function

BALABAN_CORE.tex (`4ce7812bd99d`), proof of `lem:near-function`(a): "In the variables `(λ, B'')` with
`‖λ‖_∞, ‖B''‖_∞ ⩽ r/32` both sides of `Φ_□(T_vB'') = Φ_□(B'')` … agree on the set, by Lemma `lem:real-points`(i). The
identities `DΦ_□(0) = 0` and `D²Φ_□(0)[dλ, B₁] = 0` are those of Lemma `lem:ward`(ii), whose proof applies on the graph
… the centre of `𝔤` being trivial."

A function `λ` on the points of the graph defines the function `λ'` on the sites, `λ'(x) = λ(npt(x))` at the ends of the
edges and `0` elsewhere (`siteLam`), of the same norm on the ends; the transform `T_vB` of `lem:near-cancellation` on the
graph is `T_{λ'}B` on the bonds of the layers (`Tv_eq_TvB`, by `ef_bondMinus`, `ef_bondPlus`), and `dλ` is `dλ'`. So the
invariance of a function `E` of the data under the `T_{λ'}`, `‖λ'‖, ‖B‖ ⩽ s`, gives (a) on the graph with `r/32 ⩽ s`; the
Ward data of `E` (`ward_of_invariance`) are perfect for simple `𝔤` (`perfect_of_simple`), and `lem:ward` gives
`DE(0) = 0` (`D1_eq_zero`) and `D²E(0)[dλ', B₁] = 0` (`ward_ii`): `nf_a`.
* `ef_bondMinus`, `ef_bondPlus`, `IsEnd`, `siteLam`, `Tv_eq_TvB`, `nf_a`. -/

open Set Metric
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex RetainedVariational PairConcrete StepCubes RetainedNear
  RetainedGauge MultiscaleAverages BlockFormDirichlet.LayerBump

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- The first end of a bond of the layers is its first point. -/
lemma ef_bondMinus (T : SeqDom) (c : LBond T) : T.ef (bondMinus T c) = c.val.2.1 := ef_initialFine T c

/-- The second end of a bond of the layers. -/
lemma ef_bondPlus (T : SeqDom) (c : LBond T) : T.ef (bondPlus T c) = c.val.2.1 + step T c.val.1 c.val.2.2 := by
  have hmem : T.bend c.scale c.val.2.1 c.val.2.2 ∈ T.TL 0 := by
    refine SFBounds.T_zero_of_mem T (j := c.scale) ?_
    rw [SFBounds.bend_eq_step]
    exact fun ν => latC_add (c.2.2.1 ν) (step_mem_TL (S := T) c.val.1 c.val.2.2 ν)
  unfold bondPlus
  rw [ef_crd0 T hmem, SFBounds.bend_eq_step]
  rfl

variable {S : SeqDom} {hG : G.LieInput} {Q : PairSetting hG S} {n : ℕ} {k : Fin 4 → Fin (stepQ S n)} {j : ℕ}

/-- A site is an end of an edge. -/
def IsEnd (T : SeqDom) (x : Site (SequenceAverages.N0 T)) : Prop := ∃ c : LBond T, bondMinus T c = x ∨ bondPlus T c = x

open Classical in
/-- The function `λ'` on the sites of a function `λ` on the points of the graph. -/
def siteLam (T : SeqDom) (pt : Tor (ellT T.L T.mT) → P) (lam : P → G.lieCSubmodule hG)
    (x : Site (SequenceAverages.N0 T)) : G.lieCSubmodule hG :=
  if IsEnd T x then lam (pt (T.ef x)) else 0

omit [NeZero N] in
lemma siteLam_minus (T : SeqDom) (pt : Tor (ellT T.L T.mT) → P) (lam : P → G.lieCSubmodule hG) (c : LBond T) :
    siteLam T pt lam (bondMinus T c) = lam (pt c.val.2.1) := by
  classical
  unfold siteLam
  rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨c, Or.inl rfl⟩), ef_bondMinus]

omit [NeZero N] in
lemma siteLam_plus (T : SeqDom) (pt : Tor (ellT T.L T.mT) → P) (lam : P → G.lieCSubmodule hG) (c : LBond T) :
    siteLam T pt lam (bondPlus T c) = lam (pt (c.val.2.1 + step T c.val.1 c.val.2.2)) := by
  classical
  unfold siteLam
  rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨c, Or.inr rfl⟩), ef_bondPlus]

omit [NeZero N] in
/-- The norm of `λ'` is that of `λ` on the ends. -/
lemma norm_siteLam_le (T : SeqDom) (pt : Tor (ellT T.L T.mT) → P) (lam : P → G.lieCSubmodule hG) {s : ℝ}
    (hs : 0 ≤ s) (h : ∀ c : LBond T, ‖lam (pt c.val.2.1)‖ ≤ s ∧ ‖lam (pt (c.val.2.1 + step T c.val.1 c.val.2.2))‖ ≤ s) :
    ‖siteLam T pt lam‖ ≤ s := by
  classical
  refine (pi_norm_le_iff_of_nonneg hs).2 fun x => ?_
  by_cases hx : IsEnd T x
  · obtain ⟨c, hc | hc⟩ := hx
    · rw [← hc, siteLam_minus]; exact (h c).1
    · rw [← hc, siteLam_plus]; exact (h c).2
  · unfold siteLam
    rw [ite_eq_right_of_eq_false _ _ (eq_false hx), norm_zero]; exact hs

omit [NeZero N] in
/-- **The transform on the graph is the transform on the bonds of the layers.** -/
lemma Tv_eq_TvB {T : SeqDom} {q : P} {R : ℝ} (Γ : NCGraph q R (LBond T)) (pt : Tor (ellT T.L T.mT) → P)
    (hsrc : ∀ c, Γ.src c = pt c.val.2.1) (htgt : ∀ c, Γ.tgt c = pt (c.val.2.1 + step T c.val.1 c.val.2.2))
    (lam : P → G.lieCSubmodule hG) (B : LBond T → G.lieCSubmodule hG) (c : LBond T) :
    Tv Γ lam B c = TvB T (liftL hG (siteLam T pt lam)) (dataL hG T B) c := by
  unfold Tv TvB
  rw [hsrc, htgt]
  simp only [liftL, dataL, ContinuousLinearMap.coe_pi', ContinuousLinearMap.coe_comp, Function.comp_apply,
    ContinuousLinearMap.proj_apply, Submodule.subtypeL_apply, siteLam_minus, siteLam_plus]

/-- **The hypothesis (a) on the graph** (see the module documentation). -/
theorem nf_a (hGc : IsClosed G.mats) (hsimple : SimpleLie hG) {T : SeqDom} {q : P} {R : ℝ}
    (Γ : NCGraph q R (LBond T)) (pt : Tor (ellT T.L T.mT) → P)
    (hsrc : ∀ c, Γ.src c = pt c.val.2.1) (htgt : ∀ c, Γ.tgt c = pt (c.val.2.1 + step T c.val.1 c.val.2.2))
    (Et : (LBond T → G.lieCSubmodule hG) → ℂ) {ρ₀ s r : ℝ} (hρ₀ : 0 < ρ₀) (hs : 0 < s) (hr : 0 ≤ r)
    (hrs : r / 32 ≤ s) (hAn : ∀ B, ‖B‖ < ρ₀ → AnalyticAt ℂ Et B)
    (hinv : ∀ (lam : Site (SequenceAverages.N0 T) → G.lieCSubmodule hG) (B : LBond T → G.lieCSubmodule hG),
      ‖lam‖ ≤ s → ‖B‖ ≤ s → ∀ W : LBond T → G.lieCSubmodule hG,
        (∀ cb, (W cb : Mat) = TvB T (liftL hG lam) (dataL hG T B) cb) → Et W = Et B) :
    (∀ (lam : P → G.lieCSubmodule hG) (B'' : LBond T → G.lieCSubmodule hG),
      (∀ c, ‖lam (Γ.src c)‖ ≤ r / 32 ∧ ‖lam (Γ.tgt c)‖ ≤ r / 32) → ‖B''‖ ≤ r / 32 →
      ∀ W : LBond T → G.lieCSubmodule hG, (∀ c, (W c : Mat) = Tv Γ lam B'' c) → Et W = Et B'') ∧
    fderiv ℂ Et 0 = 0 ∧
    ∀ (lam : P → G.lieCSubmodule hG) (B₁ : LBond T → G.lieCSubmodule hG),
      iteratedFDeriv ℂ 2 Et 0 ![RetainedNear.dl Γ lam, B₁] = 0 := by
  classical
  refine ⟨fun lam B'' hl hB W hW => ?_, ?_, ?_⟩
  · have hl' : ‖siteLam T pt lam‖ ≤ r / 32 := norm_siteLam_le T pt lam (by positivity) fun c => by
      rw [← hsrc, ← htgt]; exact hl c
    exact hinv _ B'' (hl'.trans hrs) (hB.trans hrs) W fun c => by rw [hW c, Tv_eq_TvB Γ pt hsrc htgt]
  all_goals
    obtain ⟨hirr, X₀, hX₀, Y₀, hY₀, hXY⟩ := hsimple
    obtain ⟨W, hWmn, hWpl, hWgc, hWD⟩ := ward_of_invariance G hGc hG T Et hρ₀ hs hAn hinv
    have hperf : W.Perfect := W.perfect_of_simple (hWgc ▸ hirr) ⟨X₀, hWgc ▸ hX₀, Y₀, hWgc ▸ hY₀, hXY⟩
  · refine ContinuousLinearMap.ext fun B => ?_
    have h := hWD 1 (fun _ => B)
    rw [W.D1_eq_zero hperf _ fun b => by rw [hWgc]; exact (B b).2] at h
    change fderiv ℂ Et 0 B = 0
    rw [← iteratedFDeriv_one_apply (f := Et) (x := 0) (m := fun _ => B)]
    exact h.symm
  · intro lam B₁
    have h := hWD 2 ![RetainedNear.dl Γ lam, B₁]
    rw [← h]
    have e : (fun i => dataL hG T (![RetainedNear.dl Γ lam, B₁] i)) =
        ![W.dl (liftL hG (siteLam T pt lam)), dataL hG T B₁] := by
      funext i
      fin_cases i
      · funext c
        simp only [Fin.zero_eta, Matrix.cons_val_zero, Ward.WardData.dl, hWpl, hWmn]
        simp only [RetainedNear.dl, dataL, liftL, ContinuousLinearMap.coe_pi', ContinuousLinearMap.coe_comp,
          Function.comp_apply, ContinuousLinearMap.proj_apply, Submodule.subtypeL_apply, siteLam_minus,
          siteLam_plus, hsrc, htgt, Submodule.coe_sub]
      · rfl
    rw [e]
    exact W.ward_ii hperf _ (fun x => by rw [hWgc]; exact (siteLam T pt lam x).2) _ fun b => by
      rw [hWgc]; exact (B₁ b).2

end RetainedSmallField
end CoreLean

end
