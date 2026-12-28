module

public import CoreLean.StepActSpaceLog
public import CoreLean.SchwarzCauchy

@[expose] public section

/-! # The increment of the logarithm in the old terms

BALABAN_CORE.tex, proof of `thm:collected-step`, the steps "The potentials", "The activities", "The logarithm", and "The bound of
`𝐄_g`". Let `𝒞₀`, `𝒞₁`, `𝒞₂` be couplings with the same `g` and with old terms on the same classes, such that the old terms and the
coefficients of `𝒞₁` are those of `𝒞₀` plus `a` times the difference of those of `𝒞₂` and `𝒞₀`, `0 ≤ a < 2`. In the theorem
`𝒞₁` has the terms of both families, `a = E^c_n/E₀`, and `𝒞₂` has the second family divided by `a`, so that the bounds of the
three are the same.

The potentials of `𝒞₁` are `𝐕₀ + a(𝐕₂ - 𝐕₀)` (the last clause of `prop:localised-action`), with one quadratic form. For complex `w`
with `|w| < 2` the potentials `𝐕₀ + w(𝐕₂ - 𝐕₀)` are data of a fluctuation integral with `5C₁₀` in the place of `C₁₀`, holomorphic in
`w`. So the logarithm of the activities is holomorphic in `w` and bounded on this disc, and the lemma of Schwarz bounds its
increment from `w = 0` to `w = a` by `a` times the bound.
* `StepCouplings.Line`: the relation between the three couplings;
* `Potential.pencil`, `Potential.Bounds.pencil`: the potentials `𝐕₀ + w(𝐕₂ - 𝐕₀)`;
* `FluctStep.withC`: the setting of a step with other couplings with the same `g`;
* `FluctStep.cond₅`: the conditions of the activities for `5C₁₀`;
* `FluctStep.Ep_schwarz`: **the bound of the increment**, with every rate between `11κ/10` and `5κ/4`. -/

open Set MeasureTheory Filter
open scoped Classical Matrix Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkBridge WalkLocal PartitionUnity MultiscaleAverages
  RetainedGauge RetainedUnit SequenceOperators CompressedInverse ConcretePairing RetainedSmallField ComplexGauss
  ConjAlgebra ActStep Contracted Contracted.Grid RetainedVariational

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {hG : G.LieInput} {R₀ : SeqDom} {P₀ : DerivedConstants hG R₀.L}
  {ν : SettingNumbers} {κ mm aV0 aV1 B₃ εBF cloc : ℝ} {k n mM : ℕ} {ρ : RefNumbers} {α₀ α₁ E₀ : ℝ}

/-- **The old terms and the coefficients of `𝒞₁` are those of `𝒞₀` plus `a` times the difference of those of `𝒞₂` and `𝒞₀`**, for the
same `g` and the same classes of pairs. -/
structure _root_.CoreLean.RetainedUnit.StepCouplings.Line {𝒢 : StepGeometry hG R₀ P₀ ν κ mm aV0 aV1 B₃ εBF cloc k n mM} (𝒞₀ 𝒞₁ 𝒞₂ : StepCouplings ρ 𝒢 α₀ α₁ E₀)
    (a : ℝ) : Prop where
  g₁ : 𝒞₁.g = 𝒞₀.g
  g₂ : 𝒞₂.g = 𝒞₀.g
  dom₁ : ∀ j, (𝒞₁.T j).dom = (𝒞₀.T j).dom
  dom₂ : ∀ j, (𝒞₂.T j).dom = (𝒞₀.T j).dom
  E : ∀ j, 1 ≤ j → j ≤ n → ∀ X q, ∀ z ∈ 𝒢.S.TL j ∩ X,
    (𝒞₁.T j).E X q z = (𝒞₀.T j).E X q z + (a : ℂ) * ((𝒞₂.T j).E X q z - (𝒞₀.T j).E X q z)
  β : ∀ j, 1 ≤ j → j ≤ n → 𝒞₁.β j = 𝒞₀.β j + a * (𝒞₂.β j - 𝒞₀.β j)

/-- The potential `𝐕₀ + w(𝐕₂ - 𝐕₀)`, with the quadratic form of `𝐕₀`. -/
def _root_.CoreLean.RetainedUnit.Potential.pencil {𝒢 : StepGeometry hG R₀ P₀ ν κ mm aV0 aV1 B₃ εBF cloc k n mM} (V₀ V₂ : Potential 𝒢) (w : ℂ) : Potential 𝒢 where
  V A := V₀.V A + w * (V₂.V A - V₀.V A)
  Qf := V₀.Qf
  V'' A := V₀.V'' A + w * (V₂.V'' A - V₀.V'' A)

theorem _root_.CoreLean.RetainedUnit.Potential.Bounds.pencil {𝒢 : StepGeometry hG R₀ P₀ ν κ mm aV0 aV1 B₃ εBF cloc k n mM} {V₀ V₂ : Potential 𝒢} {Y : Set 𝒢.Tr}
    {C₁₀ εf : ℝ} {q : ℕ} {A : 𝒢.Fld} (h₀ : V₀.Bounds Y C₁₀ E₀ εf q A) (h₂ : V₂.Bounds Y C₁₀ E₀ εf q A) (hQ : V₂.Qf = V₀.Qf) {w : ℂ}
    (hw : ‖w‖ ≤ 2) : (Potential.pencil V₀ V₂ w).Bounds Y (5 * C₁₀) E₀ εf q A := by
  have hq : V₂.quad A = V₀.quad A := by unfold Potential.quad; rw [hQ]
  refine ⟨?_, h₀.symm, fun b b' => ?_, ?_⟩
  · show V₀.V A + w * (V₂.V A - V₀.V A) = V₀.quad A + (V₀.V'' A + w * (V₂.V'' A - V₀.V'' A))
    rw [h₂.eq, h₀.eq, hq]; ring
  · have h1 := h₀.form b b'
    refine h1.trans ?_
    have h2 := (ContinuousLinearMap.opNorm_nonneg _).trans h1
    refine (le_mul_of_one_le_left h2 (by norm_num : (1 : ℝ) ≤ 5)).trans (le_of_eq (by ring))
  · obtain ⟨R, hR⟩ : ∃ R, R = C₁₀ * E₀ * εf * ((R₀.L : ℝ) ^ mM) ^ q * Real.exp (-(4 / 5) * κ * linearSize 𝒢.S n Y) := ⟨_, rfl⟩
    have h1 := h₀.rest
    have h2 := h₂.rest
    rw [← hR] at h1 h2
    show ‖V₀.V'' A + w * (V₂.V'' A - V₀.V'' A)‖ ≤ _
    have h3 : ‖w * (V₂.V'' A - V₀.V'' A)‖ ≤ 2 * (R + R) := by
      rw [norm_mul]
      exact mul_le_mul hw ((norm_sub_le _ _).trans (add_le_add h2 h1)) (norm_nonneg _) two_pos.le
    refine (norm_add_le _ _).trans ((add_le_add h1 h3).trans (le_of_eq ?_))
    rw [hR]; ring

namespace FluctStep

variable {𝔫 : FluctNums} {𝒢 : StepGeometry hG R₀ P₀ ν κ mm aV0 aV1 B₃ εBF cloc k n mM} {𝒞 𝒞₀ 𝒞₁ 𝒞₂ : StepCouplings ρ 𝒢 α₀ α₁ E₀}

/-- **The setting of a step with other couplings** with the same `g`. -/
def withC (X : FluctStep 𝔫 𝒢 𝒞) (𝒞' : StepCouplings ρ 𝒢 α₀ α₁ E₀) (hg : 𝒞'.g = 𝒞.g) (hb : BgArgs 𝒢.OD 𝒞'.T 𝒢.D.U) : FluctStep 𝔫 𝒢 𝒞' :=
  { X with thr₂ := hg ▸ X.thr₂, bgArgs := hb }

/-- **The conditions of the activities for the potentials with `5C₁₀`.** -/
theorem cond₅ (X : FluctStep 𝔫 𝒢 𝒞) (h5 : 5 * (X.C₁₁ * 𝔫.εf) ≤ 1) :
    ActCond 𝔫.F 𝒢.S 𝔫.cA 𝔫.CA κ (5 * 𝔫.C₁₀ * 𝔫.εf * ((𝒢.S.L : ℝ) ^ 𝒢.S.mM) ^ 𝔫.q) (𝔫.εf / 𝒞.g) ∧
    2 ^ 11 * epsH0 𝔫.cA E₀ (5 * 𝔫.C₁₀ * 𝔫.εf * ((𝒢.S.L : ℝ) ^ 𝒢.S.mM) ^ 𝔫.q) κ 𝒢.S.L ((𝒢.S.L : ℝ) ^ 𝒢.S.mM) (𝔫.εf / 𝒞.g) ≤
      5 * (X.C₁₁ * 𝔫.εf) := by
  obtain ⟨hc, -, h1, -⟩ := X.cond
  have hcA := X.act.1
  have hE := X.hE
  have hL1 : (1 : ℝ) ≤ 𝒢.S.L := by exact_mod_cast 𝒢.S.Lpos
  have hM1 : 1 ≤ (𝒢.S.L : ℝ) ^ 𝒢.S.mM := one_le_pow₀ hL1
  have hκ0 : 0 ≤ κ := (by unfold kappaL; norm_num : (0 : ℝ) ≤ kappaL).trans X.hκ
  have hεV := hc.εV0
  obtain ⟨εV, heV⟩ : ∃ e, e = 𝔫.C₁₀ * 𝔫.εf * ((𝒢.S.L : ℝ) ^ 𝒢.S.mM) ^ 𝔫.q := ⟨_, rfl⟩
  have e5 : 5 * 𝔫.C₁₀ * 𝔫.εf * ((𝒢.S.L : ℝ) ^ 𝒢.S.mM) ^ 𝔫.q = 5 * εV := by rw [heV]; ring
  rw [← heV] at hc h1 hεV
  rw [e5]
  obtain ⟨M, hM⟩ : ∃ M, M = (𝒢.S.L : ℝ) ^ 𝒢.S.mM := ⟨_, rfl⟩
  obtain ⟨L, hL⟩ : ∃ L : ℝ, L = 𝒢.S.L := ⟨_, rfl⟩
  rw [← hM, ← hL] at h1 ⊢
  rw [← hM] at hM1
  rw [← hL] at hL1
  have hM0 : 0 < M := zero_lt_one.trans_le hM1
  have hD : 1 ≤ PolymerGrid.D7 := by rw [PolymerGrid.D7]; exact le_add_of_nonneg_left (by positivity)
  have hα : 0 ≤ alp4 𝔫.cA E₀ M := by unfold alp4; positivity
  -- the two summands of the number
  obtain ⟨T, hT⟩ : ∃ T, T = 4 * L ^ (4 : ℕ) * PolymerGrid.D7 * (1 + 2 ^ 12 * M ^ (4 : ℕ)) * Real.exp (19 * κ + 2 ^ 9 + alp4 𝔫.cA E₀ M) :=
    ⟨_, rfl⟩
  obtain ⟨W, hW⟩ : ∃ W, W = 8 * (L * M) ^ (4 : ℕ) * Real.exp (377 * κ + 32) *
    Real.exp (-(1 / 2) * gam2 𝔫.cA M * (1 / 2 * (𝔫.εf / 𝒞.g)) ^ (2 : ℕ)) := ⟨_, rfl⟩
  have hW0 : 0 ≤ W := by rw [hW]; positivity
  have hT4 : 4 ≤ T := by
    have a1 : 1 ≤ L ^ (4 : ℕ) := one_le_pow₀ hL1
    have a2 : 1 ≤ 1 + 2 ^ 12 * M ^ (4 : ℕ) := le_add_of_nonneg_right (by positivity)
    have a3 : 1 ≤ Real.exp (19 * κ + 2 ^ 9 + alp4 𝔫.cA E₀ M) := Real.one_le_exp (by positivity)
    have a4 := one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le a1 hD) a2) a3
    rw [hT]; linarith only [a4]
  have eH : ∀ e, epsH0 𝔫.cA E₀ e κ L M (𝔫.εf / 𝒞.g) = T * (M ^ (8 : ℕ) * e / 𝔫.cA) + W := fun e => by
    unfold epsH0 epsH; rw [hT, hW]
  rw [eH] at h1
  have hx : 0 ≤ M ^ (8 : ℕ) * εV / 𝔫.cA := by positivity
  have h2 := mul_le_mul_of_nonneg_right hT4 hx
  have h3 : 10 * (M ^ (8 : ℕ) * εV / 𝔫.cA) ≤ 1 := by linarith only [h1, h2, h5, hW0, hx]
  refine ⟨⟨hc.L49, hc.κ10, hc.κM, hc.exp, by positivity, hc.t0, ?_⟩, ?_⟩
  · rw [← hM]
    rw [← mul_div_assoc, div_le_one hcA] at h3
    linarith only [h3]
  · rw [eH, show M ^ (8 : ℕ) * (5 * εV) / 𝔫.cA = 5 * (M ^ (8 : ℕ) * εV / 𝔫.cA) by ring]
    linarith only [h1, hW0]

/-- **The potentials of the three couplings** at a representative (the last clause of `prop:localised-action`): the quadratic forms of
`𝐕₀` and `𝐕₂` are the same, and `𝐕₁ = 𝐕₀ + a(𝐕₂ - 𝐕₀)`. -/
theorem line_potentials (𝒱 : LAPots 𝔫 hG R₀ P₀ ν κ mm aV0 aV1 B₃ εBF cloc k n mM ρ α₀ α₁ E₀) {a : ℝ} (hl : 𝒞₀.Line 𝒞₁ 𝒞₂ a) :
    (∀ Y r, (𝒱.Vp 𝒢 𝒞₂ Y r).Qf = (𝒱.Vp 𝒢 𝒞₀ Y r).Qf) ∧
    ∀ {Br : ℝ} (hBr : 1 ≤ Br), Br ≤ 𝒢.Q.Br → ∀ {a₀ a₁ : ℝ}, LocRadii R₀.L ((R₀.L : ℝ) ^ mM) Br α₀ α₁ 𝔫.csp 𝔫.C₁₈ a₀ a₁ →
      ∀ {Z : Set 𝒢.Tr}, 𝒢.ZCond Z → ∀ {Y}, 𝒢.YIn Y Z → ∀ {q' U A' K ψ p}, 𝒢.StepRep Br hBr Z a₀ a₁ q' U A' K ψ p →
        PairArgs 𝒢.OD 𝒞₀.T Y q' U → ∀ A, 𝒢.IsField 𝒞₀.g 𝔫.εf A →
          (𝒱.Vp 𝒢 𝒞₁ Y (restrictPairTo 𝒢.S Z Y q')).V A =
            (Potential.pencil (𝒱.Vp 𝒢 𝒞₀ Y (restrictPairTo 𝒢.S Z Y q')) (𝒱.Vp 𝒢 𝒞₂ Y (restrictPairTo 𝒢.S Z Y q')) a).V A := by
  obtain ⟨𝒟, h𝒟⟩ : ∃ 𝒟 : Fin 3 → StepCouplings ρ 𝒢 α₀ α₁ E₀, 𝒟 = ![𝒞₀, 𝒞₁, 𝒞₂] := ⟨_, rfl⟩
  have d0 : 𝒟 0 = 𝒞₀ := by rw [h𝒟]; rfl
  have d1 : 𝒟 1 = 𝒞₁ := by rw [h𝒟]; rfl
  have d2 : 𝒟 2 = 𝒞₂ := by rw [h𝒟]; rfl
  have hg : ∀ i, (𝒟 i).g = 𝒞₀.g := Fin.forall_fin_succ.2 ⟨by rw [d0], Fin.forall_fin_two.2 ⟨(congrArg _ d1).trans hl.g₁, (congrArg _ d2).trans hl.g₂⟩⟩
  have hd : ∀ i j, ((𝒟 i).T j).dom = (𝒞₀.T j).dom := Fin.forall_fin_succ.2 ⟨fun j => by rw [d0], Fin.forall_fin_two.2
    ⟨fun j => (congrArg (fun 𝒞 : StepCouplings ρ 𝒢 α₀ α₁ E₀ => (𝒞.T j).dom) d1).trans (hl.dom₁ j),
      fun j => (congrArg (fun 𝒞 : StepCouplings ρ 𝒢 α₀ α₁ E₀ => (𝒞.T j).dom) d2).trans (hl.dom₂ j)⟩⟩
  obtain ⟨hQ, hV⟩ := (𝒱.clauses 𝒢).2.2.2.2.2.2.2.1 (ι := Fin 3) ![(a : ℂ) - 1, 1, -(a : ℂ)] 𝒟
    (by rw [Fin.sum_univ_three]; show (a : ℂ) - 1 + 1 + -(a : ℂ) = 0; ring) (fun i i' => (hg i).trans (hg i').symm)
    (fun i i' j => (hd i j).trans (hd i' j).symm)
    (fun j h1 h2 X q z hz => by
      rw [Fin.sum_univ_three, d0, d1, d2]
      show ((a : ℂ) - 1) * (𝒞₀.T j).E X q z + 1 * (𝒞₁.T j).E X q z + -(a : ℂ) * (𝒞₂.T j).E X q z = 0
      rw [hl.E j h1 h2 X q z hz]; ring)
    (fun j h1 h2 => by
      rw [Fin.sum_univ_three, d0, d1, d2]
      show ((a : ℂ) - 1) * (𝒞₀.β j : ℂ) + 1 * (𝒞₁.β j : ℂ) + -(a : ℂ) * (𝒞₂.β j : ℂ) = 0
      rw [hl.β j h1 h2]; push_cast; ring)
  refine ⟨fun Y r => ?_, fun {Br} hBr hQ' {a₀ a₁} hr {Z} hZ {Y} hY {q' U A' K ψ p} h ha A hA => ?_⟩
  · have h := hQ 2 0 Y r
    rwa [d0, d2] at h
  · have h3 := (hV Br hBr hQ' a₀ a₁ hr Z hZ Y hY q' U A' K ψ p h
      (fun i j X z hm hX => by rw [hd i j]; exact ha j X z hm hX) A fun i => by rw [hg i]; exact hA).1
    rw [Fin.sum_univ_three, d0, d1, d2] at h3
    obtain ⟨v₀, e₀⟩ : ∃ v, v = (𝒱.Vp 𝒢 𝒞₀ Y (restrictPairTo 𝒢.S Z Y q')).V A := ⟨_, rfl⟩
    obtain ⟨v₁, e₁⟩ : ∃ v, v = (𝒱.Vp 𝒢 𝒞₁ Y (restrictPairTo 𝒢.S Z Y q')).V A := ⟨_, rfl⟩
    obtain ⟨v₂, e₂⟩ : ∃ v, v = (𝒱.Vp 𝒢 𝒞₂ Y (restrictPairTo 𝒢.S Z Y q')).V A := ⟨_, rfl⟩
    rw [← e₀, ← e₁, ← e₂] at h3
    show _ = (𝒱.Vp 𝒢 𝒞₀ Y (restrictPairTo 𝒢.S Z Y q')).V A +
      (a : ℂ) * ((𝒱.Vp 𝒢 𝒞₂ Y (restrictPairTo 𝒢.S Z Y q')).V A - (𝒱.Vp 𝒢 𝒞₀ Y (restrictPairTo 𝒢.S Z Y q')).V A)
    rw [← e₀, ← e₁, ← e₂]
    have h4 : ((a : ℂ) - 1) * v₀ + 1 * v₁ + -(a : ℂ) * v₂ = 0 := h3
    linear_combination h4

/-- The arguments of the classes are the same for the three couplings. -/
theorem _root_.CoreLean.RetainedUnit.StepCouplings.Line.bgArgs {a : ℝ} (hl : 𝒞₀.Line 𝒞₁ 𝒞₂ a) (h : BgArgs 𝒢.OD 𝒞₀.T 𝒢.D.U) :
    BgArgs 𝒢.OD 𝒞₁.T 𝒢.D.U ∧ BgArgs 𝒢.OD 𝒞₂.T 𝒢.D.U :=
  ⟨fun j X z hm => by rw [hl.dom₁ j]; exact h j X z hm, fun j X z hm => by rw [hl.dom₂ j]; exact h j X z hm⟩

theorem _root_.CoreLean.RetainedUnit.StepCouplings.Line.pairArgs {a : ℝ} (hl : 𝒞₀.Line 𝒞₁ 𝒞₂ a) {Y Z : Set 𝒢.Tr}
    {q : PairOn (N := N) 𝒢.S Z} {U : SupportedConfig 𝒢.S (RetainedSmallField.fineSet 𝒢.S Z) N} (h : PairArgs 𝒢.OD 𝒞₀.T Y q U) :
    PairArgs 𝒢.OD 𝒞₁.T Y q U ∧ PairArgs 𝒢.OD 𝒞₂.T Y q U :=
  ⟨fun j X z hm hX => by rw [hl.dom₁ j]; exact h j X z hm hX, fun j X z hm hX => by rw [hl.dom₂ j]; exact h j X z hm hX⟩

/-- The bounds of the potentials at a family of representatives. -/
theorem Wp_bounds (X : FluctStep 𝔫 𝒢 𝒞) (𝒱 : LAPots 𝔫 hG R₀ P₀ ν κ mm aV0 aV1 B₃ εBF cloc k n mM ρ α₀ α₁ E₀)
    {Z : Finset (scaleGrid 𝒢.S (n + 1)).Idx} (hZ : Z ⊆ X.ΛF) (hZc : (scaleGrid 𝒢.S (n + 1)).Conn Z) {m : ℕ} {O : Set (Fin m → ℂ)}
    (f : X.RepFam Z m O) {z : Fin m → ℂ} (hz : z ∈ O) (Y : Finset (scaleGrid 𝒢.S n).Idx) {B : 𝒢.Fld} (hB : 𝒢.IsRealField 𝒞.g 𝔫.εf B) :
    (X.Wp 𝒱 Z (f.q z) Y).Bounds (gset 𝒢.S n Y) 𝔫.C₁₀ E₀ 𝔫.εf 𝔫.q B := by
  unfold Wp
  split_ifs with hY
  · exact (((𝒱.clauses 𝒢).2.2.1 𝒞 f.Br f.hBr f.le_Br f.a₀ f.a₁ (f.radii.loc f.hBr) (X.gs Z) (X.zcond hZ hZc) _ hY).1
      _ _ _ _ _ _ (f.rep z hz) ((f.args z hz).anti (subset_union_left.trans hY.2)) B hB.1).1
  · have h1 := X.C₁₀_pos.le
    have h2 := X.εf_pos.le
    have h3 := X.hE
    refine ⟨?_, fun _ _ _ _ => rfl, fun _ _ => ?_, ?_⟩
    · show (0 : ℂ) = 1 / 2 * ∑ b, ∑ b', (0 : ℂ) + 0
      simp
    · exact (le_of_eq (norm_zero (E := Matrix (Fin N) (Fin N) ℂ →L[ℂ] Matrix (Fin N) (Fin N) ℂ →L[ℂ] ℂ))).trans
        (by positivity)
    · exact (le_of_eq (norm_zero (E := ℂ))).trans (by positivity)

theorem Wp_cont (X : FluctStep 𝔫 𝒢 𝒞) (𝒱 : LAPots 𝔫 hG R₀ P₀ ν κ mm aV0 aV1 B₃ εBF cloc k n mM ρ α₀ α₁ E₀)
    {Z : Finset (scaleGrid 𝒢.S (n + 1)).Idx} (hZ : Z ⊆ X.ΛF) (hZc : (scaleGrid 𝒢.S (n + 1)).Conn Z) {m : ℕ} {O : Set (Fin m → ℂ)}
    (f : X.RepFam Z m O) {z : Fin m → ℂ} (hz : z ∈ O) (Y : Finset (scaleGrid 𝒢.S n).Idx) :
    ContinuousOn (X.Wp 𝒱 Z (f.q z) Y).V {A | 𝒢.IsRealField 𝒞.g 𝔫.εf A} := by
  unfold Wp
  split_ifs with hY
  · exact (Vp_cont 𝒱 f hz (X.zcond hZ hZc) hY).mono fun A hA => hA.1
  · exact continuousOn_const

/-- **The activity of a polymer in the parameter `w`** (the step "The activities"): a holomorphic function on the disc `|w| < 2` with the
bound of the activities for `5C₁₀`, whose values at `0` and at `a` are the activities for `𝒞₀` and for `𝒞₁`. -/
theorem Hp_pencil (X : FluctStep 𝔫 𝒢 𝒞₀) (𝒱 : LAPots 𝔫 hG R₀ P₀ ν κ mm aV0 aV1 B₃ εBF cloc k n mM ρ α₀ α₁ E₀) {a : ℝ}
    (ha : |a| < 2) (hl : 𝒞₀.Line 𝒞₁ 𝒞₂ a) (h5 : 5 * (X.C₁₁ * 𝔫.εf) ≤ 1) {Z : Finset (scaleGrid 𝒢.S (n + 1)).Idx} (hZ : Z ⊆ X.ΛF)
    (hZc : (scaleGrid 𝒢.S (n + 1)).Conn Z) {Br : ℝ} (hBr : 1 ≤ Br) (hQ : Br ≤ 𝒢.Q.Br) {a₀ a₁ : ℝ} (hr : X.Radii Br a₀ a₁)
    {q : PairOn (N := N) 𝒢.S (X.gs Z)} {U : SupportedConfig 𝒢.S (RetainedSmallField.fineSet 𝒢.S (X.gs Z)) N}
    {A' : XBonds 𝒢.S (X.gs Z) → Matrix (Fin N) (Fin N) ℂ} {K : Form2 N (SequenceAverages.N0 𝒢.S)}
    {ψ : Form0 N (SequenceAverages.N0 𝒢.S)} {p : Form1 N (SequenceAverages.N0 𝒢.S)}
    (h : 𝒢.StepRep Br hBr (X.gs Z) a₀ a₁ q U A' K ψ p) (hq : PairArgs 𝒢.OD 𝒞₀.T (X.gs Z) q U) :
    ∃ F : ℂ → ℂ, AnalyticOnNhd ℂ F (Metric.ball 0 2) ∧
      (∀ w ∈ Metric.ball (0 : ℂ) 2, ‖F w‖ ≤ 5 * (X.C₁₁ * 𝔫.εf) * Real.exp (-(5 / 4 * κ * (scaleGrid 𝒢.S (n + 1)).d Z ∅))) ∧
      F 0 = X.Hp 𝒱 hZ hZc q ∧ F a = (X.withC 𝒞₁ hl.g₁ (hl.bgArgs X.bgArgs).1).Hp 𝒱 hZ hZc q := by
  obtain ⟨hq₁, hq₂⟩ := hl.pairArgs hq
  obtain ⟨hQf, hline⟩ := line_potentials 𝒱 hl
  -- the representative for the three couplings
  let X₁ : FluctStep 𝔫 𝒢 𝒞₁ := X.withC 𝒞₁ hl.g₁ (hl.bgArgs X.bgArgs).1
  let X₂ : FluctStep 𝔫 𝒢 𝒞₂ := X.withC 𝒞₂ hl.g₂ (hl.bgArgs X.bgArgs).2
  have hr₁ : X₁.Radii Br a₀ a₁ := ⟨hr.pos₀, hr.pos₁, hr.sum, hr.six, hr.two, hr.four⟩
  have hr₂ : X₂.Radii Br a₀ a₁ := ⟨hr.pos₀, hr.pos₁, hr.sum, hr.six, hr.two, hr.four⟩
  let f₀ : X.RepFam Z 0 univ := RepFam.one X hBr hQ hr h hq
  let f₁ : X₁.RepFam Z 0 univ := RepFam.one X₁ hBr hQ hr₁ h hq₁
  let f₂ : X₂.RepFam Z 0 univ := RepFam.one X₂ hBr hQ hr₂ h hq₂
  have hg₂ : ∀ {A : 𝒢.Fld}, 𝒢.IsRealField 𝒞₀.g 𝔫.εf A → 𝒢.IsRealField 𝒞₂.g 𝔫.εf A := fun hA => by rw [hl.g₂]; exact hA
  have hQY : ∀ Y, (X₂.Wp 𝒱 Z q Y).Qf = (X.Wp 𝒱 Z q Y).Qf := fun Y => by
    unfold Wp
    split_ifs
    · exact hQf _ _
    · rfl
  -- the data of the pencil
  obtain ⟨d, hd⟩ : ∃ d, d = WalkFamilies.StepGeometry.data (C₁₀ := 5 * 𝔫.C₁₀) (E₀ := E₀) 𝒢 𝒢.step.lt_k 𝒞₀.g_pos X.εf_pos X.cut X.ΛF subset_rfl
      𝔫.q (Metric.ball (0 : ℂ) 2) (fun Y w => Potential.pencil (X.Wp 𝒱 Z q Y) (X₂.Wp 𝒱 Z q Y) w)
      (fun Y _ w hw A hA => (X.Wp_bounds 𝒱 hZ hZc f₀ (mem_univ 0) Y hA).pencil (X₂.Wp_bounds 𝒱 hZ hZc f₂ (mem_univ 0) Y (hg₂ hA)) (hQY Y)
        (mem_ball_zero_iff.1 hw).le)
      (fun Y _ w _ => (X.Wp_cont 𝒱 hZ hZc f₀ (mem_univ 0) Y).add (continuousOn_const.mul
        (((X₂.Wp_cont 𝒱 hZ hZc f₂ (mem_univ 0) Y).mono fun _ hA => hg₂ hA).sub (X.Wp_cont 𝒱 hZ hZc f₀ (mem_univ 0) Y))))
      (fun Y _ A _ w _ => analyticAt_const.add (analyticAt_id.mul analyticAt_const)) := ⟨_, rfl⟩
  have hdV : ∀ Y w B, d.V Y w B = (Potential.pencil (X.Wp 𝒱 Z q Y) (X₂.Wp 𝒱 Z q Y) w).V B := fun Y w B => by rw [hd]; rfl
  have hdχ : d.χ = fun b X' => X.cut.χ b (𝒞₀.g * ‖X'‖) := by rw [hd]; rfl
  -- an activity of this data is that of a data with the same integrand
  have hcongr : ∀ {O : Set (Fin 0 → ℂ)} {t₁ : ℝ} (d' : FluctData G 𝒢.S n X.ΛF 𝒢.bs O ℂ PEmpty.{1} κ E₀
      (𝔫.C₁₀ * 𝔫.εf * ((𝒢.S.L : ℝ) ^ 𝒢.S.mM) ^ 𝔫.q) t₁) (w : ℂ), d'.χ = (fun b X' => X.cut.χ b (𝒞₀.g * ‖X'‖)) →
      (∀ Y, 𝒢.YIn (gset 𝒢.S n Y) (X.gs Z) → ∀ B, 𝒢.IsRealField 𝒞₀.g 𝔫.εf B → d.V Y w B = d'.V Y 0 B) →
      X.A.actH d ∅ Z (X.repQ q U K ψ p) w = X.A.actH d' ∅ Z (X.repQ q U K ψ p) 0 := fun d' w hχ hV => by
    have e : ∀ B : 𝒢.Fld, 𝒢.adField (fun _ => 1) B = B := fun B => by
      funext μ y
      show Ad 1 (B μ y) = B μ y
      simp [Ad]
    refine actH_congr_two X.A d d' rfl Z _ fun p' hp B hB => ?_
    have h3 := actTerm_gauge (Z := Z) (X := X) d d' hdχ hχ (z₁ := w) (z₂ := 0) (u := fun _ => 1) (fun _ => G.carrier.one_mem)
      (fun Y hY B' hB' => by rw [e]; exact hV Y hY B' hB') hp B hB
    rwa [e] at h3
  obtain ⟨hc5, h1⟩ := X.cond₅ h5
  obtain ⟨H1, H2⟩ := actH_le X.A d X.act hc5 (U := X.Ur U) (X.Ur_mem h.rep.real_mem) X.bs_sub Metric.isOpen_ball hZc
    (w := fun _ => X.repW q U A' K ψ p) analyticOnNhd_const (fun _ _ => X.adm_repW hZ hr h) (by linarith only [h1, h5])
  rw [X.pt_repW h] at H1 H2
  refine ⟨fun w => X.A.actH d ∅ Z (X.repQ q U K ψ p) w, H1, fun w hw => (H2 w hw).trans
    (mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le), ?_, ?_⟩
  · refine (hcongr (f₀.data 𝒱 hZ hZc) 0 rfl fun Y _ B _ => ?_).trans (X.Hp_rep 𝒱 hZ hZc f₀ (mem_univ 0)).symm
    rw [hdV]
    show (X.Wp 𝒱 Z q Y).V B + 0 * ((X₂.Wp 𝒱 Z q Y).V B - (X.Wp 𝒱 Z q Y).V B) = (X.Wp 𝒱 Z q Y).V B
    rw [zero_mul, add_zero]
  · refine (hcongr (f₁.data 𝒱 hZ hZc) a (by rw [← hl.g₁]; rfl) fun Y hY B hB => ?_).trans (X₁.Hp_rep 𝒱 hZ hZc f₁ (mem_univ 0)).symm
    rw [hdV]
    show (Potential.pencil (X.Wp 𝒱 Z q Y) (X₂.Wp 𝒱 Z q Y) a).V B = (X₁.Wp 𝒱 Z q Y).V B
    unfold Wp
    rw [ite_eq_left hY, ite_eq_left hY, ite_eq_left hY]
    exact (hline hBr hQ (hr.loc hBr) (X.zcond hZ hZc) hY h (hq.anti (subset_union_left.trans hY.2)) B hB.1).symm

/-- **The increment of `𝖤(W; ·)`** (the step "The bound of `𝐄_g`"): for couplings `𝒞₁` whose old terms are those of `𝒞₀` plus `a` times a
difference with the same bounds, `0 ≤ a < 2`, and under the condition `5C₁₁ε^f ≤ c₇e^{-3κ'}` on the threshold with a rate `κ'`,
`11κ/10 ≤ κ' ≤ 5κ/4`, the functions of `𝒞₁` and `𝒞₀` differ at the arguments of the classes by at most `ae^{-3κ}e^{-(κ' - κ₂)d_{n+1}(W)}`. -/
theorem Ep_schwarz (X : FluctStep 𝔫 𝒢 𝒞₀) (𝒱 : LAPots 𝔫 hG R₀ P₀ ν κ mm aV0 aV1 B₃ εBF cloc k n mM ρ α₀ α₁ E₀) {a : ℝ}
    (ha0 : 0 ≤ a) (ha2 : a < 2) (hl : 𝒞₀.Line 𝒞₁ 𝒞₂ a) {κr : ℝ} (hκ₁ : 11 / 10 * κ ≤ κr) (hκ₂ : κr ≤ 5 / 4 * κ)
    (h5 : 5 * (X.C₁₁ * 𝔫.εf) ≤ PolymerGrid.c7 * Real.exp (-3 * κr)) {W : Finset (scaleGrid 𝒢.S (n + 1)).Idx} (hW : W ⊆ X.ΛF)
    {Br : ℝ} (hBr : 1 ≤ Br) (hQ : Br ≤ 𝒢.Q.Br) {a₀ a₁ : ℝ} (hR : X.SpaceRadii Br a₀ a₁) {r : ℝ} (hr : G.IsLogRadius r)
    (hγ : 𝔫.γ ≤ Real.log (1 + r) / 3) {q : PairOn (N := N) 𝒢.S (X.gs W)}
    {U : SupportedConfig 𝒢.S (RetainedSmallField.fineSet 𝒢.S (X.gs W)) N} {A' : XBonds 𝒢.S (X.gs W) → Matrix (Fin N) (Fin N) ℂ}
    (h : PairSpaceRep (𝒢.Q.withBr Br hBr) (n + 1) (X.gs W) a₀ a₁ a₀ q U A') (hq : PairArgs 𝒢.OD 𝒞₀.T (X.gs W) q U) :
    ‖(X.withC 𝒞₁ hl.g₁ (hl.bgArgs X.bgArgs).1).Ep 𝒱 hW q - X.Ep 𝒱 hW q‖ ≤
      a * (Real.exp (-3 * κ) * Real.exp (-((κr - PolymerGrid.kappa2) * (scaleGrid 𝒢.S (n + 1)).d W ∅))) := by
  have hκ0 := (by unfold kappaL; norm_num : (0 : ℝ) ≤ kappaL).trans X.hκ
  have hk := (kappa_le X.hκ).2
  have hk0 := PolymerGrid.kappa2_nonneg
  have hc7 : PolymerGrid.c7 ≤ 1 := by
    have hD : 1 ≤ PolymerGrid.D7 := by rw [PolymerGrid.D7]; exact le_add_of_nonneg_left (by positivity)
    refine inv_le_one_of_one_le₀ (one_le_mul_of_one_le_of_one_le ?_ hD)
    have h := Real.one_le_exp (by positivity : (0 : ℝ) ≤ 2 ^ 9)
    linarith only [h]
  have h51 : 5 * (X.C₁₁ * 𝔫.εf) ≤ 1 := h5.trans (mul_le_one₀ hc7 (Real.exp_pos _).le
    (Real.exp_le_one_iff.2 (by linarith only [hκ0, hκ₁])))
  have h50 : 0 ≤ 5 * (X.C₁₁ * 𝔫.εf) := mul_nonneg (by norm_num) X.eps_nonneg
  -- the activities in the parameter
  have key : ∀ Z, ∃ F : ℂ → ℂ, ∀ hZ : (scaleGrid 𝒢.S (n + 1)).Conn Z ∧ Z ⊆ W, AnalyticOnNhd ℂ F (Metric.ball 0 2) ∧
      (∀ w ∈ Metric.ball (0 : ℂ) 2, ‖F w‖ ≤ 5 * (X.C₁₁ * 𝔫.εf) * Real.exp (-(5 / 4 * κ * (scaleGrid 𝒢.S (n + 1)).d Z ∅))) ∧
      F 0 = X.HW 𝒱 hW q Z ∧ F a = (X.withC 𝒞₁ hl.g₁ (hl.bgArgs X.bgArgs).1).HW 𝒱 hW q Z := fun Z => by
    by_cases hZ : (scaleGrid 𝒢.S (n + 1)).Conn Z ∧ Z ⊆ W
    swap
    · exact ⟨0, fun h => (hZ h).elim⟩
    have hs := gset_mono (S := 𝒢.S) (n := n + 1) hZ.2
    obtain ⟨K, ψ, p, h1⟩ := hR.exists_stepRep hBr hr hγ (h.restrict hs 𝒢.step.lt_k)
    obtain ⟨F, f1, f2, f3, f4⟩ := X.Hp_pencil 𝒱 (by rwa [abs_of_nonneg ha0]) hl h51 (hZ.2.trans hW) hZ.1 hBr hQ (hR.radii_of hBr) h1
      ((hq.anti hs).restrict hs)
    refine ⟨F, fun _ => ⟨f1, f2, f3.trans ?_, f4.trans ?_⟩⟩
    · unfold HW; rw [dite_eq_left hZ]
    · unfold HW; rw [dite_eq_left hZ]
  choose F hF using key
  obtain ⟨H, hH⟩ : ∃ H : ℂ → Finset (scaleGrid 𝒢.S (n + 1)).Idx → ℂ,
    H = fun w Z => if (scaleGrid 𝒢.S (n + 1)).Conn Z ∧ Z ⊆ W then F Z w else 0 := ⟨_, rfl⟩
  have hHle : ∀ w ∈ Metric.ball (0 : ℂ) 2, ∀ Z, (scaleGrid 𝒢.S (n + 1)).Conn Z →
      ‖H w Z‖ ≤ 5 * (X.C₁₁ * 𝔫.εf) * Real.exp (-(κr * (scaleGrid 𝒢.S (n + 1)).d Z ∅)) := fun w hw Z _ => by
    rw [hH]
    beta_reduce
    split_ifs with hZ
    · refine ((hF Z hZ).2.1 w hw).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (neg_le_neg ?_)) h50)
      exact mul_le_mul_of_nonneg_right hκ₂ (Contracted.Grid.d_nonneg _ _)
    · rw [norm_zero]; exact mul_nonneg h50 (Real.exp_pos _).le
  have hκr : PolymerGrid.kappa2 ≤ κr := by linarith only [hk, hk0, hκ₁]
  have han := polyE_analytic (S := 𝒢.S) (n := n) Metric.isOpen_ball hκr h50 h5 hHle (W := W) fun Z hZc hZ => by
    rw [hH]
    simp only [ite_eq_left (show (scaleGrid 𝒢.S (n + 1)).Conn Z ∧ Z ⊆ W from ⟨hZc, hZ⟩)]
    exact (hF Z ⟨hZc, hZ⟩).1
  obtain ⟨B, hB⟩ : ∃ B, B = Real.exp (-3 * κ) * Real.exp (-((κr - PolymerGrid.kappa2) * (scaleGrid 𝒢.S (n + 1)).d W ∅)) := ⟨_, rfl⟩
  have hbd : ∀ w ∈ Metric.ball (0 : ℂ) 2, ‖polyE 𝒢.S n (H w) W‖ ≤ B := fun w hw => by
    refine (polyE_le hκr h50 h5 (hHle w hw) W).trans ?_
    rw [hB]
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
    have hC7 : 0 ≤ PolymerGrid.C7 := div_nonneg (Real.exp_pos _).le PolymerGrid.c7_pos.le
    refine (mul_le_mul_of_nonneg_left h5 hC7).trans ?_
    have e : PolymerGrid.C7 * (PolymerGrid.c7 * Real.exp (-3 * κr)) = Real.exp (3 * PolymerGrid.kappa2 + -3 * κr) := by
      rw [Real.exp_add, ← mul_assoc]
      exact congrArg (· * _) (div_mul_cancel₀ _ PolymerGrid.c7_pos.ne')
    rw [e]
    exact Real.exp_le_exp.2 (by linarith only [hk, hκ₁])
  have h0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 2 := Metric.mem_ball_self two_pos
  have ha' : (a : ℂ) ∈ Metric.ball (0 : ℂ) 2 := by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg ha0]; exact ha2
  have hs := SchwarzCauchy.schwarz_one (f := fun w => polyE 𝒢.S n (H w) W) (c := 0) (R := 2) (K := B + B) han.differentiableOn
    (fun w hw => (norm_sub_le _ _).trans (add_le_add (hbd w hw) (hbd 0 h0))) ha'
  have e0 : polyE 𝒢.S n (H 0) W = X.Ep 𝒱 hW q := polyE_congr fun Z hZc hZ => by
    rw [hH]; beta_reduce; rw [ite_eq_left ⟨hZc, hZ⟩]; exact (hF Z ⟨hZc, hZ⟩).2.2.1
  have e1 : polyE 𝒢.S n (H a) W = (X.withC 𝒞₁ hl.g₁ (hl.bgArgs X.bgArgs).1).Ep 𝒱 hW q := polyE_congr fun Z hZc hZ => by
    rw [hH]; beta_reduce; rw [ite_eq_left ⟨hZc, hZ⟩]; exact (hF Z ⟨hZc, hZ⟩).2.2.2
  beta_reduce at hs
  rw [e0, e1, sub_zero, Complex.norm_real, Real.norm_of_nonneg ha0] at hs
  rw [← hB]
  refine hs.trans (le_of_eq ?_)
  ring

end FluctStep

end WalkFamilies
end CoreLean

end

end
