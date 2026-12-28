/-
Data with other potentials and other parameters, and `prop:mean-integral`(iv) of BALABAN_CORE.tex at the step.

* `FluctData.withV`: the data with the same cut-offs and marked factors and other potentials, which depend on further parameters;
* `actHm_congr_data`: an activity at `λ` depends on the potentials at `λ` only;
* `FluctData.addW`: the data with the potentials `𝐕 + 𝐖`; `FluctData.famW`: those with `𝐕 + s𝐖`, `s` among the parameters;
* `Em_diff` (`eq:mean-integral-difference`): `|𝖤_{𝐕+𝐖}(X) - 𝖤_𝐕(X)| ≤ 2¹³C₇ε^m_H(ε_W/ε'_V)e^{-(κ' - κ₂)d(X)}`.
-/
module

public import CoreLean.SchwarzCauchy
public import CoreLean.StepActMeanLog

@[expose] public section

open Set MeasureTheory Filter
open scoped Classical Matrix Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkBridge WalkLocal PartitionUnity MultiscaleAverages
  RetainedGauge RetainedUnit SequenceOperators CompressedInverse ConcretePairing RetainedSmallField ComplexGauss
  ConjAlgebra ActStep Contracted Contracted.Grid

variable {N : ℕ} [NeZero N]

set_option hygiene false in
local notation "TT" => walkSeq S n mw hmw hC

variable {G : GaugeGroup N} {hG : G.LieInput} {rM : ℝ} {F : ActNums} {S : SeqDom} {n : ℕ} {hj : n + 1 ≤ S.k}
  {mw : ℕ} {hmw : mw ≤ (oldSeq S n).mM} {hC : RetainedBaseCells (oldSeq S n) mw} {γ CD : ℝ}
  {ΩD : Set (Tor (ellT S.L S.mT))} [Fact (S.IsWide ΩD)] (A : ActStep hG rM F hj hmw hC ΩD γ CD) {Λ : Finset (scaleGrid S (n + 1)).Idx} {Sb : Set (Bd S n)}
  {Pr : Type*} [NormedAddCommGroup Pr] [NormedSpace ℂ Pr] {𝓛 : Set Pr}
  {Pr' : Type*} [NormedAddCommGroup Pr'] [NormedSpace ℂ Pr'] {𝓛' : Set Pr'}
  {𝔸 : Type*} [NormedCommRing 𝔸] [NormedAlgebra ℂ 𝔸] {Gm : Type*} {κ E₀ εV εV' t : ℝ}

/-- The hypotheses of `def:fluctuation-data`(ii) on the potentials. -/
structure IsPot (G : GaugeGroup N) (Λ : Finset (scaleGrid S (n + 1)).Idx) (Sb : Set (Bd S n)) (𝓛 : Set Pr) (κ E₀ εV t : ℝ)
    (V : Finset (scaleGrid S n).Idx → Pr → Fd N S n → ℂ) : Prop where
  meas : ∀ Y, Meets Λ Y → ∀ l ∈ 𝓛, Measurable ((SmallFd G (S₀ S n Sb Y) t).indicator (V Y l))
  holo : ∀ Y, Meets Λ Y → ∀ A ∈ SmallFd G (S₀ S n Sb Y) t, AnalyticOnNhd ℂ (fun l => V Y l A) 𝓛
  bd : ∀ Y, Meets Λ Y → ∀ l ∈ 𝓛, ∀ A ∈ SmallFd G (S₀ S n Sb Y) t,
    ∃ (Qf : Bd S n → Bd S n → Matrix (Fin N) (Fin N) ℂ →L[ℂ] Matrix (Fin N) (Fin N) ℂ →L[ℂ] ℂ) (V'' : ℂ),
      V Y l A = 1 / 2 * ∑ b, ∑ b', Qf b b' (A b.1 b.2) (A b'.1 b'.2) + V'' ∧
      (∀ b b', ‖Qf b b'‖ ≤ εV * Real.exp (-2 * κ * (dn Y + Y.card))) ∧
      ‖V''‖ ≤ E₀ * εV * Real.exp (-(4 / 5) * κ * dn Y)

/-- **The data with other potentials**, which depend on parameters `p` over `λ = π(p)`. -/
def FluctData.withV (d : FluctData G S n Λ Sb 𝓛 𝔸 Gm κ E₀ εV t) {π : Pr' → Pr} (hπ : AnalyticOnNhd ℂ π 𝓛') (hπ' : MapsTo π 𝓛' 𝓛)
    {V : Finset (scaleGrid S n).Idx → Pr' → Fd N S n → ℂ} (hV : IsPot G Λ Sb 𝓛' κ E₀ εV' t V) :
    FluctData G S n Λ Sb 𝓛' 𝔸 Gm κ E₀ εV' t where
  χ := d.χ
  χ_meas := d.χ_meas
  χ_nonneg := d.χ_nonneg
  χ_le := d.χ_le
  χ_one := d.χ_one
  χ_zero := d.χ_zero
  V := V
  V_meas := hV.meas
  V_holo := hV.holo
  V_bd := hV.bd
  D := d.D
  D_ne := d.D_ne
  D_sub := d.D_sub
  X := fun g p => d.X g (π p)
  X_meas := fun g p hp => d.X_meas g _ (hπ' hp)
  X_holo := fun g A hA p hp => AnalyticAt.comp (g := fun l => d.X g l A) (f := π) (d.X_holo g A hA _ (hπ' hp)) (hπ p hp)
  Xs := d.Xs
  X_bd := fun g p hp => d.X_bd g _ (hπ' hp)

omit [NeZero N] in
lemma actTerm_congr_data {t₁ t₂ E₁ E₂ ε₁ ε₂ : ℝ} (d₁ : FluctData G S n Λ Sb 𝓛 𝔸 Gm κ E₁ ε₁ t₁) (d₂ : FluctData G S n Λ Sb 𝓛' 𝔸 Gm κ E₂ ε₂ t₂)
    {l₁ : Pr} {l₂ : Pr'} (hD : d₁.D = d₂.D) (hV : ∀ Y B, d₁.V Y l₁ B = d₂.V Y l₂ B)
    (hX : ∀ g B, d₁.X g l₁ B = d₂.X g l₂ B) (𝔊' : Finset Gm) (D : Finset (Finset (scaleGrid S n).Idx)) (𝔠 : Fd N S n → ℂ) :
    d₁.actTerm 𝔊' l₁ D 𝔠 = d₂.actTerm 𝔊' l₂ D 𝔠 := funext fun B => by
  unfold FluctData.actTerm FluctData.mayer
  simp only [hV, hX, hD]

/-- **An activity at `λ` depends on the potentials and the marked factors at `λ` only.** -/
theorem actHm_congr_data {t₁ t₂ E₁ E₂ ε₁ ε₂ : ℝ} [CompleteSpace 𝔸] (d₁ : FluctData G S n Λ Sb 𝓛 𝔸 Gm κ E₁ ε₁ t₁)
    (d₂ : FluctData G S n Λ Sb 𝓛' 𝔸 Gm κ E₂ ε₂ t₂) {l₁ : Pr} {l₂ : Pr'} (hχ : d₁.χ = d₂.χ) (hD : d₁.D = d₂.D)
    (hV : ∀ Y B, d₁.V Y l₁ B = d₂.V Y l₂ B) (hX : ∀ g B, d₁.X g l₁ B = d₂.X g l₂ B) {a₁ : Pr → Fd N S n} {a₂ : Pr' → Fd N S n}
    (ha : a₁ l₁ = a₂ l₂) (𝔊' : Finset Gm) (Z : Finset (scaleGrid S (n + 1)).Idx) (q : Quad (TT) N) :
    A.actHm d₁ 𝔊' Z a₁ q l₁ = A.actHm d₂ 𝔊' Z a₂ q l₂ := by
  have hY0 : d₁.Y0 𝔊' = d₂.Y0 𝔊' := by unfold FluctData.Y0; rw [hD]
  have hZ0 : d₁.Z0 𝔊' = d₂.Z0 𝔊' := by unfold FluctData.Z0; rw [hY0]
  have hp : d₁.pairs hj 𝔊' Z = d₂.pairs hj 𝔊' Z := by unfold FluctData.pairs; rw [hY0, hZ0]
  have hcut : d₁.cutF 𝔊' = d₂.cutF 𝔊' := by unfold FluctData.cutF; rw [hY0, hχ]
  have e1 : ∀ D P s, A.fPair d₁ 𝔊' Z (d₁.cutF 𝔊') (fun Z₀ s l' => A.mSrc Sb Z₀ (A.ext0 Z₀ Z s) q (a₁ l')) q l₁ D P s =
      (fun Z₀ => A.fI Sb Z₀ (A.ext0 Z₀ Z s) q (A.mSrc Sb Z₀ (A.ext0 Z₀ Z s) q (a₁ l₁)) (d₁.actTerm 𝔊' l₁ D (d₁.cutF 𝔊' D P)))
        (d₁.Z0 𝔊' D P) := fun _ _ _ => rfl
  have e2 : ∀ D P s, A.fPair d₂ 𝔊' Z (d₂.cutF 𝔊') (fun Z₀ s l' => A.mSrc Sb Z₀ (A.ext0 Z₀ Z s) q (a₂ l')) q l₂ D P s =
      (fun Z₀ => A.fI Sb Z₀ (A.ext0 Z₀ Z s) q (A.mSrc Sb Z₀ (A.ext0 Z₀ Z s) q (a₂ l₂)) (d₂.actTerm 𝔊' l₂ D (d₂.cutF 𝔊' D P)))
        (d₂.Z0 𝔊' D P) := fun _ _ _ => rfl
  have e3 : A.fPair d₁ 𝔊' Z (d₁.cutF 𝔊') (fun Z₀ s l' => A.mSrc Sb Z₀ (A.ext0 Z₀ Z s) q (a₁ l')) q l₁ =
      A.fPair d₂ 𝔊' Z (d₂.cutF 𝔊') (fun Z₀ s l' => A.mSrc Sb Z₀ (A.ext0 Z₀ Z s) q (a₂ l')) q l₂ := by
    funext D P s
    rw [e1, e2, hZ0, hcut, ha, actTerm_congr_data d₁ d₂ hD hV hX]
  unfold ActStep.actHm ActStep.actHc FluctData.actSum
  rw [hp, hZ0, e3]

/-- The terms of the logarithm depend on the potentials at `λ` only. -/
theorem Em_congr_data {t₁ t₂ E₁ E₂ ε₁ ε₂ : ℝ} (d₁ : FluctData G S n Λ Sb 𝓛 ℂ Gm κ E₁ ε₁ t₁)
    (d₂ : FluctData G S n Λ Sb 𝓛' ℂ Gm κ E₂ ε₂ t₂) {l₁ : Pr} {l₂ : Pr'} (hχ : d₁.χ = d₂.χ) (hD : d₁.D = d₂.D)
    (hV : ∀ Y B, d₁.V Y l₁ B = d₂.V Y l₂ B) (hX : ∀ g B, d₁.X g l₁ B = d₂.X g l₂ B) {a₁ : Pr → Fd N S n} {a₂ : Pr' → Fd N S n}
    (ha : a₁ l₁ = a₂ l₂) (q : Quad (TT) N) (X : Finset (scaleGrid S (n + 1)).Idx) :
    A.Em d₁ a₁ q l₁ X = A.Em d₂ a₂ q l₂ X :=
  congrArg (fun H => TreeGraph.EX (PolymerGrid.incP (polyX Λ X)) Subtype.val H X)
    (funext fun Z => actHm_congr_data A d₁ d₂ hχ hD hV hX ha ∅ Z.1 q)

/-! ### Further potentials -/

section Further

variable (d : FluctData G S n Λ Sb 𝓛 𝔸 Gm κ E₀ εV (5 / 3 * t))
  (hsh : ∀ μ : Fd N S n, (∀ κ y, μ κ y ∈ G.lie) → (∀ κ y, ‖μ κ y‖ ≤ 1 / 3 * t) → d.ShiftBd μ (1 / 2 * εV'))
  {W : Finset (scaleGrid S n).Idx → Pr → Fd N S n → ℂ} {εW : ℝ}

/-- **The further potentials** of `prop:mean-integral`(iv). -/
structure IsFurther (G : GaugeGroup N) (Λ : Finset (scaleGrid S (n + 1)).Idx) (Sb : Set (Bd S n)) (𝓛 : Set Pr) (κ E₀ εW t : ℝ)
    (W : Finset (scaleGrid S n).Idx → Pr → Fd N S n → ℂ) : Prop where
  meas : ∀ Y, Meets Λ Y → ∀ l ∈ 𝓛, Measurable ((SmallFd G (S₀ S n Sb Y) t).indicator (W Y l))
  holo : ∀ Y, Meets Λ Y → ∀ A ∈ SmallFd G (S₀ S n Sb Y) t, AnalyticOnNhd ℂ (fun l => W Y l A) 𝓛
  bd : ∀ Y, Meets Λ Y → ∀ l ∈ 𝓛, ∀ A ∈ SmallFd G (S₀ S n Sb Y) t, ‖W Y l A‖ ≤ E₀ * εW * Real.exp (-(4 / 5) * κ * dn Y)

variable (hW : IsFurther G Λ Sb 𝓛 κ E₀ εW (5 / 3 * t) W) (hE₀ : 0 ≤ E₀) (hεV' : 0 < εV') (hεW : 0 < εW)

omit [NeZero N] in
include hE₀ hεV' in
/-- The bounds of `𝐕 + s𝐖`. -/
lemma add_bd {Y : Finset (scaleGrid S n).Idx} {v z : ℂ} {B : Fd N S n}
    (hv : ∃ (Qf : Bd S n → Bd S n → Matrix (Fin N) (Fin N) ℂ →L[ℂ] Matrix (Fin N) (Fin N) ℂ →L[ℂ] ℂ) (V'' : ℂ),
      v = 1 / 2 * ∑ b, ∑ b', Qf b b' (B b.1 b.2) (B b'.1 b'.2) + V'' ∧
      (∀ b b', ‖Qf b b'‖ ≤ 1 / 2 * εV' * Real.exp (-2 * κ * (dn Y + Y.card))) ∧
      ‖V''‖ ≤ E₀ * (1 / 2 * εV') * Real.exp (-(4 / 5) * κ * dn Y))
    (hz : ‖z‖ ≤ E₀ * (1 / 2 * εV') * Real.exp (-(4 / 5) * κ * dn Y)) :
    ∃ (Qf : Bd S n → Bd S n → Matrix (Fin N) (Fin N) ℂ →L[ℂ] Matrix (Fin N) (Fin N) ℂ →L[ℂ] ℂ) (V'' : ℂ),
      v + z = 1 / 2 * ∑ b, ∑ b', Qf b b' (B b.1 b.2) (B b'.1 b'.2) + V'' ∧
      (∀ b b', ‖Qf b b'‖ ≤ εV' * Real.exp (-2 * κ * (dn Y + Y.card))) ∧
      ‖V''‖ ≤ E₀ * εV' * Real.exp (-(4 / 5) * κ * dn Y) := by
  obtain ⟨Qf, V'', h1, h2, h3⟩ := hv
  refine ⟨Qf, V'' + z, by rw [h1, add_assoc], fun b b' => (h2 b b').trans
    (mul_le_mul_of_nonneg_right (by linarith only [hεV']) (Real.exp_pos _).le), (norm_add_le _ _).trans ?_⟩
  refine (add_le_add h3 hz).trans (le_of_eq ?_)
  ring

omit [NeZero N] in
include hW hE₀ hεW in
/-- The size of `s𝐖` for `|s| ≤ ε'_V/(2ε_W)`. -/
lemma smul_bd {Y : Finset (scaleGrid S n).Idx} (hY : Meets Λ Y) {l : Pr} (hl : l ∈ 𝓛) {B : Fd N S n}
    (hB : B ∈ SmallFd G (S₀ S n Sb Y) (5 / 3 * t)) {s : ℂ} (hs : ‖s‖ ≤ εV' / (2 * εW)) :
    ‖s * W Y l B‖ ≤ E₀ * (1 / 2 * εV') * Real.exp (-(4 / 5) * κ * dn Y) := by
  rw [norm_mul]
  refine (mul_le_mul hs (hW.bd Y hY l hl B hB) (norm_nonneg _) ((norm_nonneg _).trans hs)).trans (le_of_eq ?_)
  have h1 : εV' / (2 * εW) * εW = 1 / 2 * εV' := by field_simp
  rw [← h1]; ring

omit [NeZero N] in
include hsh hW hE₀ hεV' hεW in
/-- **The potentials `𝐕 + s(p)𝐖`.** -/
lemma pot_add {π : Pr' → Pr} (hπ : AnalyticOnNhd ℂ π 𝓛') (hπ' : MapsTo π 𝓛' 𝓛) {s : Pr' → ℂ} (hs : AnalyticOnNhd ℂ s 𝓛')
    (hs' : ∀ p ∈ 𝓛', ‖s p‖ ≤ εV' / (2 * εW)) :
    IsPot G Λ Sb 𝓛' κ E₀ εV' (5 / 3 * t) (fun Y p B => d.V Y (π p) B + s p * W Y (π p) B) where
  meas Y hY p hp := by
    have e : (SmallFd G (S₀ S n Sb Y) (5 / 3 * t)).indicator (fun B => d.V Y (π p) B + s p * W Y (π p) B) =
        fun B => (SmallFd G (S₀ S n Sb Y) (5 / 3 * t)).indicator (d.V Y (π p)) B +
          s p * (SmallFd G (S₀ S n Sb Y) (5 / 3 * t)).indicator (W Y (π p)) B := funext fun B => by
      by_cases hB : B ∈ SmallFd G (S₀ S n Sb Y) (5 / 3 * t)
      · rw [indicator_of_mem hB, indicator_of_mem hB, indicator_of_mem hB]
      · rw [indicator_of_notMem hB, indicator_of_notMem hB, indicator_of_notMem hB, mul_zero, add_zero]
    rw [e]
    exact (d.V_meas Y hY _ (hπ' hp)).add ((hW.meas Y hY _ (hπ' hp)).const_mul _)
  holo Y hY B hB := fun p hp =>
    (AnalyticAt.comp (g := fun l => d.V Y l B) (f := π) (d.V_holo Y hY B hB _ (hπ' hp)) (hπ p hp)).add
      ((hs p hp).mul (AnalyticAt.comp (g := fun l => W Y l B) (f := π) (hW.holo Y hY B hB _ (hπ' hp)) (hπ p hp)))
  bd Y hY p hp B hB := add_bd hE₀ hεV' (d.bd_of_shift (by linarith only [hεV']) hsh Y hY _ (hπ' hp) B hB)
    (smul_bd hW hE₀ hεW hY (hπ' hp) hB (hs' p hp))

include hsh hW hE₀ hεV' hεW in
/-- The shifted potentials `𝐕 + s(p)𝐖` have the constant `ε'_V`. -/
lemma shift_add (hG : G.LieInput) (ht : 0 < t) {π : Pr' → Pr} (hπ : AnalyticOnNhd ℂ π 𝓛') (hπ' : MapsTo π 𝓛' 𝓛) {s : Pr' → ℂ}
    (hs : AnalyticOnNhd ℂ s 𝓛') (hs' : ∀ p ∈ 𝓛', ‖s p‖ ≤ εV' / (2 * εW)) (μ : Fd N S n) (hμ : ∀ κ y, μ κ y ∈ G.lie)
    (hμt : ∀ κ y, ‖μ κ y‖ ≤ 1 / 3 * t) :
    (d.withV hπ hπ' (pot_add d hsh hW hE₀ hεV' hεW hπ hπ' hs hs')).ShiftBd μ εV' := fun Y hY p hp B hB =>
  add_bd hE₀ hεV' (hsh μ hμ hμt Y hY _ (hπ' hp) B hB) (smul_bd hW hE₀ hεW hY (hπ' hp) (shift_small hG hμ ht hμt hB) (hs' p hp))

end Further

/-! ### `prop:mean-integral`(iv) -/

variable [FiniteDimensional ℂ Pr] {cA CA Cr : ℝ}
  (hc : ActConst F N (Module.finrank ℝ (HS hG)) cA CA Cr) {U : Config N (SequenceAverages.N0 (TT))} (hU : ∀ μ x, U μ x ∈ G.carrier)
  (hSb : Sb ⊆ bStarO S n) (h𝓛 : IsOpen 𝓛) {w : Pr → QuadCoord hG (S := TT)} (hw : AnalyticOnNhd ℂ w 𝓛)
  (d : FluctData G S n Λ Sb 𝓛 ℂ Gm κ E₀ εV (5 / 3 * t)) (hχ : CutOne d) (hcond : ActCond F S cA CA κ εV' (4 / 3 * t))
  (hsh : ∀ μ : Fd N S n, (∀ κ y, μ κ y ∈ G.lie) → (∀ κ y, ‖μ κ y‖ ≤ 1 / 3 * t) → d.ShiftBd μ (1 / 2 * εV'))
  {η : ℝ} {a m ν : Pr → Fd N S n} (hm : IsMean G 𝓛 t η a m ν) (hCr : 0 ≤ Cr)
  (hθ : thM F N Cr ((S.L : ℝ) ^ S.mM) η ≤ 1) {κr : ℝ} (hκr : PolymerGrid.kappa2 ≤ κr) (hκr' : κr ≤ 5 / 4 * κ)
  (hε : 2 ^ 11 * epsHm cA E₀ εV' κ S.L ((S.L : ℝ) ^ S.mM) t (thM F N Cr ((S.L : ℝ) ^ S.mM) η) ≤
    PolymerGrid.c7 * Real.exp (-3 * κr))
  {W : Finset (scaleGrid S n).Idx → Pr → Fd N S n → ℂ} {εW : ℝ} (hW : IsFurther G Λ Sb 𝓛 κ E₀ εW (5 / 3 * t) W)
  (hE₀ : 0 ≤ E₀) (hεW : 0 < εW) (hεWV : εW ≤ 1 / 2 * εV')

/-- **The data with the potentials `𝐕 + 𝐖`.** -/
def FluctData.addW (hεV' : 0 < εV') : FluctData G S n Λ Sb 𝓛 ℂ Gm κ E₀ εV' (5 / 3 * t) :=
  d.withV analyticOnNhd_id (mapsTo_id 𝓛) (pot_add d hsh hW hE₀ hεV' hεW analyticOnNhd_id (mapsTo_id 𝓛) (s := fun _ => 1)
    analyticOnNhd_const fun _ _ => by
      rw [norm_one, le_div_iff₀ (by linarith only [hεW])]; linarith only [hεWV])

/-- The fields of the data with `𝐕 + 𝐖`. -/
lemma addW_fields (hεV' : 0 < εV') : (d.addW hsh hW hE₀ hεW hεWV hεV').χ = d.χ ∧ (d.addW hsh hW hE₀ hεW hεWV hεV').D = d.D ∧
    (∀ Y l B, (d.addW hsh hW hE₀ hεW hεWV hεV').V Y l B = d.V Y l B + 1 * W Y l B) ∧
    ∀ g l B, (d.addW hsh hW hE₀ hεW hεWV hεV').X g l B = d.X g l B :=
  ⟨rfl, rfl, fun _ _ _ => rfl, fun _ _ _ => rfl⟩

/-- The shifted potentials `𝐕 + 𝐖` have the constant `ε'_V`. -/
lemma addW_shift (hG : G.LieInput) (ht : 0 < t) (hεV' : 0 < εV') (μ : Fd N S n) (hμ : ∀ κ y, μ κ y ∈ G.lie)
    (hμt : ∀ κ y, ‖μ κ y‖ ≤ 1 / 3 * t) : (d.addW hsh hW hE₀ hεW hεWV hεV').ShiftBd μ εV' :=
  shift_add d hsh hW hE₀ hεV' hεW hG ht analyticOnNhd_id (mapsTo_id 𝓛) (s := fun _ => 1) analyticOnNhd_const (fun _ _ => by
      rw [norm_one, le_div_iff₀ (by linarith only [hεW])]; linarith only [hεWV]) μ hμ hμt

include hc hU hSb h𝓛 hw hχ hcond hsh hm hCr hθ hκr hκr' hε hW hE₀ hεW hεWV in
/-- **`prop:mean-integral`(iv)** (`eq:mean-integral-difference`), with the rates of (ii), (iii), and (v). -/
theorem Em_diff {X : Finset (scaleGrid S (n + 1)).Idx} (hadm : ∀ l ∈ 𝓛, A.AdmT X CA U (w l)) {l : Pr} (hl : l ∈ 𝓛) :
    ‖A.Em (d.addW hsh hW hE₀ hεW hεWV hcond.εV0) a (pt hG U (w l)) l X - A.Em d a (pt hG U (w l)) l X‖ ≤
      2 ^ 13 * PolymerGrid.C7 * epsHm cA E₀ εV' κ S.L ((S.L : ℝ) ^ S.mM) t (thM F N Cr ((S.L : ℝ) ^ S.mM) η) * (εW / εV') *
        Real.exp (-((κr - PolymerGrid.kappa2) * (scaleGrid S (n + 1)).d X ∅)) := by
  have ht := t_pos hcond
  have hεV' := hcond.εV0
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = εV' / (2 * εW) := ⟨_, rfl⟩
  have hρ1 : 1 ≤ ρ := by rw [hρ, le_div_iff₀ (by linarith only [hεW])]; linarith only [hεWV]
  -- the family of data
  obtain ⟨O, hO⟩ : ∃ O : Set (Pr × ℂ), O = 𝓛 ×ˢ Metric.ball (0 : ℂ) ρ := ⟨_, rfl⟩
  have hOo : IsOpen O := by rw [hO]; exact h𝓛.prod Metric.isOpen_ball
  have h1 : ∀ p ∈ O, p.1 ∈ 𝓛 := fun p hp => by rw [hO] at hp; exact hp.1
  have h2 : ∀ p ∈ O, ‖p.2‖ ≤ εV' / (2 * εW) := fun p hp => by
    rw [hO] at hp; rw [← hρ]; exact (mem_ball_zero_iff.1 hp.2).le
  have hfst : AnalyticOnNhd ℂ (Prod.fst : Pr × ℂ → Pr) O := fun p _ => analyticAt_fst
  have hsnd : AnalyticOnNhd ℂ (Prod.snd : Pr × ℂ → ℂ) O := fun p _ => analyticAt_snd
  obtain ⟨df, hdχ, hdD, hdV, hdX, hshf⟩ : ∃ df : FluctData G S n Λ Sb O ℂ Gm κ E₀ εV' (5 / 3 * t), df.χ = d.χ ∧ df.D = d.D ∧
      (∀ Y p B, df.V Y p B = d.V Y p.1 B + p.2 * W Y p.1 B) ∧ (∀ g p B, df.X g p B = d.X g p.1 B) ∧
      ∀ μ : Fd N S n, (∀ κ y, μ κ y ∈ G.lie) → (∀ κ y, ‖μ κ y‖ ≤ 1 / 3 * t) → df.ShiftBd μ εV' :=
    ⟨d.withV hfst h1 (pot_add d hsh hW hE₀ hεV' hεW hfst h1 hsnd h2), rfl, rfl, fun _ _ _ => rfl, fun _ _ _ => rfl,
      shift_add d hsh hW hE₀ hεV' hεW hG ht hfst h1 hsnd h2⟩
  obtain ⟨haχ, haD, haV, haX⟩ := addW_fields d hsh hW hE₀ hεW hεWV hεV'
  have hash := addW_shift d hsh hW hE₀ hεW hεWV hG ht hεV'
  generalize d.addW hsh hW hE₀ hεW hεWV hcond.εV0 = da at haχ haD haV haX hash ⊢
  have hχf : CutOne df := by unfold CutOne; rw [hdχ]; exact hχ
  have hχa : CutOne da := by unfold CutOne; rw [haχ]; exact hχ
  have hmf : IsMean G O t η (fun p => a p.1) (fun p => m p.1) (fun p => ν p.1) := ⟨fun p hp => hm.eq _ (h1 p hp),
    fun p hp => hm.m_lie _ (h1 p hp), fun p hp => hm.ν_lie _ (h1 p hp), fun p hp => hm.m_le _ (h1 p hp), fun p hp => hm.ν_le _ (h1 p hp),
    fun κ y p hp => AnalyticAt.comp (g := fun l => a l κ y) (f := Prod.fst) (hm.holo κ y _ (h1 p hp)) analyticAt_fst⟩
  have hwf : AnalyticOnNhd ℂ (fun p : Pr × ℂ => w p.1) O := fun p hp =>
    AnalyticAt.comp (g := w) (f := Prod.fst) (hw _ (h1 p hp)) analyticAt_fst
  obtain ⟨h3, h4⟩ := Em_holo A hc hU hSb hOo hwf df hχf hcond hshf hmf hCr hθ hκr hκr' hε (X := X) fun p hp => hadm _ (h1 p hp)
  -- the two systems of potentials
  have e0 : A.Em d a (pt hG U (w l)) l X = A.Em df (fun p => a p.1) (pt hG U (w l)) (l, (0 : ℂ)) X :=
    Em_congr_data A d df hdχ.symm hdD.symm (fun Y B => by rw [hdV, zero_mul, add_zero]) (fun g B => (hdX g (l, 0) B).symm)
      (a₁ := a) (a₂ := fun p => a p.1) rfl _ X
  have e1 : A.Em da a (pt hG U (w l)) l X = A.Em df (fun p => a p.1) (pt hG U (w l)) (l, (1 : ℂ)) X :=
    Em_congr_data A da df (haχ.trans hdχ.symm) (haD.trans hdD.symm) (fun Y B => by rw [hdV, haV])
      (fun g B => (haX g l B).trans (hdX g (l, 1) B).symm) (a₁ := a) (a₂ := fun p => a p.1) rfl _ X
  have h5a := (Em_holo A hc hU hSb h𝓛 hw da hχa hcond hash hm hCr hθ hκr hκr' hε hadm).2 l hl
  have hB0 : ∀ c B e : ℝ, 2 ^ 13 * c * B * (εW / εV') * e = 2 * (2 ^ 11 * c * B * e) / ρ := fun c B e => by
    rw [hρ]; field_simp
  rw [hB0]
  generalize 2 ^ 11 * PolymerGrid.C7 * _ * _ = B at h4 h5a ⊢
  rcases hρ1.eq_or_lt with h5 | h5
  · -- `ρ = 1`: both terms are bounded by `B`
    have h6 : ‖A.Em d a (pt hG U (w l)) l X‖ ≤ B := by
      rw [e0]; exact h4 (l, 0) (by rw [hO]; exact ⟨hl, Metric.mem_ball_self (by linarith only [hρ1])⟩)
    rw [← h5, div_one, two_mul]
    exact (norm_sub_le _ _).trans (add_le_add h5a h6)
  · have hin : ∀ s ∈ Metric.ball (0 : ℂ) ρ, (l, s) ∈ O := fun s hs => by rw [hO]; exact ⟨hl, hs⟩
    have h6 : DifferentiableOn ℂ (fun s : ℂ => A.Em df (fun p => a p.1) (pt hG U (w l)) (l, s) X) (Metric.ball 0 ρ) := fun s hs =>
      (AnalyticAt.comp (g := fun p : Pr × ℂ => A.Em df (fun p => a p.1) (pt hG U (w p.1)) p X) (f := fun s : ℂ => (l, s))
        (h3 _ (hin s hs)) (analyticAt_const.prod analyticAt_id)).differentiableAt.differentiableWithinAt
    have h0m : (0 : ℂ) ∈ Metric.ball (0 : ℂ) ρ := Metric.mem_ball_self (by linarith only [hρ1])
    have h7 := SchwarzCauchy.schwarz_one h6 (K := 2 * B) (fun s hs => (norm_sub_le _ _).trans
      ((add_le_add (h4 _ (hin s hs)) (h4 _ (hin 0 h0m))).trans (le_of_eq (two_mul B).symm))) (z := 1)
      (by rw [mem_ball_zero_iff, norm_one]; exact h5)
    rw [sub_zero, norm_one, mul_one] at h7
    rw [e1, e0]; exact h7

end WalkFamilies
end CoreLean

end
