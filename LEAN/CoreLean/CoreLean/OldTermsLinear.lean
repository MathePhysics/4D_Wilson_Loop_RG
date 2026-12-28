module

public import CoreLean.LocalisedActionStatement
public import CoreLean.LABoxTermBg

/-! # Multiples of a family of old terms

BALABAN_CORE.tex, the proof of `cor:second-family-background`. The coefficient `eq:coefficient`, the old terms `𝐄_τ`, and the identity
`prop:localised-action`(i) are linear in the pair of the families and the numbers `β_j`. The remainder of the fluctuation in the identity is determined by
`eq:fluctuation-weight` through the reference configuration and the two sets of bonds, so that it is the same for two couplings with the same `g`, and the
difference of the two identities is one of the old terms alone.

* `OldFamily.scale`, `StepCouplings.scale`: the families `a𝐄` and the numbers `aβ_j`, `a ≠ 0`, with the constant `|a|E₀`.
* `IsRefCoefficient.scale`: `aβ` is a coefficient of `a𝐄`.
* `OldTerm.value_scale`: `(a𝐄)_τ = a𝐄_τ`.
* `CoordSetting.congr_data`: the functions of `eq:fluctuation-weight` depend on the reference configuration and the sets of bonds only.
* `IdentityAt.sub`: the difference of the identities for two couplings with the same `g`. -/

@[expose] public section

open Set Filter Topology
open scoped Classical Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedUnit

open Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge RetainedVariational MultiscaleAverages
  LatticePaths AxialReference WalkLocal BlockFormDirichlet PairConcrete RemainderLocal BlockPaths AverageHolo
  SequenceOperators RetainedSmallField RelativeAverage

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {hG : G.LieInput}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

section Family

variable {S : SeqDom} {Q : PairSetting hG S} {j : ℕ} {α₀ α₁ E₀ κ : ℝ}

omit [NeZero N] in
theorem regularSumAt_scale (a : ℂ) (E : TermFamily (N := N) S) (U : Config N (SequenceAverages.N0 S)) (z : Tor (ellT S.L S.mT)) :
    regularSumAt hG j (fun X q z => a * E X q z) U z = a * regularSumAt hG j E U z :=
  (mul_finsum_mem (s := {X | IsLocDomain S j X ∧ z ∈ X}) (fun X => E X (currentPair S hG X U) z) a).symm

/-- **The family `a𝐄`.** -/
def _root_.CoreLean.RetainedSmallField.OldFamily.scale (T : OldFamily Q j α₀ α₁ E₀ κ) (a : ℝ) {E₁ : ℝ} (hE : |a| * E₀ = E₁) :
    OldFamily Q j α₀ α₁ E₁ κ where
  dom := T.dom
  E X q z := (a : ℂ) * T.E X q z
  holo X hX z hz _ c r f hf U hm := (T.holo X hX z hz c r f hf U hm).const_mul _
  gauge_inv X hX z hz q hq h1 h2 w hw := congrArg ((a : ℂ) * ·) (T.gauge_inv X hX z hz q hq h1 h2 w hw)
  bound X hX z hz q hq := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, ← hE, mul_assoc]
    exact mul_le_mul_of_nonneg_left (T.bound X hX z hz q hq) (abs_nonneg a)
  sum_covariant hj := by
    obtain ⟨ε, hε, h⟩ := T.sum_covariant hj
    refine ⟨ε, hε, fun r B hB hBn U hU hX hrX => ?_⟩
    have e : ∀ V : Config N (SequenceAverages.N0 S), ∑ᶠ (z : Tor (ellT S.L S.mT)) (_ : z ∈ S.TL j),
        regularSumAt hG j (fun X q z => (a : ℂ) * T.E X q z) V z =
          (a : ℂ) * ∑ᶠ (z : Tor (ellT S.L S.mT)) (_ : z ∈ S.TL j), regularSumAt hG j T.E V z := fun V =>
      (finsum_congr fun z => finsum_congr fun _ => regularSumAt_scale _ _ _ _).trans
        (mul_finsum_mem (s := S.TL j) (fun z => regularSumAt hG j T.E V z) (a : ℂ)).symm
    rw [e, e, h r B hB hBn U hU hX hrX]
  grid_covariant t ht X hX hsm z hz q U hq htq := congrArg ((a : ℂ) * ·) (T.grid_covariant t ht X hX hsm z hz q U hq htq)
  perm_covariant P hP X hX z hz q U hq h1 h2 hPq := congrArg ((a : ℂ) * ·) (T.perm_covariant P hP X hX z hz q U hq h1 h2 hPq)
  interior_local X hX z hz q hq q' hq' h1 h2 := congrArg ((a : ℂ) * ·) (T.interior_local X hX z hz q hq q' hq' h1 h2)

theorem _root_.CoreLean.RetainedSmallField.OldFamily.IsInvariant.scale {T : OldFamily Q j α₀ α₁ E₀ κ} (h : T.IsInvariant) (a : ℝ) {E₁ : ℝ}
    (hE : |a| * E₀ = E₁) : (T.scale a hE).IsInvariant := fun X hX z hz q hq w hw => congrArg ((a : ℂ) * ·) (h X hX z hz q hq w hw)

/-- **`aβ` is a coefficient of the family `a𝐄`**, `a ≠ 0`. -/
theorem IsRefCoefficient.scale {hj : j ≤ S.k} {c : ZoneChart S Q univ j hj} {a₆ C₂₀ δ Ct Cs β ℓr : ℝ} {T : OldFamily Q j α₀ α₁ E₀ κ}
    (h : Cover.IsRefCoefficient a₆ C₂₀ δ Ct Cs S Q hj c T β ℓr) {a : ℝ} (ha : a ≠ 0) {E₁ : ℝ} (hE : |a| * E₀ = E₁) :
    Cover.IsRefCoefficient a₆ C₂₀ δ Ct Cs S Q hj c (T.scale a hE) (a * β) ℓr := by
  have haC : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ha
  refine ⟨h.1, fun P hP => ?_⟩
  -- the polarisation of the multiple
  have hform : ∀ B₁ B₂ : LBond (zoneT S Q univ j hj) → G.lieCSubmodule hG,
      polForm S c (T.scale a hE).E B₁ B₂ = (a : ℂ) * polForm S c T.E B₁ B₂ := fun B₁ B₂ => by
    have h1 : polPhi S c (T.scale a hE).E = (ContinuousLinearEquiv.unitsEquivAut ℂ (Units.mk0 (a : ℂ) haC)) ∘ polPhi S c T.E := by
      funext B
      show ∑ y, regularSumAt hG j (fun X q z => (a : ℂ) * T.E X q z) _ _ = polPhi S c T.E B * (a : ℂ)
      rw [mul_comm]
      unfold polPhi
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun y _ => regularSumAt_scale _ _ _ _
    unfold polForm
    rw [h1, ContinuousLinearEquiv.iteratedFDeriv_comp_left]
    show iteratedFDeriv ℂ 2 (polPhi S c T.E) 0 ![B₁, B₂] * (a : ℂ) = _
    exact mul_comm _ _
  have h2 := h.2 (fun b b' => (a : ℂ)⁻¹ * P b b') fun B₁ B₂ => by
    have h3 := (hform B₁ B₂).symm.trans (hP B₁ B₂)
    rw [← eq_inv_mul_iff_mul_eq₀ haC, Finset.mul_sum] at h3
    refine h3.trans (Finset.sum_congr rfl fun b _ => ?_)
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun b' _ => (mul_assoc _ _ _).symm
  have h4 : Cover.polBeta S Q hj (fun b b' => (a : ℂ)⁻¹ * P b b') = (a : ℂ)⁻¹ * Cover.polBeta S Q hj P := by
    unfold Cover.polBeta polK
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ => mul_assoc _ _ _
  have h5 : ((a * β : ℝ) : ℂ) - Cover.polBeta S Q hj P = (a : ℂ) * ((β : ℂ) - (a : ℂ)⁻¹ * Cover.polBeta S Q hj P) := by
    rw [mul_sub, mul_inv_cancel_left₀ haC, Complex.ofReal_mul]
  rw [h4] at h2
  rw [h5, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  refine (mul_le_mul_of_nonneg_left h2 (abs_nonneg a)).trans (le_of_eq ?_)
  rw [← hE]
  unfold Cover.polC9
  generalize (2 : ℝ) ^ (6 * 2 ^ 10) = x
  ring

end Family

variable {R₀ : SeqDom} {P₀ : DerivedConstants hG R₀.L} {ν : SettingNumbers} {κ mm aV0 aV1 B₃ εBF cloc : ℝ} {k n mM : ℕ}
  {𝒢 : StepGeometry hG R₀ P₀ ν κ mm aV0 aV1 B₃ εBF cloc k n mM} {ρ : RefNumbers} {α₀ α₁ E₀ : ℝ}

/-- **The couplings with the families `a𝐄^{(j)}` and the numbers `aβ_j`**, `a ≠ 0`, and with the same `g`. -/
def StepCouplings.scale (𝒞 : StepCouplings ρ 𝒢 α₀ α₁ E₀) {a : ℝ} (ha : a ≠ 0) {E₁ : ℝ} (hE : |a| * E₀ = E₁) : StepCouplings ρ 𝒢 α₀ α₁ E₁ where
  g := 𝒞.g
  g_pos := 𝒞.g_pos
  T j := (𝒞.T j).scale a hE
  β j := a * 𝒞.β j
  ℓr := 𝒞.ℓr
  ℓr_ge := 𝒞.ℓr_ge
  ref j h1 hn hj := by
    obtain ⟨c, h⟩ := 𝒞.ref j h1 hn hj
    refine ⟨c, ?_⟩
    rw [mul_div_assoc]
    exact IsRefCoefficient.scale h ha hE

/-- The multiples of a continuous family of couplings are continuous. -/
theorem Couplings.Cont.scale {Pm : Type} [TopologicalSpace Pm] {𝒞 : Pm → StepCouplings ρ 𝒢 α₀ α₁ E₀} (h : Couplings.Cont 𝒢 𝒞) {a : ℝ} (ha : a ≠ 0)
    {E₁ : ℝ} (hE : |a| * E₀ = E₁) : Couplings.Cont 𝒢 fun x => (𝒞 x).scale ha hE :=
  ⟨h.1, fun j h1 hn => (h.2.1 j h1 hn).const_mul a, fun j h1 hn X hX z hz q hq hq1 hq2 => (h.2.2.1 j h1 hn X hX z hz q hq hq1 hq2).const_mul _,
    h.2.2.2⟩

/-- The old terms of the multiples. -/
theorem OldTerm.value_scale {S : SeqDom} (OD : OldTermData S n) (E : ℕ → TermFamily (N := N) S) (β : ℕ → ℝ) (a : ℝ) (τ : OldTerm S)
    (U : Config N (SequenceAverages.N0 S)) :
    τ.value hG OD (fun j X q z => (a : ℂ) * E j X q z) (fun j => a * β j) U = (a : ℂ) * τ.value hG OD E β U := by
  cases τ with
  | triple j X z => rfl
  | pair j z =>
    show -((a * β j : ℝ) : ℂ) * _ = (a : ℂ) * (-(β j : ℂ) * _)
    rw [Complex.ofReal_mul, ← mul_assoc, mul_neg]

omit [NeZero N] in
/-- **The functions of `eq:fluctuation-weight` depend on the setting of the bonds through the reference configuration and the two sets of bonds
only.** -/
theorem CoordSetting.congr_data [NeZero N] {S : SeqDom} {rM : ℝ} {σ σ' : CoordSetting G (r0 (hS S) rM) (hS S) S.mT S.k n} (hV : σ.Vref = σ'.Vref)
    (hc : σ.cset = σ'.cset) (hb : σ.bset = σ'.bset) :
    Bprime σ = Bprime σ' ∧ σ.Cmap = σ'.Cmap ∧ (∀ B c, Jc σ hG B c = Jc σ' hG B c) ∧
      ∀ ΩD U J B, unitForm hG S n ΩD U J σ B = unitForm hG S n ΩD U J σ' B := by
  rcases σ with ⟨cs, bs, _, _, _, V, _, _, _, _, _, _, _, _⟩
  rcases σ' with ⟨cs', bs', _, _, _, V', _, _, _, _, _, _, _, _⟩
  dsimp only at hV hc hb
  subst hV hc hb
  exact ⟨rfl, rfl, fun _ _ => rfl, fun _ _ _ _ => rfl⟩

/-- **The difference of the identities `prop:localised-action`(i)** for two couplings with the same `g`: the remainder of the fluctuation cancels. The
setting `σ` of the bonds is any one at `V^{(n)}`. -/
theorem IdentityAt.sub {𝒞 𝒞' : StepCouplings ρ 𝒢 α₀ α₁ E₀} {rM a₈ εf : ℝ} {W W' : Set 𝒢.Tr → Potential 𝒢} (h : IdentityAt 𝒢 𝒞 rM a₈ εf W)
    (h' : IdentityAt 𝒢 𝒞' rM a₈ εf W') (hg : 𝒞'.g = 𝒞.g) {σ : CoordSetting G (r0 (hS 𝒢.S) rM) (hS 𝒢.S) 𝒢.S.mT 𝒢.S.k n}
    (hV : σ.Vref = 𝒢.D.Vn n) (hc : ∀ c, c ∈ σ.cset ↔ c ∈ cO 𝒢.S n) (hb : ∀ b, b ∈ σ.bset ↔ b ∈ bO 𝒢.S n) {A : 𝒢.Fld}
    (hA : 𝒢.IsRealField 𝒞.g εf A) {Un : Config N (SequenceAverages.N0 𝒢.S)}
    (hUn : SupportedMinimalField (oldSeq 𝒢.S n) hG 𝒢.W aV0 (movedData 𝒢.S n 𝒢.D.U (Bprime σ ((𝒞.g : ℂ) • A)))
      (restrictSupport (oldSeq 𝒢.S n) 𝒢.W Un)) :
    ∑ᶠ (τ : OldTerm 𝒢.S) (_ : τ.Mem 𝒢.OD),
        (τ.value hG 𝒢.OD (fun j => (𝒞.T j).E) 𝒞.β Un - τ.value hG 𝒢.OD (fun j => (𝒞.T j).E) 𝒞.β 𝒢.D.U) -
      ∑ᶠ (τ : OldTerm 𝒢.S) (_ : τ.Mem 𝒢.OD),
        (τ.value hG 𝒢.OD (fun j => (𝒞'.T j).E) 𝒞'.β Un - τ.value hG 𝒢.OD (fun j => (𝒞'.T j).E) 𝒞'.β 𝒢.D.U) =
      ∑ᶠ (Y : Set 𝒢.Tr) (_ : 𝒢.YMeets Y), (W Y).V A - ∑ᶠ (Y : Set 𝒢.Tr) (_ : 𝒢.YMeets Y), (W' Y).V A := by
  obtain ⟨m₁, hm₁, σ₁, _, _, _, _, d₁, a1, a2, a3, -, -, a6, a7⟩ := h
  obtain ⟨m₂, hm₂, σ₂, _, _, _, _, d₂, b1, b2, b3, -, -, b6, b7⟩ := h'
  have hA' : 𝒢.IsRealField 𝒞'.g εf A := by rw [hg]; exact hA
  obtain ⟨p1, p2, p3, p4⟩ := CoordSetting.congr_data (hG := hG) (hV.trans a1.symm) (Finset.ext fun c => (hc c).trans (a2 c).symm)
    (Finset.ext fun b => (hb b).trans (a3 b).symm)
  obtain ⟨q1, q2, q3, q4⟩ := CoordSetting.congr_data (hG := hG) (hV.trans b1.symm) (Finset.ext fun c => (hc c).trans (b2 c).symm)
    (Finset.ext fun b => (hb b).trans (b3 b).symm)
  have hs₁ : σ.cset = σ₁.cset ∧ σ.bset = σ₁.bset := ⟨Finset.ext fun c => (hc c).trans (a2 c).symm, Finset.ext fun b => (hb b).trans (a3 b).symm⟩
  have hs₂ : σ.cset = σ₂.cset ∧ σ.bset = σ₂.bset := ⟨Finset.ext fun c => (hc c).trans (b2 c).symm, Finset.ext fun b => (hb b).trans (b3 b).symm⟩
  have hU₁ := hUn
  rw [p1] at hU₁
  have hU₂ := hUn
  rw [q1, ← hg] at hU₂
  have e6 := a6 A hA Un hU₁
  have f6 := b6 A hA' Un hU₂
  rw [← p1, ← p2, ← hs₁.1, ← hs₁.2, a1, ← hV] at e6
  rw [← q1, ← q2, ← hs₂.1, ← hs₂.2, b1, ← hV, hg] at f6
  have hq : unitForm hG 𝒢.S n 𝒢.ΩD 𝒢.D.U (current (aC (oldSeq 𝒢.S n)) hG 𝒢.D.U) σ₁ (σ.Cmap ((𝒞.g : ℂ) • A)) =
      unitForm hG 𝒢.S n 𝒢.ΩD 𝒢.D.U (current (aC (oldSeq 𝒢.S n)) hG 𝒢.D.U) σ₂ (σ.Cmap ((𝒞.g : ℂ) • A)) :=
    (p4 _ _ _ _).symm.trans (q4 _ _ _ _)
  simp only [← p3] at e6
  simp only [← q3] at f6
  rw [hq] at e6
  have hfl := add_left_cancel (e6.symm.trans f6)
  have e7 := a7 A hA Un hU₁
  have f7 := b7 A hA' Un hU₂
  rw [hg] at f7
  rw [← e7, ← f7, ← hfl]
  ring

end RetainedUnit
end CoreLean

end
