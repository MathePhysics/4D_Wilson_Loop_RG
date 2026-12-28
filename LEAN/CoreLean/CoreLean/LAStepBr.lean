module

public import CoreLean.LAStepTop

@[expose] public section

/-! # The clauses of `prop:localised-action` at the setting with `B_r` replaced

The potentials of the step are formed in the setting `𝒢` with `B_r` replaced by `B*` (`StepGeometry.withBr`). The two
settings have the same sequence, background, region, and bonds; this file passes the predicates of the statement from one
to the other.
* `isField_withBr`, `isRealField_withBr`, `layerRep_withBr`.
* `Potential.ofBr`, `Potential.Bounds.ofBr`, `identityAt_ofBr`.
* `cont_withBr`, `termsCorr_withBr`. -/

open Set
open scoped Classical Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedUnit

open Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge RetainedVariational MultiscaleAverages
  LatticePaths AxialReference WalkLocal BlockFormDirichlet PairConcrete RemainderLocal BlockPaths AverageHolo
  SequenceOperators RetainedSmallField RelativeAverage WalkFamilies

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {hG : G.LieInput} {R₀ : SeqDom} {P₀ : DerivedConstants hG R₀.L}
  {ν : SettingNumbers} {κ mm aV0 aV1 B₃ εBF cloc : ℝ} {k n mM : ℕ} {ρ : RefNumbers} {α₀ α₁ E₀ : ℝ}
  {𝒢 𝒢' : StepGeometry hG R₀ P₀ ν κ mm aV0 aV1 B₃ εBF cloc k n mM} {Br : ℝ} {hBr : 1 ≤ Br}

theorem isField_withBr {g εf : ℝ} {A : 𝒢.Fld} (h : 𝒢.IsField g εf A) : (𝒢.withBr Br hBr).IsField g εf A :=
  ⟨h.supp, h.lieC, h.small⟩

theorem isRealField_withBr {g εf : ℝ} {A : 𝒢.Fld} (h : 𝒢.IsRealField g εf A) : (𝒢.withBr Br hBr).IsRealField g εf A :=
  ⟨isField_withBr h.1, h.2⟩

/-- A potential of the setting with `B_r` replaced. -/
def Potential.ofBr (W : Potential (𝒢.withBr Br hBr)) : Potential 𝒢 := ⟨W.V, W.Qf, W.V''⟩

theorem Potential.Bounds.ofBr {W : Potential (𝒢.withBr Br hBr)} {Y : Set 𝒢.Tr} {C εf : ℝ} {q : ℕ} {A : 𝒢.Fld}
    (h : W.Bounds Y C E₀ εf q A) : W.ofBr.Bounds Y C E₀ εf q A := ⟨h.eq, h.symm, h.form, h.rest⟩

theorem identityAt_ofBr {𝒞 : StepCouplings ρ 𝒢 α₀ α₁ E₀} {hle : Br ≤ 𝒢.Q.Br} {rM a₈ εf : ℝ}
    {W : Set 𝒢.Tr → Potential (𝒢.withBr Br hBr)} (h : IdentityAt (𝒢.withBr Br hBr) (𝒞.withBr Br hBr hle) rM a₈ εf W) :
    IdentityAt 𝒢 𝒞 rM a₈ εf fun Y => (W Y).ofBr := by
  obtain ⟨m₁, hm, σ, α, a₄, B_H, C₆, d, h1, h2, h3, h4, h5, h6, h7⟩ := h
  exact ⟨m₁, hm, σ, α, a₄, B_H, C₆, d, h1, h2, h3, h4, h5, fun A hA => h6 A (isRealField_withBr hA),
    fun A hA => h7 A (isRealField_withBr hA)⟩

theorem cont_withBr {Pm : Type} [TopologicalSpace Pm] {𝒞 : Pm → StepCouplings ρ 𝒢 α₀ α₁ E₀} (hle : Br ≤ 𝒢.Q.Br)
    (h : Couplings.Cont 𝒢 𝒞) : Couplings.Cont (𝒢.withBr Br hBr) fun p => (𝒞 p).withBr Br hBr hle :=
  ⟨h.1, h.2.1, fun j h1 h2 X hX z hz q hq => h.2.2.1 j h1 h2 X hX z hz q fun p => (hq p).1,
    fun p p' j => congrArg (TermDomain.withBr hBr hle) (h.2.2.2 p p' j)⟩

theorem _root_.CoreLean.RetainedSmallField.OldFamily.IsInvariant.withBr {S : SeqDom} {Q : PairSetting hG S} {j : ℕ} {κ' : ℝ} {Br' : ℝ} (hBr' : 1 ≤ Br') (hle : Br' ≤ Q.Br)
    {T : OldFamily Q j α₀ α₁ E₀ κ'} (h : T.IsInvariant) : (T.withBr hBr' hle).IsInvariant :=
  fun X hX z hz q hq w hw => h X hX z hz q hq.1 w hw

theorem _root_.CoreLean.RetainedSmallField.OldFamily.IsFull.withBr {S : SeqDom} {Q : PairSetting hG S} {j : ℕ} {κ' : ℝ} {Br' : ℝ} (hBr' : 1 ≤ Br') (hle : Br' ≤ Q.Br)
    {T : OldFamily Q j α₀ α₁ E₀ κ'} (h : T.IsFull) : (T.withBr hBr' hle).IsFull :=
  ⟨fun X => by
    show T.dom.set X ∩ pairSpace₂ (Q.withBr Br' hBr') j X α₀ α₁ = _
    rw [h.set_eq X]
    exact inter_eq_right.2 (pairSpace_withBr_sub hle), h.arg, h.inv.withBr hBr' hle⟩

theorem termsCorr_withBr {Br' : ℝ} {hBr' : 1 ≤ Br'} {𝒞 : StepCouplings ρ 𝒢 α₀ α₁ E₀}
    {𝒞' : StepCouplings ρ 𝒢' α₀ α₁ E₀} (hle : Br ≤ 𝒢.Q.Br) (hle' : Br' ≤ 𝒢'.Q.Br) {X₀ : Set (Site (SequenceAverages.N0 𝒢.S))} {τ : GridMaps.GridMap 𝒢.S 𝒢'.S n X₀} {Y : Set 𝒢.Tr}
    (h : TermsCorr 𝒢 𝒢' 𝒞 𝒞' τ Y) :
    TermsCorr (𝒢.withBr Br hBr) (𝒢'.withBr Br' hBr') (𝒞.withBr Br hBr hle) (𝒞'.withBr Br' hBr' hle') τ Y :=
  fun j h1 h2 X hX hXd X' hX' hm x hx hx' q hq q' hc hs =>
    h j h1 h2 X hX hXd X' hX' hm x hx hx' q hq.1 q' hc hs

theorem layerRep_withBr {Y : Set 𝒢.Tr} {t n' γ₀' : ℝ} {q : PairOn (N := N) 𝒢.S (tilde 𝒢.S 𝒢.side Y)}
    {U : SupportedConfig 𝒢.S (fineSet 𝒢.S (tilde 𝒢.S 𝒢.side Y)) N} {A' : Form1 N (SequenceAverages.N0 𝒢.S)}
    {K : Form2 N (SequenceAverages.N0 𝒢.S)} {ψ : Form0 N (SequenceAverages.N0 𝒢.S)}
    {p : Form1 N (SequenceAverages.N0 𝒢.S)} (h : 𝒢.LayerRep Y t n' γ₀' q U A' K ψ p) :
    (𝒢.withBr Br hBr).LayerRep Y t n' γ₀' q U A' K ψ p :=
  ⟨h.real_mem, h.form_mem, h.second_mem, h.rep, h.a, h.b, h.K_mem, h.ψ_mem, h.p_mem, h.skew, h.c_eq, h.c_size⟩

end RetainedUnit
end CoreLean

end
