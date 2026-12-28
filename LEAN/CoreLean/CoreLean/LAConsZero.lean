module

public import CoreLean.LAVcons
public import CoreLean.LAIVBox
public import CoreLean.LAOldConstituents

@[expose] public section

/-! # The constituents whose functions vanish on their domains

BALABAN_CORE.tex, `def:constituents`: a pair `(τ, □)` of a term treated directly and an index of the partition is a
constituent only if `ζ_□` does not vanish at some site of `X` (first kind), respectively of `X'` (second kind)
(`ConsLive`). The index set `consK12` contains all the pairs; for a pair which is not a constituent the function `𝖪_𝔠`
vanishes identically, since the form `ζ_□𝓗` vanishes on the bonds which the term reads (`KDirect_eq_zero_of_zeta`,
`KAction_eq_zero_of_zeta`, `consKf_eq_zero`), and so do all its terms `f_{𝔠,Y₀}` (`term_zero`, `consTQ_zero`). Hence
the constituent part of the potentials is the same over the constituents of `def:constituents` alone
(`Vcons_filter`, `VconsQ_filter`).
* `iterInt_zero`, `term_zero`, `KDirect_eq_zero_of_zeta`, `KAction_eq_zero_of_zeta`, `ConsLive`, `consKf_eq_zero`,
  `consTQ_zero`, `Vcons_filter`, `VconsQ_filter`. -/

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

namespace ParamExp

variable {ι : Type*} [DecidableEq ι] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

lemma iterInt_zero (l : List ι) (σ : Finset ι) (s : ι → ℂ) : iterInt l σ (fun _ : ι → ℂ => (0 : E)) s = 0 := by
  induction l generalizing s with
  | nil => rfl
  | cons a l ih =>
    simp only [iterInt]
    split_ifs
    · simp only [ih, intervalIntegral.integral_zero]
    · exact ih _

/-- **The terms of the zero function vanish.** -/
lemma term_zero [Fintype ι] (l : List ι) (σ : Finset ι) (s : ι → ℂ) : term l σ (fun _ : ι → ℂ => (0 : E)) s = 0 := by
  unfold term
  rw [Dσ_zero]
  exact iterInt_zero l σ s

end ParamExp

namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators LatticePaths PairConcrete StepCubes

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

omit [NeZero N] in
/-- **`𝖪_𝔠 = 0` for the first kind when `ζ_□` vanishes on `X`.** -/
theorem KDirect_eq_zero_of_zeta {S : SeqDom} {n : ℕ} (hG : G.LieInput) (E : TermFamily (N := N) S)
    {X : Set (Tor (ellT S.L S.mT))} (z : Tor (ellT S.L S.mT)) (i : GIdx S n) (q : PairOn (N := N) S X)
    (hζ : ∀ x : Site (SequenceAverages.N0 S), S.ef x ∈ X → zetaSite i x = 0) (H : Form1 N (SequenceAverages.N0 S)) :
    KDirect (n := n) hG E z i q H = 0 := by
  have hz : zetaField S (zetaSite i) (restrictH X H) = 0 := by
    funext μ x
    show ((zetaSite i x : ℝ) : ℂ) • restrictH X H μ x = 0
    unfold restrictH formValue
    split_ifs with hx
    · rw [hζ x hx.1, Complex.ofReal_zero, zero_smul]
    · rw [smul_zero]
  unfold KDirect
  have h0 : ∀ t : ℝ, directTerm S hG E z q (restrictH X H) (zetaSite i) t = 0 := fun t => by
    unfold directTerm
    rw [hz]
    simp only [smul_zero, add_zero]
    exact deriv_const _ _
  simp only [h0, intervalIntegral.integral_zero]

omit [NeZero N] in
/-- **`𝖪_𝔠 = 0` for the second kind when `ζ_□` vanishes on `X'`.** -/
theorem KAction_eq_zero_of_zeta {S : SeqDom} {n : ℕ} (β : ℝ) (φ : Site (SequenceAverages.N0 S) → ℝ) (j : ℕ)
    (z : Site (SequenceAverages.N0 S)) (i : GIdx S n) (U : Config N (SequenceAverages.N0 S))
    (hζ : ∀ y ∈ DirectAction.cubeX S.L j z, zetaSite i y = 0) (H : Form1 N (SequenceAverages.N0 S)) :
    KAction β φ j z i U H = 0 := by
  unfold KAction DirectAction.Da
  have hV : ∀ (t τ : ℂ), ∀ ρ y, y ∈ DirectAction.cubeX S.L j z →
      expMul ((a0 S : ℝ) : ℂ) (DirectAction.zform t τ (zetaSite i) H) U ρ y =
        expMul ((a0 S : ℝ) : ℂ) (DirectAction.zform t 0 (zetaSite i) H) U ρ y := fun t τ ρ y hy => by
    simp only [expMul, DirectAction.zform, hζ y hy, Complex.ofReal_zero, mul_zero]
  have hf : ∀ t : ℂ, (fun τ : ℂ => actionW (fun x => φ x * hBase S.L j z x)
      (expMul ((a0 S : ℝ) : ℂ) (DirectAction.zform t τ (zetaSite i) H) U)) =
      fun _ : ℂ => actionW (fun x => φ x * hBase S.L j z x)
        (expMul ((a0 S : ℝ) : ℂ) (DirectAction.zform t 0 (zetaSite i) H) U) := fun t => by
    funext τ
    unfold actionW
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => ?_
    by_cases hx : hBase S.L j z x = 0
    · simp [hx]
    · have h0 := corner_mem_cubeX S.Lpos hx (d := 0) fun κ => by rw [Pi.zero_apply, Blocks.cd_zero]; omega
      rw [add_zero] at h0
      have hμ := corner_mem_cubeX S.Lpos hx (DirectAction.cd_unit_le' μ)
      have hν := corner_mem_cubeX S.Lpos hx (DirectAction.cd_unit_le' ν)
      simp only [actionTerm, plaq_eq, hV t τ μ x h0, hV t τ ν x h0, hV t τ ν _ hμ, hV t τ μ _ hν]
  have h0 : ∀ t : ℝ, deriv (fun τ : ℂ => actionW (fun x => φ x * hBase S.L j z x)
      (expMul ((a0 S : ℝ) : ℂ) (DirectAction.zform (t : ℂ) τ (zetaSite i) H) U)) 0 = 0 := fun t => by
    rw [hf (t : ℂ)]
    exact deriv_const _ _
  simp only [h0, intervalIntegral.integral_zero, mul_zero]

/-- **The pairs of `consK12` which are constituents** (`def:constituents`): `ζ_□` does not vanish at some site of `X`,
respectively of `X'`; the cubes are not restricted here. -/
def ConsLive (S : SeqDom) (n : ℕ) : ConsIdx S n → Prop
  | .inl (.triple _ X _, i) => ∃ x : Site (SequenceAverages.N0 S), S.ef x ∈ X ∧ zetaSite (n := n) i x ≠ 0
  | .inl (.pair j z, i) => ∃ x ∈ DirectAction.cubeX S.L j z, zetaSite (n := n) i x ≠ 0
  | .inr _ => True

/-- **The functions of the pairs which are not constituents vanish.** -/
theorem consKf_eq_zero {S : SeqDom} {n : ℕ} (hG : G.LieInput) (Q : PairSetting hG S) (OD : OldTermData S n)
    (E : ℕ → TermFamily (N := N) S) (β : ℕ → ℝ)
    (cZ : ∀ (τ : OldTerm S) (hj : τ.scale ≤ S.k), ZoneChart S Q (box S n τ) τ.scale hj)
    (U₀ : Config N (SequenceAverages.N0 S))
    (hc : ∀ (m : Fin (n + 1)) (_ : {k : Fin 4 → Fin (stepQ S m) // IsGood S m k}), Form1 N (SequenceAverages.N0 S))
    (Θc : ∀ (m : Fin (n + 1)) (_ : {k : Fin 4 → Fin (stepQ S m) // IsGood S m k}),
      Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ)
    (k : ConsIdx S n) (hk : ¬ ConsLive S n k) (H : Form1 N (SequenceAverages.N0 S)) :
    consKf hG Q OD E β cZ U₀ hc Θc k H = 0 := by
  rcases k with ⟨⟨j, X, z⟩ | ⟨j, z⟩, i⟩ | ⟨m, k⟩
  · exact KDirect_eq_zero_of_zeta hG (E j) z i _ (fun x hx => not_not.1 fun h => hk ⟨x, hx, h⟩) _
  · exact KAction_eq_zero_of_zeta (β j) (OD.φ j) j z i U₀ (fun x hx => not_not.1 fun h => hk ⟨x, hx, h⟩) H
  · exact absurd trivial hk

end RetainedSmallField

namespace RemainderLocal

variable {α κ M : Type*} [DecidableEq α] [AddCommMonoid M]

open Classical in
/-- **The constituents of the first two kinds whose terms vanish may be dropped.** -/
theorem Vcons_filter (𝒰 : Finset α) (K₁₂ K₃ : Finset κ) (C : κ → Finset α) (e : Finset α → Finset α)
    (t : κ → Finset α → M) (Y : Finset α) (P : κ → Prop) (ht : ∀ k ∈ K₁₂, ¬ P k → ∀ σ, t k σ = 0) :
    Vcons 𝒰 K₁₂ K₃ C e t Y = Vcons 𝒰 (K₁₂.filter P) K₃ C e t Y := by
  unfold Vcons
  congr 1
  rw [Finset.filter_filter]
  refine (Finset.sum_subset (fun k hk => ?_) fun k hk hk' => ?_).symm
  · obtain ⟨hk₁, hk₂⟩ := Finset.mem_filter.1 hk
    exact Finset.mem_filter.2 ⟨hk₁, hk₂.2⟩
  · obtain ⟨hk₁, hk₂⟩ := Finset.mem_filter.1 hk
    exact ht k hk₁ (fun hP => hk' (Finset.mem_filter.2 ⟨hk₁, hP, hk₂⟩)) _

end RemainderLocal

namespace RetainedUnit

open Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge RetainedVariational MultiscaleAverages
  LatticePaths RelativeAverage AxialReference WalkLocal BlockFormDirichlet PairConcrete RemainderLocal BlockPaths
  AverageHolo ParamExp WalkFamilies WalkBridge

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

variable (S : SeqDom) (n mw : ℕ) (hmw' : mw ≤ (oldSeq S n).mM) (hC : RetainedBaseCells (oldSeq S n) mw)

local notation "TT" => WalkFamilies.walkSeq S n mw hmw' hC

open Classical in
/-- **The terms `f_{𝔠,Y₀}` of a function which vanishes identically vanish.** -/
theorem consTQ_zero {hM : 12 ≤ (TT).L ^ (TT).mM} {hR : 12 * (TT).L ≤ (TT).R}
    {ΩD : Set (Tor (ellT (TT).L (TT).mT))} (hD : GridDirichlet (TT) hM hR ΩD) [Fact (S.IsWide ΩD)] {RW : ℕ}
    {IH I0 IT : Type} (ωH : IH → RWalk hD RW)
    (KH : IH → Quad (TT) N → (LBond (TT) → Mat) →L[ℂ] Form1 N (SequenceAverages.N0 (TT)))
    (ω0 : I0 → RWalk hD RW)
    (K0 : I0 → Quad (TT) N → (LBond (TT) → Mat) →L[ℂ] Form1 N (SequenceAverages.N0 (TT)))
    (ωT : IT → RWalk hD RW)
    (KT : IT → Quad (TT) N → (Form2 N (SequenceAverages.N0 (TT)) × Form0 N (SequenceAverages.N0 (TT)) ×
      Form1 N (SequenceAverages.N0 (TT))) →L[ℂ] Form1 N (SequenceAverages.N0 (TT)))
    (a₃ a₅ : ℝ) (hG : G.LieInput) (hmn : S.mM + n ≤ (TT).mT + (TT).k) (C : Finset (Tor (ellT (TT).L (TT).mT)))
    (cset : Finset (Fin 4 × CoarseL (hS S) S.mT S.k n)) (bset : Finset (Fin 4 × FineL (hS S) S.mT S.k n))
    (rM g : ℝ) (Φ : Quad (TT) N) (K : Form1 N (SequenceAverages.N0 (TT)) → ℂ) (hK : ∀ H, K H = 0)
    (σ : Finset (Tor (ellT (TT).L (TT).mT))) (A : Form1 N (nn (hS S) S.mT S.k n)) :
    consTQ S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn C cset bset rM g Φ K σ A = 0 := by
  unfold consTQ cubeTQ liftT
  split_ifs
  · have e : consFQ S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn C cset bset rM g Φ K
        (liftF (centreSigma0 S n mw hmw' hC hmn C) σ) A = fun _ => 0 := by
      funext s; exact hK _
    show term _ _ (consFQ S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn C cset bset rM g Φ K
        (liftF (centreSigma0 S n mw hmw' hC hmn C) σ) A) 0 = 0
    rw [e]
    exact term_zero _ _ _
  · rfl

open Classical in
/-- **The constituent part of the potentials over the constituents alone**: the pairs whose functions vanish
identically may be dropped from `K₁₂`. -/
theorem VconsQ_filter {hM : 12 ≤ (TT).L ^ (TT).mM} {hR : 12 * (TT).L ≤ (TT).R}
    {ΩD : Set (Tor (ellT (TT).L (TT).mT))} (hD : GridDirichlet (TT) hM hR ΩD) [Fact (S.IsWide ΩD)] {RW : ℕ}
    {IH I0 IT : Type} (ωH : IH → RWalk hD RW)
    (KH : IH → Quad (TT) N → (LBond (TT) → Mat) →L[ℂ] Form1 N (SequenceAverages.N0 (TT)))
    (ω0 : I0 → RWalk hD RW)
    (K0 : I0 → Quad (TT) N → (LBond (TT) → Mat) →L[ℂ] Form1 N (SequenceAverages.N0 (TT)))
    (ωT : IT → RWalk hD RW)
    (KT : IT → Quad (TT) N → (Form2 N (SequenceAverages.N0 (TT)) × Form0 N (SequenceAverages.N0 (TT)) ×
      Form1 N (SequenceAverages.N0 (TT))) →L[ℂ] Form1 N (SequenceAverages.N0 (TT)))
    (a₃ a₅ : ℝ) (hG : G.LieInput) (hmn : S.mM + n ≤ (TT).mT + (TT).k)
    (cset : Finset (Fin 4 × CoarseL (hS S) S.mT S.k n)) (bset : Finset (Fin 4 × FineL (hS S) S.mT S.k n))
    (rM g : ℝ) (Φ : Quad (TT) N) {ι : Type*} (K₁₂ K₃ : Finset ι) (Cc : ι → Finset (Tor (ellT (TT).L (TT).mT)))
    (Kf : ι → Form1 N (SequenceAverages.N0 (TT)) → ℂ) (P : ι → Prop) (hP : ∀ i ∈ K₁₂, ¬ P i → ∀ H, Kf i H = 0)
    (Y : Finset (Tor (ellT (TT).L (TT).mT))) (A : Form1 N (nn (hS S) S.mT S.k n)) :
    VconsQ S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn cset bset rM g Φ K₁₂ K₃ Cc Kf Y A =
      VconsQ S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn cset bset rM g Φ (K₁₂.filter P) K₃ Cc Kf Y A := by
  unfold VconsQ
  exact Vcons_filter _ _ _ _ _ _ Y P fun i hi hPi σ =>
    consTQ_zero S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn (Cc i) cset bset rM g Φ (Kf i) (hP i hi hPi) σ A

end RetainedUnit

end CoreLean
