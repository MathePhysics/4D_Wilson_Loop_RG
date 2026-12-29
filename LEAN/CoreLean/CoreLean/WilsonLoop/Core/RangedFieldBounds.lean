module

public import CoreLean.WilsonLoop.Core.RangedField
public import CoreLean.LAConsGoodBg
public import CoreLean.RemRowsSupport

/-!
# The bounds of the field with parameters in the interior

For the form `𝓗°(s)` of `rangedField` (Core, `BALABAN_CORE.tex`, `lem:step-field`(ii) with `i = n`): its values lie in
`𝔤^c`, and at the background it satisfies the bounds in the unit `a_n` with the number `η₀` on the sets of sites of the
layer `n` of the old sequence, with the differences and the transports of the background.
-/

@[expose] public section

open scoped Classical Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open RetainedUnit Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge RetainedVariational MultiscaleAverages
  LatticePaths RelativeAverage AxialReference WalkLocal BlockFormDirichlet PairConcrete RemainderLocal BlockPaths
  AverageHolo ParamExp WalkFamilies WalkBridge RetainedSmallField

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

variable {hG : G.LieInput} {S : SeqDom} {n : ℕ} {rM : ℝ} {F : WalkNums} {hj : n < S.k} {mw : ℕ}
  {hmw' : mw ≤ (oldSeq S n).mM} {hC : RetainedBaseCells (oldSeq S n) mw} {Q : PairSetting hG S}
  {U : Config N (SequenceAverages.N0 S)} {γ B κp c₁₂ C₁₉ a₃ a₅ αb C₁₇ : ℝ}

set_option hygiene false in
local notation "TT" => WalkFamilies.walkSeq S n mw hmw' hC
set_option hygiene false in
local notation "wH" => trip3W (tωP O.hD F.RW F.hRW) (walkZ O.hD F.RW) (tωM O.hD F.hRW F.hRXW)
set_option hygiene false in
local notation "fH" => tKH F.hme O.heM O.hD G hG F.hRW F.hRXW F.γb
set_option hygiene false in
local notation "w0" => trip3W (tωG O.hD F.hRW) (walkZ O.hD F.RW) (tωY O.hD F.hRW F.hRXW)
set_option hygiene false in
local notation "f0" => tKH0 F.hme O.heM O.hD G hG F.hRW F.hRXW F.γb
set_option hygiene false in
local notation "wT" => tωGt O.hD F.hRW F.hRXW
set_option hygiene false in
local notation "fT" => tKGt F.hme O.heM O.hD G hG F.hRW F.hRXW F.γb

set_option hygiene false in
local notation "gT" => wcells S n mw hmw' hC

/-- The form `𝓗°(s)` has values in `𝔤^c`. -/
theorem rangedField_mem_lieC {ΩD : Set (Tor (ellT (TT).L (TT).mT))} [Fact (S.IsWide ΩD)] (O : StepObjs hG rM F hj hmw' hC ΩD Q U γ B κp c₁₂ C₁₉ a₃ a₅ αb C₁₇) (q : Quad (TT) N) (g : ℝ)
    (A : Form1 N (nn (hS S) S.mT S.k n)) (X Z : Finset (scaleGrid S n).Idx) (p : (scaleGrid S n).Idx → ℂ) (μ : Fin 4)
    (x : Site (SequenceAverages.N0 S)) : rangedField O q g A X Z p μ x ∈ G.lieC := by
  have hval : ∀ (Ω : Set (Tor (ellT (TT).L (TT).mT))) (w : retainedTripleFineSpace hG Ω) μ x,
      (w : Form1 N (SequenceAverages.N0 (TT))) μ x ∈ G.lieC := fun Ω w μ x => by
    obtain ⟨y, hy⟩ := w.2
    rw [← hy]; exact piF1_val_mem hG _ y μ x
  exact (GaugeGroup.mem_lieCSubmodule hG).1 (sub_mem ((GaugeGroup.mem_lieCSubmodule hG).2 (hval _ _ μ x))
    ((GaugeGroup.mem_lieCSubmodule hG).2 (hval _ _ μ x)))

/-- **The numbers of the bound of the field of the fluctuation**: the conditions on `L`, `R`, `M`, the rate `δ/4` of the
walks, and the torus, and the bound `B_𝔟` of the data in the unit of their bonds. -/
structure FieldNums {ΩD : Set (Tor (ellT (TT).L (TT).mT))} [Fact (S.IsWide ΩD)] (O : StepObjs hG rM F hj hmw' hC ΩD Q U γ B κp c₁₂ C₁₉ a₃ a₅ αb C₁₇) (q : Quad (TT) N) (g : ℝ)
    (A : Form1 N (nn (hS S) S.mT S.k n)) (Bb : ℝ) : Prop where
  C₁₉_nonneg : 0 ≤ C₁₉
  R27 : 27 ≤ (TT).R
  δ_pos : 0 < F.δ
  β_nonneg : 0 ≤ F.β
  r1 : (TT).toContSeq.r1 (1 / 2) (F.δ / 4 / 2) ≤ (((TT).R * (TT).L ^ (TT).mM : ℕ) : ℝ)
  c1 : 0 ≤ (TT).toContSeq.c1 (1 / 2) (F.δ / 4 / 2)
  L9 : 9 ≤ S.L
  N0 : 4 * S.L ^ n < SequenceAverages.N0 S
  RM : 2 * S.L ≤ S.R * S.L ^ S.mM
  RMT : (TT).L ≤ (TT).R * (TT).L ^ (TT).mM
  Bb_nonneg : 0 ≤ Bb
  data : ∀ X Z : Finset (scaleGrid S n).Idx,
    WalkFamilies.Admissible O.hD F.RW (QXT (hM := O.hM) (hR := O.hR) (N := N) G F.ccube F.cE F.RX γ F.β)
      ((TT).ef ⁻¹' gset S n (X ∪ Z)) q →
    ∀ c, c.val.ac * ‖rowsOf (ZSigma O.hD S.mM n (centreYc S n mw hmw' hC (gT X)) (gT Z))
      (rowsQ S n mw hmw' hC hG O.σ.cset O.σ.bset rM g q A) c‖ ≤ Bb

/-- **The number `η₀`** of `lem:step-field`. -/
def FieldNums.η₀ (hmw' : mw ≤ (oldSeq S n).mM) (hC : RetainedBaseCells (oldSeq S n) mw) (F : WalkNums) (κp C₁₉ Bb : ℝ) : ℝ :=
  20 * C₁₉ * (TT).toContSeq.c1 (1 / 2) (F.δ / 4 / 2) * Real.exp (112 * κp) * Bb

variable {ΩD : Set (Tor (ellT (TT).L (TT).mT))} [Fact (S.IsWide ΩD)] {O : StepObjs hG rM F hj hmw' hC ΩD Q U γ B κp c₁₂ C₁₉ a₃ a₅ αb C₁₇}
  {U' : Config N (SequenceAverages.N0 (WalkFamilies.walkSeq S n mw hmw' hC))}
  {v : Form1 N (SequenceAverages.N0 (WalkFamilies.walkSeq S n mw hmw' hC)) ×
    Form2 N (SequenceAverages.N0 (WalkFamilies.walkSeq S n mw hmw' hC)) ×
      Form0 N (SequenceAverages.N0 (WalkFamilies.walkSeq S n mw hmw' hC)) ×
        Form1 N (SequenceAverages.N0 (WalkFamilies.walkSeq S n mw hmw' hC))} {g : ℝ}
  {A : Form1 N (nn (hS S) S.mT S.k n)} {X Z : Finset (scaleGrid S n).Idx} {p : (scaleGrid S n).Idx → ℂ} {Bb : ℝ}

/-- **`lem:step-field`(ii) with `i = n` for the form `𝓗°(s)`**, at a quadruple whose configuration has values in `G`. -/
theorem rangedField_fieldBounds (h : FieldData O U' v g A X Z) (hnum : FieldNums O (Quad.move U' v) g A Bb)
    (hUG : ∀ μ x, (Quad.move U' v).U μ x ∈ G.carrier) (hp : ∀ c, ‖p c‖ < Real.exp κp) (hn1 : 1 ≤ n)
    {W : Set (Tor (ellT S.L S.mT))} (hW : ∀ x ∈ RetainedSmallField.fineSet S W, S.ef x ∈ S.Ω n) :
    FieldBounds S W n (Quad.move U' v).U F.β (FieldNums.η₀ hmw' hC F κp C₁₉ Bb)
      (rangedField O (Quad.move U' v) g A X Z p) := by
  have hadm := h.adm
  rw [← YSigma_gcells X Z] at hadm
  have hsc : ∀ x ∈ RetainedSmallField.fineSet S W, n ≤ ((TT).toDomSeq).sc x ∧ 1 ≤ ((TT).toDomSeq).sc x := fun x hx => by
    have h1 := le_sc_walk S n mw hmw' hC le_rfl (hW x hx)
    exact ⟨h1, hn1.trans h1⟩
  have hAd : ∀ γ' : List (Bond (SequenceAverages.N0 (TT))), ∀ Z : Mat,
      ‖Ad ((Quad.move U' v).U.hol γ') Z‖ ≤ 2 * ‖Z‖ := fun γ' Z => by
    rw [SmallPlaquettes.norm_Ad_unitary G (LatticeKappa.IsGField.hol_mem (U := (Quad.move U' v).U) (fun μ x => hUG μ x) γ')]
    linarith only [norm_nonneg Z]
  have hF := fieldBounds_uniform hG (O.pf _) hnum.C₁₉_nonneg (le_trans (by norm_num) hnum.L9)
    (div_pos hnum.δ_pos (by norm_num)) hnum.r1 (gT Z) h.gcells_subset U' (fun c => p (Function.invFun (gctr S n) c.1)) v h.lie h.skew hadm
    (fun c => hp _) _ (fun c => rowsProj_mem hG _ _) (h.small Z subset_rfl)
    (rowsQ_support S n mw hmw' hC hj hnum.RM hnum.RMT hG O.σ.cset O.σ.bset (fun c hc => (O.σ_c c).1 hc)
      (fun b hb => (O.σ_b b).1 hb) rM g _ A)
    hnum.Bb_nonneg (hnum.data X Z h.adm) hnum.c1 hnum.L9 hnum.β_nonneg hnum.N0 hsc fun γ' _ _ Z => hAd γ' Z
  exact ⟨hF.sup, hF.grad, hF.holder⟩

end CoreLean.WilsonLoop

end
