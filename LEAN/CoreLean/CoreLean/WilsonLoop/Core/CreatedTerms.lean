module

public import CoreLean.RemRowsData
public import CoreLean.StepActGridSum
public import CoreLean.StepActLAData
public import CoreLean.StepActMeanW
public import CoreLean.WilsonLoop.Core.EffectiveTerms
public import CoreLean.WilsonLoop.Core.ExponentParts
public import CoreLean.WilsonLoop.Core.PairInvariance
public import CoreLean.WilsonLoop.Core.PotentialContinuity
public import CoreLean.WilsonLoop.Core.RealForms

/-!
# The terms of the operation which a step creates

`prop:step-r-family` (Core, `BALABAN_CORE.tex`). The regular terms which a step creates from the potentials `𝐕` are the functions
`eq:polymer-logarithm` of the activities. With the potentials `𝐕_𝐑` of the terms of the operation added to `𝐕` these functions
change by the new terms of the operation, `𝐑^{(n+1)}(X') = 𝖤_𝐑(X') - 𝖤(X')`.

* `skewQ`: the projection of the coordinates of a quadruple onto the skew forms.
* `exists_analyticAt_rowsOf`: the rows of the field are holomorphic in the quadruple and the field.
* `createdPot`: the potentials `𝐕_𝐑(Y; q, A)` of the domains `Y` with `Y^{∼3} ⊂ X'`.
* `CreatedSetting`: the hypotheses, for a family `q(λ)` of quadruples.
* `CreatedSetting.isFurther`: these potentials satisfy the hypotheses of `prop:mean-integral`(iv).
* `createdTerm`: the new term; `CreatedSetting.norm_createdTerm_le` (`eq:step-r-bound`), `CreatedSetting.analyticOnNhd_createdTerm`,
  `CreatedSetting.createdTerm_eq_zero`.
-/

@[expose] public section

open scoped Classical Matrix.Norms.L2Operator
open Finset

noncomputable section

namespace CoreLean.WilsonLoop

open RetainedUnit Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge RetainedVariational MultiscaleAverages
  LatticePaths RelativeAverage WalkLocal PairConcrete WalkFamilies WalkBridge RetainedSmallField SequenceOperators

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-! ### Skew coordinates -/

section Skew

variable {T : SeqDom}

/-- **The projection of the coordinates of a quadruple onto those whose `2`-form is skew.** -/
def skewQ (hG : G.LieInput) (T : SeqDom) : QuadCoord hG (S := T) →L[ℂ] QuadCoord hG (S := T) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun w => (w.1, (fun μ ν x => (1 / 2 : ℂ) • (w.2.1 μ ν x - w.2.1 ν μ x)), w.2.2)
      map_add' := fun w w' => by
        refine Prod.ext rfl (Prod.ext (funext fun μ => funext fun ν => funext fun x => ?_) rfl)
        show (1 / 2 : ℂ) • (w.2.1 μ ν x + w'.2.1 μ ν x - (w.2.1 ν μ x + w'.2.1 ν μ x)) =
          (1 / 2 : ℂ) • (w.2.1 μ ν x - w.2.1 ν μ x) + (1 / 2 : ℂ) • (w'.2.1 μ ν x - w'.2.1 ν μ x)
        rw [← smul_add]; congr 1; abel
      map_smul' := fun c w => by
        refine Prod.ext rfl (Prod.ext (funext fun μ => funext fun ν => funext fun x => ?_) rfl)
        show (1 / 2 : ℂ) • (c • w.2.1 μ ν x - c • w.2.1 ν μ x) = c • ((1 / 2 : ℂ) • (w.2.1 μ ν x - w.2.1 ν μ x))
        exact (congrArg (fun z => (1 / 2 : ℂ) • z) (smul_sub c (w.2.1 μ ν x) (w.2.1 ν μ x)).symm).trans (smul_comm _ _ _) }

omit [NeZero N] in
theorem liftQ_skewQ (hG : G.LieInput) (w : QuadCoord hG (S := T)) (μ ν : Fin 4) (x : Site (SequenceAverages.N0 T)) :
    (liftQ hG (skewQ hG T w)).2.1 μ ν x = -(liftQ hG (skewQ hG T w)).2.1 ν μ x := by
  show (1 / 2 : ℂ) • ((w.2.1 μ ν x : Mat) - (w.2.1 ν μ x : Mat)) = -((1 / 2 : ℂ) • ((w.2.1 ν μ x : Mat) - (w.2.1 μ ν x : Mat)))
  rw [← smul_neg, neg_sub]

omit [NeZero N] in
theorem skewQ_of_skew (hG : G.LieInput) {w : QuadCoord hG (S := T)}
    (hw : ∀ μ ν x, (liftQ hG w).2.1 μ ν x = -(liftQ hG w).2.1 ν μ x) : skewQ hG T w = w := by
  refine Prod.ext rfl (Prod.ext (funext fun μ => funext fun ν => funext fun x => Subtype.ext ?_) rfl)
  have h1 : (w.2.1 μ ν x : Mat) = -(w.2.1 ν μ x : Mat) := hw μ ν x
  show (1 / 2 : ℂ) • ((w.2.1 μ ν x : Mat) - (w.2.1 ν μ x : Mat)) = (w.2.1 μ ν x : Mat)
  rw [h1, ← neg_add', ← two_smul ℂ, smul_neg, smul_smul]
  norm_num

omit [NeZero N] in
theorem lieCQuad_liftQ (hG : G.LieInput) (w : QuadCoord hG (S := T)) : LieCQuad G (liftQ hG w) :=
  ⟨fun μ x => (w.1 μ x).2, fun μ ν x => (w.2.1 μ ν x).2, fun x => (w.2.2.1 x).2, fun μ x => (w.2.2.2 μ x).2⟩

end Skew

/-! ### The rows of the field -/

/-- **The rows `𝔟(q; A)` of the set `Z(σ)` are holomorphic in the quadruple and the field**, at an admissible quadruple and a small
field. -/
theorem exists_analyticAt_rowsOf (G : GaugeGroup N) (hGc : IsClosed G.mats) (hN : 1 ≤ N) (h : ℕ) (h28 : 28 ≤ 2 * h + 1) (rM : ℝ)
    (hrM : 0 < rM) :
    ∃ c Cb : ℝ, 0 < c ∧ 0 ≤ Cb ∧ ∀ {hG : G.LieInput} {S : SeqDom} {n : ℕ} {F : WalkNums} {hj : n < S.k} {mw : ℕ}
      {hmw' : mw ≤ (oldSeq S n).mM} {hC : RetainedBaseCells (oldSeq S n) mw} {Q : PairSetting hG S}
      {U : Config N (SequenceAverages.N0 S)} {γ B κp c₁₂ C₁₉ a₃ a₅ αb C₁₇ : ℝ}
      {ΩD : Set (Tor (ellT S.L S.mT))} [Fact (S.IsWide ΩD)] (O : StepObjs hG rM F hj hmw' hC ΩD Q U γ B κp c₁₂ C₁₉ a₃ a₅ αb C₁₇), hS S = h →
      (∀ l, 4 * hS S + 4 ≤ nn (hS S) S.mT S.k l) → 2 * S.L ≤ (walkSeq S n mw hmw' hC).R →
      2 * (S.L : ℝ) ≤ (((walkSeq S n mw hmw' hC).R * S.L ^ mw : ℕ) : ℝ) → S.L ^ 3 ≤ S.L ^ mw → 8 ≤ S.R →
      (∀ q, QXT (hM := O.hM) (hR := O.hR) (N := N) G F.ccube F.cE F.RX γ F.β q 0 ⊆ QSmall G c 9 q) →
      ∀ (U₁ : Config N (SequenceAverages.N0 (walkSeq S n mw hmw' hC))) {g : ℝ} {w₀ : QuadCoord hG (S := walkSeq S n mw hmw' hC)}
        {A₀ : Form1 N (nn (hS S) S.mT S.k n)} {X Z : Finset (scaleGrid S n).Idx},
        FieldData O U₁ (liftQ hG w₀) g A₀ X Z → (1 + 2 * Lr (hS S) ^ 3 * Cb) * ‖(g : ℂ) • A₀‖ < a7 (hS S) rM →
          AnalyticAt ℂ (fun p : QuadCoord hG (S := walkSeq S n mw hmw' hC) × Form1 N (nn (hS S) S.mT S.k n) =>
            rowsOf (ZSigma O.hD S.mM n (centreYc S n mw hmw' hC (wcells S n mw hmw' hC X)) (wcells S n mw hmw' hC Z))
              (rowsQ S n mw hmw' hC hG O.σ.cset O.σ.bset rM g (Quad.move U₁ (liftQ hG p.1)) p.2)) (w₀, A₀) := by
  obtain ⟨c, Cb, hc, hCb, hR⟩ := rows_quad_data G hGc hN h h28 rM hrM
  refine ⟨c, Cb, hc, hCb, fun {hG S n F hj mw hmw' hC Q U γ B κp c₁₂ C₁₉ a₃ a₅ αb C₁₇ ΩD} _ O hSh hlev hR2 hRM hML hR8 h𝔔 U₁ {g w₀ A₀ X Z}
    hd hA => ?_⟩
  have hadm := hd.adm
  rw [← YSigma_gcells X Z] at hadm
  have h1 := (hR S hSh hj mw hmw' hC O.hD hlev hR2 hRM hML hR8 _ h𝔔 U₁ (liftQ hG w₀) hadm O.σ.cset O.σ.bset
    (fun c hc => (O.σ_c c).1 hc) hG g).2 (liftQ hG) A₀ hA
  have h2 : AnalyticAt ℂ (fun p : QuadCoord hG (S := walkSeq S n mw hmw' hC) × Form1 N (nn (hS S) S.mT S.k n) => (p.1 - w₀, p.2))
      (w₀, A₀) := (analyticAt_fst.sub analyticAt_const).prod analyticAt_snd
  refine (AnalyticAt.comp_of_eq h1 h2 (by simp only [sub_self])).congr (Filter.Eventually.of_forall fun p => ?_)
  show rowsOf _ (rowsQ S n mw hmw' hC hG O.σ.cset O.σ.bset rM g (Quad.move U₁ (liftQ hG w₀ + liftQ hG (p.1 - w₀))) p.2) = _
  rw [map_sub, add_sub_cancel]

/-! ### The potentials of the terms of the operation -/

section Created

variable {hG : G.LieInput} {S : SeqDom} {n : ℕ} {rM : ℝ} {F : WalkNums} {hj : n < S.k} {mw : ℕ}
  {hmw' : mw ≤ (oldSeq S n).mM} {hC : RetainedBaseCells (oldSeq S n) mw} {Q : PairSetting hG S}
  {U : Config N (SequenceAverages.N0 S)} {γ B κp c₁₂ C₁₉ a₃ a₅ αb C₁₇ : ℝ}

set_option hygiene false in
local notation "TT" => WalkFamilies.walkSeq S n mw hmw' hC
set_option hygiene false in
local notation "gT" => wcells S n mw hmw' hC

variable {Pr : Type*} {𝓛 : Set Pr} {w : Pr → QuadCoord hG (S := WalkFamilies.walkSeq S n mw hmw' hC)}
  {U₁ : Config N (SequenceAverages.N0 (WalkFamilies.walkSeq S n mw hmw' hC))} {g : ℝ} {T : Finset (FinerIdx hj.le)}
  {f : FinerIdx hj.le → Config N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S) → ℂ}

/-- A function of the pairs on a set, along the moved pairs, reads the form on this set. -/
theorem ReadsOn.formReads_pairFn {X : Set (Tor (ellT S.L S.mT))} {f : Config N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S) → ℂ}
    (hf : ReadsOn X f) (hG : G.LieInput) (q : Config N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S)) :
    FormReads X (pairFn hG q f) := fun H H' hH =>
  hf.pairMove (fun _ _ _ => rfl) (fun _ _ _ => rfl) fun μ x hx => by rw [projF_apply, projF_apply, hH μ x hx.1]

theorem layerPot_congr_quad {ΩD : Set (Tor (ellT S.L S.mT))} [Fact (S.IsWide ΩD)] {O : StepObjs hG rM F hj hmw' hC ΩD Q U γ B κp c₁₂ C₁₉ a₃ a₅ αb C₁₇} {q q' : Quad (TT) N} (e : q = q')
    {A : Form1 N (nn (hS S) S.mT S.k n)} {Φ Φ' : FinerIdx hj.le → Form1 N (SequenceAverages.N0 S) → ℂ} (e' : Φ = Φ')
    (hT : ∀ i ∈ T, Cubes.IsConn i.2 ∧ FormReads i.dom (Φ i)) (hT' : ∀ i ∈ T, Cubes.IsConn i.2 ∧ FormReads i.dom (Φ' i))
    {Y : Finset (scaleGrid S n).Idx} : layerPot O q g A T Φ hT Y = layerPot O q' g A T Φ' hT' Y := by
  subst e; subst e'; rfl

/-- **The potentials `𝐕_𝐑(Y; q, A)`** of the domains `Y` with `Y^{∼3} ⊂ X'`, for the quadruples `q(λ)`, and zero for the others. -/
def createdPot {ΩD : Set (Tor (ellT S.L S.mT))} [Fact (S.IsWide ΩD)] (O : StepObjs hG rM F hj hmw' hC ΩD Q U γ B κp c₁₂ C₁₉ a₃ a₅ αb C₁₇)
    (U₁ : Config N (SequenceAverages.N0 (TT))) (w : Pr → QuadCoord hG (S := TT)) (g : ℝ) (T : Finset (FinerIdx hj.le))
    (f : FinerIdx hj.le → Config N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S) → ℂ)
    (hT : ∀ i ∈ T, Cubes.IsConn i.2 ∧ ReadsOn i.dom (f i)) (X' : Finset (scaleGrid S (n + 1)).Idx)
    (Y : Finset (scaleGrid S n).Idx) (l : Pr) (A : Form1 N (nn (hS S) S.mT S.k n)) : ℂ :=
  if coarseSet S hj Y ⊆ X' then layerPot O (WalkFamilies.pt hG U₁ (w l)) g A T (fun i => pairFn hG (quadPair (WalkFamilies.pt hG U₁ (w l))) (f i))
    (fun i hi => ⟨(hT i hi).1, (hT i hi).2.formReads_pairFn hG _⟩) Y else 0

/-- **The hypotheses of `prop:step-r-family` on the terms of the operation**: at every quadruple `q(λ)`, for all the domains `Y` with
`Y^{∼3} ⊂ X'` and all the real fields on the bonds of `𝖲` in `Y` with `‖A(b)‖ < t`, the hypotheses of `prop:r-potentials-pairs` hold with
the same numbers; the rows and the terms are holomorphic in the quadruple. -/
structure CreatedSetting {ΩD : Set (Tor (ellT S.L S.mT))} [Fact (S.IsWide ΩD)] (O : StepObjs hG rM F hj hmw' hC ΩD Q U γ B κp c₁₂ C₁₉ a₃ a₅ αb C₁₇)
    (U₁ : Config N (SequenceAverages.N0 (TT))) (w : Pr → QuadCoord hG (S := TT)) (g : ℝ) (T : Finset (FinerIdx hj.le))
    (f : FinerIdx hj.le → Config N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S) → ℂ)
    (𝔇 : FinerIdx hj.le → Set (Config N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S)))
    (V : Pr → Config N (SequenceAverages.N0 S)) (A' : Pr → Form1 N (SequenceAverages.N0 S)) (α : ℝ)
    (P : Pr → FinerIdx hj.le → BaseForms N S) (m : MoveNums) (κ Bb η cζ : ℝ) (ϱ : Fin (n + 1) → ℝ)
    (X' : Finset (scaleGrid S (n + 1)).Idx) (Sb : Set (Bd S n)) (𝓛 : Set Pr) (t : ℝ) : Prop where
  setting : ∀ l ∈ 𝓛, ∀ Y, Cubes.IsConn Y → coarseSet S hj Y ⊆ X' → ∀ A ∈ SmallFd G (S₀ S n Sb Y) t,
    PairPotSetting O U₁ (liftQ hG (w l)) g A (V l) (A' l) α T (P l) 𝔇 f m κ Bb η cζ ϱ Y
  skew : ∀ l ∈ 𝓛, ∀ μ ν x, (liftQ hG (w l)).2.1 μ ν x = -(liftQ hG (w l)).2.1 ν μ x
  rows : ∀ l ∈ 𝓛, ∀ Y, Cubes.IsConn Y → coarseSet S hj Y ⊆ X' → ∀ A ∈ SmallFd G (S₀ S n Sb Y) t, ∀ i ∈ T, i.hat ⊆ Y →
    AnalyticAt ℂ (fun p : QuadCoord hG (S := TT) × Form1 N (nn (hS S) S.mT S.k n) =>
      rowsOf (ZSigma O.hD S.mM n (centreYc S n mw hmw' hC (gT i.hat)) (gT (Y \ i.hat)))
        (rowsQ S n mw hmw' hC hG O.σ.cset O.σ.bset rM g (Quad.move U₁ (liftQ hG p.1)) p.2)) (w l, A)
  terms : ∀ l ∈ 𝓛, ∀ i ∈ T, ∀ H : Form1 N (SequenceAverages.N0 S), (∀ ν x, H ν x ∈ G.lieC) → ∀ h < m.ts,
    FieldBounds S i.dom n (V l) F.β h H → AnalyticAt ℂ (fun p : QuadCoord hG (S := TT) × Form1 N (SequenceAverages.N0 S) =>
      pairFn hG (quadPair (WalkFamilies.pt hG U₁ p.1)) (f i) p.2) (w l, H)

/-- The number of `eq:r-potentials`. -/
def createdConst (S : SeqDom) (m : MoveNums) (η cζ σϱ : ℝ) : ℝ :=
  2 ^ 39 * PolymerGrid.D7 * (1 + 3 * cζ) * (1 + finerConst m.Λ (finerLam S) m.T ((S.L : ℝ) ^ S.mM / 2)) * (η / m.ts) * σϱ

namespace CreatedSetting

variable {ΩD : Set (Tor (ellT S.L S.mT))} [Fact (S.IsWide ΩD)] {O : StepObjs hG rM F hj hmw' hC ΩD Q U γ B κp c₁₂ C₁₉ a₃ a₅ αb C₁₇}
  {𝔇 : FinerIdx hj.le → Set (Config N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S))}
  {V : Pr → Config N (SequenceAverages.N0 S)} {A' : Pr → Form1 N (SequenceAverages.N0 S)} {α : ℝ}
  {P : Pr → FinerIdx hj.le → BaseForms N S} {m : MoveNums} {κ Bb η cζ : ℝ} {ϱ : Fin (n + 1) → ℝ}
  {X' : Finset (scaleGrid S (n + 1)).Idx} {Sb : Set (Bd S n)} {t : ℝ}
  (h : CreatedSetting O U₁ w g T f 𝔇 V A' α P m κ Bb η cζ ϱ X' Sb 𝓛 t)
include h

/-- The potentials are continuous functions of the field. -/
theorem continuousOn (hκp : 0 < κp) (hT : ∀ i ∈ T, Cubes.IsConn i.2 ∧ ReadsOn i.dom (f i)) {l : Pr} (hl : l ∈ 𝓛)
    {Y : Finset (scaleGrid S n).Idx} (hY : Cubes.IsConn Y) (hYX : coarseSet S hj Y ⊆ X') :
    ContinuousOn (fun A => layerPot O (WalkFamilies.pt hG U₁ (w l)) g A T (fun i => pairFn hG (quadPair (WalkFamilies.pt hG U₁ (w l))) (f i))
      (fun i hi => ⟨(hT i hi).1, (hT i hi).2.formReads_pairFn hG _⟩) Y) (SmallFd G (S₀ S n Sb Y) t) := by
  refine continuousOn_iff_continuous_domRestrict.2 ?_
  exact continuous_constituentPot_data (a := fun y : SmallFd G (S₀ S n Sb Y) t => y.1) hκp
    (fun y c _ hX => ContinuousAt.comp (x := y) (f := fun y : SmallFd G (S₀ S n Sb Y) t => (w l, y.1))
      (h.rows l hl Y hY hYX y.1 y.2 c.1.1 c.1.2 hX).continuousAt (continuousAt_const.prodMk continuous_subtype_val.continuousAt))
    (fun y c _ hX => (h.setting l hl Y hY hYX y.1 y.2).data c.1.1 c.1.2 hX)
    fun y c _ hX p hp => analyticAt_cauchyConstituent _ fun s hs => (h.setting l hl Y hY hYX y.1 y.2).layerSetting.analyticAt c.1.2 hX hp hs

/-- The potentials are holomorphic in the parameter of the quadruples. -/
theorem analyticAt [NormedAddCommGroup Pr] [NormedSpace ℂ Pr] (h𝓛 : IsOpen 𝓛) (hw : AnalyticOnNhd ℂ w 𝓛) (hκp : 0 < κp)
    (hT : ∀ i ∈ T, Cubes.IsConn i.2 ∧ ReadsOn i.dom (f i)) {l : Pr} (hl : l ∈ 𝓛)
    {Y : Finset (scaleGrid S n).Idx} (hY : Cubes.IsConn Y) (hYX : coarseSet S hj Y ⊆ X')
    {A : Form1 N (nn (hS S) S.mT S.k n)} (hA : A ∈ SmallFd G (S₀ S n Sb Y) t) :
    AnalyticAt ℂ (fun l => layerPot O (WalkFamilies.pt hG U₁ (w l)) g A T (fun i => pairFn hG (quadPair (WalkFamilies.pt hG U₁ (w l))) (f i))
      (fun i hi => ⟨(hT i hi).1, (hT i hi).2.formReads_pairFn hG _⟩) Y) l := by
  obtain ⟨φ, hφ⟩ : ∃ φ, φ = (liftQ hG (S := TT)).comp (skewQ hG (TT)) := ⟨_, rfl⟩
  have hφz : ∀ z, (0 : Form1 N (SequenceAverages.N0 (TT)) × Form2 N (SequenceAverages.N0 (TT)) ×
      Form0 N (SequenceAverages.N0 (TT)) × Form1 N (SequenceAverages.N0 (TT))) + φ z = liftQ hG (skewQ hG (TT) z) := fun z => by
    rw [zero_add, hφ]; rfl
  have hsk : ∀ l ∈ 𝓛, skewQ hG (TT) (w l) = w l := fun l hl => skewQ_of_skew hG (h.skew l hl)
  have hpre : AnalyticAt ℂ (skewQ hG (TT)) (w l) := ContinuousLinearMap.analyticAt _ _
  have h1 := analyticAt_layerPot (O := O) (U₁ := U₁) (g := g) (T := T) (Y := Y) (E := QuadCoord hG (S := TT)) (φ := φ) (v₁ := 0)
    (w₀ := w l) (Aw := fun _ => A) (Φw := fun z i => pairFn hG (quadPair (WalkFamilies.pt hG U₁ (skewQ hG (TT) z))) (f i))
    (by
      have h2 := (h.setting l hl Y hY hYX A hA).layerSetting
      rw [hφz, hsk l hl]; exact h2) hκp
    (fun z i hi => ⟨(hT i hi).1, (hT i hi).2.formReads_pairFn hG _⟩) (fun z => by rw [hφz]; exact lieCQuad_liftQ hG _)
    (fun z => by rw [hφz]; exact liftQ_skewQ hG z)
    (fun i hi hX => by
      refine (AnalyticAt.comp_of_eq (f := fun z => (skewQ hG (TT) z, A)) (h.rows l hl Y hY hYX A hA i hi hX)
        (hpre.prod analyticAt_const) (by rw [hsk l hl])).congr (Filter.Eventually.of_forall fun z => ?_)
      show rowsOf _ (rowsQ S n mw hmw' hC hG O.σ.cset O.σ.bset rM g (Quad.move U₁ (liftQ hG (skewQ hG (TT) z))) A) = _
      exact congrArg (fun v => rowsOf _ (rowsQ S n mw hmw' hC hG O.σ.cset O.σ.bset rM g (Quad.move U₁ v) A)) (hφz z).symm)
    (fun i hi _ H hH s hs hb => AnalyticAt.comp_of_eq
      (f := fun x : QuadCoord hG (S := TT) × Form1 N (SequenceAverages.N0 S) => (skewQ hG (TT) x.1, x.2)) (h.terms l hl i hi H hH s hs hb)
        ((AnalyticAt.comp_of_eq hpre analyticAt_fst rfl).prod analyticAt_snd) (by rw [hsk l hl]))
  refine (AnalyticAt.comp_of_eq h1 (hw l hl) rfl).congr ?_
  filter_upwards [h𝓛.mem_nhds hl] with l' hl'
  exact layerPot_congr_quad (congrArg (Quad.move U₁) ((hφz (w l')).trans (congrArg (liftQ hG) (hsk l' hl'))))
    (congrArg (fun z i => pairFn hG (quadPair (WalkFamilies.pt hG U₁ z)) (f i)) (hsk l' hl'))
    (fun i hi => ⟨(hT i hi).1, (hT i hi).2.formReads_pairFn hG _⟩) (fun i hi => ⟨(hT i hi).1, (hT i hi).2.formReads_pairFn hG _⟩)

/-- **The potentials `𝐕_𝐑` satisfy the hypotheses of `prop:mean-integral`(iv)** with the constant `ε_W = C/E₀`. -/
theorem isFurther [NormedAddCommGroup Pr] [NormedSpace ℂ Pr] (h𝓛 : IsOpen 𝓛) (hw : AnalyticOnNhd ℂ w 𝓛)
    (hT : ∀ i ∈ T, Cubes.IsConn i.2 ∧ ReadsOn i.dom (f i)) (hκ : 5 * (kappaC + 6) ≤ κ) (hκp : 2 ^ 10 * κ ≤ κp) (hη : 2 * η ≤ m.ts)
    {E₀ εW : ℝ} (hE₀ : 0 ≤ E₀) (hεW : 0 ≤ εW) (hεE : createdConst S m η cζ (∑ j ∈ T.image Sigma.fst, ϱ j) ≤ E₀ * εW)
    (Λ : Finset (scaleGrid S (n + 1)).Idx) :
    IsFurther G Λ Sb 𝓛 κ E₀ εW t (createdPot O U₁ w g T f hT X') := by
  have hkc : 0 ≤ kappaC := kappaC_pos.le
  have hκ1 : 0 < κp := by linarith only [hκ, hκp, hkc]
  refine ⟨fun Y hY l hl => ?_, fun Y hY A hA l hl => ?_, fun Y hY l hl A hA => ?_⟩
  · unfold createdPot
    split_ifs with hX
    · have : OpensMeasurableSpace (Fd N S n) := opensMeasurable_fd
      rw [← Set.piecewise_eq_indicator]
      exact (h.continuousOn hκ1 hT hl hY.1 hX).measurable_piecewise continuousOn_const (measurableSet_smallFd hG _ _)
    · rw [show (fun _ : Form1 N (nn (hS S) S.mT S.k n) => (0 : ℂ)) = 0 from rfl, Set.indicator_zero']; exact measurable_zero
  · unfold createdPot
    split_ifs with hX
    · exact h.analyticAt h𝓛 hw hκ1 hT hl hY.1 hX hA
    · exact analyticAt_const
  · unfold createdPot
    split_ifs with hX
    · have h1 := (h.setting l hl Y hY.1 hX A hA).norm_pairPot_le_rate hY.1 hκ hκp hη
      rw [linearSize_gset hj.le] at h1
      refine h1.trans ((mul_le_mul_of_nonneg_right hεE (Real.exp_pos _).le).trans (le_of_eq ?_))
      rw [neg_mul, neg_mul]
    · rw [norm_zero]; exact mul_nonneg (mul_nonneg hE₀ hεW) (Real.exp_pos _).le

end CreatedSetting

/-! ### The new terms -/

variable [NormedAddCommGroup Pr] [NormedSpace ℂ Pr] {Fa : ActNums} {γa CD : ℝ}
  {ΩD : Set (Tor (ellT S.L S.mT))} [Fact (S.IsWide ΩD)] (𝒮 : ActStep hG rM Fa hj hmw' hC ΩD γa CD)
  {Λ : Finset (scaleGrid S (n + 1)).Idx} {Sb : Set (Bd S n)} {Gm : Type*} {κ E₀ εV εV' t : ℝ}

/-- **The new term `𝐑^{(n+1)}(X', q(λ))`** (`eq:step-r-family`): the difference of the functions `𝖤(X')` for two systems of data, those
with the potentials `𝐕 + 𝐕_𝐑` and those with the potentials `𝐕`, with the mean `0`. -/
def createdTerm {ε₁ ε₂ t₁ : ℝ} (dR : FluctData G S n Λ Sb 𝓛 ℂ Gm κ E₀ ε₁ t₁) (d : FluctData G S n Λ Sb 𝓛 ℂ Gm κ E₀ ε₂ t₁)
    (U₁ : Config N (SequenceAverages.N0 (TT))) (w : Pr → QuadCoord hG (S := TT)) (X' : Finset (scaleGrid S (n + 1)).Idx) (l : Pr) : ℂ :=
  𝒮.Em dR (fun _ => 0) (WalkFamilies.pt hG U₁ (w l)) l X' - 𝒮.Em d (fun _ => 0) (WalkFamilies.pt hG U₁ (w l)) l X'

omit [NeZero N] in
/-- The mean `0`. -/
theorem isMean_zero (hG : G.LieInput) (𝓛 : Set Pr) (ht : 0 ≤ t) :
    IsMean (N := N) (S := S) (n := n) G 𝓛 t 0 (fun _ => 0) (fun _ => 0) (fun _ => 0) where
  eq _ _ := by rw [smul_zero, add_zero]
  m_lie _ _ _ _ := GaugeGroup.zero_mem_lie G
  ν_lie _ _ _ _ := GaugeGroup.zero_mem_lie G
  m_le _ _ _ _ := by rw [Pi.zero_apply, Pi.zero_apply, norm_zero]; linarith only [ht]
  ν_le _ _ _ _ := by rw [Pi.zero_apply, Pi.zero_apply, norm_zero]
  holo _ _ := analyticOnNhd_const

omit [NeZero N] in
/-- The constant of the shifted data may be enlarged. -/
theorem shiftBd_mono {d : FluctData G S n Λ Sb 𝓛 ℂ Gm κ E₀ εV (5 / 3 * t)} {μ : Fd N S n} {ε₁ ε₂ : ℝ}
    (hE₀ : 0 ≤ E₀) (h : d.ShiftBd μ ε₁) (hε : ε₁ ≤ ε₂) : d.ShiftBd μ ε₂ := fun Y hY l hl A hA => by
  obtain ⟨Qf, V'', e, hQ, hV⟩ := h Y hY l hl A hA
  exact ⟨Qf, V'', e, fun b b' => (hQ b b').trans (mul_le_mul_of_nonneg_right hε (Real.exp_pos _).le),
    hV.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hε hE₀) (Real.exp_pos _).le)⟩

theorem thM_zero (F : ActNums) (N : ℕ) (Cr M : ℝ) : thM F N Cr M 0 = 0 := by unfold thM; ring

variable {O : StepObjs hG rM F hj hmw' hC ΩD Q U γ B κp c₁₂ C₁₉ a₃ a₅ αb C₁₇}
  {𝔇 : FinerIdx hj.le → Set (Config N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S))}
  {V : Pr → Config N (SequenceAverages.N0 S)} {A' : Pr → Form1 N (SequenceAverages.N0 S)} {α : ℝ}
  {P : Pr → FinerIdx hj.le → BaseForms N S} {m : MoveNums} {Bb η cζ : ℝ} {ϱ : Fin (n + 1) → ℝ}
  {X' : Finset (scaleGrid S (n + 1)).Idx}

/-- **`prop:step-r-family`**: the bound `eq:step-r-bound` and the holomorphy of the new term. The data `d` have the potentials `𝐕`,
whose shifted data have the constant `½ε'_V`; the number `ε_W` is at least `C_𝐑/E₀` and at most `½ε'_V`. With `κ_r = κ + κ₂` the
decay has the rate `κ`, and with `κ_r = (5/4)κ` the larger rate of `prop:mean-integral`(v). -/
theorem CreatedSetting.norm_createdTerm_le [FiniteDimensional ℂ Pr] {cA CA Cr : ℝ}
    (hc : ActConst Fa N (Module.finrank ℝ (HS hG)) cA CA Cr) (hCr : 0 ≤ Cr) (hU : ∀ μ x, U₁ μ x ∈ G.carrier) (hSb : Sb ⊆ bStarO S n)
    (h𝓛 : IsOpen 𝓛) (hw : AnalyticOnNhd ℂ w 𝓛) (d : FluctData G S n Λ Sb 𝓛 ℂ Gm κ E₀ εV (5 / 3 * t)) (hχ : CutOne d)
    (hcond : ActCond Fa S cA CA κ εV' (4 / 3 * t))
    (hsh : ∀ μ : Fd N S n, (∀ κ y, μ κ y ∈ G.lie) → (∀ κ y, ‖μ κ y‖ ≤ 1 / 3 * t) → d.ShiftBd μ (1 / 2 * εV'))
    {κr : ℝ} (hκr : PolymerGrid.kappa2 ≤ κr) (hκr' : κr ≤ 5 / 4 * κ)
    (hε : 2 ^ 11 * epsHm cA E₀ εV' κ S.L ((S.L : ℝ) ^ S.mM) t 0 ≤ PolymerGrid.c7 * Real.exp (-3 * κr))
    (hadm : ∀ l ∈ 𝓛, 𝒮.AdmT X' CA U₁ (w l))
    (h : CreatedSetting O U₁ w g T f 𝔇 V A' α P m κ Bb η cζ ϱ X' Sb 𝓛 (5 / 3 * t))
    (hT : ∀ i ∈ T, Cubes.IsConn i.2 ∧ ReadsOn i.dom (f i)) (hκ : 5 * (kappaC + 6) ≤ κ) (hκp : 2 ^ 10 * κ ≤ κp) (hη : 2 * η ≤ m.ts)
    {εW : ℝ} (hE₀ : 0 ≤ E₀) (hεW : 0 < εW) (hεWV : εW ≤ 1 / 2 * εV')
    (hεE : createdConst S m η cζ (∑ j ∈ T.image Sigma.fst, ϱ j) ≤ E₀ * εW) :
    (∀ l ∈ 𝓛, ‖createdTerm 𝒮 (d.addW hsh (h.isFurther h𝓛 hw hT hκ hκp hη hE₀ hεW.le hεE Λ) hE₀ hεW hεWV hcond.εV0) d U₁ w X' l‖ ≤
      2 ^ 13 * PolymerGrid.C7 * epsHm cA E₀ εV' κ S.L ((S.L : ℝ) ^ S.mM) t 0 * (εW / εV') *
        Real.exp (-((κr - PolymerGrid.kappa2) * (scaleGrid S (n + 1)).d X' ∅))) ∧
      AnalyticOnNhd ℂ (createdTerm 𝒮 (d.addW hsh (h.isFurther h𝓛 hw hT hκ hκp hη hE₀ hεW.le hεE Λ) hE₀ hεW hεWV hcond.εV0) d
        U₁ w X') 𝓛 := by
  have ht := t_pos hcond
  have hm := isMean_zero (N := N) (S := S) (n := n) (G := G) hG 𝓛 ht.le
  have hθ : thM Fa N Cr ((S.L : ℝ) ^ S.mM) 0 ≤ 1 := by rw [thM_zero]; exact zero_le_one
  have hε' : 2 ^ 11 * epsHm cA E₀ εV' κ S.L ((S.L : ℝ) ^ S.mM) t (thM Fa N Cr ((S.L : ℝ) ^ S.mM) 0) ≤
      PolymerGrid.c7 * Real.exp (-3 * κr) := by rw [thM_zero]; exact hε
  have hW := h.isFurther h𝓛 hw hT hκ hκp hη hE₀ hεW.le hεE Λ
  refine ⟨fun l hl => ?_, ?_⟩
  · have h1 := Em_diff 𝒮 hc hU hSb h𝓛 hw d hχ hcond hsh hm hCr hθ hκr hκr' hε' hW hE₀ hεW hεWV hadm hl
    rw [thM_zero] at h1
    exact h1
  · have hεV' := hcond.εV0
    have h1 := (Em_holo 𝒮 hc hU hSb h𝓛 hw d hχ hcond (fun μ h1 h2 => shiftBd_mono hE₀ (hsh μ h1 h2) (by linarith only [hεV'])) hm hCr hθ hκr hκr' hε' hadm).1
    have h2 := (Em_holo 𝒮 hc hU hSb h𝓛 hw (d.addW hsh hW hE₀ hεW hεWV hεV') hχ hcond (addW_shift d hsh hW hE₀ hεW hεWV hG ht hεV')
      hm hCr hθ hκr hκr' hε' hadm).1
    exact h2.sub h1

/-- **The new term vanishes** unless `X'` contains the set `X̂^{∼3}` of a term. -/
theorem createdTerm_eq_zero [FiniteDimensional ℂ Pr] (d : FluctData G S n Λ Sb 𝓛 ℂ Gm κ E₀ εV (5 / 3 * t))
    (hsh : ∀ μ : Fd N S n, (∀ κ y, μ κ y ∈ G.lie) → (∀ κ y, ‖μ κ y‖ ≤ 1 / 3 * t) → d.ShiftBd μ (1 / 2 * εV'))
    (hT : ∀ i ∈ T, Cubes.IsConn i.2 ∧ ReadsOn i.dom (f i)) {εW : ℝ} (hE₀ : 0 ≤ E₀) (hεW : 0 < εW) (hεWV : εW ≤ 1 / 2 * εV')
    (hεV' : 0 < εV') (hW : IsFurther G Λ Sb 𝓛 κ E₀ εW (5 / 3 * t) (createdPot O U₁ w g T f hT X'))
    (hX : ∀ i ∈ T, ¬ coarseSet S hj i.hat ⊆ X') (l : Pr) :
    createdTerm 𝒮 (d.addW hsh hW hE₀ hεW hεWV hεV') d U₁ w X' l = 0 := by
  have h0 : ∀ Y A, createdPot O U₁ w g T f hT X' Y l A = 0 := fun Y A => by
    unfold createdPot
    split_ifs with h
    · exact constituentPot_eq_zero _ fun c _ hc => hX c.1.1 c.1.2 ((coarseSet_mono hc).trans h)
    · rfl
  obtain ⟨e1, e2, e3, e4⟩ := addW_fields d hsh hW hE₀ hεW hεWV hεV'
  unfold createdTerm
  generalize d.addW hsh hW hE₀ hεW hεWV hεV' = dR at e1 e2 e3 e4 ⊢
  exact sub_eq_zero.2 (Em_congr_data 𝒮 dR d e1 e2 (fun Y A => by rw [e3, h0, mul_zero, add_zero]) (fun g A => e4 g l A) rfl _ X')

end Created

end CoreLean.WilsonLoop

end
