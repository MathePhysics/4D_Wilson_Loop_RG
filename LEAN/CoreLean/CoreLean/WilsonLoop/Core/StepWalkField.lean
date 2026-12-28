module

public import CoreLean.WilsonLoop.Core.InnerExponent
public import CoreLean.WilsonLoop.Core.RangedFieldOne
public import CoreLean.WilsonLoop.Core.RangedFieldBounds
public import CoreLean.LABgDefs
public import CoreLean.LAStepSizes
public import CoreLean.RemSmallRows
public import CoreLean.StepFieldsExist

@[expose] public section

/-!
# The field of the fluctuation at the background of a step

The potentials of the rest of the exponent (`prop:r-potentials`, `cor:layer-r-potentials`, `prop:weighted-potentials`, `prop:boundary-potentials`) are
functions of the form `𝓗°(s)` of `lem:step-field`, under the hypotheses `FieldData` and `FieldNums` on the rows `𝔟(A)`. Here these hypotheses are
proved at the background of a step (Core, `BALABAN_CORE.tex`, the proofs of `prop:localised-action`(i) and of `prop:inner-exponent`).

* `StepObjs.fieldData_background`, `StepObjs.fieldNums_background`: the hypotheses, for rows below the constant `c₁₂`.
* `StepWalkField`: the facts on the form at the parameters one: it is `𝓗(A)` for every centre, with values in `𝔤`, and every minimal configuration
  `U_n(A)` on the support is a gauge transform of `e^{ia₀𝓗(A)}U` there.
* `exists_stepWalkField`: they hold for the real fields with `g‖A‖ < ε^f`, `ε^f` below a number which depends on the bound `B_𝔟` of the rows.
-/

open Set
open scoped Classical Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open RetainedUnit Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge RetainedVariational MultiscaleAverages
  LatticePaths RelativeAverage AxialReference WalkLocal BlockFormDirichlet PairConcrete RemainderLocal BlockPaths
  AverageHolo ParamExp WalkFamilies WalkBridge RetainedSmallField

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

variable {hG : G.LieInput}

section Background

variable {S : SeqDom} {n : ℕ} {rM : ℝ} {F : WalkNums} {hj : n < S.k} {mw : ℕ}
  {hmw' : mw ≤ (oldSeq S n).mM} {hC : RetainedBaseCells (oldSeq S n) mw} {Q : PairSetting hG S}
  {U : Config N (SequenceAverages.N0 S)} {γ B κp c₁₂ C₁₉ a₃ a₅ αb C₁₇ : ℝ}

set_option hygiene false in
local notation "TT" => WalkFamilies.walkSeq S n mw hmw' hC

/-- The rows at the background are those of the field `B'(gA)` of the coordinate setting. -/
theorem StepObjs.rowsQ_background {ΩD : Set (Tor (ellT (TT).L (TT).mT))} [Fact (S.IsWide ΩD)]
    (O : StepObjs hG rM F hj hmw' hC ΩD Q U γ B κp c₁₂ C₁₉ a₃ a₅ αb C₁₇) (g : ℝ) (A : Form1 N (nn (hS S) S.mT S.k n)) :
    rowsQ S n mw hmw' hC hG O.σ.cset O.σ.bset rM g (Quad.move U (bgV hG (TT) U)) A =
      rowsAll (S := TT) (rowsProj (ι := retainedLayerBonds (oldSeq S n) Set.univ) hG
        (constraintRowL S n (Bprime O.σ ((g : ℂ) • A)))) := by
  have hV : Vq (hS S) S.mT S.k (Quad.move U (bgV hG (TT) U)).U n = O.σ.Vref :=
    (congrArg (fun W : Config N (SequenceAverages.N0 S) => Vq (hS S) S.mT S.k W n) O.bg.conf).trans O.σ_ref.symm
  exact congrArg (fun W => rowsAll (S := TT) (rowsProj (ι := retainedLayerBonds (oldSeq S n) Set.univ) hG
    (constraintRowL S n (BprimeW O.σ.cset O.σ.bset rM W ((g : ℂ) • A))))) hV

/-- **The hypotheses on the quadruple and on `A`** at the background: the background is admissible everywhere. -/
theorem StepObjs.fieldData_background {ΩD : Set (Tor (ellT (TT).L (TT).mT))} [Fact (S.IsWide ΩD)]
    (O : StepObjs hG rM F hj hmw' hC ΩD Q U γ B κp c₁₂ C₁₉ a₃ a₅ αb C₁₇) {g : ℝ} {A : Form1 N (nn (hS S) S.mT S.k n)} (hA : O.RowsLe g A)
    {X Z : Finset (scaleGrid S n).Idx} (hZX : Disjoint Z X) : FieldData O U (bgV hG (TT) U) g A X Z where
  lie := O.bg.lie
  skew := O.bg.skew
  adm := O.bg.adm.mono (subset_univ _)
  small := fun _ _ => hA _
  disj := hZX

/-- **The numbers of the bound of the field** at the background, with the norm of the rows for `B_𝔟`. -/
theorem StepObjs.fieldNums_background {ΩD : Set (Tor (ellT (TT).L (TT).mT))} [Fact (S.IsWide ΩD)]
    (O : StepObjs hG rM F hj hmw' hC ΩD Q U γ B κp c₁₂ C₁₉ a₃ a₅ αb C₁₇) {g : ℝ} {A : Form1 N (nn (hS S) S.mT S.k n)} {m₁ R₁ : ℕ} {CS δ₀ Bb : ℝ}
    (hsz : StepSizes S n mw hmw' hC (F.δ / 4) m₁ R₁ CS δ₀) (hC₁₉ : 0 ≤ C₁₉) (hβ : 0 ≤ F.β) (hL : 9 ≤ S.L)
    (hBb : retainedLinearisingLayerNorm (S := oldSeq S n) Set.univ (fun _ => 1)
      (rowsProj (ι := retainedLayerBonds (oldSeq S n) Set.univ) hG (constraintRowL S n (Bprime O.σ ((g : ℂ) • A)))) ≤ Bb) :
    FieldNums O (Quad.move U (bgV hG (TT) U)) g A Bb where
  C₁₉_nonneg := hC₁₉
  R27 := hsz.R27T
  δ_pos := F.δ_pos
  β_nonneg := hβ
  r1 := hsz.r12
  c1 := hsz.c1nn
  L9 := hL
  N0 := by have := hsz.N4; omega
  RM := hsz.RM2
  RMT := hsz.RMT
  Bb_nonneg := (retainedLinearisingLayerNorm_nonneg _ _ (fun _ => zero_le_one) _).trans hBb
  data := fun X Z _ c => by
    rw [StepObjs.rowsQ_background O]
    exact (WalkFamilies.layerNorm_ge _ _ c).trans ((WalkFamilies.tripleLayerNorm_rowsOf_le _ _).trans hBb)

end Background

section Setting

variable {R₀ : SeqDom} {P₀ : DerivedConstants hG R₀.L} {ν : SettingNumbers} {κ mm aV0 aV1 B₃ εBF cloc : ℝ} {k n mM : ℕ}
  {𝒢 : StepGeometry hG R₀ P₀ ν κ mm aV0 aV1 B₃ εBF cloc k n mM} {rM : ℝ} {F : WalkNums} {hj : n < 𝒢.S.k} {mw : ℕ}
  {hmw' : mw ≤ (oldSeq 𝒢.S n).mM} {hC : RetainedBaseCells (oldSeq 𝒢.S n) mw} {γ B κp c₁₂ C₁₉ a₃ a₅ αb C₁₇ : ℝ}

set_option hygiene false in
local notation "TT" => WalkFamilies.walkSeq 𝒢.S n mw hmw' hC

/-- **The field of the fluctuation at the background of a setting** (see the module documentation), for the fields of the set `𝒜`: the rows are at most
`B_𝔟`, and `𝓗(A)` is the form at the parameters one. -/
structure StepWalkField (O : StepObjs hG rM F hj hmw' hC 𝒢.ΩD 𝒢.Q 𝒢.D.U γ B κp c₁₂ C₁₉ a₃ a₅ αb C₁₇) (g : ℝ) (𝒜 : Set 𝒢.Fld) (Bb ε : ℝ)
    (ℋ : 𝒢.Fld → Form1 N (SequenceAverages.N0 𝒢.S)) : Prop where
  rows : ∀ A ∈ 𝒜, O.RowsLe g A
  rows_le : ∀ A ∈ 𝒜, retainedLinearisingLayerNorm (S := oldSeq 𝒢.S n) Set.univ (fun _ => 1)
    (rowsProj (ι := retainedLayerBonds (oldSeq 𝒢.S n) Set.univ) hG (constraintRowL 𝒢.S n (Bprime O.σ ((g : ℂ) • A)))) ≤ Bb
  cont : ∀ A ∈ 𝒜, ContinuousAt (rowsQ 𝒢.S n mw hmw' hC hG O.σ.cset O.σ.bset rM g (Quad.move 𝒢.D.U (bgV hG (TT) 𝒢.D.U))) A
  one : ∀ A ∈ 𝒜, ∀ X : Finset (scaleGrid 𝒢.S n).Idx,
    rangedField O (Quad.move 𝒢.D.U (bgV hG (TT) 𝒢.D.U)) g A X (Finset.univ \ X) (fun _ => 1) = ℋ A
  lie : ∀ A ∈ 𝒜, ∀ μ x, ℋ A μ x ∈ G.lie
  minimal : ∀ A ∈ 𝒜, ∀ Un : Config N (SequenceAverages.N0 𝒢.S),
    SupportedMinimalField (oldSeq 𝒢.S n) hG 𝒢.W aV0 (movedData 𝒢.S n 𝒢.D.U (Bprime O.σ ((g : ℂ) • A))) (restrictSupport (oldSeq 𝒢.S n) 𝒢.W Un) →
    (∃ u : Site (SequenceAverages.N0 𝒢.S) → Matˣ, (∀ x, u x ∈ G.carrier) ∧
      (InAxialGauge (oldSeq 𝒢.S n) .mean 𝒢.D.U Un →
        u = principalAdmissibleTransformation (oldSeq 𝒢.S n) .mean 𝒢.D.U (expMul (aC 𝒢.S) (ℋ A) 𝒢.D.U)) ∧
      ∀ μ x, x ∈ SequenceOperators.bondsOf 𝒢.W μ → Un μ x = (expMul (aC 𝒢.S) (ℋ A) 𝒢.D.U).gauge u μ x) ∧
    SupportedRegularField (oldSeq 𝒢.S n) hG 𝒢.W (restrictSupport (oldSeq 𝒢.S n) 𝒢.W Un) (B₃ * (2 * ((𝒢.S.L : ℝ) ^ (2 : ℕ) * (B₃ * 𝒢.D.ε₁)) + 8 * ε)) ∧
    SupportedCriticalField (oldSeq 𝒢.S n) hG 𝒢.W (restrictSupport (oldSeq 𝒢.S n) 𝒢.W Un)

/-- **The field of the fluctuation represents the minimal configurations** (see the module documentation). The numbers `m_d`, `R₂`, `N_w` are those of
`StepFieldsExist`; the bound `B_𝔟` of the rows and the bound `ε` of `B'(gA)` are any positive numbers, and `ε^f` depends on them. -/
theorem exists_stepWalkField (hrM : 0 < rM) (h9 : 9 ≤ R₀.L) (hB₃ : 0 ≤ B₃) (hFE : StepFieldsExist hG R₀ rM aV0 aV1 B₃ εBF) :
    ∃ md R₂ Nw : ℕ, ∀ {F : WalkNums} {γ κp c₁₂ C₁₉ a₃ a₅ : ℝ}, 0 < c₁₂ → 0 < a₃ → 0 < a₅ → 0 ≤ γ → 1 < κp →
    ∀ {Bb ε : ℝ}, 0 < Bb → 0 < ε → ∃ εf₀ : ℝ, 0 < εf₀ ∧ ∀ εf ≤ εf₀,
    ∀ {ν : SettingNumbers} {κ mm cloc : ℝ} {k n mM : ℕ} (𝒢 : StepGeometry hG R₀ P₀ ν κ mm aV0 aV1 B₃ εBF cloc k n mM)
      {hj : n < 𝒢.S.k} {mw : ℕ} {hmw' : mw ≤ (oldSeq 𝒢.S n).mM} {hC : RetainedBaseCells (oldSeq 𝒢.S n) mw} {B αb C₁₇ : ℝ}
      (O : StepObjs hG rM F hj hmw' hC 𝒢.ΩD 𝒢.Q 𝒢.D.U γ B κp c₁₂ C₁₉ a₃ a₅ αb C₁₇) {RW : ℕ},
      IsWalkSupport 𝒢.S n mw RW 𝒢.ΩD 𝒢.W → md ≤ mw → Nw ≤ 𝒢.S.L ^ mw → (∀ hm : md ≤ 𝒢.S.mM, R₂ ≤ (reblockOf 𝒢.S md hm).R) →
      𝒢.S.mM + n ≤ (TT).mT + (TT).k → (∀ l, 4 * hS 𝒢.S + 4 ≤ nn (hS 𝒢.S) 𝒢.S.mT 𝒢.S.k l) →
      ∀ g : ℝ, 0 < g → ∃ ℋ, StepWalkField O g {A | 𝒢.IsRealField g εf A} Bb ε ℋ := by
  obtain ⟨md, R₂, Nw, a₈, a₄, ha₈, ha₄, H⟩ := hFE
  refine ⟨md, R₂, Nw, fun {F γ κp c₁₂ C₁₉ a₃ a₅} hc₁₂ ha₃ ha₅ hγ hκp {Bb ε} hBb hε => ?_⟩
  obtain ⟨η₀, hη₀, Hη⟩ := pf_small_eta (C := C₁₉) (E16 := Real.exp (16 * κp)) (E112 := Real.exp (112 * κp))
    (Γ := 5 * (R₀.L : ℝ) ^ (4 : ℕ) * (R₀.L : ℝ) ^ (2 * F.β) * γ) hc₁₂ ha₃ ha₄ ha₅ (Rd := 2 * a₄) (by positivity)
  have hL9 : R₀.L = 2 * hS R₀ + 1 := SequenceAverages.L_eq R₀
  have hh : 1 ≤ hS R₀ := by omega
  obtain ⟨η, hη0, hη1, hη2, hη3, hη4⟩ : ∃ η : ℝ, 0 < η ∧ η ≤ η₀ ∧ η ≤ Bb ∧ η ≤ ε ∧ η ≤ a₈ :=
    ⟨min (min η₀ Bb) (min ε a₈), lt_min (lt_min hη₀ hBb) (lt_min hε ha₈), (min_le_left _ _).trans (min_le_left _ _),
      (min_le_left _ _).trans (min_le_right _ _), (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩
  obtain ⟨εr, hεr, Hr⟩ := rows_uniform hG (hS R₀) hh hrM hη0
  -- the continuity of the rows
  obtain ⟨a₇, ha₇, Ha₇⟩ : ∃ a > 0, (2 + 4 * Lr (hS R₀) ^ 3 * Cul (hS R₀) rM) * a ≤ a7 (hS R₀) rM := by
    have hL := Lr_pos (hS R₀)
    have hCul : 0 ≤ Cul (hS R₀) rM := by unfold Cul; positivity
    have h1 : 0 < 2 + 4 * Lr (hS R₀) ^ 3 * Cul (hS R₀) rM := by positivity
    exact ⟨a7 (hS R₀) rM / (2 + 4 * Lr (hS R₀) ^ 3 * Cul (hS R₀) rM), div_pos (a7_pos hrM) h1, (mul_div_cancel₀ _ h1.ne').le⟩
  refine ⟨min εr a₇, lt_min hεr ha₇, fun εf hεf {ν κ mm cloc k n mM} 𝒢 {hj mw hmw' hC B αb C₁₇} O {RW} hWs hdw hNw hR₂ hmn hnn g hg => ?_⟩
  have hSL : 𝒢.S.L = R₀.L := 𝒢.L_eq
  have hSh : hS 𝒢.S = hS R₀ := by change (𝒢.S.L - 1) / 2 = (R₀.L - 1) / 2; rw [hSL]
  have hmd : md ≤ 𝒢.S.mM := hdw.trans hmw'
  have hmT : 1 ≤ 𝒢.S.mT := by
    by_contra h
    have h1 := 𝒢.wide
    have h2 : 1 ≤ 𝒢.S.L ^ 𝒢.S.mM := Nat.one_le_pow _ _ 𝒢.S.Lpos
    rw [show 𝒢.S.mT = 0 by omega, pow_zero] at h1
    omega
  obtain ⟨α, B_H, C₆, d, Hd⟩ := H 𝒢.S n hmd hSL hj (hR₂ hmd) 𝒢.wide (𝒢.step.empty (n + 2) (by omega)) 𝒢.ΩD 𝒢.W 𝒢.isWide
    (gridDirichlet_cells (TT) hdw O.hD) hWs hNw 𝒢.D O.σ O.σ_ref O.σ_c O.σ_b O.σ_real
  have hgA : ∀ A, 𝒢.IsRealField g εf A → ‖((g : ℝ) : ℂ) • A‖ < min εr a₇ := fun A hA => by
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hg]; exact hA.1.small.trans_le hεf
  have hr := fun A hA => Hr 𝒢.S hSh hmT hj O.σ (((g : ℝ) : ℂ) • A) ((hgA A hA).trans_le (min_le_left _ _))
  have Hu := fun A hA => Hd g A hA.2 (hr A hA).1 (min ε a₈) (min_le_right _ _) ((hr A hA).2.1.le.trans (le_min hη3 hη4))
  have hTL : ((TT).L : ℝ) = (R₀.L : ℝ) := by exact_mod_cast hSL
  refine ⟨fun A => retainedCriticalSolution (S := oldSeq (reblockOf 𝒢.S md hmd) n) d
      (rowsProj (ι := retainedLayerBonds (oldSeq 𝒢.S n) 𝒢.ΩD) hG (constraintRowL 𝒢.S n (Bprime O.σ ((g : ℂ) • A)))) -
    retainedCriticalSolution (S := oldSeq (reblockOf 𝒢.S md hmd) n) d 0, ?_⟩
  refine ⟨fun A hA Z => ?_, fun A hA => ((hr A hA).2.2 Set.univ).le.trans hη2, fun A hA => ?_, fun A hA X => ?_, fun A hA => (Hu A hA).1, fun A hA Un hUn => ?_⟩
  · rw [StepObjs.rowsQ_background O]
    refine le_trans (mul_le_mul_of_nonneg_left (WalkFamilies.tripleLayerNorm_rowsOf_le Z _) (Real.exp_pos _).le) ?_
    exact (Hη _ (retainedLinearisingLayerNorm_nonneg _ _ (fun _ => zero_le_one) _) (((hr A hA).2.2 Set.univ).trans_le hη1)).1
  · exact StepObjs.continuousAt_rowsQ O (by rw [hSh]; exact hh) hmT hrM O.bg.conf (a8 := a₇) (by rw [hSh]; exact Ha₇)
      ((hgA A hA).trans_le (min_le_right _ _))
  · exact StepObjs.rangedField_one O hmd d g hκp hmn hnn hγ hη0 (fun x hx hxη => by rw [hTL]; exact Hη x hx (hxη.trans_le hη1)) ((hr A hA).2.2 Set.univ)
  · obtain ⟨⟨u, hu, hax, h1⟩, h2, h3⟩ := (Hu A hA).2 Un hUn
    refine ⟨⟨u, hu, hax, fun μ x hx => congrFun h1 ⟨(μ, x), hx⟩⟩, retained_supported_regularField_mono hG _ _ _ ?_ h2, h3⟩
    exact mul_le_mul_of_nonneg_left (add_le_add_right (mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num)) _) hB₃

end Setting

end CoreLean.WilsonLoop

end
