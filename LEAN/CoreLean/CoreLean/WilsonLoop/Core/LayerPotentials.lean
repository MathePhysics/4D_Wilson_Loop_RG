module

public import CoreLean.WilsonLoop.Core.FinerTerm
public import CoreLean.WilsonLoop.Core.PotentialData
public import CoreLean.WilsonLoop.Core.StepFieldPairs

/-!
# The potentials of the terms of the operation in all layers

`cor:layer-r-potentials` (Core, `BALABAN_CORE.tex`): the terms `τ = (j, X)`, `1 ≤ j ≤ n`, whose domains may lie in the
layers below the layer `n`, at the background or at a pair with the configuration `e^{ia₀A'}V` over a gauge field `V`.
The form `𝓗°(s)` satisfies the bounds of `lem:step-field-pairs` in the unit `a_n` with the differences and the transports
of `V`, the functions of the cubes of the step satisfy theirs in every layer, and the potentials are bounded by the
estimate of Cauchy and the number `L^{4(n-j)}` of the cubes of `π_j` in a cube of `π_n`.

* `PairFieldBounds.toFieldBounds`: the three bounds as `FieldBounds`.
* `layerOmega`, `layerOmega_eq_walkSeq`, `layerOmega_le`: the factor `ω_M` of the decay from
  layer to layer, with the separation product `R M` of the step;
  `layerOmega_le_of_isBlockSize`: `L³ω_M ≤ 1` and `L⁴ω_M ≤ ½` from `def:block-size`.
* `rangedField_pairBounds`: `lem:step-field-pairs` for the form `𝓗°(s)` with the centre `X`.
* `FormFam`: a function of the forms which is holomorphic and bounded at the forms with small numbers.
* `LayerSetting`, `layerPot`, `LayerSetting.sum_layerPot`, `LayerSetting.norm_layerPot_le`: the corollary.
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

variable {hG : G.LieInput} {S : SeqDom} {n : ℕ} {rM : ℝ} {F : WalkNums} {hj : n < S.k} {mw : ℕ}
  {hmw' : mw ≤ (oldSeq S n).mM} {hC : RetainedBaseCells (oldSeq S n) mw} {Q : PairSetting hG S}
  {U : Config N (SequenceAverages.N0 S)} {γ B κp c₁₂ C₁₉ a₃ a₅ αb C₁₇ : ℝ}

set_option hygiene false in
local notation "TT" => WalkFamilies.walkSeq S n mw hmw' hC
set_option hygiene false in
local notation "gT" => wcells S n mw hmw' hC

omit [NeZero N] in
/-- **The bounds of `lem:step-field-pairs` as `FieldBounds`** on the set of the sites of `W`. -/
theorem PairFieldBounds.toFieldBounds {V : Config N (SequenceAverages.N0 S)} {β η : ℝ}
    {W : Set (Tor (ellT S.L S.mT))} (hn : n ≤ S.k) (hη : 0 ≤ η) {H : Form1 N (SequenceAverages.N0 S)}
    (h : PairFieldBounds V β η (RetainedSmallField.fineSet S W) n H) : FieldBounds S W n V β (2 * S.L ^ 3 * η) H := by
  have hL1 : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have hL2 : (S.L : ℝ) ^ 2 ≤ (S.L : ℝ) ^ 3 := pow_le_pow_right₀ hL1 (by norm_num)
  have hL0 : (0 : ℝ) ≤ (S.L : ℝ) ^ 2 := by positivity
  have hs := Lattices.sp_pos (k := S.k) S.Lpos n
  have hs2 : 0 < sp S.L S.k n ^ 2 := pow_pos hs 2
  have hK : 0 ≤ 2 * (S.L : ℝ) ^ 3 * η := by positivity
  have h1 : 1 / 5 * (S.L : ℝ) ^ 2 * η ≤ 2 * (S.L : ℝ) ^ 3 * η := mul_le_mul_of_nonneg_right (by linarith only [hL2, hL0]) hη
  have h2 : 2 / 5 * (S.L : ℝ) ^ 2 * η ≤ 2 * (S.L : ℝ) ^ 3 * η := mul_le_mul_of_nonneg_right (by linarith only [hL2, hL0]) hη
  refine ⟨?_, ?_, ?_⟩
  · rw [mul_comm, ← le_div_iff₀ hs]
    refine (supOn_le_iff (div_nonneg hK hs.le)).2 fun q hq => ?_
    rw [le_div_iff₀ hs, mul_comm]
    exact (h.form q.1 q.2 hq.1).trans h1
  · rw [mul_comm, ← le_div_iff₀ hs2]
    refine (supOn_le_iff (div_nonneg hK hs2.le)).2 fun q hq => ?_
    rw [le_div_iff₀ hs2, mul_comm]
    exact (h.grad q.1 q.2.1 q.2.2 hq.1 hq.2.1).trans h2
  · rw [mul_comm, ← le_div_iff₀ hs2]
    refine (holderNormOn_le_iff (div_nonneg hK hs2.le)).2 fun q x x' γ hbox hne hd hγ => ?_
    have h3 := plaqIn_of_box hn hbox hd
    have hd4 := fourD1_lt S hn hd
    have h4 := ladderIn_of_pairBox S (squareOffsets_nonempty q.1 q.2) (zero_mem_squareOffsets q.1 q.2)
      (left_mem_squareOffsets q.1 q.2) hγ hd4 hbox
    rw [unit_eq_single] at h4
    have h5 := h.holder q.1 q.2 x x' γ h3.1.1 h3.2.1 h3.1.2.1 h3.2.2.1 hne hd hγ h4
    have hr : 0 < (Blocks.d1 x x' : ℝ) / (S.L : ℝ) ^ n := by
      refine div_pos (Nat.cast_pos.2 (Nat.pos_of_ne_zero fun h0 => hne ?_)) (pow_pos (by linarith only [hL1]) n)
      exact Transports.eq_of_d1_eq_zero h0
    rw [le_div_iff₀ hs2]
    have h6 := mul_le_mul_of_nonneg_left h5 (Real.rpow_pos_of_pos hr (-β)).le
    have h7 : ((Blocks.d1 x x' : ℝ) / (S.L : ℝ) ^ n) ^ (-β) * (2 * (S.L : ℝ) ^ 3 * η *
        ((Blocks.d1 x x' : ℝ) / (S.L : ℝ) ^ n) ^ β) = 2 * (S.L : ℝ) ^ 3 * η := by
      rw [mul_left_comm, ← Real.rpow_add hr, neg_add_cancel, Real.rpow_zero, mul_one]
    rw [h7] at h6
    refine le_trans (le_of_eq ?_) h6
    show _ * ‖Ad (V.hol γ) (Transports.gradU (aC S) V H q x') - Transports.gradU (aC S) V H q x‖ * _ = _
    have e : ∀ a b c : ℝ, a * b * c = a * (c * b) := fun a b c => by ring
    exact e _ _ _

/-- **The factor `ω_M` of the decay of the field from layer to layer** (Core
`eq:parameter-step-field`): `exp(-½ δ₅ R M)` with `δ₅ = (δ/4)/2` and the separation product
`R M = R L^{m_M}` of the sequence, which is that of its walk sequence (`layerOmega_eq_walkSeq`).
On the steps of a label `R = 27`, and this is the source's `ω_M = e^{-(27/2)δ₅M}`; for `R ≥ 27` it
is at most `ω_M` (`layerOmega_le`). -/
def layerOmega (S : SeqDom) (F : WalkNums) : ℝ :=
  Real.exp (-(1 / 2 * (F.δ / 4 / 2) * ((S.R * S.L ^ S.mM : ℕ) : ℝ)))

/-- `ω_M` is the factor of `lem:step-field` on the walk sequence of the step, whose separation
product is that of the sequence (`retainedBaseReblock_R_mul_pow_mM`). -/
theorem layerOmega_eq_walkSeq (S : SeqDom) (n mw : ℕ) (hmw' : mw ≤ (oldSeq S n).mM)
    (hC : RetainedBaseCells (oldSeq S n) mw) (F : WalkNums) :
    layerOmega S F = Real.exp (-(1 / 2 * (F.δ / 4 / 2) *
      (((TT).R * (TT).L ^ (TT).mM : ℕ) : ℝ))) := by
  rw [layerOmega, retainedBaseReblock_R_mul_pow_mM]
  rfl

/-- **`ω_M` is at most `e^{-(27/2)δ₅M}`** for a separation `R ≥ 27` (Core
`eq:parameter-step-field`, `def:step-setting`). -/
theorem layerOmega_le (S : SeqDom) (F : WalkNums) (hR : 27 ≤ S.R) :
    layerOmega S F ≤ Real.exp (-(27 / 2 * (F.δ / 4 / 2) * ((S.L ^ S.mM : ℕ) : ℝ))) :=
  exp_neg_half_mul_cast_mul_le (by have := F.δ_pos; positivity) hR _

/-- **`L³ω_M ≤ 1` and `L⁴ω_M ≤ ½` from `def:block-size`** (Core l. 11650, the hypotheses of
`lem:step-field-pairs` and `prop:weighted-potentials`): for a block size `M = L^{m_M}` of
`def:block-size` whose rate `δ_M` is at most `δ₅ = (δ/4)/2`, and a separation `R ≥ 27`, the layer
factor satisfies both bounds (`layerOmega_le`, `BlockSizeData.pow_three_mul_exp_neg_le`,
`BlockSizeData.pow_four_mul_exp_neg_le`).  The first is the hypothesis `hLω` of
`Label.boundarySetting` (the hypotheses of `prop:boundary-potentials` for the terms of a label),
which this supplies at a block size of `def:block-size`. -/
theorem layerOmega_le_of_isBlockSize (S : SeqDom) (F : WalkNums)
    (B : RetainedSmallField.BlockSizeData) (hBL : B.L = S.L) {κ₁ : ℝ}
    (hM : B.IsBlockSize κ₁ (S.L ^ S.mM)) (hδ : B.rates.δM ≤ F.δ / 4 / 2) (hR : 27 ≤ S.R) :
    (S.L : ℝ) ^ 3 * layerOmega S F ≤ 1 ∧ (S.L : ℝ) ^ 4 * layerOmega S F ≤ 1 / 2 := by
  have hω := layerOmega_le S F hR
  have h3 := B.pow_three_mul_exp_neg_le hM hδ
  have h4 := B.pow_four_mul_exp_neg_le hM hδ
  rw [hBL] at h3 h4
  exact ⟨(mul_le_mul_of_nonneg_left hω (by positivity)).trans h3,
    (mul_le_mul_of_nonneg_left hω (by positivity)).trans h4⟩

/-- **The smallness of `ω_M` against a power of `L`** is a condition on the block size `M = L^e` of the step, and not on that of the walks. -/
theorem pow_layerOmega_le {S : SeqDom} {L e : ℕ} (F : WalkNums) (p : ℕ) (hL : S.L = L)
    (he : S.mM = e) (h27 : 27 ≤ S.R)
    (h1 : (L : ℝ) ^ p * Real.exp (-(27 / 2 * (F.δ / 4 / 2) * (L ^ e : ℕ))) ≤ 1 / 2) :
    (L : ℝ) ^ p * layerOmega S F ≤ 1 / 2 := by
  subst hL he
  exact (mul_le_mul_of_nonneg_left (layerOmega_le S F h27) (by positivity)).trans h1

variable {ΩD : Set (Tor (ellT (TT).L (TT).mT))} [Fact (S.IsWide ΩD)] {O : StepObjs hG rM F hj hmw' hC ΩD Q U γ B κp c₁₂ C₁₉ a₃ a₅ αb C₁₇}
  {U' : Config N (SequenceAverages.N0 (WalkFamilies.walkSeq S n mw hmw' hC))}
  {v : Form1 N (SequenceAverages.N0 (WalkFamilies.walkSeq S n mw hmw' hC)) ×
    Form2 N (SequenceAverages.N0 (WalkFamilies.walkSeq S n mw hmw' hC)) ×
      Form0 N (SequenceAverages.N0 (WalkFamilies.walkSeq S n mw hmw' hC)) ×
        Form1 N (SequenceAverages.N0 (WalkFamilies.walkSeq S n mw hmw' hC))} {g : ℝ}
  {A : Form1 N (nn (hS S) S.mT S.k n)} {V : Config N (SequenceAverages.N0 S)} {A' : Form1 N (SequenceAverages.N0 S)}
  {α Bb : ℝ}

/-- The scale of the block of a site in the old sequence. -/
def oldScale (S : SeqDom) (n mw : ℕ) (hmw' : mw ≤ (oldSeq S n).mM) (hC : RetainedBaseCells (oldSeq S n) mw)
    (x : Site (SequenceAverages.N0 S)) : ℕ := (TT).toDomSeq.sc x

/-- **The configuration of the pair on a set of sites**: `𝐔 = e^{ia₀A'}V` with a gauge field `V` and a form whose numbers
in the unit of the block of each site are at most `α`, `6L³α ≤ 1`. -/
structure PairOver (U₁ : Config N (SequenceAverages.N0 (TT))) (V : Config N (SequenceAverages.N0 S))
    (A' : Form1 N (SequenceAverages.N0 S)) (α : ℝ) (X : Set (Site (SequenceAverages.N0 S))) : Prop where
  eq : ∀ μ y, y ∈ X → y + unit _ μ ∈ X →
    U₁ μ y = expU (Complex.I • (((SequenceAverages.a0 S : ℝ) : ℂ) • A' μ y)) * V μ y
  sup : ∀ μ y, y ∈ X → y + unit _ μ ∈ X → vectorBlockSpacing (TT) y * ‖A' μ y‖ ≤ α
  grad : ∀ μ κ y, y ∈ X → y + unit _ κ ∈ X → y + unit _ μ ∈ X → y + unit _ κ + unit _ μ ∈ X →
    vectorBlockSpacing (TT) y ^ 2 * ‖Dfw (PairConcrete.aC (TT)) V κ (A' μ) y‖ ≤ α

/-- **`lem:step-field-pairs` for the form `𝓗°(s)`** with the centre `X`, on a set of sites in blocks of scales at most
`i ≤ n`. -/
theorem rangedField_pairBounds {X₀ Z₀ : Finset (scaleGrid S n).Idx} (h : FieldData O U' v g A X₀ Z₀) (hnum : FieldNums O (Quad.move U' v) g A Bb)
    (hL : 11 ≤ S.L) (hβ1 : F.β ≤ 1) (hLω : (S.L : ℝ) ^ 3 * layerOmega S F ≤ 1) (hV : V.IsGaugeField)
    {W : Set (Tor (ellT S.L S.mT))} {i : ℕ} (hin : i ≤ n)
    (hsc : ∀ x ∈ RetainedSmallField.fineSet S W, oldScale S n mw hmw' hC x ≤ i) (hα0 : 0 ≤ α)
    (hα : 6 * (S.L : ℝ) ^ 3 * α ≤ 1)
    (hp' : PairOver (n := n) (mw := mw) (hmw' := hmw') (hC := hC) (Quad.move U' v).U V A' α
      (RetainedSmallField.fineSet S W)) {p : (scaleGrid S n).Idx → ℂ} (hp : ∀ c, ‖p c‖ < Real.exp κp) :
    FieldBounds S W n V F.β (2 * S.L ^ 3 * (FieldNums.η₀ hmw' hC F κp C₁₉ Bb *
      ((S.L : ℝ) ^ 3 * layerOmega S F) ^ (n - i - 1)))
      (rangedField O (Quad.move U' v) g A X₀ Z₀ p) := by
  have hadm := h.adm
  rw [← YSigma_gcells X₀ Z₀] at hadm
  have hη₀ : 0 ≤ FieldNums.η₀ hmw' hC F κp C₁₉ Bb := by
    have h1 := hnum.C₁₉_nonneg
    have h2 := hnum.c1
    have h3 := hnum.Bb_nonneg
    unfold FieldNums.η₀; positivity
  rw [layerOmega_eq_walkSeq S n mw hmw' hC F] at hLω ⊢
  have hF := (step_field_pairs hG (O.pf _) hnum.C₁₉_nonneg hL (div_pos hnum.δ_pos (by norm_num))
    hnum.r1 hnum.c1 hnum.β_nonneg hβ1 le_rfl hLω (gT Z₀) h.gcells_subset U'
    (fun c => p (Function.invFun (gctr S n) c.1)) v h.lie h.skew hadm
    (fun c => hp _) _ (fun c => rowsProj_mem hG _ _) (h.small Z₀ subset_rfl)
    (rowsQ_support S n mw hmw' hC hj hnum.RM hnum.RMT hG O.σ.cset O.σ.bset (fun c hc => (O.σ_c c).1 hc)
      (fun b hb => (O.σ_b b).1 hb) rM g _ A)
    hnum.Bb_nonneg (hnum.data X₀ Z₀ h.adm) hV A' (X := RetainedSmallField.fineSet S W) hin hsc hα0 hα hp'.eq hp'.sup hp'.grad).1
  refine PairFieldBounds.toFieldBounds hj.le (mul_nonneg hη₀ (pow_nonneg (mul_nonneg (by positivity)
    (Real.exp_pos _).le) _)) ⟨hF.form, hF.grad, hF.holder⟩

/-! ### The functions of the forms -/

/-- **A function of the forms with values in `𝔤^c`** which is holomorphic and bounded by `K` at those whose numbers on `X`
at the scale `n`, with the gauge field `V`, are less than `t_*`. -/
structure FormFam (hG : G.LieInput) (S : SeqDom) (X : Set (Tor (ellT S.L S.mT))) (n : ℕ) (β : ℝ)
    (V : Config N (SequenceAverages.N0 S)) (ts : ℝ) (Φ : Form1 N (SequenceAverages.N0 S) → ℂ) (K : ℝ) : Prop where
  holo : ∀ H : Form1 N (SequenceAverages.N0 S), (∀ ν x, H ν x ∈ G.lieC) → ∀ h < ts, FieldBounds S X n V β h H →
    AnalyticAt ℂ Φ H
  bound : ∀ H : Form1 N (SequenceAverages.N0 S), (∀ ν x, H ν x ∈ G.lieC) → ∀ h < ts, FieldBounds S X n V β h H →
    ‖Φ H‖ ≤ K

omit [NeZero N] in
/-- A term of the pairs at a background is a function of the forms. -/
theorem FieldFam.formFam {X : Set (Tor (ellT S.L S.mT))} {β ts : ℝ}
    {𝔇 : Set (Config N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S))}
    {f : Config N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S) → ℂ} {K : ℝ}
    (h : FieldFam hG S X n β V ts 𝔇 f K) : FormFam hG S X n β V ts (moveFn hG V f) K where
  holo := h.holo
  bound H hH h' hh hb := by
    show ‖f (movePair hG V (projF hG S H))‖ ≤ K
    rw [projF_of_mem hH]; exact h.bound H hH h' hh hb

/-- **The estimate of Cauchy for a constituent of a function of the forms.** -/
theorem FormFam.norm_cauchyConstituent_le {X : Set (Tor (ellT S.L S.mT))} {β ts K : ℝ}
    {Φ : Form1 N (SequenceAverages.N0 S) → ℂ} (hF : FormFam hG S X n β V ts Φ K) (hn : n ≤ S.k)
    (hVc : ∀ μ x, V μ x ∈ G.carrier) (hβ1 : β ≤ 1) {h c : ℝ} (hh : 0 < h) (hts : h < ts) (hc0 : 0 ≤ c)
    {H : Form1 N (SequenceAverages.N0 S)} (hH : ∀ ν x, H ν x ∈ G.lieC) (hHb : FieldBounds S X n V β h H)
    {ζ : Site (SequenceAverages.N0 S) → ℝ} (hζ : ZetaBounds S X n c ζ) :
    ‖cauchyConstituent Φ ζ H‖ ≤ K / ((ts - h) / ((1 + 3 * c) * h)) := by
  refine CoreLean.WilsonLoop.norm_cauchyConstituent_le (div_pos (sub_pos.2 hts) (by positivity)) (fun t ht τ hτ => ?_) fun t ht τ hτ => ?_
  all_goals
    have ht1 : ‖((t : ℝ) : ℂ)‖ ≤ 1 := by rw [Complex.norm_real, Real.norm_of_nonneg ht.1]; exact ht.2
  · obtain ⟨h', h1, h2⟩ := FieldFam.fieldBounds_scaleForm (ts := ts) hn hVc hβ1 hh hc0 hHb hζ ht1 (mem_ball_zero_iff.1 hτ)
    have h3 := hF.holo _ (FieldFam.scaleForm_mem hH hG _) h' h1 h2
    have h4 : AnalyticAt ℂ (fun τ : ℂ => scaleForm (fun x => (t : ℂ) + τ * ζ x) H) τ := by
      have e2 : (fun τ : ℂ => scaleForm (fun x => (t : ℂ) + τ * ζ x) H) = fun τ : ℂ => (t : ℂ) • H + τ • zetaField S ζ H :=
        funext fun τ => FieldFam.scaleForm_eq _ _
      rw [e2]
      exact analyticAt_const.add (analyticAt_id.smul analyticAt_const)
    have h5 : AnalyticAt ℂ (Φ ∘ fun τ : ℂ => scaleForm (fun x => (t : ℂ) + τ * ζ x) H) τ := AnalyticAt.comp h3 h4
    exact h5.differentiableAt.differentiableWithinAt
  · obtain ⟨h', h1, h2⟩ := FieldFam.fieldBounds_scaleForm (ts := ts) hn hVc hβ1 hh hc0 hHb hζ ht1 hτ
    exact hF.bound _ (FieldFam.scaleForm_mem hH hG _) h' h1 h2

/-! ### The potentials -/

/-- `Φ` reads the form at the sites of `X`. -/
def FormReads (X : Set (Tor (ellT S.L S.mT))) (Φ : Form1 N (SequenceAverages.N0 S) → ℂ) : Prop :=
  ∀ H H' : Form1 N (SequenceAverages.N0 S), (∀ μ, ∀ x ∈ RetainedSmallField.fineSet S X, H μ x = H' μ x) → Φ H = Φ H'

/-- The function of a term with its cubes. -/
def layerCauchyTerm {hn : n ≤ S.k} (i : FinerIdx hn) (hi : Cubes.IsConn i.2) (Φ : Form1 N (SequenceAverages.N0 S) → ℂ)
    (hΦ : FormReads i.dom Φ) :
    CauchyTerm N S n (Fin 4 → Fin (StepCubes.stepQ S n)) (StepCubes.stepZeta S n) (stepSupp S n) where
  X := i.hat
  Yn := i.natural
  Φ := Φ
  𝒢 := stepActive S n i.natural
  isConn := CubeGrid.IsConn.cover (side_dvd i.1) hi
  subset := i.hat_subset
  link := i.link
  reads _ _ h := hΦ _ _ fun μ x hx => h μ x (i.dom_subset hx)
  sum_eq _ hx := sum_stepActive hn i.natural hx

/-- **The potential `𝐕_𝒯'(Y; q, A)`** of terms of the operation in all layers. -/
def layerPot (O : StepObjs hG rM F hj hmw' hC ΩD Q U γ B κp c₁₂ C₁₉ a₃ a₅ αb C₁₇) (q : Quad (TT) N) (g : ℝ)
    (A : Form1 N (nn (hS S) S.mT S.k n)) (T : Finset (FinerIdx hj.le))
    (Φ : FinerIdx hj.le → Form1 N (SequenceAverages.N0 S) → ℂ)
    (hT : ∀ i ∈ T, Cubes.IsConn i.2 ∧ FormReads i.dom (Φ i)) (Y : Finset (scaleGrid S n).Idx) : ℂ :=
  cauchyPot O q g A T.attach (fun i => layerCauchyTerm i.1 (hT i.1 i.2).1 (Φ i.1) (hT i.1 i.2).2) (mem_stepSupp hj.le) Y

/-- **The hypotheses of `cor:layer-r-potentials`**: the pair of the quadruple `q = Quad.move U' v` has the configuration
`e^{ia₀A'}V` on the domains; the domain of the term `i` lies in the layers up to `lay i ≤ n`; the functions `Φ_i` are
holomorphic and at most `ϱ_j e^{-κd_j(X)}` at the forms with numbers less than `t_*`; and `2L³η₀ ≤ η < t_*`. -/
structure LayerSetting (O : StepObjs hG rM F hj hmw' hC ΩD Q U γ B κp c₁₂ C₁₉ a₃ a₅ αb C₁₇)
    (U' : Config N (SequenceAverages.N0 (TT)))
    (v : Form1 N (SequenceAverages.N0 (TT)) × Form2 N (SequenceAverages.N0 (TT)) ×
      Form0 N (SequenceAverages.N0 (TT)) × Form1 N (SequenceAverages.N0 (TT))) (g : ℝ)
    (A : Form1 N (nn (hS S) S.mT S.k n)) (V : Config N (SequenceAverages.N0 S)) (A' : Form1 N (SequenceAverages.N0 S))
    (α : ℝ) (T : Finset (FinerIdx hj.le)) (Φ : FinerIdx hj.le → Form1 N (SequenceAverages.N0 S) → ℂ)
    (lay : FinerIdx hj.le → ℕ) (κ Bb η ts cζ : ℝ) (ϱ : Fin (n + 1) → ℝ) (Y : Finset (scaleGrid S n).Idx) : Prop where
  data : ∀ i ∈ T, i.hat ⊆ Y → FieldData O U' v g A i.hat (Y \ i.hat)
  nums : FieldNums O (Quad.move U' v) g A Bb
  L11 : 11 ≤ S.L
  β_le : F.β ≤ 1
  Lω : (S.L : ℝ) ^ 3 * layerOmega S F ≤ 1
  V_mem : ∀ μ x, V μ x ∈ G.carrier
  α_nonneg : 0 ≤ α
  α_le : 6 * (S.L : ℝ) ^ 3 * α ≤ 1
  pair : ∀ i ∈ T, PairOver (n := n) (mw := mw) (hmw' := hmw') (hC := hC) (Quad.move U' v).U V A' α
    (RetainedSmallField.fineSet S i.dom)
  lay_le : ∀ i ∈ T, lay i ≤ n
  layer : ∀ i ∈ T, ∀ x ∈ RetainedSmallField.fineSet S i.dom, oldScale S n mw hmw' hC x ≤ lay i
  isConn : ∀ i ∈ T, Cubes.IsConn i.2
  reads : ∀ i ∈ T, FormReads i.dom (Φ i)
  term : ∀ i ∈ T, FormFam hG S i.dom n F.β V ts (Φ i) (ϱ i.1 * Real.exp (-(κ * i.size)))
  ϱ_nonneg : ∀ j, 0 ≤ ϱ j
  η_pos : 0 < η
  η_lt : η < ts
  η₀_le : 2 * (S.L : ℝ) ^ 3 * FieldNums.η₀ hmw' hC F κp C₁₉ Bb ≤ η
  cζ_nonneg : 0 ≤ cζ
  zeta : ∀ (k : Fin 4 → Fin (StepCubes.stepQ S n)) X, ZetaBounds S X n cζ (StepCubes.stepZeta S n k)

variable {T : Finset (FinerIdx hj.le)} {Φ : FinerIdx hj.le → Form1 N (SequenceAverages.N0 S) → ℂ}
  {lay : FinerIdx hj.le → ℕ} {κ η ts cζ : ℝ} {ϱ : Fin (n + 1) → ℝ} {Y : Finset (scaleGrid S n).Idx}

namespace LayerSetting

variable (h : LayerSetting O U' v g A V A' α T Φ lay κ Bb η ts cζ ϱ Y)
include h

theorem conn_reads : ∀ i ∈ T, Cubes.IsConn i.2 ∧ FormReads i.dom (Φ i) := fun i hi => ⟨h.isConn i hi, h.reads i hi⟩

/-- The factor of the layers. -/
theorem factor_mem (e : ℕ) :
    0 < ((S.L : ℝ) ^ 3 * layerOmega S F) ^ e ∧ ((S.L : ℝ) ^ 3 * layerOmega S F) ^ e ≤ 1 := by
  have hL0 : (0 : ℝ) < S.L := by exact_mod_cast S.Lpos
  have h1 : 0 < (S.L : ℝ) ^ 3 * layerOmega S F := mul_pos (pow_pos hL0 3) (Real.exp_pos _)
  exact ⟨pow_pos h1 e, pow_le_one₀ h1.le h.Lω⟩

/-- The field on the domain of a term. -/
theorem fieldBounds {i : FinerIdx hj.le} (hi : i ∈ T) (hY : i.hat ⊆ Y) {p : (scaleGrid S n).Idx → ℂ}
    (hp : ∀ Δ, ‖p Δ‖ < Real.exp κp) :
    FieldBounds S i.dom n V F.β (η * ((S.L : ℝ) ^ 3 * layerOmega S F) ^ (n - lay i - 1))
      (rangedField O (Quad.move U' v) g A i.hat (Y \ i.hat) p) := by
  refine (rangedField_pairBounds (h.data i hi hY) h.nums h.L11 h.β_le h.Lω (fun μ x => G.unitary _ (h.V_mem μ x))
    (h.lay_le i hi) (h.layer i hi) h.α_nonneg h.α_le (h.pair i hi) hp).mono_h ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right h.η₀_le (h.factor_mem _).1.le

/-- `ηε < t_*`. -/
theorem lt_ts (e : ℕ) : η * ((S.L : ℝ) ^ 3 * layerOmega S F) ^ e < ts :=
  (mul_le_of_le_one_right h.η_pos.le (h.factor_mem e).2).trans_lt h.η_lt

theorem analyticAt {i : FinerIdx hj.le} (hi : i ∈ T) (hY : i.hat ⊆ Y) {p : (scaleGrid S n).Idx → ℂ}
    (hp : ∀ Δ, ‖p Δ‖ < Real.exp κp) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    AnalyticAt ℂ (Φ i) ((t : ℂ) • rangedField O (Quad.move U' v) g A i.hat (Y \ i.hat) p) := by
  have ht1 : ‖((t : ℝ) : ℂ)‖ ≤ 1 := by rw [Complex.norm_real, Real.norm_of_nonneg ht.1]; exact ht.2
  exact (h.term i hi).holo _ (fun ν x => (G.lieCSubmodule hG).smul_mem _ (rangedField_mem_lieC O _ g A _ _ p ν x)) _
    (by rw [one_mul]; exact h.lt_ts _) ((h.fieldBounds hi hY hp).smul ht1)

/-- **The bound of a constituent** with the factor of its layers. -/
theorem norm_constituent_le {i : FinerIdx hj.le} (hi : i ∈ T) (hY : i.hat ⊆ Y) {p : (scaleGrid S n).Idx → ℂ}
    (hp : ∀ Δ, ‖p Δ‖ < Real.exp κp) (k : Fin 4 → Fin (StepCubes.stepQ S n)) :
    ‖cauchyConstituent (Φ i) (StepCubes.stepZeta S n k) (rangedField O (Quad.move U' v) g A i.hat (Y \ i.hat) p)‖ ≤
      (1 + 3 * cζ) * η / (ts - η) * (((S.L : ℝ) ^ 3 * layerOmega S F) ^ (n - lay i - 1) *
        (ϱ i.1 * Real.exp (-(κ * i.size)))) := by
  obtain ⟨hε0, hε1⟩ := h.factor_mem (n - lay i - 1)
  set ε := ((S.L : ℝ) ^ 3 * layerOmega S F) ^ (n - lay i - 1) with hε
  have hηε : 0 < η * ε := mul_pos h.η_pos hε0
  have hK : 0 ≤ ϱ i.1 * Real.exp (-(κ * i.size)) := mul_nonneg (h.ϱ_nonneg _) (Real.exp_pos _).le
  have hc : 0 < 1 + 3 * cζ := by linarith only [h.cζ_nonneg]
  have h1 := (h.term i hi).norm_cauchyConstituent_le hj.le h.V_mem h.β_le hηε (h.lt_ts _) h.cζ_nonneg
    (rangedField_mem_lieC O _ g A _ _ p) (h.fieldBounds hi hY hp) (h.zeta k _)
  refine h1.trans ?_
  have h2 : ts - η ≤ ts - η * ε := by
    have := mul_le_of_le_one_right h.η_pos.le hε1
    linarith only [this]
  have h3 := sub_pos.2 h.η_lt
  rw [div_div_eq_mul_div, mul_comm, mul_div_right_comm]
  calc (1 + 3 * cζ) * (η * ε) / (ts - η * ε) * (ϱ i.1 * Real.exp (-(κ * i.size))) ≤
      (1 + 3 * cζ) * (η * ε) / (ts - η) * (ϱ i.1 * Real.exp (-(κ * i.size))) :=
        mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left (by positivity) h3 h2) hK
    _ = _ := by ring

/-- **`cor:layer-r-potentials`**, the bound `eq:layer-r-potentials`: with numbers `ε_j` which bound the factors
`(L³ω_M)^{max\{0, n - i(τ) - 1\}}` of the layers of the terms of scale `j`. -/
theorem norm_layerPot_le (hY : Cubes.IsConn Y) {ε : Fin (n + 1) → ℝ} (hε0 : ∀ j, 0 ≤ ε j)
    (hε : ∀ i ∈ T, ((S.L : ℝ) ^ 3 * layerOmega S F) ^ (n - lay i - 1) ≤ ε i.1) {κ' : ℝ}
    (hκ' : 0 ≤ κ')
    (hκ : kappaC + 5 + κ' ≤ κ) (hκκ : 13 * (18 * κ' + 1) ≤ κp - 1) :
    ‖layerPot O (Quad.move U' v) g A T Φ h.conn_reads Y‖ ≤
      2 ^ 9 * PolymerGrid.D7 * 2 ^ 29 * ((1 + 3 * cζ) * η / (ts - η)) *
        (∑ j ∈ T.image Sigma.fst, (S.L : ℝ) ^ (4 * (n - (j : ℕ))) * ε j * ϱ j) *
          Real.exp (-((κ' - 1) * linearSize S n (gset S n Y))) := by
  set c₀ := (1 + 3 * cζ) * η / (ts - η) with hc₀
  have hc₀0 : 0 ≤ c₀ := div_nonneg (mul_nonneg (by linarith only [h.cζ_nonneg]) h.η_pos.le) (sub_pos.2 h.η_lt).le
  have hL0 : (0 : ℝ) < S.L := by exact_mod_cast S.Lpos
  set Bd : FinerIdx hj.le → ℝ := fun i => c₀ * (((S.L : ℝ) ^ 3 * layerOmega S F) ^ (n - lay i - 1) *
    (ϱ i.1 * Real.exp (-(κ * i.size)))) with hBd
  have hBd0 : ∀ i, 0 ≤ Bd i := fun i => mul_nonneg hc₀0 (mul_nonneg (h.factor_mem _).1.le
    (mul_nonneg (h.ϱ_nonneg _) (Real.exp_pos _).le))
  have h1 := norm_cauchyPot_le (O := O) (g := g) (A := A) (T := T.attach) (hS₀ := mem_stepSupp hj.le)
    (τ := fun i => layerCauchyTerm i.1 (h.conn_reads i.1 i.2).1 (Φ i.1) (h.conn_reads i.1 i.2).2)
    hY (U₁ := U') (v₁ := v) (fun i _ hX => h.data i.1 i.2 hX)
    (fun i _ hX p hp t ht => h.analyticAt i.2 hX hp ht) (Bd := fun i => Bd i.1) (fun i _ => hBd0 i.1)
    (fun i _ hX k _ p hp => h.norm_constituent_le i.2 hX hp k) hκ' hκκ
  refine h1.trans ?_
  have h2 := sum_finer_le (T := T) h.isConn hY hκ' hκ (cG := 2 ^ 29) (by norm_num) hc₀0 zero_le_one
    (ϱ := fun j => (S.L : ℝ) ^ (4 * (n - (j : ℕ))) * ε j * ϱ j)
    (fun j => mul_nonneg (mul_nonneg (by positivity) (hε0 j)) (h.ϱ_nonneg j))
    (m := fun i => (#(stepActive S n i.natural) : ℝ)) (fun _ _ => Nat.cast_nonneg _)
    (fun i hi => i.card_active_le (h.isConn i hi)) (Bd := Bd) (fun i hi _ => by
      refine mul_le_mul_of_nonneg_left ?_ hc₀0
      have hK : 0 ≤ ϱ i.1 * Real.exp (-(κ * i.size)) := mul_nonneg (h.ϱ_nonneg _) (Real.exp_pos _).le
      have h3 := mul_le_mul_of_nonneg_right (hε i hi) hK
      refine h3.trans ?_
      have h4 : (1 : ℝ) ≤ (1 + i.size) ^ 4 := one_le_pow₀ (by linarith only [i.size_nonneg])
      have h5 := le_mul_of_one_le_right (mul_nonneg (hε0 i.1) hK) h4
      refine h5.trans_eq ?_
      have hLn : (S.L : ℝ) ^ (4 * (n - (i.1 : ℕ))) = ((S.L : ℝ) ^ (n - (i.1 : ℕ))) ^ 4 := by rw [mul_comm, pow_mul]
      have hne : ((S.L : ℝ) ^ (n - (i.1 : ℕ))) ^ 4 ≠ 0 := by positivity
      rw [hLn]
      field_simp)
  rw [mul_one] at h2
  refine le_trans (le_of_eq ?_) h2
  congr 1
  rw [Finset.sum_filter, Finset.sum_filter]
  exact Finset.sum_attach T fun i => if i.hat ⊆ Y then (#(stepActive S n i.natural) : ℝ) * Bd i *
    Real.exp (κ' * linearSize S n (gset S n i.hat)) else 0

/-- **`eq:layer-r-potentials`** with the rate of the Core: for `κ ≥ 5(κ_c + 6)` and `κ₁ ≥ 2¹⁰κ`, and `2η ≤ t_*`. -/
theorem norm_layerPot_le_rate (hY : Cubes.IsConn Y) {ε : Fin (n + 1) → ℝ} (hε0 : ∀ j, 0 ≤ ε j)
    (hε : ∀ i ∈ T, ((S.L : ℝ) ^ 3 * layerOmega S F) ^ (n - lay i - 1) ≤ ε i.1)
    (hκ : 5 * (kappaC + 6) ≤ κ)
    (hκp : 2 ^ 10 * κ ≤ κp) (hη : 2 * η ≤ ts) :
    ‖layerPot O (Quad.move U' v) g A T Φ h.conn_reads Y‖ ≤
      2 ^ 39 * PolymerGrid.D7 * (1 + 3 * cζ) * (η / ts) *
        (∑ j ∈ T.image Sigma.fst, (S.L : ℝ) ^ (4 * (n - (j : ℕ))) * ε j * ϱ j) *
          Real.exp (-(4 / 5 * κ * linearSize S n (gset S n Y))) := by
  have hkc : 0 ≤ kappaC := kappaC_pos.le
  have h1 := h.norm_layerPot_le hY hε0 hε (κ' := 4 / 5 * κ + 1) (by linarith only [hκ, hkc])
    (by linarith only [hκ, hkc]) (by linarith only [hκ, hκp, hkc])
  rw [add_sub_cancel_right] at h1
  refine h1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_
    (Finset.sum_nonneg fun j _ => mul_nonneg (mul_nonneg (by positivity) (hε0 j)) (h.ϱ_nonneg j))) (Real.exp_pos _).le)
  have hts : 0 < ts := h.η_pos.trans h.η_lt
  have hD7 : (0 : ℝ) < PolymerGrid.D7 := PolymerGrid.D7_pos
  have h2 : (1 + 3 * cζ) * η / (ts - η) ≤ 2 * ((1 + 3 * cζ) * (η / ts)) := by
    rw [div_le_iff₀ (sub_pos.2 h.η_lt)]
    have h3 : 1 ≤ 2 * ((ts - η) / ts) := by
      rw [← mul_div_assoc, le_div_iff₀ hts]; linarith only [hη]
    have h4 : 0 ≤ (1 + 3 * cζ) * η := mul_nonneg (by linarith only [h.cζ_nonneg]) h.η_pos.le
    calc (1 + 3 * cζ) * η ≤ (1 + 3 * cζ) * η * (2 * ((ts - η) / ts)) := le_mul_of_one_le_right h4 h3
      _ = _ := by ring
  calc 2 ^ 9 * PolymerGrid.D7 * 2 ^ 29 * ((1 + 3 * cζ) * η / (ts - η)) ≤
      2 ^ 9 * PolymerGrid.D7 * 2 ^ 29 * (2 * ((1 + 3 * cζ) * (η / ts))) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = _ := by ring

end LayerSetting

/-- **The identity** (`prop:cauchy-potentials`(i)) for the terms in all layers, the hypotheses holding on the torus. -/
theorem LayerSetting.sum_layerPot (h : LayerSetting O U' v g A V A' α T Φ lay κ Bb η ts cζ ϱ univ) (hκ : 1 ≤ κp) :
    ∑ Y ∈ Cubes.domains (scaleCells S n), layerPot O (Quad.move U' v) g A T Φ h.conn_reads Y =
      ∑ i ∈ T, (Φ i (rangedField O (Quad.move U' v) g A i.hat (univ \ i.hat) fun _ => 1) - Φ i 0) :=
  (sum_cauchyPot (O := O) (g := g) (A := A) (T := T.attach) (hS₀ := mem_stepSupp hj.le)
    (τ := fun i => layerCauchyTerm i.1 (h.conn_reads i.1 i.2).1 (Φ i.1) (h.conn_reads i.1 i.2).2)
    (U₁ := U') (v₁ := v) hκ (fun i _ => h.data i.1 i.2 (subset_univ _))
    (fun i _ p hp t ht => h.analyticAt i.2 (subset_univ _) hp ht) (fun i _ k _ p hp =>
      h.norm_constituent_le i.2 (subset_univ _) hp k)).trans
    (Finset.sum_attach T fun i => Φ i (rangedField O (Quad.move U' v) g A i.hat (univ \ i.hat) fun _ => 1) - Φ i 0)

end CoreLean.WilsonLoop

end
