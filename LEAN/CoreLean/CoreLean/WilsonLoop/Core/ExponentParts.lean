module

public import CoreLean.WilsonLoop.Core.PotentialContinuity
public import CoreLean.WilsonLoop.Core.LayerPotentials
public import CoreLean.WilsonLoop.Core.WeightedPotentials
public import CoreLean.WilsonLoop.Core.BoundaryIdentity

@[expose] public section

/-!
# The parts of the exponent of the inner integral with the bound of Cauchy

`prop:inner-exponent` (Core, `BALABAN_CORE.tex`): besides the regular terms the exponent of the inner integral has the parts of the terms
of the operation, of the weight `g_n(·)⁻² - g_n⁻²`, and of the boundary terms and relic terms. Each part is a sum of potentials of the
domains `Y`, which are bounded by a multiple of `e^{-(4/5)κd_n(Y)}` and are continuous functions of `A` on the bonds in `Y`.

* `IsExponentPart 𝒜 κ ε E V`: the function `E` of the fields of `𝒜` is the sum of the potentials `V Y` with these properties.
* `IsExponentPart.add`: two parts.
* `isExponentPart_finer` (`prop:r-potentials`), `isExponentPart_layer` (`cor:layer-r-potentials`), `isExponentPart_weighted`
  (`prop:weighted-potentials`), `isExponentPart_boundary` (`prop:boundary-potentials`).
-/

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

/-- **A part of the exponent** on the fields of `𝒜`: `E(A) = Σ_Y V(Y; A)`, `|V(Y; A)| ≤ ε e^{-(4/5)κd_n(Y)}`, and `V(Y; ·)` is a continuous
function of `A` on the bonds in `Y`. -/
structure IsExponentPart (𝒜 : Set (Form1 N (nn (hS S) S.mT S.k n))) (κ ε : ℝ) (E : Form1 N (nn (hS S) S.mT S.k n) → ℂ)
    (V : Finset (scaleGrid S n).Idx → Form1 N (nn (hS S) S.mT S.k n) → ℂ) : Prop where
  sum : ∀ A ∈ 𝒜, ∑ Y ∈ Cubes.domains (scaleCells S n), V Y A = E A
  bound : ∀ Y, Cubes.IsConn Y → ∀ A ∈ 𝒜, ‖V Y A‖ ≤ ε * Real.exp (-(4 / 5 * κ * linearSize S n (gset S n Y)))
  cont : ∀ Y, Cubes.IsConn Y → ContinuousOn (V Y) 𝒜
  congr : ∀ Y, Cubes.IsConn Y → ∀ A₁ ∈ 𝒜, ∀ A₂ ∈ 𝒜, (∀ μ z, levelPoint S n z ∈ gset S n Y →
    levelPoint S n (z + unit _ μ) ∈ gset S n Y → A₁ μ z = A₂ μ z) → V Y A₁ = V Y A₂

theorem IsExponentPart.add {𝒜 : Set (Form1 N (nn (hS S) S.mT S.k n))} {κ ε₁ ε₂ : ℝ}
    {E₁ E₂ : Form1 N (nn (hS S) S.mT S.k n) → ℂ}
    {V₁ V₂ : Finset (scaleGrid S n).Idx → Form1 N (nn (hS S) S.mT S.k n) → ℂ} (h₁ : IsExponentPart 𝒜 κ ε₁ E₁ V₁)
    (h₂ : IsExponentPart 𝒜 κ ε₂ E₂ V₂) :
    IsExponentPart 𝒜 κ (ε₁ + ε₂) (fun A => E₁ A + E₂ A) fun Y A => V₁ Y A + V₂ Y A where
  sum A hA := by rw [Finset.sum_add_distrib, h₁.sum A hA, h₂.sum A hA]
  bound Y hY A hA := (norm_add_le _ _).trans ((add_le_add (h₁.bound Y hY A hA) (h₂.bound Y hY A hA)).trans_eq (add_mul _ _ _).symm)
  cont Y hY := (h₁.cont Y hY).add (h₂.cont Y hY)
  congr Y hY A₁ hA₁ A₂ hA₂ h := by rw [h₁.congr Y hY A₁ hA₁ A₂ hA₂ h, h₂.congr Y hY A₁ hA₁ A₂ hA₂ h]

variable {ΩD : Set (Tor (ellT (TT).L (TT).mT))} [Fact (S.IsWide ΩD)] {O : StepObjs hG rM F hj hmw' hC ΩD Q U γ B κp c₁₂ C₁₉ a₃ a₅ αb C₁₇}
  {U' : Config N (SequenceAverages.N0 (WalkFamilies.walkSeq S n mw hmw' hC))}
  {v : Form1 N (SequenceAverages.N0 (WalkFamilies.walkSeq S n mw hmw' hC)) ×
    Form2 N (SequenceAverages.N0 (WalkFamilies.walkSeq S n mw hmw' hC)) ×
      Form0 N (SequenceAverages.N0 (WalkFamilies.walkSeq S n mw hmw' hC)) ×
        Form1 N (SequenceAverages.N0 (WalkFamilies.walkSeq S n mw hmw' hC))} {g : ℝ}
  {𝒜 : Set (Form1 N (nn (hS S) S.mT S.k n))} {V : Config N (SequenceAverages.N0 S)} {A' : Form1 N (SequenceAverages.N0 S)}
  {α Bb κ η cζ ts : ℝ} {ϱ : Fin (n + 1) → ℝ} {T : Finset (FinerIdx hj.le)}

/-- **The terms of the operation inside the region of small fields** (`prop:r-potentials`), with the minimal configurations `U_n(A)`. -/
theorem isExponentPart_finer {𝔇 : FinerIdx hj.le → Set (Config N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S))}
    {f : FinerIdx hj.le → Config N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S) → ℂ} {m : MoveNums}
    (hT : ∀ i ∈ T, Cubes.IsConn i.2 ∧ ReadsOn i.dom (f i))
    (h : ∀ A ∈ 𝒜, FinerSetting O U' v g A T 𝔇 f m κ Bb η cζ ϱ)
    (hrow : ∀ A ∈ 𝒜, ContinuousAt (rowsQ S n mw hmw' hC hG O.σ.cset O.σ.bset rM g (Quad.move U' v)) A)
    (h3L : 3 * S.L ≤ S.L ^ mw) (hR8 : 8 ≤ S.R) (hlev : ∀ l, 4 * hS S + 4 ≤ nn (hS S) S.mT S.k l)
    (hκ : 5 * (kappaC + 6) ≤ κ) (hκp : 2 ^ 10 * κ ≤ κp) (hη : 2 * η ≤ m.ts)
    {ℋ : Form1 N (nn (hS S) S.mT S.k n) → Form1 N (SequenceAverages.N0 S)} (hℋ : ∀ A ∈ 𝒜, ∀ ν x, ℋ A ν x ∈ G.lie)
    (hone : ∀ A ∈ 𝒜, ∀ i ∈ T, rangedField O (Quad.move U' v) g A i.hat (univ \ i.hat) (fun _ => 1) = ℋ A)
    {Un : Form1 N (nn (hS S) S.mT S.k n) → Config N (SequenceAverages.N0 S)}
    {u : Form1 N (nn (hS S) S.mT S.k n) → Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ}
    (hu : ∀ A ∈ 𝒜, ∀ x, u A x ∈ G.carrier) (hUn : ∀ A ∈ 𝒜, Un A = (expMul (aC S) (ℋ A) (Quad.move U' v).U).gauge (u A))
    (hmem : ∀ A ∈ 𝒜, ∀ i ∈ T, (Un A, current (aC S) hG (Un A)) ∈ 𝔇 i) :
    IsExponentPart 𝒜 κ (2 ^ 39 * PolymerGrid.D7 * (1 + 3 * cζ) *
        (1 + finerConst m.Λ (finerLam S) m.T ((S.L : ℝ) ^ S.mM / 2)) * (η / m.ts) * ∑ j ∈ T.image Sigma.fst, ϱ j)
      (fun A => ∑ i ∈ T, (f i (Un A, current (aC S) hG (Un A)) -
        f i ((Quad.move U' v).U, current (aC S) (n := SequenceAverages.N0 S) hG (Quad.move U' v).U)))
      fun Y A => finerPot O (Quad.move U' v) g A (Quad.move U' v).U T f hT Y := by
  have hkc : 0 ≤ kappaC := kappaC_pos.le
  have hκ1 : 1 ≤ κp := by linarith only [hκ, hκp, hkc]
  refine ⟨fun A hA => (h A hA).sum_finerPot_eq hκ1 (hℋ A hA) (hone A hA) (hu A hA) (hUn A hA) (hmem A hA),
    fun Y hY A hA => (h A hA).norm_finerPot_le_rate hY hκ hκp hη, fun Y _ => continuousOn_iff_continuous_domRestrict.2 ?_,
    fun Y _ A₁ _ A₂ _ hA => finerPot_congr_data h3L hR8 hlev _ hA _ T f hT⟩
  exact continuous_constituentPot_data (a := fun y : 𝒜 => y.1) (zero_lt_one.trans_le hκ1)
    (fun y _ _ _ => continuousAt_rowsOf (ContinuousAt.comp (x := y) (f := Subtype.val) (hrow y.1 y.2) continuous_subtype_val.continuousAt))
    (fun y c _ _ => (h y.1 y.2).data c.1.1 c.1.2 _ Finset.sdiff_disjoint)
    fun y c _ _ p hp => analyticAt_cauchyConstituent _ fun t ht =>
      (h y.1 y.2).analyticAt c.1.2 Finset.sdiff_disjoint hp ht

/-- **The terms of the operation which meet several layers** (`cor:layer-r-potentials`). -/
theorem isExponentPart_layer {Φ : FinerIdx hj.le → Form1 N (SequenceAverages.N0 S) → ℂ} {lay : FinerIdx hj.le → ℕ}
    (hT : ∀ i ∈ T, Cubes.IsConn i.2 ∧ FormReads i.dom (Φ i))
    (h : ∀ A ∈ 𝒜, ∀ Y, LayerSetting O U' v g A V A' α T Φ lay κ Bb η ts cζ ϱ Y)
    (hrow : ∀ A ∈ 𝒜, ContinuousAt (rowsQ S n mw hmw' hC hG O.σ.cset O.σ.bset rM g (Quad.move U' v)) A)
    (h3L : 3 * S.L ≤ S.L ^ mw) (hR8 : 8 ≤ S.R) (hlev : ∀ l, 4 * hS S + 4 ≤ nn (hS S) S.mT S.k l)
    {ε : Fin (n + 1) → ℝ} (hε0 : ∀ j, 0 ≤ ε j) (hε : ∀ i ∈ T, ((S.L : ℝ) ^ 3 * layerOmega S mw F) ^ (n - lay i - 1) ≤ ε i.1)
    (hκ : 5 * (kappaC + 6) ≤ κ) (hκp : 2 ^ 10 * κ ≤ κp) (hη : 2 * η ≤ ts)
    {ℋ : Form1 N (nn (hS S) S.mT S.k n) → Form1 N (SequenceAverages.N0 S)}
    (hone : ∀ A ∈ 𝒜, ∀ i ∈ T, rangedField O (Quad.move U' v) g A i.hat (univ \ i.hat) (fun _ => 1) = ℋ A) :
    IsExponentPart 𝒜 κ (2 ^ 39 * PolymerGrid.D7 * (1 + 3 * cζ) * (η / ts) *
        ∑ j ∈ T.image Sigma.fst, (S.L : ℝ) ^ (4 * (n - (j : ℕ))) * ε j * ϱ j)
      (fun A => ∑ i ∈ T, (Φ i (ℋ A) - Φ i 0)) fun Y A => layerPot O (Quad.move U' v) g A T Φ hT Y := by
  have hkc : 0 ≤ kappaC := kappaC_pos.le
  have hκ1 : 1 ≤ κp := by linarith only [hκ, hκp, hkc]
  refine ⟨fun A hA => ((h A hA univ).sum_layerPot hκ1).trans (Finset.sum_congr rfl fun i hi => by rw [hone A hA i hi]),
    fun Y hY A hA => (h A hA Y).norm_layerPot_le_rate hY hε0 hε hκ hκp hη, fun Y _ => continuousOn_iff_continuous_domRestrict.2 ?_,
    fun Y _ A₁ _ A₂ _ hA => constituentPot_congr_data h3L hR8 hlev _ hA _ _⟩
  exact continuous_constituentPot_data (a := fun y : 𝒜 => y.1) (zero_lt_one.trans_le hκ1)
    (fun y _ _ _ => continuousAt_rowsOf (ContinuousAt.comp (x := y) (f := Subtype.val) (hrow y.1 y.2) continuous_subtype_val.continuousAt))
    (fun y c _ hY => (h y.1 y.2 Y).data c.1.1 c.1.2 hY)
    fun y c _ hY p hp => analyticAt_cauchyConstituent _ fun t ht => (h y.1 y.2 Y).analyticAt c.1.2 hY hp ht

/-- **The action with the weight** (`prop:weighted-potentials`), with the minimal configurations `U_n(A)`. -/
theorem isExponentPart_weighted {w : Site (SequenceAverages.N0 S) → ℝ} {βw : ℝ}
    (h : ∀ A ∈ 𝒜, ∀ Y, WeightSetting O U' v g A w α βw Bb cζ Y)
    (hrow : ∀ A ∈ 𝒜, ContinuousAt (rowsQ S n mw hmw' hC hG O.σ.cset O.σ.bset rM g (Quad.move U' v)) A)
    (h3L : 3 * S.L ≤ S.L ^ mw) (hR8 : 8 ≤ S.R) (hlev : ∀ l, 4 * hS S + 4 ≤ nn (hS S) S.mT S.k l)
    (hκ : 1 ≤ κ) (hκp : 2 ^ 10 * κ ≤ κp)
    {ℋ : Form1 N (nn (hS S) S.mT S.k n) → Form1 N (SequenceAverages.N0 S)}
    (hone : ∀ A ∈ 𝒜, ∀ i ∈ cubeTerms hj.le, rangedField O (Quad.move U' v) g A i.hat (univ \ i.hat) (fun _ => 1) = ℋ A)
    {Un : Form1 N (nn (hS S) S.mT S.k n) → Config N (SequenceAverages.N0 S)}
    {u : Form1 N (nn (hS S) S.mT S.k n) → Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ}
    (hUn : ∀ A ∈ 𝒜, Un A = (expMul (((SequenceAverages.a0 S : ℝ)) : ℂ) (ℋ A) (Quad.move U' v).U).gauge (u A)) :
    IsExponentPart 𝒜 κ (2 ^ 50 * PolymerGrid.D7 * ((S.L : ℝ) ^ S.mM) ^ 4 * (S.L : ℝ) ^ 8 * βw *
        weightRho S cζ (FieldNums.η₀ hmw' hC F κp C₁₉ Bb) *
          (Real.sqrt N * α + 10 * weightRho S cζ (FieldNums.η₀ hmw' hC F κp C₁₉ Bb)))
      (fun A => -actionW w (Un A) + actionW (n := SequenceAverages.N0 S) w (Quad.move U' v).U)
      fun Y A => weightedPot O (Quad.move U' v) g A w Y := by
  have hκ1 : 1 ≤ κp := by linarith only [hκ, hκp]
  refine ⟨fun A hA => (h A hA univ).sum_weightedPot hκ1 (hone A hA) (hUn A hA), fun Y hY A hA => ?_,
    fun Y _ => continuousOn_iff_continuous_domRestrict.2 ?_,
    fun Y _ A₁ _ A₂ _ hA => weightedPot_congr_data h3L hR8 hlev _ hA w⟩
  · refine ((h A hA Y).norm_weightedPot_le hY (κ' := 4 / 5 * κ + 1) (by linarith only [hκ])
      (by linarith only [hκ, hκp])).trans_eq ?_
    rw [add_sub_cancel_right]
  · exact continuous_constituentPot_data (a := fun y : 𝒜 => y.1) (zero_lt_one.trans_le hκ1)
      (fun y _ _ _ => continuousAt_rowsOf (ContinuousAt.comp (x := y) (f := Subtype.val) (hrow y.1 y.2) continuous_subtype_val.continuousAt))
      (fun y c _ hY => (h y.1 y.2 Y).data c.1.1 c.1.2 hY)
      fun y c _ hY p hp => analyticAt_cauchyConstituent _ fun t _ => (analyticAt_actionW_expMul _ _ _ _).neg

/-- **The boundary terms and the relic terms** (`prop:boundary-potentials`), with the values `b₁ A τ` at the minimal configuration
`U_n(A)` and `b₀ τ` at the background (`boundaryMoveFn_eq_config`, `boundaryMoveFn_zero`). -/
theorem isExponentPart_boundary {ι : Type*} {T : Finset ι} {τ : ι → BoundaryTerm N S n hj.le} {near : ι → Prop} {w : ι → ℝ}
    {d₀ : ℕ} {Nc : Fin (n + 1) → ℝ} {B₀ : ℝ}
    (h : ∀ A ∈ 𝒜, ∀ Y, BoundarySetting O U' v g A V A' α T τ near w d₀ Nc κ B₀ Bb η ts cζ Y)
    (hrow : ∀ A ∈ 𝒜, ContinuousAt (rowsQ S n mw hmw' hC hG O.σ.cset O.σ.bset rM g (Quad.move U' v)) A)
    (h3L : 3 * S.L ≤ S.L ^ mw) (hR8 : 8 ≤ S.R) (hlev : ∀ l, 4 * hS S + 4 ≤ nn (hS S) S.mT S.k l)
    (hκ : 5 * (kappaC + 7) ≤ κ) (hκp : 2 ^ 10 * κ ≤ κp) (hη : 2 * η ≤ ts)
    {ℋ : Form1 N (nn (hS S) S.mT S.k n) → Form1 N (SequenceAverages.N0 S)}
    (hone : ∀ A ∈ 𝒜, ∀ i ∈ T,
      rangedField O (Quad.move U' v) g A (τ i).idx.hat (univ \ (τ i).idx.hat) (fun _ => 1) = ℋ A)
    {b₀ : ι → ℂ} {b₁ : Form1 N (nn (hS S) S.mT S.k n) → ι → ℂ} (h₁ : ∀ A ∈ 𝒜, ∀ i ∈ T, (τ i).Φ (ℋ A) = b₁ A i)
    (h₀ : ∀ i ∈ T, (τ i).Φ 0 = b₀ i) :
    IsExponentPart 𝒜 κ (2 ^ 27 * (1 + 3 * cζ) * (η / ts) *
        (nearFactor S n F d₀ * ∑ i : Fin (n + 1), (S.L : ℝ) ^ (4 * (n - (i : ℕ))) *
          ((S.L : ℝ) ^ 3 * layerOmega S mw F) ^ (n - (i : ℕ) - 1) * Nc i + PolymerGrid.D7 * B₀))
      (fun A => ∑ i ∈ T, (b₁ A i - b₀ i)) fun Y A => boundaryPot O (Quad.move U' v) g A T τ Y := by
  have hkc : 0 ≤ kappaC := kappaC_pos.le
  have hκ1 : 1 ≤ κp := by linarith only [hκ, hκp, hkc]
  refine ⟨fun A hA => (h A hA univ).sum_boundaryPot_eq hκ1 (hone A hA) (h₁ A hA) h₀,
    fun Y hY A hA => (h A hA Y).norm_boundaryPot_le_rate hY hκ hκp hη, fun Y _ => continuousOn_iff_continuous_domRestrict.2 ?_,
    fun Y _ A₁ _ A₂ _ hA => boundaryPot_congr_data h3L hR8 hlev _ hA τ⟩
  exact continuous_reachPot_data (a := fun y : 𝒜 => y.1) (zero_lt_one.trans_le hκ1)
    (fun y _ _ _ => continuousAt_rowsOf (ContinuousAt.comp (x := y) (f := Subtype.val) (hrow y.1 y.2) continuous_subtype_val.continuousAt))
    (fun y c hc hY => (h y.1 y.2 Y).data c.1 (Finset.mem_sigma.1 hc).1 hY)
    fun y c hc hY p hp => analyticAt_cauchyConstituent _ fun t ht => (h y.1 y.2 Y).analyticAt (Finset.mem_sigma.1 hc).1 hY hp ht

end CoreLean.WilsonLoop

end
