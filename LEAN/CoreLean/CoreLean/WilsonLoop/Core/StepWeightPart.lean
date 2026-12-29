module

public import CoreLean.CubeField6
public import CoreLean.LAIII31
public import CoreLean.LayerBonds
public import CoreLean.LPV1b
public import CoreLean.RegularOn
public import CoreLean.WilsonLoop.Core.StepWalkField

@[expose] public section

/-!
# The weight at the background of a step

`prop:weighted-potentials` (Core, `BALABAN_CORE.tex`) at the background of a step: the part `-A(w, U_n(A)) + A(w, U_{n+1})` of the exponent, for a
weight `w` which vanishes at the sites with a plaquette outside the support, is a sum of potentials (`IsExponentPart`).

* `plaq_le_oldScale`: a field which is regular on the support has `|U(∂p) - 1| ≤ L² α (a₀/a_i)²` at the plaquettes of the support at the sites of the scale `i`.
* `actionW_congr_of_weight`: the weighted action reads the field at the plaquettes where the weight does not vanish.
* `StepWalkField.isExponentPart_weight`: the part of the exponent.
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

/-- The weighted action reads the field at the plaquettes at which the weight does not vanish. -/
theorem actionW_congr_of_weight {m : ℕ} [NeZero m] {w : Site m → ℝ} {W : Set (Site m)} (hw : ∀ x, w x ≠ 0 → ∀ μ ν, μ ≠ ν → PlaqIn W μ ν x)
    {U V : Config N m} (h : ∀ μ x, x ∈ SequenceOperators.bondsOf W μ → U μ x = V μ x) : actionW w U = actionW w V := by
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => ?_
  split_ifs with hμν
  · rcases eq_or_ne (w x) 0 with h0 | h0
    · rw [h0, Complex.ofReal_zero, zero_mul, zero_mul]
    · unfold actionTerm
      rw [plaq_congr_in h (hw x h0 μ ν hμν.ne)]
  · rfl

/-- **The plaquettes of a regular field at the sites of the scale `i` of the old sequence**: the corners lie in `Ω_{i-1}`. -/
theorem plaq_le_oldScale {S : SeqDom} {n mw : ℕ} (hmw' : mw ≤ (oldSeq S n).mM) (hC : RetainedBaseCells (oldSeq S n) mw) (hnk : n ≤ S.k)
    (hRM : 2 * S.L ≤ S.R * S.L ^ S.mM) {W : Set (Site (SequenceAverages.N0 S))} {U : Config N (SequenceAverages.N0 S)} {α : ℝ} (hα : 0 ≤ α)
    (hU : RetainedBaseFieldBounds (S := S) hG W U α) {x : Site (SequenceAverages.N0 S)} {μ ν : Fin 4} (hμν : μ ≠ ν) (hp : PlaqIn W μ ν x) :
    hs (((plaq U μ ν x : Matˣ) : Mat) - 1) ≤
      (S.L : ℝ) ^ 2 * α * (SequenceAverages.a0 S / sp S.L S.k (oldScale S n mw hmw' hC x)) ^ 2 := by
  obtain ⟨hx, hi⟩ := mem_Omega_sc_walk S n mw hmw' hC x
  change S.ef x ∈ S.Ω (oldScale S n mw hmw' hC x) at hx
  change oldScale S n mw hmw' hC x ≤ n at hi
  generalize oldScale S n mw hmw' hC x = i at hx hi ⊢
  have ha0 := SequenceAverages.a0_pos S
  have hL1 : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have hsp : ∀ j, sp S.L S.k j = (S.L : ℝ) ^ j * SequenceAverages.a0 S := fun j => rfl
  have ha : SequenceAverages.a0 S ≤ 3 / 2 * sp S.L S.k i := by
    rw [hsp]
    have h1 := mul_le_mul_of_nonneg_right (one_le_pow₀ hL1 : (1 : ℝ) ≤ (S.L : ℝ) ^ i) ha0.le
    linarith only [h1, ha0]
  have hc : ∀ y, dist (S.ef y) (S.ef x) ≤ SequenceAverages.a0 S → S.ef y ∈ S.Ω (i - 1) := fun y hy =>
    S.layer_bonds_i_two hRM (hi.trans hnk) hx (hy.trans ha)
  have h1 := (hU (i - 1) ((Nat.sub_le _ _).trans (hi.trans hnk))).1 μ ν x
    ⟨⟨hp.1, hc x (by rw [dist_self]; exact ha0.le)⟩, ⟨hp.2.1, hc _ (dist_ef_add_unit S x μ)⟩, ⟨hp.2.2.1, hc _ (dist_ef_add_unit S x ν)⟩,
      hp.2.2.2, hc _ (dist_ef_diag S x hμν)⟩
  refine h1.trans ?_
  have hpos : ∀ j, 0 < sp S.L S.k j := fun j => Lattices.sp_pos S.Lpos j
  have h2 : SequenceAverages.a0 S / sp S.L S.k (i - 1) ≤ S.L * (SequenceAverages.a0 S / sp S.L S.k i) := by
    rw [← mul_div_assoc, div_le_div_iff₀ (hpos _) (hpos _), mul_comm (S.L : ℝ), mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ ha0.le
    rw [hsp, hsp, ← mul_assoc, ← pow_succ']
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hL1 (by omega)) ha0.le
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (div_nonneg ha0.le (hpos _).le) h2 2) hα).trans (le_of_eq ?_)
  ring

section Setting

variable {R₀ : SeqDom} {P₀ : DerivedConstants hG R₀.L} {ν : SettingNumbers} {κ mm aV0 aV1 B₃ εBF cloc : ℝ} {k n mM : ℕ}
  {𝒢 : StepGeometry hG R₀ P₀ ν κ mm aV0 aV1 B₃ εBF cloc k n mM} {rM : ℝ} {F : WalkNums} {hj : n < 𝒢.S.k} {mw : ℕ}
  {hmw' : mw ≤ (oldSeq 𝒢.S n).mM} {hC : RetainedBaseCells (oldSeq 𝒢.S n) mw} {γ B κp c₁₂ C₁₉ a₃ a₅ αb C₁₇ : ℝ}
  {O : StepObjs hG rM F hj hmw' hC 𝒢.ΩD 𝒢.Q 𝒢.D.U γ B κp c₁₂ C₁₉ a₃ a₅ αb C₁₇} {g : ℝ} {𝒜 : Set 𝒢.Fld} {Bb ε : ℝ}
  {ℋ : 𝒢.Fld → Form1 N (SequenceAverages.N0 𝒢.S)}

/-- **The weight at the background of a step** (`prop:weighted-potentials`): for a weight `w` which vanishes at the sites with a plaquette outside the
support, with `|w| ≤ (n - i + 1) β̄` at the sites of the scale `i`, and for configurations `V(A)` which are gauge transforms of `e^{ia₀𝓗(A)}U` on the
support, the function `-A(w, V(A)) + A(w, U)` is a sum of potentials. -/
theorem StepWalkField.isExponentPart_weight (h : StepWalkField O g 𝒜 Bb ε ℋ) {m₁ R₁ : ℕ} {CS δ₀ : ℝ}
    (hsz : StepSizes 𝒢.S n mw hmw' hC (F.δ / 4) m₁ R₁ CS δ₀) (hC₁₉ : 0 ≤ C₁₉) (hβ : 0 ≤ F.β) (hL : 9 ≤ 𝒢.S.L) (hR : 8 ≤ 𝒢.S.R) {κ' : ℝ}
    (hκ : 1 ≤ κ') (hκp : 2 ^ 10 * κ' ≤ κp) {cζ : ℝ} (hcζ : 0 ≤ cζ)
    (hζ : ∀ (k : Fin 4 → Fin (StepCubes.stepQ 𝒢.S n)) X, ZetaBounds 𝒢.S X n cζ (StepCubes.stepZeta 𝒢.S n k)) {α : ℝ} (hα0 : 0 ≤ α)
    (hU : RetainedBaseFieldBounds (S := 𝒢.S) hG 𝒢.W 𝒢.D.U α) (hα : Real.sqrt N * ((𝒢.S.L : ℝ) ^ 2 * α) ≤ 1 / 512)
    (hsm : (2 + cζ) * (1 / 5 * (𝒢.S.L : ℝ) ^ 2 * FieldNums.η₀ hmw' hC F κp C₁₉ Bb) ≤ 1 / 512)
    {w : Site (SequenceAverages.N0 𝒢.S) → ℝ} {βw : ℝ} (hβw : 0 ≤ βw) (hw : ∀ x, |w x| ≤ ((n - oldScale 𝒢.S n mw hmw' hC x : ℕ) + 1) * βw)
    (hwW : ∀ x, w x ≠ 0 → ∀ μ ν, μ ≠ ν → PlaqIn 𝒢.W μ ν x) {V : 𝒢.Fld → Config N (SequenceAverages.N0 𝒢.S)}
    (hV : ∀ A ∈ 𝒜, ∃ u : Site (SequenceAverages.N0 𝒢.S) → Matˣ,
      ∀ μ x, x ∈ SequenceOperators.bondsOf 𝒢.W μ → V A μ x = (expMul (aC 𝒢.S) (ℋ A) 𝒢.D.U).gauge u μ x) :
    IsExponentPart 𝒜 κ' (2 ^ 50 * PolymerGrid.D7 * ((𝒢.S.L : ℝ) ^ 𝒢.S.mM) ^ 4 * (𝒢.S.L : ℝ) ^ 8 * βw *
        weightRho 𝒢.S cζ (FieldNums.η₀ hmw' hC F κp C₁₉ Bb) *
          (Real.sqrt N * ((𝒢.S.L : ℝ) ^ 2 * α) + 10 * weightRho 𝒢.S cζ (FieldNums.η₀ hmw' hC F κp C₁₉ Bb)))
      (fun A => -actionW w (V A) + actionW w 𝒢.D.U)
      fun Y A => weightedPot O (Quad.move 𝒢.D.U (bgV hG (WalkFamilies.walkSeq 𝒢.S n mw hmw' hC) 𝒢.D.U)) g A w Y := by
  have hset : ∀ A ∈ 𝒜, ∀ Y, WeightSetting O 𝒢.D.U (bgV hG (WalkFamilies.walkSeq 𝒢.S n mw hmw' hC) 𝒢.D.U) g A w ((𝒢.S.L : ℝ) ^ 2 * α) βw Bb cζ Y :=
    fun A hA Y =>
    { data := fun i _ _ => StepObjs.fieldData_background O (h.rows A hA) Finset.sdiff_disjoint
      nums := StepObjs.fieldNums_background O hsz hC₁₉ hβ hL (h.rows_le A hA)
      Lω := layerOmega_eq_walkSeq 𝒢.S n mw hmw' hC F ▸ hsz.exp4
      Ad_le := fun i _ _ x _ _ μ Z => by
        rw [O.bg.conf, SmallPlaquettes.norm_Ad_unitary G (𝒢.D.U_G μ x)]
        linarith only [norm_nonneg Z]
      plaq_le := fun i _ _ x hx hwx μ ν hμν => by
        rw [O.bg.conf, ← (Finset.mem_filter.1 hx).2.1]
        exact plaq_le_oldScale hmw' hC hj.le hsz.RM2 hα0 hU hμν (hwW x hwx μ ν hμν)
      w_le := fun i _ _ x hx => by
        have h1 := hw x
        rwa [(Finset.mem_filter.1 hx).2.1] at h1
      α_nonneg := by positivity
      α_le := hα
      βw_nonneg := hβw
      small := hsm
      cζ_nonneg := hcζ
      zeta := hζ }
  choose! u hu using hV
  have hP := isExponentPart_weighted hset h.cont hsz.threeL hR hsz.lev hκ hκp (fun A hA i _ => h.one A hA i.hat)
    (Un := fun A => (expMul (((SequenceAverages.a0 𝒢.S : ℝ)) : ℂ) (ℋ A)
      (Quad.move 𝒢.D.U (bgV hG (WalkFamilies.walkSeq 𝒢.S n mw hmw' hC) 𝒢.D.U)).U).gauge (u A)) (fun _ _ => rfl)
  have hE : ∀ A ∈ 𝒜, actionW w ((expMul (((SequenceAverages.a0 𝒢.S : ℝ)) : ℂ) (ℋ A)
      (Quad.move 𝒢.D.U (bgV hG (WalkFamilies.walkSeq 𝒢.S n mw hmw' hC) 𝒢.D.U)).U).gauge (u A)) = actionW w (V A) := fun A hA =>
    (congrArg (fun U : Config N (SequenceAverages.N0 𝒢.S) => actionW w ((expMul (((SequenceAverages.a0 𝒢.S : ℝ)) : ℂ) (ℋ A) U).gauge (u A)))
      O.bg.conf).trans (actionW_congr_of_weight hwW (hu A hA)).symm
  exact ⟨fun A hA => (hP.sum A hA).trans (congrArg₂ (fun a b : ℂ => -a + b) (hE A hA)
    (congrArg (fun U : Config N (SequenceAverages.N0 𝒢.S) => actionW w U) O.bg.conf)), hP.bound, hP.cont, hP.congr⟩

end Setting

end CoreLean.WilsonLoop

end
