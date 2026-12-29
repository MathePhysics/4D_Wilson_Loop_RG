module

public import CoreLean.WilsonLoop.Core.StepWeightPart

@[expose] public section

/-!
# The terms of the operation and the boundary terms at the background of a step

The remaining parts of the exponent of the inner integral (`prop:inner-exponent`, Core, `BALABAN_CORE.tex`) at the background of a step, for the
configurations `V(A)` which are gauge transforms of `e^{ia₀𝓗(A)}U` on the support: the hypotheses on the field are those of `StepWalkField`, and only
the hypotheses (c) to (e) of the proposition on the terms remain.

* `StepWalkField.isExponentPart_finer`: the terms with a domain in the last layer (`prop:r-potentials`).
* `StepWalkField.isExponentPart_layer`: the terms which meet several layers (`cor:layer-r-potentials`).
* `StepWalkField.isExponentPart_boundary`: the boundary terms and the relic terms (`prop:boundary-potentials`).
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

variable {hG : G.LieInput} {R₀ : SeqDom} {P₀ : DerivedConstants hG R₀.L} {ν : SettingNumbers} {κ mm aV0 aV1 B₃ εBF cloc : ℝ} {k n mM : ℕ}
  {𝒢 : StepGeometry hG R₀ P₀ ν κ mm aV0 aV1 B₃ εBF cloc k n mM} {rM : ℝ} {F : WalkNums} {hj : n < 𝒢.S.k} {mw : ℕ}
  {hmw' : mw ≤ (oldSeq 𝒢.S n).mM} {hC : RetainedBaseCells (oldSeq 𝒢.S n) mw} {γ B κp c₁₂ C₁₉ a₃ a₅ αb C₁₇ : ℝ}
  {O : StepObjs hG rM F hj hmw' hC 𝒢.ΩD 𝒢.Q 𝒢.D.U γ B κp c₁₂ C₁₉ a₃ a₅ αb C₁₇} {g : ℝ} {𝒜 : Set 𝒢.Fld} {Bb ε : ℝ}
  {ℋ : 𝒢.Fld → Form1 N (SequenceAverages.N0 𝒢.S)}

/-- Two pairs are the same pair on the domain `X`: the configurations agree on its bonds and the forms on its interior bonds. -/
def SamePair (S : SeqDom) (X : Set (Tor (ellT S.L S.mT))) (q q' : Config N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S)) : Prop :=
  (∀ μ, ∀ x ∈ SequenceOperators.bondsOf (fineSet S X) μ, q.1 μ x = q'.1 μ x) ∧ ∀ μ x, IsInteriorBond S (fineSet S X) μ x → q.2 μ x = q'.2 μ x

/-- Two configurations which agree on the bonds of a domain have, with their currents, the same pair there. -/
theorem samePair_current (hG : G.LieInput) {S : SeqDom} {X : Set (Tor (ellT S.L S.mT))} {U U' : Config N (SequenceAverages.N0 S)}
    (h : ∀ μ, ∀ x ∈ SequenceOperators.bondsOf (fineSet S X) μ, U μ x = U' μ x) : SamePair S X (U, current (aC S) hG U) (U', current (aC S) hG U') :=
  ⟨h, fun _ _ hx => current_congr_interior hG h hx⟩

/-- `L³ω_M ≤ 1` from `L⁴ω_M ≤ ½`. -/
theorem cube_layerOmega_le {S : SeqDom} {F : WalkNums} (h :
    (S.L : ℝ) ^ 4 * layerOmega S F ≤ 1 / 2) :
    (S.L : ℝ) ^ 3 * layerOmega S F ≤ 1 := by
  have hL : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have h1 := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hL (by norm_num : 3 ≤ 4))
    (Real.exp_pos _).le (a := layerOmega S F)
  exact h1.trans (h.trans (by norm_num))

/-- A configuration is the pair of itself and the form `0`. -/
theorem pairOver_zero {S : SeqDom} {n mw : ℕ} {hmw' : mw ≤ (oldSeq S n).mM} {hC : RetainedBaseCells (oldSeq S n) mw}
    (U : Config N (SequenceAverages.N0 S)) (X : Set (Site (SequenceAverages.N0 S))) :
    PairOver (n := n) (mw := mw) (hmw' := hmw') (hC := hC) U U 0 0 X where
  eq μ y _ _ := by
    have h5 : expU (0 : Mat) = 1 := Units.ext (by rw [expU_val, NormedSpace.exp_zero, Units.val_one])
    rw [show (0 : Form1 N (SequenceAverages.N0 S)) μ y = 0 from rfl, smul_zero, smul_zero, h5, one_mul]
  sup μ y _ _ := by rw [show (0 : Form1 N (SequenceAverages.N0 S)) μ y = 0 from rfl, norm_zero, mul_zero]
  grad μ κ y _ _ _ _ := by
    have hA : ∀ W : Matˣ, Ad W (0 : Mat) = 0 := fun W => map_zero (RelativeAverage.AdL W)
    simp [Dfw, hA]

/-- **The terms with a domain in the last layer, at the background of a step** (`prop:r-potentials`). The sets `𝔇` are conditions on the pairs on the
domains, which hold for the configurations `V(A)` with their currents. -/
theorem StepWalkField.isExponentPart_finer (h : StepWalkField O g 𝒜 Bb ε ℋ) (hsimple : G.IsSimple) {m₁ R₁ : ℕ} {CS δ₀ : ℝ}
    (hsz : StepSizes 𝒢.S n mw hmw' hC (F.δ / 4) m₁ R₁ CS δ₀) (hC₁₉ : 0 ≤ C₁₉) (hβ : 0 ≤ F.β) (hβ1 : F.β ≤ 1) (hL : 9 ≤ 𝒢.S.L) (hR : 8 ≤ 𝒢.S.R)
    {κ' : ℝ} (hκ : 5 * (kappaC + 6) ≤ κ') (hκp : 2 ^ 10 * κ' ≤ κp) {cζ : ℝ} (hcζ : 0 ≤ cζ)
    (hζ : ∀ (k : Fin 4 → Fin (StepCubes.stepQ 𝒢.S n)) X, ZetaBounds 𝒢.S X n cζ (StepCubes.stepZeta 𝒢.S n k)) {m : MoveNums} (hm : m.Good) {η : ℝ}
    (hη0 : 0 < η) (hη : 2 * η ≤ m.ts) (hη₀ : FieldNums.η₀ hmw' hC F κp C₁₉ Bb ≤ η) {T : Finset (FinerIdx hj.le)}
    {𝔇 : FinerIdx hj.le → Set (Config N (SequenceAverages.N0 𝒢.S) × Form1 N (SequenceAverages.N0 𝒢.S))}
    {f : FinerIdx hj.le → Config N (SequenceAverages.N0 𝒢.S) × Form1 N (SequenceAverages.N0 𝒢.S) → ℂ} {ϱ : Fin (n + 1) → ℝ} (hϱ : ∀ j, 0 ≤ ϱ j)
    (hterm : ∀ i ∈ T, FinerTerm (S := 𝒢.S) hG 𝒢.D.U F.β m i (𝔇 i) (f i) (ϱ i.1 * Real.exp (-(κ' * i.size))))
    (h𝔇 : ∀ i ∈ T, ∀ q q', SamePair 𝒢.S i.dom q q' → q ∈ 𝔇 i → q' ∈ 𝔇 i) (hW : ∀ i ∈ T, fineSet 𝒢.S i.dom ⊆ 𝒢.W)
    {V : 𝒢.Fld → Config N (SequenceAverages.N0 𝒢.S)}
    (hV : ∀ A ∈ 𝒜, ∃ u : Site (SequenceAverages.N0 𝒢.S) → Matˣ, (∀ x, u x ∈ G.carrier) ∧
      ∀ μ x, x ∈ SequenceOperators.bondsOf 𝒢.W μ → V A μ x = (expMul (aC 𝒢.S) (ℋ A) 𝒢.D.U).gauge u μ x)
    (hmem : ∀ A ∈ 𝒜, ∀ i ∈ T, (V A, current (aC 𝒢.S) hG (V A)) ∈ 𝔇 i) :
    IsExponentPart 𝒜 κ' (2 ^ 39 * PolymerGrid.D7 * (1 + 3 * cζ) *
        (1 + finerConst m.Λ (finerLam 𝒢.S) m.T ((𝒢.S.L : ℝ) ^ 𝒢.S.mM / 2)) * (η / m.ts) * ∑ j ∈ T.image Sigma.fst, ϱ j)
      (fun A => ∑ i ∈ T, (f i (V A, current (aC 𝒢.S) hG (V A)) - f i (𝒢.D.U, current (aC 𝒢.S) hG 𝒢.D.U)))
      fun Y A => finerPot O (Quad.move 𝒢.D.U (bgV hG (WalkFamilies.walkSeq 𝒢.S n mw hmw' hC) 𝒢.D.U)) g A
        (Quad.move 𝒢.D.U (bgV hG (WalkFamilies.walkSeq 𝒢.S n mw hmw' hC) 𝒢.D.U)).U T f (fun i hi => ⟨(hterm i hi).isConn, (hterm i hi).reads⟩) Y := by
  choose! u hu hVu using hV
  have hsame : ∀ A ∈ 𝒜, ∀ i ∈ T, SamePair 𝒢.S i.dom (V A, current (aC 𝒢.S) hG (V A))
      ((expMul (aC 𝒢.S) (ℋ A) 𝒢.D.U).gauge (u A), current (aC 𝒢.S) hG ((expMul (aC 𝒢.S) (ℋ A) 𝒢.D.U).gauge (u A))) := fun A hA i hi =>
    samePair_current hG fun μ x hx => hVu A hA μ x ⟨hW i hi hx.1, hW i hi hx.2⟩
  have hset : ∀ A ∈ 𝒜, FinerSetting O 𝒢.D.U (bgV hG (WalkFamilies.walkSeq 𝒢.S n mw hmw' hC) 𝒢.D.U) g A T 𝔇 f m κ' Bb η cζ ϱ := fun A hA =>
    { simple := hsimple
      data := fun i _ Z hZ => StepObjs.fieldData_background O (h.rows A hA) hZ
      nums := StepObjs.fieldNums_background O hsz hC₁₉ hβ hL (h.rows_le A hA)
      real := fun μ x => by rw [O.bg.conf]; exact 𝒢.D.U_G μ x
      β_le := hβ1
      good := hm
      term := fun i hi => by rw [O.bg.conf]; exact hterm i hi
      ϱ_nonneg := hϱ
      η_pos := hη0
      η_lt := by linarith only [hη, hη0]
      η₀_le := hη₀
      cζ_nonneg := hcζ
      zeta := hζ }
  have hT : ∀ i ∈ T, Cubes.IsConn i.2 ∧ ReadsOn i.dom (f i) := fun i hi => ⟨(hterm i hi).isConn, (hterm i hi).reads⟩
  have hP := WilsonLoop.isExponentPart_finer (O := O) hT hset h.cont hsz.threeL hR hsz.lev hκ hκp hη h.lie (fun A hA i _ => h.one A hA i.hat) hu
    (Un := fun A => (expMul (aC 𝒢.S) (ℋ A) (Quad.move 𝒢.D.U (bgV hG (WalkFamilies.walkSeq 𝒢.S n mw hmw' hC) 𝒢.D.U)).U).gauge (u A)) (fun _ _ => rfl)
    (fun A hA i hi => Eq.mp (congrArg (fun U : Config N (SequenceAverages.N0 𝒢.S) => ((expMul (aC 𝒢.S) (ℋ A) U).gauge (u A),
      current (aC 𝒢.S) hG ((expMul (aC 𝒢.S) (ℋ A) U).gauge (u A))) ∈ 𝔇 i) O.bg.conf.symm) (h𝔇 i hi _ _ (hsame A hA i hi) (hmem A hA i hi)))
  have hE : ∀ A ∈ 𝒜, ∀ i ∈ T, f i ((expMul (aC 𝒢.S) (ℋ A) (Quad.move 𝒢.D.U (bgV hG (WalkFamilies.walkSeq 𝒢.S n mw hmw' hC) 𝒢.D.U)).U).gauge (u A),
      current (aC 𝒢.S) hG ((expMul (aC 𝒢.S) (ℋ A) (Quad.move 𝒢.D.U (bgV hG (WalkFamilies.walkSeq 𝒢.S n mw hmw' hC) 𝒢.D.U)).U).gauge (u A))) =
        f i (V A, current (aC 𝒢.S) hG (V A)) := fun A hA i hi =>
    (congrArg (fun U : Config N (SequenceAverages.N0 𝒢.S) => f i ((expMul (aC 𝒢.S) (ℋ A) U).gauge (u A),
      current (aC 𝒢.S) hG ((expMul (aC 𝒢.S) (ℋ A) U).gauge (u A)))) O.bg.conf).trans
      ((hterm i hi).reads _ _ (hsame A hA i hi).1 (hsame A hA i hi).2).symm
  exact ⟨fun A hA => (hP.sum A hA).trans (Finset.sum_congr rfl fun i hi => congrArg₂ (fun a b : ℂ => a - b) (hE A hA i hi)
    (congrArg (fun U : Config N (SequenceAverages.N0 𝒢.S) => f i (U, current (aC 𝒢.S) hG U)) O.bg.conf)), hP.bound, hP.cont, hP.congr⟩

/-- **The terms which meet several layers, at the background of a step** (`cor:layer-r-potentials`): `Φ_i` is a function of the form, which is `b₁` at
the form of the fluctuation and `b₀` at zero. -/
theorem StepWalkField.isExponentPart_layer (h : StepWalkField O g 𝒜 Bb ε ℋ) {m₁ R₁ : ℕ} {CS δ₀ : ℝ}
    (hsz : StepSizes 𝒢.S n mw hmw' hC (F.δ / 4) m₁ R₁ CS δ₀) (hC₁₉ : 0 ≤ C₁₉) (hβ : 0 ≤ F.β) (hβ1 : F.β ≤ 1) (hL : 11 ≤ 𝒢.S.L) (hR : 8 ≤ 𝒢.S.R)
    {κ' : ℝ} (hκ : 5 * (kappaC + 6) ≤ κ') (hκp : 2 ^ 10 * κ' ≤ κp) {cζ : ℝ} (hcζ : 0 ≤ cζ)
    (hζ : ∀ (k : Fin 4 → Fin (StepCubes.stepQ 𝒢.S n)) X, ZetaBounds 𝒢.S X n cζ (StepCubes.stepZeta 𝒢.S n k)) {ts η : ℝ}
    (hη0 : 0 < η) (hη : 2 * η ≤ ts) (hη₀ : 2 * (𝒢.S.L : ℝ) ^ 3 * FieldNums.η₀ hmw' hC F κp C₁₉ Bb ≤ η) {T : Finset (FinerIdx hj.le)}
    {Φ : FinerIdx hj.le → Form1 N (SequenceAverages.N0 𝒢.S) → ℂ} {lay : FinerIdx hj.le → ℕ} {ϱ : Fin (n + 1) → ℝ} (hϱ : ∀ j, 0 ≤ ϱ j)
    (hlay : ∀ i ∈ T, lay i ≤ n ∧ ∀ x ∈ fineSet 𝒢.S i.dom, oldScale 𝒢.S n mw hmw' hC x ≤ lay i) (hconn : ∀ i ∈ T, Cubes.IsConn i.2)
    (hreads : ∀ i ∈ T, FormReads i.dom (Φ i)) (hterm : ∀ i ∈ T, FormFam hG 𝒢.S i.dom n F.β 𝒢.D.U ts (Φ i) (ϱ i.1 * Real.exp (-(κ' * i.size))))
    {ε' : Fin (n + 1) → ℝ} (hε0 : ∀ j, 0 ≤ ε' j) (hε : ∀ i ∈ T, ((𝒢.S.L : ℝ) ^ 3 * layerOmega 𝒢.S F)
        ^ (n - lay i - 1) ≤ ε' i.1)
    {b₀ : FinerIdx hj.le → ℂ} {b₁ : 𝒢.Fld → FinerIdx hj.le → ℂ} (h₁ : ∀ A ∈ 𝒜, ∀ i ∈ T, Φ i (ℋ A) = b₁ A i) (h₀ : ∀ i ∈ T, Φ i 0 = b₀ i) :
    IsExponentPart 𝒜 κ' (2 ^ 39 * PolymerGrid.D7 * (1 + 3 * cζ) * (η / ts) *
        ∑ j ∈ T.image Sigma.fst, (𝒢.S.L : ℝ) ^ (4 * (n - (j : ℕ))) * ε' j * ϱ j) (fun A => ∑ i ∈ T, (b₁ A i - b₀ i))
      fun Y A => layerPot O (Quad.move 𝒢.D.U (bgV hG (WalkFamilies.walkSeq 𝒢.S n mw hmw' hC) 𝒢.D.U)) g A T Φ (fun i hi => ⟨hconn i hi, hreads i hi⟩) Y := by
  have hset : ∀ A ∈ 𝒜, ∀ Y, LayerSetting O 𝒢.D.U (bgV hG (WalkFamilies.walkSeq 𝒢.S n mw hmw' hC) 𝒢.D.U) g A 𝒢.D.U 0 0 T Φ lay κ' Bb η ts cζ ϱ Y :=
    fun A hA Y =>
    { data := fun i _ _ => StepObjs.fieldData_background O (h.rows A hA) Finset.sdiff_disjoint
      nums := StepObjs.fieldNums_background O hsz hC₁₉ hβ (by omega) (h.rows_le A hA)
      L11 := hL
      β_le := hβ1
      Lω := cube_layerOmega_le (layerOmega_eq_walkSeq 𝒢.S n mw hmw' hC F ▸ hsz.exp4)
      V_mem := 𝒢.D.U_G
      α_nonneg := le_rfl
      α_le := by rw [mul_zero]; exact zero_le_one
      pair := fun i hi => by rw [O.bg.conf]; exact pairOver_zero _ _
      lay_le := fun i hi => (hlay i hi).1
      layer := fun i hi => (hlay i hi).2
      isConn := hconn
      reads := hreads
      term := hterm
      ϱ_nonneg := hϱ
      η_pos := hη0
      η_lt := by linarith only [hη, hη0]
      η₀_le := hη₀
      cζ_nonneg := hcζ
      zeta := hζ }
  have hP := WilsonLoop.isExponentPart_layer (O := O) (fun i hi => ⟨hconn i hi, hreads i hi⟩) hset h.cont hsz.threeL hR hsz.lev hε0 hε hκ hκp hη
    (fun A hA i _ => h.one A hA i.hat)
  exact ⟨fun A hA => (hP.sum A hA).trans (Finset.sum_congr rfl fun i hi => by rw [h₁ A hA i hi, h₀ i hi]), hP.bound, hP.cont, hP.congr⟩

/-- **The boundary terms and the relic terms, at the background of a step** (`prop:boundary-potentials`): `Φ_τ` is a function of the form, which is `b₁`
at the form of the fluctuation and `b₀` at zero. -/
theorem StepWalkField.isExponentPart_boundary (h : StepWalkField O g 𝒜 Bb ε ℋ) {m₁ R₁ : ℕ} {CS δ₀ : ℝ}
    (hsz : StepSizes 𝒢.S n mw hmw' hC (F.δ / 4) m₁ R₁ CS δ₀) (hC₁₉ : 0 ≤ C₁₉) (hβ : 0 ≤ F.β) (hβ1 : F.β ≤ 1) (hL : 11 ≤ 𝒢.S.L) (hR : 8 ≤ 𝒢.S.R)
    {κ' : ℝ} (hκ : 5 * (kappaC + 7) ≤ κ') (hκp : 2 ^ 10 * κ' ≤ κp) {cζ : ℝ} (hcζ : 0 ≤ cζ)
    (hζ : ∀ (k : Fin 4 → Fin (StepCubes.stepQ 𝒢.S n)) X, ZetaBounds 𝒢.S X n cζ (StepCubes.stepZeta 𝒢.S n k)) {ts η : ℝ}
    (hη0 : 0 < η) (hη : 2 * η ≤ ts) (hη₀ : 2 * (𝒢.S.L : ℝ) ^ 3 * FieldNums.η₀ hmw' hC F κp C₁₉ Bb ≤ η)
    {ι : Type*} {T : Finset ι} {τ : ι → BoundaryTerm N 𝒢.S n hj.le} {near : ι → Prop} {w : ι → ℝ} {d₀ : ℕ} {Nc : Fin (n + 1) → ℝ} {B₀ : ℝ}
    (hlay : ∀ i ∈ T, ∀ x ∈ fineSet 𝒢.S (τ i).dom, oldScale 𝒢.S n mw hmw' hC x ≤ (τ i).lay)
    (hterm : ∀ i ∈ T, GuardedFam hG 𝒢.S (τ i).dom (τ i).inner n F.β 𝒢.D.U ts (nearFactor 𝒢.S n F d₀) (τ i).Φ (w i * Real.exp (-(κ' * (τ i).idx.size))))
    (hw : ∀ i ∈ T, 0 ≤ w i) (hd₀ : 0 < d₀)
    (hball : ∀ x, ∀ z ∈ 𝒢.S.Ω (n + 1), dist x z < ((d₀ + 𝒢.S.L ^ n : ℕ) : ℝ) * eta 𝒢.S.L 𝒢.S.k → x ∈ 𝒢.S.Ω n)
    (hnear : ∀ i ∈ T, near i → ∀ x ∈ fineSet 𝒢.S (τ i).dom, ∀ z ∈ 𝒢.S.Ω (n + 1),
      ((d₀ + 2 * 𝒢.S.L ^ n : ℕ) : ℝ) * eta 𝒢.S.L 𝒢.S.k ≤ dist (𝒢.S.ef x) z)
    (hinner : ∀ i ∈ T, ∀ x ∈ fineSet 𝒢.S (τ i).inner, ∀ z ∈ 𝒢.S.Ω (n + 1),
      ((d₀ + 2 * 𝒢.S.L ^ n : ℕ) : ℝ) * eta 𝒢.S.L 𝒢.S.k ≤ dist (𝒢.S.ef x) z)
    (hcount : ∀ (i : Fin (n + 1)) (Δ : (FinerIdx.grid hj.le i).Idx),
      ∑ t ∈ T.filter near with max (τ t).lay (τ t).idx.1 = (i : ℕ) ∧
        Δ ∈ CubeGrid.cover (FinerIdx.grid hj.le (τ t).idx.1) (FinerIdx.grid hj.le i) (τ t).idx.2,
          w t * Real.exp (-((kappaC + 1) * (τ t).idx.size)) ≤ Nc i)
    (hfar : ∀ i ∈ T, ¬ near i → 6 * (𝒢.S.L : ℝ) ^ (n + 1 - ((τ i).idx.1 : ℕ)) ≤ (τ i).idx.size)
    (hinj : ∀ i ∈ T, ∀ i' ∈ T, ¬ near i → ¬ near i' → (τ i).idx = (τ i').idx → i = i') (hB : ∀ i ∈ T, ¬ near i → w i ≤ B₀) (hB₀ : 0 ≤ B₀)
    {b₀ : ι → ℂ} {b₁ : 𝒢.Fld → ι → ℂ} (h₁ : ∀ A ∈ 𝒜, ∀ i ∈ T, (τ i).Φ (ℋ A) = b₁ A i) (h₀ : ∀ i ∈ T, (τ i).Φ 0 = b₀ i) :
    IsExponentPart 𝒜 κ' (2 ^ 27 * (1 + 3 * cζ) * (η / ts) *
        (nearFactor 𝒢.S n F d₀ * ∑ i : Fin (n + 1), (𝒢.S.L : ℝ) ^ (4 * (n - (i : ℕ))) *
          ((𝒢.S.L : ℝ) ^ 3 * layerOmega 𝒢.S F) ^ (n - (i : ℕ) - 1) * Nc i + PolymerGrid.D7 * B₀))
      (fun A => ∑ i ∈ T, (b₁ A i - b₀ i))
      fun Y A => boundaryPot O (Quad.move 𝒢.D.U (bgV hG (WalkFamilies.walkSeq 𝒢.S n mw hmw' hC) 𝒢.D.U)) g A T τ Y := by
  have hset : ∀ A ∈ 𝒜, ∀ Y, BoundarySetting O 𝒢.D.U (bgV hG (WalkFamilies.walkSeq 𝒢.S n mw hmw' hC) 𝒢.D.U) g A 𝒢.D.U 0 0 T τ near w d₀ Nc κ' B₀
      Bb η ts cζ Y := fun A hA Y =>
    { data := fun i _ _ => StepObjs.fieldData_background O (h.rows A hA) Finset.sdiff_disjoint
      nums := StepObjs.fieldNums_background O hsz hC₁₉ hβ (by omega) (h.rows_le A hA)
      L11 := hL
      β_le := hβ1
      Lω := cube_layerOmega_le (layerOmega_eq_walkSeq 𝒢.S n mw hmw' hC F ▸ hsz.exp4)
      V_mem := 𝒢.D.U_G
      α_nonneg := le_rfl
      α_le := by rw [mul_zero]; exact zero_le_one
      pair := fun i hi => by rw [O.bg.conf]; exact pairOver_zero _ _
      layer := hlay
      term := hterm
      w_nonneg := hw
      η_pos := hη0
      η_lt := by linarith only [hη, hη0]
      η₀_le := hη₀
      cζ_nonneg := hcζ
      zeta := hζ
      d₀_pos := hd₀
      ball := hball
      near_dist := hnear
      inner_dist := hinner
      near_count := hcount
      far_size := hfar
      far_inj := hinj
      far_w := hB
      B₀_nonneg := hB₀ }
  exact WilsonLoop.isExponentPart_boundary (O := O) hset h.cont hsz.threeL hR hsz.lev hκ hκp hη (fun A hA i _ => h.one A hA (τ i).idx.hat) h₁ h₀

end CoreLean.WilsonLoop

end
