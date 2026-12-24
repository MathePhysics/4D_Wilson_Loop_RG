module

public import CoreLean.RAF33
public import CoreLean.MO2
public import CoreLean.DD4

@[expose] public section

/-! # `lem:direct-division` (part 5): the minimal configuration of the old sequence

Proof of `lem:direct-division`: "By Theorem `thm:background-field`(iii) for the old sequence at the base `U_{n+1}`, the
configuration `U_n` is the transform of `e^{ia₀𝓗_n}U_{n+1}` by a gauge transformation with values in `G`: the
transformation of part (iii) of that theorem has its values in `G`, the data being real, and the minimal configurations
for given data form one orbit of `𝒢_𝐁` (Theorem `thm:minimiser`(ii))."

(a) If the minimal configurations of a fibre are critical (`RetainedMinimalCriticalAt`, the second clause of
`thm:minimiser`(ii), MO2), then a minimal `U_n` and the critical configuration `(e^{ia₀H}U)^p` of `lem:nearby-critical`
lie in the one orbit of `RetainedMinimalOrbitAt`, so `U_n = (e^{ia₀H}U)^w` with `w` `G`-valued
(`minimal_eq_gauge_nearby`). (b) At the step, the old sequence `oldSeq S n` at the base `U = U_{n+1}` and the data with
the field `e^{iB'}V^{(n)}`: with the chart `d` of `prop:action-fluctuation` (RAF33), `𝓗_n = 𝒜(ΛB')`,
`retainedCriticalSolution d (constraintRowL S n B')`, has values in `𝔤` and `U_n = (e^{ia₀𝓗_n}U_{n+1})^w`
(`step_minimal_gauge`). (c) `lem:direct-division` at the step (`direct_division_step`): `DD4` with this `H`.
* `minimal_eq_gauge_nearby`, `step_minimal_gauge`, `step_abc_gauge`, `direct_division_step`. -/

namespace CoreLean
namespace RetainedUnit

open Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge RetainedVariational
open MultiscaleAverages LatticePaths RelativeAverage AxialReference WalkLocal BlockFormDirichlet PairConcrete
open CompressedInverse SequenceOperators ConcretePairing SFBounds
open scoped Matrix.Norms.L2Operator

set_option quotPrecheck false

noncomputable section

variable {N : ℕ}
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "ΩT[" S "," n "]" => (Set.univ : Set (Tor (ellT (oldSeq S n).L (oldSeq S n).mT)))

/-- **(a) A minimal configuration is a `G`-valued gauge transform of the nearby critical configuration.** -/
theorem minimal_eq_gauge_nearby {G : GaugeGroup N} [NeZero N] {hG : G.LieInput} {S : SeqDom}
    {L m₁ R₂ : ℕ} {aV0 aV1 B₃ ε : ℝ} {V : LBond S → GLN} {CI : ℝ → ℝ}
    (hOrb : RetainedMinimalOrbitAt hG S L m₁ R₂ aV0 aV1 B₃ ε V CI) (hMC : RetainedMinimalCriticalAt hG S aV0 V)
    {U : Config N (SequenceAverages.N0 S)} {s B₅ CJ : ℝ} {H H₁ : (LBond S → Mat) → Form1 N (SequenceAverages.N0 S)}
    (hconc : RetainedNearbyCriticalConclusion hG S U V s B₅ CJ H H₁) (hreg : (1 + CJ) * (1 + 10 * B₅) * s ≤ aV0)
    {Un : Config N (SequenceAverages.N0 S)} (hUn : MinimalField S hG aV0 V Un) :
    ∃ w : Site (SequenceAverages.N0 S) → GLN, (∀ x, w x ∈ G.carrier) ∧
      Un = (AverageHolo.moveC U (aC S • H (constraintField S .mean V (layerData S U)))).gauge w := by
  obtain ⟨Uo, -, -, hIff, -⟩ := hOrb
  obtain ⟨-, -, -, hu, -, hcrit, hfib, hregW⟩ := hconc
  obtain ⟨u1, hu1, -, h1⟩ := (hIff _).1 ⟨hfib, regularField_mono hregW hreg, hcrit⟩
  obtain ⟨u2, hu2, -, h2⟩ := (hIff Un).1 ⟨hUn.1, hUn.2.1, hMC Un hUn⟩
  refine ⟨fun z => u2 z * ((u1 z)⁻¹ * principalAdmissibleTransformation S .mean U
    (AverageHolo.moveC U (aC S • H (constraintField S .mean V (layerData S U)))) z), fun z =>
    G.carrier.mul_mem (hu2 z) (G.carrier.mul_mem (G.carrier.inv_mem (hu1 z)) (hu z)), ?_⟩
  have hUo : Uo = ((AverageHolo.moveC U (aC S • H (constraintField S .mean V (layerData S U)))).gauge
      (principalAdmissibleTransformation S .mean U
        (AverageHolo.moveC U (aC S • H (constraintField S .mean V (layerData S U)))))).gauge
      (fun z => (u1 z)⁻¹) := by
    rw [h1, gauge_gauge_inv]
  rw [h2, hUo, cfg_gauge_gauge, cfg_gauge_gauge]
  simp only [mul_assoc]

/-- **(b) The minimal configuration of the old sequence at the step.** -/
theorem step_minimal_gauge {G : GaugeGroup N} [NeZero N] {hG : G.LieInput}
    {S : SeqDom} {aV0 : ℝ} {U : Config N (SequenceAverages.N0 S)} {V : LBond S → GLN}
    (hVG0 : ∀ c, V c ∈ G.carrier) (hmin : MinimalField S hG aV0 V U) {n : ℕ} (hn : n < S.k)
    (hAvgG : ∀ μ x, levelPoint S n x ∈ S.Ω n ∨ levelPoint S n (x + unit _ μ) ∈ S.Ω n →
      averaged S U n μ x ∈ G.carrier)
    {α Cpf a₄ B_H C₆ a₅ B₅ c₄ cb CJ : ℝ}
    (hPair : RetainedNearbyCriticalPairFAt hG (oldSeq S n) U α Cpf a₄ B_H C₆ a₅ B₅ c₄ cb CJ)
    {b₀ : ℝ} (hblog : b₀ < Real.log 2)
    (hb5 : b₀ ≤ a₅) (hs1 : (S.L : ℝ) * B₅ * (Cpf * α + b₀) < c₄)
    (hs2 : (1 + 10 * B₅) * (Cpf * α + b₀) ≤ cb) (hs3 : 512 * (B₅ + Real.sqrt N * Cpf) * (Cpf * α + b₀) ≤ 1)
    (hCpf : 0 ≤ Cpf) (hB₅ : 0 ≤ B₅) (hCJ : 0 ≤ CJ)
    (hreg : (1 + CJ) * (1 + 10 * B₅) * (Cpf * α + b₀) ≤ aV0)
    {L m₁ R₂ : ℕ} {aV1 B₃ ε : ℝ} {CI : ℝ → ℝ}
    (hOrb : ∀ B' : Form1 N (nn (hS S) S.mT S.k n), (∀ μ x, B' μ x ∈ G.lie) → (∀ μ x, ‖B' μ x‖ ≤ b₀) →
      (∀ μ x, ¬ (levelPoint S n x ∈ S.Ω (n + 1) ∨ levelPoint S n (x + unit _ μ) ∈ S.Ω (n + 1)) → B' μ x = 0) →
      RetainedMinimalOrbitAt hG (oldSeq S n) L m₁ R₂ aV0 aV1 B₃ ε (movedData S n U B') CI)
    (hMC : ∀ B' : Form1 N (nn (hS S) S.mT S.k n), (∀ μ x, B' μ x ∈ G.lie) → (∀ μ x, ‖B' μ x‖ ≤ b₀) →
      (∀ μ x, ¬ (levelPoint S n x ∈ S.Ω (n + 1) ∨ levelPoint S n (x + unit _ μ) ∈ S.Ω (n + 1)) → B' μ x = 0) →
      RetainedMinimalCriticalAt hG (oldSeq S n) aV0 (movedData S n U B')) :
    ∃ d : @RetainedCriticalSolutionData N _ G (oldSeq S n) hG U (Cpf * α) a₄ B_H C₆,
      ∀ B' : Form1 N (nn (hS S) S.mT S.k n), (∀ μ x, B' μ x ∈ G.lie) → (∀ μ x, ‖B' μ x‖ ≤ b₀) →
      (∀ μ x, ¬ (levelPoint S n x ∈ S.Ω (n + 1) ∨ levelPoint S n (x + unit _ μ) ∈ S.Ω (n + 1)) → B' μ x = 0) →
      (∀ μ x, retainedCriticalSolution d (constraintRowL S n B') μ x ∈ G.lie) ∧
      ∀ Un : Config N (SequenceAverages.N0 (oldSeq S n)),
        MinimalField (oldSeq S n) hG aV0 (movedData S n U B') Un →
        ∃ w : Site (SequenceAverages.N0 (oldSeq S n)) → GLN, (∀ x, w x ∈ G.carrier) ∧
          Un = (expMul (aC (oldSeq S n)) (retainedCriticalSolution d (constraintRowL S n B')) U).gauge w := by
  obtain ⟨d, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hV⟩ := hPair
  refine ⟨d, fun B' hBl hb hsupp => ?_⟩
  have hb0 : 0 ≤ b₀ := (norm_nonneg _).trans (hb 0 0)
  have hBlog : ∀ μ x, ‖B' μ x‖ < Real.log 2 := fun μ x => (hb μ x).trans_lt hblog
  have hN : nearbyCriticalLayerNorm (oldSeq S n)
      (principalConstraintField (oldSeq S n) (movedData S n U B') (layerData (oldSeq S n) U)) ≤ b₀ :=
    layerNorm_moved S hn.le U B' hBlog hb0 hb
  have hss : Cpf * α + nearbyCriticalLayerNorm (oldSeq S n)
      (principalConstraintField (oldSeq S n) (movedData S n U B') (layerData (oldSeq S n) U)) ≤
      Cpf * α + b₀ := by linarith
  have hBN : 0 ≤ B₅ + Real.sqrt N * Cpf := by positivity
  have hLD : ∀ c, layerData S U c ∈ G.carrier := fun c => by rw [hmin.1.2]; exact hVG0 c
  have hVG : ∀ c, movedData S n U B' c ∈ G.carrier := oldData_mem_G S hn.le U B' hBl hLD hAvgG
  have hDef : RetainedNearbyConstraintDefined (oldSeq S n) (movedData S n U B') (layerData (oldSeq S n) U) :=
    constraintDefined_moved S U B' hBlog
  obtain ⟨he, -, hconc⟩ := hV (movedData S n U B') hVG hDef (hN.trans hb5)
    (lt_of_le_of_lt (mul_le_mul_of_nonneg_left hss (by positivity)) hs1)
    ((mul_le_mul_of_nonneg_left hss (by positivity)).trans hs2)
    ((mul_le_mul_of_nonneg_left hss (by positivity)).trans hs3)
  have hrow : (fun c : retainedLayerBonds (oldSeq S n) ΩT[S, n] =>
      constraintField (oldSeq S n) .mean (movedData S n U B') (layerData (oldSeq S n) U) c.val) =
      constraintRowL S n B' := by
    rw [← he]; exact row_moved S hn.le U B' hBlog
  have hlie := hconc.2.1
  simp only [hrow] at hlie
  refine ⟨hlie, fun Un hUn => ?_⟩
  obtain ⟨w, hw, hUnw⟩ := minimal_eq_gauge_nearby (hOrb B' hBl hb hsupp) (hMC B' hBl hb hsupp) hconc
    ((mul_le_mul_of_nonneg_left hss (by positivity)).trans hreg) hUn
  refine ⟨w, hw, ?_⟩
  have hem := expMul_eq_moveC (S := oldSeq S n) U (retainedCriticalSolution d (constraintRowL S n B'))
  rw [hUnw, hem]
  simp only [hrow]

/-- **The facts of `thm:critical` at one chart `d` of the sequence `S` at `U`** (the conclusions of `lem:nearby-critical` which
do not involve the nearby data), with the criticality of `U` and the symmetry of `Δ^{(2)}`. -/
structure ChartFacts {G : GaugeGroup N} [NeZero N] {hG : G.LieInput} {S : SeqDom} {U : Config N (SequenceAverages.N0 S)}
    {α₀ a₄ B_H C₆ : ℝ} (d : RetainedCriticalSolutionData (S := S) hG U α₀ a₄ B_H C₆) (a₅ B₅ : ℝ) : Prop where
  conf : RetainedCriticalConfigurationsConclusion d a₅ B₅
  crit : CriticalField S hG U
  func : RetainedFunctionalAtBackground hG (Set.univ : Set (Tor (ellT S.L S.mT))) U (current (aC S) hG U)
    (retainedLinearisingRadius S.L d.c₄ d.κ d.κ' d.B) d.D
  pot : RetainedPotentialProperties hG (retainedLinearisingRadius S.L d.c₄ d.κ d.κ' d.B)
    (fun A : lieForms (n := SequenceAverages.N0 S) hG =>
      retainedPotentialPi hG (Set.univ : Set (Tor (ellT S.L S.mT))) U (current (aC S) hG U) d.D A.val)
  inv : RetainedPropagatorInvertible hG (Set.univ : Set (Tor (ellT S.L S.mT))) U
  cur : RetainedLandauCurrentClauses hG (Set.univ : Set (Tor (ellT S.L S.mT))) U (current (aC S) hG U)
  fine : IsUnit (ckern (piF1 hG (S.ef ⁻¹' (Set.univ : Set (Tor (ellT S.L S.mT)))))
    (dirichletG1Operator hG (Set.univ : Set (Tor (ellT S.L S.mT))) U (current (aC S) hG U)))
  layer : IsUnit (kerLin (ι := retainedLayerBonds S (Set.univ : Set (Tor (ellT S.L S.mT)))) (V := lieCE hG)
    (retainedLayerGreenKernel hG U (dirichletG1 hG (Set.univ : Set (Tor (ellT S.L S.mT))) U (current (aC S) hG U))
      (ΩD := (Set.univ : Set (Tor (ellT S.L S.mT))))))
  sol : RetainedCriticalSolutionsAnalytic d
  fluct : ∃ B₁ δ₁ : ℝ, RetainedFluctuationClaims hG (Set.univ : Set (Tor (ellT S.L S.mT))) U 0 (current (aC S) hG U) B₁ δ₁
  qlie : ∀ A : Form1 N (SequenceAverages.N0 S), piF1 hG (S.ef ⁻¹' (Set.univ : Set (Tor (ellT S.L S.mT)))) A = A →
    ∀ c : retainedLayerBonds S (Set.univ : Set (Tor (ellT S.L S.mT))),
      Qseq S (fun _ => True) (fun W : GLN => LogM (W : Mat)) U A c.val ∈ G.lieC
  one : RetainedFixedOneAnalytic d
  symm : ∀ A C : Form1 N (SequenceAverages.N0 S),
    pairForm1 (aC S) (dirichletDelta2 hG (Set.univ : Set (Tor (ellT S.L S.mT))) U (current (aC S) hG U) A) C =
      pairForm1 (aC S) A (dirichletDelta2 hG (Set.univ : Set (Tor (ellT S.L S.mT))) U (current (aC S) hG U) C)

/-- **(a)–(c) of `prop:action-fluctuation` and the gauge relation of `lem:direct-division` at one chart.** -/
theorem step_abc_gauge {G : GaugeGroup N} [NeZero N] {hG : G.LieInput}
    {S : SeqDom} {aV0 : ℝ} {U : Config N (SequenceAverages.N0 S)} {V : LBond S → GLN}
    (hVG0 : ∀ c, V c ∈ G.carrier) (hmin : MinimalField S hG aV0 V U) {n : ℕ} (hn : n < S.k)
    (hAvgG : ∀ μ x, levelPoint S n x ∈ S.Ω n ∨ levelPoint S n (x + unit _ μ) ∈ S.Ω n →
      averaged S U n μ x ∈ G.carrier)
    {α Cpf a₄ B_H C₆ a₅ B₅ c₄ cb CJ : ℝ}
    (hPair : RetainedNearbyCriticalPairFAt hG (oldSeq S n) U α Cpf a₄ B_H C₆ a₅ B₅ c₄ cb CJ)
    (hCritT : CriticalField (oldSeq S n) hG U)
    (hΔ₂ : ∀ A C : Form1 N (SequenceAverages.N0 (oldSeq S n)),
      pairForm1 (aC (oldSeq S n)) (dirichletDelta2 (S := oldSeq S n) hG ΩT[S, n] U
        (current (aC (oldSeq S n)) hG U) A) C =
      pairForm1 (aC (oldSeq S n)) A (dirichletDelta2 (S := oldSeq S n) hG ΩT[S, n] U
        (current (aC (oldSeq S n)) hG U) C))
    (ha₄ : 0 < a₄) {b₀ : ℝ} (hblog : b₀ < Real.log 2)
    (hb5 : b₀ ≤ a₅) (hb4 : B_H * b₀ ≤ a₄) (hs1 : (S.L : ℝ) * B₅ * (Cpf * α + b₀) < c₄)
    (hs2 : (1 + 10 * B₅) * (Cpf * α + b₀) ≤ cb) (hs3 : 512 * (B₅ + Real.sqrt N * Cpf) * (Cpf * α + b₀) ≤ 1)
    (hCpf : 0 ≤ Cpf) (hB₅ : 0 ≤ B₅) (hCJ : 0 ≤ CJ) (hBH : 0 ≤ B_H)
    (hreg : (1 + CJ) * (1 + 10 * B₅) * (Cpf * α + b₀) ≤ aV0)
    {L m₁ R₂ : ℕ} {aV1 B₃ ε : ℝ} {CI : ℝ → ℝ}
    (hOrb : ∀ B' : Form1 N (nn (hS S) S.mT S.k n), (∀ μ x, B' μ x ∈ G.lie) → (∀ μ x, ‖B' μ x‖ ≤ b₀) →
      (∀ μ x, ¬ (levelPoint S n x ∈ S.Ω (n + 1) ∨ levelPoint S n (x + unit _ μ) ∈ S.Ω (n + 1)) → B' μ x = 0) →
      RetainedMinimalOrbitAt hG (oldSeq S n) L m₁ R₂ aV0 aV1 B₃ ε (movedData S n U B') CI)
    (hMC : ∀ B' : Form1 N (nn (hS S) S.mT S.k n), (∀ μ x, B' μ x ∈ G.lie) → (∀ μ x, ‖B' μ x‖ ≤ b₀) →
      (∀ μ x, ¬ (levelPoint S n x ∈ S.Ω (n + 1) ∨ levelPoint S n (x + unit _ μ) ∈ S.Ω (n + 1)) → B' μ x = 0) →
      RetainedMinimalCriticalAt hG (oldSeq S n) aV0 (movedData S n U B')) :
    ∃ d : @RetainedCriticalSolutionData N _ G (oldSeq S n) hG U (Cpf * α) a₄ B_H C₆,
      ChartFacts d a₅ B₅ ∧
      ∀ B' : Form1 N (nn (hS S) S.mT S.k n), (∀ μ x, B' μ x ∈ G.lie) → (∀ μ x, ‖B' μ x‖ ≤ b₀) →
      (∀ μ x, ¬ (levelPoint S n x ∈ S.Ω (n + 1) ∨ levelPoint S n (x + unit _ μ) ∈ S.Ω (n + 1)) → B' μ x = 0) →
      (∀ Un : Config N (SequenceAverages.N0 (oldSeq S n)),
        MinimalField (oldSeq S n) hG aV0 (movedData S n U B') Un →
        ActionFluctuationConclusion hG d Un (constraintRowL S n B')) ∧
      (∀ μ x, retainedCriticalSolution d (constraintRowL S n B') μ x ∈ G.lie) ∧
      ∀ Un : Config N (SequenceAverages.N0 (oldSeq S n)),
        MinimalField (oldSeq S n) hG aV0 (movedData S n U B') Un →
        ∃ w : Site (SequenceAverages.N0 (oldSeq S n)) → GLN, (∀ x, w x ∈ G.carrier) ∧
          Un = (expMul (aC (oldSeq S n)) (retainedCriticalSolution d (constraintRowL S n B')) U).gauge w := by
  obtain ⟨d, hconf, -, -, hFunc, hPot, hInv, hCur, hFine, hLay, -, hSol, ⟨B₁, δ₁, hFl⟩, hQc, hFA, hV⟩ := hPair
  refine ⟨d, ⟨hconf, hCritT, hFunc, hPot, hInv, hCur, hFine, hLay, hSol, ⟨B₁, δ₁, hFl⟩, hQc, hFA, hΔ₂⟩,
    fun B' hBl hb hsupp => ?_⟩
  have hb0 : 0 ≤ b₀ := (norm_nonneg _).trans (hb 0 0)
  have hBlog : ∀ μ x, ‖B' μ x‖ < Real.log 2 := fun μ x => (hb μ x).trans_lt hblog
  have hN : nearbyCriticalLayerNorm (oldSeq S n)
      (principalConstraintField (oldSeq S n) (movedData S n U B') (layerData (oldSeq S n) U)) ≤ b₀ :=
    layerNorm_moved S hn.le U B' hBlog hb0 hb
  have hss : Cpf * α + nearbyCriticalLayerNorm (oldSeq S n)
      (principalConstraintField (oldSeq S n) (movedData S n U B') (layerData (oldSeq S n) U)) ≤
      Cpf * α + b₀ := by linarith
  have hBN : 0 ≤ B₅ + Real.sqrt N * Cpf := by positivity
  have hLD : ∀ c, layerData S U c ∈ G.carrier := fun c => by rw [hmin.1.2]; exact hVG0 c
  have hVG : ∀ c, movedData S n U B' c ∈ G.carrier := oldData_mem_G S hn.le U B' hBl hLD hAvgG
  have hDef : RetainedNearbyConstraintDefined (oldSeq S n) (movedData S n U B') (layerData (oldSeq S n) U) :=
    constraintDefined_moved S U B' hBlog
  -- (a)–(c), as in `action_fluctuation_step_abc`
  have hAF : ∀ Un : Config N (SequenceAverages.N0 (oldSeq S n)),
      MinimalField (oldSeq S n) hG aV0 (movedData S n U B') Un →
      ActionFluctuationConclusion hG d Un (constraintRowL S n B') := fun Un hUn => by
    have h := action_fluctuation_chart_d d hconf hCritT hFunc hPot hCur hInv hFine hLay hFl hQc hΔ₂ hFA ha₄ hV
      (movedData S n U B') hVG hDef (hN.trans hb5) ((mul_le_mul_of_nonneg_left hN hBH).trans hb4)
      (lt_of_le_of_lt (mul_le_mul_of_nonneg_left hss (by positivity)) hs1)
      ((mul_le_mul_of_nonneg_left hss (by positivity)).trans hs2)
      ((mul_le_mul_of_nonneg_left hss (by positivity)).trans hs3)
      (hOrb B' hBl hb hsupp) ((mul_le_mul_of_nonneg_left hss (by positivity)).trans hreg) hUn
    rw [row_moved S hn.le U B' hBlog] at h
    exact h
  -- the gauge relation, as in `step_minimal_gauge`
  obtain ⟨he, -, hconc⟩ := hV (movedData S n U B') hVG hDef (hN.trans hb5)
    (lt_of_le_of_lt (mul_le_mul_of_nonneg_left hss (by positivity)) hs1)
    ((mul_le_mul_of_nonneg_left hss (by positivity)).trans hs2)
    ((mul_le_mul_of_nonneg_left hss (by positivity)).trans hs3)
  have hrow : (fun c : retainedLayerBonds (oldSeq S n) ΩT[S, n] =>
      constraintField (oldSeq S n) .mean (movedData S n U B') (layerData (oldSeq S n) U) c.val) =
      constraintRowL S n B' := by
    rw [← he]; exact row_moved S hn.le U B' hBlog
  have hlie := hconc.2.1
  simp only [hrow] at hlie
  refine ⟨hAF, hlie, fun Un hUn => ?_⟩
  obtain ⟨w, hw, hUnw⟩ := minimal_eq_gauge_nearby (hOrb B' hBl hb hsupp) (hMC B' hBl hb hsupp) hconc
    ((mul_le_mul_of_nonneg_left hss (by positivity)).trans hreg) hUn
  refine ⟨w, hw, ?_⟩
  have hem := expMul_eq_moveC (S := oldSeq S n) U (retainedCriticalSolution d (constraintRowL S n B'))
  rw [hUnw, hem]
  simp only [hrow]

/-- **(c) `lem:direct-division` at the step**: the old sequence `oldSeq S n` at the base `U = U_{n+1}`, the data with
the field `e^{iB'}V^{(n)}`, a minimal configuration `U_n` of it, and `𝓗_n = retainedCriticalSolution d (ΛB')`. -/
theorem direct_division_step {G : GaugeGroup N} [NeZero N] {hG : G.LieInput} (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set GLN))
    {S : SeqDom} {aV0 : ℝ} {U : Config N (SequenceAverages.N0 S)} {V : LBond S → GLN}
    (hUG : ∀ μ x, U μ x ∈ G.carrier)
    (hVG0 : ∀ c, V c ∈ G.carrier) (hmin : MinimalField S hG aV0 V U) {n : ℕ} (hn : n < S.k)
    (hAvgG : ∀ μ x, levelPoint S n x ∈ S.Ω n ∨ levelPoint S n (x + unit _ μ) ∈ S.Ω n →
      averaged S U n μ x ∈ G.carrier)
    {α Cpf a₄ B_H C₆ a₅ B₅ c₄ cb CJ : ℝ}
    (hPair : RetainedNearbyCriticalPairFAt hG (oldSeq S n) U α Cpf a₄ B_H C₆ a₅ B₅ c₄ cb CJ)
    {b₀ : ℝ} (hblog : b₀ < Real.log 2)
    (hb5 : b₀ ≤ a₅) (hs1 : (S.L : ℝ) * B₅ * (Cpf * α + b₀) < c₄)
    (hs2 : (1 + 10 * B₅) * (Cpf * α + b₀) ≤ cb) (hs3 : 512 * (B₅ + Real.sqrt N * Cpf) * (Cpf * α + b₀) ≤ 1)
    (hCpf : 0 ≤ Cpf) (hB₅ : 0 ≤ B₅) (hCJ : 0 ≤ CJ)
    (hreg : (1 + CJ) * (1 + 10 * B₅) * (Cpf * α + b₀) ≤ aV0)
    {L m₁ R₂ : ℕ} {aV1 B₃ ε : ℝ} {CI : ℝ → ℝ}
    (hOrb : ∀ B' : Form1 N (nn (hS S) S.mT S.k n), (∀ μ x, B' μ x ∈ G.lie) → (∀ μ x, ‖B' μ x‖ ≤ b₀) →
      (∀ μ x, ¬ (levelPoint S n x ∈ S.Ω (n + 1) ∨ levelPoint S n (x + unit _ μ) ∈ S.Ω (n + 1)) → B' μ x = 0) →
      RetainedMinimalOrbitAt hG (oldSeq S n) L m₁ R₂ aV0 aV1 B₃ ε (movedData S n U B') CI)
    (hMC : ∀ B' : Form1 N (nn (hS S) S.mT S.k n), (∀ μ x, B' μ x ∈ G.lie) → (∀ μ x, ‖B' μ x‖ ≤ b₀) →
      (∀ μ x, ¬ (levelPoint S n x ∈ S.Ω (n + 1) ∨ levelPoint S n (x + unit _ μ) ∈ S.Ω (n + 1)) → B' μ x = 0) →
      RetainedMinimalCriticalAt hG (oldSeq S n) aV0 (movedData S n U B')) :
    ∃ d : @RetainedCriticalSolutionData N _ G (oldSeq S n) hG U (Cpf * α) a₄ B_H C₆,
      ∀ B' : Form1 N (nn (hS S) S.mT S.k n), (∀ μ x, B' μ x ∈ G.lie) → (∀ μ x, ‖B' μ x‖ ≤ b₀) →
      (∀ μ x, ¬ (levelPoint S n x ∈ S.Ω (n + 1) ∨ levelPoint S n (x + unit _ μ) ∈ S.Ω (n + 1)) → B' μ x = 0) →
      ∀ Un : Config N (SequenceAverages.N0 (oldSeq S n)),
        MinimalField (oldSeq S n) hG aV0 (movedData S n U B') Un →
      ∀ (X : Set (Tor (ellT (oldSeq S n).L (oldSeq S n).mT)))
        (F : RetainedSmallField.PairOn (N := N) (oldSeq S n) X → ℂ),
        (∀ w : Site (SequenceAverages.N0 (oldSeq S n)) → GLN, (∀ x, w x ∈ G.carrier) →
          ∀ q, F (RetainedSmallField.gaugePair (oldSeq S n) w q) = F q) →
      ∀ 𝔇 : Set (RetainedSmallField.PairOn (N := N) (oldSeq S n) X),
        RetainedSmallField.HolomorphicOnPairs (oldSeq S n) G F 𝔇 →
        (∀ t ∈ Set.Icc (0 : ℝ) 1, RetainedSmallField.currentPair (oldSeq S n) hG X
          (expMul (aC (oldSeq S n)) ((t : ℂ) • retainedCriticalSolution d (constraintRowL S n B')) U) ∈ 𝔇) →
      ∀ {ι : Type} [Fintype ι] (ζ : ι → Site (SequenceAverages.N0 (oldSeq S n)) → ℝ),
        (∀ y, ∑ i, ζ i y = 1) →
        F (RetainedSmallField.currentPair (oldSeq S n) hG X Un) -
            F (RetainedSmallField.currentPair (oldSeq S n) hG X U) =
          ∑ i, ∫ t in (0 : ℝ)..1, deriv (fun r : ℝ => F (RetainedSmallField.currentPair (oldSeq S n) hG X
            (expMul (aC (oldSeq S n)) (fun μ y => ((t + r * ζ i y : ℝ) : ℂ) •
              retainedCriticalSolution d (constraintRowL S n B') μ y) U))) 0 ∧
        ∀ i, (∀ c ∈ RetainedSmallField.PB (oldSeq S n) X,
            ((ζ i c.2 : ℝ) : ℂ) • retainedCriticalSolution d (constraintRowL S n B') c.1 c.2 = 0) →
          ∀ t : ℝ, deriv (fun r : ℝ => F (RetainedSmallField.currentPair (oldSeq S n) hG X
            (expMul (aC (oldSeq S n)) (fun μ y => ((t + r * ζ i y : ℝ) : ℂ) •
              retainedCriticalSolution d (constraintRowL S n B') μ y) U))) 0 = 0 := by
  obtain ⟨d, hd⟩ := step_minimal_gauge hVG0 hmin hn hAvgG hPair hblog hb5 hs1 hs2 hs3 hCpf hB₅ hCJ hreg hOrb hMC
  refine ⟨d, fun B' hBl hb hsupp Un hUn X F hinv 𝔇 hF hpath ι _ ζ hζ => ?_⟩
  obtain ⟨hlie, hgauge⟩ := hd B' hBl hb hsupp
  exact RetainedSmallField.direct_division (oldSeq S n) hG hGc hconn X hinv hF hUG hlie hpath (hgauge Un hUn) ζ hζ

end

end RetainedUnit
end CoreLean
