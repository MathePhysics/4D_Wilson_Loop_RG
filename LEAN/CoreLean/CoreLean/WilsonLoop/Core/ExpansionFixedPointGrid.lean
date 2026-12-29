module

public import CoreLean.WilsonLoop.Core.ExpansionFamilyGrid
public import CoreLean.WilsonLoop.Core.FixedPointPairExists

/-!
# The expansion family of a fixed point, on a grid — `def:background-field`

The Core defines the function `𝓗` of a pair by the fixed point of `Φ₀` (`def:operator-triple`), and
the field of `lem:critical-expansion` is `𝓗(𝔟)`.  In the library the field is `expansionFieldOn`,
determined by the equations which it solves.  This file has the statement that connects the two, for
upstream's sequences, and proves it on the grid of upstream's theorem on the critical configurations
at a regular base.  `Core/ExpansionFixedPoint.lean` has it for the sequences of domains.

## Main definitions

* `IsFixedPointFamily`: rows are `B ↦ 𝓗(𝔟_B; G̃J)`, formed from a linearising map and a fixed
  point.
* `HasFixedPointFamily`: these rows are an expansion family.

## Main statements

* `exists_hasFixedPointFamily_onGrid`: it holds at every regular base, for a radius `a` which
  depends on the grid only.
* `HasFixedPointFamily.congr_base`, `HasFixedPointFamily.of_retainedBaseReblock`: the property reads
  the base near the support, and does not read the block size.
* `retainedBackgroundConstraint_congr`: the constraint field on the support reads the reference data
  on the layers of the support.

## References

* Core, `def:background-field`, `def:operator-triple`, `prop:fixed-points`, `thm:critical`(i), (ii),
  `lem:base-setting`, `lem:critical-expansion`.
-/

@[expose] public section

open Filter Set

open scoped Topology Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.RetainedVariational

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators RetainedGauge WalkLocal
  BlockFormDirichlet SFBounds PairConcrete BlockFormDirichlet.LayerBump

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ
local notation "Cfg[" S "]" => Config N (SequenceAverages.N0 S)
local notation "Forms[" S "]" => Form1 N (SequenceAverages.N0 S)
local notation "Torus[" S "]" => Tor (ellT (SeqDom.L S) (SeqDom.mT S))

/-- **The rows `φ` are the function `𝓗` of the pair `(U₀, J(U₀))`** (Core, `def:background-field`,
`def:operator-triple`): `C` and `F` are the linearising map and the fixed point of the pair for the
ball of radius `a`, and `φ(B) = 𝓗(𝔟_B; G̃J)` for the rows `B` of the polydisc `‖B‖_∞ ≤ ρ`, where the
source `G̃J` and the lifts `H₀𝔟_B` are in the range `a / 4`, `a` of the fixed point.  `V₀` are the
reference data and `J` is the current of the base `U₀`. -/
structure IsFixedPointFamily (S : SeqDom) (hG : G.LieInput) (ΩD : Set Torus[S]) (V₀ : LBond S → GLN)
    (U₀ : Cfg[S]) (ρ a : ℝ) (C : Forms[S] → retainedLayerBonds S ΩD → Mat)
    (F : Forms[S] → Forms[S] → Forms[S]) (φ : (LBond S → Mat) → Forms[S]) : Prop where
  /-- `C` and `F` are the linearising map and the fixed point of the pair. -/
  isFixedPointPair : IsFixedPointPair hG ΩD U₀ (current (aC S) hG U₀) a C F
  /-- `‖G̃J‖_{∞,*} ≤ a / 4`. -/
  source_le : landauFieldNorm U₀ (fun _ ↦ 1) (retainedSecondProjectedGreen hG ΩD U₀
    (current (aC S) hG U₀) (current (aC S) hG U₀)) ≤ a / 4
  /-- `‖H₀𝔟_B‖_{∞,*} ≤ a`. -/
  lift_le : ∀ B ∈ rowPolydiscC G (LBond S) ρ,
    landauFieldNorm U₀ (fun _ ↦ 1) (dirichletH0 hG ΩD U₀ (retainedBackgroundConstraint V₀ B)) ≤ a
  /-- `φ(B) = 𝓗(𝔟_B; G̃J)`. -/
  eq_solution : ∀ B ∈ rowPolydiscC G (LBond S) ρ,
    φ B = retainedNestedDirichletSolution hG ΩD U₀ (current (aC S) hG U₀) C F
      (retainedBackgroundConstraint V₀ B)
      (retainedSecondProjectedGreen hG ΩD U₀ (current (aC S) hG U₀) (current (aC S) hG U₀))

/-- **The expansion field is the function `𝓗` of the pair `(U₀, J(U₀))`** (Core,
`def:background-field`, `def:operator-triple`): with a linearising map and a fixed point of the
pair, the rows `B ↦ 𝓗(𝔟_B; G̃J)` (`IsFixedPointFamily`) are an expansion family in the ball of
radius `b`. -/
def HasFixedPointFamily (S : SeqDom) (hG : G.LieInput) (ΩD : Set Torus[S]) (V₀ : LBond S → GLN)
    (U₀ : Cfg[S]) (ρ b a : ℝ) : Prop :=
  ∃ C F φ, IsFixedPointFamily S hG ΩD V₀ U₀ ρ a C F φ ∧ IsExpansionFamilyOn S hG ΩD V₀ U₀ ρ b φ

section Transport

variable {S : SeqDom} {hG : G.LieInput} {ΩD : Set (Tor (ellT S.L S.mT))} {ρ b a : ℝ}
  {V V' : LBond S → (Matrix (Fin N) (Fin N) ℂ)ˣ} {U U' : Config N (SequenceAverages.N0 S)}

omit [NeZero N] in
/-- The constraint field at a layer of a wide domain reads the reference data on the layers of the
domain (`retained_support_constraint_reads_inside`). -/
theorem retainedBackgroundConstraint_congr (hΩ : S.IsWide ΩD) (hRM : 2 * S.L ≤ S.R * S.L ^ S.mM)
    (hV : ∀ c ∈ retainedLayerBonds S ΩD, V c = V' c) {B : LBond S → Mat} {c : LBond S}
    (hc : c ∈ retainedLayerBonds S ΩD) :
    retainedBackgroundConstraint V B c = retainedBackgroundConstraint V' B c := by
  have h (b) (hb : criticalRegularConstraintUses S c b) : V b = V' b :=
    hV b (retained_support_constraint_reads_inside ΩD hΩ hRM c b hc hb)
  exact retained_principal_constraint_local _ _ _ _ c
    (fun b hb ↦ congrArg (expU (Complex.I • B b) * ·) (h b hb)) h

/-- The property reads the base and its current near the support, and the reference data on the
layers of the support. -/
theorem HasFixedPointFamily.congr_base (h : HasFixedPointFamily S hG ΩD V U ρ b a)
    (hΩ : S.IsWide ΩD) (hm : 2 ≤ S.mM) (hRM : 2 * S.L ≤ S.R * S.L ^ S.mM)
    (hU : ∀ i x, x ∈ nearD S (S.ef ⁻¹' ΩD) → U i x = U' i x)
    (hJ : ∀ i x, x ∈ nearD S (S.ef ⁻¹' ΩD) → current (aC S) hG U i x = current (aC S) hG U' i x)
    (hV : ∀ c ∈ retainedLayerBonds S ΩD, V c = V' c) :
    HasFixedPointFamily S hG ΩD V' U' ρ b a := by
  obtain ⟨C, F, φ, h, hφ⟩ := h
  have hloc := retained_pair_operator_locality hG ΩD U U' _ _
    (retained_landau_wide_domain_conditions ΩD hΩ).1 hm (by exact_mod_cast hRM) hU hJ
  have hH₀ : dirichletH0 hG ΩD U = dirichletH0 hG ΩD U' := hloc.2.2.2.2.2.2.2.2.2.2.1
  have hHpi : dirichletHpi hG ΩD U (current (aC S) hG U) =
    dirichletHpi hG ΩD U' (current (aC S) hG U') := hloc.2.2.2.2.2.1
  have hG₀ : retainedSecondProjectedGreen hG ΩD U (current (aC S) hG U) (current (aC S) hG U) =
      retainedSecondProjectedGreen hG ΩD U' (current (aC S) hG U') (current (aC S) hG U') := by
    rw [← (retainedDivergence_projected_green_support hG ΩD U _ _).2.1, piF1_congr_of_nearD hJ,
      hloc.2.2.2.2.2.2.2.2.2.2.2.2, (retainedDivergence_projected_green_support hG ΩD U' _ _).2.1]
  have hn {A : Forms[S]} (hA : piF1 hG (S.ef ⁻¹' ΩD) A = A) :
      landauFieldNorm U (fun _ ↦ 1) A = landauFieldNorm U' (fun _ ↦ 1) A :=
    landauFieldNorm_congr_of_nearD hU hA _
  have hH (B : LBond S → Mat) : dirichletH0 hG ΩD U (retainedBackgroundConstraint V B) =
      dirichletH0 hG ΩD U' (retainedBackgroundConstraint V' B) := by
    rw [hH₀, ← dirichletH0_extend_restrict, ← dirichletH0_extend_restrict hG U'
      (retainedBackgroundConstraint V' B)]
    exact congrArg (fun X ↦ dirichletH0 hG ΩD U' (retainedLayerExtendL ΩD X))
      (funext fun c ↦ retainedBackgroundConstraint_congr hΩ hRM hV c.property)
  refine ⟨C, F, φ, ⟨h.isFixedPointPair.congr_base hΩ hm hRM hU hJ hJ, ?_, fun B hB ↦ ?_,
    fun B hB ↦ (h.eq_solution B hB).trans ?_⟩, hφ.congr_base hΩ hm hRM hU hV⟩
  · rw [← hG₀, ← hn (retainedDivergence_projected_green_support hG ΩD U _ _).1]
    exact h.source_le
  · rw [← hH]
    exact (hn (piF1_idem hG _ _)).symm.trans_le (h.lift_le B hB)
  · unfold retainedNestedDirichletSolution retainedNestedDirichletTransform retainedLinearisingHpi
    rw [hH, hG₀, hHpi]

/-- The property does not read the block size of the sequence. -/
theorem HasFixedPointFamily.of_retainedBaseReblock {m : ℕ} {hm : m ≤ S.mM}
    {hC : RetainedBaseCells S m}
    (h : HasFixedPointFamily (retainedBaseReblock S m hm hC) hG ΩD V U ρ b a) :
    HasFixedPointFamily S hG ΩD V U ρ b a := by
  obtain ⟨C, F, φ, h, hφ⟩ := h
  refine ⟨C, F, φ, ⟨h.isFixedPointPair.of_retainedBaseReblock, ?_, fun B hB ↦ ?_, fun B hB ↦ ?_⟩,
    (isExpansionFamilyOn_retainedBaseReblock_iff hm hC).1 hφ⟩
  · rw [← retainedSecondProjectedGreen_retainedBaseReblock hG S hm hC]
    exact h.source_le
  · rw [← dirichletH0_retainedBaseReblock hG S hm hC]
    exact h.lift_le B hB
  · rw [← retainedNestedDirichletSolution_retainedBaseReblock hG S hm hC,
      ← retainedSecondProjectedGreen_retainedBaseReblock hG S hm hC]
    exact h.eq_solution B hB

end Transport

/-- **The fixed point of the expansion at a base with upstream's critical background** (Core,
`prop:fixed-points`, `def:background-field`), for a constant `α` of the base and a radius `ρ` of the
rows which are small against the radii of the chart of `thm:critical` and against `a`, `b`. -/
theorem RetainedCriticalSupportedBackgroundAt.hasFixedPointFamily
    {S : SeqDom} {hG : G.LieInput} {L : ℕ} {P : RetainedPropagatorCorollaryParameters L}
    {ΩD : Set Torus[S]} {U : Cfg[S]} {V₀ : LBond S → GLN}
    {α α' β θ Bd c₄ κ κ' a₄ a₅ B₅ t c₁ c₁' C₂ C₃ C_Q C_K r Ccf ρ b a : ℝ}
    (h : RetainedCriticalSupportedBackgroundAt hG P ΩD U α α' β θ Bd c₄ κ κ' a₄ a₅ B₅ t)
    (hΩ : S.IsWide ΩD) (hm : 2 ≤ S.mM) (hRM : 2 * S.L ≤ S.R * S.L ^ S.mM)
    (hrate : 0 ≤ P.rate) (hθ : 0 ≤ θ) (hBd : 1 ≤ Bd) (hκ : 0 ≤ κ) (hB₅ : 0 ≤ B₅) (hα : 0 ≤ α)
    -- the operators, the remainder of the averages and the chart of the constraint field
    (hAlg : RetainedCriticalSupportedGreenData hG ΩD U →
      RetainedCriticalSupportedOperatorAlgebra hG ΩD U)
    (hU : ∀ i x, U i x ∈ G.complexified) (hc₁ : 0 < c₁) (hC₃ : 0 ≤ C₃)
    (hrem : RetainedConstraintRemainderAt ΩD U 1 c₁ c₁' C₂ C₃ C_Q C_K)
    (hCh : RetainedBackgroundConstraintAt V₀ r Ccf) (hCcf : 0 ≤ Ccf)
    (hLie : ∀ B : LBond S → Mat, ‖B‖ ≤ r → (∀ c, B c ∈ G.lie) →
      ∀ c, retainedBackgroundConstraint V₀ B c ∈ G.lie)
    -- the smallness
    (ha : 0 < a) (ha₄ : 32 * a ≤ a₄) (har : 32 * a ≤ retainedLinearisingRadius S.L c₄ κ κ' Bd)
    (hρ : ρ < r) (h₁ : Bd * (Ccf * ρ) ≤ a) (h₂ : Ccf * ρ ≤ a₅) (h₃ : B₅ * (α' + Ccf * ρ) ≤ b)
    (h₄ : 6 * Bd * ((S.L : ℝ) ^ 3 * α) ≤ a / 4)
    (h₅ : Bd * (Bd * retainedAverageWeightLoss S P.rate ^ 2 * ((S.L : ℝ) ^ 3 * α)) ≤ 1 / 8) :
    HasFixedPointFamily S hG ΩD V₀ U ρ b a := by
  have hBd0 : 0 ≤ Bd := zero_le_one.trans hBd
  obtain ⟨D, F₀, F₁, hfix, hconcl, -⟩ := h.reconstructions
  have hGJ := h.landauFieldNorm_projectedGreen_current_le hΩ hm hRM
  obtain ⟨_, _, _, _, hop⟩ := h.operators
  have hAlg' := hAlg (retained_critical_supported_green_data hG ΩD U _ hΩ hm hRM
    (fun μ x hx ↦ (truncD_of_mem hx).symm) hop)
  have hpot := (hfix.functional_and_potentials hκ (by linarith) hAlg'.units hAlg'.currentClauses hU
    zero_le_one hc₁ hC₃ hrem).2.1
  obtain ⟨Φ, hΦ⟩ := hfix.exists_isFixedPointPair hpot ha ha₄ har fun B _ ↦
    (h.landauFieldNorm_projectedGreen_delta2_le hΩ hm hRM hα hrate hθ hBd0 B).trans (by
      have := mul_le_mul_of_nonneg_right h₅
        (landauFieldNorm_nonneg U (fun _ ↦ 1) (fun _ ↦ zero_le_one) B)
      linarith)
  have hfam : IsExpansionFamilyOn S hG ΩD V₀ U ρ b
      (retainedSupportedComparisonSolution hG ΩD U V₀ D F₀) :=
    isExpansionFamilyOn_retainedSupportedComparisonSolution hfix hconcl hCh hCcf
      (fun B hB ↦ hLie B hB.le) hBd0 hB₅ hρ (h₁.trans (by linarith)) h₂ h₃
  have hH (B) (hB : B ∈ rowPolydiscC G (LBond S) ρ) : landauFieldNorm U (fun _ ↦ 1)
      (dirichletH0 hG ΩD U (retainedBackgroundConstraint V₀ B)) ≤ a :=
    (h.landauFieldNorm_dirichletH0_le hΩ hm hRM hθ hBd _).trans <| (mul_le_mul_of_nonneg_left
      ((retained_supported_principal_row_norm ΩD V₀ hCcf hCh B
        (hB.2.trans hρ.le)).trans (mul_le_mul_of_nonneg_left hB.2 hCcf)) hBd0).trans h₁
  have hsol (B) (hB : B ∈ rowPolydiscC G (LBond S) ρ) :=
    retainedDivergenceFixedSolution_eq_retainedNestedDirichletSolution hfix hΦ.fixedPoint
      (by linarith) (hH B hB) (hGJ.trans h₄)
  exact ⟨D, Φ, _, ⟨hΦ, hGJ.trans h₄, hH, hsol⟩, hfam⟩

/-- **The fixed point of the expansion at a regular base, on a grid** (Core, `prop:fixed-points`,
`def:background-field`, `lem:critical-expansion`), for upstream's sequences and the extension of the
base by `1` off the neighbourhood `𝒩` of `lem:base-setting`(i).  The radius `a` of the fixed point
depends on the grid only; `b` is the radius of the expansion family. -/
theorem exists_hasFixedPointFamily_onGrid (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set GLN)) {L : ℕ} (hL : 3 ≤ L) :
    ∃ m : ℕ, ∀ (m₁ R₁ : ℕ) (ϱF cBox BBox β : ℝ), m ≤ m₁ → 0 < cBox →
      RetainedPlaquetteFieldsTheorem hG L m₁ R₁ ϱF cBox BBox →
      RetainedSupportedCriticalBackgroundOnGrid hG L m₁ R₁ β →
    ∃ ϱ a : ℝ, 0 < a ∧ ∀ b : ℝ, 0 < b → ∃ c : ℝ, 0 < c ∧ ∀ S : SeqDom, S.L = L → S.mM = m₁ →
      21 * S.L ≤ S.R → ϱ ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) → 10 * S.L ^ m₁ < S.L ^ S.mT →
      ∀ ΩD : Set Torus[S], S.IsWide ΩD → SupportCollar S (S.ef ⁻¹' ΩD) →
        (∃ C : Set Torus[S], C ⊆ Lat (ellT S.L S.mT) (sM S 0) ∧ ΩD = ⋃ x ∈ C, cell (sM S 0) x) →
      ∀ Z, RetainedBaseNeighbourhood S m₁ R₁ ΩD Z →
      ∀ (U₀ : Cfg[S]) (α₀ : ℝ), 0 < α₀ → α₀ ≤ c → LatticeKappa.IsGField G U₀ →
        RetainedBaseFieldBounds (S := S) hG Z U₀ α₀ → ∀ ρ, 0 ≤ ρ → ρ ≤ c →
      ∀ F : Cfg[S], F = retainedBaseGaugeExtension (S := S) Z U₀ →
        HasFixedPointFamily S hG ΩD (layerData S F) F ρ b a := by
  obtain ⟨m, c₁, c₁', C₂, C₃, C_Q, C_K, hm, hc₁, hC₃, halgebra⟩ :=
    exists_operatorAlgebra_onGrid hG hGc hconn hL
  refine ⟨m, fun m₁ R₁ ϱF cBox BBoxF β hm₁ hcBox hfields hB ↦ ?_⟩
  obtain ⟨cAlg, hcAlg, halg⟩ := halgebra m₁ R₁ ϱF cBox BBoxF hm₁ hcBox hfields
  obtain ⟨P, ϱ, c₀, BBox, θ, Bd, c₄, κ, κ', a₄, a₅, B₅, t, -, -, hc₀, -, hrate, hθ, -, hBd, hc₄, hκ,
    hκ', ha₄, ha₅, hB₅, -, href⟩ := hB
  obtain ⟨aP, r, Ccf, haP, hr, hCcf, hchart⟩ := exists_backgroundConstraint_onGrid G hGc hL
  have hBd0 : 0 ≤ Bd := zero_le_one.trans hBd
  have hrad : 0 < retainedLinearisingRadius L c₄ κ κ' Bd := by
    have hL' : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
    exact lt_min (by positivity) (lt_min (by positivity) (by positivity))
  set Cpf := retainedPlaquetteCoefficient L R₁ BBox with hCpf
  have hCpf0 : 0 ≤ Cpf := zero_le_one.trans (le_max_left _ _)
  set a := min a₄ (retainedLinearisingRadius L c₄ κ κ' Bd) / 32 with ha
  have ha0 : 0 < a := by positivity
  have ha₄' : 32 * a ≤ a₄ := by linarith [min_le_left a₄ (retainedLinearisingRadius L c₄ κ κ' Bd)]
  have har : 32 * a ≤ retainedLinearisingRadius L c₄ κ κ' Bd := by
    linarith [min_le_right a₄ (retainedLinearisingRadius L c₄ κ κ' Bd)]
  set E : ℝ := (L : ℝ) ^ 3 * Real.exp (P.rate * L) with hE
  refine ⟨max ϱ (max ϱF (6 * (L : ℝ) * R₁ * (L : ℝ) ^ m₁)), a, ha0, fun b hb ↦ ?_⟩
  -- every condition on `α₀` and `ρ` is a bound by a positive number
  obtain ⟨c, hc, hsmall⟩ : ∃ c : ℝ, 0 < c ∧ ∀ α₀ ρ : ℝ, 0 ≤ α₀ → α₀ ≤ c → 0 ≤ ρ → ρ ≤ c →
      α₀ ≤ c₀ ∧ α₀ ≤ aP ∧ α₀ ≤ cAlg ∧ ((L : ℝ) ^ m₁ + 1) * (Cpf * α₀) ≤ a₅ ∧ ρ < r ∧
        Bd * (Ccf * ρ) ≤ a ∧ Ccf * ρ ≤ a₅ ∧ B₅ * (Cpf * α₀ + Ccf * ρ) ≤ b ∧
        6 * Bd * ((L : ℝ) ^ 3 * α₀) ≤ a / 4 ∧
        Bd * (Bd * E ^ 2 * ((L : ℝ) ^ 3 * α₀)) ≤ 1 / 8 := by
    have hev : ∀ᶠ c in 𝓝[>] (0 : ℝ), c < c₀ ∧ c < aP ∧ c < cAlg ∧
        ((L : ℝ) ^ m₁ + 1) * (Cpf * c) < a₅ ∧ c < r ∧ Bd * (Ccf * c) < a ∧ Ccf * c < a₅ ∧
        B₅ * (Cpf * c + Ccf * c) < b ∧ 6 * Bd * ((L : ℝ) ^ 3 * c) < a / 4 ∧
        Bd * (Bd * E ^ 2 * ((L : ℝ) ^ 3 * c)) < 1 / 8 := by
      have hlt {f : ℝ → ℝ} (hf : Continuous f) (h0 : f 0 = 0) {b : ℝ} (hb : 0 < b) :
          ∀ᶠ c in 𝓝[>] (0 : ℝ), f c < b :=
        nhdsWithin_le_nhds (hf.continuousAt.eventually_lt continuousAt_const (by rwa [h0]))
      refine (hlt continuous_id rfl hc₀).and <| (hlt continuous_id rfl haP).and <|
        (hlt continuous_id rfl hcAlg).and <|
        (hlt (by fun_prop) (by simp) ha₅).and <| (hlt continuous_id rfl hr).and <|
        (hlt (by fun_prop) (by simp) ha0).and <| (hlt (by fun_prop) (by simp) ha₅).and <|
        (hlt (by fun_prop) (by simp) hb).and <|
        (hlt (by fun_prop) (by simp) (by positivity)).and
          (hlt (by fun_prop) (by simp) (by norm_num))
    obtain ⟨c, h, hc⟩ := (hev.and self_mem_nhdsWithin).exists
    refine ⟨c, hc, fun α₀ ρ hα hαc hρ hρc ↦ ?_⟩
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := h
    refine ⟨hαc.trans h1.le, hαc.trans h2.le, hαc.trans h3.le, le_trans ?_ h4.le, hρc.trans_lt h5,
      le_trans ?_ h6.le, le_trans ?_ h7.le, le_trans ?_ h8.le, le_trans ?_ h9.le,
      le_trans ?_ h10.le⟩ <;> gcongr
  refine ⟨c, hc, fun S hSL hSm hSR hϱ hT ΩD hΩ hW hcell Z hZ U₀ α₀ hα₀ hα₀c hU₀ hb₀ ρ hρ hρc F hF ↦
    ?_⟩
  subst hF
  set F := retainedBaseGaugeExtension (S := S) Z U₀
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := hsmall α₀ ρ hα₀.le hα₀c hρ hρc
  have hm₂ : 2 ≤ S.mM := hSm ▸ hm.trans hm₁
  have hRM : 2 * S.L ≤ S.R * S.L ^ S.mM :=
    (by omega : 2 * S.L ≤ S.R).trans (Nat.le_mul_of_pos_right _ (pow_pos S.Lpos _))
  have hT16 : 16 ≤ ellT S.L S.mT := by
    have h8 : 8 ≤ S.L ^ S.mT := by have := pow_pos S.Lpos m₁; omega
    have h8' : (8 : ℝ) ≤ (S.L : ℝ) ^ S.mT := by exact_mod_cast h8
    change 16 ≤ 2 * (S.L : ℝ) ^ S.mT
    linarith only [h8']
  have hrefS := href S hSL hSm ((le_max_left _ _).trans hϱ) hT16 hT ΩD hΩ hW hcell Z hZ U₀ α₀
    hα₀.le h1 (fun i x _ ↦ hU₀ i x) hb₀ h4
  obtain ⟨halgS, hrem⟩ := halg S hSL hSm hSR ((le_max_right _ _).trans hϱ) hT ΩD hΩ hW hcell Z hZ U₀
    α₀ hα₀ h3 hU₀ hb₀
  obtain ⟨hCh, hLie, -⟩ := hchart S hSL hm₂ hRM ΩD hΩ hW hG m₁ R₁ Z hZ U₀ α₀ hα₀.le h2 hb₀ F
    rfl hrefS.group hrefS.rows
  subst hSL
  exact hrefS.hasFixedPointFamily hΩ hm₂ hRM hrate.le hθ.le hBd hκ.le hB₅ hα₀.le halgS
    (fun i x ↦ AverageHolo.carrier_le_complexified G hGc hconn (hrefS.group i x)) hc₁ hC₃ hrem hCh
    hCcf.le hLie ha0 ha₄' har h5 h6 h7 h8 h9 h10

end CoreLean.RetainedVariational
