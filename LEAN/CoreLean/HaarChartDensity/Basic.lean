module

public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.MeasureTheory.Group.ModularCharacter
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Topology.MetricSpace.Thickening
public import Mathlib.Analysis.Calculus.FDeriv.Basic

@[expose] public section

/-!
# Exponential charts of compact groups

An `ExpChart K E` is a chart of a compact group `K` by a ball of a finite-dimensional real normed space `E`, with the
properties of the exponential coordinates of a compact Lie group:

* `φ : E → K` is continuous, `φ 0 = 1`, `φ (-X) = (φ X)⁻¹`, and `φ` maps the ball `B = {‖X‖ < R}` onto an open set
  `U = φ(B)`;
* `log : K → E` inverts `φ` on `B` and is continuous on `U`;
* the group law in the chart, `Ψ X Y = log (φ X * φ Y)`, has a derivative `D X Y` in its second argument on the open
  set `O` of the pairs `X, Y ∈ B` with `φ X * φ Y ∈ U`, jointly continuous there.

This file derives the local group law and its identities from these properties, the uniform radii given by
compactness, and the right invariance of the Haar measure of a compact group.
-/

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal

noncomputable section

namespace HaarChartDensity

/-- An exponential chart of the group `K` by the normed space `E`. -/
structure ExpChart (K : Type*) [Group K] [TopologicalSpace K] (E : Type*) [NormedAddCommGroup E]
    [NormedSpace ℝ E] where
  /-- the chart -/
  φ : E → K
  /-- its inverse on the image of the ball -/
  log : K → E
  /-- the radius of the ball -/
  R : ℝ
  R_pos : 0 < R
  continuous_φ : Continuous φ
  log_φ : ∀ X, ‖X‖ < R → log (φ X) = X
  φ_zero : φ 0 = 1
  φ_neg : ∀ X, φ (-X) = (φ X)⁻¹
  isOpen_image : IsOpen (φ '' ball 0 R)
  continuousOn_log : ContinuousOn log (φ '' ball 0 R)
  /-- the derivative of the group law in its second argument -/
  D : E → E → (E →L[ℝ] E)
  hasFDerivAt : ∀ X Y, ‖X‖ < R → ‖Y‖ < R → φ X * φ Y ∈ φ '' ball 0 R →
    HasFDerivAt (fun Z => log (φ X * φ Z)) (D X Y) Y
  continuousOn_D : ContinuousOn (fun p : E × E => D p.1 p.2)
    {p | ‖p.1‖ < R ∧ ‖p.2‖ < R ∧ φ p.1 * φ p.2 ∈ φ '' ball 0 R}

namespace ExpChart

variable {K : Type*} [Group K] [TopologicalSpace K] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  (c : ExpChart K E)

/-- The image `U = φ(B)` of the ball. -/
def U : Set K := c.φ '' ball 0 c.R

/-- The group law in the chart. -/
def Ψ (X Y : E) : E := c.log (c.φ X * c.φ Y)

/-- The domain of the group law: `X, Y ∈ B` and `φ X * φ Y ∈ U`. -/
def O : Set (E × E) := {p | ‖p.1‖ < c.R ∧ ‖p.2‖ < c.R ∧ c.φ p.1 * c.φ p.2 ∈ c.U}

lemma mem_U_iff {V : K} : V ∈ c.U ↔ ∃ X, ‖X‖ < c.R ∧ c.φ X = V := by
  simp only [U, mem_image, mem_ball, dist_zero_right]

lemma φ_mem_U {X : E} (hX : ‖X‖ < c.R) : c.φ X ∈ c.U := c.mem_U_iff.2 ⟨X, hX, rfl⟩

lemma one_mem_U : (1 : K) ∈ c.U := by
  rw [← c.φ_zero]; exact c.φ_mem_U (by rw [norm_zero]; exact c.R_pos)

lemma φ_log {V : K} (hV : V ∈ c.U) : c.φ (c.log V) = V ∧ ‖c.log V‖ < c.R := by
  obtain ⟨X, hX, rfl⟩ := c.mem_U_iff.1 hV
  rw [c.log_φ X hX]; exact ⟨rfl, hX⟩

lemma injOn : InjOn c.φ (ball 0 c.R) := fun X hX Y hY h => by
  rw [mem_ball, dist_zero_right] at hX hY
  rw [← c.log_φ X hX, ← c.log_φ Y hY, h]

lemma isOpen_O [IsTopologicalGroup K] : IsOpen c.O := by
  have h : c.O = {p : E × E | ‖p.1‖ < c.R} ∩ ({p : E × E | ‖p.2‖ < c.R} ∩
      (fun p : E × E => c.φ p.1 * c.φ p.2) ⁻¹' c.U) := rfl
  rw [h]
  exact (isOpen_lt (continuous_fst (X := E) (Y := E)).norm continuous_const).inter
    ((isOpen_lt (continuous_snd (X := E) (Y := E)).norm continuous_const).inter (c.isOpen_image.preimage
      ((c.continuous_φ.comp continuous_fst).mul (c.continuous_φ.comp continuous_snd))))

/-- The group law: on `O`, `Ψ X Y ∈ B` and `φ (Ψ X Y) = φ X * φ Y`. -/
lemma Ψ_spec {X Y : E} (h : (X, Y) ∈ c.O) : ‖c.Ψ X Y‖ < c.R ∧ c.φ (c.Ψ X Y) = c.φ X * c.φ Y :=
  ⟨(c.φ_log h.2.2).2, (c.φ_log h.2.2).1⟩

lemma continuousOn_Ψ [IsTopologicalGroup K] :
    ContinuousOn (fun p : E × E => c.Ψ p.1 p.2) c.O := by
  have h1 : Continuous fun p : E × E => c.φ p.1 * c.φ p.2 :=
    (c.continuous_φ.comp continuous_fst).mul (c.continuous_φ.comp continuous_snd)
  exact c.continuousOn_log.comp h1.continuousOn fun p hp => hp.2.2

/-- `Ψ(-X, Ψ(X, Y)) = Y` on `O`. -/
lemma Ψ_neg_Ψ {X Y : E} (h : (X, Y) ∈ c.O) : (-X, c.Ψ X Y) ∈ c.O ∧ c.Ψ (-X) (c.Ψ X Y) = Y := by
  obtain ⟨h1, h2⟩ := c.Ψ_spec h
  have e : c.φ (-X) * c.φ (c.Ψ X Y) = c.φ Y := by rw [c.φ_neg, h2, inv_mul_cancel_left]
  refine ⟨⟨by rw [norm_neg]; exact h.1, h1, by rw [e]; exact c.φ_mem_U h.2.1⟩, ?_⟩
  rw [Ψ, e, c.log_φ Y h.2.1]

/-- `Ψ(Ψ(Z, W), -W) = Z` on `O`. -/
lemma Ψ_Ψ_neg {Z W : E} (h : (Z, W) ∈ c.O) : (c.Ψ Z W, -W) ∈ c.O ∧ c.Ψ (c.Ψ Z W) (-W) = Z := by
  obtain ⟨h1, h2⟩ := c.Ψ_spec h
  have e : c.φ (c.Ψ Z W) * c.φ (-W) = c.φ Z := by rw [c.φ_neg, h2, mul_inv_cancel_right]
  refine ⟨⟨h1, by rw [norm_neg]; exact h.2.1, by rw [e]; exact c.φ_mem_U h.1⟩, ?_⟩
  rw [Ψ, e, c.log_φ Z h.1]

/-- `Ψ(X, Ψ(-X, Z)) = Z` when `(-X, Z) ∈ O`. -/
lemma Ψ_Ψ_neg_left {X Z : E} (h : (-X, Z) ∈ c.O) : (X, c.Ψ (-X) Z) ∈ c.O ∧ c.Ψ X (c.Ψ (-X) Z) = Z := by
  have := c.Ψ_neg_Ψ h
  rwa [neg_neg] at this

lemma Ψ_zero_right {Z : E} (hZ : ‖Z‖ < c.R) : (Z, 0) ∈ c.O ∧ c.Ψ Z 0 = Z := by
  have e : c.φ Z * c.φ 0 = c.φ Z := by rw [c.φ_zero, mul_one]
  refine ⟨⟨hZ, by rw [norm_zero]; exact c.R_pos, by rw [e]; exact c.φ_mem_U hZ⟩, ?_⟩
  rw [Ψ, e, c.log_φ Z hZ]

lemma Ψ_zero_left {Z : E} (hZ : ‖Z‖ < c.R) : (0, Z) ∈ c.O ∧ c.Ψ 0 Z = Z := by
  have e : c.φ 0 * c.φ Z = c.φ Z := by rw [c.φ_zero, one_mul]
  refine ⟨⟨by rw [norm_zero]; exact c.R_pos, hZ, by rw [e]; exact c.φ_mem_U hZ⟩, ?_⟩
  rw [Ψ, e, c.log_φ Z hZ]

lemma Ψ_neg_self {X : E} (hX : ‖X‖ < c.R) : (-X, X) ∈ c.O ∧ c.Ψ (-X) X = 0 := by
  have e : c.φ (-X) * c.φ X = c.φ 0 := by rw [c.φ_neg, inv_mul_cancel, c.φ_zero]
  refine ⟨⟨by rw [norm_neg]; exact hX, hX, by rw [e]; exact c.φ_mem_U (by rw [norm_zero]; exact c.R_pos)⟩, ?_⟩
  rw [Ψ, e, c.log_φ 0 (by rw [norm_zero]; exact c.R_pos)]

/-! ### Uniform radii -/

/-- A uniform radius around a compact subset of an open set on which a function is continuous. -/
lemma uniform_radius {F : Type*} [PseudoMetricSpace F] [ProperSpace F] {G' : Type*} [PseudoMetricSpace G']
    {S O' : Set F} (hS : IsCompact S) (hO : IsOpen O') (hSO : S ⊆ O') {f : F → G'} (hf : ContinuousOn f O')
    {ε : ℝ} (hε : 0 < ε) : ∃ δ > 0, ∀ p ∈ S, ∀ q, dist q p ≤ δ → q ∈ O' ∧ dist (f q) (f p) < ε := by
  obtain ⟨δ₀, hδ₀, hsub⟩ := hS.exists_cthickening_subset_open hO hSO
  have hT : IsCompact (cthickening δ₀ S) := hS.cthickening
  obtain ⟨d, hd, hdT⟩ := Metric.uniformContinuousOn_iff.1 (hT.uniformContinuousOn_of_continuous (hf.mono hsub)) ε hε
  refine ⟨min δ₀ (d / 2), lt_min hδ₀ (by linarith), fun p hp q hq => ?_⟩
  have hqT : q ∈ cthickening δ₀ S :=
    mem_cthickening_of_dist_le q p δ₀ S hp (hq.trans (min_le_left _ _))
  refine ⟨hsub hqT, hdT q hqT p (self_subset_cthickening S hp) (lt_of_le_of_lt (hq.trans (min_le_right _ _))
    (by linarith))⟩

variable [IsTopologicalGroup K] [ProperSpace E]

/-- **Translations by small elements**: for `0 < η < R` and `ε > 0` there is `δ > 0` with `(Z, W) ∈ O` and
`‖Ψ(Z, W) - Z‖ < ε` for `‖Z‖ ≤ R - η` and `‖W‖ ≤ δ`. -/
lemma exists_delta {η ε : ℝ} (hη : 0 < η) (hε : 0 < ε) :
    ∃ δ > 0, ∀ Z W : E, ‖Z‖ ≤ c.R - η → ‖W‖ ≤ δ → (Z, W) ∈ c.O ∧ ‖c.Ψ Z W - Z‖ < ε := by
  set S : Set (E × E) := (fun Z => (Z, (0 : E))) '' closedBall 0 (c.R - η)
  have hS : IsCompact S := (isCompact_closedBall _ _).image (continuous_id.prodMk continuous_const)
  have hSO : S ⊆ c.O := by
    rintro _ ⟨Z, hZ, rfl⟩
    rw [mem_closedBall, dist_zero_right] at hZ
    exact (c.Ψ_zero_right (by linarith)).1
  obtain ⟨δ, hδ, h⟩ := uniform_radius hS c.isOpen_O hSO c.continuousOn_Ψ hε
  refine ⟨δ, hδ, fun Z W hZ hW => ?_⟩
  have hp : (Z, (0 : E)) ∈ S := ⟨Z, by rw [mem_closedBall, dist_zero_right]; exact hZ, rfl⟩
  have hd : dist (Z, W) (Z, (0 : E)) ≤ δ := by
    rw [Prod.dist_eq, dist_self, dist_zero_right, max_eq_right (norm_nonneg _)]; exact hW
  obtain ⟨hq, hlt⟩ := h _ hp _ hd
  refine ⟨hq, ?_⟩
  simp only at hlt
  rwa [(c.Ψ_zero_right (by linarith)).2, dist_eq_norm] at hlt

/-- **Inverse translations**: for `0 < η < R` and `ε > 0` there is `ρ > 0` with `(-X, Z) ∈ O` and `‖Ψ(-X, Z)‖ < ε`
for `‖X‖ ≤ R - η` and `‖Z - X‖ ≤ ρ`. -/
lemma exists_rho {η ε : ℝ} (hη : 0 < η) (hε : 0 < ε) :
    ∃ ρ > 0, ∀ X Z : E, ‖X‖ ≤ c.R - η → ‖Z - X‖ ≤ ρ → (-X, Z) ∈ c.O ∧ ‖c.Ψ (-X) Z‖ < ε := by
  set S : Set (E × E) := (fun X => (-X, X)) '' closedBall 0 (c.R - η)
  have hS : IsCompact S := (isCompact_closedBall _ _).image (continuous_neg.prodMk continuous_id)
  have hSO : S ⊆ c.O := by
    rintro _ ⟨X, hX, rfl⟩
    rw [mem_closedBall, dist_zero_right] at hX
    exact (c.Ψ_neg_self (by linarith)).1
  obtain ⟨ρ, hρ, h⟩ := uniform_radius hS c.isOpen_O hSO c.continuousOn_Ψ hε
  refine ⟨ρ, hρ, fun X Z hX hZ => ?_⟩
  have hp : (-X, X) ∈ S := ⟨X, by rw [mem_closedBall, dist_zero_right]; exact hX, rfl⟩
  have hd : dist (-X, Z) (-X, X) ≤ ρ := by
    rw [Prod.dist_eq, dist_self, dist_eq_norm, max_eq_right (norm_nonneg _)]; exact hZ
  obtain ⟨hq, hlt⟩ := h _ hp _ hd
  refine ⟨hq, ?_⟩
  simp only at hlt
  rwa [(c.Ψ_neg_self (by linarith)).2, dist_zero_right] at hlt

end ExpChart

/-! ### The Haar measure of a compact group -/

section Compact

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G]

/-- A Haar measure on a compact group is right invariant: right translation multiplies it by the modular character,
and it preserves the finite nonzero total mass. (As in `Libraries/PeterWeyl`, `PeterWeyl/Basic.lean`.) -/
theorem isMulRightInvariant_of_compactSpace (μ : Measure G) [μ.IsHaarMeasure] : μ.IsMulRightInvariant := by
  refine ⟨fun g => ?_⟩
  have hmap := Measure.map_right_mul_eq_modularCharacterFun_smul μ g
  have huniv := congrArg (fun ν : Measure G => ν Set.univ) hmap
  simp only [Measure.map_apply (measurable_mul_const g) MeasurableSet.univ, Set.preimage_univ,
    Measure.smul_apply, ENNReal.smul_def, smul_eq_mul] at huniv
  have hne : μ Set.univ ≠ 0 := isOpen_univ.measure_ne_zero μ Set.univ_nonempty
  have hone : (Measure.modularCharacterFun g : ℝ≥0∞) = 1 := by
    rw [← ENNReal.mul_left_inj hne (measure_ne_top μ Set.univ), one_mul]
    exact huniv.symm
  rw [hmap, ENNReal.coe_eq_one.1 hone, one_smul]

end Compact

end HaarChartDensity

end
