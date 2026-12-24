module

public import CoreLean.LAChartTransport
public import CoreLean.LAChartUnique
public import CoreLean.LAOpsTransport
public import CoreLean.LAGradTransport
public import CoreLean.LACubeNorm2
public import CoreLean.GridGoodNear
public import CoreLean.LACubeCrit2
public import CoreLean.LAJRD4

@[expose] public section

/-! # The comparison solutions of the charts of corresponding cubes

BALABAN_CORE.tex, proof of `prop:localised-action`(ii), the grid maps: the comparison solution `φ₁(B)` of a chart of the
reblocked minimal sequence of `□₀` (the setting `A`) and the comparison solution `φ₂(B')` of a chart of the reblocked
minimal sequence of the corresponding cube (the setting `A'`) are carried into each other by the grid map,
`τ_*φ₁(B) = φ₂(B')`, `B'` the data `B` carried to the retained bonds of the second setting (`rowMap`).

For real `B` of a small ball this is the uniqueness clause of `thm:critical`(ii) for the second chart
(`comparison_transport_real`), whose six hypotheses are the transports of the support, of reality, of `R_D D^* = 0`,
of the field norm, of the criticality on the support and of the constraint rows (`transportF1L_piF1`,
`transportF1L_lie`, `JRD_transport`, `fieldNorm_cube_le`, `critical_transport`, `rows_transport`). The box conditions of
these transports follow from one depth condition: the box of the radius `R` about each fine site of the inner domain
lies in `X`. For data with values in `𝔤^c` of the ball of the smaller radius the identity follows by analytic
continuation, both sides being analytic in `B` (`retained_background_extend_real_lie_identity`,
`eq_lieC_of_small_ball`), after composing with the projection `zeroOff` onto the retained bonds of the inner domain,
which fixes the data considered.
* `zeroOffL`, `norm_zeroOff_le`, `zeroOff_zeroOff`, `zeroOff_mem`, `rowMapL`, `transportF1L_map_supp`,
  `cube_comparison_transport`. -/

open Set
open scoped Classical Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace GridMaps

open Lattices WalkFamilies SequenceAverages LatticePaths RetainedSmallField SequenceIndex RetainedGauge
  RetainedUnit MultiscaleAverages RetainedVariational RelativeAverage WalkLocal PairConcrete
  BlockFormDirichlet.LayerBump SequenceOperators

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

namespace WGrid

/-- **The projection onto the retained bonds of a set** as a continuous linear map. -/
def zeroOffL (T : SeqDom) (W : Set (Site (SequenceAverages.N0 T))) : (LBond T → Mat) →L[ℂ] (LBond T → Mat) :=
  LinearMap.toContinuousLinearMap
    { toFun := zeroOff T W
      map_add' := fun B₁ B₂ => funext fun c => by
        show zeroOff T W (B₁ + B₂) c = zeroOff T W B₁ c + zeroOff T W B₂ c
        unfold zeroOff
        split_ifs <;> simp
      map_smul' := fun a B₁ => funext fun c => by
        show zeroOff T W (a • B₁) c = a • zeroOff T W B₁ c
        unfold zeroOff
        split_ifs <;> simp }

lemma zeroOffL_apply (T : SeqDom) (W : Set (Site (SequenceAverages.N0 T))) (B : LBond T → Mat) :
    zeroOffL T W B = zeroOff T W B := rfl

/-- The projection does not increase the norm. -/
lemma norm_zeroOff_le (T : SeqDom) (W : Set (Site (SequenceAverages.N0 T))) (B : LBond T → Mat) :
    ‖zeroOff T W B‖ ≤ ‖B‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg B)).2 fun c => ?_
  unfold zeroOff
  split_ifs
  · exact norm_le_pi_norm B c
  · rw [norm_zero]; exact norm_nonneg B

/-- The projection is idempotent. -/
lemma zeroOff_zeroOff (T : SeqDom) (W : Set (Site (SequenceAverages.N0 T))) (B : LBond T → Mat) :
    zeroOff T W (zeroOff T W B) = zeroOff T W B := by
  funext c
  unfold zeroOff
  split_ifs <;> rfl

/-- The projection keeps the values in a submodule containing `0`. -/
lemma zeroOff_mem (T : SeqDom) (W : Set (Site (SequenceAverages.N0 T))) {B : LBond T → Mat} {s : Set Mat}
    (h0 : (0 : Mat) ∈ s) (hB : ∀ c, B c ∈ s) (c : LBond T) : zeroOff T W B c ∈ s := by
  unfold zeroOff
  split_ifs
  · exact hB c
  · exact h0

variable (G : WGrid) {m₁ mc m : ℕ} (hm : m ≤ G.T.k) (hm' : m ≤ G.T'.k) (hmc : mc ≤ G.T.mT)
  (hmc' : mc ≤ G.T'.mT) (Z : Set (Tor (ellT G.T.L G.T.mT))) (Z' : Set (Tor (ellT G.T'.L G.T'.mT)))
  {W : Set (Site (SequenceAverages.N0 G.T))} (hW : W ⊆ G.X)
  (hΩ : ∀ i, 1 ≤ i → i ≤ m → G.T'.ef ⁻¹' minimalDomain G.T' m₁ mc Z' i =
      G.τ.map '' (G.T.ef ⁻¹' minimalDomain G.T m₁ mc Z i))
  (hΩX : ∀ i, 1 ≤ i → i ≤ m → G.T.ef ⁻¹' minimalDomain G.T m₁ mc Z i ⊆ G.X)
  (hmM : m ≤ G.T.mM + G.n + 1) (hsm : 2 * G.S.L ^ m < SequenceAverages.N0 G.T)
  (hsm' : 2 * G.S.L ^ m < SequenceAverages.N0 G.T')

local notation "M" => minimalSeq G.T m₁ mc Z m hm hmc
local notation "M'" => minimalSeq G.T' m₁ mc Z' m hm' hmc'

/-- **The carrying of data to the second setting** as a continuous linear map. -/
def rowMapL : (LBond (M) → Mat) →L[ℂ] (LBond (M') → Mat) :=
  LinearMap.toContinuousLinearMap
    { toFun := G.rowMap hm hm' hmc hmc' Z Z' hW hΩ hΩX hmM hsm hsm'
      map_add' := fun B₁ B₂ => funext fun c' => by
        show G.rowMap hm hm' hmc hmc' Z Z' hW hΩ hΩX hmM hsm hsm' (B₁ + B₂) c' =
          G.rowMap hm hm' hmc hmc' Z Z' hW hΩ hΩX hmM hsm hsm' B₁ c' +
            G.rowMap hm hm' hmc hmc' Z Z' hW hΩ hΩX hmM hsm hsm' B₂ c'
        unfold rowMap
        split_ifs <;> simp
      map_smul' := fun a B₁ => funext fun c' => by
        show G.rowMap hm hm' hmc hmc' Z Z' hW hΩ hΩX hmM hsm hsm' (a • B₁) c' =
          a • G.rowMap hm hm' hmc hmc' Z Z' hW hΩ hΩX hmM hsm hsm' B₁ c'
        unfold rowMap
        split_ifs <;> simp }

lemma rowMapL_apply (B : LBond (M) → Mat) :
    G.rowMapL hm hm' hmc hmc' Z Z' hW hΩ hΩX hmM hsm hsm' B = G.rowMap hm hm' hmc hmc' Z Z' hW hΩ hΩX hmM hsm hsm' B :=
  rfl

/-- **A form vanishing off `Y` is carried pointwise at the sites of `X`.** -/
lemma transportF1L_map_supp {Y : Set (Site (SequenceAverages.N0 G.T))} (A₀ : Form1 N (SequenceAverages.N0 G.T))
    (hA₀ : ∀ μ z, z ∉ Y → A₀ μ z = 0) {z : Site (SequenceAverages.N0 G.T)} (hz : z ∈ G.X) (μ : Fin 4) :
    G.τ.transportF1L Y A₀ (G.τ.σ μ) (G.τ.map z) = A₀ μ z := by
  rw [GridMap.transportF1L_apply, G.τ.transportL_eq_X _ (hA₀ μ), G.τ.transportL_map_mem _ hz hz]

end WGrid

namespace WGrid

variable (G : WGrid) {Gg : GaugeGroup N} {hG : Gg.LieInput} [NeZero N] (P : DerivedConstants hG G.T.L) {mc m : ℕ}
  (hm : m ≤ G.T.k) (hm' : m ≤ G.T'.k) (hmc : mc ≤ G.T.mT) (hmc' : mc ≤ G.T'.mT)
  (Z : Set (Tor (ellT G.T.L G.T.mT))) (Z' : Set (Tor (ellT G.T'.L G.T'.mT))) (hm₁ : P.m₁ ≤ mc)

local notation "M" => minimalSeq G.T P.m₁ mc Z m hm hmc
local notation "M'" => minimalSeq G.T' P.m₁ mc Z' m hm' hmc'
local notation "A" => retainedBaseReblock (M) P.m₁ hm₁ (retained_base_cells hm₁)
local notation "A'" => retainedBaseReblock (M') P.m₁ hm₁ (retained_base_cells hm₁)

/-- **The comparison solutions of the charts of corresponding cubes are carried into each other** (see the module
documentation): for data `B` with values in `𝔤^c`, of norm less than the radii of both charts, and vanishing off the
retained bonds of the inner domain, `τ_*φ₁(B) = φ₂(B')`. -/
theorem cube_comparison_transportN (hGc : IsClosed Gg.mats)
    (hΩ : ∀ i, 1 ≤ i → i ≤ m → G.T'.ef ⁻¹' minimalDomain G.T' P.m₁ mc Z' i =
      G.τ.map '' (G.T.ef ⁻¹' minimalDomain G.T P.m₁ mc Z i))
    (hΩX : ∀ i, 1 ≤ i → i ≤ m → G.T.ef ⁻¹' minimalDomain G.T P.m₁ mc Z i ⊆ G.X)
    (hmM : m ≤ G.T.mM + G.n + 1) (n' : ℕ) (hvd : G.τ.isId = false → ∀ μ, ((G.T.L ^ (P.m₁ + n' + 1) : ℕ) : ℤ) ∣ G.τ.v μ)
    (hmn' : m ≤ P.m₁ + n' + 1)
    (hsm : 2 * G.S.L ^ m < SequenceAverages.N0 G.T) (hsm' : 2 * G.S.L ^ m < SequenceAverages.N0 G.T')
    (hZX : G.T.ef ⁻¹' Z ⊆ G.X) (hZZ : G.T'.ef ⁻¹' Z' = G.τ.map '' (G.T.ef ⁻¹' Z))
    (ΩD : Set (Tor (ellT G.T.L G.T.mT))) (ΩD' : Set (Tor (ellT G.T'.L G.T'.mT)))
    (hRM : 2 * (A).L ≤ (A).R * (A).L ^ (A).mM) (hWide : (A).IsWide ΩD)
    (hWX : G.T.ef ⁻¹' ΩD ⊆ G.X) (hW' : G.τ.map '' (G.T.ef ⁻¹' ΩD) = G.T'.ef ⁻¹' ΩD')
    (R : ℕ) (hR1 : 1 ≤ R)
    (hbox : ∀ y, G.T.ef y ∈ ΩD → ∀ w : Fin 4 → ℤ, (∀ i, |w i| ≤ (R : ℤ)) → ofs y w ∈ G.X)
    (hRN : 4 * (R : ℤ) < (SequenceAverages.N0 G.T : ℤ)) (hRN' : 4 * (R : ℤ) < (SequenceAverages.N0 G.T' : ℤ))
    (hRR : ∀ j ≤ m, 2 * (Blocks.half G.T.L j : ℤ) + (radW (SequenceAverages.hS G.T) j : ℤ) + 1 ≤ (R : ℤ))
    (hRrad : ∀ j ≤ m, (radL (SequenceAverages.hS G.T) j 0 : ℤ) ≤ (R : ℤ))
    (hRb : ∀ j ≤ m, (G.S.L : ℤ) ^ (j - 1) * (((4 * SequenceAverages.hS (M) + 1 : ℕ) : ℤ) + 1) +
      ((G.S.L ^ j : ℕ) : ℤ) ≤ (R : ℤ))
    (hRs : ∀ c : LBond (M),
      2 * (G.S.L ^ (c.1.1 - 1) * (4 * SequenceAverages.hS (M) + 1 + 1)) < SequenceAverages.N0 G.T)
    (hRs' : ∀ c : LBond (M),
      2 * (G.S.L ^ (c.1.1 - 1) * (4 * SequenceAverages.hS (M) + 1 + 1)) < SequenceAverages.N0 G.T')
    (hNbig : ∀ c : LBond (M), ∀ j < c.1.1, 2 * ((7 * SequenceAverages.hS (M) + 2 : ℕ) : ℤ) <
      (MultiscaleAverages.nn (SequenceAverages.hS (M)) (M).mT (M).k j : ℤ))
    (hNbig' : ∀ c : LBond (M), ∀ j < c.1.1, 2 * ((7 * SequenceAverages.hS (M) + 2 : ℕ) : ℤ) <
      (MultiscaleAverages.nn (SequenceAverages.hS (M')) (M').mT (M').k j : ℤ))
    (V₀ : LBond (A) → (Matrix (Fin N) (Fin N) ℂ)ˣ) (V₀' : LBond (A') → (Matrix (Fin N) (Fin N) ℂ)ˣ)
    (hV₀ : ∀ c hc hend, V₀' (G.minLbMap hm hm' hmc hmc' Z Z' hΩ hΩX hmM hsm hsm' c hc hend) = V₀ c)
    -- for permuted directions the layer configurations of the reference data do not depend on the first path
    (hgd : G.τ.σ = 1 ∨ DataGood (M) V₀ ∧ ∀ l, 4 * SequenceAverages.hS (M) + 4 ≤
      MultiscaleAverages.nn (SequenceAverages.hS (M)) (M).mT (M).k l)
    (D₁ : Form1 N (SequenceAverages.N0 (A)) → BlockFormDirichlet.retainedLayerBonds (A) ΩD → Mat)
    (F₁ : lieForms (n := SequenceAverages.N0 (A)) hG → Form1 N (SequenceAverages.N0 (A)))
    (D₂ : Form1 N (SequenceAverages.N0 (A')) → BlockFormDirichlet.retainedLayerBonds (A') ΩD' → Mat)
    (F₂ : lieForms (n := SequenceAverages.N0 (A')) hG → Form1 N (SequenceAverages.N0 (A')))
    {r₁ δ βb B₆ B₆' r₂ δ' βb' B₆₂ B₆₂' : ℝ}
    (hInner₁ : RetainedSupportedInnerBackgroundAt (S := A) hG ΩD oneC V₀ D₁ F₁ r₁ δ βb B₆ B₆')
    (hInner₂ : RetainedSupportedInnerBackgroundAt (S := A') hG ΩD' oneC V₀' D₂ F₂ r₂ δ' βb' B₆₂ B₆₂')
    (hCov₁ : RetainedSupportInnerCovariance hG (A) ΩD oneC V₀ D₁ F₁ r₁)
    (hCov₂ : RetainedSupportInnerCovariance hG (A') ΩD' oneC V₀' D₂ F₂ r₂)
    (B : LBond (A) → Mat) (hB : ‖B‖ < min r₁ r₂) (hBl : ∀ c, B c ∈ Gg.lieC)
    (hBz : zeroOff (M) (G.T.ef ⁻¹' ΩD) B = B) :
    G.τ.transportF1L (G.T.ef ⁻¹' ΩD) (retainedSupportedComparisonSolution (S := A) hG ΩD oneC V₀ D₁ F₁ B) =
      retainedSupportedComparisonSolution (S := A') hG ΩD' oneC V₀' D₂ F₂
        (G.rowMap hm hm' hmc hmc' Z Z' hWX hΩ hΩX hmM hsm hsm' B) := by
  obtain ⟨F₂', α, a₅, B₅, ha₅, hC₂⟩ := hCov₂.2.2
  have hRows₁ := hCov₁.2.1
  have hPhase₁ := hCov₁.1
  have hN : 3 ≤ SequenceAverages.N0 G.T := by have := G.N0_gt.1; omega
  have hN' : 3 ≤ SequenceAverages.N0 G.T' := by have := G.N0_gt.2; omega
  -- the depth of the inner domain
  have hYX : ∀ x ∈ G.T.ef ⁻¹' ΩD, ∀ w : Fin 4 → ℤ, (∀ i, |w i| ≤ 1) → ofs x w ∈ G.X := fun x hx w hw =>
    hbox x hx w (fun i => (hw i).trans (by exact_mod_cast hR1))
  have hrad : ∀ j ≤ m, 2 * (radL (SequenceAverages.hS G.T) j 0 + 1) < SequenceAverages.N0 G.T ∧
      2 * (radL (SequenceAverages.hS G.T) j 0 + 1) < SequenceAverages.N0 G.T' := fun j hj => by
    have := hRrad j hj
    constructor <;> omega
  have hcM : ∀ c : LBond (M), c.1.1 ≤ G.T.mM + G.n + 1 := fun c => (G.minSeq_scale_le hm hmc Z c).trans hmM
  -- the ends of a retained bond of the inner domain
  have hend : ∀ c ∈ BlockFormDirichlet.retainedLayerBonds (M) ΩD, G.T.ef (initialFine (M) c) ∈ ΩD := by
    intro c hc
    obtain ⟨h1, -⟩ := hc
    have e0 := ef_initialFine (M) c
    show (M).ef (initialFine (M) c) ∈ ΩD
    rw [e0]; exact h1
  have hsingle : ∀ (j : ℕ) (μ i : Fin 4), |(Pi.single μ ((G.S.L ^ j : ℕ) : ℤ) : Fin 4 → ℤ) i| ≤ ((G.S.L ^ j : ℕ) : ℤ) :=
    fun j μ i => by
      by_cases hi : i = μ
      · subst hi; simp
      · simp [Pi.single_eq_of_ne hi]
  have hbox₁ : ∀ c : LBond (M), c ∈ BlockFormDirichlet.retainedLayerBonds (M) ΩD →
      ∀ u : Fin 4 → ℤ, (∀ i, |u i| ≤ (G.S.L : ℤ) ^ (c.1.1 - 1) *
        (((4 * SequenceAverages.hS (M) + 1 : ℕ) : ℤ) + 1)) → ofs (initialFine (M) c) u ∈ G.X := fun c hc u hu =>
    hbox _ (hend c hc) u fun i => by
      have h1 := hRb c.1.1 (G.minSeq_scale_le hm hmc Z c)
      have h2 : (0 : ℤ) ≤ ((G.S.L ^ c.1.1 : ℕ) : ℤ) := Nat.cast_nonneg _
      have h3 := hu i
      linarith
  have hbox₂ : ∀ c : LBond (M), c ∈ BlockFormDirichlet.retainedLayerBonds (M) ΩD →
      ∀ u : Fin 4 → ℤ, (∀ i, |u i| ≤ (G.S.L : ℤ) ^ (c.1.1 - 1) *
        (((4 * SequenceAverages.hS (M) + 1 : ℕ) : ℤ) + 1)) →
        ofs (ofs (initialFine (M) c) (Pi.single c.1.2.2 ((G.S.L ^ c.1.1 : ℕ) : ℤ))) u ∈ G.X := fun c hc u hu => by
    rw [GridMaps.ofs_ofs]
    refine hbox _ (hend c hc) _ fun i => ?_
    have h1 := hRb c.1.1 (G.minSeq_scale_le hm hmc Z c)
    have h3 := hu i
    have h4 := hsingle c.1.1 c.1.2.2 i
    rw [Pi.add_apply]
    refine (abs_add_le _ _).trans ?_
    linarith
  -- the six transports
  have hJP : ∀ A₀, piF1 hG ((A).ef ⁻¹' ΩD) A₀ = A₀ →
      piF1 hG ((A').ef ⁻¹' ΩD') (G.τ.transportF1L (G.T.ef ⁻¹' ΩD) A₀) = G.τ.transportF1L (G.T.ef ⁻¹' ΩD) A₀ :=
    fun A₀ hA₀ => GridMap.transportF1L_piF1 hG G.τ hN hN' hWX hW' A₀ hA₀
  have hJreal : ∀ A₀ : Form1 N (SequenceAverages.N0 (A)), (∀ μ x, A₀ μ x ∈ Gg.lie) →
      ∀ μ x, G.τ.transportF1L (G.T.ef ⁻¹' ΩD) A₀ μ x ∈ Gg.lie :=
    fun A₀ hA₀ μ x => GridMap.transportF1L_lie G.τ _ A₀ hA₀ μ x
  have hvan : ∀ A₀ : Form1 N (SequenceAverages.N0 G.T), piF1 hG (G.T.ef ⁻¹' ΩD) A₀ = A₀ →
      ∀ μ x, x ∉ G.T.ef ⁻¹' ΩD → A₀ μ x = 0 := fun A₀ hA₀ μ x hx => by
    rw [← hA₀]
    exact piF1_apply_nmem hG (fun h => hx h.1)
  have hJn : ∀ A₀, piF1 hG ((A).ef ⁻¹' ΩD) A₀ = A₀ →
      landauFieldNorm (S := A') (oneC : Config N (SequenceAverages.N0 (A'))) (fun _ => 1)
          (G.τ.transportF1L (G.T.ef ⁻¹' ΩD) A₀) ≤
        landauFieldNorm (S := A) (oneC : Config N (SequenceAverages.N0 (A))) (fun _ => 1) A₀ :=
    fun A₀ hA₀ => G.fieldNorm_cube_le P hm hm' hmc hmc' Z Z' hm₁ hΩ hΩX _ hYX A₀ (hvan A₀ hA₀)
  have hJRD := fun A₀ hP h0 =>
    G.JRD_transportN hm hm' hmc hmc' Z Z' hm₁ hG hΩ hΩX n' hvd hmn' ΩD ΩD' hW' R hR1 hbox hRR hRN hRN' A₀ hP h0
  -- the real data of a small ball
  have hr₀ : 0 < min r₁ r₂ := lt_of_le_of_lt (norm_nonneg _) hB
  -- near `0` the configurations of the solution and of the data are good
  obtain ⟨ρg, hρg, hgood⟩ : ∃ ρg : ℝ, 0 < ρg ∧ ∀ B' : LBond (A) → Mat, ‖B'‖ < ρg →
      (G.τ.σ = 1 ∨ DataGood (M) (retainedBackgroundMovedData V₀ B') ∧ DataGood (M) V₀) ∧
      (G.τ.σ = 1 ∨ ∀ c : LBond (M), RemBox (SequenceAverages.hS (M)) (M).mT (M).k
        (oneC : Config N (SequenceAverages.N0 G.T))
        (aC (M) • retainedSupportedComparisonSolution (S := A) hG ΩD oneC V₀ D₁ F₁ B') c.1.1
        (SequenceAverages.crd (M) c.1.1 ((M).ef (initialFine (M) c))) 0) ∧
      (G.τ.σ = 1 ∨ ∀ (J : ℕ), J ≤ (M).k → ∀ x, LevGood (SequenceAverages.hS (M)) (M).mT (M).k
        (supportedConfigValue (M) (G.T.ef ⁻¹' ΩD) (restrictSupport (M) (G.T.ef ⁻¹' ΩD)
          (AverageHolo.moveC oneC (aC (M) • retainedSupportedComparisonSolution (S := A) hG ΩD oneC V₀ D₁ F₁ B')))) x J) := by
    rcases hgd with h1 | ⟨hV₀g, hnn⟩
    · exact ⟨1, one_pos, fun _ _ => ⟨Or.inl h1, Or.inl h1, Or.inl h1⟩⟩
    · have hφ0 : retainedSupportedComparisonSolution (S := A) hG ΩD oneC V₀ D₁ F₁ 0 = 0 := hInner₁.1
      have hr₁ : (0 : ℝ) ≤ r₁ := (hr₀.trans_le (min_le_left _ _)).le
      have hφc : Filter.Tendsto (retainedSupportedComparisonSolution (S := A) hG ΩD oneC V₀ D₁ F₁) (nhds 0) (nhds 0) := by
        have h := (hInner₁.2 0 (fun _ => CoreLean.RetainedSmallField.SignedPerm.lieC_zero hG)
          (by rw [norm_zero]; exact hr₁)).1.continuousAt
        unfold ContinuousAt at h
        rwa [hφ0] at h
      obtain ⟨ρg, hρg, hb⟩ := exists_good_radius (M) hnn V₀ hV₀g (G.T.ef ⁻¹' ΩD) _ hφc
      exact ⟨ρg, hρg, fun B' hB' => ⟨Or.inr ⟨(hb B' hB').1, hV₀g⟩, Or.inr (hb B' hB').2.1, Or.inr (hb B' hB').2.2⟩⟩
  set ρ : ℝ := min (min (min r₁ r₂) (a₅ / (|B₆| + 1))) ρg with hρdef
  have hpos : 0 < |B₆| + 1 := by positivity
  have hρ : 0 < ρ := lt_min (lt_min hr₀ (div_pos ha₅ hpos)) hρg
  have hρ' : ρ ≤ min r₁ r₂ := (min_le_left _ _).trans (min_le_left _ _)
  have hreal : ∀ B' : LBond (A) → Mat, ‖B'‖ < ρ → (∀ c, B' c ∈ Gg.lie) →
      zeroOff (M) (G.T.ef ⁻¹' ΩD) B' = B' →
      G.τ.transportF1L (G.T.ef ⁻¹' ΩD) (retainedSupportedComparisonSolution (S := A) hG ΩD oneC V₀ D₁ F₁ B') =
        retainedSupportedComparisonSolution (S := A') hG ΩD' oneC V₀' D₂ F₂
          (G.rowMap hm hm' hmc hmc' Z Z' hWX hΩ hΩX hmM hsm hsm' B') := by
    intro B' hB' hl hz
    have h1 : ‖B'‖ < r₁ := lt_of_lt_of_le hB' (hρ'.trans (min_le_left _ _))
    have h2 : ‖B'‖ < a₅ / (|B₆| + 1) := lt_of_lt_of_le hB' ((min_le_left _ _).trans (min_le_right _ _))
    obtain ⟨hgV, hgR, hgL⟩ := hgood B' (lt_of_lt_of_le hB' (min_le_right _ _))
    have e1 : B₆ * ‖B'‖ ≤ (|B₆| + 1) * ‖B'‖ :=
      mul_le_mul_of_nonneg_right ((le_abs_self B₆).trans (le_add_of_nonneg_right zero_le_one)) (norm_nonneg _)
    have e2 : (|B₆| + 1) * ‖B'‖ < (|B₆| + 1) * (a₅ / (|B₆| + 1)) := mul_lt_mul_of_pos_left h2 hpos
    rw [mul_div_cancel₀ _ hpos.ne'] at e2
    set φ := retainedSupportedComparisonSolution (S := A) hG ΩD oneC V₀ D₁ F₁ B' with hφ
    have hPφ := (hPhase₁ B' h1 hl).1
    -- the agreement of `φ` and its transport about the initial sites
    have hA : ∀ c : LBond (M), c ∈ BlockFormDirichlet.retainedLayerBonds (M) ΩD →
        ∀ v : Fin 4 → ℤ, (∀ i, |v i| ≤ (radL (SequenceAverages.hS G.T) c.1.1 0 : ℤ)) → ∀ μ,
          G.τ.transportF1L (G.T.ef ⁻¹' ΩD) φ (G.τ.σ μ) (ofs (G.τ.map (initialFine (M) c)) (v ∘ G.τ.σ.symm)) =
            φ μ (ofs (initialFine (M) c) v) := by
      intro c hc v hv μ
      have hj := hRrad c.1.1 (G.minSeq_scale_le hm hmc Z c)
      have hyX : initialFine (M) c ∈ G.X := hWX (hend c hc)
      have hvX : ofs (initialFine (M) c) v ∈ G.X := hbox _ (hend c hc) v fun i => (hv i).trans hj
      have hs : ∀ i, 2 * |v i| < (SequenceAverages.N0 G.T : ℤ) := fun i => by have := hv i; linarith
      have hs' : ∀ i, 2 * |v i| < (SequenceAverages.N0 G.T' : ℤ) := fun i => by have := hv i; linarith
      rw [← G.τ.map_ofs hyX hvX hs hs']
      exact G.transportF1L_map_supp φ (hvan φ hPφ) hvX μ
    have hJQ := G.rows_transport hm hm' hmc hmc' Z Z' hm₁ hZX hZZ hΩ hΩX hmM hsm hsm' ΩD ΩD' hWX hW'.symm V₀ V₀'
      hV₀ B' hz φ (G.τ.transportF1L (G.T.ef ⁻¹' ΩD) φ) hNbig hNbig' hA (hgR.imp_right fun g c _ => g c) hgV hcM hRs hRs' hbox₁ hbox₂
      (fun c hcR => congrFun (hRows₁ B' h1 hl) ⟨c, hcR⟩)
    exact comparison_transport_real hG (A) (A') hRM ΩD hWide ΩD' V₀ V₀' D₁ F₁ D₂ F₂ F₂' hC₂ hInner₁ hPhase₁
      (G.τ.transportF1L (G.T.ef ⁻¹' ΩD)) hJP hJreal hJRD hJn B'
      (G.rowMap hm hm' hmc hmc' Z Z' hWX hΩ hΩX hmM hsm hsm' B')
      (fun hcrit => G.critical_transport hm hm' hmc hmc' Z Z' hΩ hΩX hmM hsm hsm' hm₁ hG ΩD ΩD' hWX hW' hrad hNbig hNbig' φ
        (hgL.imp_right fun g c _ v _ => g c.1.1 c.property.1 _) hcrit) hJQ h1 (e1.trans e2.le) hl
  -- the two sides as analytic functions of the data, through the projection
  have hFa : ∀ B' : LBond (A) → Mat, ‖B'‖ < min r₁ r₂ → (∀ c, B' c ∈ Gg.lieC) →
      AnalyticAt ℂ (fun B'' => G.transportF1L (G.T.ef ⁻¹' ΩD)
        (retainedSupportedComparisonSolution (S := A) hG ΩD oneC V₀ D₁ F₁ (zeroOffL (M) (G.T.ef ⁻¹' ΩD) B''))) B' := by
    intro B' hB' hl
    have hn : ‖zeroOffL (M) (G.T.ef ⁻¹' ΩD) B'‖ ≤ r₁ :=
      (norm_zeroOff_le _ _ B').trans ((hB'.le).trans (min_le_left _ _))
    have hlz : ∀ c, zeroOffL (M) (G.T.ef ⁻¹' ΩD) B' c ∈ Gg.lieC := zeroOff_mem _ _ (CoreLean.RetainedSmallField.SignedPerm.lieC_zero hG) hl
    have hφa := (hInner₁.2 _ hlz hn).1
    exact (G.transportF1L (G.T.ef ⁻¹' ΩD)).analyticAt _ |>.comp (hφa.comp ((zeroOffL (M) _).analyticAt B'))
  have hHa : ∀ B' : LBond (A) → Mat, ‖B'‖ < min r₁ r₂ → (∀ c, B' c ∈ Gg.lieC) →
      AnalyticAt ℂ (retainedSupportedComparisonSolution (S := A') hG ΩD' oneC V₀' D₂ F₂ ∘
        ⇑((G.rowMapL hm hm' hmc hmc' Z Z' hWX hΩ hΩX hmM hsm hsm').comp (zeroOffL (M) (G.T.ef ⁻¹' ΩD)))) B' := by
    intro B' hB' hl
    have hn : ‖G.rowMapL hm hm' hmc hmc' Z Z' hWX hΩ hΩX hmM hsm hsm' (zeroOffL (M) (G.T.ef ⁻¹' ΩD) B')‖ ≤ r₂ :=
      (G.norm_rowMap_le hm hm' hmc hmc' Z Z' hWX hΩ hΩX hmM hsm hsm' _).trans
        ((norm_zeroOff_le _ _ B').trans ((hB'.le).trans (min_le_right _ _)))
    have hlz : ∀ c', G.rowMapL hm hm' hmc hmc' Z Z' hWX hΩ hΩX hmM hsm hsm' (zeroOffL (M) (G.T.ef ⁻¹' ΩD) B') c' ∈
        Gg.lieC :=
      G.rowMap_mem hm hm' hmc hmc' Z Z' hWX hΩ hΩX hmM hsm hsm' _ (· ∈ Gg.lieC) (CoreLean.RetainedSmallField.SignedPerm.lieC_zero hG)
        (zeroOff_mem _ _ (CoreLean.RetainedSmallField.SignedPerm.lieC_zero hG) hl)
    have hφa := (hInner₂.2 _ hlz hn).1
    have hL := ((G.rowMapL hm hm' hmc hmc' Z Z' hWX hΩ hΩX hmM hsm hsm').comp
      (zeroOffL (M) (G.T.ef ⁻¹' ΩD))).analyticAt B'
    exact AnalyticAt.comp_of_eq (g := retainedSupportedComparisonSolution (S := A') hG ΩD' oneC V₀' D₂ F₂) hφa hL rfl
  -- the two sides evaluated
  have hF : ∀ B' : LBond (A) → Mat, G.transportF1L (G.T.ef ⁻¹' ΩD)
      (retainedSupportedComparisonSolution (S := A) hG ΩD oneC V₀ D₁ F₁ (zeroOffL (M) (G.T.ef ⁻¹' ΩD) B')) =
      G.τ.transportF1L (G.T.ef ⁻¹' ΩD)
        (retainedSupportedComparisonSolution (S := A) hG ΩD oneC V₀ D₁ F₁ (zeroOff (M) (G.T.ef ⁻¹' ΩD) B')) :=
    fun B' => rfl
  have hH : ∀ B' : LBond (A) → Mat, (retainedSupportedComparisonSolution (S := A') hG ΩD' oneC V₀' D₂ F₂ ∘
      ⇑((G.rowMapL hm hm' hmc hmc' Z Z' hWX hΩ hΩX hmM hsm hsm').comp (zeroOffL (M) (G.T.ef ⁻¹' ΩD)))) B' =
      retainedSupportedComparisonSolution (S := A') hG ΩD' oneC V₀' D₂ F₂
        (G.rowMap hm hm' hmc hmc' Z Z' hWX hΩ hΩX hmM hsm hsm' (zeroOff (M) (G.T.ef ⁻¹' ΩD) B')) := fun B' => rfl
  -- the identity on the real data of the small ball, then on the data with values in `𝔤^c`
  have hsmall := retained_background_extend_real_lie_identity (S := A) hG hGc hρ _ _
    (fun B' hB' hl => hFa B' (lt_of_lt_of_le hB' hρ') hl) (fun B' hB' hl => hHa B' (lt_of_lt_of_le hB' hρ') hl)
    (fun B' hB' hl => by
      have hz := zeroOff_zeroOff (M) (G.T.ef ⁻¹' ΩD) B'
      beta_reduce
      rw [hF, hH]
      exact hreal _ ((norm_zeroOff_le _ _ B').trans_lt hB') (zeroOff_mem _ _ (Gg.zero_mem_lie) hl) hz)
  have key := eq_lieC_of_small_ball hG hρ _ _ hFa hHa hsmall B hB hBl
  beta_reduce at key
  rw [hF, hH, hBz] at key
  exact key


/-- The statement with `m₁ ≤ m_M + n` in place of the divisibility of the vector of `τ` (`minGrid_hvd`). -/
theorem cube_comparison_transport (hGc : IsClosed Gg.mats)
    (hΩ : ∀ i, 1 ≤ i → i ≤ m → G.T'.ef ⁻¹' minimalDomain G.T' P.m₁ mc Z' i =
      G.τ.map '' (G.T.ef ⁻¹' minimalDomain G.T P.m₁ mc Z i))
    (hΩX : ∀ i, 1 ≤ i → i ≤ m → G.T.ef ⁻¹' minimalDomain G.T P.m₁ mc Z i ⊆ G.X)
    (hmM : m ≤ G.T.mM + G.n + 1) (hm₁n : P.m₁ ≤ G.T.mM + G.n)
    (hsm : 2 * G.S.L ^ m < SequenceAverages.N0 G.T) (hsm' : 2 * G.S.L ^ m < SequenceAverages.N0 G.T')
    (hZX : G.T.ef ⁻¹' Z ⊆ G.X) (hZZ : G.T'.ef ⁻¹' Z' = G.τ.map '' (G.T.ef ⁻¹' Z))
    (ΩD : Set (Tor (ellT G.T.L G.T.mT))) (ΩD' : Set (Tor (ellT G.T'.L G.T'.mT)))
    (hRM : 2 * (A).L ≤ (A).R * (A).L ^ (A).mM) (hWide : (A).IsWide ΩD)
    (hWX : G.T.ef ⁻¹' ΩD ⊆ G.X) (hW' : G.τ.map '' (G.T.ef ⁻¹' ΩD) = G.T'.ef ⁻¹' ΩD')
    (R : ℕ) (hR1 : 1 ≤ R)
    (hbox : ∀ y, G.T.ef y ∈ ΩD → ∀ w : Fin 4 → ℤ, (∀ i, |w i| ≤ (R : ℤ)) → ofs y w ∈ G.X)
    (hRN : 4 * (R : ℤ) < (SequenceAverages.N0 G.T : ℤ)) (hRN' : 4 * (R : ℤ) < (SequenceAverages.N0 G.T' : ℤ))
    (hRR : ∀ j ≤ m, 2 * (Blocks.half G.T.L j : ℤ) + (radW (SequenceAverages.hS G.T) j : ℤ) + 1 ≤ (R : ℤ))
    (hRrad : ∀ j ≤ m, (radL (SequenceAverages.hS G.T) j 0 : ℤ) ≤ (R : ℤ))
    (hRb : ∀ j ≤ m, (G.S.L : ℤ) ^ (j - 1) * (((4 * SequenceAverages.hS (M) + 1 : ℕ) : ℤ) + 1) +
      ((G.S.L ^ j : ℕ) : ℤ) ≤ (R : ℤ))
    (hRs : ∀ c : LBond (M),
      2 * (G.S.L ^ (c.1.1 - 1) * (4 * SequenceAverages.hS (M) + 1 + 1)) < SequenceAverages.N0 G.T)
    (hRs' : ∀ c : LBond (M),
      2 * (G.S.L ^ (c.1.1 - 1) * (4 * SequenceAverages.hS (M) + 1 + 1)) < SequenceAverages.N0 G.T')
    (hNbig : ∀ c : LBond (M), ∀ j < c.1.1, 2 * ((7 * SequenceAverages.hS (M) + 2 : ℕ) : ℤ) <
      (MultiscaleAverages.nn (SequenceAverages.hS (M)) (M).mT (M).k j : ℤ))
    (hNbig' : ∀ c : LBond (M), ∀ j < c.1.1, 2 * ((7 * SequenceAverages.hS (M) + 2 : ℕ) : ℤ) <
      (MultiscaleAverages.nn (SequenceAverages.hS (M')) (M').mT (M').k j : ℤ))
    (V₀ : LBond (A) → (Matrix (Fin N) (Fin N) ℂ)ˣ) (V₀' : LBond (A') → (Matrix (Fin N) (Fin N) ℂ)ˣ)
    (hV₀ : ∀ c hc hend, V₀' (G.minLbMap hm hm' hmc hmc' Z Z' hΩ hΩX hmM hsm hsm' c hc hend) = V₀ c)
    -- for permuted directions the layer configurations of the reference data do not depend on the first path
    (hgd : G.τ.σ = 1 ∨ DataGood (M) V₀ ∧ ∀ l, 4 * SequenceAverages.hS (M) + 4 ≤
      MultiscaleAverages.nn (SequenceAverages.hS (M)) (M).mT (M).k l)
    (D₁ : Form1 N (SequenceAverages.N0 (A)) → BlockFormDirichlet.retainedLayerBonds (A) ΩD → Mat)
    (F₁ : lieForms (n := SequenceAverages.N0 (A)) hG → Form1 N (SequenceAverages.N0 (A)))
    (D₂ : Form1 N (SequenceAverages.N0 (A')) → BlockFormDirichlet.retainedLayerBonds (A') ΩD' → Mat)
    (F₂ : lieForms (n := SequenceAverages.N0 (A')) hG → Form1 N (SequenceAverages.N0 (A')))
    {r₁ δ βb B₆ B₆' r₂ δ' βb' B₆₂ B₆₂' : ℝ}
    (hInner₁ : RetainedSupportedInnerBackgroundAt (S := A) hG ΩD oneC V₀ D₁ F₁ r₁ δ βb B₆ B₆')
    (hInner₂ : RetainedSupportedInnerBackgroundAt (S := A') hG ΩD' oneC V₀' D₂ F₂ r₂ δ' βb' B₆₂ B₆₂')
    (hCov₁ : RetainedSupportInnerCovariance hG (A) ΩD oneC V₀ D₁ F₁ r₁)
    (hCov₂ : RetainedSupportInnerCovariance hG (A') ΩD' oneC V₀' D₂ F₂ r₂)
    (B : LBond (A) → Mat) (hB : ‖B‖ < min r₁ r₂) (hBl : ∀ c, B c ∈ Gg.lieC)
    (hBz : zeroOff (M) (G.T.ef ⁻¹' ΩD) B = B) :
    G.τ.transportF1L (G.T.ef ⁻¹' ΩD) (retainedSupportedComparisonSolution (S := A) hG ΩD oneC V₀ D₁ F₁ B) =
      retainedSupportedComparisonSolution (S := A') hG ΩD' oneC V₀' D₂ F₂
        (G.rowMap hm hm' hmc hmc' Z Z' hWX hΩ hΩX hmM hsm hsm' B) :=
  G.cube_comparison_transportN P hm hm' hmc hmc' Z Z' hm₁ hGc hΩ hΩX hmM _ (G.minGrid_hvd hm₁n) (by omega)
    hsm hsm' hZX hZZ ΩD ΩD' hRM hWide hWX hW' R hR1 hbox hRN hRN' hRR hRrad hRb hRs hRs' hNbig hNbig' V₀ V₀'
    hV₀ hgd D₁ F₁ D₂ F₂ hInner₁ hInner₂ hCov₁ hCov₂ B hB hBl hBz

end WGrid
end GridMaps
end CoreLean

end
