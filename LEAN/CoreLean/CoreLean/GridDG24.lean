import CoreLean.GridDG23

/-! # `lem:derived-grid-maps`, DG8c: the moved configurations at complex points

The functions `B ↦ U'(B')(τb)` (`B'` the carried function, `WGrid.rowMap`) and `B ↦ U(B)(b)` are holomorphic at the
points `B` with values in `𝔤^c` and `‖B‖_∞` below both radii (`chart_moved_analyticAt` and `WGrid.rowMap_analyticAt`),
and they agree at the real ones (`WGrid.moved_real_point`). So they agree at all of them, by `lem:real-points`(i) in
the form `extend_real_identity_weighted` (`WGrid.moved_identity`).
-/

open scoped Classical Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace GridMaps

open Lattices WalkFamilies SequenceAverages LatticePaths RetainedSmallField SequenceIndex Blocks RetainedGauge
  RetainedUnit MultiscaleAverages RetainedVariational SequenceOperators WalkLocal BlockPaths PairConcrete
  RetainedAxialRepresentative

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

namespace WGrid

variable (G : WGrid) {Gg : GaugeGroup N} {hG : Gg.LieInput} [NeZero N] (P : DerivedConstants hG G.T.L) {mc m : ℕ}
  (hm : m ≤ G.T.k) (hm' : m ≤ G.T'.k) (hmc : mc ≤ G.T.mT) (hmc' : mc ≤ G.T'.mT)
  (Z : Set (Tor (ellT G.T.L G.T.mT))) (Z' : Set (Tor (ellT G.T'.L G.T'.mT))) (hm₁ : P.m₁ ≤ mc)

local notation "M" => minimalSeq G.T P.m₁ mc Z m hm hmc
local notation "M'" => minimalSeq G.T' P.m₁ mc Z' m hm' hmc'
local notation "A" => retainedBaseReblock (minimalSeq G.T P.m₁ mc Z m hm hmc) P.m₁ hm₁ (retained_base_cells hm₁)
local notation "A'" => retainedBaseReblock (minimalSeq G.T' P.m₁ mc Z' m hm' hmc') P.m₁ hm₁
  (retained_base_cells hm₁)
local notation "Yf" => SeqDom.ef (retainedBaseReblock (minimalSeq G.T P.m₁ mc Z m hm hmc) P.m₁ hm₁
  (retained_base_cells hm₁)) ⁻¹' Z
local notation "Yf'" => SeqDom.ef (retainedBaseReblock (minimalSeq G.T' P.m₁ mc Z' m hm' hmc') P.m₁ hm₁
  (retained_base_cells hm₁)) ⁻¹' Z'
local notation "P'" => P.recast G.hL

/-- **The moved configurations of corresponding charts agree at the complex points** (see the module
documentation). -/
theorem moved_identity (hGc : IsClosed Gg.mats) (hZX : Yf ⊆ G.X) (hZZ : G.τ.map '' (Yf) = Yf')
    (hΩ : ∀ i, 1 ≤ i → i ≤ m → G.T'.ef ⁻¹' minimalDomain G.T' P.m₁ mc Z' i =
      G.τ.map '' (G.T.ef ⁻¹' minimalDomain G.T P.m₁ mc Z i))
    (hΩX : ∀ i, 1 ≤ i → i ≤ m → G.T.ef ⁻¹' minimalDomain G.T P.m₁ mc Z i ⊆ G.X)
    (hmM : m ≤ G.T.mM + G.n + 1) (hsm : 2 * G.S.L ^ m < SequenceAverages.N0 G.T)
    (hsm' : 2 * G.S.L ^ m < SequenceAverages.N0 G.T')
    (hrad : ∀ j ≤ m, 2 * (radL (SequenceAverages.hS (M)) j 0 + 1) < SequenceAverages.N0 G.T ∧
      2 * (radL (SequenceAverages.hS (M)) j 0 + 1) < SequenceAverages.N0 G.T')
    (hr : ∀ j < m, 2 * (radL (SequenceAverages.hS G.T) j (4 * SequenceAverages.hS G.T + 1) + 1) <
      SequenceAverages.N0 G.T ∧
      2 * (radL (SequenceAverages.hS G.T) j (4 * SequenceAverages.hS G.T + 1) + 1) < SequenceAverages.N0 G.T')
    (hcol : SupportCollar (A) (Yf)) (hcol' : SupportCollar (A') (Yf'))
    (hRM : 2 * (A).L ≤ (A).R * (A).L ^ (A).mM) (hRM' : 2 * (A').L ≤ (A').R * (A').L ^ (A').mM)
    {cax : ℝ} (hAxC : ∀ (X : SupportedConfig (A') (Yf') N) (α : ℝ), 0 ≤ α → (((A').L : ℕ) : ℝ) ^ 2 * α ≤ cax →
      SupportedRegularField (A') hG (Yf') X α → AxialTransportData Gg (A') .mean (supportedConfigValue (A') (Yf') X))
    (hComplex : Gg.carrier ≤ Gg.complexified)
    (U V : SupportedConfig (A) (Yf) N) (U' V' : SupportedConfig (A') (Yf') N)
    (hU' : ∀ μ x, x ∈ bondsOf (Yf) μ →
      supportedConfigValue G.T' (Yf') U' μ (G.τ.map x) = supportedConfigValue G.T (Yf) U μ x)
    (d : SupportChart hG (M) P hm₁ Z U V) (d' : SupportChart hG (M') (P') hm₁ Z' U' V')
    {r₀ : ℝ} (hOrbAll : ∀ B : LBond (A) → Mat, ‖B‖ < r₀ → ‖B‖ < P.C_d * d.ε₁ → ‖B‖ < P.C_d * d'.ε₁ →
      (∀ c, B c ∈ Gg.lie) →
      ∃ α : ℝ, 0 ≤ α ∧ (((A').L : ℕ) : ℝ) ^ 2 * α ≤ cax ∧
        RetainedSupportedMinimalOrbitAt hG (A') (Yf')
          (retainedBackgroundMovedData (supportData hG (M') (P') hm₁ Z' U')
            (G.rowMap hm hm' hmc hmc' Z Z' hZX hΩ hΩX hmM hsm hsm' B)) P.aV0 α)
    (B : LBond (A) → Mat) (hB0 : ‖B‖ < r₀) (hB : ‖B‖ < P.C_d * d.ε₁) (hB' : ‖B‖ < P.C_d * d'.ε₁)
    (hBl : ∀ c, B c ∈ Gg.lieC) :
    ∀ μ x, x ∈ bondsOf (Yf) μ →
      d'.moved (G.rowMap hm hm' hmc hmc' Z Z' hZX hΩ hΩX hmM hsm hsm' B) μ (G.τ.map x) = d.moved B μ x := by
  intro μ x hx
  set r := min r₀ (min (P.C_d * d.ε₁) (P.C_d * d'.ε₁)) with hr_def
  have hr0 : 0 < r := lt_min (lt_of_le_of_lt (norm_nonneg B) hB0)
    (lt_min (lt_of_le_of_lt (norm_nonneg B) hB) (lt_of_le_of_lt (norm_nonneg B) hB'))
  have hbox : ∀ X : LBond (A) → Mat, (∀ i, (fun _ => (1 : ℝ)) i * ‖X i‖ < r) →
      ‖X‖ < r₀ ∧ ‖X‖ < P.C_d * d.ε₁ ∧ ‖X‖ < P.C_d * d'.ε₁ := by
    intro X hX
    have hn : ‖X‖ < r := (pi_norm_lt_iff hr0).2 fun i => by simpa using hX i
    exact ⟨lt_of_lt_of_le hn (min_le_left _ _), lt_of_lt_of_le hn ((min_le_right _ _).trans (min_le_left _ _)),
      lt_of_lt_of_le hn ((min_le_right _ _).trans (min_le_right _ _))⟩
  have h0C : (0 : Mat) ∈ Gg.lieC := GaugeGroup.lie_subset_lieC Gg.zero_mem_lie
  apply Units.ext
  refine extend_real_identity_weighted (G := Gg) hG hGc (fun _ => (1 : ℝ)) (fun _ => zero_le_one) hr0
    (fun X => ((d'.moved (G.rowMap hm hm' hmc hmc' Z Z' hZX hΩ hΩX hmM hsm hsm' X) μ (G.τ.map x) : Matˣ) : Mat))
    (fun X => ((d.moved X μ x : Matˣ) : Mat)) ?_ ?_ ?_ B ?_ hBl
  · intro X hX hXl
    obtain ⟨-, -, hX'⟩ := hbox X hX
    have hrX : ‖G.rowMap hm hm' hmc hmc' Z Z' hZX hΩ hΩX hmM hsm hsm' X‖ < (P').C_d * d'.ε₁ :=
      lt_of_le_of_lt (G.norm_rowMap_le hm hm' hmc hmc' Z Z' hZX hΩ hΩX hmM hsm hsm' X) hX'
    have hrXl : ∀ c', G.rowMap hm hm' hmc hmc' Z Z' hZX hΩ hΩX hmM hsm hsm' X c' ∈ Gg.lieC := fun c' =>
      G.rowMap_mem hm hm' hmc hmc' Z Z' hZX hΩ hΩX hmM hsm hsm' X (fun Y => Y ∈ Gg.lieC) h0C hXl c'
    exact (chart_moved_analyticAt d' _ hrX hrXl μ (G.τ.map x)).comp
      (G.rowMap_analyticAt hm hm' hmc hmc' Z Z' hZX hΩ hΩX hmM hsm hsm' X)
  · intro X hX hXl
    obtain ⟨-, hX, -⟩ := hbox X hX
    exact chart_moved_analyticAt d X hX hXl μ x
  · intro X hX hXr
    obtain ⟨hX0, hX1, hX2⟩ := hbox X hX
    obtain ⟨α, hα, hαc, hOrb⟩ := hOrbAll X hX0 hX1 hX2 hXr
    exact congrArg Units.val (G.moved_real_point P hm hm' hmc hmc' Z Z' hm₁ hZX hZZ hΩ hΩX hmM hsm hsm' hrad hr
      hcol hcol' hRM hRM' hAxC hComplex U V U' V' hU' d d' X hX1 hX2 hXr hα hαc hOrb μ x hx)
  · intro i
    exact lt_of_le_of_lt (by simpa using norm_le_pi_norm B i) (lt_min hB0 (lt_min hB hB'))

end WGrid

end GridMaps
end CoreLean
