module

public import CoreLean.PresLieBase
public import CoreLean.DetHolo
public import CoreLean.DetGauge

@[expose] public section

/-!
# `lem:determinant-polymers`

For a family of operators of data (`PresLie`) of rate `δ` with `2^{14}(κ₁ + 1) ≤ δL^m` (for the family of
`lem:logarithm-walks`, of rate `δ_I/8`, this is the core's `δ_IM ≥ 2^{17}(κ₁ + 1)`), a set `S` of bonds of the layer `n`
whose first ends lie in cells of `Λ`, and the functions `E^d(X)` of `eq:determinant-term` (`Ed`):

* (i) `E^d(X) = 0` unless `X` is a polymer of `π_{n+1}` which contains a cell of `Λ`;
* (ii) at a quadruple admissible on `X⁻`, `|E^d(X)| ≤ C_det #X e^{-(κ₁ - 1)#X}`; at a fixed gauge field `E^d(X)` is a
  holomorphic function of the forms; it takes the same value at a gauge transform admissible on `X⁻`;
* (iii) at a quadruple admissible on the torus at which `Γ` is symmetric and positive definite on the `𝔤`-valued
  functions on `S` and the family is an expansion of `L` with `Lv = log(l/γ_r)v` on the eigenvectors,
  `log ∫ e^{-½⟨A, ΓA⟩} dA = (N_S/2) log(2π/γ_r) + Σ_X E^d(X)`, the sum over the polymers.
-/

open Finset MeasureTheory Module
open scoped Classical Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

namespace WalkFamilies

open Lattices SeqDom SequenceAverages WalkBridge WalkLocal PartitionUnity ParamWalks JacReal JacZ ParamExp

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} (hG : G.LieInput)

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

variable {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}
  {ΩD : Set (Tor (ellT S.L S.mT))} {hD : GridDirichlet S hM hR ΩD} [Fact (S.IsWide ΩD)] {RW : ℕ}

local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Torus" => Tor (ellT S.L S.mT)
local notation "E" => (SequenceIndex.LBond S → Mat)
local notation "Fm" => (Form1 N (SequenceAverages.N0 S) × Form2 N (SequenceAverages.N0 S) ×
  Form0 N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S))

variable {m n : ℕ} (hmn : m + n ≤ S.mT + S.k)

/-- The set `X⁻` of the points of `X` at a distance of at least `a₀` from its complement. -/
local notation "Xm" X => Yminus (S := S) (S.ef ⁻¹' ⋃ c ∈ X, cell (piSide (S := S) m n) c)

include hG in
/-- **`lem:determinant-polymers`.** -/
theorem determinant_polymers (h4L : 4 < S.L) (hMw : (20 + 2 * RW) * S.L * S.L ^ S.mM ≤ S.L ^ m)
    (hn : S.Ω (n + 1) = ∅) (hsep : 27 * ((20 + 2 * RW) * S.L) ≤ S.R) (hRM : S.L ≤ S.R * S.L ^ S.mM)
    {𝔔 : DomFamily (S := S) (hM := hM) (hR := hR) (N := N)} (hloc : IsLocalDomains G 𝔔) {C δ : ℝ} {I : Type}
    {ω : I → RWalk hD RW} {bn : I → ℝ} {K : I → Quad S N → E →L[ℂ] E}
    (hK : IsWalkFamily G (dataKind S) (dataKind S) 𝔔 C 0 δ ω bn K) (hδ : 0 < δ)
    (hKl : ∀ ι Φ, PresLie G (K ι Φ)) {κ₁ : ℝ} (hκ : 1 ≤ κ₁) (hδM : 2 ^ 14 * (κ₁ + 1) ≤ δ * (S.L : ℝ) ^ m)
    (Λ : Set Torus) (Sset : Finset (SequenceIndex.LBond S)) (hSn : ∀ b ∈ Sset, b.1.1 = n)
    (hΛ : ∀ b ∈ Sset, kb m n b ∈ Λ) :
    -- (i)
    (∀ X : Finset Torus, (∀ c ∈ X, c ∈ Lat (ellT S.L S.mT) (piSide (S := S) m n)) → ∀ Φ,
      Admissible hD RW 𝔔 (Xm X) Φ → ¬ (IsPolymerC (S := S) (piSide (S := S) m n) X ∧ ∃ c ∈ X, c ∈ Λ) →
      Ed hG hmn ω K Sset X Φ = 0) ∧
    -- (ii)
    (∀ X : Finset Torus, (∀ c ∈ X, c ∈ Lat (ellT S.L S.mT) (piSide (S := S) m n)) → ∀ Φ,
      Admissible hD RW 𝔔 (Xm X) Φ →
      ‖Ed hG hmn ω K Sset X Φ‖ ≤
        (2 * ((S.L ^ m : ℕ) + 1 : ℝ) ^ 4 * (finrank ℝ (VR hG) : ℝ) * Real.exp (17 * (κ₁ + 1)) *
          countND RW * C) * X.card * Real.exp (-(κ₁ - 1) * X.card)) ∧
    (∀ X : Finset Torus, ∀ (U : Config N (SequenceAverages.N0 S)) (v : Fm) {W : Type} [NormedAddCommGroup W]
      [NormedSpace ℂ W] [FiniteDimensional ℂ W] (φ : W →L[ℂ] Fm), (∀ w, LieCQuad G (v + φ w)) → ∀ w₀,
      Admissible hD RW 𝔔 (Xm X) (Quad.move U (v + φ w₀)) →
      AnalyticAt ℂ (fun w => Ed hG hmn ω K Sset X (Quad.move U (v + φ w))) w₀) ∧
    (∀ X : Finset Torus, ∀ Φ (u : Fine → GLN), (∀ x, u x ∈ G.complexified) →
      Admissible hD RW 𝔔 (Xm X) Φ → Admissible hD RW 𝔔 (Xm X) (Φ.gauge u) →
      Ed hG hmn ω K Sset X (Φ.gauge u) = Ed hG hmn ω K Sset X Φ) ∧
    -- (iii)
    ∀ Φ, Admissible hD RW 𝔔 Set.univ Φ → ∀ Γ : E →L[ℂ] E,
      (∀ μ ∈ realOn hG (Sset : Set (SequenceIndex.LBond S)), Γ μ ∈ realOn hG (Sset : Set (SequenceIndex.LBond S))) →
      (∀ μ ∈ realOn hG (Sset : Set (SequenceIndex.LBond S)), ∀ ν ∈ realOn hG (Sset : Set (SequenceIndex.LBond S)),
        formB (Γ μ) ν = formB μ (Γ ν)) →
      (∀ μ ∈ realOn hG (Sset : Set (SequenceIndex.LBond S)), μ ≠ 0 → 0 < formB (Γ μ) μ) →
      ∀ {γr : ℝ}, 0 < γr → ∀ Lop : E →L[ℂ] E, IsWalkExpansion K Φ Lop →
      (∀ μ ∈ realOn hG (Sset : Set (SequenceIndex.LBond S)), Lop μ ∈ realOn hG (Sset : Set (SequenceIndex.LBond S))) →
      (∀ v ∈ realOn hG (Sset : Set (SequenceIndex.LBond S)), ∀ l : ℝ, 0 < l → Γ v = (l : ℂ) • v →
        Lop v = ((Real.log (l / γr) : ℝ) : ℂ) • v) →
      ∀ {d : ℕ} (e : Module.Basis (Fin d) ℝ (realOn hG (Sset : Set (SequenceIndex.LBond S)))),
      (∀ i, formB (e i : E) (e i : E) = 1) → (∀ i j, i ≠ j → formB (e i : E) (e j : E) = 0) →
      d = finrank ℝ (VR hG) * Sset.card ∧
      ((Real.log (∫ x : EuclideanSpace ℝ (Fin d),
          Real.exp (-(formB ((∑ i, x i • e i : realOn hG (Sset : Set (SequenceIndex.LBond S))) : E)
            (Γ ((∑ i, x i • e i : realOn hG (Sset : Set (SequenceIndex.LBond S))) : E))) / 2)) : ℝ) : ℂ) =
        ((((finrank ℝ (VR hG) * Sset.card : ℕ) : ℝ) / 2 * Real.log (2 * Real.pi / γr) : ℝ) : ℂ) +
          ∑ X ∈ (lat_piSide_finite (S := S) hmn).toFinset.powerset.filter
            (fun X => IsPolymerC (S := S) (piSide (S := S) m n) X), Ed hG hmn ω K Sset X Φ := by
  have hKlie : ∀ ι Φ (f : E), (∀ c, f c ∈ G.lieC) → ∀ c, K ι Φ f c ∈ G.lieC := fun ι Φ => hKl ι Φ
  refine ⟨fun X hX Φ hΦ hnot => Ed_eq_zero hG hmn h4L hMw hn hsep hRM hK hδ hκ hδM Sset Λ hΛ hX hΦ hnot,
    fun X hX Φ hΦ => norm_Ed_le hG hmn h4L hMw hn hsep hRM hK hδ hKlie hκ hδM Sset hSn hX hΦ,
    fun X U v W _ _ _ φ hv w₀ hadm => Ed_analyticAt hG hmn h4L hMw hn hRM hloc hK hδ hκ hδM Sset X U v φ hv hadm,
    fun X Φ u hu hΦ hΦu => Ed_gauge hG hmn h4L hMw hn hsep hRM hK hδ hKlie hκ hδM Sset X hΦ u hu hΦu,
    fun Φ hΦ Γ hΓV hΓs hΓp γr hγ Lop hexp hLV hLe d e he1 he0 => ?_⟩
  exact determinant_polymers_iii hG hmn h4L hMw hn hsep hRM hK hδ hKlie hκ hδM Sset hΦ Γ hΓV hΓs hΓp hγ Lop hexp
    hLV hLe e he1 he0

end WalkFamilies

end CoreLean
