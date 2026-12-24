module

public import CoreLean.RetainedSupportedMinimiserClass
public import CoreLean.RetainedSupportMovedMinimiserUniform
public import CoreLean.RetainedSupportRestrictionProof

@[expose] public section

/-! The physical variational statements on a support at the common grid. -/

namespace CoreLean.RetainedVariational

open Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge WalkLocal SupportCont
  BlockFormDirichlet
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Torus[" S "]" => Tor (ellT (SeqDom.L S) (SeqDom.mT S))
local notation "Fine[" S "]" => Site (SequenceAverages.N0 S)
local notation "Cfg[" S "]" => Config N (SequenceAverages.N0 S)
local notation "Forms[" S "]" => Form1 N (SequenceAverages.N0 S)

/-- A support is made of cells of the grid of its Dirichlet problem. -/
def RetainedSupportGrid (S : SeqDom) (W : Set (Torus[S])) : Prop :=
  ∃ C : Set (Torus[S]), C ⊆ Lat (ellT S.L S.mT) (sM S 0) ∧ W = ⋃ x ∈ C, cell (sM S 0) x

/-- The class-cube regularity conclusion at the same physical supported
minimiser on the reblocked sequence. -/
def RetainedSupportedMinimiserClassTheoremAt (hG : G.LieInput)
    (L m₁ R₂ : ℕ) (aV0 aV1 B₃ : ℝ) : Prop :=
  ∀ (S : SeqDom), S.L = L → ∀ hm : m₁ ≤ S.mM,
    S.L * R₂ * S.L^m₁ ≤ S.L^S.mM → 27 ≤ S.R → 10 * S.L ^ S.mM < S.L ^ S.mT →
    let T := retainedBaseReblock S m₁ hm (retained_base_cells hm)
    ∀ (W : Set (Torus[S])), RetainedSupportWideCollar T m₁ R₂ W →
    ∀ (V : LBond T → Matˣ), (∀ c, V c ∈ G.carrier) →
    ∀ ε : ℝ, 0 ≤ ε → ε ≤ aV1 → 40 * (S.L : ℝ)^S.mM * ε ≤ aV1 * R₂ * (S.L : ℝ)^m₁ →
      SupportedRegularData T (T.ef ⁻¹' W) V ε →
    ∃ U : SupportedConfig T (T.ef ⁻¹' W) N,
      SupportedRegularField T hG (T.ef ⁻¹' W) U (B₃ * ε) ∧
      SupportedMinimalField T hG (T.ef ⁻¹' W) aV0 V U ∧
      RetainedSupportedMinimalOrbitCoverAt (G := G) T W U L m₁ R₂ aV1 B₃ ε InteriorSchauder.CI ∧
      ∀ j ≤ S.k, ∀ (c : CoverSite) (s : ℕ),
        S.toDomSeq.LiftCube S.mM j (20 * S.L ^ S.mM * S.L ^ j) c s →
        (∀ x : Fin 4 → ℝ,
          (∀ i, a0 S * ((c i : ℝ) - 1/2) - 26 * (S.L : ℝ)^S.mM * sp S.L S.k j ≤ x i ∧
            x i ≤ a0 S * ((c i : ℝ) + s - 1/2) + 26 * (S.L : ℝ)^S.mM * sp S.L S.k j) →
          minimalOrbitCoverProjection S x ∈ W) →
        RetainedMinimiserRegularOnCube G S (supportedConfigValue S (S.ef ⁻¹' W) U) j c s (B₃ * ε)

/-- The actual common-grid minimiser provides the class-cube bounds on
the larger physical grid. -/
theorem retained_supported_minimiser_class_theorem (hG : G.LieInput) (L m₁ R₂ : ℕ)
    (aV0 aV1 B₃ : ℝ) (hR₂ : 1 ≤ R₂) (hB₃ : 1 ≤ B₃)
    (hOrbit : RetainedSupportOrbitAtCutoffs hG L m₁ R₂ aV0 aV1 B₃) :
    RetainedSupportedMinimiserClassTheoremAt hG L m₁ R₂ aV0 aV1 B₃ := by
  intro S hSL hm hM hR hWalk T W hW V hV ε hε hεV hBudget hData
  have hRT : R₂ ≤ T.R := retained_background_reblocked_separation S hm hM
  have hWalkT : 10 * T.L ^ T.mM < T.L ^ T.mT :=
    (Nat.mul_le_mul_left 10 (Nat.pow_le_pow_right S.Lpos hm)).trans_lt hWalk
  have h := hOrbit T hSL rfl hRT hWalkT W hW V hV ε hε hεV hData
  have h' : RetainedSupportedMinimalOrbitWithCoverAt hG T W S.L m₁ R₂ aV0 aV1 B₃ ε V InteriorSchauder.CI := by
    rw [hSL]
    exact h
  have hResult := retained_supported_minimiser_class_of_reblock hG S m₁ R₂ hm W aV0 aV1 B₃ ε
    hM hR hR₂ hε hεV hB₃ hBudget V InteriorSchauder.CI h'
  obtain ⟨U, hReg, hMin, hCover, hClass⟩ := hResult
  have hCov : RetainedSupportedMinimalOrbitCoverAt (G := G) T W U L m₁ R₂ aV1 B₃ ε InteriorSchauder.CI := by
    rw [← hSL]
    exact hCover
  exact ⟨U, hReg, hMin, hCov, hClass⟩

/-- The two physical variational charts at the full support, with their
operators evaluated at the supplied continuation. -/
def RetainedSupportContinuedGaugeCriticalTheorem (hG : G.LieInput)
    (L m₁ R₁ R₂ : ℕ) (ρ cBox BBox : ℝ) : Prop :=
  ∃ c₅ B₂ a₄ B_H C₆ a₅ B₅ : ℝ,
    0 < c₅ ∧ 0 ≤ B₂ ∧ 0 < a₄ ∧ 0 < B_H ∧ 1 ≤ C₆ ∧ 0 < a₅ ∧ 0 ≤ B₅ ∧
    ∀ S : SeqDom, S.L = L → ∀ hm : m₁ ≤ S.mM,
      max ρ (6 * (L : ℝ) * R₁ * (L : ℝ)^m₁) ≤ ((S.R * S.L^S.mM : ℕ) : ℝ) →
      10 * S.L^m₁ < S.L^S.mT →
    let T := retainedBaseReblock S m₁ hm (retained_base_cells hm)
    let Cpf := retainedPlaquetteCoefficient L R₁ BBox
    let b := (20 * (L : ℝ) + 3 * R₁) * (L : ℝ)^m₁ * (L : ℝ)^3
    R₁ ≤ T.R ∧
    ∀ (W : Set (Torus[S])) (Z : Set (Fine[S])), RetainedSupportWideCollar T m₁ R₂ W →
      RetainedSupportGrid T W → RetainedBaseNeighbourhood S m₁ R₁ W Z →
    ∀ (U₀ : Cfg[S]) (α : ℝ), 0 < α → b * α ≤ cBox →
      (∀ i x, BondOf Z i x → U₀ i x ∈ G.carrier) →
      RetainedBaseFieldBounds (S := S) hG Z U₀ α →
    let a := Cpf * α
    let U₀' := retainedBaseGaugeExtension (S := S) Z U₀
    (∀ m ≤ T.k, (T.truncate m).toDomSeq.RegWide G m₁ U₀' a (dirichletRegularSites (T.truncate m) W) true) ∧
    (∀ (U : Cfg[S]) (δ : ℝ), 0 ≤ δ →
      (∀ i x, BondOf Z i x → U i x ∈ G.carrier) →
      RetainedBaseFieldBounds (S := S) hG Z U a →
      (∀ i x, BondOf Z i x → ¬ BondOf (T.ef ⁻¹' W) i x → U i x = U₀ i x) →
      let U' := retainedBaseGaugeExtension (S := S) Z U
      InAxialGauge T .mean U₀' U' →
      (∀ c : retainedLayerBonds T W, ‖((layerData T U' c.val * (layerData T U₀' c.val)⁻¹ : Matˣ) : Mat) - 1‖ ≤ δ) →
      ((L : ℝ)^m₁ + 1) * a + δ ≤ c₅ → RetainedPlaquetteLandauSupportedAt (S := T) hG W U₀' U' (a + δ) B₂) ∧
    (((L : ℝ)^m₁ + 1) * a ≤ a₅ → RetainedPlaquetteCriticalSupportedAt (S := T) hG W U₀' a a₄ B_H C₆ a₅ B₅)

/-- The wide collar of a physical support gives the exact support branch
of the Landau and critical charts at that support. -/
theorem retained_support_continued_gauge_critical_of_plaquette_fields (hG : G.LieInput)
    (L m₁ R₁ R₂ : ℕ) (hR₂ : 5 ≤ R₂) (ρ cBox BBox : ℝ)
    (h : RetainedPlaquetteFieldsTheorem hG L m₁ R₁ ρ cBox BBox) :
    RetainedSupportContinuedGaugeCriticalTheorem hG L m₁ R₁ R₂ ρ cBox BBox := by
  obtain ⟨c₅, B₂, a₄, B_H, C₆, a₅, B₅, hc₅, hB₂, ha₄, hBH, hC₆, ha₅, hB₅, hAt⟩ := h
  refine ⟨c₅, B₂, a₄, B_H, C₆, a₅, B₅, hc₅, hB₂, ha₄, hBH, hC₆, ha₅, hB₅, ?_⟩
  intro S hSL hm hSep hWalk T Cpf b
  have h := hAt S hSL hm hSep hWalk
  refine ⟨h.1, ?_⟩
  intro W Z hW hGrid hZ
  have hWide : T.IsWide W := by
    right
    rintro x ⟨y, hy, hxy⟩
    by_contra hx
    have hPow : 1 ≤ (T.L : ℝ)^m₁ := one_le_pow₀ (by exact_mod_cast T.Lpos)
    have hR : (5 : ℝ) ≤ R₂ := by exact_mod_cast hR₂
    have hBudget := hR.trans (le_mul_of_one_le_right (Nat.cast_nonneg (α := ℝ) R₂) hPow)
    exact (hW x hx y hy).not_ge (hxy.trans (mul_le_mul_of_nonneg_right hBudget (Lattices.sp_pos T.Lpos _).le))
  have hCollar := retained_support_test_collar T m₁ R₂ hW (by omega)
  exact h.2.2 W Z hWide hCollar hGrid hZ

end

end CoreLean.RetainedVariational