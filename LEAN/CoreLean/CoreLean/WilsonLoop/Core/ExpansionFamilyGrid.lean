module

public import CoreLean.WilsonLoop.Core.DataActionSupport
public import CoreLean.WilsonLoop.Core.ExpansionFamily

/-!
# The expansion field on a grid — `thm:critical`, `lem:critical-expansion`

Upstream's theorem on the critical configurations at a regular base, with a support
(`RetainedSupportedCriticalBackgroundOnGrid`), gives for a fixed grid the solution of the critical
equation.  With the chart of the constraint field `𝔟_B` of the moved data it gives an expansion
family (`IsExpansionFamilyOn`) at every regular base, critical or not, on a polydisc whose radius
depends on the grid only.

## Main statements

* `CoreLean.RetainedVariational.exists_backgroundConstraint_onGrid`: the chart of the constraint
  field `𝔟_B` at a regular base.
* `CoreLean.RetainedVariational.exists_isExpansionFamilyOn_onGrid`: there are positive numbers `c`,
  `a` such that for a base with the constant `α₀ ≤ c` and a radius `ρ ≤ c` there is an expansion
  family in the ball of radius `a`, it is unique there, and `𝔟_B = 𝖻(e^{iB}V₀, V₀)`.

## Implementation notes

* The base is the extension by `1` of a field on the neighbourhood `𝒩` of `lem:base-setting`(i), as
  in upstream's theorem; `Core/ExpansionFamilyLocality.lean` passes to the field itself.

## References

* Core, `thm:critical`(i), (ii), `thm:support`, `lem:plaquette-fields`(ii), `lem:base-setting`,
  `eq:constraint-field`, `lem:critical-expansion`.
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

/-- **The chart of the constraint field at a regular base** (Core, `prop:constraint-chart`,
`eq:constraint-field`): for the extension `F` by `1` of a field with `eq:base-setting` on the
neighbourhood `𝒩` of `lem:base-setting`(i), and its averages `V₀`, the constraint field `𝔟_B` is
holomorphic and at most `C‖B‖` for `‖B‖_∞ ≤ r`, it has values in `𝔤` for real `B`, and it is
`𝖻(e^{iB}V₀, V₀)`.  The numbers depend on `G` and `L` only. -/
theorem exists_backgroundConstraint_onGrid (G : GaugeGroup N) (hGc : IsClosed G.mats) {L : ℕ}
    (hL : 3 ≤ L) :
    ∃ c r Ccf : ℝ, 0 < c ∧ 0 < r ∧ 0 < Ccf ∧ ∀ S : SeqDom, S.L = L → 2 ≤ S.mM →
      2 * S.L ≤ S.R * S.L ^ S.mM →
      ∀ ΩD : Set Torus[S], S.IsWide ΩD → SupportCollar S (S.ef ⁻¹' ΩD) →
      ∀ (hG : G.LieInput) (m₁ R₁ : ℕ) Z, RetainedBaseNeighbourhood S m₁ R₁ ΩD Z →
      ∀ (U₀ : Cfg[S]) (α₀ : ℝ), 0 ≤ α₀ → α₀ ≤ c → RetainedBaseFieldBounds (S := S) hG Z U₀ α₀ →
      ∀ F : Cfg[S], F = retainedBaseGaugeExtension (S := S) Z U₀ → LatticeKappa.IsGField G F →
        LayerConstraintRowPlaquettes S F α₀ →
        RetainedBackgroundConstraintAt (layerData S F) r Ccf ∧
        (∀ B : LBond S → Mat, ‖B‖ ≤ r → (∀ c, B c ∈ G.lie) →
          ∀ c, retainedBackgroundConstraint (layerData S F) B c ∈ G.lie) ∧
        ∀ B : LBond S → Mat, ‖B‖ ≤ r → retainedBackgroundConstraint (layerData S F) B =
          constraintField S .mean (retainedBackgroundMovedData (layerData S F) B)
            (layerData S F) := by
  obtain ⟨aP, ε₀, r, Ccf, haP, hε₀, hr, hCcf, hchart⟩ :=
    retained_supported_background_principal_chart G hGc L hL
  obtain ⟨ε₁, r', Ccf', hε₁, hr', -, hseries⟩ := retained_background_constraint_on G L hL
  obtain ⟨cR, hcR, hreg⟩ := supported_regular_data_of_plaq G hGc ((L - 1) / 2) (by omega)
  have hL0 : (0 : ℝ) < (L : ℝ) ^ 2 := pow_pos (by exact_mod_cast (by omega : 0 < L)) _
  refine ⟨min aP (min (cR / (L : ℝ) ^ 2) (min ε₀ ε₁ / (2 * (L : ℝ) ^ 2))), min r r', Ccf,
    by positivity, lt_min hr hr', hCcf, fun S hSL hm hRM ΩD hΩ hW hG m₁ R₁ Z hZ U₀ α₀ hα₀ hα₀c hb
      F hF hFG hrows ↦ ?_⟩
  subst hF
  set F := retainedBaseGaugeExtension (S := S) Z U₀
  have h2 : α₀ ≤ aP := hα₀c.trans (min_le_left _ _)
  have h3 : (L : ℝ) ^ 2 * α₀ ≤ cR := by
    have h := hα₀c.trans ((min_le_right _ _).trans (min_le_left _ _))
    rwa [le_div_iff₀' hL0] at h
  have h4 : 2 * ((L : ℝ) ^ 2 * α₀) ≤ min ε₀ ε₁ := by
    have h := hα₀c.trans ((min_le_right _ _).trans (min_le_right _ _))
    rwa [le_div_iff₀' (by positivity), mul_assoc] at h
  have hFb := retained_base_gauge_extension_bounds S hG Z U₀ hb
  have hZD := retained_plaquette_neighbourhood_contains_support S m₁ R₁ ΩD Z hZ
  have hdata : RegularDataOn S ΩD (layerData S F) (2 * ((S.L : ℝ) ^ 2 * α₀)) := by
    refine retained_support_regular_data_on S ΩD _ (hreg S (by rw [hS, hSL]) _ hW hRM F
      hFG α₀ hα₀ (by rw [hSL]; exact h3) fun i μ ν x hμν hp ↦ ?_)
    by_cases hi : i ≤ S.k
    · have hm {y : Site (SequenceAverages.N0 S)} (hy : y ∈ S.ef ⁻¹' S.Ω i ∩ S.ef ⁻¹' ΩD) :
          y ∈ Z ∩ S.toDomSeq.Ω i := ⟨hZD hy.2, S.mem_toDomSeq_Ω.2 hy.1⟩
      exact (hFb i hi).1 μ ν x ⟨hm hp.1, hm hp.2.1, hm hp.2.2.1, hm hp.2.2.2⟩
    · have h0 := hp.1.1
      rw [mem_preimage, S.Ω_top _ (Nat.lt_of_not_ge hi)] at h0
      exact h0.elim
  rw [hSL] at hdata
  obtain ⟨hV, hCh, hLie⟩ := hchart S hSL (fun l ↦ hn_of_mM S hm l) hRM ΩD hΩ F α₀ _ hα₀ h2
    (by positivity) (h4.trans (min_le_left _ _)) hFG hrows hdata
  have hser := (hseries S hSL hRM ΩD hΩ (layerData S F) _ (by positivity)
    (h4.trans (min_le_right _ _)) hdata hV).2
  have h₁ : min r r' ≤ r := min_le_left _ _
  exact ⟨⟨hCh.1, fun B hB ↦ hCh.2.1 B (hB.trans h₁), hCh.2.2⟩, fun B hB ↦ hLie B (hB.trans h₁),
    fun B hB ↦ hser B (hB.trans (min_le_right _ _))⟩

/-- **The expansion field at a regular base** (Core, `thm:critical`(i), (ii) with
`lem:plaquette-fields`(ii), `thm:support`), on a grid on which upstream's theorem holds: there are a
separation `ϱ` and numbers `c, a > 0` such that for every sequence with these block sizes and
`RM ≥ ϱ`, every support, every field `U₀` on its neighbourhood `𝒩` which satisfies `eq:base-setting`
with a constant `α₀ ≤ c`, and every `ρ ≤ c`, at the extension `F` of `U₀` by `1`:
* there is an expansion family on the polydisc `‖B‖_∞ ≤ ρ` in the ball `‖A‖_{∞,*} ≤ a`;
* there is at most one Landau critical field in this ball for each `B`;
* the constraint field of the chart is `𝖻(e^{iB}V₀, V₀)` of `eq:constraint-field`, `V₀` the averages
  of `F`. -/
theorem exists_isExpansionFamilyOn_onGrid (hG : G.LieInput) (hGc : IsClosed G.mats) {L m₁ R₁ : ℕ}
    {β : ℝ} (hL : 3 ≤ L) (hm₂ : 2 ≤ m₁)
    (hB : RetainedSupportedCriticalBackgroundOnGrid hG L m₁ R₁ β) :
    ∃ ϱ c a : ℝ, 0 < c ∧ 0 < a ∧ ∀ S : SeqDom, S.L = L → S.mM = m₁ →
      ϱ ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) → 2 * S.L ≤ S.R * S.L ^ S.mM → 10 * S.L ^ m₁ < S.L ^ S.mT →
      ∀ ΩD : Set Torus[S], S.IsWide ΩD → SupportCollar S (S.ef ⁻¹' ΩD) →
        (∃ C : Set Torus[S], C ⊆ Lat (ellT S.L S.mT) (sM S 0) ∧ ΩD = ⋃ x ∈ C, cell (sM S 0) x) →
      ∀ Z, RetainedBaseNeighbourhood S m₁ R₁ ΩD Z →
      ∀ (U₀ : Cfg[S]) (α₀ : ℝ), 0 ≤ α₀ → α₀ ≤ c →
        (∀ μ x, SupportCont.BondOf Z μ x → U₀ μ x ∈ G.carrier) →
        RetainedBaseFieldBounds (S := S) hG Z U₀ α₀ → ∀ ρ, 0 ≤ ρ → ρ ≤ c →
      ∀ F : Cfg[S], F = retainedBaseGaugeExtension (S := S) Z U₀ →
        (∃ φ, IsExpansionFamilyOn S hG ΩD (layerData S F) F ρ a φ) ∧
        IsExpansionUniqueOn S hG ΩD (layerData S F) F ρ a ∧
        ∀ B : LBond S → Mat, ‖B‖ ≤ ρ → retainedBackgroundConstraint (layerData S F) B =
          constraintField S .mean (retainedBackgroundMovedData (layerData S F) B)
            (layerData S F) := by
  obtain ⟨P, ϱ, c₀, BBox, θ, Bd, c₄, κ, κ', a₄, a₅, B₅, t, -, -, hc₀, -, -, -, -, hBd, -, -, -, ha₄,
    ha₅, hB₅, -, href⟩ := hB
  obtain ⟨aP, r, Ccf, haP, hr, hCcf, hchart⟩ := exists_backgroundConstraint_onGrid G hGc hL
  set Cpf := retainedPlaquetteCoefficient L R₁ BBox with hCpf
  have hL0 : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  -- every condition on `α₀` and `ρ` is a bound by a positive number
  obtain ⟨c, hc, hsmall⟩ : ∃ c : ℝ, 0 < c ∧ ∀ α₀ ρ : ℝ, 0 ≤ α₀ → α₀ ≤ c → 0 ≤ ρ → ρ ≤ c →
      α₀ ≤ c₀ ∧ α₀ ≤ aP ∧ ((L : ℝ) ^ m₁ + 1) * (Cpf * α₀) ≤ a₅ ∧ ρ < r ∧ Bd * (Ccf * ρ) ≤ a₄ ∧
        Ccf * ρ ≤ a₅ ∧ B₅ * (Cpf * α₀ + Ccf * ρ) ≤ a₅ := by
    have hev : ∀ᶠ c in 𝓝[>] (0 : ℝ), c < c₀ ∧ c < aP ∧
        ((L : ℝ) ^ m₁ + 1) * (Cpf * c) < a₅ ∧ c < r ∧ Bd * (Ccf * c) < a₄ ∧ Ccf * c < a₅ ∧
        B₅ * (Cpf * c + Ccf * c) < a₅ := by
      have hlt {f : ℝ → ℝ} (hf : Continuous f) (h0 : f 0 = 0) {b : ℝ} (hb : 0 < b) :
          ∀ᶠ c in 𝓝[>] (0 : ℝ), f c < b :=
        nhdsWithin_le_nhds (hf.continuousAt.eventually_lt continuousAt_const (by rwa [h0]))
      refine (hlt continuous_id rfl hc₀).and <| (hlt continuous_id rfl haP).and <|
        (hlt (by fun_prop) (by simp) ha₅).and <| (hlt continuous_id rfl hr).and <|
        (hlt (by fun_prop) (by simp) ha₄).and <| (hlt (by fun_prop) (by simp) ha₅).and
          (hlt (by fun_prop) (by simp) ha₅)
    obtain ⟨c, h, hc⟩ := (hev.and self_mem_nhdsWithin).exists
    have hCpf0 : 0 ≤ Cpf := zero_le_one.trans (le_max_left _ _)
    have hBd0 : 0 ≤ Bd := zero_le_one.trans hBd
    refine ⟨c, hc, fun α₀ ρ hα hαc hρ hρc ↦ ?_⟩
    obtain ⟨h1, h2, h5, h6, h8, h9, h10⟩ := h
    refine ⟨hαc.trans h1.le, hαc.trans h2.le, le_trans ?_ h5.le, hρc.trans_lt h6,
      le_trans ?_ h8.le, le_trans ?_ h9.le, le_trans ?_ h10.le⟩ <;> gcongr
  refine ⟨ϱ, c, a₅, hc, ha₅, fun S hSL hSm hϱ hRM hT ΩD hΩ hW hcell Z hZ U₀ α₀ hα₀ hα₀c hU₀ hb
    ρ hρ hρc F hF ↦ ?_⟩
  subst hF
  set F := retainedBaseGaugeExtension (S := S) Z U₀
  obtain ⟨h1, h2, h5, h6, h8, h9, h10⟩ := hsmall α₀ ρ hα₀ hα₀c hρ hρc
  have hT16 : 16 ≤ ellT S.L S.mT := by
    have h8 : 8 ≤ S.L ^ S.mT := by have := pow_pos S.Lpos m₁; omega
    have h8' : (8 : ℝ) ≤ (S.L : ℝ) ^ S.mT := by exact_mod_cast h8
    change 16 ≤ 2 * (S.L : ℝ) ^ S.mT
    linarith only [h8']
  have hrefS := href S hSL hSm hϱ hT16 hT ΩD hΩ hW hcell Z hZ U₀ α₀ hα₀ h1 hU₀ hb h5
  obtain ⟨D, F₀, F₁, hfix, hconcl, -⟩ := hrefS.reconstructions
  obtain ⟨hCh, hLie, hser⟩ := hchart S hSL (hSm ▸ hm₂) hRM ΩD hΩ hW hG m₁ R₁ Z hZ U₀ α₀ hα₀ h2 hb F
    rfl hrefS.group hrefS.rows
  exact ⟨⟨_, isExpansionFamilyOn_retainedSupportedComparisonSolution hfix hconcl hCh hCcf.le
    (fun B hB ↦ hLie B hB.le) (zero_le_one.trans hBd) hB₅ h6 h8 h9 h10⟩,
    hconcl.isExpansionUniqueOn le_rfl, fun B hB ↦ hser B (hB.trans h6.le)⟩

end CoreLean.RetainedVariational
