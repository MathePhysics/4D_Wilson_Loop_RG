module

public import CoreLean.P3B29b
public import Mathlib.Tactic.Monotonicity.Lemmas
public import Mathlib.Topology.Algebra.Star.Unitary

@[expose] public section

/-! # `lem:layer-pair`(iv), LP4Ga: the transports of the moved levels lie in `G^c`

For a gauge field `U` with small plaquettes on the region of a bond of the level `n` and a form `X` which agrees on the
bonds of the region with a form `X_l` with values in `𝔤^c` and `‖X_l‖_∞ < tL^{-n}`, the composite transports
`W(y, ·)` of the levels `M^l(e^{iX}U)` lie in `G^c`: on the region the levels agree with those of `e^{iX_l}U`
(`Mpow_local`), which are `e^{iA'_l}U_l` with the chart levels `U_l` (`G`-valued, plaquettes `≤ 2α` on the boxes) and
`A'_l` in `𝔤^c`, `‖A'_l‖ ≤ (4C₁ + 4)t` (`fluct_lieC_from_data`); `block_transports_mem_Gc_region` applies with the
form `A'_l` chosen at each bond of the region. The analogue of `levels_real_moved` (P3B29b).
* `levels_Gc_moved`. -/

open Matrix NormedSpace Filter Topology Metric
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.RetainedRegionalRegularAverages

open LatticePaths LatticeKappa BlockPaths RegularAverages RelativeAverage
  MultiscaleAverages LevelsBridge AxialStraightLattice BoxGeometry AverageHolo MeanTransports AxialReference
  StraightExtension SFLocality

variable {N : ℕ}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => Matˣ
local notation "loga" => (fun W : GLN => LogM (W : Mat))

/-- **The transports of the moved levels lie in `G^c`** (see the module documentation). -/
theorem levels_Gc_moved [NeZero N] (G : GaugeGroup N) (hG : IsClosed G.mats) (hGl : G.LieInput)
    (hComplex : G.carrier ≤ G.complexified) (h : ℕ) (hh : 1 ≤ h) :
    ∃ c : ℝ, 0 < c ∧ ∀ (m k nl : ℕ) (μ : Fin 4), nl ≤ k → (∀ l, 4 * h + 4 ≤ nn h m k l) →
    ∀ (c0 : Fin 4 → ℤ) (U : Config N (nn h m k 0)) (Xl X : Fin 4 → Site (nn h m k 0) → Mat) (α t : ℝ),
    IsGField G U → 0 ≤ α → 0 < t → α ≤ c → t ≤ c →
    (∀ ν' κ x, Lat (Lz h) 0 x → Rg h nl μ 0 x → Rg h nl μ 0 (x + Pi.single ν' 1) →
      Rg h nl μ 0 (x + Pi.single κ 1) → Rg h nl μ 0 (x + Pi.single ν' 1 + Pi.single κ 1) →
      hs (((plaq U ν' κ (img h (baseOf h m k c0 nl 0) 0 x) : GLN) : Mat) - 1) ≤
        α * ((((2 * h + 1 : ℕ) : ℝ) ^ 2)⁻¹) ^ nl) →
    (∀ ρ z, Xl ρ z ∈ G.lieC) → ‖Xl‖ < t * ((((2 * h + 1 : ℕ) : ℝ)) ^ nl)⁻¹ →
    (∀ ρ x, Lat (Lz h) 0 x → Rg h nl μ 0 x → Rg h nl μ 0 (x + Lz h ^ 0 • Pi.single ρ 1) →
      X ρ (img h (baseOf h m k c0 nl 0) 0 x) = Xl ρ (img h (baseOf h m k c0 nl 0) 0 x)) →
    ∀ l ≤ nl, ∀ y, Lat (Lz h) l y → Rg h nl μ l y → ∀ p : Fin l → Pts h,
      WB h (nn h m k) (baseOf h m k c0 nl) (fun l => Mpow h m k (fun _ => True) loga (moveC U X) l) l y p ∈
        G.complexified := by
  classical
  obtain ⟨ε, hε, hChart⟩ := retained_regional_chart_box G hG h hh
  obtain ⟨cF, CF, C₁, hcF, hCF, hC₁, hF⟩ := fluct_lieC_from_data G hG h hh
  obtain ⟨cG, hcG, hGcT⟩ := block_transports_mem_Gc_region G hG hGl h
  obtain ⟨cc, hcc, hK⟩ := levels_real_moved_constants ε cF cF cG CF CF (4 * C₁ + 4) hε hcF hcF hcG hCF hCF
    (by positivity)
  set Ko : ℝ := 4 * C₁ + 4 with hKo
  have hKo0 : 0 < Ko := by positivity
  have hhr : (0 : ℝ) ≤ h := Nat.cast_nonneg h
  refine ⟨min cc (cG / (8 * h * Ko + 1)), lt_min hcc (by positivity), ?_⟩
  intro m k nl μ hnl hSizeAll c0 U Xl X α t hU hα ht hαc htc hPl hXll hXn hXX
  obtain ⟨k1, k2, k3, -, -, hCEF, -, hcTa⟩ := hK α t hα ht (hαc.trans (min_le_left _ _)) (htc.trans (min_le_left _ _))
  have htG : 8 * h * Ko * t ≤ cG := by
    have h1 := htc.trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at h1
    nlinarith only [h1, ht.le]
  have hSize : ∀ l < nl, 4 * h + 4 ≤ nn h m k l := fun l _ => hSizeAll l
  obtain ⟨-, hRel, hBox⟩ := hChart m k nl μ μ hnl hSize c0 U α hU hα k1 hPl
  let base := baseOf h m k c0 nl
  let Ul := chartLevels G h m k U
  have hUl := chartLevels_real hG h m k U hU
  let K : ℝ := (((2 * h + 1 : ℕ) : ℝ) ^ 2)⁻¹
  let Lr : ℝ := ((2 * h + 1 : ℕ) : ℝ)
  have hL1 : (1 : ℝ) ≤ Lr := by simp only [Lr]; push_cast; linarith
  have hK1 : K ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hL1)
  have ha : ∀ l, l < nl → 0 ≤ 2 * α * K ^ (nl - l) ∧
      2 * α * K ^ (nl - l) ≤ 2 * α * (Lr ^ (nl - l))⁻¹ := by
    intro l _
    refine ⟨by positivity, mul_le_mul_of_nonneg_left ?_ (by positivity)⟩
    change ((Lr ^ 2)⁻¹) ^ (nl - l) ≤ _
    rw [inv_pow, ← pow_mul]
    exact inv_anti₀ (by positivity) (pow_le_pow_right₀ hL1 (by omega))
  let Wf := fun a l => Mpow h m k (fun _ => True) loga (moveC U a) l
  have hdatF : ∀ l, l < nl → ∀ ρ x, Lat (Lz h) (l + 1) x → Rg h nl μ (l + 1) x →
      Rg h nl μ (l + 1) (x + Lz h ^ (l + 1) • Pi.single ρ 1) →
      (∀ μ' ν' z, PlaqIn (boxR (img h (base l) l x) (loD h) (hiD h ρ ρ)) μ' ν' z →
        hs (((plaq (Ul l) μ' ν' z : GLN) : Mat) - 1) ≤ 2 * α * K ^ (nl - l)) ∧
      Ul (l + 1) ρ (img h (base (l + 1)) (l + 1) x) = avgM (Ul l) (img h (base l) l x) ρ h ∧
      ∀ a, Wf a (l + 1) ρ (img h (base (l + 1)) (l + 1) x) = avgM (Wf a l) (img h (base l) l x) ρ h ∧
        SFBounds.BchainV h m k Ul a (l + 1) ρ (img h (base (l + 1)) (l + 1) x) =
          relLog (Ul l) (SFBounds.BchainV h m k Ul a l) (img h (base l) l x) ρ h := by
    intro l hl ρ x hx r₀ r₁
    have hlk : l < k := lt_of_lt_of_le hl hnl
    have hup := up_img h m k base l hlk (base_up h m k c0 nl l hl hlk) x hx
    refine ⟨hBox l hl ρ x hx r₀ r₁, hRel l hl ρ x hx r₀ r₁, fun a => ⟨mpow_level h m k _ c0 nl l hl hlk ρ x hx, ?_⟩⟩
    show relLog (Ul l) (SFBounds.BchainV h m k Ul a l)
      (up h m k l (img h (base (l + 1)) (l + 1) x)) ρ h = _
    rw [hup]
  have hgrF : ∀ l, l < nl → ∀ x, Lat (Lz h) (l + 1) x → Rg h nl μ (l + 1) x → ∀ a,
      SFBounds.gchainV h m k Ul a (l + 1) (img h (base (l + 1)) (l + 1) x) =
        SFBounds.gchainV h m k Ul a l (img h (base l) l x) *
          siteFactor (Ul l) (SFBounds.BchainV h m k Ul a l) (img h (base l) l x) h := by
    intro l hl x hx _ a
    have hlk : l < k := lt_of_lt_of_le hl hnl
    have hup := up_img h m k base l hlk (base_up h m k c0 nl l hl hlk) x hx
    show SFBounds.gchainV h m k Ul a l (up h m k l (img h (base (l + 1)) (l + 1) x)) *
      siteFactor (Ul l) (SFBounds.BchainV h m k Ul a l)
        (up h m k l (img h (base (l + 1)) (l + 1) x)) h = _
    rw [hup]
  have hF' := hF nl μ (nn h m k) hSizeAll base Ul (fun a => SFBounds.BchainV h m k Ul a)
    (fun a => SFBounds.gchainV h m k Ul a) Wf (fun l => 2 * α * K ^ (nl - l)) t (2 * α) hUl hdatF hgrF
    (fun _ _ => rfl) (fun _ _ _ _ _ _ => ⟨rfl, rfl⟩) ha ht (by positivity) k2 k3 hCEF
  -- the levels of the true move agree with those of the cut-off move on the region
  have hCone := coneB_region_all h m k nl μ hnl hSizeAll c0 (fun ρ z => moveC U X ρ z = moveC U Xl ρ z)
    (fun ρ x hx r₀ r₁ => by simp only [moveC, hXX ρ x hx r₀ r₁])
  have hMl : ∀ l ≤ nl, ∀ ρ x, Lat (Lz h) l x → Rg h nl μ l x → Rg h nl μ l (x + Lz h ^ l • Pi.single ρ 1) →
      Wf X l ρ (img h (base l) l x) = Wf Xl l ρ (img h (base l) l x) := fun l hl ρ x hx r₀ r₁ =>
    SFLocality.Mpow_local hSizeAll _ _ l ρ _ (hCone l hl ρ x hx r₀ r₁)
  -- the forms `A'_l` of the levels on the region
  let Bd : ℕ → ℝ := fun l => Ko * t * (Lr ^ (nl - l))⁻¹
  let P : ∀ l, Fin 4 → Site (nn h m k l) → Mat → Prop := fun l ν z B =>
    B ∈ G.lieC ∧ Wf X l ν z = expU (Complex.I • B) * Ul l ν z ∧ ‖B‖ ≤ Bd l
  let A' : ∀ l, Fin 4 → Site (nn h m k l) → Mat := fun l ν z =>
    if hz : ∃ B, P l ν z B then hz.choose else 0
  have hA'spec : ∀ l ≤ nl, ∀ ν x, Lat (Lz h) l x → Rg h nl μ l x →
      Rg h nl μ l (x + Lz h ^ l • Pi.single ν 1) → P l ν (img h (base l) l x) (A' l ν (img h (base l) l x)) := by
    intro l hl ν x hx r₀ r₁
    have hex : ∃ B, P l ν (img h (base l) l x) B := by
      obtain ⟨B, hBl, hBe, hBn⟩ := hF' l hl ν x hx r₀ r₁ Xl hXll hXn
      refine ⟨B, hBl, ?_, hBn⟩
      rw [hMl l hl ν x hx r₀ r₁]
      exact hBe
    simp only [A', dif_pos hex]
    exact hex.choose_spec
  have hBd : ∀ l, Bd l ≤ Ko * t := fun l => by
    have hq : (Lr ^ (nl - l))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hL1)
    exact mul_le_of_le_one_right (by positivity) hq
  refine hGcT nl μ (nn h m k) hSizeAll base Ul (fun l => Wf X l) A' (fun l => 2 * α * K ^ (nl - l))
    (fun l => Ko * t) hUl ?_ ?_ ?_ ?_ hComplex
  · intro l hl ν x hx r₀ r₁
    exact (hA'spec l hl.le ν x hx r₀ r₁).2.1
  · intro l hl ρ x hx r₀ r₁
    refine ⟨(hdatF l hl ρ x hx r₀ r₁).1, fun ν z hb => ?_⟩
    obtain ⟨x', hx', s₀, s₁, rfl⟩ := rq_box_site (hSizeAll l) (base l) hx r₀ r₁ hb
    exact (hA'spec l hl.le ν x' hx' s₀ s₁).2.2.trans (hBd l)
  · intro l _
    have hKt : 0 ≤ Ko * t := by positivity
    have he0 : 0 ≤ Real.exp (Ko * t) - 1 := by
      have := Real.add_one_le_exp (Ko * t); linarith only [this, hKt]
    refine ⟨by positivity, by positivity, ?_, ?_⟩
    · have h1 : 2 * α * K ^ (nl - l) ≤ 2 * α :=
        mul_le_of_le_one_right (by positivity) (pow_le_one₀ (by positivity) hK1)
      linarith only [h1, hcTa, he0]
    · nlinarith only [htG]
  · intro l hl ν x hx r₀ r₁
    exact (hA'spec l hl.le ν x hx r₀ r₁).1

end CoreLean.RetainedRegionalRegularAverages

end
