module

public import CoreLean.P3B24a
public import CoreLean.P3B17

@[expose] public section

/-! # `lem:layer-pair`(i), P3B24b: the bounds of the composite transports of the moved levels

* `WB_zero_add`: `WB` over the levels `0 + l` is `WB` over the levels `l`.
* `levels_transports_bound`: `block_transports_bound` (`lem:block-average-transports`) for the moved levels
  `M^l(e^{iX}U)` with the `G`-valued chart levels of `U` as the reference and the fluctuations of
  `fluct_lieC_from_data`, chosen on the bonds of the region: `‖Ad_{W(y,x)}^{±1}Z‖ ≤ 2‖Z‖` at the top. -/

open Matrix NormedSpace Filter Topology Metric
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.RetainedRegionalRegularAverages

open LatticePaths LatticeKappa BlockPaths RegularAverages RelativeAverage
  MultiscaleAverages LevelsBridge AxialStraightLattice BoxGeometry AverageHolo MeanTransports AxialReference
  StraightExtension

variable {N : ℕ}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => Matˣ
local notation "loga" => (fun W : GLN => LogM (W : Mat))

theorem trans_index_eq (h : ℕ) (nn : ℕ → ℕ) [∀ l, NeZero (nn l)] (base : ∀ l, Site (nn l))
    (V : ∀ l, Config N (nn l)) (l : ℕ) (y : Fin 4 → ℤ) (q : Pts h) :
    ∀ j, j = l → trans (V j) (img h (base j) l y) h q = trans (V l) (img h (base l) l y) h q := by
  intro j hj
  subst hj
  rfl

/-- **`WB` along `0 + l = l`.** -/
theorem WB_zero_add (h : ℕ) (nn : ℕ → ℕ) [∀ l, NeZero (nn l)] (base : ∀ l, Site (nn l))
    (V : ∀ l, Config N (nn l)) :
    ∀ n y (p : Fin n → Pts h), WB h (fun l => nn (0 + l)) (fun l => base (0 + l)) (fun l => V (0 + l)) n y p =
      WB h nn base V n y p := by
  intro n
  induction n with
  | zero => intro _ _; rfl
  | succ n ih =>
    intro y p
    simp only [WB]
    rw [ih, trans_index_eq h nn base V n y (p 0) (0 + n) (Nat.zero_add n)]

/-- **The bounds of the composite transports of the moved levels** (see the module documentation). -/
theorem levels_transports_bound [NeZero N] (G : GaugeGroup N) (hG : IsClosed G.mats) (h : ℕ) (hh : 1 ≤ h) :
    ∃ c : ℝ, 0 < c ∧ ∀ (m k nl : ℕ) (μ : Fin 4), nl ≤ k → (∀ l, 4 * h + 4 ≤ nn h m k l) →
    ∀ (c0 : Fin 4 → ℤ) (U : Config N (nn h m k 0)) (X : Fin 4 → Site (nn h m k 0) → Mat) (α t : ℝ),
    IsGField G U → 0 ≤ α → 0 < t → α ≤ c → t ≤ c →
    (∀ ν' κ x, Lat (Lz h) 0 x → Rg h nl μ 0 x → Rg h nl μ 0 (x + Pi.single ν' 1) →
      Rg h nl μ 0 (x + Pi.single κ 1) → Rg h nl μ 0 (x + Pi.single ν' 1 + Pi.single κ 1) →
      hs (((plaq U ν' κ (img h (baseOf h m k c0 nl 0) 0 x) : GLN) : Mat) - 1) ≤
        α * ((((2 * h + 1 : ℕ) : ℝ) ^ 2)⁻¹) ^ nl) →
    (∀ ρ z, X ρ z ∈ G.lieC) → ‖X‖ < t * ((((2 * h + 1 : ℕ) : ℝ)) ^ nl)⁻¹ →
    ∀ (p : Fin nl → Pts h) (Z : Mat),
      ‖Ad (WB h (nn h m k) (baseOf h m k c0 nl) (Mpow h m k (fun _ => True) loga (moveC U X)) nl 0 p) Z‖ ≤
          2 * ‖Z‖ ∧
      ‖Ad (WB h (nn h m k) (baseOf h m k c0 nl) (Mpow h m k (fun _ => True) loga (moveC U X)) nl 0 p)⁻¹ Z‖ ≤
          2 * ‖Z‖ := by
  classical
  obtain ⟨ε, hε, hChart⟩ := retained_regional_chart_box G hG h hh
  obtain ⟨cF, CF, C₁, hcF, hCF, hC₁, hF⟩ := fluct_lieC_from_data G hG h hh
  obtain ⟨cB, CB, hcB, hCB, hB⟩ := block_transports_bound G hG h hh
  let Ko := 4 * C₁ + 4
  have hKo : 0 < Ko := by positivity
  let cT := min (min (ε / 2) (cF / 2)) (min (min cF (1 / (4 * (CF + 1))))
    (min (cB / 2) (min (cB / Ko) (Real.log 2 / (2 * (CB + 1) * Ko)))))
  have hlog := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  refine ⟨cT, by positivity, ?_⟩
  intro m k nl μ hnl hSizeAll c0 U X α t hU hα ht hαc htc hPl hXlie hXn p Z
  have k1 : α ≤ ε := by
    have := hαc.trans ((min_le_left _ _).trans (min_le_left _ _)); linarith
  have k2 : 2 * α ≤ cF := by
    have := hαc.trans ((min_le_left _ _).trans (min_le_right _ _)); linarith
  have k3 : t ≤ cF := htc.trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
  have hα4 : α ≤ 1 / (4 * (CF + 1)) := hαc.trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
  have ht4 : t ≤ 1 / (4 * (CF + 1)) := htc.trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
  have k4 : 2 * α ≤ cB := by
    have := hαc.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))); linarith
  have k5 : t ≤ cB / Ko := htc.trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
    (min_le_left _ _))))
  have k6 : t ≤ Real.log 2 / (2 * (CB + 1) * Ko) := htc.trans ((min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_right _ _))))
  have hCE : CF * (2 * α + 2 * t) ≤ 1 := by
    have h3 : (2 * α + 2 * t) ≤ 1 / (CF + 1) := by
      have : 1 / (4 * (CF + 1)) = (1 / (CF + 1)) / 4 := by field_simp
      rw [this] at hα4 ht4
      linarith
    calc CF * (2 * α + 2 * t) ≤ CF * (1 / (CF + 1)) := mul_le_mul_of_nonneg_left h3 hCF
      _ ≤ 1 := by rw [mul_one_div]; exact (div_le_one (by linarith)).2 (by linarith)
  have hSize : ∀ l < nl, 4 * h + 4 ≤ nn h m k l := fun l _ => hSizeAll l
  obtain ⟨hAgree, hRel, hBox⟩ := hChart m k nl μ μ hnl hSize c0 U α hU hα k1 hPl
  let base := baseOf h m k c0 nl
  let Ul := chartLevels G h m k U
  let K : ℝ := (((2 * h + 1 : ℕ) : ℝ) ^ 2)⁻¹
  let Lr : ℝ := ((2 * h + 1 : ℕ) : ℝ)
  have hL1 : (1 : ℝ) ≤ Lr := by simp only [Lr]; push_cast; linarith
  have ha : ∀ l, l < nl → 0 ≤ 2 * α * K ^ (nl - l) ∧
      2 * α * K ^ (nl - l) ≤ 2 * α * (Lr ^ (nl - l))⁻¹ := by
    intro l _
    refine ⟨by positivity, mul_le_mul_of_nonneg_left ?_ (by positivity)⟩
    change ((Lr ^ 2)⁻¹) ^ (nl - l) ≤ _
    rw [inv_pow, ← pow_mul]
    exact inv_anti₀ (by positivity) (pow_le_pow_right₀ hL1 (by omega))
  let Wf := fun a l => Mpow h m k (fun _ => True) loga (moveC U a) l
  have hF' := hF nl μ (nn h m k) hSizeAll base Ul (fun a => SFBounds.BchainV h m k Ul a)
    (fun a => SFBounds.gchainV h m k Ul a) Wf
    (fun l => 2 * α * K ^ (nl - l)) t (2 * α) (chartLevels_real hG h m k U hU)
    (fun l hl ρ x hx r₀ r₁ => by
      have hlk : l < k := lt_of_lt_of_le hl hnl
      have hup := up_img h m k base l hlk (base_up h m k c0 nl l hl hlk) x hx
      refine ⟨hBox l hl ρ x hx r₀ r₁, hRel l hl ρ x hx r₀ r₁, fun a => ⟨mpow_level h m k _ c0 nl l hl hlk ρ x hx, ?_⟩⟩
      show relLog (Ul l) (SFBounds.BchainV h m k Ul a l)
        (up h m k l (img h (base (l + 1)) (l + 1) x)) ρ h = _
      rw [hup])
    (fun l hl x hx _ a => by
      have hlk : l < k := lt_of_lt_of_le hl hnl
      have hup := up_img h m k base l hlk (base_up h m k c0 nl l hl hlk) x hx
      show SFBounds.gchainV h m k Ul a l (up h m k l (img h (base (l + 1)) (l + 1) x)) *
        siteFactor (Ul l) (SFBounds.BchainV h m k Ul a l)
          (up h m k l (img h (base (l + 1)) (l + 1) x)) h = _
      rw [hup])
    (fun _ _ => rfl) (fun _ _ _ _ _ _ => ⟨rfl, rfl⟩) ha ht (by positivity) k2 k3 hCE
  -- the fluctuations on the bonds of the region
  let RB (l : ℕ) (ν : Fin 4) (z : Site (nn h m k l)) : Prop :=
    ∃ x, l ≤ nl ∧ Lat (Lz h) l x ∧ Rg h nl μ l x ∧ Rg h nl μ l (x + Lz h ^ l • Pi.single ν 1) ∧
      img h (base l) l x = z
  have hex : ∀ l ν z, RB l ν z → ∃ A' ∈ G.lieC, Wf X l ν z = expU (Complex.I • A') * Ul l ν z ∧
      ‖A'‖ ≤ Ko * t * (Lr ^ (nl - l))⁻¹ := by
    intro l ν z ⟨x, hl, hx, r₀, r₁, hz⟩
    obtain ⟨A', hA'lie, hA, hAn⟩ := hF' l hl ν x hx r₀ r₁ X hXlie hXn
    exact ⟨A', hA'lie, hz ▸ hA, hAn⟩
  let A'f : ∀ l, Fin 4 → Site (nn h m k l) → Mat := fun l ν z =>
    if hz : RB l ν z then Classical.choose (hex l ν z hz) else 0
  have hA'f (l ν z) (hz : RB l ν z) : Wf X l ν z = expU (Complex.I • A'f l ν z) * Ul l ν z ∧
      ‖A'f l ν z‖ ≤ Ko * t * (Lr ^ (nl - l))⁻¹ := by
    simp only [A'f, dif_pos hz]
    exact (Classical.choose_spec (hex l ν z hz)).2
  have hBt := hB nl μ (nn h m k) hSizeAll base Ul (Wf X) A'f (fun l => 2 * α * K ^ (nl - l))
    (fun l => Ko * t * (Lr ^ (nl - l))⁻¹) (Ko * t) (chartLevels_real hG h m k U hU)
    (fun l hl ν x hx r₀ r₁ => by
      obtain ⟨h1, -⟩ := hA'f l ν _ ⟨x, hl.le, hx, r₀, r₁, rfl⟩
      exact h1)
    (fun l hl ρ x hx r₀ r₁ => by
      refine ⟨hBox l hl ρ x hx r₀ r₁, fun ν z hz => ?_⟩
      obtain ⟨x', hx', s₀, s₁, rfl⟩ := rq_box_site (hSize l hl) (base l) hx r₀ r₁ hz
      exact (hA'f l ν _ ⟨x', hl.le, hx', s₀, s₁, rfl⟩).2)
    (fun l hl => ⟨by positivity, by positivity,
      ((mul_le_of_le_one_right (by positivity) (pow_le_one₀ (by positivity)
        (inv_le_one_of_one_le₀ (one_le_pow₀ hL1)))).trans k4), le_rfl⟩)
    (by positivity)
    (by have := mul_le_mul_of_nonneg_left k5 hKo.le; rw [mul_div_cancel₀ _ hKo.ne'] at this; linarith)
    (by
      have := mul_le_mul_of_nonneg_left k6 (by positivity : (0 : ℝ) ≤ 2 * (CB + 1) * Ko)
      rw [mul_div_cancel₀ _ (by positivity)] at this
      nlinarith)
  have hPow : 0 ≤ Lz h ^ nl := pow_nonneg (Lz_pos h).le _
  have hLat : Lat (Lz h) nl (0 : Fin 4 → ℤ) := fun σ => dvd_zero _
  have hZero : Rg h nl μ nl (0 : Fin 4 → ℤ) := by
    intro ν
    change -Hw h nl nl ≤ 0 ∧ (0 : ℤ) ≤ (if ν = μ ∨ ν = μ then Lz h ^ nl else 0) + Hw h nl nl
    rw [Hw_self]
    split_ifs <;> simp [hPow]
  exact hBt nl le_rfl 0 hLat hZero p Z

end CoreLean.RetainedRegionalRegularAverages

end
