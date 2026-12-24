module

public import CoreLean.P3B29a

@[expose] public section

/-! # `lem:layer-pair`(i), P3B29b: the moved levels and their transports are `G`-valued for a real move

See P3B29a.
* `levels_real_moved`. -/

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

/-- The constants of `levels_real_moved`. -/
theorem levels_real_moved_constants (ε cF cR cT CF CR Ko : ℝ) (hε : 0 < ε) (hcF : 0 < cF) (hcR : 0 < cR)
    (hcT : 0 < cT) (hCF : 0 ≤ CF) (hCR : 0 ≤ CR) (hKo : 0 < Ko) :
    ∃ cc : ℝ, 0 < cc ∧ ∀ α t : ℝ, 0 ≤ α → 0 < t → α ≤ cc → t ≤ cc →
      α ≤ ε ∧ 2 * α ≤ cF ∧ t ≤ cF ∧ 2 * α ≤ cR ∧ t ≤ cR ∧ CF * (2 * α + 2 * t) ≤ 1 ∧
      CR * (2 * α + 2 * t) ≤ 1 ∧ 4 * (Real.exp (Ko * t) - 1) + 2 * α ≤ cT := by
  let D := CF + CR
  have hD : 0 ≤ D := by positivity
  refine ⟨min (min (min ε (cF / 2)) (min (cR / 2) (1 / (4 * (D + 1)))))
    (min (min (cT / 4) (cT / (16 * (Ko + 1)))) (1 / (Ko + 1))), by positivity, ?_⟩
  intro α t hα ht hαc htc
  have k1 : α ≤ ε := hαc.trans ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
  have k2a : α ≤ cF / 2 := hαc.trans ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
  have k2b : t ≤ cF / 2 := htc.trans ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
  have k3a : α ≤ cR / 2 := hαc.trans ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have k3b : t ≤ cR / 2 := htc.trans ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have k4a : α ≤ 1 / (4 * (D + 1)) :=
    hαc.trans ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have k4b : t ≤ 1 / (4 * (D + 1)) :=
    htc.trans ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have k5 : α ≤ cT / 4 := hαc.trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
  have k6 : t ≤ cT / (16 * (Ko + 1)) :=
    htc.trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
  have k7 : t ≤ 1 / (Ko + 1) := htc.trans ((min_le_right _ _).trans (min_le_right _ _))
  have h4 : 2 * α + 2 * t ≤ 1 / (D + 1) := by
    have : 1 / (4 * (D + 1)) = (1 / (D + 1)) / 4 := by field_simp
    rw [this] at k4a k4b
    linarith
  have hD1 : D * (1 / (D + 1)) ≤ 1 := by
    rw [mul_one_div]; exact (div_le_one (by linarith)).2 (by linarith)
  have hKt1 : Ko * t ≤ 1 := by
    calc Ko * t ≤ (Ko + 1) * (1 / (Ko + 1)) := mul_le_mul (by linarith) k7 ht.le (by positivity)
      _ = 1 := by field_simp
  have hx0 : 0 ≤ Ko * t := by positivity
  have he1 : Real.exp (Ko * t) - 1 ≤ 2 * (Ko * t) := by
    have := Real.abs_exp_sub_one_le (x := Ko * t) (by rw [abs_of_nonneg hx0]; exact hKt1)
    rw [abs_of_nonneg hx0] at this
    linarith [(abs_le.1 this).2]
  have h16 := (le_div_iff₀ (by positivity : (0 : ℝ) < 16 * (Ko + 1))).1 k6
  have h8 : 8 * (Ko * t) ≤ cT / 2 := by nlinarith
  refine ⟨k1, by linarith, by linarith, by linarith, by linarith, ?_, ?_, by linarith⟩
  · calc CF * (2 * α + 2 * t) ≤ D * (1 / (D + 1)) :=
          mul_le_mul (by simp only [D]; linarith) h4 (by positivity) hD
      _ ≤ 1 := hD1
  · calc CR * (2 * α + 2 * t) ≤ D * (1 / (D + 1)) :=
          mul_le_mul (by simp only [D]; linarith) h4 (by positivity) hD
      _ ≤ 1 := hD1

/-- **The moved levels and their transports are `G`-valued for a real move** (see P3B29a). -/
theorem levels_real_moved [NeZero N] (G : GaugeGroup N) (hG : IsClosed G.mats) (h : ℕ) (hh : 1 ≤ h) :
    ∃ c : ℝ, 0 < c ∧ ∀ (m k nl : ℕ) (μ : Fin 4), nl ≤ k → (∀ l, 4 * h + 4 ≤ nn h m k l) →
    ∀ (c0 : Fin 4 → ℤ) (U : Config N (nn h m k 0)) (Xl X : Fin 4 → Site (nn h m k 0) → Mat) (α t : ℝ),
    IsGField G U → 0 ≤ α → 0 < t → α ≤ c → t ≤ c →
    (∀ ν' κ x, Lat (Lz h) 0 x → Rg h nl μ 0 x → Rg h nl μ 0 (x + Pi.single ν' 1) →
      Rg h nl μ 0 (x + Pi.single κ 1) → Rg h nl μ 0 (x + Pi.single ν' 1 + Pi.single κ 1) →
      hs (((plaq U ν' κ (img h (baseOf h m k c0 nl 0) 0 x) : GLN) : Mat) - 1) ≤
        α * ((((2 * h + 1 : ℕ) : ℝ) ^ 2)⁻¹) ^ nl) →
    (∀ ρ z, Xl ρ z ∈ G.lie) → ‖Xl‖ < t * ((((2 * h + 1 : ℕ) : ℝ)) ^ nl)⁻¹ →
    (∀ ρ x, Lat (Lz h) 0 x → Rg h nl μ 0 x → Rg h nl μ 0 (x + Lz h ^ 0 • Pi.single ρ 1) →
      X ρ (img h (baseOf h m k c0 nl 0) 0 x) = Xl ρ (img h (baseOf h m k c0 nl 0) 0 x)) →
    (∀ l ≤ nl, ∀ ρ x, Lat (Lz h) l x → Rg h nl μ l x → Rg h nl μ l (x + Lz h ^ l • Pi.single ρ 1) →
      Mpow h m k (fun _ => True) loga (moveC U X) l ρ (img h (baseOf h m k c0 nl l) l x) ∈ G.carrier) ∧
    (∀ l ≤ nl, ∀ y, Lat (Lz h) l y → Rg h nl μ l y → ∀ p : Fin l → Pts h,
      WB h (nn h m k) (baseOf h m k c0 nl) (fun l => Mpow h m k (fun _ => True) loga (moveC U X) l) l y p ∈
        G.carrier) := by
  classical
  obtain ⟨ε, hε, hChart⟩ := retained_regional_chart_box G hG h hh
  obtain ⟨cF, CF, C₁, hcF, hCF, hC₁, hF⟩ := fluct_lieC_from_data G hG h hh
  obtain ⟨cR, CR, hcR, hCR, hR⟩ := levels_real_G G hG h hh
  choose cTf hcTf hTf using fun μ : Fin 4 => block_transports_mem_G_region G hG h μ
  let cT := min (min (cTf 0) (cTf 1)) (min (cTf 2) (cTf 3))
  have hcT0 : 0 < cT := lt_min (lt_min (hcTf 0) (hcTf 1)) (lt_min (hcTf 2) (hcTf 3))
  have hcTle : ∀ μ, cT ≤ cTf μ := fun μ => by
    fin_cases μ
    · exact (min_le_left _ _).trans (min_le_left _ _)
    · exact (min_le_left _ _).trans (min_le_right _ _)
    · exact (min_le_right _ _).trans (min_le_left _ _)
    · exact (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨cc, hcc, hK⟩ := levels_real_moved_constants ε cF cR cT CF CR (4 * C₁ + 4) hε hcF hcR hcT0 hCF hCR
    (by positivity)
  refine ⟨cc, hcc, ?_⟩
  intro m k nl μ hnl hSizeAll c0 U Xl X α t hU hα ht hαc htc hPl hXlr hXn hXX
  obtain ⟨k1, k2, k3, k2', k3', hCEF, hCER, hcTa⟩ := hK α t hα ht hαc htc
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
  have hR' := hR nl μ (nn h m k) hSizeAll base Ul (fun a => SFBounds.BchainV h m k Ul a)
    (fun a => SFBounds.gchainV h m k Ul a) Wf (fun l => 2 * α * K ^ (nl - l)) t (2 * α) hUl hdatF hgrF
    (fun _ _ => rfl) (fun _ _ _ _ _ _ => ⟨rfl, rfl⟩) ha ht (by positivity) k2' k3' hCER
  -- the levels of the true move agree with those of the cut-off move on the region
  have hCone := coneB_region_all h m k nl μ hnl hSizeAll c0 (fun ρ z => moveC U X ρ z = moveC U Xl ρ z)
    (fun ρ x hx r₀ r₁ => by simp only [moveC, hXX ρ x hx r₀ r₁])
  have hMl : ∀ l ≤ nl, ∀ ρ x, Lat (Lz h) l x → Rg h nl μ l x → Rg h nl μ l (x + Lz h ^ l • Pi.single ρ 1) →
      Wf X l ρ (img h (base l) l x) = Wf Xl l ρ (img h (base l) l x) := fun l hl ρ x hx r₀ r₁ =>
    SFLocality.Mpow_local hSizeAll _ _ l ρ _ (hCone l hl ρ x hx r₀ r₁)
  have hReal : ∀ l ≤ nl, ∀ ρ x, Lat (Lz h) l x → Rg h nl μ l x → Rg h nl μ l (x + Lz h ^ l • Pi.single ρ 1) →
      Wf X l ρ (img h (base l) l x) ∈ G.carrier := fun l hl ρ x hx r₀ r₁ => by
    rw [hMl l hl ρ x hx r₀ r₁]
    exact hR' Xl hXlr hXn l hl ρ x hx r₀ r₁
  refine ⟨hReal, ?_⟩
  -- the transports
  have hKt0 : 0 ≤ (4 * C₁ + 4) * t := by positivity
  let a0 : ℕ → ℝ := fun _ => 4 * (Real.exp ((4 * C₁ + 4) * t) - 1) + 2 * α
  have ha0 : ∀ l, l < nl → 0 ≤ a0 l ∧ a0 l ≤ cTf μ := fun l _ => by
    have he0 : 0 ≤ Real.exp ((4 * C₁ + 4) * t) - 1 := by
      have := Real.add_one_le_exp ((4 * C₁ + 4) * t); linarith
    exact ⟨by positivity, hcTa.trans (hcTle μ)⟩
  have hdat : ∀ l, l < nl → ∀ x, Lat (Lz h) (l + 1) x → Rg h nl μ (l + 1) x →
      Rg h nl μ (l + 1) (x + Lz h ^ (l + 1) • Pi.single μ 1) →
      ∃ U' : Config N (nn h m k l), IsGField G U' ∧
        (∀ ν z, BoxBond (img h (base l) l x) h μ ν z → U' ν z = Wf X l ν z) ∧
        ∀ μ' ν' z, PlaqIn (boxR (img h (base l) l x) (loD h) (hiD h μ μ)) μ' ν' z →
          hs (((plaq U' μ' ν' z : GLN) : Mat) - 1) ≤ a0 l := by
    intro l hl x hx r₀ r₁
    refine box_field_real G (Wf X l) (Ul l) (hUl l) (fun ν z => BoxBond (img h (base l) l x) h μ ν z)
      (fun μ' ν' z => PlaqIn (boxR (img h (base l) l x) (loD h) (hiD h μ μ)) μ' ν' z) hKt0
      (fun ν z hb => ?_) (fun μ' ν' z hz => ?_)
    · obtain ⟨x', hx', s₀, s₁, rfl⟩ := rq_box_site (hSizeAll l) (base l) hx r₀ r₁ hb
      refine ⟨hReal l hl.le ν x' hx' s₀ s₁, ?_⟩
      obtain ⟨A', -, hA, hAn⟩ := hF' l hl.le ν x' hx' s₀ s₁ Xl (fun ρ z => G.lie_subset_lieC (hXlr ρ z)) hXn
      rw [hMl l hl.le ν x' hx' s₀ s₁]
      change hs ((((Wf Xl l ν (img h (base l) l x')) : GLN) : Mat) - _) ≤ _
      rw [hA]
      have hq : (Lr ^ (nl - l))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hL1)
      exact hs_move_sub_le A' _ (G.unitary _ (hUl l ν _))
        (hAn.trans (mul_le_of_le_one_right (by positivity) hq))
    · refine (hBox l hl μ x hx r₀ r₁ μ' ν' z hz).trans ?_
      exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ (by positivity) hK1)
  exact hTf μ nl (nn h m k) hSizeAll base (fun l => Wf X l) a0 hdat ha0

end CoreLean.RetainedRegionalRegularAverages

end
