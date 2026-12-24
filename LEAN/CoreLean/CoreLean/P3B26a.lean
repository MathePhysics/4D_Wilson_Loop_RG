module

public import CoreLean.P3B24b
public import CoreLean.PropagatorsCorCovarianceCone

@[expose] public section

/-! # `lem:layer-pair`(i), P3B26a: the cone conditions of the moved levels

For a gauge field `U` with small plaquettes on the region of a bond of the level `n` and a form `X` with values in
`𝔤^c` and `‖X‖_∞ < tL^{-n}`, the cone conditions `QGood1` (the group means and loops of every averaging box below the
bond are in the domain of `Log`) hold for `e^{iX}U` at the bond: on the box of every region bond of the level `l + 1`,
`M^l(e^{iX}U) = e^{iA'_l}U_l` with the `G`-valued chart levels `U_l` and the fluctuations of `fluct_lieC_from_data`
(`levels_transports_bound`), and `core_good` applies; `goodAt_local` and `loopsGood_local` transfer the conditions.
* `levels_QGood1`. -/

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

/-- **The cone conditions of the moved levels** (see the module documentation). -/
theorem levels_QGood1 [NeZero N] (G : GaugeGroup N) (hG : IsClosed G.mats) (h : ℕ) (hh : 1 ≤ h) :
    ∃ c : ℝ, 0 < c ∧ ∀ (m k nl : ℕ) (μ : Fin 4), nl ≤ k → (∀ l, 4 * h + 4 ≤ nn h m k l) →
    ∀ (c0 : Fin 4 → ℤ) (U : Config N (nn h m k 0)) (X : Fin 4 → Site (nn h m k 0) → Mat) (α t : ℝ),
    IsGField G U → 0 ≤ α → 0 < t → α ≤ c → t ≤ c →
    (∀ ν' κ x, Lat (Lz h) 0 x → Rg h nl μ 0 x → Rg h nl μ 0 (x + Pi.single ν' 1) →
      Rg h nl μ 0 (x + Pi.single κ 1) → Rg h nl μ 0 (x + Pi.single ν' 1 + Pi.single κ 1) →
      hs (((plaq U ν' κ (img h (baseOf h m k c0 nl 0) 0 x) : GLN) : Mat) - 1) ≤
        α * ((((2 * h + 1 : ℕ) : ℝ) ^ 2)⁻¹) ^ nl) →
    (∀ ρ z, X ρ z ∈ G.lieC) → ‖X‖ < t * ((((2 * h + 1 : ℕ) : ℝ)) ^ nl)⁻¹ →
    SFCov.QGood1 h m k (moveC U X) nl μ (baseOf h m k c0 nl nl) := by
  classical
  obtain ⟨ε, hε, hChart⟩ := retained_regional_chart_box G hG h hh
  obtain ⟨cF, CF, C₁, hcF, hCF, hC₁, hF⟩ := fluct_lieC_from_data G hG h hh
  have hcg : ∀ μ : Fin 4, ∃ c : ℝ, 0 < c ∧
      ∀ {n : ℕ} [NeZero n] (U : Config N n), U.IsGaugeField → 4 * h + 4 ≤ n → ∀ (y : Site n) (α₀ α₁ : ℝ),
        0 ≤ α₀ → 0 ≤ α₁ → α₀ ≤ c → α₁ ≤ c →
        (∀ μ' ν' z, PlaqIn (boxR y (loD h) (hiD h μ μ)) μ' ν' z →
          hs (((plaq U μ' ν' z : GLN) : Mat) - 1) ≤ α₀) →
        ∀ A' : Fin 4 → Site n → Mat, (∀ ρ z, BoxBond y h μ ρ z → ‖A' ρ z‖ ≤ α₁) →
          GoodAt (moveC U A') y h ∧ GoodAt (moveC U A') (cPlus y μ h) h ∧ LoopsGood (moveC U A') y μ h ∧
          ∀ B : Fin 4 → Site n → Mat, (∀ ρ z, BoxBond y h μ ρ z → B ρ z = 0) →
            Qlin (moveC U A') y μ h B = 0 := fun μ => core_good (N := N) h μ
  choose cgf hcgf hcore using hcg
  let cg := min (min (cgf 0) (cgf 1)) (min (cgf 2) (cgf 3))
  have hcg0 : 0 < cg := lt_min (lt_min (hcgf 0) (hcgf 1)) (lt_min (hcgf 2) (hcgf 3))
  have hcgle : ∀ μ, cg ≤ cgf μ := fun μ => by
    fin_cases μ
    · exact (min_le_left _ _).trans (min_le_left _ _)
    · exact (min_le_left _ _).trans (min_le_right _ _)
    · exact (min_le_right _ _).trans (min_le_left _ _)
    · exact (min_le_right _ _).trans (min_le_right _ _)
  let Ko := 4 * C₁ + 4
  have hKo : 0 < Ko := by positivity
  let cT := min (min (ε / 2) (cF / 2)) (min (min cF (1 / (4 * (CF + 1)))) (min (cg / 2) (cg / Ko)))
  refine ⟨cT, by positivity, ?_⟩
  intro m k nl μ hnl hSizeAll c0 U X α t hU hα ht hαc htc hPl hXlie hXn
  have k1 : α ≤ ε := by
    have := hαc.trans ((min_le_left _ _).trans (min_le_left _ _)); linarith
  have k2 : 2 * α ≤ cF := by
    have := hαc.trans ((min_le_left _ _).trans (min_le_right _ _)); linarith
  have k3 : t ≤ cF := htc.trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
  have hα4 : α ≤ 1 / (4 * (CF + 1)) :=
    hαc.trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
  have ht4 : t ≤ 1 / (4 * (CF + 1)) :=
    htc.trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
  have k4 : 2 * α ≤ cg := by
    have := hαc.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))); linarith
  have k5 : t ≤ cg / Ko := htc.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hKot : Ko * t ≤ cg := by
    have := mul_le_mul_of_nonneg_left k5 hKo.le; rwa [mul_div_cancel₀ _ hKo.ne'] at this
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
  have hK1 : K ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hL1)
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
  have hA'f (l ν z) (hz : RB l ν z) : Wf X l ν z = moveC (Ul l) (A'f l) ν z ∧
      ‖A'f l ν z‖ ≤ Ko * t * (Lr ^ (nl - l))⁻¹ := by
    simp only [A'f, dif_pos hz, moveC]
    exact (Classical.choose_spec (hex l ν z hz)).2
  -- the cone conditions, from the top down
  have key : ∀ l ≤ nl, ∀ κ x, Lat (Lz h) l x → Rg h nl μ l x → Rg h nl μ l (x + Lz h ^ l • Pi.single κ 1) →
      SFCov.QGood1 h m k (moveC U X) l κ (img h (base l) l x) := by
    intro l
    induction l with
    | zero => intros; trivial
    | succ l ih =>
      intro hl κ x hx r₀ r₁
      have hlk : l < k := by omega
      have hl' : l < nl := by omega
      have hup := up_img h m k base l hlk (base_up h m k c0 nl l hl' hlk) x hx
      set y := img h (base l) l x
      have hn₂ : 4 * h + 2 ≤ nn h m k l := le_trans (by omega) (hSizeAll l)
      -- on the box, the level is the chart level moved by the fluctuation
      have hEq (ν : Fin 4) (z : Site (nn h m k l)) (hz : BoxBond y h κ ν z) :
          Wf X l ν z = moveC (Ul l) (A'f l) ν z := by
        obtain ⟨x', hx', s₀, s₁, rfl⟩ := rq_box_site (hSizeAll l) (base l) hx r₀ r₁ hz
        exact (hA'f l ν _ ⟨x', hl'.le, hx', s₀, s₁, rfl⟩).1
      have hAb (ρ : Fin 4) (z : Site (nn h m k l)) (hz : BoxBond y h κ ρ z) : ‖A'f l ρ z‖ ≤ cgf κ := by
        obtain ⟨x', hx', s₀, s₁, rfl⟩ := rq_box_site (hSizeAll l) (base l) hx r₀ r₁ hz
        refine (hA'f l ρ _ ⟨x', hl'.le, hx', s₀, s₁, rfl⟩).2.trans ?_
        have : (Lr ^ (nl - l))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hL1)
        calc Ko * t * (Lr ^ (nl - l))⁻¹ ≤ Ko * t := mul_le_of_le_one_right (by positivity) this
          _ ≤ cg := hKot
          _ ≤ cgf κ := hcgle κ
      have hα0 : 2 * α * K ^ (nl - l) ≤ cgf κ :=
        ((mul_le_of_le_one_right (by positivity) (pow_le_one₀ (by positivity) hK1))).trans (k4.trans (hcgle κ))
      obtain ⟨hG0, hG1, hLoop, -⟩ := hcore κ (Ul l) (chartLevels_real hG h m k U hU l).gauge (hSizeAll l) y
        (2 * α * K ^ (nl - l)) (cgf κ) (by positivity) (hcgf κ).le hα0 le_rfl (hBox l hl' κ x hx r₀ r₁)
        (A'f l) hAb
      change GoodAt (Wf X l) (up h m k l (img h (base (l + 1)) (l + 1) x)) h ∧
        GoodAt (Wf X l) (cPlus (up h m k l (img h (base (l + 1)) (l + 1) x)) κ h) h ∧
        LoopsGood (Wf X l) (up h m k l (img h (base (l + 1)) (l + 1) x)) κ h ∧
        ∀ ρ z, BoxBond (up h m k l (img h (base (l + 1)) (l + 1) x)) h κ ρ z →
          SFCov.QGood1 h m k (moveC U X) l ρ z
      rw [hup]
      refine ⟨(goodAt_local hn₂ fun ν z hz hz' => hEq ν z ⟨Or.inl hz, Or.inl hz'⟩).2 hG0,
        (goodAt_local hn₂ fun ν z hz hz' =>
          hEq ν z ⟨Or.inr (bp_of_bm_plus hn₂ hz), Or.inr (bp_of_bm_plus hn₂ hz')⟩).2 hG1,
        (loopsGood_local hn₂ fun ν z hz hz' => hEq ν z ⟨hz, hz'⟩).2 hLoop, fun ρ z hz => ?_⟩
      obtain ⟨x', hx', s₀, s₁, rfl⟩ := rq_box_site (hSizeAll l) (base l) hx r₀ r₁ hz
      exact ih (by omega) ρ x' hx' s₀ s₁
  have hPow : 0 ≤ Lz h ^ nl := pow_nonneg (Lz_pos h).le _
  have hLat : Lat (Lz h) nl (0 : Fin 4 → ℤ) := fun σ => dvd_zero _
  have hZero : Rg h nl μ nl (0 : Fin 4 → ℤ) := by
    intro ν
    change -Hw h nl nl ≤ 0 ∧ (0 : ℤ) ≤ (if ν = μ ∨ ν = μ then Lz h ^ nl else 0) + Hw h nl nl
    rw [Hw_self]
    split_ifs <;> simp [hPow]
  have hEnd : Rg h nl μ nl (0 + Lz h ^ nl • Pi.single μ 1) := by
    intro ν
    change -Hw h nl nl ≤ (0 + Lz h ^ nl • Pi.single μ 1 : Fin 4 → ℤ) ν ∧
      (0 + Lz h ^ nl • Pi.single μ 1 : Fin 4 → ℤ) ν ≤
        (if ν = μ ∨ ν = μ then Lz h ^ nl else 0) + Hw h nl nl
    rw [Hw_self]
    by_cases hν : ν = μ
    · subst ν
      simp [hPow]
    · simp [hν]
  have he : img h (base nl) nl 0 = base nl := by
    have hz0 : qt h nl 0 = 0 := by funext σ; simp [qt]
    rw [img, hz0, ofs_zero]
  have H := key nl le_rfl μ 0 hLat hZero hEnd
  rwa [he] at H

end CoreLean.RetainedRegionalRegularAverages

end
