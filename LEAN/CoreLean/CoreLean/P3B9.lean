module

public import CoreLean.RegionalPlaqAverages
public import CoreLean.WalkTransports

@[expose] public section

/-! # `lem:layer-pair`(i), P3B9: the chart of the averages on a region, and the moved averages

The proof of `retained_regional_plaq_averages` with its two intermediate facts as conclusions: on the region of a
plaquette (or, for `ν₀ = μ`, of a bond) the averages `M^l(U)` agree with the `G`-valued chart levels, and the chart
levels obey the averaging relation. With the chart as the reference field, `order_levels_active` for the pair
`(0, X)` gives `M^n(e^{iX}U)(c) = e^{iA'}M^n(U)(c)` with `‖A'‖ ≤ K_ot` (`prop:relative-average-order`(vi)).
* `retained_regional_chart`, `levels_moved_deviation`. -/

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

theorem retained_regional_chart [NeZero N] (G : GaugeGroup N)
    (hG : IsClosed G.mats) (h : ℕ) (hh : 1 ≤ h) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (m k nl : ℕ) (μ ν₀ : Fin 4), nl ≤ k → (∀ l < nl, 4 * h + 4 ≤ nn h m k l) →
    ∀ (c : Fin 4 → ℤ) (U : Config N (nn h m k 0)) (α : ℝ), IsGField G U →
    0 ≤ α → α ≤ ε →
    (∀ ν' κ x, Lat (Lz h) 0 x → Rq h nl μ ν₀ 0 x → Rq h nl μ ν₀ 0 (x + Pi.single ν' 1) →
      Rq h nl μ ν₀ 0 (x + Pi.single κ 1) → Rq h nl μ ν₀ 0 (x + Pi.single ν' 1 + Pi.single κ 1) →
      hs (((plaq U ν' κ (img h (baseOf h m k c nl 0) 0 x) : GLN) : Mat) - 1) ≤
        α * ((((2 * h + 1 : ℕ) : ℝ) ^ 2)⁻¹) ^ nl) →
    (∀ l ≤ nl, ∀ ν x, Lat (Lz h) l x → Rq h nl μ ν₀ l x → Rq h nl μ ν₀ l (x + Lz h ^ l • Pi.single ν 1) →
      Mpow h m k (fun _ => True) loga U l ν (img h (baseOf h m k c nl l) l x) =
        chartLevels G h m k U l ν (img h (baseOf h m k c nl l) l x)) ∧
    (∀ l < nl, ∀ ν x, Lat (Lz h) (l + 1) x → Rq h nl μ ν₀ (l + 1) x →
      Rq h nl μ ν₀ (l + 1) (x + Lz h ^ (l + 1) • Pi.single ν 1) →
      chartLevels G h m k U (l + 1) ν (img h (baseOf h m k c nl (l + 1)) (l + 1) x) =
        avgM (chartLevels G h m k U l) (img h (baseOf h m k c nl l) l x) ν h) := by
  classical
  obtain ⟨c₂, hc₂, hPL⟩ := plaq_levels_active_q G hG (NeZero.pos N)
  choose ce hce heq using fun ν : Fin 4 => avgM_eq_avgB G hG h ν
  let cem := Finset.univ.inf' Finset.univ_nonempty ce
  have hcem : 0 < cem := (Finset.lt_inf'_iff _).2 fun ν _ => hce ν
  let ε := min c₂ (cem / 2)
  refine ⟨ε, lt_min hc₂ (by positivity), ?_⟩
  intro m k nl μ ν₀ hnl hSize c U α hU hα hαε hBase
  let V := Mpow h m k (fun _ => True) loga U
  let W := chartLevels G h m k U
  let base := baseOf h m k c nl
  let K : ℝ := (((2 * h + 1 : ℕ) : ℝ) ^ 2)⁻¹
  have hK₀ : 0 ≤ K := by positivity
  have hK₁ : K ≤ 1 := by
    have hL : (1 : ℝ) ≤ ((2 * h + 1 : ℕ) : ℝ) := by push_cast; linarith
    exact inv_le_one_of_one_le₀ (one_le_pow₀ hL)
  have h2α : 2 * α ≤ cem := by
    have h := hαε.trans (min_le_right c₂ (cem / 2))
    linarith only [h]
  have hChartRel (j : ℕ) (hj : j < nl) (ν : Fin 4) (x : Fin 4 → ℤ)
      (hx : Lat (Lz h) (j + 1) x) :
      W (j + 1) ν (img h (base (j + 1)) (j + 1) x) =
        avgB G (W j) (img h (base j) j x) ν (2 * h + 1) (offP h) (ordG h) := by
    change avgB G (W j) (up h m k j (img h (base (j + 1)) (j + 1) x))
      ν (2 * h + 1) (offP h) (ordG h) = _
    rw [up_img h m k base j (hj.trans_le hnl)
      (base_up h m k c nl j hj (hj.trans_le hnl)) x hx]
  have hChartPlaq (j : ℕ) (hj : j ≤ nl) (ν κ : Fin 4) (x : Fin 4 → ℤ)
      (hx : Lat (Lz h) j x) (r₀ : Rq h nl μ ν₀ j x)
      (r₁ : Rq h nl μ ν₀ j (x + Lz h ^ j • Pi.single ν 1))
      (r₂ : Rq h nl μ ν₀ j (x + Lz h ^ j • Pi.single κ 1)) :
      hs (((plaq (W j) ν κ (img h (base j) j x) : GLN) : Mat) - 1) ≤ 2 * α * K ^ (nl - j) := by
    by_cases hνκ : ν = κ
    · subst κ
      rw [plaq_self, Units.val_one, sub_self, CoreLean.SupportCont.hs_zero]
      positivity
    have H := hPL h hh nl μ ν₀ (nn h m k) hSize base W (fun i _ => chartLevels_real hG h m k U hU i)
      (offP h) (ordG h) (by simp [Pts]) (fun p => card_ords_pos _)
      (offP_inM h) (ordG_perm h) α hα (hαε.trans (min_le_left _ _)) hBase j hj
      (fun i hi d y hy _ _ => hChartRel i (hi.trans_le hj) d y hy) ν κ hνκ x hx r₀ r₁ r₂
    simpa only [K, mul_assoc] using H
  have hCanonRel (j : ℕ) (hj' : j < nl) (ν : Fin 4) (x : Fin 4 → ℤ) (hx : Lat (Lz h) (j + 1) x)
      (r₀ : Rq h nl μ ν₀ (j + 1) x) (r₁ : Rq h nl μ ν₀ (j + 1) (x + Lz h ^ (j + 1) • Pi.single ν 1)) :
      W (j + 1) ν (img h (base (j + 1)) (j + 1) x) = avgM (W j) (img h (base j) j x) ν h := by
    have hDim := hSize j hj'
    have hαj : 2 * α * K ^ (nl - j) ≤ ce ν :=
      (mul_le_of_le_one_right (by positivity) (pow_le_one₀ hK₀ hK₁)).trans
        (h2α.trans (Finset.inf'_le _ (Finset.mem_univ ν)))
    have hCanon : avgM (W j) (img h (base j) j x) ν h =
        avgB G (W j) (img h (base j) j x) ν (2 * h + 1) (offP h) (ordG h) := by
      apply heq ν (W j) (chartLevels_real hG h m k U hU j) hDim
        (img h (base j) j x) (2 * α * K ^ (nl - j)) (by positivity) hαj
      intro d e z hz
      obtain ⟨x', hx', s₀, s₁, s₂, rfl⟩ := rq_box_plaq hDim (base j) hx r₀ r₁ hz
      exact hChartPlaq j (Nat.le_of_lt hj') d e x' hx' s₀ s₁ s₂
    exact (hChartRel j hj' ν x hx).trans hCanon.symm
  have hAgree : ∀ j ≤ nl, ∀ ν x, Lat (Lz h) j x → Rq h nl μ ν₀ j x →
      Rq h nl μ ν₀ j (x + Lz h ^ j • Pi.single ν 1) →
      V j ν (img h (base j) j x) = W j ν (img h (base j) j x) := by
    intro j
    induction j with
    | zero =>
      intro _ ν x _ _ _
      rfl
    | succ j ih =>
      intro hj ν x hx r₀ r₁
      have hj' : j < nl := hj
      have hDim := hSize j hj'
      have hEq : avgM (V j) (img h (base j) j x) ν h =
          avgM (W j) (img h (base j) j x) ν h := by
        apply avgM_local (by omega : 4 * h + 2 ≤ nn h m k j)
        intro κ z hz hz'
        obtain ⟨x', hx', s₀, s₁, rfl⟩ := rq_box_site hDim (base j) hx r₀ r₁
          (show BoxBond (img h (base j) j x) h ν κ z from ⟨hz, hz'⟩)
        exact ih (Nat.le_of_lt hj') κ x' hx' s₀ s₁
      exact (mpow_level h m k U c nl j hj' (hj'.trans_le hnl) ν x hx).trans
        (hEq.trans (hCanonRel j hj' ν x hx r₀ r₁).symm)
  exact ⟨hAgree, hCanonRel⟩

/-- **The moved averages** (`prop:relative-average-order`(vi) at the top level of a bond): see the module
documentation. -/
theorem levels_moved_deviation [NeZero N] (G : GaugeGroup N) (hG : IsClosed G.mats) (h : ℕ) (hh : 1 ≤ h) :
    ∃ c Ko : ℝ, 0 < c ∧ 0 ≤ Ko ∧ ∀ (m k nl : ℕ) (μ : Fin 4), nl ≤ k → (∀ l < nl, 4 * h + 4 ≤ nn h m k l) →
    ∀ (c0 : Fin 4 → ℤ) (U : Config N (nn h m k 0)) (X : Fin 4 → Site (nn h m k 0) → Mat) (α t : ℝ),
    IsGField G U → 0 ≤ α → 0 ≤ t → α ≤ c → t ≤ c →
    (∀ ν' κ x, Lat (Lz h) 0 x → Rg h nl μ 0 x → Rg h nl μ 0 (x + Pi.single ν' 1) →
      Rg h nl μ 0 (x + Pi.single κ 1) → Rg h nl μ 0 (x + Pi.single ν' 1 + Pi.single κ 1) →
      hs (((plaq U ν' κ (img h (baseOf h m k c0 nl 0) 0 x) : GLN) : Mat) - 1) ≤
        α * ((((2 * h + 1 : ℕ) : ℝ) ^ 2)⁻¹) ^ nl) →
    (∀ ρ x, Lat (Lz h) 0 x → Rg h nl μ 0 x → Rg h nl μ 0 (x + Lz h ^ 0 • Pi.single ρ 1) →
      ‖X ρ (img h (baseOf h m k c0 nl 0) 0 x)‖ ≤ t * ((((2 * h + 1 : ℕ) : ℝ)) ^ nl)⁻¹) →
    ∃ A' : Mat, Mpow h m k (fun _ => True) loga (moveC U X) nl μ (baseOf h m k c0 nl nl) =
        expU (Complex.I • A') * Mpow h m k (fun _ => True) loga U nl μ (baseOf h m k c0 nl nl) ∧
      ‖A'‖ ≤ Ko * t := by
  obtain ⟨ε, hε, hChart⟩ := retained_regional_chart G hG h hh
  obtain ⟨c, C₁, Ko, hc, hC₁, hKo, hord⟩ := order_levels_active G hG (NeZero.pos N) h hh
  refine ⟨min ε c, Ko, lt_min hε hc, hKo, ?_⟩
  intro m k nl μ hnl hSize c0 U X α t hU hα ht hαc htc hPl hX
  have hαε : α ≤ ε := hαc.trans (min_le_left _ _)
  have hαo : α ≤ c := hαc.trans (min_le_right _ _)
  have hto : t ≤ c := htc.trans (min_le_right _ _)
  obtain ⟨hAgree, hRel⟩ := hChart m k nl μ μ hnl hSize c0 U α hU hα hαε hPl
  let base := baseOf h m k c0 nl
  let Ul := chartLevels G h m k U
  let V : ∀ l, Config N (nn h m k l) := fun l => Mpow h m k (fun _ => True) loga (moveC U X) l
  have hlev := hord nl μ (nn h m k) hSize base Ul V V (SFBounds.BchainV h m k Ul X) (fun _ => 0)
    (SFBounds.gchainV h m k Ul X) (fun _ _ => 1) α t 0
    (chartLevels_real hG h m k U hU)
    (fun l hl ρ x hx r₀ r₁ => by
      have hlk : l < k := lt_of_lt_of_le hl hnl
      have hup := up_img h m k base l hlk (base_up h m k c0 nl l hl hlk) x hx
      refine ⟨hRel l hl ρ x hx r₀ r₁, mpow_level h m k _ c0 nl l hl hlk ρ x hx,
        mpow_level h m k _ c0 nl l hl hlk ρ x hx, ?_, (relLog_zero' h _ _ _).symm⟩
      show relLog (Ul l) (SFBounds.BchainV h m k Ul X l)
        (up h m k l (img h (base (l + 1)) (l + 1) x)) ρ h = _
      rw [hup])
    (fun l hl x hx _ => by
      have hlk : l < k := lt_of_lt_of_le hl hnl
      have hup := up_img h m k base l hlk (base_up h m k c0 nl l hl hlk) x hx
      refine ⟨?_, by simp [siteFactor_zero]⟩
      show SFBounds.gchainV h m k Ul X l (up h m k l (img h (base (l + 1)) (l + 1) x)) *
        siteFactor (Ul l) (SFBounds.BchainV h m k Ul X l)
          (up h m k l (img h (base (l + 1)) (l + 1) x)) h = _
      rw [hup])
    (fun _ => rfl) (fun _ => rfl)
    (fun ρ x hx r₀ r₁ => ⟨rfl, by simp [V, moveC_zero], hX ρ x hx r₀ r₁, by simp⟩)
    hPl hα ht le_rfl hαo hto hc.le nl le_rfl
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
      simp [Pi.smul_apply, smul_eq_mul, hPow]
    · simp [Pi.smul_apply, smul_eq_mul, Pi.single_eq_of_ne hν, hν]
  obtain ⟨⟨A', hA, hAn⟩, -, -⟩ := hlev.1 μ 0 hLat hZero hEnd
  have he : img h (base nl) nl 0 = base nl := by
    have hz0 : qt h nl 0 = 0 := by funext σ; simp [qt]
    rw [img, hz0, ofs_zero]
  have hTop := hAgree nl le_rfl μ 0 hLat hZero hEnd
  rw [he] at hA hTop
  refine ⟨A', ?_, ?_⟩
  · rw [hTop]; exact hA
  · simpa only [Nat.sub_self, pow_zero, _root_.inv_one, mul_one] using hAn

end CoreLean.RetainedRegionalRegularAverages
