module

public import CoreLean.LevelsBridge
public import CoreLean.RelativeAverageLocal

@[expose] public section

/-! Regularity of the canonical iterated gauge averages on one averaging region. -/

open Matrix
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.RetainedRegionalRegularAverages

open LatticePaths LatticeKappa BlockPaths RegularAverages RelativeAverage
  MultiscaleAverages LevelsBridge AxialStraightLattice BoxGeometry

variable {N : ℕ}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => Matˣ
local notation "loga" => (fun W : GLN => LogM (W : Mat))

/-- Local realness and plaquette control of the canonical averages. The
input plaquettes are those of the fine averaging region. -/
def RegionalAveragesAt (G : GaugeGroup N) (h : ℕ) (ε : ℝ) : Prop :=
  ∀ (m k nl : ℕ) (μ : Fin 4), nl ≤ k → (∀ l < nl, 4 * h + 4 ≤ nn h m k l) →
    ∀ (c : Fin 4 → ℤ) (U : Config N (nn h m k 0)) (α : ℝ), IsGField G U →
    0 ≤ α → α ≤ ε →
    let base := baseOf h m k c nl
    let V := Mpow h m k (fun _ => True) loga U
    let K : ℝ := (((2 * h + 1 : ℕ) : ℝ) ^ 2)⁻¹
    (∀ ν κ x, Lat (Lz h) 0 x → Rg h nl μ 0 x → Rg h nl μ 0 (x + Pi.single ν 1) →
      Rg h nl μ 0 (x + Pi.single κ 1) → Rg h nl μ 0 (x + Pi.single ν 1 + Pi.single κ 1) →
      hs (((plaq U ν κ (img h (base 0) 0 x) : GLN) : Mat) - 1) ≤ α * K ^ nl) →
    ∀ l ≤ nl,
      (∀ ν x, Lat (Lz h) l x → Rg h nl μ l x → Rg h nl μ l (x + Lz h ^ l • Pi.single ν 1) →
        V l ν (img h (base l) l x) ∈ G.carrier) ∧
      (∀ ν κ x, Lat (Lz h) l x → Rg h nl μ l x →
        Rg h nl μ l (x + Lz h ^ l • Pi.single ν 1) →
        Rg h nl μ l (x + Lz h ^ l • Pi.single κ 1) →
        Rg h nl μ l (x + Lz h ^ l • Pi.single ν 1 + Lz h ^ l • Pi.single κ 1) →
        hs (((plaq (V l) ν κ (img h (base l) l x) : GLN) : Mat) - 1) ≤
          2 * α * K ^ (nl - l))

/-- Iterate the one-step average formed with the real gauge chart. -/
def chartLevels (G : GaugeGroup N) (h m k : ℕ) (U : Config N (nn h m k 0)) :
    ∀ l, Config N (nn h m k l)
  | 0 => U
  | l + 1 => fun ν x =>
    avgB G (chartLevels G h m k U l) (up h m k l x) ν (2 * h + 1) (offP h) (ordG h)

theorem chartLevels_real {G : GaugeGroup N} (hG : IsClosed G.mats) (h m k : ℕ)
    (U : Config N (nn h m k 0)) (hU : IsGField G U) :
    ∀ l, IsGField G (chartLevels G h m k U l) := by
  intro l
  induction l with
  | zero => exact hU
  | succ l ih =>
    intro ν x
    apply GaugeGroup.avg_mem hG
    exact ih.hol_mem _

/-- Agreement of the canonical averages with gauge-chart averages started
from a gauge field which agrees with the given configuration on the fine region. -/
def RegionalChartAgreementAt (G : GaugeGroup N) (h : ℕ) (ε : ℝ) : Prop :=
  ∀ (m k nl : ℕ) (μ : Fin 4), nl ≤ k → (∀ l < nl, 4 * h + 4 ≤ nn h m k l) →
    ∀ (c : Fin 4 → ℤ) (U U' : Config N (nn h m k 0)) (α : ℝ),
    IsGField G U' → 0 ≤ α → α ≤ ε →
    let base := baseOf h m k c nl
    let V := Mpow h m k (fun _ => True) loga U
    let W := chartLevels G h m k U'
    let K : ℝ := (((2 * h + 1 : ℕ) : ℝ) ^ 2)⁻¹
    (∀ ν x, Lat (Lz h) 0 x → Rg h nl μ 0 x → Rg h nl μ 0 (x + Pi.single ν 1) →
      U ν (img h (base 0) 0 x) = U' ν (img h (base 0) 0 x)) →
    (∀ ν κ x, Lat (Lz h) 0 x → Rg h nl μ 0 x → Rg h nl μ 0 (x + Pi.single ν 1) →
      Rg h nl μ 0 (x + Pi.single κ 1) → Rg h nl μ 0 (x + Pi.single ν 1 + Pi.single κ 1) →
      hs (((plaq U' ν κ (img h (base 0) 0 x) : GLN) : Mat) - 1) ≤ α * K ^ nl) →
    (∀ l ≤ nl, ∀ ν x, Lat (Lz h) l x → Rg h nl μ l x →
      Rg h nl μ l (x + Lz h ^ l • Pi.single ν 1) →
      V l ν (img h (base l) l x) = W l ν (img h (base l) l x)) ∧
    (∀ l ≤ nl, ∀ ν κ x, Lat (Lz h) l x → Rg h nl μ l x →
      Rg h nl μ l (x + Lz h ^ l • Pi.single ν 1) →
      Rg h nl μ l (x + Lz h ^ l • Pi.single κ 1) →
      hs (((plaq (W l) ν κ (img h (base l) l x) : GLN) : Mat) - 1) ≤ 2 * α * K ^ (nl - l))
-- Reuse the regular-averaging estimates on the chart-valued proxy and identify the local recurrence.
theorem retained_regional_chart_agreement [NeZero N] (G : GaugeGroup N)
    (hG : IsClosed G.mats) (h : ℕ) (hh : 1 ≤ h) :
    ∃ ε : ℝ, 0 < ε ∧ RegionalChartAgreementAt G h ε := by
  classical
  obtain ⟨c₂, hc₂, hPL⟩ := plaq_levels_active G hG (NeZero.pos N)
  choose ce hce heq using fun ν : Fin 4 => avgM_eq_avgB G hG h ν
  let cem := Finset.univ.inf' Finset.univ_nonempty ce
  have hcem : 0 < cem := (Finset.lt_inf'_iff _).2 fun ν _ => hce ν
  let ε := min c₂ (cem / 2)
  refine ⟨ε, lt_min hc₂ (by positivity), ?_⟩
  intro m k nl μ hnl hSize c U U' α hU hα hαε
  dsimp only
  intro hFine hBase
  let V := Mpow h m k (fun _ => True) loga U
  let W := chartLevels G h m k U'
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
      (hx : Lat (Lz h) j x) (r₀ : Rg h nl μ j x)
      (r₁ : Rg h nl μ j (x + Lz h ^ j • Pi.single ν 1))
      (r₂ : Rg h nl μ j (x + Lz h ^ j • Pi.single κ 1)) :
      hs (((plaq (W j) ν κ (img h (base j) j x) : GLN) : Mat) - 1) ≤ 2 * α * K ^ (nl - j) := by
    by_cases hνκ : ν = κ
    · subst κ
      rw [plaq_self, Units.val_one, sub_self, CoreLean.SupportCont.hs_zero]
      positivity
    have H := hPL h hh nl μ (nn h m k) hSize base W (fun i _ => chartLevels_real hG h m k U' hU i)
      (offP h) (ordG h) (by simp [Pts]) (fun p => card_ords_pos _)
      (offP_inM h) (ordG_perm h) α hα (hαε.trans (min_le_left _ _)) hBase j hj
      (fun i hi d y hy _ _ => hChartRel i (hi.trans_le hj) d y hy) ν κ hνκ x hx r₀ r₁ r₂
    simpa only [K, mul_assoc] using H
  have hAgree : ∀ j ≤ nl, ∀ ν x, Lat (Lz h) j x → Rg h nl μ j x →
      Rg h nl μ j (x + Lz h ^ j • Pi.single ν 1) →
      V j ν (img h (base j) j x) = W j ν (img h (base j) j x) := by
    intro j
    induction j with
    | zero =>
      intro hj ν x hx r₀ r₁
      exact hFine ν x hx r₀ (by simpa only [pow_zero, one_smul] using r₁)
    | succ j ih =>
      intro hj ν x hx r₀ r₁
      have hj' : j < nl := hj
      have hDim := hSize j hj'
      have hEq : avgM (V j) (img h (base j) j x) ν h =
          avgM (W j) (img h (base j) j x) ν h := by
        apply avgM_local (by omega : 4 * h + 2 ≤ nn h m k j)
        intro κ z hz hz'
        obtain ⟨x', hx', s₀, s₁, rfl⟩ := box_site hDim (base j) hx r₀ r₁
          (show BoxBond (img h (base j) j x) h ν κ z from ⟨hz, hz'⟩)
        exact ih (Nat.le_of_lt hj') κ x' hx' s₀ s₁
      have hαj : 2 * α * K ^ (nl - j) ≤ ce ν :=
        (mul_le_of_le_one_right (by positivity) (pow_le_one₀ hK₀ hK₁)).trans
          (h2α.trans (Finset.inf'_le _ (Finset.mem_univ ν)))
      have hCanon : avgM (W j) (img h (base j) j x) ν h =
          avgB G (W j) (img h (base j) j x) ν (2 * h + 1) (offP h) (ordG h) := by
        apply heq ν (W j) (chartLevels_real hG h m k U' hU j) hDim
          (img h (base j) j x) (2 * α * K ^ (nl - j)) (by positivity) hαj
        intro d e z hz
        obtain ⟨x', hx', s₀, s₁, s₂, rfl⟩ := box_plaq hDim (base j) hx r₀ r₁ hz
        exact hChartPlaq j (Nat.le_of_lt hj') d e x' hx' s₀ s₁ s₂
      exact (mpow_level h m k U c nl j hj' (hj'.trans_le hnl) ν x hx).trans
        (hEq.trans (hCanon.trans (hChartRel j hj' ν x hx).symm))
  exact ⟨hAgree, hChartPlaq⟩

theorem retained_regional_regular_averages [NeZero N] (G : GaugeGroup N)
    (hG : IsClosed G.mats) (h : ℕ) (hh : 1 ≤ h) :
    ∃ ε : ℝ, 0 < ε ∧ RegionalAveragesAt G h ε := by
  obtain ⟨ε, hε, H⟩ := retained_regional_chart_agreement G hG h hh
  refine ⟨ε, hε, ?_⟩
  intro m k nl μ hnl hSize c U α hU hα hαε
  dsimp only
  intro hBase l hl
  let V := Mpow h m k (fun _ => True) loga U
  let W := chartLevels G h m k U
  let base := baseOf h m k c nl
  let K : ℝ := (((2 * h + 1 : ℕ) : ℝ) ^ 2)⁻¹
  obtain ⟨hAgree, hChartPlaq⟩ := H m k nl μ hnl hSize c U U α hU hα hαε
    (fun _ _ _ _ _ => rfl) hBase
  change (∀ j ≤ nl, ∀ ν x, Lat (Lz h) j x → Rg h nl μ j x →
    Rg h nl μ j (x + Lz h ^ j • Pi.single ν 1) →
    V j ν (img h (base j) j x) = W j ν (img h (base j) j x)) at hAgree
  constructor
  · intro ν x hx r₀ r₁
    change V l ν (img h (base l) l x) ∈ G.carrier
    rw [hAgree l hl ν x hx r₀ r₁]
    exact chartLevels_real hG h m k U hU l ν _
  · intro ν κ x hx r₀ r₁ r₂ r₃
    change hs (((plaq (V l) ν κ (img h (base l) l x) : GLN) : Mat) - 1) ≤ 2 * α * K ^ (nl - l)
    let ev (d : Fin 4) : Fin 4 → ℤ := Lz h ^ l • Pi.single d 1
    have hShift (d : Fin 4) : img h (base l) l (x + ev d) = img h (base l) l x + unit _ d := by
      exact (img_unit (base l) hx d).symm
    have hLat (d : Fin 4) : Lat (Lz h) l (x + ev d) := lat_add_smul hx _
    have r₄ : Rg h nl μ l (x + ev κ + ev ν) := by
      rw [add_right_comm]; exact r₃
    have hP : plaq (V l) ν κ (img h (base l) l x) =
        plaq (W l) ν κ (img h (base l) l x) := by
      rw [plaq_eq, plaq_eq, ← hShift ν, ← hShift κ,
        hAgree l hl ν x hx r₀ r₁, hAgree l hl κ (x + ev ν) (hLat ν) r₁ r₃,
        hAgree l hl ν (x + ev κ) (hLat κ) r₂ r₄, hAgree l hl κ x hx r₀ r₂]
    rw [hP]
    exact hChartPlaq l hl ν κ x hx r₀ r₁ r₂

end CoreLean.RetainedRegionalRegularAverages
