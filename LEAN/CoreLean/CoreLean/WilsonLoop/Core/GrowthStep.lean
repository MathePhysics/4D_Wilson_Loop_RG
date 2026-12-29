module

public import CoreLean.WilsonLoop.Core.GrowthFields
public import CoreLean.WilsonLoop.Core.StepGaugeFixingPoints
public import CoreLean.WilsonLoop.Core.SupportComparisonCritical

/-!
# The coercive bound of the step from the cut sequence

Core (`BALABAN_CORE.tex`), the proof of `lem:stage-coercive`, steps (3)(b) and (4)–(6), for the three fields of `DomainSeq.IsGrowthTriple`.

* `SupportNumbers.exists_growth_step`: `A_W(U) − A_W(U₀) + 𝐆(Ω'_{j+1}, M^j(U)) ≥ c ‖M^j(U)(b) − M^j(U₀)(b)‖²` at the bonds `b` which meet `Ω'_{j+1}`.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Cubes CubeGrid GaugeGroup LatticeKappa LatticePaths RelativeAverage

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-- The operator norm of a form is at most the sum of the squares of its values. -/
theorem norm_lieForm_sq_le_sum {n : ℕ} [NeZero n] {hG : G.LieInput} {T : Finset (Fin 4 × Site n)} (B : T → LieSpace hG) : ‖lieForm hG T B‖ ^ 2 ≤ N * ∑ b, ‖B b‖ ^ 2 := by
  have h : ‖lieForm hG T B‖ ≤ Real.sqrt (N * ∑ b, ‖B b‖ ^ 2) := by
    refine (norm_lieForm_le_iff (Real.sqrt_nonneg _)).2 fun b ↦ (LieSpace.norm_val_le _).trans ?_
    rw [← Real.sqrt_sq (norm_nonneg (B b)), ← Real.sqrt_mul (Nat.cast_nonneg _)]
    exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (single_le_sum (f := fun b ↦ ‖B b‖ ^ 2) (fun _ _ ↦ sq_nonneg _) (mem_univ b)) (Nat.cast_nonneg _))
  calc ‖lieForm hG T B‖ ^ 2 ≤ Real.sqrt (N * ∑ b, ‖B b‖ ^ 2) ^ 2 := by gcongr
    _ = _ := Real.sq_sqrt (mul_nonneg (Nat.cast_nonneg _) (sum_nonneg fun _ _ ↦ sq_nonneg _))

/-- **The coercive bound of the step from the cut sequence** (Core, the proof of `lem:stage-coercive`, steps (3)(b) and (4)–(6)). -/
theorem SupportNumbers.exists_growth_step [ConnectedSpace G.carrier] {r : ℝ} (hr : G.IsLogRadius r) (hG : G.LieInput) {L : ℕ} (hL : 28 ≤ L) (hLo : Odd L) :
    ∃ (mMin : ℕ) (c₁ : ℝ), 0 < c₁ ∧ ∀ s : SupportNumbers hG L, mMin ≤ s.m₁ → ∀ {K : MinimiserConstants G r L}, s.thresholds.Holds K → ∃ t ϱ : ℝ, 0 < t ∧
      ∀ {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R] {D D' : DomainSeq S e he R} {j : ℕ} {hj : j + 1 ≤ S.k} {Z : Finset (Site S.size)} {α η' : ℝ} {U U' U₀ : SupportField G Z},
      D.IsGrowthTriple hr hG D' hj Z α η' U U' U₀ → S.L = L → α ≤ t → η' ≤ t → ϱ ≤ ((R * S.L ^ e : ℕ) : ℝ) → s.IsCollared ((D'.truncate (j + 1)).truncate j) Z →
      MinimalOrbit hr (D'.truncate (j + 1)) Z hG K.a₀v K.a₁v K.B₃ → MinimalOrbit hr ((D'.truncate (j + 1)).truncate j) Z hG K.a₀v K.a₁v K.B₃ →
      ∀ {V₀ : Data G S}, IsRegularData hr (D'.truncate (j + 1)) Z V₀ t → IsMinimal hr (D'.truncate (j + 1)) Z hG K.a₀v V₀ U₀ →
        IsRegularData hr ((D'.truncate (j + 1)).truncate j) Z V₀ t → IsMinimal hr ((D'.truncate (j + 1)).truncate j) Z hG K.a₀v V₀ U →
        (∀ b ∈ ((D'.truncate (j + 1)).truncate j).layerBonds j (by omega), V₀ j b.1 b.2 = supportAverage S hr j (by omega) U b.1 b.2) →
      ∀ b ∈ S.bondsMeeting j (by omega) (D'.Ω (j + 1)),
        c₁ * ‖(((supportAverage S hr j (by omega) U b.1 b.2 : G.carrier) : GLN) : Mat) - ((supportAverage S hr j (by omega) U₀ b.1 b.2 : G.carrier) : GLN)‖ ^ 2 ≤
          U.action - U₀.action + (TransportRule.mean S hr hG).gaugeFixingFunction j hj ((S.cells (j + 1) hj).pointsIn (D'.Ω (j + 1))) (supportAverage S hr j (by omega) U) := by
  obtain ⟨mMin, γ, hγ, H⟩ := SupportNumbers.exists_step_coercive hr hG hL hLo
  obtain ⟨C, hC, Hc⟩ := exists_stepMovedLayer_eq hr hG hLo
  obtain ⟨c₂, hc₂, Hb⟩ := DomainSeq.IsGrowthTriple.exists_norm_mul_inv_sub_one_le hr hG L
  obtain ⟨c₃, hc₃, Hu⟩ := DomainSeq.IsGrowthTriple.exists_unit_bounds hr hG L
  obtain ⟨β, hβ, Hs⟩ := DomainSeq.exists_isCoordinateSetting_fieldAverage (G := G) r L
  have hN : (0 : ℝ) < N := by exact_mod_cast NeZero.pos N
  refine ⟨mMin, γ / (C ^ 2 * N), by positivity, fun s hs {K} hK ↦ ?_⟩
  obtain ⟨ε₀, t₀, ϱ, hε₀, ht₀, H⟩ := H s hs hK
  obtain ⟨t₁, ht₁, Hc⟩ := Hc t₀ ht₀
  have hLp : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  refine ⟨min (min ε₀ (min c₂ c₃)) (min β (t₁ / (4 + 2800 * Real.sqrt N * L ^ 2))), ϱ, by positivity, fun {S e he R _ D D' j hj Z α η' U U' U₀} h hSL hα hη hϱ hcol hO hO' {V₀} hV₀ hU₀ hV₀' hU hVU b hb ↦ ?_⟩
  have hα₀ := h.α_nonneg
  obtain ⟨T, hT⟩ : ∃ T, T = D'.truncate (j + 1) := ⟨_, rfl⟩
  have hTΩ : T.Ω (j + 1) = D'.Ω (j + 1) := by rw [hT, DomainSeq.truncate_Ω_of_le le_rfl]
  have hTΩ' : T.Ω j = D'.Ω j := by rw [hT, DomainSeq.truncate_Ω_of_le (by omega)]
  have hTΩ₂ : T.Ω (j + 2) = ∅ := by rw [hT, DomainSeq.truncate_Ω_of_lt (by omega)]
  have hcZ : ∀ c ∈ S.bondsMeeting (j + 1) hj (T.Ω (j + 1)), S.bondCells hj c ⊆ Z := fun c hc ↦
    (T.bondCells_subset_Ω_pred_of_mem_bondsMeeting h.two_mul_L_le hj hc).trans (by rw [Nat.add_sub_cancel, hTΩ']; exact h.Ω_subset)
  have hα₂ : α ≤ c₂ := (hα.trans (min_le_left _ _)).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hnear : ∀ b ∈ S.bondsMeeting j (by omega) (D'.Ω (j + 1)),
      ‖(((supportAverage S hr j (by omega) U b.1 b.2 * (supportAverage S hr j (by omega) U₀ b.1 b.2)⁻¹ : G.carrier) : GLN) : Mat) - 1‖ ≤ 4 * η' + 2800 * Real.sqrt N * L ^ 2 * α := (Hb h hSL hα₂).1
  obtain ⟨hmd, hunit⟩ := Hu h hSL ((hα.trans (min_le_left _ _)).trans ((min_le_right _ _).trans (min_le_right _ _)))
  obtain ⟨Vu, hVu⟩ : ∃ Vu : GField G (S.L * S.cellNum (j + 1)), Vu = (supportAverage S hr j (by omega) U₀).cast (S.L_mul_cellNum_succ (by omega)).symm := ⟨_, rfl⟩
  have hunit := hunit hVu
  have hbound : 4 * η' + 2800 * Real.sqrt N * L ^ 2 * α ≤ t₁ := by
    have h1 := (le_div_iff₀ (by positivity)).1 ((hα.trans (min_le_right _ _)).trans (min_le_right _ _))
    have h2 := (le_div_iff₀ (by positivity)).1 ((hη.trans (min_le_right _ _)).trans (min_le_right _ _))
    have h3 : max η' α * (4 + 2800 * Real.sqrt N * L ^ 2) ≤ t₁ := by rcases max_choice η' α with h | h <;> rw [h] <;> assumption
    have h4 : 2800 * Real.sqrt N * L ^ 2 * α ≤ 2800 * Real.sqrt N * L ^ 2 * max η' α := mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity)
    linarith [le_max_left η' α]
  rw [← hT] at hO hO' hV₀ hU₀ hV₀' hU hVU hunit hcol
  -- the coordinates of `M^j(U)` about `M^j(U₀)`
  have hext : U₀.extend (Data.averages hr (U₀.extend 1)).background = U₀.extend 1 := by
    rw [Data.background_averages]
    funext μ x
    by_cases hx : (μ, x) ∈ bondsIn Z
    · rw [SupportField.extend_of_mem _ _ hx, SupportField.extend_of_mem _ _ hx]
    · rw [SupportField.extend_of_notMem _ _ hx]
  have hset : IsCoordinateSetting G r (T.stepCoordinateSets j hj) Vu.toConfig Vu.toConfig := by
    have := Hs hr hSL T h.two_mul_L_le hj hcZ hG (V := Data.averages hr (U₀.extend 1)) (U := U₀) hα₀ ((hα.trans (min_le_right _ _)).trans (min_le_left _ _)) (by rw [hT]; exact h.mem₀)
      (fun i hi b _ _ _ ↦ by rw [hext, Data.averages_apply_of_le hr _ hi])
    rw [hext, Data.averages_apply_of_le hr _ (by omega : j ≤ S.k)] at this
    rw [hVu]; exact this
  have hlay : ∀ b : Fin 4 × Site (S.cellNum j), ((S.cells j (by omega)).centre b.2 ∈ D'.Ω j ∨ (S.cells j (by omega)).centre (b.2 + unit _ b.1) ∈ D'.Ω j) → b ∉ S.bondsMeeting j (by omega) (D'.Ω (j + 1)) →
      supportAverage S hr j (by omega) U b.1 b.2 = supportAverage S hr j (by omega) U₀ b.1 b.2 := fun b hb hb' ↦ by
    rw [Scales.mem_bondsMeeting, not_or] at hb'
    exact h.eq_layer₀ b (D'.mem_layerBonds.2 ⟨hb, hb'⟩)
  have hnear' : ∀ b ∈ S.bondsMeeting j (by omega) (T.Ω (j + 1)), ‖(((supportAverage S hr j (by omega) U b.1 b.2 * (supportAverage S hr j (by omega) U₀ b.1 b.2)⁻¹ : G.carrier) : GLN) : Mat) - 1‖ ≤ t₁ := by
    intro b hb
    rw [hTΩ] at hb
    exact (hnear b hb).trans hbound
  obtain ⟨B, hB, hBp, hBeq, hBC⟩ := Hc T hj hSL (V₀ := supportAverage S hr j (by omega) U₀) (V₁ := supportAverage S hr j (by omega) U) hVu hset (by rw [hTΩ]; exact h.eq_average₀) (fun c hc b hbc hb' ↦ by
      refine hlay b (Or.inl ?_) (by rwa [hTΩ] at hb')
      have := T.bondCells_subset_Ω_pred_of_mem_bondsMeeting h.two_mul_L_le hj hc (Scales.mem_bondsWithin.1 hbc).1
      rwa [Nat.add_sub_cancel, hTΩ'] at this) hnear'
  rw [hTΩ] at hBeq hBC
  -- the lower bound of the step
  have key := H (D := T) (W := Z) hj h.one_le hcol hϱ hTΩ₂ hO hO' (V := V₀) (F := U₀) (Vu := Vu) (hV₀.mono ((min_le_left _ _).trans (min_le_left _ _))) hU₀ hVu hset
    (fun y hy ↦ (hunit y hy).1) (fun y hy ↦ (hunit y hy).2) (B := B) hB (V' := V₀) (U' := U) (hV₀'.mono ((min_le_left _ _).trans (min_le_left _ _))) hU (fun _ _ _ _ _ _ _ ↦ rfl) fun b hb ↦ by
      rw [hVU b hb]
      by_cases hb' : b ∈ S.bondsMeeting j (by omega) (D'.Ω (j + 1))
      · exact hBeq b hb'
      · rw [stepMovedLayer_apply_of_notMem hVu B (by rwa [hTΩ])]
        have := ((T.truncate j).mem_layerBonds.1 hb).1
        rw [DomainSeq.truncate_Ω_of_le le_rfl, hTΩ'] at this
        exact hlay b this hb'
  -- the gauge fixing
  have hP : T.layer (j + 1) hj = (S.cells (j + 1) hj).pointsIn (D'.Ω (j + 1)) := by rw [T.layer_eq_pointsIn_of_eq_empty hTΩ₂, hTΩ]
  have hblock : ∀ z ∈ S.offCentrePoints j hj ((S.cells (j + 1) hj).pointsIn (D'.Ω (j + 1))), S.EqOnBlock hj z (stepMovedLayer T hj r Vu B) (supportAverage S hr j (by omega) U) := fun z hz ↦
    Scales.eqOnBlock_of_forall_mem_bondsMeeting (D'.isUnion_cells hj) (CubeGrid.mem_pointsIn.1 (Scales.mem_offCentrePoints.1 hz).1) fun b hb ↦ (hBeq b hb).symm
  have hg : (unitGaugeFixing S.L Vu.toConfig (T.layer (j + 1) hj) (linearisedForm hG r S.L (T.stepCoordinateSets j hj) Vu.toConfig B)).re =
      (TransportRule.mean S hr hG).gaugeFixingFunction j hj ((S.cells (j + 1) hj).pointsIn (D'.Ω (j + 1))) (supportAverage S hr j (by omega) U) := by
    rw [hP] at hunit ⊢
    refine (unitGaugeFixing_re_eq_gaugeFixingFunction hr hG hj (toConfig_stepMovedLayer hr T hj S.odd_L hset hBp) _ (fun y hy ↦ (hunit y hy).2) fun z hz ↦ ?_).trans
      (TransportRule.gaugeFixingFunction_congr _ _ fun z hz ↦ TransportRule.transport_congr _ j hj _ _ z (hblock z hz))
    refine (Scales.meanDomain_congr hj ((Scales.eqOnBlock_toConfig_iff hj).2 (hblock z hz))).2 (hmd z ?_)
    exact (D'.centre_mem_iff_centre_parent hj z).2 (CubeGrid.mem_pointsIn.1 (Scales.mem_offCentrePoints.1 hz).1)
  rw [hg] at key
  refine le_trans ?_ key
  have h1 := hBC b hb
  have h2 := norm_lieForm_sq_le_sum B
  calc γ / (C ^ 2 * N) * ‖(((supportAverage S hr j (by omega) U b.1 b.2 : G.carrier) : GLN) : Mat) - ((supportAverage S hr j (by omega) U₀ b.1 b.2 : G.carrier) : GLN)‖ ^ 2
      ≤ γ / (C ^ 2 * N) * (C * ‖lieForm hG _ B‖) ^ 2 := by gcongr
    _ = γ / N * ‖lieForm hG _ B‖ ^ 2 := by field_simp
    _ ≤ γ / N * (N * ∑ b, ‖B b‖ ^ 2) := by gcongr
    _ = γ * ∑ b, ‖B b‖ ^ 2 := by field_simp

end CoreLean.WilsonLoop

end
