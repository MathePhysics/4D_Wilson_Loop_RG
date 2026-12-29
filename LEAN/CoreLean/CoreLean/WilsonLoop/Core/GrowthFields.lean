module

public import CoreLean.WilsonLoop.Core.DeviationBlockBounds
public import CoreLean.WilsonLoop.Core.GrowthComparison
public import CoreLean.WilsonLoop.Core.GrowthCoordinates

/-!
# The averages of the minimisers of a sequence, of the sequence grown from it, and of the cut sequence

Core (`BALABAN_CORE.tex`), the proof of `lem:stage-coercive`, step (3)(b).
Let `D'` grow from `D` at the index `j + 1`.
The proof compares the averages of the order `j` of three fields on `W`: the minimiser `U` of `D`, the minimiser `U'` of `D'`, and the minimiser `U₀` of `D'` cut off above `j + 1`.

* `DomainSeq.IsGrowthTriple`: what the proof uses of the three fields.
* `DomainSeq.IsGrowthTriple.exists_norm_mul_inv_sub_one_le`: near the domain `Ω'_{j+1}` the averages are close to each other.
* `DomainSeq.IsGrowthTriple.exists_unit_bounds`: the field `M^j(U₀)`, read on the unit lattice, has trivial transports and is near `id` in the blocks of `Ω'_{j+1}`.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Cubes CubeGrid GaugeGroup LatticeKappa LatticePaths RelativeAverage AxialReference

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-- The point of `T^{(j)}` of a point of the unit lattice in the block of `y` lies in the block of `y`. -/
theorem Scales.parent_cast_eq_of_bm {S : Scales} {j : ℕ} (hj : j + 1 ≤ S.k) {y : Site (S.cellNum (j + 1))} {w : Site (S.L * S.cellNum (j + 1))} (hw : Bm (scaleSite S.L y) (S.L / 2) w) :
    parent (S.cells j (by omega)) (S.cells (j + 1) hj) (w.cast (S.L_mul_cellNum_succ (by omega))) = y := by
  refine (CubeGrid.cubeOf_centre_eq_parent (S.cells_side_dvd_cells (m := j) (n := j + 1) (by omega) hj j.le_succ) _).symm.trans ?_
  have hc : (w.cast (S.L_mul_cellNum_succ (by omega)) : Site (S.cellNum j)) = fun σ ↦ ((w σ).val : ZMod (S.cellNum j)) := Site.cast_eq_natCast_val _ w
  refine ((congrArg (fun z ↦ (S.cells (j + 1) hj).cubeOf ((S.cells j (by omega)).centre z)) hc).trans (S.cubeOf_centre_natCast_val hj w)).trans (funext fun σ ↦ ?_)
  have key : ∀ (L : ℕ) (_ : Odd L) [NeZero (L * S.cellNum (j + 1))] (w : Site (L * S.cellNum (j + 1))), Bm (scaleSite L y) (L / 2) w → blockIdx L (S.cellNum (j + 1)) (w σ) = y σ := by
    rintro L ⟨h, rfl⟩ _ w hw
    rw [show (2 * h + 1) / 2 = h by omega] at hw
    exact blockIdx_of_bm hw σ
  exact key S.L S.odd_L w hw

/-- The average of the order `j` of a field on `W`, continued by `1`. -/
abbrev supportAverage (S : Scales) (hr : G.IsLogRadius r) (j : ℕ) (hj : j ≤ S.k) {Z : Finset (Site S.size)} (X : SupportField G Z) : GField G (S.cellNum j) :=
  fieldAverage S hr j hj (X.extend 1)

/-- **The averages of the minimisers of a sequence `D`, of the sequence `D'` grown from it at the index `j + 1`, and of `D'` cut off above `j + 1`** (Core, the proof of `lem:stage-coercive`, steps (1)–(3)): `U`, `U'`, `U₀` are regular with the constant `α`, have the same averages on the layers `j` and `j + 1`,
and have trivial transports in the domains of the index `j + 1` of their sequences; those of `U` in the new part of the domain are within `η'` of `id`. -/
structure DomainSeq.IsGrowthTriple (hr : G.IsLogRadius r) (hG : G.LieInput) {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} (D D' : DomainSeq S e he R) {j : ℕ} (hj : j + 1 ≤ S.k)
    (Z : Finset (Site S.size)) (α η' : ℝ) (U U' U₀ : SupportField G Z) : Prop where
  one_le : 1 ≤ j
  growth : D.IsGrowthAt D' j
  two_mul_L_le : 2 * S.L ≤ R * S.L ^ e
  Ω_one_subset : D'.Ω 1 ⊆ Z
  α_nonneg : 0 ≤ α
  η_nonneg : 0 ≤ η'
  mem : U ∈ regularFields D' Z hG α
  mem' : U' ∈ regularFields D' Z hG α
  mem₀ : U₀ ∈ regularFields (D'.truncate (j + 1)) Z hG α
  eq_layer' : ∀ b ∈ D'.layerBonds j (by omega), supportAverage S hr j (by omega) U b.1 b.2 = supportAverage S hr j (by omega) U' b.1 b.2
  eq_layer₀ : ∀ b ∈ D'.layerBonds j (by omega), supportAverage S hr j (by omega) U b.1 b.2 = supportAverage S hr j (by omega) U₀ b.1 b.2
  eq_average' : ∀ c ∈ D'.layerBonds (j + 1) hj, stepAverage S hr j hj (supportAverage S hr j (by omega) U) c.1 c.2 = stepAverage S hr j hj (supportAverage S hr j (by omega) U') c.1 c.2
  eq_average₀ : ∀ c ∈ S.bondsMeeting (j + 1) hj (D'.Ω (j + 1)), stepAverage S hr j hj (supportAverage S hr j (by omega) U) c.1 c.2 = stepAverage S hr j hj (supportAverage S hr j (by omega) U₀) c.1 c.2
  transport : ∀ z : Site (S.cellNum j), (S.cells j (by omega)).centre z ∈ D.Ω (j + 1) → (TransportRule.mean S hr hG).transport j hj (supportAverage S hr j (by omega) U) z = 1
  transport' : ∀ z : Site (S.cellNum j), (S.cells j (by omega)).centre z ∈ D'.Ω (j + 1) → (TransportRule.mean S hr hG).transport j hj (supportAverage S hr j (by omega) U') z = 1
  transport₀ : ∀ z : Site (S.cellNum j), (S.cells j (by omega)).centre z ∈ D'.Ω (j + 1) → (TransportRule.mean S hr hG).transport j hj (supportAverage S hr j (by omega) U₀) z = 1
  transport_near : ∀ z : Site (S.cellNum j), (S.cells j (by omega)).centre z ∈ D'.Ω (j + 1) \ D.Ω (j + 1) →
    ‖((((TransportRule.mean S hr hG).transport j hj (supportAverage S hr j (by omega) U) z : G.carrier) : GLN) : Mat) - 1‖ ≤ η'

namespace DomainSeq

section

variable {hr : G.IsLogRadius r} {hG : G.LieInput} {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ}

/-- The centre of a point of `T^{(j)}` lies in a union of cells of `T^{(j+1)}` if and only if the centre of its block does. -/
theorem centre_mem_iff_centre_parent (D : DomainSeq S e he R) {j : ℕ} (hj : j + 1 ≤ S.k) (z : Site (S.cellNum j)) :
    (S.cells j (by omega)).centre z ∈ D.Ω (j + 1) ↔ (S.cells (j + 1) hj).centre (parent (S.cells j (by omega)) (S.cells (j + 1) hj) z) ∈ D.Ω (j + 1) :=
  (D.isUnion_cells hj).centre_mem_iff_centre_parent_mem (S.cells_side_dvd_cells (by omega) hj j.le_succ) z

namespace IsGrowthTriple

variable {D D' : DomainSeq S e he R} {j : ℕ} {hj : j + 1 ≤ S.k} {Z : Finset (Site S.size)} {α η' : ℝ} {U U' U₀ : SupportField G Z}

theorem Ω_subset (h : D.IsGrowthTriple hr hG D' hj Z α η' U U' U₀) : D'.Ω j ⊆ Z := (D'.Ω_anti h.one_le).trans h.Ω_one_subset

/-- The plaquettes of the three fields in `Ω_j`. -/
theorem hasSmallPlaquettes (h : D.IsGrowthTriple hr hG D' hj Z α η' U U' U₀) {X : SupportField G Z} (hX : X = U ∨ X = U' ∨ X = U₀) : D'.HasSmallPlaquettes j (X.extend 1) α := by
  intro x ν ρ hx
  have hx' := subset_inter (hx.trans h.Ω_subset) hx
  rcases hX with rfl | rfl | rfl
  · exact plaqDev_extend_le_of_mem_regularFields D' hG h.α_nonneg h.mem 1 (by omega) hx'
  · exact plaqDev_extend_le_of_mem_regularFields D' hG h.α_nonneg h.mem' 1 (by omega) hx'
  · exact plaqDev_extend_le_of_mem_regularFields _ hG h.α_nonneg h.mem₀ 1 (by omega) (by rwa [truncate_Ω_of_le (by omega)])

/-- **The averages in the blocks of a bond of `𝖼(Ω'_{j+1})`** (Core, the proof of `lem:stage-coercive`, step (3)(b)): the transports of the two fields in a block are near `id`, or the two fields are equal there. -/
theorem near_or_eqOnBlock (h : D.IsGrowthTriple hr hG D' hj Z α η' U U' U₀) {X : SupportField G Z} (hX : X = U' ∨ X = U₀) {c : Fin 4 × Site (S.cellNum (j + 1))} (hc : c ∈ S.bondsMeeting (j + 1) hj (D'.Ω (j + 1)))
    {z : Site (S.cellNum j)} (hz : z ∈ S.bondPts hj c) :
    (‖((((TransportRule.mean S hr hG).transport j hj (supportAverage S hr j (by omega) U) z : G.carrier) : GLN) : Mat) - 1‖ ≤ η' ∧
      ‖((((TransportRule.mean S hr hG).transport j hj (supportAverage S hr j (by omega) X) z : G.carrier) : GLN) : Mat) - 1‖ ≤ η') ∨
      S.EqOnBlock hj z (supportAverage S hr j (by omega) U) (supportAverage S hr j (by omega) X) := by
  have hη := h.η_nonneg
  by_cases hzΩ : (S.cells j (by omega)).centre z ∈ D'.Ω (j + 1)
  · refine Or.inl ⟨?_, ?_⟩
    · by_cases hzD : (S.cells j (by omega)).centre z ∈ D.Ω (j + 1)
      · rw [h.transport z hzD]; simpa using hη
      · exact h.transport_near z (mem_sdiff.2 ⟨hzΩ, hzD⟩)
    · rcases hX with rfl | rfl
      · rw [h.transport' z hzΩ]; simpa using hη
      · rw [h.transport₀ z hzΩ]; simpa using hη
  · right
    intro b hb
    have hdvd := S.cells_side_dvd_cells (m := j) (n := j + 1) (by omega) hj j.le_succ
    obtain ⟨h₁, h₂⟩ := mem_bondsIn.1 hb
    replace h₁ := mem_children.1 h₁
    replace h₂ := mem_children.1 h₂
    have hcell : S.bondCells hj c ⊆ D'.Ω j := D'.bondCells_subset_Ω_pred_of_mem_bondsMeeting h.two_mul_L_le hj hc
    have hin : ∀ w : Site (S.cellNum j), parent (S.cells j (by omega)) (S.cells (j + 1) hj) w = parent (S.cells j (by omega)) (S.cells (j + 1) hj) z →
        (S.cells j (by omega)).centre w ∈ D'.Ω j ∧ (S.cells j (by omega)).centre w ∉ D'.Ω (j + 1) := fun w hw ↦ by
      refine ⟨hcell (CubeGrid.mem_pointsIn.1 (Scales.mem_bondPts.2 ?_)), fun hw' ↦ hzΩ ?_⟩
      · rw [hw]; exact Scales.mem_bondPts.1 hz
      · rw [D'.centre_mem_iff_centre_parent hj] at hw' ⊢
        rwa [hw] at hw'
    have hbl : b ∈ D'.layerBonds j (by omega) := D'.mem_layerBonds.2 ⟨Or.inl (hin _ h₁).1, (hin _ h₁).2, (hin _ h₂).2⟩
    rcases hX with rfl | rfl
    · exact h.eq_layer' b hbl
    · exact h.eq_layer₀ b hbl

end IsGrowthTriple

end

namespace IsGrowthTriple

variable (hr : G.IsLogRadius r) (hG : G.LieInput)

/-- **The averages of the fields are close to each other near `Ω'_{j+1}`** (Core, the proof of `lem:stage-coercive`, step (3)(b)). -/
theorem exists_norm_mul_inv_sub_one_le (L : ℕ) :
    ∃ c > (0 : ℝ), ∀ {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} {D D' : DomainSeq S e he R} {j : ℕ} {hj : j + 1 ≤ S.k} {Z : Finset (Site S.size)} {α η' : ℝ} {U U' U₀ : SupportField G Z},
      D.IsGrowthTriple hr hG D' hj Z α η' U U' U₀ → S.L = L → α ≤ c →
      (∀ b ∈ S.bondsMeeting j (by omega) (D'.Ω (j + 1)),
        ‖(((supportAverage S hr j (by omega) U b.1 b.2 * (supportAverage S hr j (by omega) U₀ b.1 b.2)⁻¹ : G.carrier) : GLN) : Mat) - 1‖ ≤ 4 * η' + 2800 * Real.sqrt N * L ^ 2 * α) ∧
      ∀ b ∈ D.layerBonds j (by omega), b ∈ S.bondsMeeting j (by omega) (D'.Ω (j + 1)) →
        ‖(((supportAverage S hr j (by omega) U b.1 b.2 * (supportAverage S hr j (by omega) U' b.1 b.2)⁻¹ : G.carrier) : GLN) : Mat) - 1‖ ≤ 4 * η' + 2800 * Real.sqrt N * L ^ 2 * α := by
  obtain ⟨η₀, hη₀, H⟩ := exists_norm_mul_inv_sub_one_le_of_near_or_eq (N := N) hr hG
  have hN : 0 < Real.sqrt N := Real.sqrt_pos.2 (by exact_mod_cast NeZero.pos N)
  rcases Nat.eq_zero_or_pos L with rfl | hL
  · exact ⟨1, one_pos, fun {S} {_} {_} {_} {_} {_} {_} {_} {_} {_} {_} {_} {_} {_} _ hSL ↦ absurd hSL S.L_pos.ne'⟩
  refine ⟨min (regAvgSmallConst G r L) (η₀ / (2400 * Real.sqrt N * (L : ℝ) ^ 2 + 1)), lt_min (regAvgSmallConst_pos G hr.pos hL) (by positivity), fun {S e he R D D' j hj Z α η' U U' U₀} h hSL hα ↦ ?_⟩
  subst hSL
  have hαc := hα.trans (min_le_left _ _)
  have hα₀ := h.α_nonneg
  have hη : 1200 * (S.L : ℝ) ^ 2 * (Real.sqrt N * (2 * α)) ≤ η₀ := by
    have := (le_div_iff₀ (by positivity)).1 (hα.trans (min_le_right _ _))
    linarith
  have key : ∀ {X : SupportField G Z}, X = U' ∨ X = U₀ → ∀ b : Fin 4 × Site (S.cellNum j), ∀ c ∈ S.bondsMeeting (j + 1) hj (D'.Ω (j + 1)), b.2 ∈ S.bondPts hj c → b.2 + unit _ b.1 ∈ S.bondPts hj c →
      stepAverage S hr j hj (supportAverage S hr j (by omega) U) c.1 c.2 = stepAverage S hr j hj (supportAverage S hr j (by omega) X) c.1 c.2 →
      ‖(((supportAverage S hr j (by omega) U b.1 b.2 * (supportAverage S hr j (by omega) X b.1 b.2)⁻¹ : G.carrier) : GLN) : Mat) - 1‖ ≤ 4 * η' + 2800 * Real.sqrt N * S.L ^ 2 * α := by
    intro X hX b c hc h₁ h₂ havg
    refine (H S j hj c _ _ _ η' hη h.η_nonneg havg (D'.norm_plaq_fieldAverage_sub_one_le h.two_mul_L_le hj hα₀ hαc (h.hasSmallPlaquettes (Or.inl rfl)) hc)
      (D'.norm_plaq_fieldAverage_sub_one_le h.two_mul_L_le hj hα₀ hαc (h.hasSmallPlaquettes (Or.inr hX)) hc) (fun z hz ↦ h.near_or_eqOnBlock hX hc hz) b.1 b.2 h₁ h₂).trans_eq (by ring)
  refine ⟨fun b hb ↦ ?_, fun b hbD hb ↦ ?_⟩
  · have hc := Scales.mem_bondsMeeting_succ_parent (hn := hj) (D'.isUnion_cells hj) hb
    obtain ⟨h₁, h₂⟩ := Scales.mem_bondPts_parent hj b
    exact key (Or.inr rfl) b _ hc h₁ h₂ (h.eq_average₀ _ hc)
  · have hc := Scales.mem_bondsMeeting_succ_parent (hn := hj) (D'.isUnion_cells hj) hb
    obtain ⟨h₁, h₂⟩ := Scales.mem_bondPts_parent hj b
    refine key (Or.inl rfl) b _ hc h₁ h₂ (h.eq_average' _ ?_)
    rw [D'.layerBonds_eq_sdiff]
    refine mem_sdiff.2 ⟨hc, fun hc' ↦ ?_⟩
    -- a coarse bond which meets `Ω_{j+2}` has its blocks in `Ω_{j+1}`, which `b` does not meet
    rw [h.growth.Ω_eq_of_ne (j + 1 + 1) (by omega)] at hc'
    have hk : j + 1 + 1 ≤ S.k := by
      by_contra h'
      rw [D.Ω_eq_empty _ (by omega), Scales.bondsMeeting_empty] at hc'
      exact absurd hc' (notMem_empty _)
    exact (D.mem_layerBonds.1 hbD).2.1 (D.bondCells_subset_of_mem_bondsMeeting_succ (by have := h.two_mul_L_le; have := S.L_pos; omega) (by omega) hk hc' (CubeGrid.mem_pointsIn.1 h₁))

/-- **The averages of the three fields lie in the domains of the means, and `M^j(U₀)` is near `id` with trivial transports in the blocks of `Ω'_{j+1}`**, read on the unit lattice (Core, the proof of `lem:stage-coercive`, steps (4) and (5)). -/
theorem exists_unit_bounds (L : ℕ) :
    ∃ c > (0 : ℝ), ∀ {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} {D D' : DomainSeq S e he R} {j : ℕ} {hj : j + 1 ≤ S.k} {Z : Finset (Site S.size)} {α η' : ℝ} {U U' U₀ : SupportField G Z},
      D.IsGrowthTriple hr hG D' hj Z α η' U U' U₀ → S.L = L → α ≤ c →
      (∀ z : Site (S.cellNum j), (S.cells j (by omega)).centre z ∈ D'.Ω (j + 1) → S.MeanDomain hj (meanRadiusOf r) (supportAverage S hr j (by omega) U).toConfig z) ∧
      ∀ {Vu : GField G (S.L * S.cellNum (j + 1))}, Vu = (supportAverage S hr j (by omega) U₀).cast (S.L_mul_cellNum_succ (by omega)).symm → ∀ y ∈ (D'.truncate (j + 1)).layer (j + 1) hj,
        IsNearOneOnBlock S.L Vu.toConfig y ∧ ∀ x ∈ blockPtsNonCentre S.L, unitTransport S.L Vu.toConfig y x = 1 := by
  rcases Nat.eq_zero_or_pos L with rfl | hL
  · exact ⟨1, one_pos, fun {S} {_} {_} {_} {_} {_} {_} {_} {_} {_} {_} {_} {_} {_} _ hSL ↦ absurd hSL S.L_pos.ne'⟩
  obtain ⟨η₀, hη₀, H⟩ := exists_norm_sub_one_le_of_parent_eq hr hG
  have hN : 0 < Real.sqrt N := Real.sqrt_pos.2 (by exact_mod_cast NeZero.pos N)
  have hb := blockTransportRadius_pos L
  have hm := meanRadiusOf_pos hr.pos
  have hL0 : (0 : ℝ) < L := by exact_mod_cast hL
  have hmm : 0 < min (meanRadiusOf r) (1 / 2) := lt_min hm (by norm_num)
  refine ⟨min (min (regAvgSmallConst G r L) (η₀ / (2400 * Real.sqrt N * (L : ℝ) ^ 2))) (min (blockTransportRadius L / 4 / (840 * Real.sqrt N * (L : ℝ) ^ 2)) (min (meanRadiusOf r) (1 / 2) / (12 * Real.sqrt N * (L : ℝ) ^ 2))),
    lt_min (lt_min (regAvgSmallConst_pos G hr.pos hL) (by positivity)) (lt_min (by positivity) (div_pos hmm (by positivity))), fun {S e he R D D' j hj Z α η' U U' U₀} h hSL hα ↦ ?_⟩
  subst hSL
  have hα₀ := h.α_nonneg
  have h1 := (hα.trans (min_le_left _ _)).trans (min_le_left _ _)
  have h2 := (le_div_iff₀ (by positivity)).1 ((hα.trans (min_le_left _ _)).trans (min_le_right _ _))
  have h3 := (le_div_iff₀ (by positivity)).1 ((hα.trans (min_le_right _ _)).trans (min_le_left _ _))
  have h4 := (le_div_iff₀ (by positivity)).1 ((hα.trans (min_le_right _ _)).trans (min_le_right _ _))
  -- the domains of the means
  have hmd : ∀ {X : SupportField G Z}, X = U ∨ X = U' ∨ X = U₀ → ∀ z : Site (S.cellNum j), (S.cells j (by omega)).centre z ∈ D'.Ω (j + 1) →
      S.MeanDomain hj (meanRadiusOf r) (supportAverage S hr j (by omega) X).toConfig z := by
    intro X hX z hz
    have hP := S.plaqBoundHS_regB_blockCentre_of_plaqDev_le hj (W := D'.Ω (j + 1)) (V := supportAverage S hr j (by omega) X) (α := 2 * α) (z := z)
      (fun x hx ↦ by
        rw [(D'.isUnion_cells hj).mem_iff_centre, CubeGrid.mem_sites.1 hx]
        exact (D'.centre_mem_iff_centre_parent hj z).1 hz)
      (plaqDev_fieldAverage_le_two_mul_of_cells S hr hj (D'.isUnion_cells hj) j.le_succ hα₀ h1
        fun _ _ _ hx ↦ (h.hasSmallPlaquettes hX).plaqDev_le (hx.trans (D'.Ω_anti j.le_succ)))
    refine (Scales.meanDomain_of_plaqBoundHS hj (GField.isGaugeField_toConfig _) hP (by positivity) (ρ := min (meanRadiusOf r) (1 / 2)) (le_trans ?_ h4) (min_le_right _ _)).mono (min_le_left _ _)
    have hh : (((S.L - 1) / 2 : ℕ) : ℝ) ≤ S.L := by exact_mod_cast (Nat.div_le_self _ _).trans (Nat.sub_le _ _)
    have : (((S.L - 1) / 2 : ℕ) : ℝ) ^ 2 ≤ (S.L : ℝ) ^ 2 := by gcongr
    calc Real.sqrt N * (6 * (((S.L - 1) / 2 : ℕ) : ℝ) ^ 2 * (2 * α)) ≤ Real.sqrt N * (6 * (S.L : ℝ) ^ 2 * (2 * α)) := by gcongr
      _ = α * (12 * Real.sqrt N * (S.L : ℝ) ^ 2) := by ring
  refine ⟨hmd (Or.inl rfl), fun {Vu} hVu y hy ↦ ?_⟩
  have hyΩ : (S.cells (j + 1) hj).centre y ∈ D'.Ω (j + 1) := by
    have := (mem_sdiff.1 ((D'.truncate (j + 1)).mem_layer.1 hy)).1
    rwa [truncate_Ω_of_le le_rfl] at this
  have hzΩ : ∀ z : Site (S.cellNum j), parent (S.cells j (by omega)) (S.cells (j + 1) hj) z = y → (S.cells j (by omega)).centre z ∈ D'.Ω (j + 1) := fun z hz ↦
    (D'.centre_mem_iff_centre_parent hj z).2 (by rwa [hz])
  constructor
  · intro σ w hw hw'
    have hadd : ((w + unit _ σ).cast (S.L_mul_cellNum_succ (by omega)) : Site (S.cellNum j)) = w.cast (S.L_mul_cellNum_succ (by omega)) + unit _ σ := by
      rw [Site.cast_add, Site.cast_unit]
    have e := H S _ (Or.inr rfl) j hj y (supportAverage S hr j (by omega) U₀) (Real.sqrt N * (2 * α)) 0 (by linarith)
      (fun p hp ↦ D'.norm_plaq_fieldAverage_sub_one_le h.two_mul_L_le hj hα₀ h1 (h.hasSmallPlaquettes (Or.inr (Or.inr rfl))) (c := (0, y)) (Scales.mem_bondsMeeting.2 (Or.inl hyΩ)) p
        (plaquettesIn_mono (S.blockPts_subset_bondPts (Or.inl rfl)) hp))
      (fun z hz ↦ by rw [h.transport₀ z (hzΩ z (Scales.mem_blockPts.1 hz))]; simp) σ (w.cast (S.L_mul_cellNum_succ (by omega))) (S.parent_cast_eq_of_bm hj hw)
      ((congrArg (parent (S.cells j (by omega)) (S.cells (j + 1) hj)) hadd).symm.trans (S.parent_cast_eq_of_bm hj hw'))
    rw [hVu]
    refine le_trans (le_of_eq ?_) (e.trans (by linarith))
    rw [GField.toConfig, GField.cast_apply_eq]
  · intro x _
    have hz := hzΩ (S.blockPoint hj y x) (Scales.parent_blockPoint ..)
    rw [← Scales.meanTrans_cast_blockPoint (hn := hj), hVu, GField.toConfig_cast, Config.cast_cast, Config.cast_rfl, ← TransportRule.mean_transport_of_meanDomain hr hG hj (hmd (Or.inr (Or.inr rfl)) _ hz), h.transport₀ _ hz]
    rfl

end IsGrowthTriple

end DomainSeq

end CoreLean.WilsonLoop

end
