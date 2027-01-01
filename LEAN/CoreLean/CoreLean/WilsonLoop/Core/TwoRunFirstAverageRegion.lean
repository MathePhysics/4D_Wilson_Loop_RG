module

public import CoreLean.WilsonLoop.Core.TwoRunAdmissibleCurvature
import CoreLean.RetainedAdmissibleTransformation
import CoreLean.RetainedLandauDivergenceInverse
import CoreLean.WilsonLoop.Core.ChangeOfBaseLocalAverages
import CoreLean.WilsonLoop.Core.FaceLift
import CoreLean.WilsonLoop.Core.RegularAverageField
import CoreLean.WilsonLoop.Core.SourceMapBounds
import CoreLean.WilsonLoop.Core.TwoRunCubeLipschitz
import CoreLean.WilsonLoop.Core.TwoRunOperatorDefects

/-!
# The average of run B on the bonds of `Y(σ)`

In a step of two runs the average at a bond of run A reads run B in the two blocks of the bond.  For
a bond with both ends in `Y(σ)` these blocks lie in `Y`, where the curvature of `U^B` is bounded, so
the averaged configuration `Ũ` has values in `G` there, and the moved field `Y(X)` of a small form
`X` of run B is bounded there and has values in `𝔤ᶜ`.  No condition on the support of `X` is needed.

## Main statements

* `ParameterFamilies.cell_ef_subset_region`: the set `Y_c ∪ ⋃σ` contains the blocks of its sites.
* `TwoRunStep.IsParameter.boxR_subset_sitesB_of_mem_bondsOf`, `…boxR_subset_of_mem_bondsOf`: the
  two blocks of a bond of `Y(σ)` lie in `Y(σ)`, hence in `Y`.
* `TwoRunStep.exists_movedAverageAt_of_landauValueNorm_le`: `lem:moved-average` at every small form
  of run B.
* `TwoRunStep.exists_firstMovedField_mem_lieC_and_norm_le`, `…_of_bondsOf`: the values and the bound
  of `Y(X)`.
* `TwoRunStep.HasSmallPlaquettes.quadA_mem_carrier_of_boxR`: the values of `Ũ` in `G`.

## Implementation notes

Near the boundary of `Y(σ)` a cube around a site may leave `Y`, so the statements which ask for a
neighbourhood of the site in `Y` do not apply.  The set `Y(σ)` is a union of cells whose side is an
odd multiple of `a₀`, and such a cell is a union of blocks.

The smallness of the curvature which the averages need is the hypothesis
`TwoRunStep.HasSmallPlaquettes`.  It holds for every step, with `α ≤ 1`, when the cube constant of
the numbers is small (`TwoRunStep.hasSmallPlaquettes_of_hasSmallCubes`), which is how the source has
it, and also for small `α` (`TwoRunStep.hasSmallPlaquettes_of_α_le`).

## References

* Supplement `def:two-run-step`, `lem:moved-average`, `eq:moved-average-field`,
  `prop:two-run-gradients`.
* Core `def:parameter-operators`, `prop:relative-average`, `prop:regular-averages`.
-/

public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

open Lattices SeqDom SequenceAverages SequenceIndex MultiscaleAverages WalkBridge WalkLocal
  WalkFamilies LatticePaths Transports BlockHolonomies RelativeAverage RegularAverages
open SequenceOperators (bondsOf)

/-! ### The blocks of the bonds of `Y(σ)` -/

/-- **A cell of the grid contains the blocks of its sites** (Core `def:parameter-operators`(i)):
the side `L^{m+n} a₀` of the cells is an odd multiple of `a₀`. -/
theorem Lattices.SeqDom.cell_ef_subset_cell {T : SeqDom} {m n : ℕ} {c : Tor (ellT T.L T.mT)}
    (hc : c ∈ Lat (ellT T.L T.mT) (piSide (S := T) m n)) {x : Site (SequenceAverages.N0 T)}
    (hx : T.ef x ∈ cell (piSide (S := T) m n) c) :
    cell (a0 T) (T.ef x) ⊆ cell (piSide (S := T) m n) c := by
  have ha : piSide (S := T) m n = (2 * Blocks.half T.L (m + n) + 1 : ℕ) * a0 T := by
    rw [Blocks.two_half_add_one T.L_odd]
    exact piSide_eq m n
  intro z hz
  rw [cell_eq_biUnion (a0_pos T) (NeZero.pos _) (ellT_eq_N T.Lpos (SequenceAverages.N0_eq T)) ha hc]
  refine Set.mem_iUnion₂.2 ⟨T.ef x, ⟨?_, hx⟩, hz⟩
  exact T.sp_zero ▸ T.ef_mem_TL0 x

namespace WilsonLoop

/-- **The set `Y_c ∪ ⋃σ` contains the blocks of its sites** (Core `def:parameter-operators`(i)). -/
theorem ParameterFamilies.cell_ef_subset_region {T : SeqDom} {m n : ℕ}
    {Yc : Set (Tor (ellT T.L T.mT))} {σ : Finset (Tor (ellT T.L T.mT))} (hYc : IsCellUnion T m n Yc)
    (hσ : ∀ c ∈ σ, c ∈ Lat (ellT T.L T.mT) (piSide (S := T) m n))
    {x : Site (SequenceAverages.N0 T)} (hx : T.ef x ∈ region T m n Yc σ) :
    cell (a0 T) (T.ef x) ⊆ region T m n Yc σ := by
  obtain ⟨C, hC, rfl⟩ := hYc
  rcases hx with hx | hx
  · obtain ⟨c, hc, hxc⟩ := Set.mem_iUnion₂.1 hx
    exact fun z hz ↦ Or.inl (Set.mem_iUnion₂.2 ⟨c, hc, SeqDom.cell_ef_subset_cell (hC hc) hxc hz⟩)
  · obtain ⟨c, hc, hxc⟩ := Set.mem_iUnion₂.1 hx
    exact fun z hz ↦ Or.inr (Set.mem_iUnion₂.2 ⟨c, hc, SeqDom.cell_ef_subset_cell (hσ c hc) hxc hz⟩)

namespace TwoRunStep

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {hG : G.LieInput} {ν : TwoRunNumbers}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

section Box

variable {T : TwoRunStep hG ν} {Yc : Set (Tor (ellT T.A.L T.A.mT))}
  {σ : Finset (Tor (ellT T.A.L T.A.mT))} {s : Tor (ellT T.A.L T.A.mT) → ℂ}

/-- **The two blocks of a bond of `Y(σ)` lie in `Y(σ)`** (Supplement `def:two-run-step`): a bond of
run A with both ends in `Y(σ)` is averaged in `Y(σ)`.  This holds up to the boundary of `Y(σ)`. -/
theorem IsParameter.boxR_subset_sitesB_of_mem_bondsOf (hs : T.IsParameter Yc σ s) {μ : Fin 4}
    {y : Site (nn (hS T.A) T.A.mT (T.A.k + 1) 1)}
    (hy : y.cast (nn_succ_succ (hS T.A) T.A.mT T.A.k 0) ∈ bondsOf (T.sitesA Yc σ) μ) :
    boxR (up (hS T.A) T.A.mT (T.A.k + 1) 0 y) (loD (hS T.A)) (hiD (hS T.A) μ μ) ⊆
      T.sitesB Yc σ := by
  have ha := a0_pos T.shift.fine
  have key (w : Site (nn (hS T.A) T.A.mT (T.A.k + 1) 1))
      (hw : T.A.ef (w.cast (nn_succ_succ (hS T.A) T.A.mT T.A.k 0)) ∈
        ParameterFamilies.region T.A T.m T.n Yc σ) {z : Site (SequenceAverages.N0 T.shift.fine)}
      (hz : AxialReference.Bm (up (hS T.A) T.A.mT (T.A.k + 1) 0 w) (hS T.A) z) :
      z ∈ T.sitesB Yc σ := by
    refine ParameterFamilies.cell_ef_subset_region hs.centre
      (fun c hc ↦ (hs.cells hc).1) hw (Metric.mem_closedBall.2 ?_)
    have h₁ : (Blocks.dinf z (up (hS T.A) T.A.mT (T.A.k + 1) 0 w) : ℝ) ≤ hS T.A := by
      exact_mod_cast dinf_le_of_bm hz
    have h₂ : (T.A.L : ℝ) = 2 * hS T.A + 1 := by exact_mod_cast L_eq T.A
    rw [T.shift.dist_fine_ef_ef_cast, T.shift.a0_eq_mul_a0_fine, h₂]
    nlinarith [mul_le_mul_of_nonneg_right h₁ ha.le]
  have hn : 4 * hS T.A + 2 ≤ nn (hS T.A) T.A.mT (T.A.k + 1) 0 :=
    four_mul_add_two_le_nn _ _ _ 0 (Nat.succ_pos _)
  intro z hz
  rcases bm_or_bp_of_mem_boxR hn hz with h | h
  · exact key y hy.1 h
  · refine key (y + unit (nn (hS T.A) T.A.mT (T.A.k + 1) 1) μ) ?_
      (RetainedGauge.bp_is_next_bm T.shift.fine (Nat.succ_pos _) hn y μ z h)
    rw [Site.cast_add_unit]
    exact hy.2

/-- **The two blocks of a bond of `Y(σ)` lie in `Y`** (Supplement `def:two-run-step`): a bond of run
A with both ends in `Y(σ)` is averaged in `Y`, where the curvature of `U^B` is bounded.  This holds
up to the boundary of `Y(σ)`. -/
theorem IsParameter.boxR_subset_of_mem_bondsOf (hs : T.IsParameter Yc σ s) {μ : Fin 4}
    {y : Site (nn (hS T.A) T.A.mT (T.A.k + 1) 1)}
    (hy : y.cast (nn_succ_succ (hS T.A) T.A.mT T.A.k 0) ∈ bondsOf (T.sitesA Yc σ) μ) :
    boxR (up (hS T.A) T.A.mT (T.A.k + 1) 0 y) (loD (hS T.A)) (hiD (hS T.A) μ μ) ⊆
      T.shift.fine.ef ⁻¹' T.Y :=
  (hs.boxR_subset_sitesB_of_mem_bondsOf hy).trans fun _ hz ↦ hs.region_subset hz

end Box

/-! ### The moved average of a small form -/

/-- `a_n ‖X_i(x)‖ ≤ ‖X‖_{∞,(-1)}` for a form of run B. -/
theorem spacing_mul_norm_le_landauValueNorm (T : TwoRunStep hG ν)
    (X : Form1 N (SequenceAverages.N0 T.shift.fine)) (i : Fin 4)
    (x : Site (SequenceAverages.N0 T.shift.fine)) :
    T.spacing * ‖X i x‖ ≤ landauValueNorm (S := T.shift.fine) (fun _ ↦ 1) (-1) X := by
  have h := vectorBlockSpacing_pow_mul_norm_le_landauValueNorm (S := T.shift.fine) 1 X i x
  rwa [pow_one, Nat.cast_one, T.vectorBlockSpacing_B] at h

/-- `a₋₁ ‖X‖_∞ ≤ ‖X‖_{∞,(-1)}` for a form of run B. -/
theorem norm_smul_le_landauValueNorm (T : TwoRunStep hG ν)
    (X : Form1 N (SequenceAverages.N0 T.shift.fine)) :
    ‖((a0 T.shift.fine : ℝ) : ℂ) • X‖ ≤
      landauValueNorm (S := T.shift.fine) (fun _ ↦ 1) (-1) X := by
  have h₀ : 0 ≤ landauValueNorm (S := T.shift.fine) (fun _ ↦ 1) (-1) X :=
    landauValueNorm_nonneg _ (fun _ ↦ zero_le_one) _ _
  refine (pi_norm_le_iff_of_nonneg h₀).2 fun μ ↦ (pi_norm_le_iff_of_nonneg h₀).2 fun x ↦ ?_
  rw [Pi.smul_apply, Pi.smul_apply, norm_smul, Complex.norm_real,
    Real.norm_of_nonneg (a0_pos _).le]
  exact (mul_le_mul_of_nonneg_right T.a0_fine_le_spacing (norm_nonneg _)).trans
    (T.spacing_mul_norm_le_landauValueNorm X μ x)

variable (hG ν) in
/-- **The moved average of a small form of run B** (Supplement `lem:moved-average`): if
the plaquettes of `U^B` in `Y` are below the threshold of the averages, part (i) and the first two
bounds of (iii) hold at every form `X` with `‖X‖_{∞,(-1)} ≤ c` and every bond of run A whose two
blocks lie in `Y`. -/
theorem exists_movedAverageAt_of_landauValueNorm_le (hGc : IsClosed G.mats) :
    ∃ c > 0, ∃ C, 0 ≤ C ∧ ∀ (T : TwoRunStep hG ν), T.HasSmallPlaquettes hGc →
      ∀ X : Form1 N (SequenceAverages.N0 T.shift.fine),
        landauValueNorm (S := T.shift.fine) (fun _ ↦ 1) (-1) X ≤ c →
      ∀ (μ : Fin 4) (y : Site (nn (hS T.A) T.A.mT (T.A.k + 1) 1)),
        boxR (up (hS T.A) T.A.mT (T.A.k + 1) 0 y) (loD (hS T.A)) (hiD (hS T.A) μ μ) ⊆
            T.shift.fine.ef ⁻¹' T.Y →
          MovedAverageAt (h := hS T.A) (m := T.A.mT) (k := T.A.k) G T.quadB.U (a0 T.shift.fine)
            T.spacing X μ y C C := by
  obtain ⟨hc, -, -⟩ := le_averageThreshold_iff.1 (le_refl (averageThreshold G hGc ν.L))
  have hc₀ := averageThreshold_pos G hGc ν.L
  obtain ⟨C₂, C₃, hC₂, hC₃, H⟩ :=
    exists_movedAverageAt_of_le G hGc (max 1 ((ν.L - 1) / 2)) (le_max_left _ _) hc
  refine ⟨averageThreshold G hGc ν.L / 2, by positivity, max C₂ C₃, le_max_of_le_left hC₂,
    fun T hT X hX μ y hy ↦ ?_⟩
  have h12 := T.twelve_le_L
  have hL : T.A.L = 2 * hS T.A + 1 := L_eq T.A
  rw [show max 1 ((ν.L - 1) / 2) = hS T.A by rw [← T.L_eq]; omega] at H
  have ha := a0_pos T.shift.fine
  have ht := T.spacing_pos
  exact (H (m := T.A.mT) (k := T.A.k) (by have := T.A.one_le_mT; omega) T.quadB.U T.gauge _ _
    hT le_rfl _ _ ha ht X (((T.norm_smul_le_landauValueNorm X).trans hX).trans_lt
      (half_lt_self hc₀)) μ y hy).mono ha ht (le_max_left _ _) (le_max_right _ _)

variable (hG ν) in
/-- **The moved field of a small form** (Supplement `eq:moved-average-field`): if the plaquettes
of `U^B` in `Y` are below the threshold of the averages and `‖X‖_{∞,(-1)} ≤ c`, then at a bond of
run A whose two blocks lie in `Y`, `a_n‖Y(X)‖ ≤ C ‖X‖_{∞,(-1)}`, and `Y(X)` has values in `𝔤ᶜ` if
`X` has. -/
theorem exists_firstMovedField_mem_lieC_and_norm_le (hGc : IsClosed G.mats) :
    ∃ c > 0, ∃ C, 0 ≤ C ∧ ∀ (T : TwoRunStep hG ν), T.HasSmallPlaquettes hGc →
      ∀ X : Form1 N (SequenceAverages.N0 T.shift.fine),
        landauValueNorm (S := T.shift.fine) (fun _ ↦ 1) (-1) X ≤ c →
      ∀ (μ : Fin 4) (y : Site (nn (hS T.A) T.A.mT (T.A.k + 1) 1)),
        boxR (up (hS T.A) T.A.mT (T.A.k + 1) 0 y) (loD (hS T.A)) (hiD (hS T.A) μ μ) ⊆
            T.shift.fine.ef ⁻¹' T.Y →
        ((∀ ρ z, X ρ z ∈ G.lieC) →
          firstMovedField (h := hS T.A) (m := T.A.mT) (k := T.A.k) T.quadB.U (a0 T.shift.fine) X μ
            (y.cast (nn_succ_succ (hS T.A) T.A.mT T.A.k 0)) ∈ G.lieC) ∧
        T.spacing * ‖firstMovedField (h := hS T.A) (m := T.A.mT) (k := T.A.k) T.quadB.U
            (a0 T.shift.fine) X μ (y.cast (nn_succ_succ (hS T.A) T.A.mT T.A.k 0))‖ ≤
          C * landauValueNorm (S := T.shift.fine) (fun _ ↦ 1) (-1) X := by
  classical
  obtain ⟨c₁, hc₁, C₁, hC₁, H₁⟩ := exists_movedAverageAt_of_landauValueNorm_le hG ν hGc
  obtain ⟨-, hc₂, -⟩ := le_averageThreshold_iff.1 (le_refl (averageThreshold G hGc ν.L))
  obtain ⟨C₂, -, hC₂, H₂⟩ := (exists_norm_Qstep_apply_le N ((ν.L - 1) / 2)).choose_spec
  refine ⟨min c₁ 1, by positivity, C₂ + C₁, by positivity, fun T hT X hX μ y hy ↦ ?_⟩
  obtain ⟨hX₁, hX₂⟩ := le_min_iff.1 hX
  have hM := H₁ T hT X hX₁ μ y hy
  refine ⟨hM.complex, ?_⟩
  rw [← show hS T.A = (ν.L - 1) / 2 by rw [hS, T.L_eq]] at hc₂ H₂
  have ha := a0_pos T.shift.fine
  have ht := T.spacing_pos
  have h12 := T.twelve_le_L
  have hL : T.A.L = 2 * hS T.A + 1 := L_eq T.A
  set r := landauValueNorm (S := T.shift.fine) (fun _ ↦ 1) (-1) X
  have hr : 0 ≤ r := landauValueNorm_nonneg _ (fun _ ↦ zero_le_one) _ _
  have hval (ρ z) : ‖X ρ z‖ ≤ r / T.spacing :=
    (le_div_iff₀' ht).2 (T.spacing_mul_norm_le_landauValueNorm X ρ z)
  have hQ : T.spacing * ‖T.shift.fieldMap T.quadB.U X μ
      (y.cast (nn_succ_succ (hS T.A) T.A.mT T.A.k 0))‖ ≤ C₂ * r := by
    rw [SeqDom.IsLocalShift.fieldMap]
    refine (congrArg (T.spacing * ‖·‖) (T.shift.firstQ_apply_cast T.quadB.U X μ y)).trans_le ?_
    refine (mul_le_mul_of_nonneg_left (H₂ (m := T.A.mT) (k := T.A.k + 1) (j := 0)
      (four_mul_add_four_le_nn (by omega) (by have := T.A.one_le_mT; omega) (Nat.succ_pos _))
      T.gauge.gauge (averageThreshold_pos G hGc ν.L).le hc₂ (by positivity)
      (hT.mono hy le_rfl) fun ρ z _ ↦ hval ρ z) ht.le).trans_eq ?_
    field_simp
  have hR : T.spacing * ‖firstRemainder (h := hS T.A) (m := T.A.mT) (k := T.A.k) T.quadB.U
      (a0 T.shift.fine) X μ (y.cast (nn_succ_succ (hS T.A) T.A.mT T.A.k 0))‖ ≤ C₁ * r := by
    have h₁ : T.spacing * ‖restrictBoxL (up (hS T.A) T.A.mT (T.A.k + 1) 0 y) (hS T.A) μ X‖ ≤
        r := by
      refine (le_div_iff₀' ht).1 ?_
      refine (norm_restrictF_le _ _).trans ((pi_norm_le_iff_of_nonneg (by positivity)).2 fun ρ ↦
        (pi_norm_le_iff_of_nonneg (by positivity)).2 fun z ↦ hval ρ z)
    have h₂ : ((2 * hS T.A + 1 : ℕ) : ℝ) * a0 T.shift.fine / T.spacing ≤ 1 := by
      rw [← hL, ← T.shift.a0_eq_mul_a0_fine, div_le_one ht]
      exact T.a0_le_spacing
    have h₃ : (((2 * hS T.A + 1 : ℕ) : ℝ)⁻¹) ^ 2 ≤ 1 :=
      pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ (by exact_mod_cast Nat.succ_pos _))
    refine hM.norm_le.trans ?_
    calc _ ≤ C₁ * 1 * 1 * r ^ 2 := by gcongr
      _ ≤ C₁ * r := by
        rw [mul_one, mul_one, sq]
        exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left hr hX₂) hC₁
  have hY := congrFun (congrFun (firstMovedField_eq (h := hS T.A) (m := T.A.mT) (k := T.A.k)
    T.quadB.U (a0 T.shift.fine) X (Complex.ofReal_ne_zero.2 ha.ne')) μ)
    (y.cast (nn_succ_succ (hS T.A) T.A.mT T.A.k 0))
  refine (mul_le_mul_of_nonneg_left ((congrArg _ hY).trans_le (norm_add_le _ _)) ht.le).trans ?_
  rw [mul_add, add_mul]
  exact add_le_add hQ hR

variable (hG ν) in
/-- **The moved field of a small form on the bonds of `Y(σ)`** (Supplement
`eq:moved-average-field`): `exists_firstMovedField_mem_lieC_and_norm_le` at the centres and
parameters of a step. -/
theorem exists_firstMovedField_mem_lieC_and_norm_le_of_bondsOf (hGc : IsClosed G.mats) :
    ∃ c > 0, ∃ C, 0 ≤ C ∧ ∀ (T : TwoRunStep hG ν), T.HasSmallPlaquettes hGc →
      ∀ (Yc : Set (Tor (ellT T.A.L T.A.mT))) (σ : Finset (Tor (ellT T.A.L T.A.mT)))
        (s : Tor (ellT T.A.L T.A.mT) → ℂ), T.IsParameter Yc σ s →
      ∀ X : Form1 N (SequenceAverages.N0 T.shift.fine),
        landauValueNorm (S := T.shift.fine) (fun _ ↦ 1) (-1) X ≤ c →
      ∀ μ, ∀ x ∈ bondsOf (T.sitesA Yc σ) μ,
        ((∀ ρ z, X ρ z ∈ G.lieC) → firstMovedField (h := hS T.A) (m := T.A.mT) (k := T.A.k)
          T.quadB.U (a0 T.shift.fine) X μ x ∈ G.lieC) ∧
        T.spacing * ‖firstMovedField (h := hS T.A) (m := T.A.mT) (k := T.A.k) T.quadB.U
          (a0 T.shift.fine) X μ x‖ ≤
            C * landauValueNorm (S := T.shift.fine) (fun _ ↦ 1) (-1) X := by
  obtain ⟨c, hc, C, hC, H⟩ := exists_firstMovedField_mem_lieC_and_norm_le hG ν hGc
  refine ⟨c, hc, C, hC, fun T hT Yc σ s hs X hX μ x hx ↦ ?_⟩
  obtain ⟨y, rfl⟩ := Site.cast_surjective (nn_succ_succ (hS T.A) T.A.mT T.A.k 0) x
  exact H T hT X hX μ y (hs.boxR_subset_of_mem_bondsOf hx)

/-- **The averaged configuration at the bonds of `Y`** (Core `prop:regular-averages`(i)): if the
plaquettes of `U^B` in `Y` are below the threshold of the averages, the value of `Ũ = M(U^B)` at a
bond whose two blocks lie in `Y` is in `G`. -/
theorem HasSmallPlaquettes.quadA_mem_carrier_of_boxR {T : TwoRunStep hG ν}
    {hGc : IsClosed G.mats} (hT : T.HasSmallPlaquettes hGc) (μ : Fin 4)
    (y : Site (nn (hS T.A) T.A.mT (T.A.k + 1) 1))
    (hy : boxR (up (hS T.A) T.A.mT (T.A.k + 1) 0 y) (loD (hS T.A)) (hiD (hS T.A) μ μ) ⊆
      T.shift.fine.ef ⁻¹' T.Y) :
    T.quadA.U μ (y.cast (nn_succ_succ (hS T.A) T.A.mT T.A.k 0)) ∈ G.carrier := by
  obtain ⟨-, -, hc⟩ := le_averageThreshold_iff.1 (le_refl (averageThreshold G hGc ν.L))
  rw [← show hS T.A = (ν.L - 1) / 2 by rw [hS, T.L_eq]] at hc
  obtain ⟨-, H⟩ :=
    (RetainedVariational.dataExtension_avgM_mem_on_two_blocks G hGc (hS T.A)).choose_spec
  rw [show T.quadA.U = (Mcfg (hS T.A) T.A.mT (T.A.k + 1) (fun _ ↦ True)
      (fun W ↦ LogM (W : Mat)) 0 T.quadB.U).cast (nn_succ_succ (hS T.A) T.A.mT T.A.k 0) from rfl,
    Config.cast_apply_cast]
  refine (congrArg (· ∈ G.carrier) (Mcfg_LogM (hS T.A) T.A.mT (T.A.k + 1) 0 T.quadB.U μ y)).mpr ?_
  refine H T.quadB.U T.gauge _ μ _ (averageThreshold_pos G hGc ν.L).le hc ?_
  exact hT.mono ((RetainedAxialSmallness.twoBlocks_eq_boxR _ _ _).subset.trans hy) le_rfl

end TwoRunStep

end WilsonLoop

end CoreLean
