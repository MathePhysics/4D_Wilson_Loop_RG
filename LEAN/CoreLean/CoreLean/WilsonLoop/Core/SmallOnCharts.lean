module

public import CoreLean.WilsonLoop.Core.AverageSquare
public import CoreLean.WilsonLoop.Core.BlockTransportUnitary
public import CoreLean.WilsonLoop.Lattice.PlaqIn
import CoreLean.LatticeKappa
import CoreLean.TW12
import CoreLean.WilsonLoop.Core.PairSpaceGauge
import CoreLean.WilsonLoop.ForMathlib.Analysis.Normed.Ring.Commutator
import CoreLean.WilsonLoop.GaugeGroup.ExpUnitary

/-!
# Charts and plaquettes of a field small on a cube

## Main statements

* `WalkLocal.SmallOn.exists_chartOnReadingBoxes` supplies one chart for all fine bonds
  whose reading boxes have their bonds in the region of smallness.
* `WalkLocal.SmallOn.plaqBoundHS_of_le` gives the coefficient `2 + 2c` for `α ≤ c`.
  `SmallOn.plaqBoundHS` gives uniform constants and `SmallOn.plaqBoundHS_spacing` gives
  the bound in the units of the curvature term.

## Implementation notes and references

We use the real chart of Core `def:walk-cubes`(iv) in the gauge of the cube, as in
Supplement `lem:average-square` and `prop:form-defect`. Compare the two paths across a
plaquette by replacing opposite bonds by their translates. The cost is two first differences
and the commutator of the bonds at the initial corner. Unitary covariance returns the bound
to the original gauge (Core `lem:block-holonomies`(i)).
-/

public section

open scoped Matrix.Norms.L2Operator

namespace CoreLean

open Lattices SequenceAverages MultiscaleAverages RelativeAverage LatticePaths BlockHolonomies

variable {N : ℕ} {G : GaugeGroup N}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- The plaquette bound of Core `lem:block-holonomies`(i) is invariant under a gauge
transformation with values in `G` on `Q`. -/
theorem BlockHolonomies.plaqBoundHS_gauge_iff {n : ℕ} [NeZero n] {U : Config N n}
    {u : Site n → (Matrix (Fin N) (Fin N) ℂ)ˣ} {Q : Set (Site n)}
    (hu : ∀ x ∈ Q, u x ∈ G.carrier) {ω : ℝ} :
    PlaqBoundHS (U.gauge u) Q ω ↔ PlaqBoundHS U Q ω := by
  unfold PlaqBoundHS
  refine forall_congr' fun μ ↦ forall_congr' fun ν ↦ forall_congr' fun x ↦ ?_
  refine forall_congr' fun hx ↦ ?_
  rw [WilsonLoop.hs_plaq_gauge_sub_one (hu x hx.1)]

/-- The plaquette estimate in the proof of Supplement `lem:average-square`, for an
arbitrary real chart. The commutator costs twice the product of the two norms at the
initial corner. The two opposite bonds enter through first differences only. -/
theorem norm_plaq_sub_one_le_of_exp_chart {n : ℕ} [NeZero n] {Q : Set (Site n)}
    {V : Config N n} {A : Form1 N n}
    (hA : ∀ ρ z, z ∈ Q → z + unit _ ρ ∈ Q → IsSelfAdjoint (A ρ z))
    (hV : ∀ ρ z, z ∈ Q → z + unit _ ρ ∈ Q → V ρ z = expU (Complex.I • A ρ z))
    {μ ν : Fin 4} {x : Site n} (hp : PlaqIn Q μ ν x) :
    ‖(plaq V μ ν x : Mat) - 1‖ ≤ ‖A ν (x + unit _ μ) - A ν x‖ +
      2 * (‖A μ x‖ * ‖A ν x‖) + ‖A μ (x + unit _ ν) - A μ x‖ := by
  have hunit (ρ z) (hz : z ∈ Q) (hz' : z + unit _ ρ ∈ Q) : IsU (V ρ z) := by
    rw [hV ρ z hz hz']
    exact isU_expU_I_smul (hA ρ z hz hz')
  -- Replacing the second bond of either path costs one first difference.
  have hshift (ρ σ : Fin 4) (h : PlaqIn Q ρ σ x) :
      ‖(V ρ x : Mat) * V σ (x + unit _ ρ) - (V ρ x : Mat) * V σ x‖ ≤
        ‖A σ (x + unit _ ρ) - A σ x‖ := by
    obtain ⟨hx, hρ, hσ, hρσ⟩ := h
    rw [← mul_sub, CStarRing.norm_mem_unitary_mul _ (hunit ρ x hx hρ),
      hV σ _ hρ hρσ, hV σ x hx hσ]
    exact norm_expU_sub_expU_le (hA σ _ hρ hρσ) (hA σ x hx hσ)
  have hx := hp.1
  have hμ := hp.2.1
  have hν := hp.2.2.1
  have hval (ρ : Fin 4) (hρ : x + unit _ ρ ∈ Q) : ‖(V ρ x : Mat) - 1‖ ≤ ‖A ρ x‖ := by
    rw [hV ρ x hx hρ]
    exact norm_expU_I_smul_sub_one_le (hA ρ x hx hρ)
  -- Subtracting the identity from both factors leaves the commutator unchanged.
  have hcomm : ‖(V μ x : Mat) * V ν x - (V ν x : Mat) * V μ x‖ ≤
      2 * (‖A μ x‖ * ‖A ν x‖) := by
    have e : (V μ x : Mat) * V ν x - (V ν x : Mat) * V μ x =
        ((V μ x : Mat) - 1) * ((V ν x : Mat) - 1) -
        ((V ν x : Mat) - 1) * ((V μ x : Mat) - 1) := by noncomm_ring
    rw [e]
    exact (norm_commutator_le _ _).trans (mul_le_mul_of_nonneg_left
      (mul_le_mul (hval μ hμ) (hval ν hν) (norm_nonneg _) (norm_nonneg _)) (by norm_num))
  have hback := (hunit ν x hx hν).mul (hunit μ _ hν hp.swap.2.2.2)
  rw [plaq_eq, mul_assoc (_ * _) _ _, ← mul_inv_rev, LatticeKappa.norm_mul_inv_sub_one'' hback,
    Units.val_mul, Units.val_mul]
  refine (norm_sub_le_norm_sub_add_norm_sub _ ((V ν x : Mat) * V μ x) _).trans
    (add_le_add ?_ ?_)
  · exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add (hshift μ ν hp) hcomm)
  · rw [norm_sub_rev]
    exact hshift ν μ hp.swap

namespace WalkLocal.SmallOn

variable {S : SeqDom} {j : ℕ} {Q : Set (Site (SequenceAverages.N0 S))}
  {U : Config N (SequenceAverages.N0 S)} {α : ℝ}

/-- The gauge of Supplement `lem:average-square` for all reading boxes contained bondwise
in `Q` (Core `prop:relative-average`(i)). In fine lattice units the exponent is bounded by
`α / L^j`. For run B at index `j + 1` in `def:two-local-sequences`(iii), this is
`α a_{-1} / a_j` in the shared indices. -/
theorem exists_chartOnReadingBoxes (hs : SmallOn G S j Q U α 0) :
    ∃ (u : Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ)
      (A : Form1 N (SequenceAverages.N0 S)), (∀ x, u x ∈ G.carrier) ∧ ∀ (μ : Fin 4) s,
      (∀ κ y ν z, BoxBond (up (hS S) S.mT S.k 0 y) (hS S) κ μ s →
        BoxBond (up (hS S) S.mT S.k 0 y) (hS S) κ ν z → z ∈ Q ∧ z + unit _ ν ∈ Q) →
      HasChartOnReadingBoxes (h := hS S) (m := S.mT) (k := S.k) (j := 0) (U.gauge u) A μ s
        (α / (S.L : ℝ) ^ j) := by
  obtain ⟨u, A, hu, -, he, hb, -⟩ := hs.exists_exp_chart
  refine ⟨u, A, hu, ?_⟩
  intro μ s hbox κ y hs' ν z hz
  obtain ⟨h₁, h₂⟩ := hbox κ y ν z hs' hz
  have hL : 0 < (S.L : ℝ) ^ j := by have := S.Lpos; positivity
  exact ⟨he ν z h₁ h₂, (le_div_iff₀' hL).2 (hb ν z h₁ h₂)⟩

variable [NeZero N]

omit [NeZero N] in
/-- A small field has its values in the group on the bonds of its region (Core
`def:walk-cubes`(iv), for Supplement `prop:form-defect`). -/
theorem apply_mem_carrier (hs : SmallOn G S j Q U α 0) {μ : Fin 4}
    {x : Site (SequenceAverages.N0 S)} (hx : x ∈ Q) (hx' : x + unit _ μ ∈ Q) :
    U μ x ∈ G.carrier := by
  obtain ⟨u, A, hu, hA, he, -, -⟩ := hs.exists_exp_chart
  have h := exp_mem_of_lie G (hA μ x)
  rw [← he μ x hx hx'] at h
  have e : U μ x = (u x)⁻¹ * U.gauge u μ x * u (x + unit _ μ) := by
    simp only [Config.gauge]
    group
  rw [e]
  exact mul_mem (mul_mem (inv_mem (hu x)) h) (hu _)

/-- Core `def:walk-cubes`(iv) gives the plaquette estimate of Supplement
`lem:average-square` on every plaquette with corners in `Q`. Taking `c = α` retains
the full quadratic estimate `(2α + 2α²) / L^{2j}`. -/
theorem plaqBoundHS_of_le (hs : SmallOn G S j Q U α 0) {c : ℝ} (hc : α ≤ c) :
    PlaqBoundHS U Q ((2 + 2 * c) * α / ((S.L : ℝ) ^ j) ^ 2) := by
  obtain ⟨u, A, hu, hA, he, hb, hd⟩ := hs.exists_exp_chart
  apply (plaqBoundHS_gauge_iff (u := u) (G := G) (fun x _ ↦ hu x)).mp
  intro μ ν x hp
  have hL : 0 < (S.L : ℝ) ^ j := by have := S.Lpos; positivity
  have hμ := hb μ x hp.1 hp.2.1
  have hν := hb ν x hp.1 hp.2.2.1
  have hprod := mul_le_mul (hμ.trans hc) hν (by positivity)
    (le_trans (by positivity) (hμ.trans hc))
  refine (hs_le_opNorm (NeZero.pos N) _).trans
    ((norm_plaq_sub_one_le_of_exp_chart (fun ρ z _ _ ↦ (hA ρ z).1) he hp).trans ?_)
  rw [le_div_iff₀' (sq_pos_of_pos hL)]
  linarith only [hd μ ν x hp, hd ν μ x hp.swap, hprod]

/-- The uniform fine lattice bound for Supplement `prop:form-defect`. The choices
`c = 1`, `C = 4` work for all gauge groups and all scales. -/
theorem plaqBoundHS (N : ℕ) [NeZero N] :
    ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧ ∀ {G : GaugeGroup N} {S : SeqDom} {j : ℕ}
      {Q : Set (Site (SequenceAverages.N0 S))} {U : Config N (SequenceAverages.N0 S)}
      {α : ℝ}, 0 ≤ α → α ≤ c → SmallOn G S j Q U α 0 →
      PlaqBoundHS U Q (C * α / ((S.L : ℝ) ^ j) ^ 2) := by
  refine ⟨1, 4, one_pos, by norm_num, ?_⟩
  intro G S j Q U α _ hc hs
  simpa only [mul_one, show (2 : ℝ) + 2 = 4 by norm_num] using hs.plaqBoundHS_of_le hc

/-- In the units of Supplement `lem:curvature-term`, the plaquette bound on the fine
lattice is `6α(a₀/a_j)²` for `α ≤ 2`. The fine spacing of run B is `a_{-1}` in shared
indices (`def:two-local-sequences`(iii)). -/
theorem plaqBoundHS_spacing (hs : SmallOn G S j Q U α 0) (hα : α ≤ 2) :
    PlaqBoundHS U Q (6 * α * (SequenceAverages.a0 S / sp S.L S.k j) ^ 2) := by
  rw [WalkFamilies.sp_eq_a0 j, div_mul_cancel_right₀ (a0_pos S).ne', inv_pow,
    ← div_eq_mul_inv]
  simpa only [show (2 : ℝ) + 2 * 2 = 6 by norm_num] using hs.plaqBoundHS_of_le hα

end WalkLocal.SmallOn

end CoreLean
