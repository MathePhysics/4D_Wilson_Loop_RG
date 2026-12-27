module

public import CoreLean.WilsonLoop.Core.CloseTransports

/-!
# A gauge transformation read off the averages along the chain of a point

Let `F` be a field in the axial gauge of a transport rule `𝔱`, and `F^u` its transform by a gauge
transformation `u` (Core, `Continuum Limit Drafts/BALABAN_CORE.tex`, `def:axial-gauge`).  Along the
chain `x_0, x_1, …, x_n` of the centres of the cells of a point `x`, the transports of the averages
of `F` are `1`, so by covariance those of `F^u` are `u(x_{i+1}) u(x_i)⁻¹`.  If the averages of `F^u`
of the order `i` are within `ϑ a_i/a_n` of `1` in the cell of `x_n`, then so are the transports, up
to a constant (`lem:close-transports`, with the trivial field as the second one), and the sum of the
steps is a geometric series: `u` is within `O(ϑ)` of `1` at every `x_i` if it is at `x_n`.

The Core uses this for the gauge transformation `u₀` of `prop:box-general`(iii), which takes `U^r_0`
to `e^{ia₀𝔸_0}`; `prop:box-pair`(iii) bounds `u₀` at the points of `T^{(n)}` only.

## Main statements

* `CoreLean.WilsonLoop.TransportRule.HasCloseTransports.norm_transport_sub_one_le`: the transports
  of a field near `1` in a block are near `1`.
* `CoreLean.WilsonLoop.TransportRule.HasCloseTransports.norm_gauge_centre_sub_one_le`: the bound of
  `u` along the chain.

## References

* Core, `lem:close-transports`, `def:transports`, `def:axial-gauge`, `prop:box-general`(iii),
  `prop:box-pair`(iii).
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

variable {N : ℕ} {G : GaugeGroup N} {S : Scales} {𝔱 : TransportRule G S} {c : ℝ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

namespace TransportRule.HasCloseTransports

/-- **The transports of a field near `1`** (Core, `lem:close-transports`, for `V₀ = 1`): for a rule
with close transports at the threshold `c`, which transports the trivial field trivially, if
`‖V(b) - 1‖ ≤ α ≤ c` on the bonds of the block of order one of `z`, then the transport to `z` is
within `48 π L α` of `1`. -/
theorem norm_transport_sub_one_le (h : 𝔱.HasCloseTransports c) (h₁ : 𝔱.TransportsOne) (hc : 0 ≤ c)
    {n : ℕ} (hn : n + 1 ≤ S.k) {V : GField G (S.cellNum n)} {z : Site (S.cellNum n)} {α : ℝ}
    (hV : ∀ μ x, CubeGrid.parent (S.cells n (by omega)) (S.cells (n + 1) hn) x =
        CubeGrid.parent (S.cells n (by omega)) (S.cells (n + 1) hn) z →
      CubeGrid.parent (S.cells n (by omega)) (S.cells (n + 1) hn) (x + unit _ μ) =
        CubeGrid.parent (S.cells n (by omega)) (S.cells (n + 1) hn) z →
      ‖((V μ x : GLN) : Mat) - 1‖ ≤ α) (hα : α ≤ c) :
    ‖((𝔱.transport n hn V z : GLN) : Mat) - 1‖ ≤ 48 * Real.pi * S.L * α := by
  have key := h.norm_transport_mul_inv_sub_one_le hn (V₀ := 1) (V := V) (z := z)
    (fun x μ ν _ ↦ by simpa using hc) (fun μ x hx hx' ↦ by simpa using hV μ x hx hx') hα
  rwa [h₁, inv_one, mul_one] at key

/-- **A gauge transformation read off the averages along the chain of a point** (Core,
`def:axial-gauge`, `lem:close-transports`): let the transports of the averages of `F` along the
chain of `x` be trivial below the order `n` (the axial gauge), let the averages of `F^u` of the
order `i < n` be within `ϑ a_i/a_n` of `1` on the bonds of `T^{(i)}` in the cell of `T^{(n)}` of
`x`, and let `u` be within `ϑ` of `1` at the centre of this cell.  Then `u` is within
`(1 + 48 π L) ϑ` of `1` at the centres of all the smaller cells of `x`. -/
theorem norm_gauge_centre_sub_one_le [CompactSpace G.carrier] {r : ℝ} {hr : G.IsLogRadius r}
    (h : 𝔱.HasCloseTransports c) (h₁ : 𝔱.TransportsOne) {n : ℕ} (hn : n ≤ S.k)
    {F : GField G S.size} {u : Site S.size → G.carrier} {ϑ : ℝ} (hϑ : 0 ≤ ϑ) (hϑc : ϑ ≤ c)
    {x : Site S.size} (hF : ∀ m < n, 𝔱.chainStep hr F m x = 1)
    (hav : ∀ (i : ℕ) (hi : i ≤ S.k), i < n →
      ∀ b ∈ S.bondsWithin i hi ((S.cells n hn).sites ((S.cells n hn).cubeOf x)),
        ‖((fieldAverage S hr i hi (F.gauge u) b.1 b.2 : GLN) : Mat) - 1‖ ≤
          ϑ * (S.spacing i / S.spacing n))
    (hu : ‖((u ((S.cells n hn).centre ((S.cells n hn).cubeOf x)) : GLN) : Mat) - 1‖ ≤ ϑ)
    {i : ℕ} (hi : i ≤ S.k) (hin : i ≤ n) :
    ‖((u ((S.cells i hi).centre ((S.cells i hi).cubeOf x)) : GLN) : Mat) - 1‖ ≤
      (1 + 48 * Real.pi * S.L) * ϑ := by
  have hn₀ := S.spacing_pos n
  set K : ℝ := 48 * Real.pi * S.L with hK
  have hK₀ : 0 ≤ K := by positivity
  -- the bound with the remaining part of the geometric series
  suffices key : ∀ d i (hi : i ≤ S.k), i + d = n →
      ‖((u ((S.cells i hi).centre ((S.cells i hi).cubeOf x)) : GLN) : Mat) - 1‖ ≤
        ϑ + K * ϑ * (1 - S.spacing i / S.spacing n) by
    refine (key (n - i) i hi (by omega)).trans ?_
    have := mul_nonneg (mul_nonneg hK₀ hϑ) (div_pos (S.spacing_pos i) hn₀).le
    linarith
  intro d
  induction d with
  | zero =>
    rintro i hi rfl
    have e : S.spacing i / S.spacing (i + 0) = 1 := div_self hn₀.ne'
    rw [e]
    simpa using hu
  | succ d ih =>
    intro i hi hid
    have hi' : i + 1 ≤ S.k := by omega
    have hile : S.spacing i / S.spacing n ≤ 1 :=
      (div_le_one hn₀).2 (S.spacing_monotone (by omega))
    have hdvd := S.cells_side_dvd_cells hi hi' i.le_succ
    -- the step of the chain of `F^u`
    have hstep : ‖((𝔱.chainStep hr (F.gauge u) i x : GLN) : Mat) - 1‖ ≤
        K * (ϑ * (S.spacing i / S.spacing n)) := by
      rw [𝔱.chainStep_of_lt hr hi']
      refine h.norm_transport_sub_one_le h₁ (hϑ.trans hϑc) hi' (fun μ z hz hz' ↦ ?_)
        ((mul_le_of_le_one_right hϑ hile).trans hϑc)
      have hmem {w} (hw : CubeGrid.parent (S.cells i hi) (S.cells (i + 1) hi') w =
          CubeGrid.parent (S.cells i hi) (S.cells (i + 1) hi') ((S.cells i hi).cubeOf x)) :
          (S.cells i hi).centre w ∈ (S.cells n hn).sites ((S.cells n hn).cubeOf x) :=
        ((S.cells n hn).isUnion_sites _).of_dvd (S.cells_side_dvd_cells hi' hn (by omega)) x
          (CubeGrid.mem_sites_cubeOf x) (CubeGrid.mem_sites.2
            ((CubeGrid.cubeOf_centre_eq_parent hdvd w).trans
              (hw.trans (CubeGrid.parent_cubeOf hdvd x))))
      exact hav i hi (by omega) (μ, z) (Scales.mem_bondsWithin.2 ⟨hmem hz, hmem hz'⟩)
    rw [𝔱.chainStep_gauge hr F u hi' x, hF i (by omega), mul_one] at hstep
    have hnext := ih (i + 1) hi' (by omega)
    set v := u ((S.cells (i + 1) hi').centre ((S.cells (i + 1) hi').cubeOf x))
    set w := u ((S.cells i hi).centre ((S.cells i hi).cubeOf x))
    have hU (g : G.carrier) : LatticePaths.IsU (g : GLN) := G.unitary _ (Subtype.prop _)
    have hw : ‖((w : GLN) : Mat) - 1‖ ≤
        ‖(((v * w⁻¹ : G.carrier) : GLN) : Mat) - 1‖ + ‖((v : GLN) : Mat) - 1‖ := by
      have e : w = (v * w⁻¹)⁻¹ * v := by group
      conv_lhs => rw [e, Subgroup.coe_mul, Subgroup.coe_inv]
      exact (LatticePaths.norm_mul_sub_one_le (hU (v * w⁻¹)⁻¹)).trans
        (add_le_add (LatticePaths.norm_inv_sub_one' (hU (v * w⁻¹))).le le_rfl)
    have hL : (2 : ℝ) ≤ S.L := by exact_mod_cast (by have := S.three_le_L; omega : 2 ≤ S.L)
    have hsp : 2 * (S.spacing i / S.spacing n) ≤ S.spacing (i + 1) / S.spacing n := by
      rw [S.spacing_succ, mul_div_assoc]
      exact mul_le_mul_of_nonneg_right hL (div_pos (S.spacing_pos i) hn₀).le
    have := mul_le_mul_of_nonneg_left hsp (mul_nonneg hK₀ hϑ)
    linarith

end TransportRule.HasCloseTransports

end CoreLean.WilsonLoop
