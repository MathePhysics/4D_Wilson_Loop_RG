module

public import CoreLean.RetainedCriticalRegularAxial
public import CoreLean.RetainedAxialStraight

@[expose] public section

/-! Link estimates in the observation gauge. -/

namespace CoreLean.RetainedVariational

open Lattices LatticePaths LatticeKappa RetainedGauge RetainedAxialStraight
  BoxGeometry MultiscaleAverages RelativeAverage BlockPaths AxialStraightLattice
  LevelsBridge RetainedInteriorStraddling
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => Matˣ
local notation "loga" => (fun W : GLN => LogM (W : Mat))

/-- Apply the cube gauge to the actual top-scale field on the box. -/
theorem critical_regular_top_gauge {n : ℕ} [NeZero n] (G : GaugeGroup N)
    (Y : Config N n) (B : CoverGridBox) (l : ℕ)
    (hLength : ∀ i, B.fineLengths 1 0 i ≤ l) (hPeriod : ∀ i, B.fineLengths 1 0 i < n)
    (ε : ℝ) (hε : 0 ≤ ε) :
    let P := B.fineSites 1 0
    (∀ i x, x ∈ P → x + coverUnit i ∈ P → Y i (reduceCover n x) ∈ G.carrier) →
    BlockHolonomies.PlaqBoundHS Y (reduceCover n '' P) ε →
    ∃ u : Site n → GLN, (∀ x, u x ∈ G.carrier) ∧
      ∀ i x, x ∈ P → x + coverUnit i ∈ P →
        ‖(Y.gauge u i (reduceCover n x) : Mat) - 1‖ ≤ 3 * Real.sqrt N * l * ε := by
  intro P hReal hP
  let Yl : Fin 4 → CoverSite → GLN := fun i x => Y i (reduceCover n x)
  have hPl (i k : Fin 4) (x : CoverSite) (_ : i ≠ k) (hx : CoverPlaqIn P i k x) :
      hs ((coverPlaquette Yl i k x : Mat) - 1) ≤ ε := by
    have hEq : coverPlaquette Yl i k x = plaq Y i k (reduceCover n x) := by
      simp only [Yl, coverPlaquette, plaq_eq, zero_add, coverStencil_zero, coverStencil_unit, reduceCover_step]
    rw [hEq]
    exact hP i k _ ⟨⟨_, hx.1, rfl⟩,
      ⟨_, hx.2.1, reduceCover_step n _ _⟩, ⟨_, hx.2.2.1, reduceCover_step n _ _⟩,
      ⟨_, hx.2.2.2, by rw [reduceCover_step, reduceCover_step]⟩⟩
  obtain ⟨u, hu, -, hBound⟩ :=
    exists_gaugedCoverExtension_bounds B (by decide : Odd 1) 0 l hLength hPeriod
      G Yl ε hε hReal hPl
  refine ⟨u, hu, fun i x hx hx' => ?_⟩
  have hBoundLink := (hBound i (reduceCover n x)).2
  have hEq := gaugedCoverExtension_inside P Yl u
    (B.reduceCover_injOn 1 0 n hPeriod) i hx hx'
  rw [hEq, reduceCover_step] at hBoundLink
  exact hBoundLink

/-- Below the top level, the axial-straight estimate gives a
near-identity link as soon as the actual top link is near the identity. -/
theorem critical_regular_lower_link [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats)
    (h : ℕ) (hh : 1 ≤ h) :
    ∃ cs : ℝ, 0 < cs ∧
    ∀ (m k j : ℕ), 1 ≤ m → 1 ≤ j → j ≤ k →
    ∀ (μ : Fin 4) (c : Fin 4 → ℤ) (U : Config N (nn h m k 0)) (α δ : ℝ),
      let base := baseOf h m k c j
      let V := Mpow h m k (fun _ => True) loga U
      let K : ℝ := (((2 * h + 1 : ℕ) : ℝ) ^ 2)⁻¹
      0 ≤ α → α ≤ cs → 0 ≤ δ →
      LocalGaugeField G (Reg h j μ 0 (base 0)) U →
      BlockHolonomies.PlaqBoundHS U (Reg h j μ 0 (base 0)) (α * K ^ j) →
      (∀ i < j, ∀ z, Lat (Lz h) (i + 1) z → InB (Lz h) j μ z → ∀ x : Pts h,
        trans (V i) (img h (base i) i z) h x = 1) →
      ‖(V j μ (base j) : Mat) - 1‖ ≤ δ →
      ∀ i < j, ∀ d x, x ∈ Reg h j μ i (base i) → x + unit _ d ∈ Reg h j μ i (base i) →
        ‖(V i d x : Mat) - 1‖ ≤ max 1 (4 * (59 * Real.sqrt N)) * α + δ := by
  obtain ⟨cs, hc, hStraight⟩ := retained_axial_straight_all_bonds G hGc h hh
  refine ⟨cs, hc, ?_⟩
  intro m k j hm hj hjk μ c U α δ base V K hα hSmall hδ hU hP hAx hTopδ i hi d x hx hy
  let b : Bond (nn h m k i) := ⟨x, d, true⟩
  obtain ⟨a, -, hNear⟩ := hStraight m k j hm hj hjk μ c U .mean α hα hSmall hU hP hAx i hi b hx hy
  let s := sval (Lz h) j μ (1 : GLN) (V j μ (base j)) i a
  change ‖(V i d x : Mat) - (s : Mat)‖ ≤ max 1 (4 * (59 * Real.sqrt N)) * α at hNear
  have hs : ‖(s : Mat) - 1‖ ≤ δ := by
    unfold s sval
    split_ifs
    · simpa only [Units.val_one, sub_self, norm_zero]
    · exact hTopδ
  have hNorm := dist_triangle (V i d x : Mat) (s : Mat) (1 : Mat)
  simp only [dist_eq_norm] at hNorm
  exact hNorm.trans (add_le_add hNear hs)

end

end CoreLean.RetainedVariational
