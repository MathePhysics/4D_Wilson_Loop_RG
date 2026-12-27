module

public import CoreLean.RetainedAdmissiblePairLevels
public import CoreLean.RetainedUnitCircCompare
public import CoreLean.WilsonLoop.Core.LoopsInBox
public import CoreLean.WilsonLoop.Core.RegionBounds
public import CoreLean.WilsonLoop.Core.RegionBoxBonds

/-!
# The loops of the averages of a small move of a gauge field

The domain part of Core `lem:average-domain`(ii) (`Continuum Limit Drafts/BALABAN_CORE.tex`) puts
the configurations `e^{iX}U`, for a gauge field `U` with small plaquettes and a small matrix form
`X`, in the domain of the average at a bond.  This file proves it for the averages of every order:
the loops of a bond `c` of `T^{(l+1)}` at the average `M^l(e^{iX}U)` lie in a ball about `1` whose
radius is small with the bounds of `U` and `X` on the blocks `B^{l+1}(c)`, with constants which do
not depend on `l`.  The form `X` has arbitrary matrices as values, so that `e^{iX}U` need not be a
gauge field (the forms with values in `𝔤^c` of the Core).

The averages are upstream's holomorphic ones (`Mpow` with the domain `True` and the series `LogM`).
Upstream's induction over the order, `RetainedAdmissiblePair.admissiblePair_order_levels`, writes
the average `M^l(e^{iX}U)` as a small move of a gauge field with small plaquettes on the two blocks
of `c`, and the loops of such a configuration lie in a ball
(`RelativeAverage.loopsIn_inBall_of_eq_expU_mul`).

## Main statements

* `CoreLean.MultiscaleAverages.exists_loopsIn_inBall_Mpow_moveC`: the loops of the averages of
  `e^{iX}U` lie in the ball of radius `e^{K(α + t)} - 1`.

## Implementation notes

The lattices are those of a sequence of domains `S : SeqDom`, as in upstream's theorem; its domains
do not enter.  The hypotheses are read on upstream's region of the bond (`PlaqLeOnRegion`,
`NormLeOnRegion`).

## References

* Core, `lem:average-domain`, `prop:regular-averages`, `prop:relative-average-order`.
-/

@[expose] public section

open Matrix NormedSpace

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

namespace MultiscaleAverages

open LatticeKappa RelativeAverage LevelsBridge AxialStraightLattice AverageHolo SequenceAverages
  Lattices RetainedAdmissiblePair

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-- **The loops of the averages of a small move of a gauge field lie in a ball** (Core, the domain
part of `lem:average-domain`(ii), at every order, with `prop:regular-averages` and
`prop:relative-average-order`): for a gauge group `G` with `G.mats` closed and `L = 2h + 1 ≥ 3`
there are numbers `c > 0` and `K ≥ 0`, depending on `G` and `h`, such that for a bond of
`T^{(l+1)}`, `l < k`, in the direction `κ` with the first end `c₀`, a gauge field `U` with
plaquettes at most `α L^{-2(l+1)}` and a matrix form `X` at most `t L^{-(l+1)}` on the region of the
bond, `0 ≤ α, t ≤ c`, the loops of the bond at the holomorphic average `M^l(e^{iX}U)` lie in the
ball of radius `e^{K(α + t)} - 1`.  The constants do not depend on `l`, and the values of `X` are
arbitrary matrices. -/
theorem exists_loopsIn_inBall_Mpow_moveC [NeZero N] (G : GaugeGroup N) (hG : IsClosed G.mats)
    {h : ℕ} (hh : 1 ≤ h) :
    ∃ c > (0 : ℝ), ∃ K ≥ (0 : ℝ), ∀ {S : SeqDom}, hS S = h → ∀ {l : ℕ} (κ : Fin 4), l < S.k →
      ∀ (c₀ : Fin 4 → ℤ) {U : Config N (nn (hS S) S.mT S.k 0)}
        {X : Form1 N (nn (hS S) S.mT S.k 0)} {α t : ℝ},
      IsGField G U → 0 ≤ α → α ≤ c → 0 ≤ t → t ≤ c →
      PlaqLeOnRegion (hS S) S.mT S.k c₀ (l + 1) κ U
        (α * ((((2 * hS S + 1 : ℕ) : ℝ) ^ 2)⁻¹) ^ (l + 1)) →
      NormLeOnRegion (hS S) S.mT S.k c₀ (l + 1) κ X (t * (((2 * hS S + 1 : ℕ) : ℝ) ^ (l + 1))⁻¹) →
      LoopsIn (Average.InBall (Real.exp (K * (α + t)) - 1))
        (Mpow (hS S) S.mT S.k (fun _ ↦ True) (fun W ↦ LogM (W : Mat)) (moveC U X) l)
        (baseOf (hS S) S.mT S.k c₀ (l + 1) l) κ (hS S) := by
  obtain ⟨δ, C₂, hδ, hC₂, hOrd⟩ := admissiblePair_order_levels G hG h hh
  set K₀ := redK N h
  have hK₀ : 4 ≤ K₀ := four_le_redK N h
  -- the constants of the plaquettes and of the form of the level `l`
  set C : ℝ := 4 * (2 * C₂ + 5) with hC
  have hC2 : 2 ≤ C := by linarith
  refine ⟨min δ (1 / (8 * K₀ * C)), lt_min hδ (by positivity), 6 * (2 * h + 1) * (K₀ * C),
    by positivity, ?_⟩
  intro S hSh l κ hl c₀ U X α t hU hα hαc ht htc hpl hX
  obtain ⟨hchart, -, hlev, -⟩ := hOrd S hSh U hU (l + 1) hl κ c₀ α t 0
    (fun j hj ↦ RetainedUnit.four_h_le_nn S (by omega)) hα (hαc.trans (min_le_left _ _)) ht
    (htc.trans (min_le_left _ _)) le_rfl hδ.le (fun ν ρ x _ ↦ hpl ν ρ x) X 0
    (fun _ _ ↦ hX.le_of_rb) (fun _ _ _ ↦ by simp)
  have hαc' := hαc.trans (min_le_right _ _)
  have htc' := htc.trans (min_le_right _ _)
  rw [le_div_iff₀ (by positivity)] at hαc' htc'
  subst hSh
  have hsize := RetainedUnit.four_h_le_nn S hl
  have hlat : BoxGeometry.Lat (Lz (hS S)) l (0 : Fin 4 → ℤ) := fun _ ↦ dvd_zero _
  have hlt : l ≤ l + 1 := l.le_succ
  -- the bounds of the level `l` have a factor `L⁻¹ ≤ 1`
  have hL : (1 : ℝ) ≤ ((2 * hS S + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2 * hS S + 1)
  have hinv : (((2 * hS S + 1 : ℕ) : ℝ) ^ (l + 1 - l))⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ (one_le_pow₀ hL)
  have hinv2 : ((((2 * hS S + 1 : ℕ) : ℝ) ^ 2)⁻¹) ^ (l + 1 - l) ≤ 1 :=
    pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ (one_le_pow₀ hL))
  rw [← RetainedUnit.img_zero' (hS S) S.mT S.k (baseOf _ _ _ _ (l + 1) l)]
  refine (loopsIn_inBall_of_eq_expU_mul (α₀ := C * α) (α₁ := C * t)
    (SFBounds.VBchain_mem _ _ _ G hG U hU l).gauge hsize (by positivity) (by positivity)
    (by rw [le_div_iff₀ (by positivity)]; linarith) (by rw [le_div_iff₀ (by positivity)]; linarith)
    (fun μ' ν' z hz ↦ (hchart.2.1 l l.lt_succ_self κ 0
      (RetainedUnit.rb_top (hS S) (l + 1) κ) μ' ν' z hz).trans ?_)
    fun ρ z hz ↦ ?_).mono fun W hW ↦ hW.trans (sub_le_sub_right (Real.exp_le_exp.2 ?_) 1)
  · have : α * ((((2 * hS S + 1 : ℕ) : ℝ) ^ 2)⁻¹) ^ (l + 1 - l) ≤ α :=
      mul_le_of_le_one_right hα hinv2
    nlinarith
  · obtain ⟨x, hx, rfl⟩ := SFBounds.exists_rb_of_boxBond hsize _ hlat
      (RetainedUnit.rg_top0 (hS S) (l + 1) κ) (RetainedUnit.rg_top1 (hS S) (l + 1) κ) hz
    obtain ⟨he, hn, -, -⟩ := hlev l hlt ρ x hx
    exact ⟨_, hn.trans (mul_le_of_le_one_right (by positivity) hinv), he⟩
  · exact le_of_eq (by ring)

end MultiscaleAverages

end CoreLean
