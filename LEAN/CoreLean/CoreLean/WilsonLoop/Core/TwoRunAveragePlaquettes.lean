module

public import CoreLean.WilsonLoop.Core.TwoRunFields
public import CoreLean.WilsonLoop.Core.TwoRunMovedAverage
import CoreLean.PairSpaceGauge
import CoreLean.SFCovariance
import CoreLean.WilsonLoop.Core.ArtefactIncrementSums
import CoreLean.WilsonLoop.Core.CurvatureIncrementLocal
import CoreLean.WilsonLoop.Core.TwoRunCubeLipschitz
import CoreLean.WilsonLoop.Core.TwoRunFirstAverageRegion

/-!
# The plaquettes of the averages in `Y(σ)`

In a step of two runs a plaquette of run A with its corners in `Y(σ)` is averaged from sites of
`Y(σ)`, up to the boundary of `Y(σ)`.  So a gauge field of run B whose plaquettes in `Y(σ)` are
within `M (a₋₁/a_n)²` of `1` has an average whose plaquettes in `Y(σ)` are within `2M (a₀/a_n)²` of
`1`.  For the average of a moved configuration `e^{ia₋₁X}U^B` this is a bound of the plaquettes of
`e^{ia₀Y(X)}Ũ`.

## Main statements

* `TwoRunStep.IsParameter.boxR_subset_sitesB_of_plaqIn`: the blocks of a plaquette of `Y(σ)`.
* `TwoRunStep.exists_plaqBoundHS_averageMap`: the plaquettes of an average.
* `MultiscaleAverages.MovedAverageAt.hs_plaq_expMul_sub_one_eq`: the plaquettes of `e^{ia₀Y(X)}Ũ`
  are those of the average of `e^{ia₋₁X}U` up to conjugation in `G`.

## References

* Supplement `def:two-run-step`, `lem:moved-average`, `prop:two-run-gradients`.
* Core `prop:regular-averages`, `def:parameter-operators`.
-/

public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

open Lattices SeqDom SequenceAverages MultiscaleAverages WalkLocal LatticePaths RegularAverages
  BlockHolonomies RelativeAverage RetainedUnit
open SequenceOperators (bondsOf)

local notation "lg" => fun W : (Matrix (Fin _) (Fin _) ℂ)ˣ ↦ LogM (W : Matrix (Fin _) (Fin _) ℂ)

/-- **The plaquettes of the moved average** (Supplement `lem:moved-average`(i)): at a plaquette
whose four bonds satisfy `MovedAverageAt`, and whose first site factor lies in `G`, the plaquettes
of `M(e^{iaX}U)` and of `e^{iLaY(X)}M(U)` are conjugate by an element of `G`. -/
theorem MultiscaleAverages.MovedAverageAt.hs_plaq_expMul_sub_one_eq {N h m k : ℕ}
    {G : GaugeGroup N} {V : Config N (nn h m (k + 1) 0)} {a t C₂ C₃ : ℝ}
    {ξ : Form1 N (nn h m (k + 1) 0)} {μ ν : Fin 4} {y : Site (nn h m (k + 1) 1)}
    (hb : ∀ κ z, PlaqBond μ ν y κ z → MovedAverageAt G V a t ξ κ z C₂ C₃)
    (hv : siteFactor V ((a : ℂ) • ξ) (up h m (k + 1) 0 y) h ∈ G.carrier) :
    hs (((plaq (expMul ((((2 * h + 1 : ℕ) : ℝ) * a : ℝ) : ℂ) (firstMovedField V a ξ)
        (firstAverage (fun _ ↦ True) lg V)) μ ν (y.cast (nn_succ_succ h m k 0)) :
          (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) - 1) =
      hs (((plaq (firstAverage (fun _ ↦ True) lg (expMul (a : ℂ) ξ V)) μ ν
        (y.cast (nn_succ_succ h m k 0)) :
          (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) - 1) := by
  have h₂ := (hb _ _ (plaqBond_2 μ ν y)).firstAverage_expMul
  have h₃ := (hb _ _ (plaqBond_3 μ ν y)).firstAverage_expMul
  rw [Site.cast_add_unit] at h₂ h₃
  rw [SmallPlaquettes.plaq_congr _ _ μ ν _ (hb _ _ (plaqBond_1 μ ν y)).firstAverage_expMul h₂ h₃
    (hb _ _ (plaqBond_4 μ ν y)).firstAverage_expMul, plaq_gauge]
  rw [firstGrid_centre_cast]
  generalize siteFactor V ((a : ℂ) • ξ) (up h m (k + 1) 0 y) h = u at hv
  generalize plaq _ μ ν _ = P
  rw [← GaugeGroup.hs_Ad hv ((P : Matrix (Fin N) (Fin N) ℂ) - 1)]
  simp only [Ad, Units.val_mul, mul_sub, sub_mul, mul_one, Units.mul_inv]

namespace WilsonLoop.TwoRunStep

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {hG : G.LieInput} {ν : TwoRunNumbers}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

section Box

variable {T : TwoRunStep hG ν} {Yc : Set (Tor (ellT T.A.L T.A.mT))}
  {σ : Finset (Tor (ellT T.A.L T.A.mT))} {s : Tor (ellT T.A.L T.A.mT) → ℂ}

/-- **The four blocks of a plaquette of `Y(σ)` lie in `Y(σ)`** (Supplement `def:two-run-step`), up
to the boundary of `Y(σ)`. -/
theorem IsParameter.boxR_subset_sitesB_of_plaqIn (hs : T.IsParameter Yc σ s) {μ μ' : Fin 4}
    (hμ : μ ≠ μ') {y : Site (nn (hS T.A) T.A.mT (T.A.k + 1) 1)}
    (hy : PlaqIn (T.sitesA Yc σ) μ μ' (y.cast (nn_succ_succ (hS T.A) T.A.mT T.A.k 0))) :
    boxR (up (hS T.A) T.A.mT (T.A.k + 1) 0 y) (loD (hS T.A)) (hiD (hS T.A) μ μ') ⊆
      T.sitesB Yc σ := by
  rintro _ ⟨m, hm, rfl⟩
  have hm' (κ) : -(hS T.A : ℤ) ≤ m κ ∧
      m κ ≤ if κ = μ ∨ κ = μ' then 3 * (hS T.A : ℤ) + 1 else hS T.A := hm κ
  have hμ' := hm' μ
  rw [ite_eq_left (Or.inl rfl)] at hμ'
  rcases le_or_gt (m μ) (hS T.A) with h | h
  · refine hs.boxR_subset_sitesB_of_mem_bondsOf (μ := μ') ⟨hy.1, hy.2.2.1⟩ ⟨m, fun κ ↦ ?_, rfl⟩
    have hκ := hm' κ
    simp only [loD, hiD, or_self]
    rcases eq_or_ne κ μ with rfl | hne
    · rw [ite_eq_right hμ]
      exact ⟨hκ.1, h⟩
    · simpa only [hne, false_or] using hκ
  · refine hs.boxR_subset_sitesB_of_mem_bondsOf (μ := μ') (y := y + unit _ μ) ?_
      ⟨m - Pi.single μ ((2 * hS T.A + 1 : ℕ) : ℤ), fun κ ↦ ?_, ?_⟩
    · rw [Site.cast_add_unit]
      exact ⟨hy.2.1, hy.2.2.2⟩
    · have hκ := hm' κ
      simp only [loD, hiD, or_self, Pi.sub_apply]
      rcases eq_or_ne κ μ with rfl | hne
      · rw [ite_eq_right hμ, Pi.single_eq_same]
        push_cast
        omega
      · rw [Pi.single_eq_of_ne hne, sub_zero]
        simpa only [hne, false_or] using hκ
    · rw [← SFCov.ofs_up_single _ _ _ _ (Nat.succ_pos _), ofs_ofs, add_sub_cancel]

end Box

variable (hG ν) in
/-- **The plaquettes of an average in `Y(σ)`** (Core `prop:regular-averages`(i), for Supplement
`prop:two-run-gradients`): if the plaquettes of a gauge field `V` of run B in `Y(σ)` are within
`M (a₋₁/a_n)²` of `1`, `M ≤ c`, those of its average in `Y(σ)` are within `2M (a₀/a_n)²` of `1`. -/
theorem exists_plaqBoundHS_averageMap (hGc : IsClosed G.mats) :
    ∃ c > 0, ∀ (T : TwoRunStep hG ν) (Yc : Set (Tor (ellT T.A.L T.A.mT)))
      (σ : Finset (Tor (ellT T.A.L T.A.mT))) (s : Tor (ellT T.A.L T.A.mT) → ℂ),
      T.IsParameter Yc σ s → ∀ V : Config N (SequenceAverages.N0 T.shift.fine),
      LatticeKappa.IsGField G V → ∀ {M : ℝ}, 0 ≤ M → M ≤ c →
      PlaqBoundHS V (T.sitesB Yc σ) (M * (a0 T.shift.fine / T.spacing) ^ 2) →
        PlaqBoundHS (T.shift.averageMap V) (T.sitesA Yc σ)
          (2 * (M * (a0 T.A / T.spacing) ^ 2)) := by
  obtain ⟨c, hc, H⟩ := exists_averageMap_mem_carrier_and_plaq_sub_one_le hG ν hGc
  refine ⟨c, hc, fun T Yc σ s hs V hV M hM hMc hP μ μ' x hx ↦ ?_⟩
  have hD : 0 ≤ M * (a0 T.A / T.spacing) ^ 2 := by positivity
  rcases eq_or_ne μ μ' with rfl | hμ
  · rw [LatticePaths.plaq_self, Units.val_one, sub_self, SupportCont.hs_zero]
    linarith
  obtain ⟨y, rfl⟩ := Site.cast_surjective (nn_succ_succ (hS T.A) T.A.mT T.A.k 0) x
  have hL₀ : (T.A.L : ℝ) ≠ 0 := Nat.cast_ne_zero.2 T.A.Lpos.ne'
  have ht : a0 T.A / T.spacing ≤ 1 := (div_le_one T.spacing_pos).2 T.a0_le_spacing
  have hP' {R : Set (Site (nn (hS T.A) T.A.mT (T.A.k + 1) 0))} (hR : R ⊆ T.sitesB Yc σ) :
      PlaqBoundHS V R (M * (a0 T.A / T.spacing) ^ 2 / (T.A.L : ℝ) ^ 2) := by
    refine hP.mono hR (le_of_eq ?_)
    rw [T.shift.a0_eq_mul_a0_fine]
    field_simp
  refine (H T V hV hD ((mul_le_of_le_one_right hM (pow_le_one₀
    (div_pos (a0_pos T.A) T.spacing_pos).le ht)).trans hMc) y hμ
    (hP' (hs.boxR_subset_sitesB_of_plaqIn hμ hx)) fun κ z hz ↦
      hP' (hs.boxR_subset_sitesB_of_mem_bondsOf ?_)).2
  refine hx.mem_bondsOf_of_plaqBond ?_
  simp only [PlaqBond, ← Site.cast_add_unit, Site.cast_inj]
  exact hz

end WilsonLoop.TwoRunStep

end CoreLean
