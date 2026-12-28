module

public import CoreLean.WilsonLoop.Core.LayerDeviation
public import CoreLean.WilsonLoop.Core.MeanBaseChange
public import CoreLean.WilsonLoop.Core.ProblemLatticeSymm

@[expose] public section

/-!
# The mean transports under the symmetries of the lattice of the blocks

Core (`BALABAN_CORE.tex`), `lem:group-mean`(iv) and `def:transports`: a symmetry `h` of `T^{(n+1)}` induces a symmetry `g` of `T^{(n)}` which maps blocks of order
one to blocks of order one and the family of paths `𝐆(y, x)` to `𝐆(g y, g x)`. The mean of the transports does not depend on the enumeration of the paths, so
that the mean transport of `gV` at `x` is that of `V` at `g x` wherever the means are defined (`TransportRule.mean_transport_pullback`). For a sequence of domains
and its image, the transports along the chains of the determining set therefore correspond for fields with small plaquettes
(`DomainSeq.IsImageProblem.chainStep_pullback`).
-/

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open CubeGrid LatticePaths LatticeKappa BlockPaths RelativeAverage

variable {N : ℕ} {G : GaugeGroup N} {S : Scales}

namespace Scales

theorem parent_symmAt_site {n : ℕ} (hn : n + 1 ≤ S.k) (h : LatticeSymm (S.cellNum (n + 1))) (z : Site (S.cellNum n)) :
    parent (S.cells n (by omega)) (S.cells (n + 1) hn) ((S.symmAt n.le_succ hn h).site z) = h.site (parent (S.cells n (by omega)) (S.cells (n + 1) hn) z) :=
  parent_refineSymm_site _ (S.cells_side_dvd_cells _ hn n.le_succ) z

/-- The centres of the blocks of order one are mapped to such centres. -/
theorem blockCentre_symmAt_site {n : ℕ} (hn : n + 1 ≤ S.k) (h : LatticeSymm (S.cellNum (n + 1))) (z : Site (S.cellNum n)) :
    S.blockCentre n hn ((S.symmAt n.le_succ hn h).site z) = (S.symmAt n.le_succ hn h).site (S.blockCentre n hn z) := by
  have h1 : (S.cells (n + 1) hn).centre (h.site (parent (S.cells n (by omega)) (S.cells (n + 1) hn) z)) =
      ((S.cells n (by omega)).liftSymm (S.symmAt n.le_succ hn h)).site ((S.cells (n + 1) hn).centre (parent (S.cells n (by omega)) (S.cells (n + 1) hn) z)) := by
    rw [liftSymm_symmAt n.le_succ hn h]
    exact centre_site _ _
  exact (congrArg (S.centreChild n hn) (parent_symmAt_site hn h z)).trans ((congrArg (S.cells n (by omega)).cubeOf h1).trans (cubeOf_liftSymm_site _ _))

end Scales

namespace TransportRule

variable [CompactSpace G.carrier] {r : ℝ} (hr : G.IsLogRadius r) (hG : G.LieInput)

/-- **The mean transports commute with the symmetries of the lattice of the blocks** (Core, `lem:group-mean`(iv)). -/
theorem mean_transport_pullback {n : ℕ} (hn : n + 1 ≤ S.k) (h : LatticeSymm (S.cellNum (n + 1))) {V : GField G (S.cellNum n)} {z : Site (S.cellNum n)} {ρ : ℝ}
    (hρ : ρ < 1 / 2048) (hρr : ρ ≤ GaugeGroup.meanRadiusOf r) (hV : S.MeanDomainOnBlock hn ρ V.toConfig ((S.symmAt n.le_succ hn h).site z))
    (hV' : S.MeanDomain hn (GaugeGroup.meanRadiusOf r) ((S.symmAt n.le_succ hn h).pullback V).toConfig z) :
    (mean S hr hG).transport n hn ((S.symmAt n.le_succ hn h).pullback V) z = (mean S hr hG).transport n hn V ((S.symmAt n.le_succ hn h).site z) := by
  refine Subtype.ext ((mean_transport_of_meanDomain hr hG hn hV').trans (Eq.trans ?_ (mean_transport_of_meanDomain hr hG hn ((hV _ rfl).mono hρr)).symm))
  set g := S.symmAt n.le_succ hn h with hg
  have hP : ∀ w, g⁻¹.retainedPerm.apply w + g⁻¹.shift = g⁻¹.site w := fun w => g⁻¹.retainedPerm_apply_add_shift w
  have hc : g⁻¹.retainedPerm.apply (S.blockCentre n hn (g.site z)) + g⁻¹.shift = S.blockCentre n hn z := by
    rw [hP, Scales.blockCentre_symmAt_site hn h z, LatticeSymm.site_inv, LatticeSymm.invSite_site]
  have hx : g⁻¹.retainedPerm.ptsP (S.blockPt hn (g.site z)) = S.blockPt hn z := by
    have h1 : ofs (S.blockCentre n hn z) (offP _ (g⁻¹.retainedPerm.ptsP (S.blockPt hn (g.site z)))) = z := by
      rw [RetainedSmallField.SignedPerm.offP_ptsP, ← hc, RetainedSmallField.SignedPerm.ofs_add_right, ← RetainedSmallField.SignedPerm.apply_ofs,
        S.ofs_offP_blockPt hn, hP, LatticeSymm.site_inv, LatticeSymm.invSite_site]
    exact (S.blockPt_ofs_blockCentre hn z _).symm.trans (congrArg (S.blockPt hn) h1)
  have h2 := g⁻¹.retainedPerm.trans_config_of_goodAt g⁻¹.shift (S.blockCentre n hn (g.site z)) V.toConfig ((S.L - 1) / 2) (S.blockPt hn (g.site z))
    (S.goodAt_of_meanDomainOnBlock hn hρ hV)
  rw [hc, hx, ← GField.toConfig_pullback_eq_config] at h2
  exact h2

end TransportRule

namespace DomainSeq

variable {e : ℕ} {he : e ≤ S.mT} {R : ℕ} {D D' : DomainSeq S e he R}

/-- The bound of the transports of a block under regular data is at most `1/4096`. -/
theorem sqrt_mul_le_inv_4096_of_le_regAvgSmallConst [CompactSpace G.carrier] [NeZero N] {S : Scales} {r : ℝ} {a : ℝ} (ha : 0 ≤ a) (hc : a ≤ regAvgSmallConst G r S.L) :
    Real.sqrt N * (6 * (((S.L - 1) / 2 : ℕ) : ℝ) ^ 2 * (2 * (a / (S.L : ℝ) ^ 2))) ≤ 1 / 4096 := by
  have hL0 : (0 : ℝ) < (S.L : ℝ) ^ 2 := pow_pos (by exact_mod_cast S.L_pos) 2
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast NeZero.one_le
  have hsN : Real.sqrt N ≤ N := Real.sqrt_le_iff.2 ⟨by linarith, le_self_pow₀ hN1 two_ne_zero⟩
  have hh : 4 * (((S.L - 1) / 2 : ℕ) : ℝ) ^ 2 ≤ (S.L : ℝ) ^ 2 := by
    have h3 : (((S.L - 1) / 2 : ℕ) : ℝ) * 2 ≤ S.L := by exact_mod_cast (by omega : (S.L - 1) / 2 * 2 ≤ S.L)
    calc 4 * (((S.L - 1) / 2 : ℕ) : ℝ) ^ 2 = ((((S.L - 1) / 2 : ℕ) : ℝ) * 2) ^ 2 := by ring
      _ ≤ (S.L : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) h3 2
  have h4 := mul_regAvgSmallConst_le_one G (r := r) (L := S.L)
  have h5 : (N : ℝ) * a ≤ N * regAvgSmallConst G r S.L := mul_le_mul_of_nonneg_left hc (by linarith)
  calc Real.sqrt N * (6 * (((S.L - 1) / 2 : ℕ) : ℝ) ^ 2 * (2 * (a / (S.L : ℝ) ^ 2)))
      = 3 * (Real.sqrt N * a) * (4 * (((S.L - 1) / 2 : ℕ) : ℝ) ^ 2 / (S.L : ℝ) ^ 2) := by ring
    _ ≤ 3 * (N * a) * 1 := mul_le_mul (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hsN ha) (by norm_num)) ((div_le_one hL0).2 hh) (by positivity)
        (by positivity)
    _ ≤ 1 / 4096 := by linarith

/-- **The averages of a field with small plaquettes lie in the domain of the mean along the chains**, with a radius at most `2^{-12}`. -/
theorem meanDomainOnBlock_fieldAverage [CompactSpace G.carrier] [NeZero N] {r : ℝ} (hr : G.IsLogRadius r) {F : GField G S.size} {a : ℝ} (ha : 0 ≤ a)
    (hc : a ≤ regAvgSmallConst G r S.L) (hF : ∀ i, 1 ≤ i → i ≤ S.k → D.HasSmallPlaquettes i F a) {x : Site S.size} {n : ℕ} (hn : n < D.toDomSeq.sc x)
    (hk : n + 1 ≤ S.k) :
    S.MeanDomainOnBlock hk (min (GaugeGroup.meanRadiusOf r) (1 / 4096)) (fieldAverage S hr n (by omega) F).toConfig ((S.cells n (by omega)).cubeOf x) := by
  have hj : D.toDomSeq.sc x ≤ S.k := D.toDomSeq.sc_le x
  have hx : x ∈ D.Ω (D.toDomSeq.sc x) := (mem_sdiff.1 (D.mem_sdiff_sc x)).1
  have hL2 : (1 : ℝ) ≤ (S.L : ℝ) ^ 2 := one_le_pow₀ (by exact_mod_cast S.L_pos)
  have hL0 : (0 : ℝ) < (S.L : ℝ) ^ 2 := by linarith
  obtain ⟨m, hm⟩ : ∃ m, D.toDomSeq.sc x = m + 1 := ⟨D.toDomSeq.sc x - 1, by omega⟩
  have hVj : ∀ y ν σ, plaqCorners y ν σ ⊆ D.Ω (D.toDomSeq.sc x) →
      (plaqDev F (y, ν, σ) : ℝ) ≤ a / (S.L : ℝ) ^ 2 * (S.spacing 0 / S.spacing (D.toDomSeq.sc x - 1)) ^ 2 := by
    intro y ν σ hy
    refine ((hF _ (by omega) hj).plaqDev_le hy).trans_eq ?_
    rw [hm, Nat.add_sub_cancel, ← S.spacing_zero_div_succ_sq_mul m, div_mul_eq_mul_div, mul_comm, mul_div_assoc, mul_div_cancel_right₀ _ hL0.ne', mul_comm]
  have h1 := sqrt_mul_le_meanRadiusOf_of_le_regAvgSmallConst hr.pos.le (S.three_le_L.trans' (by norm_num)) hc
  have h2 := GaugeGroup.meanRadiusOf_le_inv_1024 r
  have hb := sqrt_mul_le_inv_4096_of_le_regAvgSmallConst (S := S) (r := r) ha hc
  intro w hw
  refine S.meanDomain_fieldAverage_of_plaqDev_le hr hj (D.isUnion_cells hj) (div_nonneg ha hL0.le)
    ((div_le_self ha hL2).trans hc) hVj (le_min h1 hb) ((min_le_left _ _).trans (by linarith)) hn ?_
  rw [hw, parent_cubeOf (S.cells_side_dvd_cells _ _ n.le_succ)]
  exact ((D.isUnion_cells hj).of_dvd (S.cells_side_dvd_cells _ hj hn)).mem_iff_centre x |>.1 hx

namespace IsImageProblem

variable {p : ℕ} {hp : p ≤ S.k} {h : LatticeSymm (S.cellNum p)} {W W' : Finset (Site S.size)} {V V' : Data G S}
  (H : IsImageProblem hp h D W V D' W' V')
include H

theorem sc_eq (x : Site S.size) : D'.toDomSeq.sc x = D.toDomSeq.sc ((S.fineSymm hp h).site x) := by
  have h1 := mem_sdiff.1 (D.mem_sdiff_sc ((S.fineSymm hp h).site x))
  exact (D'.mem_sdiff_iff_eq_sc.1 (mem_sdiff.2 ⟨(H.Ω _ x).2 h1.1, mt (H.Ω _ x).1 h1.2⟩)).symm

theorem sc_le (x : Site S.size) : D.toDomSeq.sc x ≤ p := by
  by_contra h1
  have h2 := (mem_sdiff.1 (D.mem_sdiff_sc x)).1
  rw [Ω_eq_empty_of_lt H.empty (not_le.1 h1)] at h2
  exact notMem_empty _ h2

/-- Small plaquettes on the domains are transported. -/
theorem hasSmallPlaquettes {F : GField G S.size} {a : ℝ} {i : ℕ} (hF : D.HasSmallPlaquettes i F a) : D'.HasSmallPlaquettes i ((S.fineSymm hp h).pullback F) a := by
  intro x ν σ hx
  have h1 : plaqCorners ((S.fineSymm hp h).imagePlaq (x, ν, σ)).1 ((S.fineSymm hp h).imagePlaq (x, ν, σ)).2.1 ((S.fineSymm hp h).imagePlaq (x, ν, σ)).2.2 ⊆ D.Ω i := by
    rw [LatticeSymm.plaqCorners_imagePlaq]
    intro y hy
    obtain ⟨w, hw, rfl⟩ := mem_image.1 hy
    exact (H.Ω i w).1 (hx hw)
  rw [LatticeSymm.plaqDev_pullback_eq]
  exact hF.plaqDev_le h1

/-- **The transports along the chains of the determining sets correspond**, for a field with small plaquettes. -/
theorem chainStep_pullback [CompactSpace G.carrier] [NeZero N] {r : ℝ} (hr : G.IsLogRadius r) (hG : G.LieInput) {F : GField G S.size} {a : ℝ} (ha : 0 ≤ a)
    (hc : a ≤ regAvgSmallConst G r S.L) (hF : ∀ i, 1 ≤ i → i ≤ S.k → D.HasSmallPlaquettes i F a) {x : Site S.size} {n : ℕ} (hn : n < D'.toDomSeq.sc x) :
    (TransportRule.mean S hr hG).chainStep hr ((S.fineSymm hp h).pullback F) n x = (TransportRule.mean S hr hG).chainStep hr F n ((S.fineSymm hp h).site x) := by
  have hn' : n < D.toDomSeq.sc ((S.fineSymm hp h).site x) := by rwa [← H.sc_eq x]
  have hnp : n + 1 ≤ p := hn'.trans_le (H.sc_le _)
  have hk : n + 1 ≤ S.k := hnp.trans hp
  have h0 : S.symmAt n.le_succ hk (S.symmAt hnp hp h) = S.symmAt (n.le_succ.trans hnp) hp h := Scales.symmAt_symmAt _ _ _ _
  have h1 : fieldAverage S hr n (by omega) ((S.fineSymm hp h).pullback F) = (S.symmAt n.le_succ hk (S.symmAt hnp hp h)).pullback (fieldAverage S hr n (by omega) F) := by
    rw [h0]
    exact fieldAverage_pullback_refineSymm S hr (n.le_succ.trans hnp) hp h F
  have h2 : (S.symmAt n.le_succ hk (S.symmAt hnp hp h)).site ((S.cells n (by omega)).cubeOf x) = (S.cells n (by omega)).cubeOf ((S.fineSymm hp h).site x) := by
    rw [h0, ← Scales.liftSymm_symmAt (n.le_succ.trans hnp) hp h]
    exact (cubeOf_liftSymm_site _ _).symm
  have h3 := meanDomainOnBlock_fieldAverage hr ha hc hF hn' hk
  have h4 := (meanDomainOnBlock_fieldAverage hr ha hc (fun i hi hik => H.hasSmallPlaquettes (hF i hi hik)) hn hk _ rfl).mono (min_le_left _ _)
  rw [TransportRule.chainStep_of_lt _ _ hk, TransportRule.chainStep_of_lt _ _ hk, h1, ← h2]
  rw [h1] at h4
  rw [← h2] at h3
  exact TransportRule.mean_transport_pullback hr hG hk (S.symmAt hnp hp h) ((min_le_right _ _).trans_lt (by norm_num)) (min_le_left _ _) h3 h4

/-- **The axial gauge is transported.** -/
theorem isAxialGauge [CompactSpace G.carrier] [NeZero N] {r : ℝ} (hr : G.IsLogRadius r) (hG : G.LieInput) {F : GField G S.size} {a : ℝ} (ha : 0 ≤ a)
    (hc : a ≤ regAvgSmallConst G r S.L) (hF : ∀ i, 1 ≤ i → i ≤ S.k → D.HasSmallPlaquettes i F a) (hax : D.IsAxialGauge (TransportRule.mean S hr hG) hr F) :
    D'.IsAxialGauge (TransportRule.mean S hr hG) hr ((S.fineSymm hp h).pullback F) := fun x n hn => by
  rw [H.chainStep_pullback hr hG ha hc hF hn]
  exact hax _ n (by rwa [← H.sc_eq x])

end IsImageProblem

end DomainSeq

end CoreLean.WilsonLoop
