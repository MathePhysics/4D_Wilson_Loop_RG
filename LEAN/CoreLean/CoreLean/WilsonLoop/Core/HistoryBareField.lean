module

public import CoreLean.WilsonLoop.Core.BoundaryDefined
public import CoreLean.WilsonLoop.Core.OldDataRegular

/-!
# The bare field of data with a history

Core, `lem:old-tests`(i) for `n = 0`, along a formation: the plaquettes of the datum of the layer `0` which touch the set `𝖸` of the first step and have no corner in `Ω_1` are small. The
tests of the first step give the bound for the field of that step; a later step keeps the datum of the layer `0`, and an operation changes it at bonds with an end in the treated components
only, which lie in the new `Ω_1`.

## Main statements

* `Label.Formation.HasHistory.plaqDev_zero_le`.

## References

* Core, `def:history`, `lem:old-tests`(i), `prop:history-regular` (the first step).
-/

@[expose] public section

namespace CoreLean

namespace WilsonLoop

open Cubes CubeGrid

variable {N : ℕ} [NeZero N] {C : CubeSystem} {G : GaugeGroup N} [CompactSpace G.carrier]

namespace Label

/-- The sets `𝖸` of the steps of a formation have at most the index of its order. -/
theorem Formation.stepSets_of_lt {n : ℕ} {ℓ : Label C n} (f : ℓ.Formation) {i : ℕ} (hi : n < i) : f.stepSets i = ∅ := by
  induction f with
  | zero => rfl
  | @step n ℓ f hk σ hLR ih => exact (Function.update_of_ne (by omega : i ≠ n + 1) ..).trans (ih (by omega))
  | @operation n ℓ f ρ hLR ih => exact ih hi

/-- **The bare field of data with a history is regular near the first region of small fields** (Core, `lem:old-tests`(i) for `n = 0`): a plaquette of the datum of the layer `0` with a corner
in the set `𝖸` of the first step and no corner in `Ω_1` is at most `2 ε_0`. -/
theorem Formation.HasHistory.plaqDev_zero_le {H : HistoryNumbers C G} {O : OldTestsConstants}
    {eM₁ R₂ : ℕ} {B₃ : ℝ} (hO : O.Holds H.toHistoryTests eM₁ R₂ B₃) (hnum : H.OldTestsNumbers O 0)
    (hM₁ : H.cubeTest.M₁ ≤ C.L ^ H.cubeTest.eMc) (ha₀ : 0 ≤ H.cubeTest.a₀v) (hc : H.cubeTest.a₀v ≤ regAvgSmallConst G H.cubeTest.r C.L) {n : ℕ} {ℓ : Label C n} (f : ℓ.Formation)
    {V : Data G C.toScales} (hV : f.HasHistory H V) {p : Site (C.cellNum 0) × Fin 4 × Fin 4} (hp : p.2.1 ≠ p.2.2)
    (h1 : ∃ y ∈ DomainSeq.plaqCornerSites 0 (Nat.zero_le C.k) p, y ∈ f.stepSets 1) (h2 : ∀ y ∈ DomainSeq.plaqCornerSites 0 (Nat.zero_le C.k) p, y ∉ ℓ.Ω 1) :
    (plaqDev (V 0) p : ℝ) ≤ 2 * (H.ε 0).toReal := by
  obtain ⟨u, μ, ν⟩ := p
  induction f generalizing V with
  | zero => obtain ⟨y, -, hy⟩ := h1; exact absurd hy (Finset.notMem_empty _)
  | @step n ℓ f hk σ hLR ih =>
    obtain ⟨Vn, hVn, -, hV', -, hT⟩ := hV
    rcases Nat.eq_zero_or_pos n with rfl | hn
    swap
    · -- a later step
      have e1 : (f.step hk σ hLR).stepSets 1 = f.stepSets 1 := Function.update_of_ne (by omega : 1 ≠ n + 1) ..
      have e2 : (ℓ.step σ hLR).Ω 1 = ℓ.Ω 1 := ℓ.step_Ω_of_ne σ hLR (by omega)
      have h3 := ih hV' (by rwa [e1] at h1) (by rwa [e2] at h2)
      rwa [Function.update_of_ne (by omega : 0 ≠ n)] at h3
    -- the first step
    have he : plaqDev (V 0) (u, μ, ν) = plaqDev Vn (u, μ, ν) := plaqDev_congr (eqOnBondsIn_toConfig_iff.2 fun b hb => (hVn b ((ℓ.step σ hLR).toDomainSeq.mem_layerBonds_zero.2
      ⟨h2 _ (DomainSeq.centre_mem_plaqCornerSites_of_mem _ (mem_bondsIn.1 hb).1), h2 _ (DomainSeq.centre_mem_plaqCornerSites_of_mem _ (mem_bondsIn.1 hb).2)⟩)).symm)
    rw [he]
    obtain ⟨x, hx, hxY⟩ := h1
    have e1 : (f.step hk σ hLR).stepSets 1 = (ℓ.step σ hLR).boundaryRegion 0 := Function.update_self ..
    have e2 : (ℓ.step σ hLR).Ω 1 = (C.r 1 hk).unionSites (σ.region : Finset _) := ℓ.step_Ω_succ σ hLR
    rw [e1] at hxY
    have hxE := boundaryRegion_step_subset_outerRegion hxY
    rw [outerRegion_zero _ hk, e2, inner_unionSites, enlargeIter_one] at hxE
    have hEU : (C.s 0 hk.le).IsUnion ((C.r 1 hk).unionSites (enlarge (σ.region : Finset _))) := (isUnion_unionSites _).of_dvd (CubeSystem.s_side_dvd_r_of_le (Nat.zero_le 1) hk)
    have hεR : H.ε 0 = ENNReal.ofReal (H.ε 0).toReal := (ENNReal.ofReal_toReal hnum.ε_ne_top).symm
    have hR20 : 20 ≤ C.R 0 := (by norm_num : 20 ≤ 50).trans (hnum.fifty_le_R.trans (Nat.pow_le_pow_right C.L_pos (C.eR_succ_le 0 hk)))
    have hdist : ∀ y ∈ DomainSeq.plaqCornerSites 0 hk.le (u, μ, ν), Blocks.dinf x y ≤ C.L ^ 0 := fun y hy => by
      have hex : ∀ z ∈ DomainSeq.plaqCornerSites 0 hk.le (u, μ, ν), ∃ u, z = (C.cells 0 hk.le).centre u := fun z hz => by
        simp only [DomainSeq.plaqCornerSites, Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl | rfl | rfl <;> exact ⟨_, rfl⟩
      obtain ⟨u, rfl⟩ := hex x hx
      obtain ⟨v, rfl⟩ := hex y hy
      have h1 := DomainSeq.touch_of_mem_plaqCornerSites hp hx hy
      exact (Scales.dinf_centre_cells hk.le u v).trans_le ((Nat.mul_le_mul_left _ h1).trans_eq (mul_one _))
    have hM₂R : C.L ^ 0 ≤ C.M₂ * C.R 0 * C.L ^ 0 := Nat.le_mul_of_pos_left _ (Nat.mul_pos (pow_pos C.L_pos _) (by omega))
    have hcor : DomainSeq.plaqCornerSites 0 hk.le (u, μ, ν) ⊆ cubeSupport C 0 hk.le ((C.s 0 hk.le).cubeOf x) 1 := fun y hy => by
      by_contra hn
      have h1 := distGE_unionSites_enlargeIter (C.m 0 hk.le) (refine (C.m 0 hk.le) (C.s 0 hk.le) {(C.s 0 hk.le).cubeOf x}) 0 1 x
        (sites_subset_cubeSupport 0 hk.le _ 0 (mem_sites_cubeOf x)) y (Finset.mem_compl.2 hn)
      have h2 := hdist y hy
      have h3 : 0 < C.L ^ 0 := pow_pos C.L_pos _
      rw [C.m_side, one_mul] at h1
      omega
    exact CubeTestParams.plaqDev_le_of_plaquetteTest_le hnum.eMc_le_eM₂ hM₁ hR20 ENNReal.toReal_nonneg ha₀ hc
      ((hO.plaquetteTest_le 0 hk ℓ σ Vn hnum hT _ (mem_inner.2 (hEU x hxE))).trans_eq hεR) hcor
  | @operation n ℓ f ρ hLR ih =>
    obtain ⟨⟨V', hV', -, hVV⟩, -⟩ := hV
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · obtain ⟨y, -, hy⟩ := h1
      have h3 : y ∈ f.stepSets 1 := hy
      rw [f.stepSets_of_lt Nat.zero_lt_one] at h3
      exact absurd h3 (Finset.notMem_empty _)
    have hρ : ∀ {y}, y ∉ (ℓ.rLabel ρ hLR).Ω 1 → y ∉ ρ.shrunkRegion := fun hy h => hy (by
      rw [rLabel_Ω_of_le _ _ hn]
      exact Finset.mem_union_right _ (ρ.shrunkRegion_subset_region h))
    have he : plaqDev (V 0) (u, μ, ν) = plaqDev (V' 0) (u, μ, ν) := plaqDev_congr (eqOnBondsIn_toConfig_iff.2 fun b hb => by
      have h3 := h2 _ (DomainSeq.centre_mem_plaqCornerSites_of_mem (Nat.zero_le C.k) (mem_bondsIn.1 hb).1)
      have h4 := h2 _ (DomainSeq.centre_mem_plaqCornerSites_of_mem (Nat.zero_le C.k) (mem_bondsIn.1 hb).2)
      exact hVV 0 (Nat.zero_le _) b (Finset.mem_sdiff.2 ⟨(ℓ.rLabel ρ hLR).toDomainSeq.mem_layerBonds_zero.2 ⟨h3, h4⟩, fun h => (Scales.mem_bondsMeeting.1 h).elim (hρ h3) (hρ h4)⟩))
    rw [he]
    exact ih hV' h1 fun y hy h => h2 y hy (ℓ.Ω_subset_rLabel_Ω ρ hLR 1 h)

end Label

end WilsonLoop

end CoreLean

end
