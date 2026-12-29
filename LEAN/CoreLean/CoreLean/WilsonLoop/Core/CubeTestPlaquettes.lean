module

public import CoreLean.WilsonLoop.Core.AveragePlaquettes
public import CoreLean.WilsonLoop.Core.CellCentreDistance
public import CoreLean.WilsonLoop.Core.CubeLayers
public import CoreLean.WilsonLoop.Core.CubeSystemSides
public import CoreLean.WilsonLoop.Core.CubeTest
public import CoreLean.WilsonLoop.Core.LocalisedSequenceCollar
public import CoreLean.WilsonLoop.Core.MinimalSequenceDepth
public import CoreLean.WilsonLoop.Core.RegularAveragesUniform
public import CoreLean.WilsonLoop.Core.StepInnerOuter

@[expose] public section

/-!
# The plaquettes of a field at which the test of a cube passes

Where the plaquette test `f_□(V_j)` of a cube `□` of `𝗌_j` is at most `a`, the plaquettes of `V_j`
in `□^∼` are at most `2a` (Core, the first paragraph of the proof of `lem:old-tests`(i)): the field
is the average of the order `j` of a minimiser of the cube, whose plaquettes in `□^∼` are at most `a
(a₀/a_j)²`. No smallness of `a` is needed, since the plaquettes of the minimiser are at most `a^v_0
(a₀/a_j)²` as well.

* `cubeSupport_one_subset_cubeSeq_Ω`: `□^∼` lies in the last domain of the minimal sequence of
  `□^{∼4}`.
* `plaqDev_le_of_cubeTest_le`: the bound of the plaquettes.
-/

open Finset

open scoped ENNReal NNReal Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

namespace WilsonLoop

open Cubes CubeGrid

variable {N : ℕ} {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ} {C : CubeSystem} {hr : G.IsLogRadius r} {eMc M₁ : ℕ} {heMc : eMc ≤ C.mT} {j : ℕ}
  {hj : j ≤ C.k} {c : (C.s j hj).Idx} {hG : G.LieInput} {a₀v a₁v : ℝ}

/-- **`□^∼` lies in the last domain of the minimal sequence of `□^{∼4}`** (Core, the remark after `def:minimal-sequence`). -/
theorem cubeSupport_one_subset_cubeSeq_Ω (hM₂ : eMc ≤ C.eM₂) (hM₁ : M₁ ≤ C.L ^ eMc) (hR : 20 ≤ C.R j) :
    cubeSupport C j hj c 1 ⊆ (cubeSeq C eMc M₁ heMc j hj c).Ω j := by
  rw [cubeSeq, minimalSeq_Ω_of_le le_rfl]
  obtain rfl | hj0 := Nat.eq_zero_or_pos j
  · rw [minimalDomain_zero]
    exact subset_univ _
  have hfit : eMc + j ≤ C.mT + C.k := by omega
  refine subset_minimalDomain_of_distGE_two_mul hM₁ hfit ((distGE_unionSites_enlargeIter (C.m j hj) _ 1 3).symm.mono ?_ Subset.rfl Subset.rfl)
  have h1 : C.L ^ eMc ≤ C.M₂ := Nat.pow_le_pow_right C.L_pos hM₂
  have h3 := C.three_le_L
  rw [C.m_side]
  have h4 : C.L * C.L ^ (j - 1) = C.L ^ j := by rw [← pow_succ', Nat.sub_add_cancel hj0]
  calc 2 * (27 + C.L) * C.L ^ eMc * C.L ^ (j - 1) ≤ 20 * C.L * C.M₂ * C.L ^ (j - 1) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul (by omega) h1)
    _ = C.M₂ * 20 * (C.L * C.L ^ (j - 1)) := by ring
    _ ≤ C.M₂ * C.R j * C.L ^ j := by rw [h4]; exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hR)
    _ ≤ 3 * (C.M₂ * C.R j * C.L ^ j) := Nat.le_mul_of_pos_left _ (by norm_num)

/-- **The plaquettes in `□^∼` of a field at which the test of the cube `□` is at most `a` are at most `2a`.** -/
theorem plaqDev_le_of_cubeTest_le [NeZero N] (hM₂ : eMc ≤ C.eM₂) (hM₁ : M₁ ≤ C.L ^ eMc) (hR : 20 ≤ C.R j) {V : GField G (C.cellNum j)} {a : ℝ}
    (ha : 0 ≤ a) (ha₀ : 0 ≤ a₀v) (hc : a₀v ≤ regAvgSmallConst G r C.L) (h : cubeTest C hr eMc M₁ heMc j hj c hG a₀v a₁v V ≤ ENNReal.ofReal a)
    {p : Site (C.cellNum j) × Fin 4 × Fin 4} (hp : DomainSeq.plaqCornerSites j hj p ⊆ cubeSupport C j hj c 1) : (plaqDev V p : ℝ) ≤ 2 * a := by
  -- a minimiser of the cube, whose plaquettes in `□^∼` are at most `a (a₀/a_j)²`
  obtain ⟨hreg, hne⟩ := isRegularCubeData_of_cubeTest_ne_top (h.trans_lt ENNReal.ofReal_lt_top).ne
  obtain ⟨U, hU⟩ := (SetRel.fiberArgmin_nonempty_iff (isClosed_cubeGraph C hr eMc M₁ heMc j hj c hG a₀v)
    (continuous_coe_real_ereal.comp SupportField.continuous_action).lowerSemicontinuous).2 hne
  have h1 := (cubeTestValue_le_cubeTest hreg hU).trans h
  rw [cubeTestValue, CubeSystem.plaqTestValue, ENNReal.ofReal_le_ofReal_iff ha, CubeSystem.plaqValue] at h1
  set B := (cubeData C hr j hj V).background with hB
  have hs : 0 < C.spacing j / C.spacing 0 := div_pos (C.spacing_pos _) (C.spacing_pos _)
  have hs' : (C.spacing 0 / C.spacing j) ^ 2 * (C.spacing j / C.spacing 0) ^ 2 = 1 := by
    rw [← mul_pow, div_mul_div_cancel₀ (C.spacing_pos j).ne', div_self (C.spacing_pos 0).ne', one_pow]
  have h41 := cubeSupport_one_subset_four C j hj c
  have hΩ := cubeSupport_one_subset_cubeSeq_Ω (heMc := heMc) (c := c) hM₂ hM₁ hR
  have h2 : ∀ x ν ρ, plaqCorners x ν ρ ⊆ cubeSupport C j hj c 1 →
      (plaqDev (U.extend B) (x, ν, ρ) : ℝ) ≤ min a a₀v * (C.spacing 0 / C.spacing j) ^ 2 := fun x ν ρ hx => by
    rw [min_mul_of_nonneg _ _ (sq_nonneg _)]
    refine le_min ?_ (plaqDev_extend_le_of_mem_regularFields _ hG ha₀ hU.1.1.1 B hj (subset_inter (hx.trans h41) (hx.trans hΩ)))
    refine plaqDev_le_of_forall_mem_plaquettesIn (by positivity) (fun q hq => ?_) hx
    rw [U.plaqSup_congr (cubeSupport_one_subset_four C j hj c) B] at h1
    have h3 : (plaqDev (U.extend B) q : ℝ) ≤ ((plaquettesIn (cubeSupport C j hj c 1)).sup (plaqDev (U.extend B)) : ℝ≥0) :=
      NNReal.coe_le_coe.2 (Finset.le_sup hq)
    calc (plaqDev (U.extend B) q : ℝ) = (C.spacing 0 / C.spacing j) ^ 2 * ((C.spacing j / C.spacing 0) ^ 2 * plaqDev (U.extend B) q) := by
          rw [← mul_assoc, hs', one_mul]
      _ ≤ (C.spacing 0 / C.spacing j) ^ 2 * a := mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left h3 (sq_nonneg _)).trans h1) (sq_nonneg _)
      _ = _ := mul_comm _ _
  have h4 := plaqDev_fieldAverage_le_two_mul_of_cells C.toScales hr hj (isUnion_cubeSupport C j hj c 1) le_rfl (le_min ha ha₀) ((min_le_right _ _).trans hc) h2 p hp
  -- the average of the minimiser is the field
  have h5 : plaqDev (fieldAverage C.toScales hr j hj (U.extend B)) p = plaqDev V p := by
    refine plaqDev_congr (eqOnBondsIn_toConfig_iff.2 fun b hb => ?_)
    obtain ⟨hb1, hb2⟩ := mem_bondsIn.1 hb
    have hc1 := hp (DomainSeq.centre_mem_plaqCornerSites_of_mem hj hb1)
    have hc2 := hp (DomainSeq.centre_mem_plaqCornerSites_of_mem hj hb2)
    refine (hU.1.1.2 j hj b ?_ (h41 hc1) (h41 hc2)).trans (congrFun (congrFun (cubeData_self C hr hj V) b.1) b.2)
    refine (DomainSeq.mem_layerBonds _).2 ⟨.inl (hΩ hc1), ?_, ?_⟩ <;>
    · rw [cubeSeq_Ω_succ]
      exact notMem_empty _
  rw [h5] at h4
  exact h4.trans (mul_le_mul_of_nonneg_left (min_le_left _ _) zero_le_two)

end WilsonLoop

end CoreLean

end
