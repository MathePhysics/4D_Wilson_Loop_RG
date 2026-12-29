module

public import CoreLean.WilsonLoop.Core.BoxFreeBonds
public import CoreLean.WilsonLoop.Core.OldRegionCollar
public import CoreLean.WilsonLoop.Core.PreparatoryTests
public import CoreLean.WilsonLoop.Core.StepNumbersAdmissible
public import CoreLean.WilsonLoop.Core.TreatedMeasureMass

/-!
# The mass of a treated component at small couplings — `lem:component-cost`

The paragraph "The mass `m_X`" of the proof of `lem:component-cost` (Core,
`Continuum Limit Drafts/BALABAN_CORE.tex`): `log m_X ≤ C ℓ_n^{4r} N` for small `γ`, with
`ℓ_n = log ĝ_n⁻²` and the depth `N` of `X`.

## Main statements

* `Label.IsSmallOld.card_pointsIn_inter_Z_le`, `Label.IsSmallOld.card_bondsMeeting_le`: the numbers
  of the points and of the bonds of `T^{(j)}` and `T^{(j+1)}` in `Z_{j+1} ∩ X`.
* `Label.IsSmallOld.card_componentOuterBonds_le`: `#𝖡^out_{Z_{j+1} ∩ X} ≤ 8 (100 L M R_{h+1})⁴` for
  `h ≤ j < n`.
* `Label.IsSmallOld.exists_eventually_treatedMass_le`: **`m_X ≤ exp(C ℓ_n^{4r} N)`**.

## Implementation notes

* **Only the outer bonds are counted.**  The Core bounds the mass of the box by `C^{𝖽 #𝐁₀}` and
  counts the bonds of the box and of the stages as well.  Here the box and the stages have at most
  the mass one (`Label.IsSmallOld.treatedMass_le`).
* **The radii.**  The bonds of the step `j + 1` lie in a cube of the side `100 M R_{j+1} a_{j+1}`,
  `R_{j+1} ≤ R_{h+1}`, and `R_{h+1} ≤ L R_n` at small couplings, so that the bound has the number
  `ℓ_n` of the last order without a comparison of the numbers `ℓ_j`.

## References

* Core, `lem:component-cost` ("The mass `m_X`"), `prop:lumped-real`, `def:treated-components`,
  `lem:component-sizes`, `def:admissible`.
-/

@[expose] public section

open Filter Finset

open scoped ENNReal Topology

noncomputable section

namespace CoreLean.WilsonLoop.Label.IsSmallOld

open GaugeGroup

section Counts

variable {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : OperationParams}
  {X : Finset (C.pi n ℓ.ord_le).Idx} (hX : ℓ.IsSmallOld P X) {j : ℕ} (hhj : P.oldOrder n ≤ j)
  (hj : j < n)

include hX hhj hj

/-- **The number of the points of a stage** (Core, `lem:component-cost`): for `h ≤ j < n` and
`i ∈ {j, j + 1}` the set `Z_{j+1} ∩ X`, which lies in a cube of the side `100 M R_{j+1} a_{j+1}`,
has at most `(100 L M R_{h+1})⁴` points of `T^{(i)}`. -/
theorem card_pointsIn_inter_Z_le {i : ℕ} (hi : i ≤ C.k) (hji : j ≤ i) (hij : i ≤ j + 1) :
    (#((C.cells i hi).pointsIn (ℓ.Z (j + 1) ∩ (C.pi n ℓ.ord_le).unionSites X)) : ℝ) ≤
      (100 * (C.L * C.M * C.R (P.oldOrder n + 1)) : ℝ) ^ 4 := by
  have hU : (C.cells i hi).IsUnion (ℓ.Z (j + 1) ∩ (C.pi n ℓ.ord_le).unionSites X) := by
    rw [hX.Z_inter j hhj hj]
    exact (isUnion_oldNbhd hj 10).of_dvd ((C.cells_side_dvd_r hi).trans
      (C.r_side_dvd_r_of_le hij _))
  exact_mod_cast (hX.inCube_inter (j + 1) (by omega) hj).card_pointsIn_le hi hU
    (Nat.succ_le_succ hhj) (Nat.succ_le_succ hji)

/-- **The number of the bonds of a stage** (Core, `lem:component-cost`): for `h ≤ j < n` and
`i ∈ {j, j + 1}` at most `8 (100 L M R_{h+1})⁴` bonds of `T^{(i)}` have an end in a given subset of
`Z_{j+1} ∩ X`. -/
theorem card_bondsMeeting_le {i : ℕ} (hi : i ≤ C.k) (hji : j ≤ i) (hij : i ≤ j + 1)
    {A : Finset (Site C.size)} (hA : A ⊆ ℓ.Z (j + 1) ∩ (C.pi n ℓ.ord_le).unionSites X) :
    (#(C.bondsMeeting i hi A) : ℝ) ≤
      8 * (100 * (C.L * C.M * C.R (P.oldOrder n + 1)) : ℝ) ^ 4 := by
  have h : #(C.bondsMeeting i hi A) ≤ 8 * #((C.cells i hi).pointsIn
      (ℓ.Z (j + 1) ∩ (C.pi n ℓ.ord_le).unionSites X)) :=
    (card_le_card (Scales.bondsMeeting_mono hA)).trans (Scales.card_bondsMeeting_le hi _)
  refine le_trans (by exact_mod_cast h) (mul_le_mul_of_nonneg_left
    (hX.card_pointsIn_inter_Z_le hhj hj hi hji hij) (by norm_num))

/-- **The number of the bonds of an outer variable** (Core, `lem:component-cost`, "The mass `m_X`"):
for `h ≤ j < n` the set `𝖡^out_{Z_{j+1} ∩ X}` has at most `8 (100 L M R_{h+1})⁴` bonds, as
`Z_{j+1} ∩ X` lies in a cube of the side `100 M R_{j+1} a_{j+1}`. -/
theorem card_componentOuterBonds_le : (#(ℓ.componentOuterBonds X j hj) : ℝ) ≤
    8 * (100 * (C.L * C.M * C.R (P.oldOrder n + 1)) : ℝ) ^ 4 :=
  le_trans (by exact_mod_cast card_le_card inter_subset_right)
    (hX.card_bondsMeeting_le hhj hj (hj.trans_le ℓ.ord_le).le le_rfl (Nat.le_succ _) Subset.rfl)

end Counts

variable {N : ℕ} {G : GaugeGroup N} [CompactSpace G.carrier]

/-- **The mass `m_X` at small couplings** (Core, `lem:component-cost`, "The mass `m_X`"):
`log m_X ≤ C ℓ_n^{4r} N` with `ℓ_n = log ĝ_n⁻²`, for `γ` small.

The number `C` depends on the group, the blocking factor `L`, the block size `M` and the number `γ₀`
of the weights of the outer variables only: it is chosen before the constants `a` of
`def:admissible`, the bound `γ` of the couplings, the system with its torus, the order `n`, the
depth `N`, the label and the component.  The box and the stages contribute a factor of at most one,
and only the bonds of the outer variables are counted. -/
theorem exists_eventually_treatedMass_le (hG : G.LieInput) {L : ℕ} (hL : 1 < L) (M : ℕ) {γ₀ : ℝ}
    (hγ₀ : 0 < γ₀) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a : AdmissibleConstants, ∀ᶠ γ in 𝓝[>] (0 : ℝ),
      ∀ ⦃S : ParameterSystem⦄ ⦃ĝ : ℕ → ℝ⦄, S.IsAdmissible a ĝ → ĝ S.k ≤ γ → S.L = L → S.M = M →
      ∀ (hL₂₈ : 28 ≤ S.L) (𝔫 : StageNumbers S.toCubeSystem G) {n : ℕ}
        {ℓ : Label S.toCubeSystem n} {P : ROperationParams} {X : Finset (S.pi n ℓ.ord_le).Idx}
        (hX : ℓ.IsSmallOld P.toOperationParams X) (t : ℕ → ℝ≥0∞) (R : SignedPerm (Fin 4)),
      𝔫.HasSystemNumbers n → P.depth = S.depth a ĝ n → (∀ i ≤ n, P.δ' i = a.opThreshold ĝ i) →
      hX.treatedMass hL₂₈ 𝔫 t R γ₀ ≤
        ENNReal.ofReal (Real.exp (C * Real.log (ĝ n ^ (-2 : ℤ)) ^ (4 * a.r) * P.depth)) := by
  have hb : 0 < √(8 * Real.pi / γ₀) := Real.sqrt_pos.2 (by positivity)
  refine ⟨|Real.log √(8 * Real.pi / γ₀)| * (Module.finrank ℝ (LieSpace hG) *
    (8 * (100 * (L ^ 3 * M)) ^ 4)), by positivity, fun a ↦ ?_⟩
  filter_upwards [a.eventually_R_le_sq_mul_log_rpow hL,
    a.eventually_forall_log_ref (eventually_ge_atTop 1),
    a.eventually_forall_ref ((tendsto_couplingThreshold a.A₁ a.p₁).eventually
      (ge_mem_nhds one_half_pos))] with γ hR hx hδ S ĝ h hg hSL hSM hL₂₈ 𝔫 n ℓ P X hX t R h𝔫 hN hδ'
  have hn := ℓ.ord_le
  have hlt (m : ℕ) (hm : m < P.depth) := hX.isActive.oldOrder_add_lt hm
  obtain ⟨x, hx'⟩ : ∃ x, x = Real.log (ĝ n ^ (-2 : ℤ)) := ⟨_, rfl⟩
  have hx₁ : 1 ≤ x := hx' ▸ hx h hg n hn
  have hRh : (S.R (P.oldOrder n + 1) : ℝ) ≤ L ^ 2 * x ^ a.r := by
    rw [hx', OperationParams.oldOrder, hN]
    exact hR h hg hSL n hn _ (by have := hX.oldOrder_lt; rwa [OperationParams.oldOrder, hN] at this)
      (Nat.lt_succ_self _)
  -- the number of the bonds
  have hcard : ((∑ m : Fin P.depth, #(ℓ.componentOuterBonds X (P.oldOrder n + m)
      (hlt m m.2)) : ℕ) : ℝ) ≤ 8 * (100 * (L ^ 3 * M)) ^ 4 * x ^ (4 * a.r) * P.depth := by
    have hpow : x ^ (4 * a.r) = (x ^ a.r) ^ 4 := by
      rw [← Real.rpow_mul_natCast (by positivity), mul_comm]
      norm_num
    push_cast
    refine (sum_le_card_nsmul _ _ _ fun (m : Fin P.depth) _ ↦
      hX.card_componentOuterBonds_le (Nat.le_add_right _ _) (hlt m m.2)).trans ?_
    rw [card_univ, Fintype.card_fin, nsmul_eq_mul, hSL, hSM, mul_comm (P.depth : ℝ), hpow]
    refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
    calc 8 * (100 * (L * M * S.R (P.oldOrder n + 1)) : ℝ) ^ 4
        ≤ 8 * (100 * (L * M * (L ^ 2 * x ^ a.r))) ^ 4 := by gcongr
      _ = _ := by ring
  refine (hX.treatedMass_le hL₂₈ 𝔫 t R hγ₀ (fun m hm ↦ ?_) fun m hm ↦ ?_).trans
    (ENNReal.ofReal_le_ofReal ?_)
  · rw [h𝔫.g_eq _ (hlt m hm).le]
    exact h.coupling_pos ((hlt m hm).le.trans hn)
  · rw [hδ' _ (hlt m hm).le]
    exact hδ h hg _ ((hlt m hm).le.trans hn)
  calc _ ≤ Real.exp |Real.log √(8 * Real.pi / γ₀)| ^ (Module.finrank ℝ (LieSpace hG) *
        ∑ m : Fin P.depth, #(ℓ.componentOuterBonds X (P.oldOrder n + m) (hlt m m.2))) := by
        gcongr
        exact (Real.exp_log hb).symm.le.trans (Real.exp_le_exp.2 (le_abs_self _))
    _ ≤ _ := by
      rw [← Real.exp_nat_mul, ← hx']
      refine Real.exp_le_exp.2 ?_
      rw [Nat.cast_mul, mul_comm]
      calc _ ≤ |Real.log √(8 * Real.pi / γ₀)| * (Module.finrank ℝ (LieSpace hG) *
            (8 * (100 * (L ^ 3 * M)) ^ 4 * x ^ (4 * a.r) * P.depth)) := by gcongr
        _ = _ := by ring

end CoreLean.WilsonLoop.Label.IsSmallOld
