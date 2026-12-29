module

public import CoreLean.WilsonLoop.Core.LabelDataOrdersSum
public import CoreLean.WilsonLoop.Core.TreatedMeasureMassBound

/-!
# The constants of the stages of a treated component — `lem:component-cost`

The paragraph "The stages and the box" of the proof of `lem:component-cost` (Core,
`Continuum Limit Drafts/BALABAN_CORE.tex`) for the terms of `𝖦_X` of `def:left-behind`(K6) other
than the gauge action: for every stage `j = h + m`, `0 ≤ m < N`, the logarithm of the Jacobian, the
constant `3 𝖽 log L` for each outer central bond, and `-(L⁴ - 1) #𝖯_j log z_j`.  Their sum is at
most `C ℓ_n^{4r+1} N` for small `γ`.

## Main statements

* `IsHaarDensityRadius.abs_log_haarDensity_le`: `|log σ(X)| ≤ |log σ₀| + log 2` for `‖X‖ ≤ r_σ`.
* `norm_logFluctJacobianAt_le`, `Label.IsSmallOld.norm_pairStageLogJacobian_le`: the logarithm of
  the Jacobian of a stage is at most a constant for each bond.
* `Label.IsSmallOld.exists_eventually_norm_sum_stage_le`: **the bound of the terms of `𝖦_X`** other
  than the gauge action.

## Implementation notes

* **The data.**  The bound of the logarithm of the Jacobian holds at all data of the last stage,
  real or not, as `|𝗓_c| ≤ 𝖽/3` holds at every configuration (`norm_jacobianTerm_le`).  Of the
  coordinates `g_j B_j` only the bound `δ'_j` is used, which holds on the support of the measure of
  the component.
* **The outer central bonds.**  The set `𝖼_out^{(j)}` has no definition in the library.  In (K6) the
  constant `z^{(j)}_{out,0}(X)` is the product of `L^{3𝖽}` over the bonds of `𝖼_out^{(j)}` with an
  end in `X ∖ Λ_{j+1} = Z_{j+1} ∩ X`.  These are bonds of `T^{(j+1)}` with an end in `Z_{j+1} ∩ X`,
  and the bound is stated for every set of such bonds.
* **The counts.**  All the bonds and points of the stage `j` lie at `Z_{j+1} ∩ X`, in a cube of the
  side `100 M R_{j+1} a_{j+1}`.
* The number `C` is chosen before the constants `a` of `def:admissible`.

## References

* Core, `lem:component-cost` ("The stages and the box"), `def:component-cost`,
  `def:left-behind`(K6), `lem:jacobian-factor`(ii), `lem:gauge-fixing-weight`(i),
  `def:preparatory-tests`, `def:treated-components`.
-/

@[expose] public section

open Filter Finset Module

open scoped Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean.WilsonLoop

open GaugeGroup

variable {N : ℕ} {G : GaugeGroup N} [CompactSpace G.carrier]

/-! ### The logarithm of the Jacobian of a stage -/

/-- **`|log σ(X)| ≤ |log σ₀| + log 2`** for `‖X‖ ≤ r_σ` (Core, `lem:gauge-fixing-weight`(i), after
`lem:haar-density`). -/
theorem IsHaarDensityRadius.abs_log_haarDensity_le {hG : G.LieInput} {r : ℝ}
    (hr : IsHaarDensityRadius hG r) {X : LieSpace hG} (hX : ‖LieSpace.val X‖ ≤ r) :
    |Real.log (haarDensity hG X)| ≤ |Real.log (haarDensityZero hG)| + Real.log 2 := by
  have hσ₀ := haarDensityZero_pos hG
  have h₁ := Real.log_le_log (half_pos hσ₀) (hr.half_le X hX)
  have h₂ := Real.log_le_log ((half_pos hσ₀).trans_le (hr.half_le X hX)) (hr.le_two_mul X hX)
  rw [Real.log_div hσ₀.ne' two_ne_zero] at h₁
  rw [Real.log_mul two_ne_zero hσ₀.ne'] at h₂
  rw [abs_le]
  constructor
  · linarith [neg_abs_le (Real.log (haarDensityZero hG))]
  · linarith [le_abs_self (Real.log (haarDensityZero hG))]

/-- **The logarithm of the Jacobian of `thm:fluctuation-coordinates`** is at most a constant for
each bond (Core, `lem:component-cost`, "The stages and the box"), at every configuration:
`log σ(B_b)` for the bonds `b` of the coordinates `‖B_b‖ ≤ r_σ`, and `3𝖽 log L` and `|𝗓_c| ≤ 𝖽/3`
for the coarse bonds `c`. -/
theorem norm_logFluctJacobianAt_le {hG : G.LieInput} {L k : ℕ} [NeZero (L * k)] (r : ℝ) {rσ : ℝ}
    (hrσ : IsHaarDensityRadius hG rσ) (T : CoordinateSets L k) {B : T.starBonds → LieSpace hG}
    (hB : ∀ s, ‖LieSpace.val (B s)‖ ≤ rσ) (U : Config N (L * k)) :
    ‖logFluctJacobianAt hG r T B U‖ ≤
      #T.starBonds * (|Real.log (haarDensityZero hG)| + Real.log 2) +
        #T.coarse * (finrank ℝ (LieSpace hG) * (3 * Real.log L + 1 / 3)) := by
  have h₁ : |∑ s, Real.log (haarDensity hG (B s))| ≤
      #T.starBonds * (|Real.log (haarDensityZero hG)| + Real.log 2) := by
    refine (abs_sum_le_sum_abs _ _).trans
      ((sum_le_card_nsmul _ _ _ fun s _ ↦ hrσ.abs_log_haarDensity_le (hB s)).trans_eq ?_)
    rw [card_univ, Fintype.card_coe, nsmul_eq_mul]
  have h₂ : ‖∑ c ∈ T.coarse, jacobianTerm hG r L U c‖ ≤
      #T.coarse * (finrank ℝ (LieSpace hG) / 3) := by
    refine (norm_sum_le_of_le _ fun c _ ↦ norm_jacobianTerm_le hG).trans_eq ?_
    rw [sum_const, nsmul_eq_mul]
  have hL := Real.log_natCast_nonneg L
  have h₃ : |3 * finrank ℝ (LieSpace hG) * #T.coarse * Real.log L| =
      3 * finrank ℝ (LieSpace hG) * #T.coarse * Real.log L := abs_of_nonneg (by positivity)
  rw [logFluctJacobianAt]
  refine (norm_add_le _ _).trans ?_
  rw [Complex.norm_real, Real.norm_eq_abs]
  linarith [abs_add_le (∑ s, Real.log (haarDensity hG (B s)))
    (3 * finrank ℝ (LieSpace hG) * #T.coarse * Real.log L)]

namespace Label.IsSmallOld

section Counts

variable {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : OperationParams}
  {X : Finset (C.pi n ℓ.ord_le).Idx}

/-- The domain `D_j` of a stage lies in `Z_{j+1} ∩ X` (Core, `def:successive-sequences`,
`eq:old-component`). -/
theorem stageDomain_subset_inter (hX : ℓ.IsSmallOld P X) {j : ℕ} (hhj : P.oldOrder n ≤ j)
    (hj : j < n) :
    ℓ.stageDomain P X j ⊆ ℓ.Z (j + 1) ∩ (C.pi n ℓ.ord_le).unionSites X := by
  rw [hX.Z_inter j hhj hj]
  exact (hX.stageDomain_subset_oldNbhd j).trans (oldNbhd_mono (by norm_num))

/-- **The number of the bonds `D*_j` of the coordinates of a stage** (Core, `lem:component-cost`,
"The stages and the box"), as bonds of the unit lattice. -/
theorem card_starBonds_le (hX : ℓ.IsSmallOld P X) {j : ℕ} (hhj : P.oldOrder n ≤ j) (hj : j < n) :
    (#(ℓ.stageCoordinateSets P X j hj).starBonds : ℝ) ≤
      8 * (100 * (C.L * C.M * C.R (P.oldOrder n + 1)) : ℝ) ^ 4 := by
  rw [starBonds_stageCoordinateSets, card_map]
  refine le_trans ?_ (hX.card_bondsMeeting_le hhj hj (hj.trans_le ℓ.ord_le).le le_rfl
    (Nat.le_succ _) (hX.stageDomain_subset_inter hhj hj))
  exact_mod_cast card_le_card ((stageStarBonds_subset j hj).trans sdiff_subset)

/-- The number of the coarse bonds `𝖼(D_j)` of a stage (Core, `lem:component-cost`). -/
theorem card_coarse_le (hX : ℓ.IsSmallOld P X) {j : ℕ} (hhj : P.oldOrder n ≤ j) (hj : j < n) :
    (#(ℓ.stageCoordinateSets P X j hj).coarse : ℝ) ≤
      8 * (100 * (C.L * C.M * C.R (P.oldOrder n + 1)) : ℝ) ^ 4 := by
  refine le_trans ?_ (hX.card_bondsMeeting_le hhj hj (hj.trans_le ℓ.ord_le) (Nat.le_succ _) le_rfl
    (hX.stageDomain_subset_inter hhj hj))
  exact_mod_cast card_le_card sdiff_subset

/-- **The logarithm of the Jacobian of a stage** (Core, `def:left-behind`(K6),
`lem:component-cost`): a constant for each bond, at all data `V` of the last stage and all scaled
coordinates `g_j B_j` within `r_σ`. -/
theorem norm_pairStageLogJacobian_le [NeZero N] (hX : ℓ.IsSmallOld P X) (hL : 28 ≤ C.L)
    (𝔫 : StageNumbers C G) (Z : ℓ.RealCentre P X 𝔫.cubeTest.hG)
    (B : ℓ.StageCoordinates P X 𝔫.cubeTest.hG) (V : ComplexData N C.toScales) (m : Fin P.depth)
    {rσ : ℝ} (hrσ : IsHaarDensityRadius 𝔫.cubeTest.hG rσ)
    (hB : ∀ s, ‖LieSpace.val (B m (hX.isActive.oldOrder_add_lt m.2) s)‖ ≤ rσ) :
    ‖hX.pairStageLogJacobian hL 𝔫 Z B V m‖ ≤
      (|Real.log (haarDensityZero 𝔫.cubeTest.hG)| + Real.log 2 +
        finrank ℝ (LieSpace 𝔫.cubeTest.hG) * (3 * Real.log C.L + 1 / 3)) *
          (8 * (100 * (C.L * C.M * C.R (P.oldOrder n + 1)) : ℝ) ^ 4) := by
  have hm := hX.isActive.oldOrder_add_lt m.2
  have hlog := Real.log_natCast_nonneg C.L
  have hlog₂ := Real.log_nonneg one_le_two
  refine (norm_logFluctJacobianAt_le _ hrσ _ hB _).trans ?_
  rw [add_mul, mul_comm (|_| + _), mul_comm (_ * (_ + _))]
  gcongr
  · exact hX.card_starBonds_le (Nat.le_add_right _ _) hm
  · exact hX.card_coarse_le (Nat.le_add_right _ _) hm

end Counts

/-! ### The sum over the stages at small couplings -/

/-- **The terms of `𝖦_X` other than the gauge action** (Core, `lem:component-cost`, "The stages and
the box", `def:left-behind`(K6)): for `γ` small their sum over the stages is at most
`C ℓ_n^{4r+1} N`, with `ℓ_n = log ĝ_n⁻²` and the depth `N`.  They are the logarithm of the Jacobian,
`log z^{(j)}_{out,0}(X) = 3 𝖽 log L #𝖼`, for a set `𝖼` of bonds of `T^{(j+1)}` with an end in
`Z_{j+1} ∩ X`, and `-(L⁴ - 1) #𝖯_j log z(g_j, ε_j)`.  The coordinates `g_j B_j` are within
`δ'_j`, as on the support of the measure of the component.

The number `C` depends on the group, `L` and `M` only: it is chosen before the constants `a` of
`def:admissible`, the bound `γ` of the couplings, the system with its torus, the order `n`, the
label, the component and the fields. -/
theorem exists_eventually_norm_sum_stage_le [NeZero N] (hG : G.LieInput) {L : ℕ} (hL : 1 < L)
    (M : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a : AdmissibleConstants, ∀ᶠ γ in 𝓝[>] (0 : ℝ),
      ∀ ⦃S : ParameterSystem⦄ ⦃ĝ : ℕ → ℝ⦄, S.IsAdmissible a ĝ → ĝ S.k ≤ γ → S.L = L → S.M = M →
      ∀ (hL₂₈ : 28 ≤ S.L) (𝔫 : StageNumbers S.toCubeSystem G) {n : ℕ}
        {ℓ : Label S.toCubeSystem n} {P : OperationParams} {X : Finset (S.pi n ℓ.ord_le).Idx}
        (hX : ℓ.IsSmallOld P X) (Z : ℓ.RealCentre P X 𝔫.cubeTest.hG)
        (B : ℓ.StageCoordinates P X 𝔫.cubeTest.hG) (V : ComplexData N S.toScales)
        (c : ∀ m : Fin P.depth, Finset (Fin 4 × Site (S.cellNum (P.oldOrder n + m + 1)))),
      P.depth = S.depth a ĝ n →
      (∀ m hm s, ‖LieSpace.val (B m hm s)‖ ≤ a.opThreshold ĝ (P.oldOrder n + m)) →
      (∀ m : Fin P.depth, c m ⊆ S.bondsMeeting (P.oldOrder n + m + 1)
        ((hX.isActive.oldOrder_add_lt m.2).trans_le ℓ.ord_le)
        (ℓ.Z (P.oldOrder n + m + 1) ∩ (S.pi n ℓ.ord_le).unionSites X)) →
      ‖∑ m : Fin P.depth, (hX.pairStageLogJacobian hL₂₈ 𝔫 Z B V m +
          ((3 * finrank ℝ (LieSpace hG) * Real.log S.L * #(c m) -
            (S.L ^ 4 - 1 : ℕ) * #(ℓ.stageGaugePoints P X (P.oldOrder n + m)
              (hX.isActive.oldOrder_add_lt m.2)) *
              Real.log (gaugeNormalisation G (S.coupling (P.oldOrder n + m))
                (S.ε (P.oldOrder n + m))) : ℝ) : ℂ))‖ ≤
        C * Real.log (ĝ n ^ (-2 : ℤ)) ^ (4 * a.r + 1) * P.depth := by
  obtain ⟨rσ, hrσ⟩ := exists_isHaarDensityRadius hG
  obtain ⟨Cz, hCz, hz⟩ := exists_eventually_abs_log_gaugeNormalisation_le hG
  set d : ℝ := ((finrank ℝ (LieSpace hG) : ℕ) : ℝ) with hd
  set J : ℝ := |Real.log (haarDensityZero hG)| + Real.log 2 + d * (3 * Real.log L + 1 / 3) with hJ
  have hlogL := Real.log_natCast_nonneg L
  have hlog₂ := Real.log_nonneg one_le_two
  have hJ₀ : 0 ≤ J := by positivity
  refine ⟨(8 * J + 24 * d * Real.log L + L ^ 4 * (2 * Cz)) * (100 * (L ^ 3 * M)) ^ 4,
    by positivity, fun a ↦ ?_⟩
  filter_upwards [hz a, a.eventually_log_ref_le_two_mul hL, a.eventually_R_le_sq_mul_log_rpow hL,
    a.eventually_forall_log_ref (eventually_ge_atTop 1),
    a.eventually_forall_ref ((tendsto_couplingThreshold a.A₁ a.p₁).eventually
      (ge_mem_nhds hrσ.pos))]
    with γ hz hlog hR hx hδ S ĝ h hg hSL hSM hL₂₈ 𝔫 n ℓ P X hX Z B V c hN hB hc
  have hn := ℓ.ord_le
  obtain ⟨x, hx'⟩ : ∃ x, x = Real.log (ĝ n ^ (-2 : ℤ)) := ⟨_, rfl⟩
  have hx₁ : 1 ≤ x := hx' ▸ hx h hg n hn
  have hold : P.oldOrder n = n - S.depth a ĝ n := by rw [OperationParams.oldOrder, hN]
  -- the number of the bonds and of the points of a stage
  set Q : ℝ := (100 * (L ^ 3 * M)) ^ 4 * (x ^ a.r) ^ 4 with hQ
  have hQ₀ : 0 ≤ Q := by positivity
  have hcount : (100 * (S.L * S.M * S.R (P.oldOrder n + 1)) : ℝ) ^ 4 ≤ Q := by
    have hRh := hR h hg hSL n hn _ hX.oldOrder_lt (hold ▸ Nat.lt_succ_self _)
    rw [← hx'] at hRh
    rw [hSL, hSM]
    calc (100 * (L * M * S.R (P.oldOrder n + 1)) : ℝ) ^ 4
        ≤ (100 * (L * M * (L ^ 2 * x ^ a.r))) ^ 4 := by gcongr
      _ = Q := by rw [hQ]; ring
  -- one stage
  have hstage : ∀ m : Fin P.depth, ‖hX.pairStageLogJacobian hL₂₈ 𝔫 Z B V m +
      ((3 * d * Real.log S.L * #(c m) - (S.L ^ 4 - 1 : ℕ) * #(ℓ.stageGaugePoints P X
        (P.oldOrder n + m) (hX.isActive.oldOrder_add_lt m.2)) *
          Real.log (gaugeNormalisation G (S.coupling (P.oldOrder n + m))
            (S.ε (P.oldOrder n + m))) : ℝ) : ℂ)‖ ≤
      (8 * J + 24 * d * Real.log L + L ^ 4 * (2 * Cz)) * Q * x := fun m ↦ by
    have hm := hX.isActive.oldOrder_add_lt m.2
    have hhm : P.oldOrder n ≤ P.oldOrder n + m := Nat.le_add_right _ _
    have h₁ : ‖hX.pairStageLogJacobian hL₂₈ 𝔫 Z B V m‖ ≤ J * (8 * Q) := by
      refine (hX.norm_pairStageLogJacobian_le hL₂₈ 𝔫 Z B V m hrσ fun s ↦
        (hB m hm s).trans (hδ h hg _ (hm.le.trans hn))).trans ?_
      rw [hSL] at hcount ⊢
      gcongr
    have h₂ : (#(c m) : ℝ) ≤ 8 * Q := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_left hcount (by norm_num))
      exact le_trans (by exact_mod_cast card_le_card (hc m)) (hX.card_bondsMeeting_le hhm hm
        (hm.trans_le hn) (Nat.le_succ _) le_rfl Subset.rfl)
    have h₃ : (#(ℓ.stageGaugePoints P X (P.oldOrder n + m) hm) : ℝ) ≤ Q := by
      refine le_trans ?_ hcount
      refine le_trans ?_
        (hX.card_pointsIn_inter_Z_le hhm hm (hm.trans_le hn) (Nat.le_succ _) le_rfl)
      exact_mod_cast card_le_card fun y hy ↦ CubeGrid.mem_pointsIn.2
        (hX.stageDomain_subset_inter hhm hm (mem_inter.1 (CubeGrid.mem_pointsIn.1 hy)).1)
    have h₄ : |Real.log (gaugeNormalisation G (S.coupling (P.oldOrder n + m))
        (S.ε (P.oldOrder n + m)))| ≤ Cz * (2 * x) := by
      refine (hz h hg _ (hm.le.trans hn)).trans (mul_le_mul_of_nonneg_left ?_ hCz)
      rw [hx']
      exact hlog h hg hSL n hn _ hm.le (hold ▸ hhm)
    have hL₄ : ((S.L ^ 4 - 1 : ℕ) : ℝ) ≤ (L : ℝ) ^ 4 := by
      rw [hSL]
      exact_mod_cast Nat.sub_le _ _
    have h₅ : ‖((3 * d * Real.log S.L * #(c m) - (S.L ^ 4 - 1 : ℕ) * #(ℓ.stageGaugePoints P X
        (P.oldOrder n + m) hm) * Real.log (gaugeNormalisation G (S.coupling (P.oldOrder n + m))
          (S.ε (P.oldOrder n + m))) : ℝ) : ℂ)‖ ≤
        3 * d * Real.log L * (8 * Q) + L ^ 4 * Q * (Cz * (2 * x)) := by
      rw [Complex.norm_real, Real.norm_eq_abs, hSL]
      refine (abs_sub _ _).trans (add_le_add ?_ ?_)
      · rw [abs_of_nonneg (by positivity)]
        gcongr
      · rw [abs_mul, abs_of_nonneg (by positivity)]
        rw [hSL] at hL₄
        gcongr
    refine (norm_add_le _ _).trans ((add_le_add h₁ h₅).trans ?_)
    have hQx : Q ≤ Q * x := le_mul_of_one_le_right hQ₀ hx₁
    calc J * (8 * Q) + (3 * d * Real.log L * (8 * Q) + L ^ 4 * Q * (Cz * (2 * x)))
        = (8 * J + 24 * d * Real.log L) * Q + L ^ 4 * (2 * Cz) * (Q * x) := by ring
      _ ≤ (8 * J + 24 * d * Real.log L) * (Q * x) + L ^ 4 * (2 * Cz) * (Q * x) := by gcongr
      _ = _ := by ring
  refine (norm_sum_le_of_le _ fun m _ ↦ hstage m).trans (le_of_eq ?_)
  have hpow : x ^ (4 * a.r + 1) = (x ^ a.r) ^ 4 * x := by
    rw [Real.rpow_add_one (by positivity), ← Real.rpow_mul_natCast (by positivity), mul_comm a.r]
    norm_num
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← hx', hpow, hQ]
  ring

end Label.IsSmallOld

end CoreLean.WilsonLoop
