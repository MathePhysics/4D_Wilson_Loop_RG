module

public import CoreLean.WilsonLoop.Core.NearOldRegion
public import CoreLean.WilsonLoop.Core.StageCascadeStep

/-!
# The plaquettes of the last stage against the thresholds of the cascade

The last part of the proof of `prop:last-tests` (Core, `Continuum Limit Drafts/BALABAN_CORE.tex`,
"The thresholds").  The configuration `U'' = U^{(N)}_{n,X}` of the last stage of a small and old
component `X` has bounds of its plaquettes near the old region (`eq:last-tests-near`) and away from
it (`eq:last-tests-away` with `eq:box-background-plaquettes`).  With the conditions (K4) and (K5) on
the numbers these are at most the thresholds `T_N(p)` of `def:cascade`, so that `χ^{(N)}_X = 1`.

## Main definitions

* `CoreLean.WilsonLoop.Label.IsSmallOld.LastStagePlaquettes`: the two bounds of the plaquettes.
* `CoreLean.WilsonLoop.Label.IsSmallOld.LastStageRoom`: the conditions on the numbers.

## Main statements

* `CoreLean.WilsonLoop.Label.IsSmallOld.LastStageReference.lastStagePlaquettes`: the two bounds,
  from the comparisons of the last stage.
* `CoreLean.WilsonLoop.Label.IsSmallOld.LastStagePlaquettes.ofReal_le_cascadeThreshold`:
  **the thresholds**.
* `CoreLean.WilsonLoop.Label.IsSmallOld.LastStagePlaquettes.cascadeFunction_eq_one`:
  `χ^{(N)}_X = 1`.

## Implementation notes

* **The corners in two regions.**  The threshold of a plaquette is the largest number of its
  corners, so that it is at least the number of any one of them.  The proof takes a corner in the
  region of the smallest scale.  The Core determines which of the two numbers is the larger one, by
  `ε_{i+1} ≤ (1 + β₀) ε_i` and `L ≥ 28`; this is not used here.
* **The background** `U^r_0` of the box enters by the bound `(5/2 + b e^{-ρ d(p)}) ε_n (a₀/a_n)²` of
  its plaquettes only, `d(p)` the distance from the box `Λ_X` in units of `a_n`.  The Core has
  `b = C₁₄ M⁶` and `ρ = ½ δ₂`.

## References

* Core, `prop:last-tests`, `eq:last-tests-near`, `eq:last-tests-away`, `eq:last-tests-background`,
  `eq:box-background-plaquettes`, `def:cascade`, `lem:reduced-regions`(ii).
-/

@[expose] public section

noncomputable section

open Finset
open scoped ENNReal

namespace CoreLean.WilsonLoop

/-! ### The numbers -/

/-- `x ≤ c e (a₀/a_i)²` for the threshold `ε_i = e`. -/
theorem CubeSystem.ofReal_le_cascadeNumber_of_le {C : CubeSystem} {ε : ℕ → ℝ≥0∞} {c e x : ℝ} {i : ℕ}
    (hc : 0 ≤ c) (he : 0 ≤ e) (hε : ε i = ENNReal.ofReal e)
    (hx : x ≤ c * e * (C.spacing 0 / C.spacing i) ^ 2) :
    ENNReal.ofReal x ≤ C.cascadeNumber ε c i := by
  rw [cascadeNumber, hε, ← ENNReal.ofReal_mul hc, ← ENNReal.ofReal_mul (mul_nonneg hc he)]
  exact ENNReal.ofReal_le_ofReal hx

namespace Label

variable {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : ROperationParams}
  {X : Finset (C.pi n ℓ.ord_le).Idx}

/-- The threshold of a plaquette is at least each number of each of its corners. -/
theorem le_cascadeThreshold {ε : ℕ → ℝ≥0∞} {m : ℕ} {p : Site C.size × Fin 4 × Fin 4}
    {x : Site C.size} (hx : x ∈ plaqCorners p.1 p.2.1 p.2.2) {s : ℕ × ℝ≥0∞}
    (hs : s ∈ ℓ.cascadeMarks P X ε m x) : s.2 ≤ ℓ.cascadeThreshold P X ε m p := by
  by_cases h : ∀ x ∈ plaqCorners p.1 p.2.1 p.2.2, (ℓ.cascadeMarks P X ε m x).Nonempty
  · rw [cascadeThreshold_of_forall_nonempty h]
    exact (le_sup (f := Prod.snd) hs).trans
      (le_sup (f := fun x ↦ (ℓ.cascadeMarks P X ε m x).sup Prod.snd) hx)
  · exact cascadeThreshold_eq_top h ▸ le_top

namespace IsSmallOld

/-- **The conditions of `prop:last-tests` which "The thresholds" uses** (Core): (K4), and (K5) for
the bound `(5/2 + b e^{-ρ d}) ε_n` of the background of the box, with the old order `h`, the depth
`N` and the start depth `N₀` of the operation `P`. -/
structure LastStageRoom (C : CubeSystem) (P : ROperationParams) (n : ℕ) (ε : ℕ → ℝ) (b ρ : ℝ) :
    Prop where
  /-- The thresholds are nonnegative. -/
  ε_nonneg : ∀ i, P.oldOrder n ≤ i → i ≤ n → 0 ≤ ε i
  /-- (K4). -/
  ε_le : ∀ i, P.oldOrder n ≤ i → i < n → ε n ≤ (C.L : ℝ) ^ (n - i) * ε i
  /-- `0 ≤ b`. -/
  b_nonneg : 0 ≤ b
  /-- `0 ≤ ρ`. -/
  ρ_nonneg : 0 ≤ ρ
  /-- (K5), the condition on the block size `M`. -/
  exp_le : b * Real.exp (-(ρ * (4 * C.M))) ≤ 1 / 16
  /-- (K5), the condition on the start depth. -/
  startDepth : 3 + b ≤ 1 / 4 * 4 ^ (P.startDepth C n - 1)

section Geometry

variable (hX : ℓ.IsSmallOld P.toOperationParams X)
include hX

/-- **`Λ_X` is at the distance `4 M a_n` from `Ω_{n₀+1}` in `X`** (Core, `lem:reduced-regions`(ii)),
since `X ∩ Ω_{n₀+1}` misses `W_{n₀}^{∼8}`. -/
theorem distGE_treatedBox_inter_Ω_baseOrder_succ :
    DistGE (4 * (C.M * C.L ^ n)) (ℓ.treatedBox P.toOperationParams X)
      ((C.pi n ℓ.ord_le).unionSites X ∩ ℓ.Ω (P.baseOrder C n + 1)) := by
  have h₁ := hX.isActive.oldOrder_lt_baseOrder
  have h₂ := hX.isActive.baseOrder_add_one_lt
  have key := distGE_oldNbhd (ℓ := ℓ) (X := X) (j := P.baseOrder C n) (by omega) 4 4
  rw [hX.M_mul_R_mul_pow_baseOrder_succ_eq] at key
  refine key.mono le_rfl Subset.rfl fun y hy ↦ mem_compl.2 fun hy₈ ↦ ?_
  rw [show 4 + 4 = 8 from rfl, ← hX.sdiff_Ω _ h₁.le (by omega)] at hy₈
  exact (mem_sdiff.1 hy₈).2 (mem_inter.1 hy).2

/-- The distance of a plaquette of `X ∩ Ω_{n₀+1}` from the box, in the units of `T^{(n)}`, is at
least `4M`. -/
theorem four_mul_M_le_plaqInfDinf_treatedBox {p : Site C.size × Fin 4 × Fin 4}
    (hp : plaqCorners p.1 p.2.1 p.2.2 ⊆
      (C.pi n ℓ.ord_le).unionSites X ∩ ℓ.Ω (P.baseOrder C n + 1)) :
    (4 * C.M : ℝ) ≤
      (plaqInfDinf p (ℓ.treatedBox P.toOperationParams X)).toNat / (C.L : ℝ) ^ n := by
  have hL : (0 : ℝ) < C.L := by exact_mod_cast C.L_pos
  obtain ⟨c, hc, y, hy, hd⟩ := exists_plaqInfDinf_eq p hX.treatedBox_nonempty
  have := hX.distGE_treatedBox_inter_Ω_baseOrder_succ y hy c (hp hc)
  rw [Blocks.dinf_comm] at this
  replace this : 4 * (C.M * C.L ^ n) ≤ Blocks.dinf c y := by omega
  rw [hd, ENat.toNat_natCast, le_div_iff₀ (by positivity)]
  calc (4 * C.M : ℝ) * (C.L : ℝ) ^ n = ((4 * (C.M * C.L ^ n) : ℕ) : ℝ) := by push_cast; ring
    _ ≤ _ := by exact_mod_cast this

end Geometry

/-! ### The bounds of the plaquettes -/

variable (hX : ℓ.IsSmallOld P.toOperationParams X) (hL : 28 ≤ C.L) {N : ℕ} {G : GaugeGroup N}
  (𝔫 : StageNumbers C G)

/-- **The bounds of the plaquettes of the last stage in `X^{∼-1}`** (Core, the proof of
`prop:last-tests`), for a function `D` on the plaquettes which stands for `|U''(∂p) - 1|`. -/
structure LastStagePlaquettes (ε : ℕ → ℝ) (b ρ : ℝ) (D : Site C.size × Fin 4 × Fin 4 → ℝ) :
    Prop where
  /-- `eq:last-tests-near`, in `W_h^{∼2}` off `W_h^{∼1}`. -/
  near : ∀ p ∈ plaquettesIn (ℓ.oldNbhd X (P.oldOrder n) 2 \ ℓ.oldNbhd X (P.oldOrder n) 1),
    D p ≤ 3 / 4 * ε (P.oldOrder n) * (C.spacing 0 / C.spacing (P.oldOrder n)) ^ 2
  /-- `eq:last-tests-away` with `eq:box-background-plaquettes`, for a plaquette with a corner
  outside `W_h^{∼2}` and its corners in the domain `j` of the sequence. -/
  away : ∀ p ∈ plaquettesIn (ℓ.componentInterior X),
    ¬ plaqCorners p.1 p.2.1 p.2.2 ⊆ ℓ.oldNbhd X (P.oldOrder n) 2 →
    ∀ j, P.oldOrder n ≤ j → j ≤ n →
      plaqCorners p.1 p.2.1 p.2.2 ⊆ (hX.stageLocalSeq hL 𝔫 P.depth).Ω j →
      D p ≤ (5 / 2 + b * Real.exp (-(ρ * ((plaqInfDinf p
            (ℓ.treatedBox P.toOperationParams X)).toNat / (C.L : ℝ) ^ n)))) * ε n *
          (C.spacing 0 / C.spacing n) ^ 2 +
        1 / 16 * ε j * (C.spacing 0 / C.spacing j) ^ 2

variable {hX hL 𝔫} {ε : ℕ → ℝ} {b ρ : ℝ} {D : Site C.size × Fin 4 × Fin 4 → ℝ}

namespace LastStagePlaquettes

/-- **`eq:last-tests-background`** (Core) with `eq:last-tests-away`: for a plaquette with a corner
outside `W_h^{∼2}` and its corners in the domain `h ≤ i < n`,
`(a_i/a₀)² |U''(∂p) - 1| ≤ (¼ 4^{e_i} + 1/16) ε_i`, `e_i = max{0, i - n₀ - 1}`. -/
theorem le_of_lt (h : hX.LastStagePlaquettes hL 𝔫 ε b ρ D) (hr : LastStageRoom C P n ε b ρ)
    {p : Site C.size × Fin 4 × Fin 4} (hp : p ∈ plaquettesIn (ℓ.componentInterior X))
    (hp₂ : ¬ plaqCorners p.1 p.2.1 p.2.2 ⊆ ℓ.oldNbhd X (P.oldOrder n) 2) {i : ℕ}
    (hi : P.oldOrder n ≤ i) (hin : i < n)
    (hpi : plaqCorners p.1 p.2.1 p.2.2 ⊆ (hX.stageLocalSeq hL 𝔫 P.depth).Ω i) :
    D p ≤ (1 / 4 * 2 ^ (2 * (i - P.baseOrder C n - 1)) + 1 / 16) * ε i *
      (C.spacing 0 / C.spacing i) ^ 2 := by
  have h₁ := hX.isActive.oldOrder_lt_baseOrder
  have h₂ := hX.isActive.baseOrder_add_one_lt
  have hL₀ : (0 : ℝ) < C.L := by exact_mod_cast C.L_pos
  have hL₄ : (4 : ℝ) ≤ C.L := by exact_mod_cast (by omega : 4 ≤ C.L)
  have hεi := hr.ε_nonneg i hi hin.le
  have hb := hr.b_nonneg
  -- the exponential is at most `1`
  have hexp : Real.exp (-(ρ * ((plaqInfDinf p
      (ℓ.treatedBox P.toOperationParams X)).toNat / (C.L : ℝ) ^ n))) ≤ 1 := by
    have := hr.ρ_nonneg
    exact Real.exp_le_one_iff.2 (neg_nonpos.2 (by positivity))
  -- the scales
  have hs : (C.spacing 0 / C.spacing n) ^ 2 * ((C.L : ℝ) ^ (n - i) * (C.L : ℝ) ^ (n - i)) =
      (C.spacing 0 / C.spacing i) ^ 2 := by
    have e₁ := C.spacing_zero_div_sq_mul_pow n
    have e₂ := C.spacing_zero_div_sq_mul_pow i
    have : ((C.L : ℝ) ^ 2) ^ i ≠ 0 := by positivity
    refine mul_right_cancel₀ this ?_
    rw [e₂, ← e₁]
    rw [mul_assoc, ← pow_add, ← pow_mul, ← pow_mul, ← pow_add]
    congr 2
    omega
  -- the start depth
  have hpow : (4 : ℝ) ^ (P.startDepth C n - 1) ≤
      (C.L : ℝ) ^ (n - i) * 2 ^ (2 * (i - P.baseOrder C n - 1)) := by
    calc (4 : ℝ) ^ (P.startDepth C n - 1)
        ≤ 4 ^ (n - i + (i - P.baseOrder C n - 1)) := by
          refine pow_le_pow_right₀ (by norm_num) ?_
          unfold OperationParams.baseOrder at h₁ h₂ ⊢
          omega
      _ = 4 ^ (n - i) * 2 ^ (2 * (i - P.baseOrder C n - 1)) := by
          rw [pow_add, pow_mul, show (2 : ℝ) ^ 2 = 4 by norm_num]
      _ ≤ _ := by gcongr
  refine (h.away p hp hp₂ i hi hin.le hpi).trans ?_
  rw [add_mul (1 / 4 * _) (1 / 16) (ε i), add_mul (_ * ε i)]
  refine add_le_add ?_ le_rfl
  have hst := hr.startDepth
  have hq : (0 : ℝ) ≤ (C.spacing 0 / C.spacing n) ^ 2 := sq_nonneg _
  have hLp : (0 : ℝ) < (C.L : ℝ) ^ (n - i) := by positivity
  rw [← hs]
  calc _ ≤ (3 + b) * ((C.L : ℝ) ^ (n - i) * ε i) * (C.spacing 0 / C.spacing n) ^ 2 := by
        gcongr
        · exact hr.ε_nonneg n (hi.trans hin.le) le_rfl
        · norm_num
        · exact mul_le_of_le_one_right hb hexp
        · exact hr.ε_le i hi hin
    _ ≤ (1 / 4 * ((C.L : ℝ) ^ (n - i) * 2 ^ (2 * (i - P.baseOrder C n - 1)))) *
          ((C.L : ℝ) ^ (n - i) * ε i) * (C.spacing 0 / C.spacing n) ^ 2 := by
        gcongr
        linarith
    _ = _ := by ring

/-- **The thresholds** (Core, the proof of `prop:last-tests`): with the bounds of the plaquettes of
the last stage and the conditions (K4), (K5), a plaquette of `X^{∼-1}` with a finite threshold is at
most `T_N(p)`. -/
theorem ofReal_le_cascadeThreshold (h : hX.LastStagePlaquettes hL 𝔫 ε b ρ D)
    (hr : LastStageRoom C P n ε b ρ)
    (hε : ∀ i, P.oldOrder n ≤ i → i ≤ n → 𝔫.ε i = ENNReal.ofReal (ε i))
    {p : Site C.size × Fin 4 × Fin 4} (hp : p ∈ plaquettesIn (ℓ.componentInterior X))
    (hT : ℓ.cascadeThreshold P X 𝔫.ε P.depth p ≠ ⊤) :
    ENNReal.ofReal (D p) ≤ ℓ.cascadeThreshold P X 𝔫.ε P.depth p := by
  have h₁ := hX.isActive.oldOrder_lt_baseOrder
  have h₂ := hX.isActive.baseOrder_add_one_lt
  have hN : P.oldOrder n + P.depth = n := Nat.sub_add_cancel hX.isActive.depth_lt.le
  have hβ := P.β_pos
  have hβ' := P.β_le
  have hpX := (mem_plaquettesIn.1 hp).2
  have hmem : ∀ x ∈ plaqCorners p.1 p.2.1 p.2.2, x ∈ (C.pi n ℓ.ord_le).unionSites X ∧
      x ∉ ℓ.oldNbhd X (P.oldOrder n) 1 := fun x hx ↦ by
    have := hX.cascadeMarks_nonempty_iff.1
      (not_imp_comm.1 (cascadeThreshold_eq_top (ℓ := ℓ) (X := X) (ε := 𝔫.ε)) hT x hx)
    exact ⟨this.1, this.2.2⟩
  -- the corners outside the inner set of the index `i` lie in the domain `i`
  have hΩ {i : ℕ} (hi : P.oldOrder n ≤ i) (hin : i ≤ n) {x : Site C.size}
      (hx : x ∈ plaqCorners p.1 p.2.1 p.2.2) (hxi : x ∉ ℓ.cascadeInner P X i) :
      x ∈ (hX.stageLocalSeq hL 𝔫 P.depth).Ω i :=
    (hX.mem_stageLocalSeq_Ω_iff hL 𝔫 _ hin (hpX hx)).2 (hX.mem_stageΩ_of_notMem_cascadeInner hi
      (hin.trans_eq hN.symm) (hmem x hx).1 (hmem x hx).2 hxi)
  by_cases hinner : ∃ i, P.oldOrder n ≤ i ∧ ∃ x ∈ plaqCorners p.1 p.2.1 p.2.2,
      i < n ∧ x ∈ ℓ.reducedRegion P.toOperationParams X (i + 1)
  · -- a corner in the region of the smallest scale `i < n`
    classical
    obtain ⟨hi, x, hx, hin, hxi⟩ := Nat.find_spec hinner
    have hmin := fun q ↦ Nat.find_min hinner (m := q)
    generalize Nat.find hinner = i at hi hxi hmin hin
    have hout : ∀ y ∈ plaqCorners p.1 p.2.1 p.2.2, y ∉ ℓ.cascadeInner P X i := fun y hy hyi ↦ by
      rcases hi.eq_or_lt with rfl | hlt
      · exact (hmem y hy).2 (cascadeInner_oldOrder.le hyi)
      · rw [cascadeInner_of_oldOrder_lt hlt] at hyi
        exact hmin (i - 1) (by omega) ⟨by omega, y, hy, by omega,
          (Nat.sub_add_cancel (by omega : 1 ≤ i)).symm ▸ hyi⟩
    have hmark := hX.cascadeMarks_of_mem_reducedRegion (ε := 𝔫.ε) (m := P.depth) hi (by omega) hxi
      (hout x hx)
    refine le_trans ?_ (le_cascadeThreshold hx (hmark ▸ mem_singleton_self _))
    have hq : (1 : ℝ) ≤ 2 ^ (2 * (i - P.baseOrder C n - 1)) := one_le_pow₀ one_le_two
    have hc : (3 / 4 : ℝ) ≤ 1 - P.β * (1 - 2⁻¹ ^ (P.oldOrder n + P.depth - i + 1)) := by
      have : (0 : ℝ) ≤ P.β * 2⁻¹ ^ (P.oldOrder n + P.depth - i + 1) := by positivity
      linarith
    have hεi := hr.ε_nonneg i hi hin.le
    refine CubeSystem.ofReal_le_cascadeNumber_of_le (mul_nonneg (by linarith) (by positivity)) hεi
      (hε i hi hin.le) ?_
    have hc' : 3 / 4 * 2 ^ (2 * (i - P.baseOrder C n - 1)) ≤
        (1 - P.β * (1 - 2⁻¹ ^ (P.oldOrder n + P.depth - i + 1))) *
          2 ^ (2 * (i - P.baseOrder C n - 1)) := by gcongr
    by_cases hp₂ : plaqCorners p.1 p.2.1 p.2.2 ⊆ ℓ.oldNbhd X (P.oldOrder n) 2
    · -- near the old region
      obtain rfl : P.oldOrder n = i := by
        by_contra hne
        have hlt := lt_of_le_of_ne hi hne
        refine hout x hx ?_
        rw [cascadeInner_of_oldOrder_lt hlt]
        refine hX.reducedRegion_mono (Nat.le_succ _) hlt ?_
        rw [Nat.succ_eq_add_one, hX.reducedRegion_oldOrder_add_one]
        exact oldNbhd_mono (by norm_num) (hp₂ hx)
      refine (h.near p (mem_plaquettesIn.2 ⟨(mem_plaquettesIn.1 hp).1, fun y hy ↦
        mem_sdiff.2 ⟨hp₂ hy, (hmem y hy).2⟩⟩)).trans ?_
      gcongr
      linarith
    · refine (h.le_of_lt hr hp hp₂ hi hin fun y hy ↦ hΩ hi hin.le hy (hout y hy)).trans ?_
      gcongr
      linarith
  · -- all corners outside `Z''_n`
    simp only [not_exists, not_and] at hinner
    have hout : ∀ y ∈ plaqCorners p.1 p.2.1 p.2.2, y ∉ ℓ.cascadeInner P X n := fun y hy hyn ↦ by
      rw [cascadeInner_of_oldOrder_lt (by omega)] at hyn
      exact hinner (n - 1) (by omega) y hy (by omega)
        ((Nat.sub_add_cancel (by omega : 1 ≤ n)).symm ▸ hyn)
    have hp₁ := mem_plaqCorners_self p.1 p.2.1 p.2.2
    have hp₂ : ¬ plaqCorners p.1 p.2.1 p.2.2 ⊆ ℓ.oldNbhd X (P.oldOrder n) 2 := fun hsub ↦ by
      refine hout _ hp₁ ?_
      rw [cascadeInner_of_oldOrder_lt (by omega)]
      refine hX.reducedRegion_mono (Nat.le_succ _) (by omega) ?_
      rw [Nat.succ_eq_add_one, hX.reducedRegion_oldOrder_add_one]
      exact oldNbhd_mono (by norm_num) (hsub hp₁)
    have hεn := hr.ε_nonneg n (by omega) le_rfl
    have hbound := h.away p hp hp₂ n (by omega) le_rfl fun y hy ↦
      hΩ (by omega) le_rfl hy (hout y hy)
    rw [← add_mul, ← add_mul] at hbound
    -- the number of a corner in `Ω_l \ Ω_{l+1}`
    have hmark {l : ℕ} (hl : P.baseOrder C n ≤ l) (hln : l ≤ n) {x : Site C.size}
        (hx : x ∈ plaqCorners p.1 p.2.1 p.2.2) (hxl : x ∈ ℓ.cascadeDomain P X l)
        (hxΩ : x ∉ ℓ.Ω (l + 1)) :
        C.cascadeNumber 𝔫.ε ((if n - 1 ≤ l then 3 else 1) * (1 - P.β / 2) *
          2 ^ (2 * (n - l - 1))) n ≤ ℓ.cascadeThreshold P X 𝔫.ε P.depth p := by
      have := hX.cascadeMarks_of_baseOrder_lt (ε := 𝔫.ε) (m := P.depth) (by omega) hl
        (hln.trans_eq hN.symm) (hmem x hx).1 hxl hxΩ (by rw [hN]; exact hout x hx)
      simp only [hN, true_and] at this
      exact le_cascadeThreshold hx (this ▸ mem_singleton_self _)
    by_cases hbase : plaqCorners p.1 p.2.1 p.2.2 ⊆ ℓ.Ω (P.baseOrder C n + 1)
    · -- in `Ω_{n₀+1}`, at the distance `4 M a_n` from the box
      obtain ⟨l, hl, hln, hxl, hxΩ⟩ := exists_mem_cascadeDomain (P := P) (j := n) (by omega)
        (hmem _ hp₁).1 (by rw [ℓ.Ω_of_lt _ n.lt_succ_self]; exact notMem_empty _)
      have hlne : P.baseOrder C n ≠ l := by
        rintro rfl
        exact hxΩ (hbase hp₁)
      refine le_trans ?_ (hmark hl hln hp₁ hxl hxΩ)
      have hd := hX.four_mul_M_le_plaqInfDinf_treatedBox fun y hy ↦
        mem_inter.2 ⟨(hmem y hy).1, hbase hy⟩
      have he : b * Real.exp (-(ρ * ((plaqInfDinf p
          (ℓ.treatedBox P.toOperationParams X)).toNat / (C.L : ℝ) ^ n))) ≤ 1 / 16 := by
        refine le_trans ?_ hr.exp_le
        have := hr.b_nonneg
        have := hr.ρ_nonneg
        gcongr
      have hc : (21 / 8 : ℝ) ≤ (if n - 1 ≤ l then 3 else 1) * (1 - P.β / 2) *
          2 ^ (2 * (n - l - 1)) := by
        split_ifs with hl'
        · have : (1 : ℝ) ≤ 2 ^ (2 * (n - l - 1)) := one_le_pow₀ one_le_two
          nlinarith
        · have : (2 : ℝ) ^ 2 ≤ 2 ^ (2 * (n - l - 1)) := pow_le_pow_right₀ one_le_two (by omega)
          nlinarith
      refine CubeSystem.ofReal_le_cascadeNumber_of_le (by linarith) hεn (hε n (by omega) le_rfl)
        (hbound.trans ?_)
      gcongr
      linarith
    · -- a corner outside `Ω_{n₀+1}`
      obtain ⟨x, hx, hxΩ⟩ := not_subset.1 hbase
      refine le_trans ?_ (hmark le_rfl (by omega) hx
        (by rw [cascadeDomain, ite_eq_left rfl]; exact (hmem x hx).1) hxΩ)
      have he : b * Real.exp (-(ρ * ((plaqInfDinf p
          (ℓ.treatedBox P.toOperationParams X)).toNat / (C.L : ℝ) ^ n))) ≤ b := by
        have := hr.ρ_nonneg
        exact mul_le_of_le_one_right hr.b_nonneg
          (Real.exp_le_one_iff.2 (neg_nonpos.2 (by positivity)))
      have hst := hr.startDepth
      have hc : (1 / 4 : ℝ) * 4 ^ (P.startDepth C n - 1) ≤
          (if n - 1 ≤ P.baseOrder C n then 3 else 1) * (1 - P.β / 2) *
            2 ^ (2 * (n - P.baseOrder C n - 1)) := by
        rw [ite_eq_right (by omega), pow_mul, show (2 : ℝ) ^ 2 = 4 by norm_num,
          show n - P.baseOrder C n = P.startDepth C n by
            unfold OperationParams.baseOrder at h₁ ⊢; omega, one_mul]
        gcongr
        linarith
      have := hr.b_nonneg
      refine CubeSystem.ofReal_le_cascadeNumber_of_le (by linarith) hεn (hε n (by omega) le_rfl)
        (hbound.trans ?_)
      gcongr
      linarith

/-- **`χ^{(N)}_X = 1`** (Core, `prop:last-tests`), where the configuration `U''` of the last stage
is defined and its plaquettes have the bounds of the proof. -/
theorem cascadeFunction_eq_one [CompactSpace G.carrier] {W : Data G C.toScales}
    (h : hX.LastStagePlaquettes hL 𝔫 ε b ρ fun p ↦
      plaqDev ((hX.stageMinimiser hL 𝔫 P.depth W).extend 1) p)
    (hr : LastStageRoom C P n ε b ρ)
    (hε : ∀ i, P.oldOrder n ≤ i → i ≤ n → 𝔫.ε i = ENNReal.ofReal (ε i))
    (hκ : 0 < 𝔫.κs) (hreg : hX.IsStageRegular hL 𝔫 P.depth W) :
    hX.cascadeFunction hL 𝔫 P.depth W = 1 := by
  refine hX.cascadeFunction_eq_one hL hκ hreg fun p hp hT ↦ ?_
  rw [Nat.sub_self, pow_zero, ENNReal.ofReal_one, one_mul]
  rw [← ENNReal.ofReal_coe_nnreal]
  exact h.ofReal_le_cascadeThreshold hr hε hp hT

end LastStagePlaquettes

/-! ### The bounds from the two comparisons -/

section Comparisons

variable [CompactSpace G.carrier] [NeZero N] {r : ℝ} {hr : G.IsLogRadius r} {hG : G.LieInput}
  {L eMc : ℕ} {K : MinimiserConstants G r L} {Kd : BackgroundFieldNumbers}
  {Q : LocalisedBackgroundConstants}
  {Cs cs α α' α'' a a' δ ϑ ϖ : ℝ}
  {B' : ∀ i, Fin 4 × Site (C.cellNum i) → Matrix (Fin N) (Fin N) ℂ} {V W : Data G C.toScales}
  {U₀ F : GField G C.size}

/-- **The plaquettes of the last stage** (Core, the proof of `prop:last-tests`), from the comparison
with `U_{h,1/2}` near the old region (`eq:last-tests-near`), the comparison with `U^♮_0` away from
it (`eq:last-tests-away`), and the bound of the plaquettes of `U^♮_0`
(`eq:box-background-plaquettes`).  The errors of the comparisons are at most `⅛ ε_h` and
`1/16 ε_j`. -/
theorem LastStageReference.lastStagePlaquettes
    (h : hX.LastStageReference hL 𝔫 α a δ ϑ B' W U₀) (h' : hX.LastStageNear hL 𝔫 a a' ϖ V W)
    (hS : 𝔫.MinimiserSetting K hr hG eMc) (h𝔱 : 𝔫.UsesMeanTransports)
    (hK : K.TwoMinimisersComparison hr hG eMc Kd Q) (hs : IsAxialStraightConstants hr hG Cs cs)
    (ha' : a' ≤ K.a₁v) (hsm : K.IsLastStageSmall Kd Q eMc Cs cs α' α a δ ϑ)
    (hsm' : K.IsLastStageSmall Kd Q eMc Cs cs α'' (K.B₃ * a') a (2 * ϖ) 0)
    (hF : SupportField.restrict _ F = hX.localMinimiser hL 𝔫 P.depth W) (hκ₀ : 0 < 𝔫.κs)
    (hκ : 𝔫.κs ≤ 1 / 4) (hε₀ : 0 < ε (P.oldOrder n))
    (hε : 𝔫.ε (P.oldOrder n) = ENNReal.ofReal (ε (P.oldOrder n)))
    (htest : softChi 𝔫.κs (2 * ℓ.boxHalfTest P X 𝔫 V / 𝔫.ε (P.oldOrder n)) ≠ 0)
    (hnear : 10 * Q.Cc * (2 * ϖ + Real.exp (-(Q.δ₂ / 4 * (C.M * C.R (P.oldOrder n)))) *
      (2 * (Cs * (K.B₃ * a) + 2 * ϖ))) ≤ ε (P.oldOrder n) / 8)
    (haway : ∀ j, P.oldOrder n ≤ j → j ≤ n →
      10 * Q.Cc * (δ + Real.exp (-(Q.δ₂ / 4 * (C.M * C.R (P.oldOrder n)))) *
        (2 * (Cs * (K.B₃ * a) + δ + 2 * ϑ))) ≤ 1 / 16 * ε j)
    (hU₀ : ∀ p ∈ plaquettesIn (ℓ.componentInterior X), (plaqDev U₀ p : ℝ) ≤
      (5 / 2 + b * Real.exp (-(ρ * ((plaqInfDinf p
        (ℓ.treatedBox P.toOperationParams X)).toNat / (C.L : ℝ) ^ n)))) * ε n *
          (C.spacing 0 / C.spacing n) ^ 2) :
    hX.LastStagePlaquettes hL 𝔫 ε b ρ fun p ↦ plaqDev F p where
  near _ hp := h'.plaqDev_le_three_quarters hS h𝔱 hK hs ha' hsm' hF hκ₀ hκ hε₀ hε htest hnear
    (plaquettesIn_mono hX.sdiff_subset_boxHalfRegion hp)
  away p hp hp₂ j hj hjn hpj := by
    obtain ⟨hμν, hpX⟩ := mem_plaquettesIn.1 hp
    have key := h.abs_plaqDev_sub_le hS h𝔱 hK hs hsm hF
      (mem_plaquettesIn.2 ⟨hμν, hpX.trans (CubeGrid.shrinkSites_subset _ _)⟩) hp₂
      (hX.plaqCorners_subset_boxHoleSeq_Ω hL 𝔫 hμν.ne hpX hp₂ hjn hpj)
    have := (abs_le.1 key).2.trans
      (mul_le_mul_of_nonneg_right (haway j hj hjn) (sq_nonneg (C.spacing 0 / C.spacing j)))
    linarith [hU₀ p hp]

end Comparisons

end IsSmallOld

end Label

end CoreLean.WilsonLoop
