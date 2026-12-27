module

public import CoreLean.WilsonLoop.Core.LastTestsSmall
public import CoreLean.WilsonLoop.Core.OldRegionCollar
public import CoreLean.WilsonLoop.Core.WilsonLocalComplexRows

/-!
# The rows of the first stage seen from the old region

Step 1 of `prop:wilson-local-complex` gives the rows `b` of the data at complex averages against the
real ones: at most `β a_i` at a bond of the layer `i < n₀` with an end in the box `Λ_X`, and `β a_n`
at every bond, up to a term `β₂`.  Seen from a site of the layer `j ≤ h` near the old region the far
bonds count less than the near ones: with the factors `e^{δ d}` of the weighted distance the rows
are at most `L³ β a_j + β₂` (Core, the display in Step 1).  The bonds at which only the second bound
holds lie outside `W_{n₀-1}^{∼7}`, at the distance `RM (n₀ - j - 2)` by the layers and at the
distance `3 L M R_{h+1}` from `W_h^{∼4}`; the first distance gives `L^{n₀-j}` and the second one
`R_{n₀+1} = L^{N₀-1}`, together `a_n / a_j`.

## Main statements

* `CoreLean.WilsonLoop.DomainSeq.RowGrowthLE.of_le_siteDist`: the gain for rows which vanish at the
  bonds near the site.
* `CoreLean.WilsonLoop.Label.IsSmallOld.rowGrowthLE_stageLocalSeq_zero`: the growth of the rows seen
  from `W_h^{∼3}`.

## References

* Core, `prop:wilson-local-complex` (Step 1), `lem:distance`(ii), `lem:layer-gain`,
  `def:reduced-regions`.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SequenceIndex

variable {N : ℕ} {G : GaugeGroup N}

/-- **The gain for rows which vanish near a site**: rows of growth `δ` seen from `y` with the number
`β`, which vanish at the bonds within the distance `ρ` of `y`, have the growth `δ + ε` with the
number `β e^{-ερ}`. -/
theorem DomainSeq.RowGrowthLE.of_le_siteDist {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ}
    [NeZero R] {D : DomainSeq S e he R} {b : LBond D.toSeqDom → Matrix (Fin N) (Fin N) ℂ}
    {δ ε β ρ : ℝ} {y : Site S.size} (h : D.RowGrowthLE b δ β y) (hβ : 0 ≤ β) (hε : 0 ≤ ε)
    (hρ : ∀ c, b c ≠ 0 → ρ ≤ D.siteDist y (D.lbondCentre c)) :
    D.RowGrowthLE b (δ + ε) (β * Real.exp (-(ε * ρ))) y := fun c ↦ by
  obtain hc | hc := eq_or_ne (b c) 0
  · rw [hc, norm_zero]
    positivity
  · refine (h c).trans ?_
    rw [mul_assoc, ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hβ
    have := mul_le_mul_of_nonneg_left (hρ c hc) hε
    change δ * D.siteDist y (D.lbondCentre c) ≤ _ + (δ + ε) * D.siteDist y (D.lbondCentre c)
    linarith

/-- The centre of the block of a site of the layer `j` lies outside the domain of the index
`j + 1`. -/
theorem DomainSeq.bc_notMem_Ω_sc_succ {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R]
    (D : DomainSeq S e he R) (x : Site S.size) :
    SmallFieldBlocks.bc D.toDomSeq x ∉ D.Ω (D.toDomSeq.sc x + 1) := fun h ↦ by
  have := (mem_sdiff.1 (D.mem_sdiff_sc (SmallFieldBlocks.bc D.toDomSeq x))).2
  rw [SmallFieldBlocks.sc_bc] at this
  exact this h

namespace Label.IsSmallOld

variable {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : OperationParams}
  {X : Finset (C.pi n ℓ.ord_le).Idx} (hX : ℓ.IsSmallOld P X) (hL : 28 ≤ C.L) (𝔫 : StageNumbers C G)

/-- **The way out of `W_j^{∼k}` meets the layer `j`**, `h ≤ j < n`, `k ≤ 8`: every path from a
site of `W_j^{∼k}` to a site outside of it meets the domain of the index `j` of the stage `0`. -/
theorem pathsMeet_stageLocalSeq_zero_of_notMem_oldNbhd {j k : ℕ} (hj : P.oldOrder n ≤ j)
    (hjn : j < n) (hk : k ≤ 8) {x y : Site C.size} (hx : x ∈ ℓ.oldNbhd X j k)
    (hy : y ∉ ℓ.oldNbhd X j k) : (hX.stageLocalSeq hL 𝔫 0).PathsMeet j x y := by
  refine .of_neighbours (A := ℓ.oldNbhd X j k) (fun u hu v hv huv ↦ ?_) hx hy
  have hd := (distGE_oldNbhd (ℓ := ℓ) (X := X) hjn k 1).symm
  refine hX.mem_stageLocalSeq_zero_Ω hL 𝔫 hj hjn (oldNbhd_mono (by omega : k + 1 ≤ 9) ?_)
    fun h ↦ hv (oldNbhd_mono (Nat.zero_le _) h)
  have hpos : 0 < C.M * C.R (j + 1) * C.L ^ (j + 1) :=
    Nat.mul_pos (Nat.mul_pos (pow_pos C.L_pos _) (pow_pos C.L_pos _)) (pow_pos C.L_pos _)
  rw [one_mul] at hd
  refine hd.mem_of_dinf_le hpos hu ?_
  rw [Blocks.dinf_comm]
  omega

/-- **The way out of the box meets the layer `n₀ - 1`**: every path from `W_h^{∼7}` to a site
outside `Λ_X` meets the domain of the index `n₀ - 1` of the stage `0`. -/
theorem pathsMeet_stageLocalSeq_zero_of_notMem_treatedBox {x y : Site C.size}
    (hx : x ∈ ℓ.oldNbhd X (P.oldOrder n) 7) (hy : y ∉ ℓ.treatedBox P X) :
    (hX.stageLocalSeq hL 𝔫 0).PathsMeet (P.baseOrder C n - 1) x y := by
  have h₁ := hX.isActive.oldOrder_lt_baseOrder
  have h₂ := hX.isActive.baseOrder_add_one_lt
  refine hX.pathsMeet_stageLocalSeq_zero_of_notMem_oldNbhd hL 𝔫 (k := 7) (by omega) (by omega)
    (by norm_num) ?_ fun h ↦ hy ?_
  · obtain h | h := (Nat.le_sub_one_of_lt h₁).eq_or_lt
    · rwa [← h]
    · exact oldNbhd_mono (Nat.zero_le _) (hX.oldNbhd_subset_oldNbhd le_rfl h (by omega)
        (by norm_num) hx)
  · exact oldNbhd_mono (Nat.zero_le _) (hX.oldNbhd_subset_oldNbhd (by omega) (by omega)
      (by omega) (by norm_num) h)

include hX in
/-- **`a_n ≤ a_j L³ L^{n₀-2-j} R_{h+1}`** for `j ≤ h`, from `L^{N₀-1} = R_{n₀+1} ≤ R_{h+1}`. -/
theorem spacing_le_mul_of_le_oldOrder {j : ℕ} (hj : j ≤ P.oldOrder n) :
    C.spacing n ≤
      C.spacing j * (C.L ^ 3 * C.L ^ (P.baseOrder C n - 2 - j) * C.R (P.oldOrder n + 1)) := by
  have h₁ := hX.isActive.oldOrder_lt_baseOrder
  have h₂ := hX.isActive.baseOrder_add_one_lt
  obtain ⟨h₃, h₄, hR⟩ := hX.isActive.isStartDepth
  have hbase : P.baseOrder C n = n - P.startDepth C n := rfl
  have hR' : C.R (n - P.startDepth C n + 1) ≤ C.R (P.oldOrder n + 1) :=
    C.R_anti (by omega) ((by omega : n - P.startDepth C n + 1 ≤ n).trans ℓ.ord_le)
  have hL₁ : (1 : ℝ) ≤ C.L := by exact_mod_cast C.L_pos
  have hsp : C.spacing n = C.spacing j * (C.L : ℝ) ^ (n - j) := by
    rw [mul_comm, ← div_eq_iff (C.spacing_pos j).ne', Scales.spacing_div_spacing,
      ← Nat.cast_sub (by omega), zpow_natCast]
  rw [hsp]
  refine mul_le_mul_of_nonneg_left ?_ (C.spacing_pos j).le
  calc (C.L : ℝ) ^ (n - j) ≤
        (C.L : ℝ) ^ (3 + (P.baseOrder C n - 2 - j) + (P.startDepth C n - 1)) :=
        pow_le_pow_right₀ hL₁ (by omega)
    _ = (C.L : ℝ) ^ 3 * C.L ^ (P.baseOrder C n - 2 - j) *
        ((C.L ^ (P.startDepth C n - 1) : ℕ) : ℝ) := by push_cast; rw [pow_add, pow_add]
    _ ≤ _ := by
        rw [hR]
        gcongr

/-- The localised sequence of the stage `0`. -/
local notation "𝒟" => stageLocalSeq hX hL 𝔫 0

/-- **The rows of the first stage seen from the old region** (Core, `prop:wilson-local-complex`, the
display in Step 1).  Let `b` be rows with

* `b(c) = 0` at the bonds with an end in `W_h^{∼1}`;
* `‖b(c)‖ ≤ β a_i + β₂` at the bonds of a layer `i < n₀` with an end in `Λ_X`;
* `‖b(c)‖ ≤ β a_n + β₂` at every bond of the layers.

Then, seen from the centre of the block of a site of `W_h^{∼3}` in the layer `j`, they have the
growth `δ` with the number `L³ β a_j + β₂`, for `2 log L ≤ δ RM_c`. -/
theorem rowGrowthLE_stageLocalSeq_zero {δ : ℝ} (hδ : 0 ≤ δ)
    (hlog : 2 * Real.log C.L ≤ δ * ((27 * C.L ^ 𝔫.cubeTest.eMc : ℕ) : ℝ))
    {b : LBond (𝒟).toSeqDom → Matrix (Fin N) (Fin N) ℂ} {β β₂ : ℝ}
    (hβ : 0 ≤ β) (hβ₂ : 0 ≤ β₂)
    (hb₀ : ∀ c, (c.1.2.2, (𝒟).lbondSite c) ∈
      C.bondsMeeting c.scale c.2.1 (ℓ.oldNbhd X (P.oldOrder n) 1) → b c = 0)
    (hbΛ : ∀ c, c.scale < P.baseOrder C n → (c.1.2.2, (𝒟).lbondSite c) ∈
      C.bondsMeeting c.scale c.2.1 (ℓ.treatedBox P X) → ‖b c‖ ≤ β * C.spacing c.scale + β₂)
    (hbn : ∀ c, ‖b c‖ ≤ β * C.spacing n + β₂) {x : Site C.size}
    (hx : x ∈ ℓ.oldNbhd X (P.oldOrder n) 3) :
    (𝒟).RowGrowthLE b δ
      (C.L ^ 3 * β * C.spacing ((𝒟).toDomSeq.sc x) + β₂)
      (SmallFieldBlocks.bc (𝒟).toDomSeq x) := by
  classical
  have h𝔫 : 2 * C.L ≤ 27 * C.L ^ 𝔫.cubeTest.eMc := 𝔫.two_mul_L_le_mul_pow_eMc
  have h₁ := hX.isActive.oldOrder_lt_baseOrder
  have h₂ := hX.isActive.baseOrder_add_one_lt
  have hL₁ : (1 : ℝ) ≤ C.L := by exact_mod_cast C.L_pos
  have hlog₀ : 0 ≤ Real.log C.L := Real.log_nonneg hL₁
  set j := (𝒟).toDomSeq.sc x with hj
  set y := SmallFieldBlocks.bc (𝒟).toDomSeq x with hy
  have hjh : j ≤ P.oldOrder n := hX.sc_stageLocalSeq_zero_le hL 𝔫 (oldNbhd_mono (by norm_num) hx)
  have hy₄ : y ∈ ℓ.oldNbhd X (P.oldOrder n) 4 :=
    hX.bc_stageLocalSeq_zero_mem_oldNbhd hL 𝔫 (by norm_num) hx
  have hsj := C.spacing_pos j
  intro c
  have hd₀ := (𝒟).siteDist_nonneg y ((𝒟).lbondCentre c)
  change ‖b c‖ ≤ _ * Real.exp (δ * (𝒟).siteDist y ((𝒟).lbondCentre c))
  have hexp : 1 ≤ Real.exp (δ * (𝒟).siteDist y ((𝒟).lbondCentre c)) :=
    Real.one_le_exp (mul_nonneg hδ hd₀)
  by_cases hc : c.scale < P.baseOrder C n ∧ (c.1.2.2, (𝒟).lbondSite c) ∈
      C.bondsMeeting c.scale c.2.1 (ℓ.treatedBox P X)
  · -- the bonds of the layers `i < n₀` of the box
    have h := DomainSeq.rowGrowthLE_of_le_spacing (D := 𝒟) h𝔫 hδ (by linarith) hβ hβ₂
      (b := fun c ↦ if c.scale < P.baseOrder C n ∧ (c.1.2.2, (𝒟).lbondSite c) ∈
        C.bondsMeeting c.scale c.2.1 (ℓ.treatedBox P X) then b c else 0) (fun c ↦ by
        split_ifs with h
        · exact hbΛ c h.1 h.2
        · rw [norm_zero]
          have := C.spacing_pos c.scale
          positivity) x c
    simp only [ite_eq_left hc] at h
    refine h.trans (mul_le_mul_of_nonneg_right (add_le_add_left ?_ _) (Real.exp_nonneg _))
    have := pow_le_pow_right₀ hL₁ (by norm_num : 2 ≤ 3)
    gcongr
  obtain hbc | hbc := eq_or_ne (b c) 0
  · rw [hbc, norm_zero]
    positivity
  have hc₁ : (c.1.2.2, (𝒟).lbondSite c) ∉
      C.bondsMeeting c.scale c.2.1 (ℓ.oldNbhd X (P.oldOrder n) 1) := fun h ↦ hbc (hb₀ c h)
  have hΛ : ℓ.oldNbhd X (P.oldOrder n) 7 ⊆ ℓ.treatedBox P X :=
    (hX.oldNbhd_subset_oldNbhd le_rfl h₁ (by omega) (by norm_num)).trans
      (oldNbhd_mono (Nat.zero_le _))
  -- the bond starts outside `W_h^{∼7}`, and the way to it meets the layer `n₀ - 1`
  have hc₇ : (𝒟).lbondCentre c ∉ ℓ.oldNbhd X (P.oldOrder n) 7 := fun h ↦ hc
    ⟨(hX.eq_oldOrder_of_mem_layerBonds_stageLocalSeq_zero hL 𝔫 ((𝒟).mem_layerBonds_lbondSite c) h
      hc₁).trans_lt h₁, Scales.mem_bondsMeeting.2 (.inl (hΛ h))⟩
  have hdR : (3 * (C.L * C.M * C.R (P.oldOrder n + 1)) : ℝ) ≤
      (𝒟).siteDist y ((𝒟).lbondCentre c) := by
    exact_mod_cast hX.mul_le_siteDist_of_notMem_oldNbhd hL 𝔫 (k := 4) (r := 3) (by norm_num) hy₄ hc₇
  have hyj : y ∉ (𝒟).Ω (j + 1) := (𝒟).bc_notMem_Ω_sc_succ x
  have hdj : ((27 * C.L ^ 𝔫.cubeTest.eMc : ℕ) : ℝ) * ((P.baseOrder C n - 2 - j : ℕ) : ℝ) ≤
      (𝒟).siteDist y ((𝒟).lbondCentre c) := by
    obtain ⟨m, hm, hmeet⟩ : ∃ m, P.baseOrder C n - 1 ≤ m ∧
        (𝒟).PathsMeet m y ((𝒟).lbondCentre c) := by
      by_cases hs : c.scale < P.baseOrder C n
      · refine ⟨_, le_rfl, hX.pathsMeet_stageLocalSeq_zero_of_notMem_treatedBox hL 𝔫
          (oldNbhd_mono (by norm_num) hy₄) fun h ↦ hc ⟨hs, Scales.mem_bondsMeeting.2 (.inl h)⟩⟩
      · exact ⟨c.scale - 1, by omega, (𝒟).pathsMeet_lbondSite h𝔫 _ c⟩
    obtain h | h := le_or_gt (P.baseOrder C n) (2 + j)
    · rw [show P.baseOrder C n - 2 - j = 0 by omega, Nat.cast_zero, mul_zero]
      exact hd₀
    · refine le_trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)) (hmeet.le_siteDist hyj)
      have : (P.baseOrder C n - 2 - j : ℕ) + j + 1 ≤ m := by omega
      have : ((P.baseOrder C n - 2 - j : ℕ) : ℝ) + j + 1 ≤ m := by exact_mod_cast this
      linarith
  -- the two factors
  have hexp₁ : (C.L : ℝ) ^ (P.baseOrder C n - 2 - j) ≤
      Real.exp (δ / 2 * (𝒟).siteDist y ((𝒟).lbondCentre c)) := by
    rw [← Real.exp_log (by positivity : (0 : ℝ) < (C.L : ℝ) ^ (P.baseOrder C n - 2 - j)),
      Real.log_pow]
    refine Real.exp_le_exp.2 ?_
    have h := mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg (α := ℝ) (P.baseOrder C n - 2 - j))
    have h' := mul_le_mul_of_nonneg_left hdj hδ
    linarith
  have hexp₂ : (C.R (P.oldOrder n + 1) : ℝ) ≤
      Real.exp (δ / 2 * (𝒟).siteDist y ((𝒟).lbondCentre c)) := by
    have hLM : ((27 * C.L ^ 𝔫.cubeTest.eMc : ℕ) : ℝ) ≤ C.L * C.M := by
      exact_mod_cast Nat.mul_le_mul (by omega : 27 ≤ C.L)
        (Nat.pow_le_pow_right C.L_pos 𝔫.eMc_le_eM)
    have hlog₁ : 1 ≤ Real.log C.L := by
      rw [Real.le_log_iff_exp_le (by linarith)]
      have : (28 : ℝ) ≤ C.L := by exact_mod_cast hL
      linarith [Real.exp_one_lt_three]
    have h := (by linarith : (2 : ℝ) ≤ _).trans (hlog.trans (mul_le_mul_of_nonneg_left hLM hδ))
    refine (by linarith [Real.add_one_le_exp (C.R (P.oldOrder n + 1) : ℝ)] :
      (C.R (P.oldOrder n + 1) : ℝ) ≤ Real.exp (C.R (P.oldOrder n + 1))).trans
        (Real.exp_le_exp.2 ?_)
    have h₃ := mul_le_mul_of_nonneg_right h (Nat.cast_nonneg (α := ℝ) (C.R (P.oldOrder n + 1)))
    have h₄ := mul_le_mul_of_nonneg_left hdR hδ
    linarith [Nat.cast_nonneg (α := ℝ) (C.R (P.oldOrder n + 1))]
  have hn := hX.spacing_le_mul_of_le_oldOrder hjh
  have hexp₃ : Real.exp (δ / 2 * (𝒟).siteDist y ((𝒟).lbondCentre c)) *
      Real.exp (δ / 2 * (𝒟).siteDist y ((𝒟).lbondCentre c)) =
        Real.exp (δ * (𝒟).siteDist y ((𝒟).lbondCentre c)) := by
    rw [← Real.exp_add]
    ring_nf
  calc ‖b c‖ ≤ β * C.spacing n + β₂ := hbn c
    _ ≤ β * (C.spacing j * (C.L ^ 3 * Real.exp (δ / 2 * (𝒟).siteDist y ((𝒟).lbondCentre c)) *
          Real.exp (δ / 2 * (𝒟).siteDist y ((𝒟).lbondCentre c)))) +
        β₂ * Real.exp (δ * (𝒟).siteDist y ((𝒟).lbondCentre c)) :=
      add_le_add (mul_le_mul_of_nonneg_left (hn.trans (by gcongr)) hβ)
        (le_mul_of_one_le_right hβ₂ hexp)
    _ = _ := by
      rw [mul_assoc (_ ^ 3), hexp₃]
      ring

end Label.IsSmallOld

end CoreLean.WilsonLoop
