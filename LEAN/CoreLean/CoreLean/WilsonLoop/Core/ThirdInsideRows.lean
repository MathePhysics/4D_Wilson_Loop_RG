module

public import CoreLean.WilsonLoop.Core.BoundaryFieldThird
public import CoreLean.WilsonLoop.Core.OldRegionWeight

/-!
# Rows which decay into the old region of a component

Core (`BALABAN_CORE.tex`), the proof of `prop:third-inside`.  Around the old region `W_h` of a treated
component the data of the third configuration `c₁` differ from their regular data only on the bonds
with no end in `W_h^{∼1}`.  The difference is at most `b°` in `Y_h = W_h^{∼3}` at the distance `σ/16`
from the complement of `Y_h`, `σ = M R_{h+1} a_{h+1}`, and it may be larger elsewhere: outside `Y_h`,
and at the bonds of a sequence localised to `Y_h` along its boundary.  Seen from a site of `Y_h` at the
distance `σ/8` from the complement, those bonds are at the weighted distance `L M R_{h+1}/16`, and a
path from a layer `j < h` to a bond with a difference crosses the layers between `j` and `h`.  So the
rows of the difference grow from there with the number `(b° + e^{-κLMR_{h+1}/16}β) λ_j`, as in the first
line of `eq:third-inside-bounds`.

The sequence is any one which has around the component the layers of the label
(`Label.HasOldLayers`): that of the label localised to `Y₁`, or to `Y_h`.  So the estimate applies to
`c₁` on its whole domain `Y₁`.  The Core first restricts `c₁` to `Y_h`, with new data at the boundary
bonds; this step is not needed.

## Main definitions

* `Label.thirdInsideSites`: the set `Y_h^-`, with a fraction of `σ` as a parameter.
* `Label.HasOldLayers`: in `Y_h` a sequence has no layer above `h`, and in `Y_h^-` off `W_h` the layer
  `h`.

## Main statements

* `Label.HasOldLayers.rowGrowthLE`: the growth of the rows.
* `Label.IsSmallOld.hasOldLayers_labelSeqOn`: the sequence of the third configuration has the layers.

## References

* Core `prop:third-inside`, `eq:third-inside-bounds`, `lem:distance`(ii).
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop.Label

open SequenceIndex

variable {N : ℕ} {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : OperationParams}
  {X : Finset (C.pi n ℓ.ord_le).Idx}

variable (ℓ P X) in
/-- **The set `Y_h^-`** (Core, `prop:third-inside`, for `q = 8`): the sites of `Y_h = W_h^{∼3}` at a
distance of at least `σ/q` from the complement of `Y_h`, with `σ = M R_{h+1} a_{h+1}`. -/
def thirdInsideSites (q : ℕ) : Finset (Site C.size) :=
  {x ∈ ℓ.oldNbhd X (P.oldOrder n) 3 | ∀ y ∉ ℓ.oldNbhd X (P.oldOrder n) 3,
    C.M * C.R (P.oldOrder n + 1) * C.L ^ (P.oldOrder n + 1) ≤ q * Blocks.dinf x y}

/-- **`Y_h^-` contains `W_h^{∼2}`** (Core, `prop:third-inside`), for `q ≥ 1`. -/
theorem oldNbhd_two_subset_thirdInsideSites (hh : P.oldOrder n < n) {q : ℕ} (hq : 1 ≤ q) :
    ℓ.oldNbhd X (P.oldOrder n) 2 ⊆ ℓ.thirdInsideSites P X q := fun x hx ↦
  mem_filter.2 ⟨oldNbhd_mono (by norm_num) hx, fun y hy ↦ by
    have h := distGE_oldNbhd hh 2 1 x hx y (mem_compl.2 hy)
    rw [one_mul] at h
    exact (h.trans (Nat.sub_le _ _)).trans (Nat.le_mul_of_pos_left _ hq)⟩

variable (ℓ P X) in
/-- **A sequence has around the old region the layers of the label** (Core, the second and the third of
the facts in the proof of `prop:third-inside`): in `W_h^{∼3}` no layer above `h`, and in `Y_h^-` off
`W_h` the layer `h`. -/
structure HasOldLayers {e R : ℕ} {he : e ≤ C.mT} (D : DomainSeq C.toScales e he R) : Prop where
  notMem : ∀ x ∈ ℓ.oldNbhd X (P.oldOrder n) 3, x ∉ D.Ω (P.oldOrder n + 1)
  mem : ∀ x ∈ ℓ.thirdInsideSites P X 8, x ∉ ℓ.oldNbhd X (P.oldOrder n) 0 → x ∈ D.Ω (P.oldOrder n)

namespace HasOldLayers

variable {e R : ℕ} {he : e ≤ C.mT} [NeZero R] {D : DomainSeq C.toScales e he R}

/-- **The complement of `Y_h` and a collar of it are far from `Y_h^-`** (Core, the proof of
`prop:third-inside`: "its weighted length is at least `LMR_{h+1}/16`"), up to the number `1`. -/
theorem le_siteDist (hD : ℓ.HasOldLayers P X D) {x y : Site C.size}
    (hx : x ∈ ℓ.thirdInsideSites P X 8) (hy : y ∉ ℓ.thirdInsideSites P X 16) :
    (C.L * C.M * C.R (P.oldOrder n + 1) : ℝ) / 16 - 1 ≤ D.siteDist x y := by
  obtain ⟨-, hx⟩ := mem_filter.1 hx
  obtain ⟨σ, hσ⟩ : ∃ σ, σ = C.M * C.R (P.oldOrder n + 1) * C.L ^ (P.oldOrder n + 1) := ⟨_, rfl⟩
  have hσ₁ : 1 ≤ σ := hσ ▸ C.one_le_M_mul_R_mul_pow (P.oldOrder n + 1)
  have hxy : (σ - 1) / 16 ≤ Blocks.dinf y x := by
    rw [thirdInsideSites, mem_filter, not_and] at hy
    rw [← hσ] at hx hy
    by_cases hy₃ : y ∈ ℓ.oldNbhd X (P.oldOrder n) 3
    · obtain ⟨z, hz, hyz⟩ : ∃ z ∉ ℓ.oldNbhd X (P.oldOrder n) 3, 16 * Blocks.dinf y z < σ := by
        simpa using hy hy₃
      have h₁ := hx z hz
      have h₂ := Blocks.dinf_triangle x y z
      rw [Blocks.dinf_comm x y] at h₂
      omega
    · have := hx y hy₃
      rw [Blocks.dinf_comm] at this
      omega
  rw [← hσ] at hx
  have key := D.div_pow_le_siteDist_of_ball (m := P.oldOrder n) (r := (σ - 1) / 16) (x := y) (y := x)
    (fun w hw ↦ hD.notMem w (by_contra fun h ↦ by
      have := hx w h
      omega)) hxy
  rw [DomainSeq.siteDist_comm]
  refine le_trans ?_ key
  have hL₁ : (1 : ℝ) ≤ (C.L : ℝ) ^ P.oldOrder n := one_le_pow₀ (by exact_mod_cast C.L_pos)
  have hL₀ : (0 : ℝ) < (C.L : ℝ) ^ P.oldOrder n := by linarith only [hL₁]
  rw [le_div_iff₀ hL₀]
  have h₁ : (σ : ℝ) ≤ 16 * ((σ - 1) / 16 : ℕ) + 16 := by
    exact_mod_cast (by omega : σ ≤ 16 * ((σ - 1) / 16) + 16)
  have h₂ : (σ : ℝ) = C.L * C.M * C.R (P.oldOrder n + 1) * C.L ^ P.oldOrder n := by
    rw [hσ, pow_succ]
    push_cast
    ring
  rw [h₂] at h₁
  linarith only [h₁, hL₁]

/-- **The growth of the rows seen from `Y_h^-`** (Core, the proof of `prop:third-inside`): let the rows
vanish at the bonds with the first end in `W_h^{∼1}`, let them be at most `β₀` at the bonds with the
first end in `Y_h` at the distance `σ/16` from the complement, and at most `β` elsewhere.  From the centre of the block of a site `x ∈ Y_h^-` of
the layer `j` they have the growth `2κ` with the number
`e^{5κ}(β₀ + e^{-κLMR_{h+1}/16}β) λ_j`, for `16 log L ≤ κ RM_c`. -/
theorem rowGrowthLE (hD : ℓ.HasOldLayers P X D) (hh : P.oldOrder n < n) {κ : ℝ} (hκ : 0 ≤ κ)
    (hlog : 16 * Real.log C.L ≤ κ * ((R * C.L ^ e : ℕ) : ℝ))
    {b : LBond D.toSeqDom → Matrix (Fin N) (Fin N) ℂ} {β₀ β : ℝ} (hβ₀ : 0 ≤ β₀) (hβ : 0 ≤ β)
    (h₀ : ∀ c, D.lbondCentre c ∈ ℓ.oldNbhd X (P.oldOrder n) 1 → b c = 0)
    (h₁ : ∀ c, D.lbondCentre c ∈ ℓ.thirdInsideSites P X 16 → ‖b c‖ ≤ β₀)
    (h₂ : ∀ c, ‖b c‖ ≤ β) {x : Site C.size} (hx : x ∈ ℓ.thirdInsideSites P X 8) :
    D.RowGrowthLE b (2 * κ) (Real.exp (5 * κ) *
      (β₀ + Real.exp (-(κ * (C.L * C.M * C.R (P.oldOrder n + 1) / 16))) * β) *
        oldLayerDecay C.L (P.oldOrder n) (D.toDomSeq.sc x)) (SmallFieldBlocks.bc D.toDomSeq x) := by
  intro c
  obtain ⟨T, hT⟩ : ∃ T : ℝ, T = C.L * C.M * C.R (P.oldOrder n + 1) / 16 := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w, w = oldLayerDecay C.L (P.oldOrder n) (D.toDomSeq.sc x) := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ d, d = D.siteDist (SmallFieldBlocks.bc D.toDomSeq x) (D.lbondCentre c) :=
    ⟨_, rfl⟩
  obtain ⟨d', hd'⟩ : ∃ d', d' = D.siteDist x (D.lbondCentre c) := ⟨_, rfl⟩
  have hw₀ : 0 ≤ w := hw ▸ oldLayerDecay_nonneg _ _ _
  have hdd : d' ≤ 2 + d := by
    rw [hd, hd']
    exact (D.siteDist_triangle x (SmallFieldBlocks.bc D.toDomSeq x) (D.lbondCentre c)).trans
      (add_le_add_left (D.siteDist_bc_le x) _)
  have hE := Real.exp_nonneg (-(κ * T))
  have hS : 0 ≤ β₀ + Real.exp (-(κ * T)) * β := add_nonneg hβ₀ (mul_nonneg hE hβ)
  change ‖b c‖ ≤ Real.exp (5 * κ) * _ * _ * Real.exp (2 * κ * D.siteDist _ (D.lbondCentre c))
  rw [← hT, ← hw, ← hd]
  by_cases hbc : b c = 0
  · rw [hbc, norm_zero]
    positivity
  have hc₁ : D.lbondCentre c ∉ ℓ.oldNbhd X (P.oldOrder n) 1 := fun h ↦ hbc (h₀ c h)
  have hd₀ : 0 ≤ d' := hd' ▸ D.siteDist_nonneg _ _
  -- the size of the row
  have hA : ‖b c‖ ≤ Real.exp κ * (β₀ + Real.exp (-(κ * T)) * β) * Real.exp (κ * d') := by
    have he : 1 ≤ Real.exp (κ * d') := Real.one_le_exp (mul_nonneg hκ hd₀)
    have he₁ : 1 ≤ Real.exp κ := Real.one_le_exp hκ
    by_cases hc₃ : D.lbondCentre c ∈ ℓ.thirdInsideSites P X 16
    · refine (h₁ c hc₃).trans ((le_add_of_nonneg_right (mul_nonneg hE hβ)).trans ?_)
      exact (le_mul_of_one_le_left hS he₁).trans (le_mul_of_one_le_right (by positivity) he)
    · have hfar := hD.le_siteDist hx hc₃
      rw [← hT, ← hd'] at hfar
      have h₃ : (1 : ℝ) ≤ Real.exp κ * Real.exp (-(κ * T)) * Real.exp (κ * d') := by
        rw [← Real.exp_add, ← Real.exp_add]
        refine Real.one_le_exp ?_
        have := mul_le_mul_of_nonneg_left hfar hκ
        linarith only [this]
      calc ‖b c‖ ≤ β := h₂ c
        _ ≤ (Real.exp κ * Real.exp (-(κ * T)) * Real.exp (κ * d')) * β := le_mul_of_one_le_left hβ h₃
        _ = Real.exp κ * (Real.exp (-(κ * T)) * β) * Real.exp (κ * d') := by ring
        _ ≤ _ := by gcongr; exact le_add_of_nonneg_left hβ₀
  -- the layers between the site and the bond
  have hB : 1 ≤ w * Real.exp (κ * d') := by
    have hlay : ((R * C.L ^ e : ℕ) : ℝ) * ((P.oldOrder n - D.toDomSeq.sc x - 1 : ℕ) : ℝ) ≤ d' := by
      obtain h | h := le_or_gt (P.oldOrder n) (D.toDomSeq.sc x)
      · rw [show P.oldOrder n - D.toDomSeq.sc x - 1 = 0 by omega, Nat.cast_zero, mul_zero]
        exact hd₀
      · have hxW : x ∈ ℓ.oldNbhd X (P.oldOrder n) 0 := by_contra fun hx₀ ↦
          h.not_ge ((D.toDomSeq.mem_iff x _).1 (hD.mem x hx hx₀))
        have hpath : D.PathsMeet (P.oldOrder n) x (D.lbondCentre c) :=
          .of_neighbours (A := ℓ.oldNbhd X (P.oldOrder n) 0) (fun u hu v hv huv ↦
            hD.mem v (oldNbhd_two_subset_thirdInsideSites hh (by norm_num) (oldNbhd_mono (by norm_num)
              (mem_oldNbhd_succ_of_dinf_le_two_mul hh hu
                (huv.trans (Nat.mul_pos two_pos (pow_pos C.L_pos _)))))) hv) hxW
              fun h ↦ hc₁ (oldNbhd_mono (Nat.zero_le _) h)
        refine le_of_eq_of_le ?_ (hd' ▸ hpath.le_siteDist (j := D.toDomSeq.sc x) fun hmem ↦
          (Nat.lt_irrefl _) ((D.toDomSeq.mem_iff x _).1 hmem))
        rw [Nat.sub_sub, Nat.cast_sub h]
        push_cast
        ring
    have h := exp_neg_mul_le_oldLayerDecay C.L_pos hlog (P.oldOrder n) (D.toDomSeq.sc x)
    rw [← hw, mul_assoc] at h
    calc (1 : ℝ) ≤ Real.exp (-(κ * (((R * C.L ^ e : ℕ) : ℝ) *
          ((P.oldOrder n - D.toDomSeq.sc x - 1 : ℕ) : ℝ)))) * Real.exp (κ * d') := by
          rw [← Real.exp_add]
          refine Real.one_le_exp ?_
          have := mul_le_mul_of_nonneg_left hlay hκ
          linarith only [this]
      _ ≤ _ := mul_le_mul_of_nonneg_right h (Real.exp_nonneg _)
  calc ‖b c‖ ≤ Real.exp κ * (β₀ + Real.exp (-(κ * T)) * β) * Real.exp (κ * d') := hA
    _ ≤ Real.exp κ * (β₀ + Real.exp (-(κ * T)) * β) * Real.exp (κ * d') *
        (w * Real.exp (κ * d')) := le_mul_of_one_le_right (by positivity) hB
    _ = (β₀ + Real.exp (-(κ * T)) * β) * w * Real.exp (κ + 2 * κ * d') := by
      rw [Real.exp_add, show 2 * κ * d' = κ * d' + κ * d' by ring, Real.exp_add]
      ring
    _ ≤ (β₀ + Real.exp (-(κ * T)) * β) * w * Real.exp (5 * κ + 2 * κ * d) := by
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (mul_nonneg hS hw₀)
      have := mul_le_mul_of_nonneg_left hdd hκ
      linarith only [this]
    _ = _ := by rw [Real.exp_add]; ring

end HasOldLayers

/-- **The sequence of the third configuration has the layers of the label around the old region** (Core,
the proof of `prop:third-inside`), for a domain `Y₁` which contains the component. -/
theorem IsSmallOld.hasOldLayers_labelSeqOn {G : GaugeGroup N} (hX : ℓ.IsSmallOld P X) (hL : 28 ≤ C.L)
    (𝔫 : StageNumbers C G) {Y₁ : Finset (Site C.size)} (hY : (C.pi n ℓ.ord_le).unionSites X ⊆ Y₁) :
    ℓ.HasOldLayers P X (ℓ.labelSeqOn 𝔫.toBoundaryParams Y₁) where
  notMem x hx h := hX.notMem_Ω_of_mem_oldNbhd_three hx (DomainSeq.localisedSeq_Ω_subset _ h)
  mem x hx hx₀ := by
    have h := hX.mem_stageLocalSeq_zero_Ω hL 𝔫 le_rfl hX.oldOrder_lt 
      (oldNbhd_mono (by norm_num) (mem_filter.1 hx).1) hx₀
    exact mem_inter.2 ⟨hX.stageLocalSeq_zero_Ω_subset hL 𝔫 _ h,
      minimalSeq_Ω_mono hY _ (DomainSeq.localisedSeq_Ω_subset_minimalSeq _ h)⟩

end CoreLean.WilsonLoop.Label

end
