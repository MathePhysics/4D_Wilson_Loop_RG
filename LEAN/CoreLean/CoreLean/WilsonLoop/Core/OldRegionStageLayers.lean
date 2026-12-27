module

public import CoreLean.WilsonLoop.Core.OldRegionCollar
public import CoreLean.WilsonLoop.Core.LastTestsSupports
public import CoreLean.WilsonLoop.Core.LayerGain

/-!
# The layers of all the stages near the old region — `prop:wilson-local-complex`

The sequences `𝒮^X_m` of the stages of a small and old component `X` increase with the stage `m`,
and near the old region `W_h` they are the same: `W_h^{∼3} = Z''_{h+1}` does not meet the domains of
an index above `h`, and `W_h^{∼3} \ W_h` lies in `Ω_h`.  So three statements which
`Core/OldRegionCollar.lean` proves for the first stage in `W_h^{∼8}` hold at every stage in
`W_h^{∼3}`: the layers have indices of at most `h` and are the layer `h` outside `W_h`
(`sc_stageLocalSeq_zero_le`, `sc_stageLocalSeq_zero_eq`), and the centre of the block of a site lies
in the next neighbourhood (`bc_stageLocalSeq_zero_mem_oldNbhd`).  For a stage `m > 0` the domain of
the index `h + 1` may meet `W_h^{∼8}`, so that neither set of statements follows from the other, and
the distances to the complement of `W_h^{∼7}` are those in the unit `a_{h+1}`.  The bonds of the
layers near `W_h` and their number are treated for the first stage only.  Step B of the proof of
`prop:wilson-local-complex` of the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`) uses the general
stages for the response to the fields `B_j`.

## Main statements

* `CoreLean.WilsonLoop.Label.IsSmallOld.sc_stageLocalSeq_le`,
  `CoreLean.WilsonLoop.Label.IsSmallOld.le_sc_stageLocalSeq`: the layers of a stage in `W_h^{∼3}`.
* `CoreLean.WilsonLoop.Label.IsSmallOld.div_three_le_siteDist`: the weighted distance of
  points of `W_h^{∼3}` at the `ℓ^∞`-distance of half the side of the cubes of `𝗋_{h+1}`.

## References

* Core, `def:reduced-regions`, `prop:wilson-local-complex` (Step B, (B1)(iii)–(iv)),
  `lem:distance`.
-/

@[expose] public section

open Finset

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SequenceIndex

variable {N : ℕ} {G : GaugeGroup N}

/-- A path which meets a domain meets a larger one. -/
theorem DomainSeq.PathsMeet.mono {S : Scales} {e e' : ℕ} {he : e ≤ S.mT} {he' : e' ≤ S.mT}
    {R R' : ℕ} {D : DomainSeq S e he R} {D' : DomainSeq S e' he' R'} {m : ℕ} {x y : Site S.size}
    (h : D.PathsMeet m x y) (hD : D.Ω m ⊆ D'.Ω m) : D'.PathsMeet m x y := fun P ↦ by
  obtain ⟨t, ht, hmem⟩ := h P
  exact ⟨t, ht, Scales.toTorus_mono hD hmem⟩

namespace Label.IsSmallOld

variable {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : OperationParams}
  {X : Finset (C.pi n ℓ.ord_le).Idx} (hX : ℓ.IsSmallOld P X) (hL : 28 ≤ C.L) (𝔫 : StageNumbers C G)

variable {m : ℕ} (hm : m ≤ P.depth)
include hm

/-- **The domains of a stage in `X` do not meet the reduced region of the same index**, `h < i`
(Core, `eq:reduced-domains`). -/
theorem notMem_stageLocalSeq_Ω_of_mem_reducedRegion {i : ℕ} (hi : P.oldOrder n < i)
    {x : Site C.size} (hx : x ∈ ℓ.reducedRegion P X i) : x ∉ (hX.stageLocalSeq hL 𝔫 m).Ω i :=
  fun h ↦ (mem_reducedΩ_iff_of_mem_unionSites hi (hX.reducedRegion_subset_unionSites i hx)).1 (by
    have h := DomainSeq.localisedSeq_Ω_subset i (hX.stageLocalSeq_Ω_mono hL 𝔫 hm i h)
    rwa [stageSeq_Ω, stageΩ_depth hX.isActive.depth_lt.le] at h) hx

/-- `W_h^{∼3}` does not meet the domain of the index `h + 1` of a stage. -/
theorem notMem_stageLocalSeq_Ω_of_mem_oldNbhd {x : Site C.size}
    (hx : x ∈ ℓ.oldNbhd X (P.oldOrder n) 3) :
    x ∉ (hX.stageLocalSeq hL 𝔫 m).Ω (P.oldOrder n + 1) :=
  hX.notMem_stageLocalSeq_Ω_of_mem_reducedRegion hL 𝔫 hm (Nat.lt_succ_self _)
    (by rwa [hX.reducedRegion_oldOrder_add_one])

/-- `W_h^{∼7}` does not meet the domain of the index `h + 2` of a stage. -/
theorem notMem_stageLocalSeq_Ω_add_two {x : Site C.size}
    (hx : x ∈ ℓ.oldNbhd X (P.oldOrder n) 7) :
    x ∉ (hX.stageLocalSeq hL 𝔫 m).Ω (P.oldOrder n + 2) := by
  have h₁ := hX.isActive.oldOrder_lt_baseOrder
  have h₂ := hX.isActive.baseOrder_add_one_lt
  exact hX.notMem_stageLocalSeq_Ω_of_mem_reducedRegion hL 𝔫 hm (by omega)
    (hX.oldNbhd_one_subset_reducedRegion_succ (j := P.oldOrder n + 1) (by omega) (by omega)
      (oldNbhd_mono (Nat.zero_le _) (hX.oldNbhd_subset_oldNbhd_succ le_rfl (by omega)
        (by norm_num) hx)))

/-- **The layers of a stage in `W_h^{∼3}`** have indices of at most `h`. -/
theorem sc_stageLocalSeq_le {x : Site C.size} (hx : x ∈ ℓ.oldNbhd X (P.oldOrder n) 3) :
    (hX.stageLocalSeq hL 𝔫 m).toDomSeq.sc x ≤ P.oldOrder n :=
  (hX.stageLocalSeq hL 𝔫 m).sc_le_of_notMem (hX.notMem_stageLocalSeq_Ω_of_mem_oldNbhd hL 𝔫 hm hx)

omit hm in
/-- **`W_h^{∼3} \ W_h` belongs to the layer `h` of every stage.** -/
theorem le_sc_stageLocalSeq {x : Site C.size} (hx : x ∈ ℓ.oldNbhd X (P.oldOrder n) 3)
    (hx₀ : x ∉ ℓ.oldNbhd X (P.oldOrder n) 0) :
    P.oldOrder n ≤ (hX.stageLocalSeq hL 𝔫 m).toDomSeq.sc x :=
  ((hX.stageLocalSeq hL 𝔫 m).toDomSeq.mem_iff x _).1 (hX.stageLocalSeq_Ω_mono hL 𝔫 (Nat.zero_le m) _
    (hX.mem_stageLocalSeq_zero_Ω hL 𝔫 le_rfl hX.oldOrder_lt (oldNbhd_mono (by norm_num) hx) hx₀))

/-- The centre of the block of a site of `W_h^{∼k}` for a stage lies in `W_h^{∼(k+1)}`, `k ≤ 3`. -/
theorem bc_stageLocalSeq_mem_oldNbhd {k : ℕ} (hk : k ≤ 3) {x : Site C.size}
    (hx : x ∈ ℓ.oldNbhd X (P.oldOrder n) k) :
    SmallFieldBlocks.bc (hX.stageLocalSeq hL 𝔫 m).toDomSeq x ∈
      ℓ.oldNbhd X (P.oldOrder n) (k + 1) := by
  refine Label.mem_oldNbhd_succ_of_dinf_le hX.oldOrder_lt hx ?_
  have h₁ := SmallFieldBlocks.dinf_bc_lt (S := (hX.stageLocalSeq hL 𝔫 m).toDomSeq) x
  have h₂ : C.L ^ (hX.stageLocalSeq hL 𝔫 m).toDomSeq.sc x ≤ C.L ^ (P.oldOrder n + 1) :=
    Nat.pow_le_pow_right C.L_pos
      ((hX.sc_stageLocalSeq_le hL 𝔫 hm (oldNbhd_mono hk hx)).trans (Nat.le_succ _))
  have h₃ := C.mul_pow_le_M_mul_R_mul_pow hL (P.oldOrder n + 1)
  change Blocks.dinf _ _ < C.L ^ _ at h₁
  omega

/-- **The weighted distance at a stage from `W_h^{∼4}` to the complement of `W_h^{∼7}`** (Core,
`lem:distance`): `3 M R_{h+1} ≤ d(x, y)`, as only layers of an index of at most `h + 1` lie between
them. -/
theorem three_mul_le_siteDist_of_notMem_oldNbhd {x y : Site C.size}
    (hx : x ∈ ℓ.oldNbhd X (P.oldOrder n) 4) (hy : y ∉ ℓ.oldNbhd X (P.oldOrder n) 7) :
    (3 * (C.M * C.R (P.oldOrder n + 1)) : ℝ) ≤ (hX.stageLocalSeq hL 𝔫 m).siteDist x y := by
  have hd := distGE_oldNbhd (ℓ := ℓ) (X := X) hX.oldOrder_lt 4 3
  have hpos : 0 < C.M * C.R (P.oldOrder n + 1) * C.L ^ (P.oldOrder n + 1) :=
    lt_of_lt_of_le (Nat.mul_pos (by norm_num) (pow_pos C.L_pos _))
      (C.mul_pow_le_M_mul_R_mul_pow hL _)
  have key := (hX.stageLocalSeq hL 𝔫 m).div_pow_le_siteDist_of_ball (m := P.oldOrder n + 1)
    (r := 3 * (C.M * C.R (P.oldOrder n + 1) * C.L ^ (P.oldOrder n + 1))) (x := y) (y := x)
    (fun w hw ↦ hX.notMem_stageLocalSeq_Ω_add_two hL 𝔫 hm (by
      by_contra h
      have := hd x hx w (mem_compl.2 h)
      omega))
    (by
      have := hd x hx y (mem_compl.2 hy)
      rw [Blocks.dinf_comm]
      omega)
  rw [DomainSeq.siteDist_comm]
  refine le_of_eq_of_le ?_ key
  have hL₀ : (0 : ℝ) < C.L := by exact_mod_cast C.L_pos
  push_cast
  field_simp

/-- **The weighted distance at a stage out of a ball in `W_h^{∼3}`** (Core,
`prop:wilson-local-complex`, Step B: "at the weighted distance of at least `½ L M R_{h+1}`"): if the
sites within half the side `σ = M R_{h+1} L^{h+1}` of the cubes of `𝗋_{h+1}` of a site `x`, less
one, lie in `W_h^{∼3}`, and `y` is not nearer to `x`, then `⅓ L M R_{h+1} ≤ d(x, y)`.

The constant is `⅓` and not the `½` of the Core, as the side `σ` may be odd and `y` may be one step
nearer than `½σ`: the ball which is known to lie in `W_h^{∼3}` has the radius `⌊(σ - 2)/2⌋`, which
is less than `½σ` and at least `⅓σ`. -/
theorem div_three_le_siteDist {x y : Site C.size}
    (hx : ∀ w, 2 * Blocks.dinf x w + 2 ≤
      C.M * C.R (P.oldOrder n + 1) * C.L ^ (P.oldOrder n + 1) → w ∈ ℓ.oldNbhd X (P.oldOrder n) 3)
    (hxy : C.M * C.R (P.oldOrder n + 1) * C.L ^ (P.oldOrder n + 1) ≤ 2 * Blocks.dinf x y + 2) :
    (C.L * C.M * C.R (P.oldOrder n + 1) : ℝ) / 3 ≤ (hX.stageLocalSeq hL 𝔫 m).siteDist x y := by
  obtain ⟨σ, hσ⟩ : ∃ σ, σ = C.M * C.R (P.oldOrder n + 1) * C.L ^ (P.oldOrder n + 1) := ⟨_, rfl⟩
  have h28 : 28 ≤ σ := by
    rw [hσ]
    exact (Nat.le_mul_of_pos_right _ (pow_pos C.L_pos _)).trans
      (C.mul_pow_le_M_mul_R_mul_pow hL _)
  rw [← hσ] at hx hxy
  have key := (hX.stageLocalSeq hL 𝔫 m).div_pow_le_siteDist_of_ball (m := P.oldOrder n)
    (r := (σ - 2) / 2) (x := y) (y := x)
    (fun w hw ↦ hX.notMem_stageLocalSeq_Ω_of_mem_oldNbhd hL 𝔫 hm (hx w (by omega)))
    (by rw [Blocks.dinf_comm]; omega)
  rw [DomainSeq.siteDist_comm]
  refine le_trans ?_ key
  have hL₀ : (0 : ℝ) < C.L := by exact_mod_cast C.L_pos
  have h₃ : (σ : ℝ) ≤ 3 * ((σ - 2) / 2 : ℕ) := by exact_mod_cast (by omega : σ ≤ 3 * ((σ - 2) / 2))
  rw [div_le_div_iff₀ (by norm_num) (by positivity)]
  refine le_trans (le_of_eq ?_) (h₃.trans_eq (mul_comm _ _))
  rw [hσ]
  push_cast
  ring

end Label.IsSmallOld

end CoreLean.WilsonLoop
