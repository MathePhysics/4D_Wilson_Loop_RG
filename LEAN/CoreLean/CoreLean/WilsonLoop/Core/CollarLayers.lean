module

public import CoreLean.WilsonLoop.Core.BoxShellCount
public import CoreLean.WilsonLoop.Core.LayerGain
public import CoreLean.WilsonLoop.Core.WilsonTail

/-!
# The fine layers next to the outer boundary of a component — `lem:wilson-tail`

A sequence localised to a component `X` has next to the complement of `X` the layers `0, …, n`,
whatever the label.  The number of the sites there, counted in the units of their layers, is not
bounded in `n`: already the sites of the layer `0` with a neighbour outside of `X` are at least
`(M L^n)³` (`Label.IsSmallOld.pow_three_le_sum_spacing`, `Core/CollarCount.lean`).  So an estimate
of the action near the outer boundary by the count of the sites alone does not suffice for
`lem:wilson-tail`(5) and `prop:wilson-local-complex` of the Core
(`Continuum Limit Drafts/BALABAN_CORE.tex`).

The remedy is the weighted distance.  A path from the outer collar of `X`, the sites at a distance
of less than half the side `M R_n a_n` of the cubes of `𝗋_n` from the complement of `X`, to a site
at a distance of at least `M R_n a_n` passes a shell which lies in `Ω_n`.  So from a site of the
layer `i` the distance is at least `¼ M R_n` and at least about `RM (n - i)`.  The second one gives
any power of `L^{-(n-i)}`, while a site of the layer `i` counts `(a₀/a_i)⁴ = L^{4(n-i)} (a₀/a_n)⁴`.
Together all the sites of `X` count at most `L⁸ (100 L M R_n)⁴`.

## Main statements

* `CoreLean.WilsonLoop.Label.pathsMeet_of_shell`,
  `CoreLean.WilsonLoop.Label.le_siteDist_of_shell`: the paths out of an outer collar of `m/2` sides
  of the cubes of `𝗋_n`, and their weighted length.
* `CoreLean.WilsonLoop.Label.pathsMeet_of_collar`,
  `CoreLean.WilsonLoop.Label.le_siteDist_of_collar`: the case `m = 1`.
* `CoreLean.WilsonLoop.Label.IsSmallOld.mem_stageLocalSeq_Ω_of_collar`: the sequences of the stages
  have the shell in `Ω_n`.
* `CoreLean.WilsonLoop.Label.IsSmallOld.sum_spacing_pow_mul_inv_le`: the count of the sites of `X`
  with the gain of the layers.

## References

* Core, `lem:distance`(ii), `lem:layer-gain`, `lem:wilson-tail`(5), `prop:wilson-local-complex`.
-/

@[expose] public section

open Finset

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks

/-- `(a₀/a_j)⁴ L^{-4(n-j-2)} ≤ L⁸ (a₀/a_n)⁴`. -/
theorem Scales.spacing_div_pow_mul_inv_le (S : Scales) (n j : ℕ) :
    (S.spacing 0 / S.spacing j) ^ 4 * ((S.L : ℝ) ^ (4 * (n - j - 2)))⁻¹ ≤
      S.L ^ 8 * (S.spacing 0 / S.spacing n) ^ 4 := by
  have hL₁ : (1 : ℝ) ≤ S.L := by exact_mod_cast S.L_pos
  have h₀ := S.spacing_pos 0
  have hj := S.spacing_pos j
  have hn := S.spacing_pos n
  have h : S.spacing n / S.spacing j ≤ (S.L : ℝ) ^ (2 + (n - j - 2)) := by
    rw [Scales.spacing_div_spacing, ← zpow_natCast]
    exact zpow_le_zpow_right₀ hL₁ (by omega)
  rw [← div_eq_mul_inv, div_le_iff₀ (by positivity)]
  calc (S.spacing 0 / S.spacing j) ^ 4
      = (S.spacing 0 / S.spacing n) ^ 4 * (S.spacing n / S.spacing j) ^ 4 := by
        rw [← mul_pow, div_mul_div_cancel₀ hn.ne']
    _ ≤ (S.spacing 0 / S.spacing n) ^ 4 * ((S.L : ℝ) ^ (2 + (n - j - 2))) ^ 4 := by gcongr
    _ = _ := by
      rw [← pow_mul, show (2 + (n - j - 2)) * 4 = 8 + 4 * (n - j - 2) by ring, pow_add]
      ring

namespace Label

variable {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {X : Finset (C.pi n ℓ.ord_le).Idx}

local notation "width" => C.M * C.R n * C.L ^ n

/-! ### The paths out of the outer collar -/

section Paths

variable {e : ℕ} {he : e ≤ C.mT} {R : ℕ} [NeZero R] {D : DomainSeq C.toScales e he R}
  {z u : Site C.size} {m : ℕ}

/-- The set of the sites within `(2m + 1)/4` sides of the cubes of `𝗋_n` of the complement. -/
private def outerSites (ℓ : Label C n) (X : Finset (C.pi n ℓ.ord_le).Idx) (m : ℕ) :
    Finset (Site C.size) :=
  {x | ∃ y ∉ (C.pi n ℓ.ord_le).unionSites X, 4 * dinf x y ≤ (2 * m + 1) * width}

omit [NeZero R] in
private theorem mem_Ω_of_outerSites
    (hD : ∀ v ∈ (C.pi n ℓ.ord_le).unionSites X,
      (∀ y ∉ (C.pi n ℓ.ord_le).unionSites X, (2 * m + 1) * width < 4 * dinf v y) →
      (∃ y ∉ (C.pi n ℓ.ord_le).unionSites X, 4 * dinf v y ≤ (2 * m + 1) * width + 4) →
        v ∈ D.Ω n) :
    ∀ x ∈ ℓ.outerSites X m, ∀ v ∉ ℓ.outerSites X m, dinf x v ≤ 1 → v ∈ D.Ω n := by
  intro x hx v hv hxv
  obtain ⟨y, hy, hxy⟩ := (mem_filter.1 hx).2
  have hfar (w) (hw : w ∉ (C.pi n ℓ.ord_le).unionSites X) :
      (2 * m + 1) * width < 4 * dinf v w := by
    by_contra h
    exact hv (mem_filter.2 ⟨mem_univ _, w, hw, not_lt.1 h⟩)
  refine hD v (by_contra fun h ↦ ?_) hfar ⟨y, hy, ?_⟩
  · have := hfar v h
    rw [dinf_self] at this
    omega
  · have := dinf_triangle v x y
    rw [dinf_comm v x] at this
    omega

omit [NeZero R] in
private theorem bc_mem_outerSites (hL : 28 ≤ C.L) (hn : D.Ω (n + 1) = ∅)
    {y : Site C.size} (hzy : 2 * dinf z y ≤ m * width + 2) :
    4 * dinf (SmallFieldBlocks.bc D.toDomSeq z) y ≤ (2 * m + 1) * width := by
  have h₁ := SmallFieldBlocks.dinf_bc_lt (S := D.toDomSeq) z
  have h₂ : C.L ^ D.toDomSeq.sc z ≤ C.L ^ n :=
    Nat.pow_le_pow_right C.L_pos (D.le_of_mem_Ω hn ((D.toDomSeq.mem_iff z _).2 le_rfl))
  have h₃ := C.two_mul_pow_mul_pow_le_M_mul_R_mul_pow (e := 1)
    (by have := C.eM₂_add_two_le; omega) n n
  have h₆ : 28 * C.L ^ n ≤ C.L ^ 1 * C.L ^ n := Nat.mul_le_mul_right _ (by rwa [pow_one])
  rw [mul_assoc] at h₃
  have h₄ := dinf_triangle (SmallFieldBlocks.bc D.toDomSeq z) z y
  have h₅ := pow_pos C.L_pos n
  rw [dinf_comm (SmallFieldBlocks.bc D.toDomSeq z) z] at h₄
  change dinf _ _ < C.L ^ _ at h₁
  rw [add_mul, one_mul, mul_assoc 2]
  omega

omit [NeZero R] in
/-- **A path from an outer collar of `X` into its interior meets `Ω_n`** (Core, `lem:layer-gain`):
let `D` be a sequence whose domains above `n` are empty, and let `Ω_n` contain the sites of `X`
whose distance from the complement of `X` lies between `(2m + 1)/4` sides `M R_n a_n` of the cubes
of `𝗋_n` and one step more.  Then every path from the centre of the block of a site `z` at a
distance of at most `m/2` sides from the complement (one step more is allowed) to a site `u` at a
distance of at least `(m + 1)/2` sides meets `Ω_n`. -/
theorem pathsMeet_of_shell (hL : 28 ≤ C.L) (hn : D.Ω (n + 1) = ∅)
    (hD : ∀ v ∈ (C.pi n ℓ.ord_le).unionSites X,
      (∀ y ∉ (C.pi n ℓ.ord_le).unionSites X, (2 * m + 1) * width < 4 * dinf v y) →
      (∃ y ∉ (C.pi n ℓ.ord_le).unionSites X, 4 * dinf v y ≤ (2 * m + 1) * width + 4) →
        v ∈ D.Ω n)
    (hz : ∃ y ∉ (C.pi n ℓ.ord_le).unionSites X, 2 * dinf z y ≤ m * width + 2)
    (hu : ∀ y ∉ (C.pi n ℓ.ord_le).unionSites X, (m + 1) * width ≤ 2 * dinf u y) :
    D.PathsMeet n (SmallFieldBlocks.bc D.toDomSeq z) u := by
  obtain ⟨y, hy, hzy⟩ := hz
  refine .of_neighbours (mem_Ω_of_outerSites (ℓ := ℓ) (X := X) hD)
    (mem_filter.2 ⟨mem_univ _, y, hy, bc_mem_outerSites hL hn hzy⟩) fun h ↦ ?_
  obtain ⟨y', hy', h'⟩ := (mem_filter.1 h).2
  have h₁ := hu y' hy'
  have := C.one_le_M_mul_R_mul_pow n
  rw [add_mul, one_mul] at h₁
  rw [add_mul, one_mul, mul_assoc 2] at h'
  omega

/-- **The weighted distance from an outer collar of `X` to its interior** (Core,
`lem:distance`(ii), `lem:wilson-tail`(5)): in the setting of `Label.pathsMeet_of_shell`, from the
block of a site `z` of the layer `i` it is at least `¼ M R_n + (1 - L⁻¹) RM (n - i - 1)`. -/
theorem le_siteDist_of_shell (hL : 28 ≤ C.L) (hn : D.Ω (n + 1) = ∅)
    (hD : ∀ v ∈ (C.pi n ℓ.ord_le).unionSites X,
      (∀ y ∉ (C.pi n ℓ.ord_le).unionSites X, (2 * m + 1) * width < 4 * dinf v y) →
      (∃ y ∉ (C.pi n ℓ.ord_le).unionSites X, 4 * dinf v y ≤ (2 * m + 1) * width + 4) →
        v ∈ D.Ω n)
    (hz : ∃ y ∉ (C.pi n ℓ.ord_le).unionSites X, 2 * dinf z y ≤ m * width + 2)
    (hu : ∀ y ∉ (C.pi n ℓ.ord_le).unionSites X, (m + 1) * width ≤ 2 * dinf u y) :
    (C.M * C.R n : ℝ) / 4 + (1 - (C.L : ℝ)⁻¹) *
        (((R * C.L ^ e : ℕ) : ℝ) * ((n - D.toDomSeq.sc z - 1 : ℕ) : ℝ)) ≤
      D.siteDist (SmallFieldBlocks.bc D.toDomSeq z) u := by
  obtain ⟨y, hy, hzy⟩ := hz
  have hb := bc_mem_outerSites hL hn hzy
  refine le_trans ?_ (D.dinf_div_pow_add_le_siteDist (j := D.toDomSeq.sc z) ℓ.ord_le hn
    (mem_Ω_of_outerSites (ℓ := ℓ) (X := X) hD) (mem_filter.2 ⟨mem_univ _, y, hy, hb⟩) (fun h ↦ ?_)
      (D.bc_notMem_Ω_sc_succ z))
  · refine add_le_add ?_ le_rfl
    rw [le_div_iff₀ (pow_pos (by exact_mod_cast C.L_pos) _), div_mul_eq_mul_div,
      div_le_iff₀ (by norm_num), mul_comm _ (4 : ℝ)]
    have h₁ := hu y hy
    have h₂ := dinf_triangle u (SmallFieldBlocks.bc D.toDomSeq z) y
    rw [dinf_comm u (SmallFieldBlocks.bc D.toDomSeq z)] at h₂
    rw [add_mul, one_mul] at h₁
    rw [add_mul, one_mul, mul_assoc 2] at hb
    exact_mod_cast (show width ≤ 4 * dinf (SmallFieldBlocks.bc D.toDomSeq z) u by omega)
  · obtain ⟨y', hy', h'⟩ := (mem_filter.1 h).2
    have h₁ := hu y' hy'
    have := C.one_le_M_mul_R_mul_pow n
    rw [add_mul, one_mul] at h₁
    rw [add_mul, one_mul, mul_assoc 2] at h'
    omega

omit [NeZero R] in
/-- **A path from the outer collar of `X` into its interior meets `Ω_n`** (Core, `lem:layer-gain`):
let `D` be a sequence whose domains above `n` are empty, and let `Ω_n` contain the sites of `X`
whose distance from the complement of `X` lies between three quarters of the side `M R_n a_n` of the
cubes of `𝗋_n` and one step more.  Then every path from the centre of the block of a site `z` at a
distance of at most half that side from the complement (one step more is allowed) to a site `u` at
a distance of at least the side meets `Ω_n`. -/
theorem pathsMeet_of_collar (hL : 28 ≤ C.L) (hn : D.Ω (n + 1) = ∅)
    (hD : ∀ v ∈ (C.pi n ℓ.ord_le).unionSites X,
      (∀ y ∉ (C.pi n ℓ.ord_le).unionSites X, 3 * width < 4 * dinf v y) →
      (∃ y ∉ (C.pi n ℓ.ord_le).unionSites X, 4 * dinf v y ≤ 3 * width + 4) → v ∈ D.Ω n)
    (hz : ∃ y ∉ (C.pi n ℓ.ord_le).unionSites X, 2 * dinf z y ≤ width + 2)
    (hu : ∀ y ∉ (C.pi n ℓ.ord_le).unionSites X, width ≤ dinf u y) :
    D.PathsMeet n (SmallFieldBlocks.bc D.toDomSeq z) u :=
  pathsMeet_of_shell (ℓ := ℓ) (X := X) (m := 1) hL hn (by simpa using hD) (by simpa using hz)
    (by simpa [← two_mul] using hu)

/-- **The weighted distance from the outer collar of `X` to its interior** (Core,
`lem:distance`(ii), `lem:wilson-tail`(5)): in the setting of `Label.pathsMeet_of_collar`, from the
block of a site `z` of the layer `i` it is at least `¼ M R_n + (1 - L⁻¹) RM (n - i - 1)`. -/
theorem le_siteDist_of_collar (hL : 28 ≤ C.L) (hn : D.Ω (n + 1) = ∅)
    (hD : ∀ v ∈ (C.pi n ℓ.ord_le).unionSites X,
      (∀ y ∉ (C.pi n ℓ.ord_le).unionSites X, 3 * width < 4 * dinf v y) →
      (∃ y ∉ (C.pi n ℓ.ord_le).unionSites X, 4 * dinf v y ≤ 3 * width + 4) → v ∈ D.Ω n)
    (hz : ∃ y ∉ (C.pi n ℓ.ord_le).unionSites X, 2 * dinf z y ≤ width + 2)
    (hu : ∀ y ∉ (C.pi n ℓ.ord_le).unionSites X, width ≤ dinf u y) :
    (C.M * C.R n : ℝ) / 4 + (1 - (C.L : ℝ)⁻¹) *
        (((R * C.L ^ e : ℕ) : ℝ) * ((n - D.toDomSeq.sc z - 1 : ℕ) : ℝ)) ≤
      D.siteDist (SmallFieldBlocks.bc D.toDomSeq z) u :=
  le_siteDist_of_shell (ℓ := ℓ) (X := X) (m := 1) hL hn (by simpa using hD) (by simpa using hz)
    (by simpa [← two_mul] using hu)

end Paths

/-- **The corners of the plaquettes of the outer collar** (Core, `lem:wilson-tail`(5)): if one
corner of a plaquette is at a distance of less than half the side from the complement of `X`, each
one is, up to one step. -/
theorem exists_dinf_le_of_wilsonInnerWeight_eq_zero {p : Site C.size × Fin 4 × Fin 4}
    (hp : p.2.1 ≠ p.2.2) (hw : ℓ.wilsonInnerWeight X p = 0) {z : Site C.size}
    (hz : z ∈ plaqCorners p.1 p.2.1 p.2.2) :
    ∃ y ∉ (C.pi n ℓ.ord_le).unionSites X, 2 * dinf z y ≤ width + 2 := by
  unfold wilsonInnerWeight at hw
  split_ifs at hw with h
  · exact (one_ne_zero hw).elim
  push Not at h
  obtain ⟨u, hu, v, hv, huv⟩ := h
  have hzu : dinf z u ≤ 1 := dinf_le_iff.2 (Cubes.near_iff.1
    (touch_of_corners hp (by simpa [plaqCorners] using hz) (by simpa [plaqCorners] using hu)))
  have := dinf_triangle z u v
  exact ⟨v, mem_compl.1 hv, by omega⟩

/-- **The corners of the plaquettes of `χ_in`** lie in the inner sites. -/
theorem mem_wilsonInnerSites_of_wilsonInnerWeight_ne_zero {p : Site C.size × Fin 4 × Fin 4}
    (hw : ℓ.wilsonInnerWeight X p ≠ 0) {z : Site C.size}
    (hz : z ∈ plaqCorners p.1 p.2.1 p.2.2) : z ∈ ℓ.wilsonInnerSites X := by
  refine mem_wilsonInnerSites.2 ⟨by_contra fun h ↦ hw (wilsonInnerWeight_eq_zero_of_notMem hz h),
    ?_⟩
  unfold wilsonInnerWeight at hw
  split_ifs at hw with h
  · exact h z hz
  · exact (hw rfl).elim

/-! ### The sequences of the stages, and the count -/

namespace IsSmallOld

variable {N : ℕ} {G : GaugeGroup N} {P : OperationParams} (hX : ℓ.IsSmallOld P X) (hL : 28 ≤ C.L)
  (𝔫 : StageNumbers C G)

include hX in
/-- The sites of `X` at a distance of less than two sides of the cubes of `𝗋_n` from the complement
of `X` lie in `Ω_n` (Core, `lem:reduced-regions`(ii)): `X \ Ω_n = X^{∼-2}`. -/
theorem mem_Ω_of_dinf_lt {v y : Site C.size} (hv : v ∈ (C.pi n ℓ.ord_le).unionSites X)
    (hy : y ∉ (C.pi n ℓ.ord_le).unionSites X) (hvy : dinf v y < 2 * width) : v ∈ ℓ.Ω n := by
  by_contra h
  have h' : v ∈ ℓ.componentInterior X 2 := by
    rw [← hX.unionSites_sdiff_Ω_eq_componentInterior_two]
    exact mem_sdiff.2 ⟨hv, h⟩
  have := distGE_componentInterior X 2 v h' y (mem_compl.2 hy)
  omega

/-- **The shell in the sequences of the stages** (Core, `def:label-data`): the hypothesis of
`Label.pathsMeet_of_collar` and `Label.le_siteDist_of_collar` for the sequence of a stage localised
to `X`. -/
theorem mem_stageLocalSeq_Ω_of_collar (m : ℕ) (v : Site C.size)
    (hv : v ∈ (C.pi n ℓ.ord_le).unionSites X)
    (h₁ : ∀ y ∉ (C.pi n ℓ.ord_le).unionSites X, 3 * width < 4 * dinf v y)
    (h₂ : ∃ y ∉ (C.pi n ℓ.ord_le).unionSites X, 4 * dinf v y ≤ 3 * width + 4) :
    v ∈ (hX.stageLocalSeq hL 𝔫 m).Ω n := by
  obtain ⟨y, hy, hvy⟩ := h₂
  have := C.one_le_M_mul_R_mul_pow n
  exact hX.mem_stageLocalSeq_Ω_of_mem_wilsonInnerSites hL 𝔫 le_rfl
    (mem_wilsonInnerSites.2 ⟨hv, fun w hw ↦ by have := h₁ w (mem_compl.1 hw); omega⟩)
    (hX.mem_Ω_of_dinf_lt hv hy (by omega))

include hX in
/-- **The count of the sites of `X` with the gain of the layers** (Core, `lem:layer-gain`,
`lem:wilson-tail`): `∑_{x ∈ T} (a₀/a_{j(x)})⁴ L^{-4(n - j(x) - 2)} ≤ L⁸ (100 L M R_n)⁴` for a set
`T` of sites of `X` and any function `j`, as `X` lies in a cube of the side `100 M R_n a_n`. -/
theorem sum_spacing_pow_mul_inv_le {T : Finset (Site C.size)}
    (hT : T ⊆ (C.pi n ℓ.ord_le).unionSites X) (j : Site C.size → ℕ) :
    ∑ x ∈ T, (C.spacing 0 / C.spacing (j x)) ^ 4 * ((C.L : ℝ) ^ (4 * (n - j x - 2)))⁻¹ ≤
      C.L ^ 8 * (100 * (C.L * C.M * C.R n)) ^ 4 := by
  refine (sum_le_sum fun x _ ↦ C.spacing_div_pow_mul_inv_le n (j x)).trans ?_
  rw [sum_const, nsmul_eq_mul, mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  exact_mod_cast (hX.inCube.mono hT).card_mul_le le_rfl (Nat.le_succ n)

end IsSmallOld

end Label

end CoreLean.WilsonLoop
