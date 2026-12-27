module

public import CoreLean.WilsonLoop.Core.ChainMinimiserSetting
public import CoreLean.WilsonLoop.Core.ChainDomains

/-!
# The collars of the domains of the chain

The domains `Y₁, Y₂, Y₃, Y` of `def:chain-pair` of the Core
(`Continuum Limit Drafts/BALABAN_CORE.tex`) lie in each other with a layer of cubes to spare.  The
statements on the values of the chain (`Core/ChainAtNewBackground.lean`) use the inclusions only.
The layers are what the regular centres of its links need: the minimal configuration of a link is
continued to a neighbourhood of its support, and the averages on the outer bonds of a link are taken
where the next configuration is given.

## Main definitions

* `CoreLean.WilsonLoop.Label.HasChainCollars`: the condition of `def:chain-pair` on the layers.
* `CoreLean.WilsonLoop.Label.IsChainDomains`: the domains `Y₁, Y₂, Y₃, Y` of `def:chain-pair`.

## Main statements

* `CoreLean.WilsonLoop.CubeSystem.mem_minimalDomain_of_enlargeSites_subset`: the sites near `Y` lie
  in the domains of the minimal sequence of a set which contains `Y^∼`.
* `CoreLean.WilsonLoop.Label.HasChainCollars.mem_minimalDomain`: the sites near `Y₁` lie in those of
  `Y₂`, for either grid of `Y₁`.
* `CoreLean.WilsonLoop.Label.AreSmallOld.enlargeSites_inter_chainOuterRegion_subset`: the sites near
  `Y₂ ∩ (𝒴 ∩ W⁺)` lie in `W⁺`.

## References

* Core, `def:chain-pair`, `def:minimal-sequence`, `def:treated-components`.
-/

@[expose] public section

open Finset

namespace CoreLean.WilsonLoop

open Blocks

namespace CubeSystem

variable {C : CubeSystem} {n : ℕ}

/-- The grid of the side `(M/L)a_n` fits into the torus. -/
theorem eM_sub_one_add_le (C : CubeSystem) (hn : n ≤ C.k) : C.eM - 1 + n ≤ C.mT + C.k := by
  have := C.eM_le_mT
  omega

/-- **The sites near a point `y` lie in the domains of the minimal sequence of `Y'`, if the
complement of `Y'` is far from `y`** (Core, `def:minimal-sequence`), for the orders `m ≤ n`, the
sites within `2a_n` of `y` and a distance of more than `(4M_c + 2)a_n`: the depth of `Ω_n(Y')` is
at most `4M_c a_n` (`minimalDepth_le_four_mul`). -/
theorem mem_minimalDomain_of_le_dinf (hL : 11 ≤ C.L) {eMc M₁ : ℕ} (hM₁ : M₁ ≤ C.L ^ eMc)
    (heMc : eMc + 2 ≤ C.eM) (hn : n ≤ C.k) {Y' : Finset (Site C.size)} {x y : Site C.size}
    (hy : ∀ z ∉ Y', (4 * C.L ^ eMc + 2) * C.L ^ n < dinf z y) (hxy : dinf x y ≤ 2 * C.L ^ n) {m : ℕ}
    (hm : m ≤ n) : x ∈ minimalDomain C.toScales eMc M₁ Y' m := by
  have := C.eM_le_mT
  refine minimalDomain_anti hm (mem_minimalDomain_of_distGE (by omega) fun z hz w hw ↦ ?_)
  obtain rfl := mem_singleton.1 hw
  have hzy := hy z (mem_compl.1 hz)
  have hd := minimalDepth_le_four_mul (S := C.toScales) hL hM₁ n
  have htri := dinf_triangle z w y
  rw [add_mul] at hzy
  omega

/-- **The sites near `Y` lie in the domains of the minimal sequence of `Y'`, if `Y^∼ ⊂ Y'`** (Core,
`def:minimal-sequence`, `def:chain-pair`), with the cubes of `π_n`, for the orders `m ≤ n` and the
sites within `2a_n` of `Y`: `Y` is at a distance of more than `M a_n` from the complement of `Y'`,
and `M ≥ L²M_c` (`mem_minimalDomain_of_le_dinf`). -/
theorem mem_minimalDomain_of_enlargeSites_subset (hL : 11 ≤ C.L) {eMc M₁ : ℕ}
    (hM₁ : M₁ ≤ C.L ^ eMc) (heMc : eMc + 2 ≤ C.eM) {hn : n ≤ C.k} {Y Y' : Finset (Site C.size)}
    (hY : (C.pi n hn).enlargeSites 1 Y ⊆ Y') {x y : Site C.size} (hy : y ∈ Y)
    (hxy : dinf x y ≤ 2 * C.L ^ n) {m : ℕ} (hm : m ≤ n) :
    x ∈ minimalDomain C.toScales eMc M₁ Y' m := by
  refine mem_minimalDomain_of_le_dinf hL hM₁ heMc hn (fun z hz ↦ ?_) hxy hm
  have hzy : C.M * C.L ^ n < dinf z y := by
    by_contra! h
    exact hz (hY ((C.pi n hn).siteNbhd_subset_enlargeSites 1 Y
      (mem_siteNbhd.2 ⟨y, hy, by rwa [mul_one, C.pi_side]⟩)))
  refine (Nat.mul_le_mul_right _ (le_trans ?_ (Nat.pow_le_pow_right C.L_pos heMc))).trans_lt hzy
  have : 1 ≤ C.L ^ eMc := Nat.one_le_pow _ _ C.L_pos
  rw [pow_add]
  nlinarith [Nat.mul_le_mul hL hL]

end CubeSystem

namespace Label

variable {N : ℕ} {C : CubeSystem} {n : ℕ} {G : GaugeGroup N}

/-- **The layers between the domains of the chain** (Core, `def:chain-pair`): "We require
`Y_1^∼ ⊂ Y_2`, `Y_2^∼ ⊂ Y_3` and `Y_3^∼ ⊂ Y`, with `dist_∞(Y_1^∼, Y_2^c) ≥ (7M_c + 3)a_n` when `Y_1`
uses the finer grid."  The operation `∼` is that of `π_n`, whose cubes have the side `M a_n`, for
`Y₂` and `Y₃`.  For `Y₁`, "a connected union of cubes of `π_n` or of the grid of side `(M/L)a_n`",
it is that of its grid, and `first` has the two cases.

`Y` is the set on which the pair is given ("Let `(𝐔, 𝐉)` be a pair on the bonds of `Y`").  That a
configuration, such as `U_n`, is given there is a condition on `Y` and is asked where it is used.

The sentence which follows in the Core, "Each domain contains every component of `𝒳` with which it
shares a cube of its grid", is recorded for `Y₁` only (`Label.IsChainDomains.unionSites_subset`); it
is not a part of this structure. -/
structure HasChainCollars (ℓ : Label C n) (𝔟 : BoundaryParams C G)
    (Y₁ Y₂ Y₃ Y : Finset (Site C.size)) : Prop where
  /-- `Y_1^∼ ⊂ Y_2`, for the grid of `π_n`, or for the finer grid with the distance. -/
  first : (C.pi n ℓ.ord_le).IsUnion Y₁ ∧ (C.pi n ℓ.ord_le).enlargeSites 1 Y₁ ⊆ Y₂ ∨
    (C.grid (C.eM - 1 + n) (C.eM_sub_one_add_le ℓ.ord_le)).IsUnion Y₁ ∧
      (C.grid (C.eM - 1 + n) (C.eM_sub_one_add_le ℓ.ord_le)).enlargeSites 1 Y₁ ⊆ Y₂ ∧
      DistGE ((7 * C.L ^ 𝔟.eMc + 3) * C.L ^ n)
        ((C.grid (C.eM - 1 + n) (C.eM_sub_one_add_le ℓ.ord_le)).enlargeSites 1 Y₁) Y₂ᶜ
  /-- `Y_2^∼ ⊂ Y_3`. -/
  second : (C.pi n ℓ.ord_le).enlargeSites 1 Y₂ ⊆ Y₃
  /-- `Y_3^∼ ⊂ Y`. -/
  third : (C.pi n ℓ.ord_le).enlargeSites 1 Y₃ ⊆ Y

namespace HasChainCollars

variable {ℓ : Label C n} {𝔟 : BoundaryParams C G} {Y₁ Y₂ Y₃ Y : Finset (Site C.size)}

/-- `Y₁ ⊆ Y₂`. -/
theorem subset₁₂ (h : ℓ.HasChainCollars 𝔟 Y₁ Y₂ Y₃ Y) : Y₁ ⊆ Y₂ :=
  h.first.elim (fun h ↦ (CubeGrid.subset_enlargeSites _ 1 _).trans h.2)
    fun h ↦ (CubeGrid.subset_enlargeSites _ 1 _).trans h.2.1

/-- `Y₂ ⊆ Y₃`. -/
theorem subset₂₃ (h : ℓ.HasChainCollars 𝔟 Y₁ Y₂ Y₃ Y) : Y₂ ⊆ Y₃ :=
  (CubeGrid.subset_enlargeSites _ 1 _).trans h.second

/-- `Y₁` is a union of cubes of the side `L M_c a_n`, for either grid, as `M ≥ L² M_c`. -/
theorem isUnion₁ (h : ℓ.HasChainCollars 𝔟 Y₁ Y₂ Y₃ Y) :
    (C.grid (𝔟.eMc + 1 + n) (𝔟.eMc_add_one_add_le ℓ.ord_le)).IsUnion Y₁ := by
  have := 𝔟.eMc_add_two_le
  exact h.first.elim (fun h ↦ h.1.of_dvd (Scales.grid_side_dvd _ _ (by omega)))
    fun h ↦ h.1.of_dvd (Scales.grid_side_dvd _ _ (by omega))

end HasChainCollars

/-- **The domains of the chain at a pair** (Core, `def:chain-pair`) for the treated components `𝒳`:
`Y₁` is a union of cubes of `π_n` or of the finer grid, `Y₂` and `Y₃` are unions of cubes of `π_n`,
there are layers of cubes between them and `Y` (`HasChainCollars`), and `Y₁` contains the components
which it meets.  The Core asks that `Y₁` be connected and that all domains have the last property.
Neither is needed. -/
structure IsChainDomains (ℓ : Label C n) (𝔟 : BoundaryParams C G)
    (𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)) (Y₁ Y₂ Y₃ Y : Finset (Site C.size)) : Prop extends
    ℓ.HasChainCollars 𝔟 Y₁ Y₂ Y₃ Y where
  /-- `Y₂` is a union of cubes of `π_n`. -/
  isUnion₂ : (C.pi n ℓ.ord_le).IsUnion Y₂
  /-- `Y₃` is a union of cubes of `π_n`. -/
  isUnion₃ : (C.pi n ℓ.ord_le).IsUnion Y₃
  /-- `Y₁` contains the treated components which it meets. -/
  unionSites_subset : ∀ X ∈ 𝒳, ((C.pi n ℓ.ord_le).unionSites X ∩ Y₁).Nonempty →
    (C.pi n ℓ.ord_le).unionSites X ⊆ Y₁

/-- **The sites near `Y₁` lie in the domains of the minimal sequence of `Y₂`** (Core,
`def:chain-pair`), for the orders `m ≤ n` and the sites within `2a_n` of `Y₁`: by the layer of cubes
of `π_n`, or by the distance `(7M_c + 3)a_n` for the finer grid. -/
theorem HasChainCollars.mem_minimalDomain {ℓ : Label C n} {𝔟 : BoundaryParams C G}
    {Y₁ Y₂ Y₃ Y : Finset (Site C.size)} (h : ℓ.HasChainCollars 𝔟 Y₁ Y₂ Y₃ Y) (hL : 11 ≤ C.L)
    {x y : Site C.size} (hy : y ∈ Y₁) (hxy : dinf x y ≤ 2 * C.L ^ n) {m : ℕ} (hm : m ≤ n) :
    x ∈ minimalDomain C.toScales 𝔟.eMc 𝔟.M₁ Y₂ m := by
  rcases h.first with ⟨-, h₁⟩ | ⟨-, -, h₁⟩
  · exact CubeSystem.mem_minimalDomain_of_enlargeSites_subset hL 𝔟.M₁_le 𝔟.eMc_add_two_le h₁ hy
      hxy hm
  · refine CubeSystem.mem_minimalDomain_of_le_dinf hL 𝔟.M₁_le 𝔟.eMc_add_two_le ℓ.ord_le
      (fun z hz ↦ ?_) hxy hm
    rw [dinf_comm]
    have h := h₁ y (CubeGrid.subset_enlargeSites _ 1 _ hy) z (mem_compl.2 hz)
    have h' := Nat.mul_le_mul_right (C.L ^ n)
      (by omega : 4 * C.L ^ 𝔟.eMc + 2 ≤ 7 * C.L ^ 𝔟.eMc + 3)
    have : 0 < (7 * C.L ^ 𝔟.eMc + 3) * C.L ^ n := by have := C.L_pos; positivity
    omega

/-- **The cubes of the side `M_c` which touch `Y₁` lie in `Y`** (Core, `def:chain-pair`), for either
grid of `Y₁`, whose side is a multiple of `M_c`. -/
theorem HasChainCollars.enlargeSites_subset {ℓ : Label C n} {𝔟 : BoundaryParams C G}
    {Y₁ Y₂ Y₃ Y : Finset (Site C.size)} (h : ℓ.HasChainCollars 𝔟 Y₁ Y₂ Y₃ Y)
    {hm : 𝔟.eMc ≤ C.mT + C.k} : (C.grid 𝔟.eMc hm).enlargeSites 1 Y₁ ⊆ Y := by
  have := 𝔟.eMc_add_two_le
  refine subset_trans ?_ ((CubeGrid.subset_enlargeSites _ 1 _).trans
    (h.second.trans ((CubeGrid.subset_enlargeSites _ 1 _).trans h.third)))
  rcases h.first with ⟨-, h₁⟩ | ⟨-, h₁, -⟩
  · exact (CubeGrid.enlargeSites_subset_of_dvd (Scales.grid_side_dvd _ _ (by omega)) le_rfl _).trans
      h₁
  · exact (CubeGrid.enlargeSites_subset_of_dvd (Scales.grid_side_dvd _ _ (by omega)) le_rfl _).trans
      h₁

/-- **The sites near `Y₂ ∩ (𝒴 ∩ W⁺)` lie in `W⁺`** (Core, `def:chain-pair`, `eq:chain-regions`), if
`Y₂^∼ ⊂ W⁺ ∪ 𝒵`: those in the cubes of the side `M_c` which touch the set.  Such a site in `𝒵`
outside `W⁺ ⊃ Ω_1` would lie in `𝒲₀` (`AreSmallOld.treatedRegion_sdiff_Ω_one_subset`), and then the
sites within `2M_c ≤ M R_{h+1}a_{h+1}` of it lie in `𝒲₁`, outside `𝒴`. -/
theorem AreSmallOld.enlargeSites_inter_chainOuterRegion_subset {ℓ : Label C n} {P : OperationParams}
    {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} (h𝒳 : ℓ.AreSmallOld P 𝒳) {eMc : ℕ}
    (heMc : eMc + 2 ≤ C.eM) {hm : eMc ≤ C.mT + C.k} {Y₂ : Finset (Site C.size)}
    (hY₂ : (C.pi n ℓ.ord_le).enlargeSites 1 Y₂ ⊆ ℓ.chainNewSupport 𝒳) :
    (C.grid eMc hm).enlargeSites 1 (Y₂ ∩ (ℓ.chainOuterRegion P 𝒳 ∩ ℓ.supportPlus)) ⊆
      ℓ.supportPlus := by
  intro x hx
  have hdvd : (C.grid eMc hm).side ∣ (C.pi n ℓ.ord_le).side := Scales.grid_side_dvd _ _ (by omega)
  rcases mem_union.1 (hY₂ ((C.pi n ℓ.ord_le).enlargeSites_mono 1 inter_subset_left
    (CubeGrid.enlargeSites_subset_of_dvd hdvd le_rfl _ hx))) with h | h
  · exact h
  by_contra hxW
  obtain ⟨y, hy, hxy⟩ := mem_siteNbhd.1 ((C.grid eMc hm).enlargeSites_subset_siteNbhd 1 _ hx)
  obtain ⟨X, hX, -⟩ := mem_treatedRegion.1 h
  have hn : 1 ≤ n := Nat.one_le_of_lt (h𝒳 X hX).oldOrder_lt
  obtain ⟨X, hX, hxX⟩ := mem_chainNbhd.1 (h𝒳.treatedRegion_sdiff_Ω_one_subset (mem_sdiff.2
    ⟨h, fun hΩ ↦ hxW (ℓ.support_subset_supportPlus (ℓ.Ω_one_subset_support hn hΩ))⟩))
  refine mem_compl.1 (mem_inter.1 (mem_inter.1 hy).2).1 (chainNbhd_mono one_le_two
    (mem_chainNbhd.2 ⟨X, hX, ?_⟩))
  by_contra hyX
  have hhn := (h𝒳 X hX).oldOrder_lt
  have hd := distGE_oldNbhd (ℓ := ℓ) (X := X) hhn 0 1 x hxX y (mem_compl.2 (by simpa using hyX))
  have hside : 2 * C.L ^ eMc ≤ C.M * C.R (P.oldOrder n + 1) * C.L ^ (P.oldOrder n + 1) := by
    have h₁ : C.L ^ (eMc + 1) ≤ C.M := Nat.pow_le_pow_right C.L_pos (by omega)
    have h₂ : 0 < C.R (P.oldOrder n + 1) * C.L ^ (P.oldOrder n + 1) := by
      unfold CubeSystem.R; have := C.L_pos; positivity
    have h₃ := C.three_le_L
    rw [mul_assoc]
    refine le_trans ?_ (Nat.le_mul_of_pos_right _ h₂)
    refine le_trans ?_ h₁
    rw [pow_succ, mul_comm]
    exact Nat.mul_le_mul_left _ (by omega)
  have hpos := pow_pos C.L_pos eMc
  rw [Scales.grid_side] at hxy
  omega

end Label

end CoreLean.WilsonLoop
