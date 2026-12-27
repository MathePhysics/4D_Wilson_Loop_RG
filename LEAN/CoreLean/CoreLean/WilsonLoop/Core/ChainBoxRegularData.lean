module

public import CoreLean.WilsonLoop.Core.BoxTests
public import CoreLean.WilsonLoop.Core.ChainMembers
public import CoreLean.WilsonLoop.Core.ChainSupports
public import CoreLean.WilsonLoop.Core.PlaquetteCells

/-!
# The data `𝖵^Λ` of the chain are regular

The four sets of data of the chain of the 𝐑-operation (Core,
`Continuum Limit Drafts/BALABAN_CORE.tex`, `def:chain-members`) are regular; this is the step "The
four sets of data" of the proof of `prop:chain-regular`.  This file has the data `𝖵^Λ` of `U_{n,Λ}`:
`V^r_Λ` on the bonds of `T^{(n)}` with an end in a box, and the data `V''` of the term on the
others, for the new sequence on `W⁺ ∪ 𝒵`.

A plaquette of the data of a layer `j < n` of the new sequence has no corner in `𝒵 ⊆ Ω^n_{j+1}`, so
it is a plaquette of the old sequence and the data `V''`.  So is a plaquette of the layer `n` whose
blocks miss the boxes, since `𝒵 \ Λ_𝒳 ⊂ Ω''_n`.  The others lie in one component `X`, the box `Λ_X`
being at the distance `10 M R_n a_n` from the complement of `X`, and there `𝖵^Λ` is `V^r_Λ`
continued by `V''`, the field of `prop:box-background`(i).

## Main statements

* `CoreLean.WilsonLoop.Label.AreSmallOld.isRegularData_chainBoxData`: the regularity of `𝖵^Λ`.

## References

* Core, `prop:chain-regular` and its proof ("The four sets of data"), `lem:term-data`,
  `prop:box-background`(i), `def:chain-members`(ii), `lem:reduced-regions`(ii).
-/

@[expose] public section

open Finset

noncomputable section

namespace CoreLean.WilsonLoop

/-- `2 a_i ≤ M R_j a_i`: a layer of cubes of `𝗋_j` is thicker than the blocks of a plaquette. -/
theorem CubeSystem.two_mul_pow_le_M_mul_R_mul_pow (C : CubeSystem) (i j : ℕ) :
    2 * C.L ^ i ≤ C.M * C.R j * C.L ^ i :=
  Nat.mul_le_mul_right _ (C.one_lt_L.trans_le
    ((Nat.le_self_pow (by have := C.eM₂_add_two_le; omega) _).trans
      (Nat.le_mul_of_pos_right _ (pow_pos C.L_pos _))))

namespace Label

variable {N : ℕ} {G : GaugeGroup N} {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : OperationParams}

/-- `W⁺` contains `Ω_n`, for `n ≥ 1`. -/
theorem Ω_self_subset_supportPlus (hn : 1 ≤ n) : ℓ.Ω n ⊆ ℓ.supportPlus :=
  (ℓ.toDomainSeq.Ω_anti hn).trans
    ((ℓ.Ω_one_subset_support hn).trans ℓ.support_subset_supportPlus)

namespace IsSmallOld

variable {X : Finset (C.pi n ℓ.ord_le).Idx} (hX : ℓ.IsSmallOld P X)
include hX

/-- **A plaquette next to the box `Λ_X` has its blocks in `X`** (Core, `lem:reduced-regions`(ii)):
the box is at the distance `10 M R_n a_n` from the complement of `X`, and the points of the blocks
of a plaquette of `T^{(j)}`, `j ≤ n`, are within `2 a_n` of each other. -/
theorem plaqCells_subset_unionSites {j : ℕ} {hj : j ≤ C.k} (hjn : j ≤ n)
    {p : Site (C.cellNum j) × Fin 4 × Fin 4} (hp : p.2.1 ≠ p.2.2) {x : Site C.size}
    (hx : x ∈ C.plaqCells hj p) (hxΛ : x ∈ ℓ.treatedBox P X) :
    C.plaqCells hj p ⊆ (C.pi n ℓ.ord_le).unionSites X := fun y hy ↦ by
  by_contra hyX
  have h₁ := hX.distGE_treatedBox_compl x hxΛ y (mem_compl.2 hyX)
  have h₂ := Scales.dinf_le_two_mul_of_mem_plaqCells hp hx hy
  have h₃ := Nat.pow_le_pow_right C.L_pos hjn
  have h₄ : C.L ^ n ≤ C.M * C.R n * C.L ^ n :=
    Nat.le_mul_of_pos_left _ (Nat.mul_pos (pow_pos C.L_pos _) (pow_pos C.L_pos _))
  have h₅ := pow_pos C.L_pos n
  omega

/-- **The points of `X` next to its complement lie in `Ω_n`** (Core, `def:treated-components`): the
part `X \ Ω_n = W_{n-1}^{∼8}` is at the distance `2 M R_n a_n` from the complement of
`X = W_{n-1}^{∼10}`. -/
theorem mem_Ω_of_dinf_le {x y : Site C.size} (hx : x ∈ (C.pi n ℓ.ord_le).unionSites X)
    (hy : y ∉ (C.pi n ℓ.ord_le).unionSites X)
    (hxy : Blocks.dinf x y < 2 * (C.M * C.R n * C.L ^ n)) : x ∈ ℓ.Ω n := by
  by_contra hxΩ
  have hn := hX.one_le
  have h := distGE_oldNbhd (ℓ := ℓ) (X := X) (j := n - 1) (by omega) 8 2
  rw [Nat.sub_add_cancel hn, ← hX.unionSites_sdiff_Ω_eq_oldNbhd, ← hX.unionSites_eq_oldNbhd] at h
  have := h x (mem_sdiff.2 ⟨hx, hxΩ⟩) y (mem_compl.2 hy)
  omega

end IsSmallOld

namespace AreSmallOld

variable {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} (h𝒳 : ℓ.AreSmallOld P 𝒳)

include h𝒳 in
/-- **The old and the new sequence have the same points off `𝒵''`** (Core,
`def:chain-sequences`(i)), hence off the boxes: `Ω^n_j = Ω''_j ∪ 𝒵` and `𝒵 \ 𝒵'' ⊂ Ω''_n ⊆ Ω''_j`
for `j ≤ n`. -/
theorem mem_chainNewΩ_iff_of_notMem_chainReducedRegion (hL : 28 ≤ C.L) {j : ℕ} {x : Site C.size}
    (hx : x ∉ ℓ.chainReducedRegion P 𝒳) : x ∈ ℓ.chainNewΩ P 𝒳 j ↔ x ∈ ℓ.chainOldΩ P 𝒳 j := by
  refine ⟨fun h ↦ ?_, (ℓ.chainOldΩ_subset_chainNewΩ j ·)⟩
  rw [chainNewΩ] at h
  split_ifs at h with hj
  · refine (mem_union.1 h).elim id fun hZ ↦ (h𝒳.chainOldSeq hL).Ω_anti hj ?_
    exact h𝒳.treatedRegion_sdiff_chainReducedRegion_subset_chainOldΩ (mem_sdiff.2 ⟨hZ, hx⟩)
  · simp at h

variable [CompactSpace G.carrier] {r : ℝ} {hr : G.IsLogRadius r} (hL : 28 ≤ C.L)
  {V : Data G C.toScales} {VΛ : GField G (C.cellNum n)} {a η : ℝ}

/-- **The data `𝖵^Λ` are regular on `W⁺ ∪ 𝒵` for the new sequence** (Core, the proof of
`prop:chain-regular`, "The four sets of data"): let the data `V = V''` of the term be regular on
`W⁺` for the old sequence with the constant `a`, and let the field equal to `V^r_Λ` on the bonds of
`T^{(n)}` with an end in a box and to `V''` on the others have its plaquettes in every component
`X ∈ 𝒳` at most `η`.  Then `𝖵^Λ` is regular with the constant `max a η`.

At the fields of the term at which the function under its operation does not vanish, `hV` is
`lem:term-data`, with `a = 2 a_⋆`, and `hΛ` is `prop:box-background`(i)
(`CubeTestParams.BoxBackgroundProperty.plaqSmallOn`), with `η = 5 B₈ M⁶ ε_n`. -/
theorem isRegularData_chainBoxData
    (hV : IsRegularData hr (h𝒳.chainOldSeq hL) ℓ.supportPlus V a)
    (hΛ : ∀ X ∈ 𝒳, C.PlaqSmallOn n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X) η
      (ℓ.chainBoxData P 𝒳 V VΛ n)) :
    IsRegularData hr (h𝒳.chainNewSeq hL) (ℓ.chainNewSupport 𝒳) (ℓ.chainBoxData P 𝒳 V VΛ)
      (max a η) := by
  intro j hj p hp hpW
  obtain ⟨hlt, ⟨x₀, hx₀, hx₀Ω⟩, hno⟩ := (DomainSeq.mem_layerPlaquettes _).1 hp
  rw [chainNewSeq_Ω] at hx₀Ω hno
  have hjn : j ≤ n := by
    by_contra h
    simp [chainNewΩ, h] at hx₀Ω
  by_cases hX : ∃ X ∈ 𝒳, C.plaqCells hj p ⊆ (C.pi n ℓ.ord_le).unionSites X
  · -- the plaquettes in a component
    obtain ⟨X, hX, hpX⟩ := hX
    have hXZ {i : ℕ} (hi : i ≤ n) : (C.pi n ℓ.ord_le).unionSites X ⊆ ℓ.chainNewΩ P 𝒳 i := by
      rw [chainNewΩ, ite_eq_left hi]
      exact (unionSites_subset_treatedRegion hX).trans subset_union_right
    obtain rfl : j = n := hjn.antisymm <| not_lt.1 fun h ↦
      hno x₀ hx₀ (hXZ h (hpX (C.plaqCornerSites_subset_plaqCells hj p hx₀)))
    refine le_trans (le_of_eq (congrArg _ (plaqDev_congr (eqOnBondsIn_toConfig_iff.2
      fun b hb ↦ ?_)))) ((hΛ X hX p (mem_plaquettesIn.2 ⟨hlt, fun y hy ↦ ?_⟩)).trans
        (le_max_right _ _))
    · exact dataPlaqField_apply_of_mem hr _ _ hj
        (Or.inl (hXZ le_rfl (hpX (Scales.centre_mem_plaqCells (mem_bondsIn.1 hb).1))))
    · exact CubeGrid.mem_pointsIn.2 (hpX (Scales.centre_mem_plaqCells hy))
  -- the others miss the boxes
  push Not at hX
  have hΛx {x : Site C.size} (hx : x ∈ C.plaqCells hj p) : x ∉ ℓ.treatedBoxRegion P 𝒳 := fun h ↦
    let ⟨X, hX', hxX⟩ := mem_treatedBoxRegion.1 h
    hX X hX' ((h𝒳 X hX').plaqCells_subset_unionSites hjn hlt.ne hx hxX)
  have hΩ (i : ℕ) (x) (hx : x ∈ DomainSeq.plaqCornerSites j hj p) :
      x ∈ (h𝒳.chainNewSeq hL).Ω i ↔ x ∈ (h𝒳.chainOldSeq hL).Ω i :=
    h𝒳.mem_chainNewΩ_iff_of_notMem_chainReducedRegion hL fun h ↦
      hΛx (C.plaqCornerSites_subset_plaqCells hj p hx)
        (h𝒳.chainReducedRegion_subset_treatedBoxRegion h)
  refine (hV.plaqDev_le_of_eqOn_plaqCells hp (fun x hx ↦ ?_) (hΩ j)
    (fun x hx ↦ (hΩ (j + 1) x hx).2) fun i hi _ b hb ↦ ?_).trans (le_max_left _ _)
  · -- the corners lie in `W⁺`
    refine (mem_union.1 (hpW hx)).elim id fun hxZ ↦ ?_
    obtain ⟨X, hX', hxX⟩ := mem_treatedRegion.1 hxZ
    obtain ⟨y, hy, hyX⟩ := not_subset.1 (hX X hX')
    refine Ω_self_subset_supportPlus (h𝒳 X hX').one_le ((h𝒳 X hX').mem_Ω_of_dinf_le hxX hyX ?_)
    have h₁ := Scales.dinf_le_two_mul_of_mem_plaqCells hlt.ne
      (C.plaqCornerSites_subset_plaqCells hj p hx) hy
    have h₂ := Nat.pow_le_pow_right C.L_pos hjn
    have h₃ := C.two_mul_pow_le_M_mul_R_mul_pow n n
    have h₄ := pow_pos C.L_pos n
    omega
  · obtain ⟨h₁, h₂⟩ := Scales.mem_bondsWithin.1 hb
    exact chainBoxData_of_notMem hi fun h ↦
      (Scales.mem_bondsMeeting.1 h).elim (hΛx h₁) (hΛx h₂)

end AreSmallOld

end Label

end CoreLean.WilsonLoop
