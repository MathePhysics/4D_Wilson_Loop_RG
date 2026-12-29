module

public import CoreLean.WilsonLoop.Core.OperationLocality
public import CoreLean.WilsonLoop.Core.StageInvariance

/-!
# The factor of the box is invariant under the groups of the stages

`lem:stage-invariance`(iii) of the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`) asserts that
the factor `χ_{n,Λ} χ' χ_{h,1/2}` of the box of a small and old component `X` is invariant under
the groups `𝒢_j`, `h ≤ j < n`, of the stages.  This file proves it for `χ' χ_{h,1/2}`, for every
`j < n`, by locality: the transformation `ũ` of `u ∈ 𝒢_j` fixes the data on every bond which the
factor reads (`Label.IsSmallOld.boxReadBonds`, `Core/OperationLocality.lean`).

* **The bonds of `𝐁₀`** are bonds of the layers of the last sequence `{Ω''_i}`.  A bond of the layer
  `i ≤ j` has no end in `Ω''_{i+1} ⊃ Ω''_{j+1}`, which contains the support of `ũ`
  (`Label.IsSmallOld.stageBlockGauge_centre_eq_one_of_mem_layerBonds`).
* **The bonds of `T^r_0`** of a scale `i < n` lie within `Z''_{i+1}`
  (`Label.IsSmallOld.boxTree_subset_bondsWithin_reducedRegion`), and those of a scale `i ≤ j` lie
  within `Z''_{j+1} ⊂ X`, which does not meet `Ω''_{j+1}`: `ũ` is `id` there
  (`Label.IsSmallOld.stageBlockGauge_eq_one_of_mem_reducedRegion`).
* **The bonds of the scales `≤ h` within `W_h^{∼2}`** lie within `W_h^{∼3} = Z''_{h+1} ⊂ Z''_{j+1}`
  (`Label.IsSmallOld.stageBlockGauge_eq_one_of_mem_oldNbhd`).
* **The bonds of the scales `> j`**, the field `V_n` among them, are not moved: `ũ` is `id` at the
  centres of the cells of `T^{(i)}`, `i > j`.

So the gauge of `def:box-fluctuation`(iv) is not changed (it reads the data on `T^r_0` only), and
neither are `χ'` and `χ_{h,1/2}`.

## Main statements

* `CoreLean.WilsonLoop.Label.IsSmallOld.boxTree_subset_bondsWithin_reducedRegion`: the bonds of
  `T^r_0` of a scale `i < n` lie within `Z''_{i+1}`.
* `CoreLean.WilsonLoop.Label.IsSmallOld.stageBlockGauge_eq_one_of_mem_reducedRegion`,
  `.stageBlockGauge_eq_one_of_mem_oldNbhd`: `ũ` is `id` on `Z''_{j+1}` and on `W_h^{∼3}`.
* `CoreLean.WilsonLoop.Label.IsSmallOld.eqOn_stageGaugeTransform_boxReadBonds`: `𝒢_j` fixes the
  data on the bonds read by `χ' χ_{h,1/2}`, for every `j < n`.
* `CoreLean.WilsonLoop.Label.IsSmallOld.boxFluctuationFactor_stageGaugeTransform`:
  `χ' χ_{h,1/2}` is invariant under `𝒢_j`, as a function of `V^{(N)}`.

## Implementation notes

* **No case distinction at `n₀`.**  For `n₀ < j < n` the set `𝖯'_j` meets `X \ Ω_j`, and `ũ`
  moves data in the box `Λ_X`.  It moves none which the factor reads: the argument above holds for
  every `j < n` alike.
* **No uniqueness of the gauge of the tree.** Membership in the layers follows from the box
  geometry supplied by `IsSmallOld` (`boxTree_subset_layerBonds`). The data on `T^r_0` are fixed,
  so the gauge of (iv) is unchanged. The minimiser `U_{h,1/2}` is also a function of fixed data.
* **The Core's argument** for (iii) ("formed from the plaquettes of the configurations and from the
  regularity of the data, which are invariant by (i)") speaks of the configurations of the cascade.
  For `χ' χ_{h,1/2}` the argument here is simpler and different: the factor reads nothing that
  `𝒢_j` moves.

## References

* Core, `lem:stage-invariance`(iii), `def:box-fluctuation`(i)–(v) and the remark after it,
  `def:reduced-regions`, `lem:reduced-regions`(iii), `def:successive-sequences`,
  `lem:preparatory-geometry`(iii), (iv).
-/

@[expose] public section

open Finset

noncomputable section

namespace CoreLean

namespace WilsonLoop

variable {N : ℕ}

namespace Label

variable {C : CubeSystem} {n : ℕ} {ℓ : Label C n}

/-! ### The bonds of `T^r_0` below the scale `n` -/

namespace IsSmallOld

variable {P : OperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx} (hX : ℓ.IsSmallOld P X)
include hX

/-- **The bonds of `T^r_0` of a scale `i < n` lie within `Z''_{i+1}`** (Core,
`def:box-fluctuation`(iii) and the remark after it). They have both ends in `X` and, as bonds
of the layer `i`, neither end in `Ω''_{i+1}`. -/
theorem boxTree_subset_bondsWithin_reducedRegion (hL : 28 ≤ C.L) (R : SignedPerm (Fin 4)) {i : ℕ}
    (hi : i ≤ C.k) (hin : i < n) :
    ℓ.boxTree P X R i hi ⊆ C.bondsWithin i hi (ℓ.reducedRegion P X (i + 1)) := by
  intro b hb
  by_cases hih : P.oldOrder n ≤ i ∧ i ≤ n
  swap
  · simp [boxTree_eq_empty_of_not hih] at hb
  have hmem := hX.boxTree_subset_layerBonds hL R i hi hb
  rw [DomainSeq.mem_layerBonds, stageSeq_Ω, stageΩ_depth hX.isActive.depth_lt.le,
    stageΩ_depth hX.isActive.depth_lt.le] at hmem
  obtain ⟨hx, hy⟩ := Scales.mem_bondsWithin.mp
    (hX.bondsMeeting_treatedBox_subset_bondsWithin hi hin.le
      (hX.boxTree_subset_bondsMeeting R i hi hb))
  have hj := Nat.lt_succ_of_le hih.1
  exact Scales.mem_bondsWithin.mpr
    ⟨not_not.mp (mt (mem_reducedΩ_iff_of_mem_unionSites hj hx).mpr hmem.2.1),
      not_not.mp (mt (mem_reducedΩ_iff_of_mem_unionSites hj hy).mpr hmem.2.2)⟩

end IsSmallOld

/-! ### Where `ũ` is `id` -/

namespace IsSmallOld

variable {G : GaugeGroup N} {P : ROperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx}
  (hX : ℓ.IsSmallOld P.toOperationParams X)
include hX

/-- **`ũ` is `id` on `Z''_{j+1}`** (Core, `lem:stage-invariance`, `lem:preparatory-geometry`(iii)):
`Z''_{j+1} ⊂ X` does not meet `Ω''_{j+1}`, off which `ũ` is `id`
(`stageBlockGauge_eq_one_of_notMem`); for `j < h`, `ũ = id`. -/
theorem stageBlockGauge_eq_one_of_mem_reducedRegion {j : ℕ} {hj : j < n}
    (u : ℓ.stageGaugeSites P.toOperationParams X j hj → G.carrier) {x : Site C.size}
    (hx : x ∈ ℓ.reducedRegion P.toOperationParams X (j + 1)) :
    ℓ.stageBlockGauge P.toOperationParams X j hj u x = 1 := by
  rcases lt_or_ge j (P.oldOrder n) with hjh | hjh
  · exact stageBlockGauge_eq_one_of_lt_oldOrder hjh u x
  refine stageBlockGauge_eq_one_of_notMem hX u fun h ↦ ?_
  exact (mem_reducedΩ_iff_of_mem_unionSites (Nat.lt_succ_of_le hjh)
    (hX.reducedRegion_subset_unionSites _ hx)).mp h hx

/-- **`ũ` is `id` on `W_h^{∼3}`**, for every `j < n` (Core, `lem:stage-invariance`,
`def:box-fluctuation`(v)): `W_h^{∼3} = Z''_{h+1} ⊂ Z''_{j+1}` for `h ≤ j`
(`stageBlockGauge_eq_one_of_mem_reducedRegion`). -/
theorem stageBlockGauge_eq_one_of_mem_oldNbhd {j : ℕ} {hj : j < n}
    (u : ℓ.stageGaugeSites P.toOperationParams X j hj → G.carrier) {x : Site C.size}
    (hx : x ∈ ℓ.oldNbhd X (P.oldOrder n) 3) :
    ℓ.stageBlockGauge P.toOperationParams X j hj u x = 1 := by
  rcases lt_or_ge j (P.oldOrder n) with hjh | hjh
  · exact stageBlockGauge_eq_one_of_lt_oldOrder hjh u x
  have h1 := hX.isActive.oldOrder_lt_baseOrder
  have h2 := hX.isActive.baseOrder_add_one_lt
  refine hX.stageBlockGauge_eq_one_of_mem_reducedRegion u
    (hX.reducedRegion_mono (Nat.le_succ _) (by omega : P.oldOrder n + 1 ≤ j + 1) ?_)
  rwa [reducedRegion_of_le_baseOrder (by omega) (by omega) (by omega), Nat.succ_sub_one]

/-! ### The factor of the box -/

/-- **`𝒢_j` fixes the data on the bonds `B_Λ` read by the factor `χ' χ_{h,1/2}` of the box**, for
every `j < n` (Core, `lem:stage-invariance`(iii)): `ũ` is `id` at both ends of the bonds of `B_Λ`
of the scales `i ≤ j`, which are bonds of the layers of the last sequence (`𝐁₀`), bonds within
`Z''_{i+1} ⊂ Z''_{j+1}` (`T^r_0`) or bonds within `W_h^{∼2}`, and at the centres of the cells of the
scales `i > j`. -/
theorem eqOn_stageGaugeTransform_boxReadBonds (hL : 28 ≤ C.L) (R : SignedPerm (Fin 4)) {j : ℕ}
    {hj : j < n} (u : ℓ.stageGaugeSites P.toOperationParams X j hj → G.carrier)
    (W : Data G C.toScales) :
    Set.EqOn (ℓ.stageGaugeTransform P.toOperationParams X j hj u W).toBond W.toBond
      (hX.boxReadBonds hL R) := by
  refine Data.eqOn_gauge_of_forall W fun b hb hi ↦ ?_
  rcases lt_or_ge j b.1 with hji | hij
  · exact ⟨stageBlockGauge_centre_of_lt u hji hi _, stageBlockGauge_centre_of_lt u hji hi _⟩
  rcases hb with ((hb | ⟨_, hb⟩) | hb) | ⟨_, hb⟩
  · exact absurd (show b.1 = n from hb) (by omega)
  · have hjl : j < P.oldOrder n + P.depth := by
      have := hX.isActive.depth_lt
      unfold OperationParams.oldOrder
      omega
    exact hX.stageBlockGauge_centre_eq_one_of_mem_layerBonds hL hjl u hi hij
      ((hX.mem_boxBonds hL).1 hb).1
  · obtain ⟨_, -, h₁, h₂⟩ := Scales.mem_bondsUpTo.1 hb
    exact ⟨hX.stageBlockGauge_eq_one_of_mem_oldNbhd u (oldNbhd_mono (by norm_num) h₁),
      hX.stageBlockGauge_eq_one_of_mem_oldNbhd u (oldNbhd_mono (by norm_num) h₂)⟩
  · have hhi : P.oldOrder n ≤ b.1 := by
      by_contra h'
      simp [boxTree_eq_empty_of_not fun h'' ↦ h' h''.1] at hb
    obtain ⟨h₁, h₂⟩ := Scales.mem_bondsWithin.1
      (hX.boxTree_subset_bondsWithin_reducedRegion hL R hi (by omega) hb)
    have hsub := hX.reducedRegion_mono (Nat.le_succ_of_le hhi) (Nat.succ_le_succ hij)
    exact ⟨hX.stageBlockGauge_eq_one_of_mem_reducedRegion u (hsub h₁),
      hX.stageBlockGauge_eq_one_of_mem_reducedRegion u (hsub h₂)⟩

variable [CompactSpace G.carrier]

/-- **`χ' χ_{h,1/2}` is invariant under `𝒢_j`, as a function of `V^{(N)}`**, for every `j < n`
(Core, `lem:stage-invariance`(iii)): it reads the data on `B_Λ` only
(`dependsOnBonds_boxFluctuationFactor_boxReadBonds`), which `𝒢_j` fixes
(`eqOn_stageGaugeTransform_boxReadBonds`).  No hypothesis that `Λ_X` does not wrap around the torus
and no hypothesis of `thm:minimiser` is needed. -/
theorem boxFluctuationFactor_stageGaugeTransform (hL : 28 ≤ C.L) (𝔫 : StageNumbers C G)
    (R : SignedPerm (Fin 4)) (s : ℝ) {j : ℕ} {hj : j < n}
    (u : ℓ.stageGaugeSites P.toOperationParams X j hj → G.carrier) (W : Data G C.toScales) :
    hX.boxFluctuationFactor hL 𝔫 R s (ℓ.stageGaugeTransform P.toOperationParams X j hj u W) =
      hX.boxFluctuationFactor hL 𝔫 R s W :=
  hX.dependsOnBonds_boxFluctuationFactor_boxReadBonds hL 𝔫 R s
    (hX.eqOn_stageGaugeTransform_boxReadBonds hL R u W)

end IsSmallOld

end Label

end WilsonLoop

end CoreLean
