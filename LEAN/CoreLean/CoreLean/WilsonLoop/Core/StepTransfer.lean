module

public import CoreLean.WilsonLoop.Core.CubeUnionTwoGrids
public import CoreLean.WilsonLoop.Core.LinearSizeBounds
public import CoreLean.WilsonLoop.Core.StepGluing
public import CoreLean.WilsonLoop.Core.StepTermIndex

/-!
# The choices of a step are monotone in the large fields — `def:step-regions`

A step `n → n + 1` of the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`, `def:step-regions`)
reads the label of the order `n` only through `Z'_n`, the cubes of `𝗋_{n+1}` which meet its region
`Z_n` of large fields: the sets `D₁`, `D₂`, `D₃`, the regions `Ω_{n+1} = Ω(𝖯, 𝖰)`, the cubes `𝖱` and
the regions `Λ_{n+1}` of the cascade are formed from `Z'_n` and the choices `𝖯`, `𝖰`, `𝖱` and the
failing bonds.  This file shows that

* a label **with fewer large fields at its order** can make every choice of the step
  (`Label.newRegions_subset_of_Zp_subset`): for `Z'_n(ℓ') ⊆ Z'_n(ℓ)` every region `Ω_{n+1}` of a
  step of `ℓ` is one of `ℓ'`.  The region `Ω(𝖯, 𝖰)` depends on `(𝖯, Z'_n)` only through
  `D₂ = 𝕋 \ (𝖯'^∼ ∪ Z'^{∼5}_n)`, and the cubes which `Z'^{∼4}_n(ℓ)` has beyond `Z'^{∼4}_n(ℓ')`
  can be added to `𝖯'` for `ℓ'`: they lie in `D₁(ℓ')`, and every union of cubes of `𝗋_{n+1}`
  is `𝖷'` for a union `𝖷` of cubes of `𝗌_{n+1}` in it (`CubeGrid.exists_subset_refine_meet_eq`);
* in particular a label **without large fields at its order** can make every choice of the step of
  any label.

So a step can create, at the scale `n + 1`, every region which the step of a label with large
fields at the scale `n` creates there: a region of large fields can be *born* at the step `n + 1`
with the shape which it has in another term at that scale.  The index of the step with the same
sets is `Label.StepTermIndex.transfer`.

## Main statements

* `CoreLean.WilsonLoop.CubeGrid.exists_subset_refine_meet_eq`: every union of cubes of a coarser
  grid is the contraction of a union of cubes of the finer grid in it.
* `CoreLean.WilsonLoop.Label.newRegions_subset_of_Zp_subset`: the step is monotone in `Z'_n`;
  `Label.newRegions_subset_of_Z_subset`: the form for `Z_n`.
  `Label.exists_D₂_eq_of_Zp_subset`: the set `D₂` on which it rests.
* `Label.StepTermIndex.transfer`: the index with the same three sets;
  `Label.StepTermIndex.exists_eq_of_Zp_subset`: it exists for a label with fewer large fields.

## Implementation notes

[WL] `lem:matched-decomposition` does not say how the step is replayed.  With the closed cubes of
`def:step-regions`, where `𝖯'` is the set of the cubes of `𝗋_{n+1}` which *meet* `𝖯`, adding to `𝖯`
all the cubes of `𝗌_{n+1}` in a union `X` of cubes of `𝗋_{n+1}` adds `X^∼` to `𝖯'`
(`CubeGrid.meet_refine`), one layer too many for a label with large fields.  We add only the central
cube of `𝗌_{n+1}` in each cube of `X`, which touches no other cube of `𝗋_{n+1}` since the ratio of
the sides is odd and more than `1` (`CubeSystem.s_side_lt_r_side`).

The home of `CubeGrid.exists_subset_refine_meet_eq` is `Core/CubeUnionTwoGrids.lean`, that of
`Cubes.enlarge_sdiff_union_enlargeIter` is next to `Cubes.enlargeIter_union`
(`Core/Localisation.lean`), and that of `CubeSystem.s_side_lt_r_side` is
`Core/CubeSystemSides.lean`; they are here to spare the dependents of those files a rebuild.

## References

* Core `def:step-regions`, `eq:new-omega`, `def:step-operation`.
* [WL] `lem:matched-decomposition`.
-/

@[expose] public section

open Finset

namespace CoreLean

namespace WilsonLoop

open Blocks Cubes

/-! ### Every union of coarse cubes is a contraction -/

/-- **Every union `X` of cubes of a strictly coarser grid is `Y'` for a union `Y ⊆ X` of cubes of
the finer grid** (Core, `def:step-regions`, where `Y'` is the union of the coarse cubes which meet
`Y`): `Y` consists of the central cubes of the cubes of `X`, which touch only cubes with the same
parent, the ratio of the sides being odd and more than `1`. -/
theorem CubeGrid.exists_subset_refine_meet_eq {n : ℕ} [NeZero n] {g G : CubeGrid n}
    (h : g.side ∣ G.side) (hlt : g.side < G.side) (X : Finset G.Idx) :
    ∃ Y ⊆ refine g G X, meet g G Y = X := by
  have ht := odd_div_side h
  have hmul := div_side_mul_num h
  -- the ratio of the sides is at least `3`
  have hone : 1 ≤ (G.side / g.side - 1) / 2 := by
    have h1 := (Nat.lt_div_iff_mul_lt' h 1).2 (by simpa using hlt)
    obtain ⟨a, ha⟩ := ht
    omega
  let ctr : G.Idx → g.Idx := fun Q μ ↦ blockCtr (G.side / g.side) (Q μ)
  -- a cube which touches the central cube of `Q` lies in `Q`
  have hpar : ∀ {Q : G.Idx} {q : g.Idx}, Touch (ctr Q) q → parent g G q = Q := fun hq ↦
    funext fun μ ↦ (cd_sub_blockCtr_le_iff_eq hmul ht _ _).1 ((near_iff'.1 hq μ).trans hone)
  have hself : ∀ Q, Touch (ctr Q) (ctr Q) := fun Q ↦ near_refl _ _
  refine ⟨X.image ctr, image_subset_iff.2 fun Q hQ ↦ mem_refine.2 ((hpar (hself Q)).symm ▸ hQ), ?_⟩
  ext Q
  rw [mem_meet]
  constructor
  · rintro ⟨q, rfl, c, hc, hcq⟩
    obtain ⟨P, hP, rfl⟩ := mem_image.1 hc
    exact (hpar hcq).symm ▸ hP
  · exact fun hQ ↦ ⟨ctr Q, hpar (hself Q), ctr Q, mem_image_of_mem _ hQ, hself Q⟩

/-- The cubes which the `k` layers about `X` have beyond those about a part `Y`, enlarged by one
layer, complete `Y^{∼(k+1)}` to `X^{∼(k+1)}`. -/
theorem Cubes.enlarge_sdiff_union_enlargeIter {m : ℕ} [NeZero m] {X Y : Finset (Fin 4 → ZMod m)}
    (h : Y ⊆ X) (k : ℕ) :
    enlarge (enlargeIter k X \ enlargeIter k Y) ∪ enlargeIter (k + 1) Y =
      enlargeIter (k + 1) X := by
  rw [enlargeIter_succ, enlargeIter_succ, ← enlarge_union,
    sdiff_union_of_subset (enlargeIter_mono h k)]

/-- The cubes of `𝗌_j` are strictly smaller than those of `𝗋_j`, in whose side `L > 1` of them fit
(Core, `def:parameters`; `CubeSystem.mul_s_side_le_r_side`). -/
theorem CubeSystem.s_side_lt_r_side {C : CubeSystem} {j : ℕ} (hj : j ≤ C.k) :
    (C.s j hj).side < (C.r j hj).side :=
  (lt_mul_left (C.s j hj).side_pos C.one_lt_L).trans_le (C.mul_s_side_le_r_side hj)

/-! ### The regions of two steps -/

namespace Label

open CubeGrid

variable {C : CubeSystem} {ord : ℕ} {ℓ ℓ' : Label C ord} {hk : ord < C.k}

/-- `Z'_n` is monotone in `Z_n`. -/
theorem Zp_subset_of_Z_subset (h : ℓ'.Z ord ⊆ ℓ.Z ord) : ℓ'.Zp hk ⊆ ℓ.Zp hk :=
  meet_mono (inner_mono h)

/-- **`D₂` of a step from a label with fewer large fields at its order** (Core,
`def:step-regions`(i), (ii)): if `Z'_n(ℓ') ⊆ Z'_n(ℓ)`, then for every `𝖯` in `D₁(ℓ)` some `𝖯̃` in
`D₁(ℓ')` gives the same `D₂`.  It is `𝖯 ∪ 𝖷` with `𝖷' = Z'^{∼4}_n(ℓ) \ Z'^{∼4}_n(ℓ')`, for which
`𝖷'^∼ ∪ Z'^{∼5}_n(ℓ') = Z'^{∼5}_n(ℓ)`. -/
theorem exists_D₂_eq_of_Zp_subset (h : ℓ'.Zp hk ⊆ ℓ.Zp hk) {P : Finset (C.s (ord + 1) hk).Idx}
    (hP : P ⊆ refine (C.s (ord + 1) hk) (C.r (ord + 1) hk) (ℓ.D₁ hk)) :
    ∃ P' ⊆ refine (C.s (ord + 1) hk) (C.r (ord + 1) hk) (ℓ'.D₁ hk), ℓ'.D₂ hk P' = ℓ.D₂ hk P := by
  obtain ⟨X, hX, hXm⟩ := exists_subset_refine_meet_eq (C.s_side_dvd_r hk)
    (CubeSystem.s_side_lt_r_side hk) (enlargeIter 4 (ℓ.Zp hk) \ enlargeIter 4 (ℓ'.Zp hk))
  refine ⟨P ∪ X, union_subset (hP.trans (refine_mono (compl_subset_compl.2 (enlargeIter_mono h 4))))
    (hX.trans (refine_mono fun c hc ↦ mem_compl.2 (mem_sdiff.1 hc).2)), ?_⟩
  rw [D₂, D₂, meet_union, hXm, enlarge_union, union_assoc, enlarge_sdiff_union_enlargeIter h 4]

/-- **The step is monotone in the region of large fields** (Core, `def:step-regions`): if
`Z'_n(ℓ') ⊆ Z'_n(ℓ)`, every region `Ω_{n+1} = Ω(𝖯, 𝖰)` of the step of `ℓ` is a region `Ω(𝖯̃, 𝖰)` of
the step of `ℓ'`, with the same `D₂` (`exists_D₂_eq_of_Zp_subset`), hence the same `D₃`.  So a step
from a label with fewer large fields can create the large fields which the other label has kept. -/
theorem newRegions_subset_of_Zp_subset (h : ℓ'.Zp hk ⊆ ℓ.Zp hk) :
    ℓ.newRegions hk ⊆ ℓ'.newRegions hk := by
  intro Ω hΩ
  obtain ⟨P, hP, Q, hQ, rfl⟩ := mem_newRegions.1 hΩ
  obtain ⟨P', hP', hD⟩ := exists_D₂_eq_of_Zp_subset h hP
  have hΩ' : ℓ'.newΩ hk P' Q = ℓ.newΩ hk P Q := by rw [newΩ, newΩ, hD]
  rw [← hΩ']
  exact newΩ_mem_newRegions _ _ hP' (by rwa [D₃, hD])

/-- **The step is monotone in `Z_n`** (`newRegions_subset_of_Zp_subset`). -/
theorem newRegions_subset_of_Z_subset (h : ℓ'.Z ord ⊆ ℓ.Z ord) :
    ℓ.newRegions hk ⊆ ℓ'.newRegions hk :=
  newRegions_subset_of_Zp_subset (Zp_subset_of_Z_subset h)

/-! ### The index with the same sets -/

namespace StepTermIndex

variable (h : ℓ.newRegions hk ⊆ ℓ'.newRegions hk) (p : ℓ.StepTermIndex hk)

/-- **The index of a new term of the step of `ℓ'` with the three sets `(Ω_{n+1}, 𝖱, Λ_{n+1})` of an
index of the step of `ℓ`**, when every region `Ω_{n+1}` of the step of `ℓ` is one of `ℓ'`: the
cubes `𝖱` and the regions of the cascade depend only on `Ω_{n+1}`. -/
def transfer : ℓ'.StepTermIndex hk :=
  ⟨⟨p.region, h p.region.2⟩, ⟨p.R, mem_powerset.2 p.R_subset⟩, ⟨p.newΛ, p.newΛ_mem_cascadeRegions⟩⟩

/- The three projections unfold `transfer` before closing by `rfl`: a term-mode `rfl` makes the
kernel unfold the regions `newRegions` of the two labels, and times out. -/

@[simp]
theorem region_transfer :
    ((p.transfer h).region : Finset (C.r (ord + 1) hk).Idx) = p.region := by
  unfold transfer
  exact Subtype.coe_mk _ _

@[simp]
theorem R_transfer : (p.transfer h).R = p.R := by
  unfold transfer; rfl

@[simp]
theorem newΛ_transfer : (p.transfer h).newΛ = p.newΛ := by
  unfold transfer; rfl

/-- **Every new term of a step has its three sets in the step of a label with fewer large fields**
(Core, `def:step-regions`, `eq:step-term`): the index is `transfer`, by the monotonicity of the
step (`newRegions_subset_of_Zp_subset`). -/
theorem exists_eq_of_Zp_subset (h : ℓ'.Zp hk ⊆ ℓ.Zp hk) (p : ℓ.StepTermIndex hk) :
    ∃ q : ℓ'.StepTermIndex hk, (q.region : Finset (C.r (ord + 1) hk).Idx) = p.region ∧
      q.R = p.R ∧ q.newΛ = p.newΛ :=
  ⟨p.transfer (newRegions_subset_of_Zp_subset h), region_transfer _ p, R_transfer _ p,
    newΛ_transfer _ p⟩

end StepTermIndex

end Label

end WilsonLoop

end CoreLean
