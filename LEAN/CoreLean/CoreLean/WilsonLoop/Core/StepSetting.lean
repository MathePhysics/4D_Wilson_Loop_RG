module

public import CoreLean.WilsonLoop.Core.MinimalSequence

@[expose] public section

/-!
# The bonds of a step: `𝖻(𝒪)`, `𝖼(𝒪)`, the central bonds and `𝖻^*(𝒪)`

A step of the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`, `def:step-setting`) from the scale
`n` to the scale `n + 1` integrates the field of `T^{(n)}` on the bonds with an end in
`𝒪 = Ω_{n+1}` with its averages on `T^{(n+1)}` held fixed.  This file defines the combinatorics of
the step:

* `𝖻(𝒪)`, the positive bonds of `T^{(n)}` with an end in `𝒪`, is `Scales.bondsMeeting n 𝒪`, and
  `𝖼(𝒪)`, the positive bonds of `T^{(n+1)}` with an end in `𝒪`, is
  `Scales.bondsMeeting (n + 1) 𝒪` (`def:step-setting`(i));
* the *central bond* `b_0(c)` of a bond `c` of `T^{(n+1)}` is the bond of the straight path `[c]`
  of `def:block-paths` which joins the two blocks `B^1(c_-)` and `B^1(c_+)`
  (`def:step-setting`(ii));
* `𝖻^*(𝒪) = 𝖻(𝒪) \ {b_0(c) | c ∈ 𝖼(𝒪)}` (`def:step-setting`(ii)).

The central bond is first defined on the *unit lattice* of a pair of lattices, the lattice with
`L * m` sites per side and its block lattice with `m` sites per side, on which the average `M` of
`CoreLean.WilsonLoop.blockAverage` acts (`unitCentralBond`); the unit averages of
`Core/UnitAverage.lean` live there.  The bonds of `T^{(n)}` are then the bonds of the unit lattice
of `T^{(n+1)}`, along `cellNum n = L * cellNum (n + 1)`.

## Main definitions

* `CoreLean.WilsonLoop.unitCentralBond L c`: the central bond `(μ, L y + ⌊L/2⌋ e_μ)` of the bond
  `c = (μ, y)` of the block lattice, a bond of the unit lattice.
* `CoreLean.WilsonLoop.Scales.centralBondAt n hn c`: the central bond `b_0(c)` of a bond of
  `T^{(n+1)}`, a bond of `T^{(n)}`.
* `CoreLean.WilsonLoop.Scales.starBondsOf n hn 𝖻 𝖼`: the bonds `𝖻 \ {b_0(c) | c ∈ 𝖼}`;
  `CoreLean.WilsonLoop.Scales.stepStarBonds n hn 𝒪`: the bonds `𝖻^*(𝒪)` of `T^{(n)}`.
* `CoreLean.WilsonLoop.Scales.unitBond`, `Scales.unitStarBonds`, `Scales.unitStarBondsIn`,
  `Scales.unitStarBondsOut`, `Scales.unitGauge`: the bonds of `T^{(n)}`, of `𝖻^*(𝒪)`, of
  `𝖻^*(Λ)` and of `𝖻^*(𝒪) \ 𝖻^*(Λ)` as bonds of the unit lattice of `T^{(n+1)}`, and the values
  of a gauge transformation at the sites of `T^{(n)}`.
* `CoreLean.WilsonLoop.Scales.fineBond`, `Scales.centralBond`, `Scales.starBonds`: the same objects
  given by their *records* `(μ, x)`, the direction and the fine site of the first end, as the
  fields of the scale `n + 1` (`ScaleForms`) are recorded.

## Main statements

* `CoreLean.WilsonLoop.blockIdx_unitCentralBond`, `blockIdx_unitCentralBond_add_unit`: the first end
  of `b_0(c)` lies in the block of `c_-`, the second in the block of `c_+`.
* `CoreLean.WilsonLoop.unitCentralBond_injective`, `Scales.centralBondAt_injective`: distinct bonds
  have distinct central bonds (the remark after `def:coordinate-setting`, which makes `h` of
  `def:unit-average`(ii) well defined).
* `CoreLean.WilsonLoop.Scales.fineBond_centralBondAt`: the record of `b_0(c)` is
  `Scales.centralBond`; `Scales.starBonds_succ`: the records of `𝖻^*(𝒪)` are `Scales.starBonds`,
  and `Scales.preimage_fineBond_starBonds_succ`: the bonds of `𝖻^*(𝒪)` are those with records in
  `Scales.starBonds`.
* `CoreLean.WilsonLoop.Scales.mem_stepStarBonds`, `Scales.centralBondAt_notMem_stepStarBonds`.

## Implementation notes

* The Core takes `L` odd, and so do the statements here; the blocks have `⌊L/2⌋ = (L - 1)/2`
  points on each side of their centres (`CoreLean.WilsonLoop.blockIdx`).
* The Core's indices are kept: `n` is the order of the step, `hn : n + 1 ≤ k`.  The record forms
  `Scales.centralBond j`, `Scales.starBonds j` are indexed by the coarse scale `j = n + 1`, as the
  boundary fields of the scale `j` which live on them (`Label.boundaryBonds`).

## References

* Core, `def:block-paths`, `def:step-setting`(i), (ii), `def:unit-average`(ii),
  `def:coordinate-setting`(i).
-/

open Finset

noncomputable section

namespace CoreLean

namespace WilsonLoop

open Blocks

/-! ### The central bond on the unit lattice -/

section Unit

variable {L m : ℕ}

/-- **The central bond `b_0(c)`** (Core, `def:step-setting`(ii), `def:coordinate-setting`(i)) of a
positive bond `c = (μ, y)` of the lattice with `m` sites per side, a positive bond of the lattice
with `L * m` sites per side: the bond of the straight path `[c]` of `L` bonds from `L y` to
`L (y + e_μ)` (`def:block-paths`) which goes from the block `B^1(c_-)` to the block `B^1(c_+)`.
For an odd `L` its first end is `L y + ((L - 1)/2) e_μ`, where `L y = scaleSite L y` is the
centre `blockCtr L y` of the block of `y`. -/
def unitCentralBond (L : ℕ) (c : Fin 4 × Site m) : Fin 4 × Site (L * m) :=
  (c.1, (fun σ ↦ blockCtr L (c.2 σ)) + (L / 2) • unit _ c.1)

@[simp]
theorem fst_unitCentralBond (c : Fin 4 × Site m) : (unitCentralBond L c).1 = c.1 := rfl

/-- The coordinates of the first end of the central bond: `L y_σ + ⌊L/2⌋ δ_{σμ}`. -/
theorem unitCentralBond_snd_eq (c : Fin 4 × Site m) :
    (unitCentralBond L c).2 =
      fun σ ↦ ((L * (c.2 σ).val + if σ = c.1 then L / 2 else 0 : ℕ) : ZMod (L * m)) := by
  funext σ
  by_cases h : σ = c.1
  · subst h
    simp [unitCentralBond, blockCtr, unit]
  · simp [unitCentralBond, blockCtr, unit, h]

/-- The first end of the central bond is the centre `L y` of the block of `c_-`, moved by
`⌊L/2⌋ e_μ`. -/
theorem unitCentralBond_snd_apply (c : Fin 4 × Site m) (σ : Fin 4) :
    (unitCentralBond L c).2 σ = (blockCtr L (c.2 σ) : ZMod (L * m)) +
      (((if σ = c.1 then L / 2 else 0 : ℕ) : ℤ) : ZMod (L * m)) := by
  simp only [unitCentralBond_snd_eq, blockCtr, Int.cast_natCast, Nat.cast_add]

/-- **The first end of `b_0(c)` lies in the block `B^1(c_-)`.** -/
theorem blockIdx_unitCentralBond [NeZero m] (hL : Odd L) (c : Fin 4 × Site m) (σ : Fin 4) :
    blockIdx L m ((unitCentralBond L c).2 σ) = c.2 σ := by
  have : NeZero (L * m) := ⟨Nat.mul_ne_zero hL.pos.ne' (NeZero.ne m)⟩
  rw [unitCentralBond_snd_apply, blockIdx_blockCtr_add_intCast rfl hL]
  obtain ⟨a, rfl⟩ := hL
  split_ifs <;> rw [Int.natAbs_natCast] <;> omega

/-- **The second end of `b_0(c)` lies in the block `B^1(c_+)`.** -/
theorem blockIdx_unitCentralBond_add_unit [NeZero m] (hL : Odd L) (c : Fin 4 × Site m)
    (σ : Fin 4) :
    blockIdx L m (((unitCentralBond L c).2 + unit (L * m) c.1) σ) = (c.2 + unit m c.1) σ := by
  have : NeZero (L * m) := ⟨Nat.mul_ne_zero hL.pos.ne' (NeZero.ne m)⟩
  by_cases h : σ = c.1
  · have e : ((unitCentralBond L c).2 + unit (L * m) c.1) σ =
        (blockCtr L ((c.2 + unit m c.1) σ) : ZMod (L * m)) +
          ((((L / 2 : ℕ) : ℤ) + 1 - L : ℤ) : ZMod (L * m)) := by
      have h1 : (blockCtr L (1 : ZMod m) : ZMod (L * m)) = ((L : ℤ) : ZMod (L * m)) := by
        simpa using blockCtr_eq_intCast (s := L) (n := L * m) rfl (u := (1 : ZMod m)) (t := 1)
          (by simp)
      simp only [Pi.add_apply, unitCentralBond_snd_apply, h, ite_true, unit, Pi.single_eq_same,
        blockCtr_add rfl, h1, Int.cast_add, Int.cast_sub, Int.cast_natCast, Int.cast_one]
      ring
    rw [e, blockIdx_blockCtr_add_intCast rfl hL]
    obtain ⟨a, rfl⟩ := hL
    omega
  · rw [Pi.add_apply, unitCentralBond_snd_apply]
    simp only [h, ite_false, unit, Pi.add_apply, Pi.single_apply, add_zero]
    rw [blockIdx_blockCtr_add_intCast rfl hL _ (by simp)]

/-- **Distinct bonds have distinct central bonds** (Core, the remark after
`def:coordinate-setting`): the first end of `b_0(c)` lies in the block of `c_-`. -/
theorem unitCentralBond_injective [NeZero m] (hL : Odd L) :
    Function.Injective (unitCentralBond (m := m) L) := by
  intro c c' h
  have h1 : c.1 = c'.1 := by simpa using congrArg Prod.fst h
  refine Prod.ext h1 (funext fun σ ↦ ?_)
  rw [← blockIdx_unitCentralBond hL c σ, ← blockIdx_unitCentralBond hL c' σ, h]

end Unit

/-! ### The central bonds and the bonds `𝖻^*(𝒪)` of a step -/

namespace Scales

variable (S : Scales)

/-- **The central bond `b_0(c)`** (Core, `def:step-setting`(ii)) of a positive bond `c` of
`T^{(n+1)}`: the bond of `T^{(n)}` of the path `[c]` which goes from `B^1(c_-)` to `B^1(c_+)`, the
central bond of the unit lattice (`unitCentralBond`) read on `T^{(n)}` along
`L · cellNum (n + 1) = cellNum n`. -/
def centralBondAt (n : ℕ) (hn : n + 1 ≤ S.k) (c : Fin 4 × Site (S.cellNum (n + 1))) :
    Fin 4 × Site (S.cellNum n) :=
  ((unitCentralBond S.L c).1, (unitCentralBond S.L c).2.cast (S.L_mul_cellNum_succ (by omega)))

@[simp]
theorem fst_centralBondAt (n : ℕ) (hn : n + 1 ≤ S.k) (c : Fin 4 × Site (S.cellNum (n + 1))) :
    (S.centralBondAt n hn c).1 = c.1 := rfl

/-- Distinct bonds of `T^{(n+1)}` have distinct central bonds. -/
theorem centralBondAt_injective (n : ℕ) (hn : n + 1 ≤ S.k) :
    Function.Injective (S.centralBondAt n hn) := by
  intro c c' h
  have h1 : (unitCentralBond S.L c).1 = (unitCentralBond S.L c').1 := by
    simpa using congrArg Prod.fst h
  exact unitCentralBond_injective S.odd_L
    (Prod.ext h1 (Site.cast_injective _ (congrArg Prod.snd h)))

/-- The record `(μ, x)` of a positive bond `(μ, y)` of `T^{(j)}`, from `y` to `y + e_μ`: its
direction and the fine site `x` of its first end, the centre of the cell of `y`.  The fields of
the scale `j + 1` (`ScaleForms`) are recorded at these pairs. -/
def fineBond (j : ℕ) (hj : j ≤ S.k) (b : Fin 4 × Site (S.cellNum j)) : Fin 4 × Site S.size :=
  (b.1, (S.cells j hj).centre b.2)

theorem fineBond_injective (j : ℕ) (hj : j ≤ S.k) : Function.Injective (S.fineBond j hj) :=
  fun _ _ h ↦ by
    simp only [fineBond, Prod.mk.injEq] at h
    exact Prod.ext h.1 ((S.cells j hj).centre_injective h.2)

/-- **The central bond `b_0(c)`, by its record** (Core, `def:step-setting`(ii),
`def:block-paths`(ii)) of a positive bond `c = (μ, y)` of `T^{(j)}`, `j ≥ 1`: the record of the bond
of the straight path `[c]` of `L` bonds of `T^{(j-1)}` from `y` to `y + e_μ` which goes from the
block `B^1(y)` to the block `B^1(y + e_μ)`; its first end is `y + ((L - 1)/2) a_{j-1} e_μ`.  It is
the record of `Scales.centralBondAt` (`Scales.fineBond_centralBondAt`). -/
def centralBond (j : ℕ) (hj : j ≤ S.k) (c : Fin 4 × Site (S.cellNum j)) : Fin 4 × Site S.size :=
  (c.1, (S.cells j hj).centre c.2 + ((S.L - 1) / 2 * S.L ^ (j - 1)) • unit _ c.1)

/-- **The bonds `𝖻^*(Ω)` of a step to the scale `j`, by their records** (Core,
`def:step-setting`(i), (ii), with `𝒪 = Ω`): the positive bonds of `T^{(j-1)}` with an end in `Ω`,
but the central bonds of the positive bonds of `T^{(j)}` with an end in `Ω`.  They are the records
of `Scales.stepStarBonds` (`Scales.starBonds_succ`). -/
def starBonds (j : ℕ) (hj : j ≤ S.k) (Ω : Finset (Site S.size)) : Set (Fin 4 × Site S.size) :=
  S.fineBond (j - 1) (by omega) '' ↑(S.bondsMeeting (j - 1) (by omega) Ω) \
    S.centralBond j hj '' ↑(S.bondsMeeting j hj Ω)

theorem starBonds_empty (j : ℕ) (hj : j ≤ S.k) : S.starBonds j hj ∅ = ∅ := by
  simp [starBonds, bondsMeeting]

/-- The first end of the central bond: the point `L y + ⌊L/2⌋ e_μ` of `T^{(n)}`. -/
theorem centralBondAt_snd (n : ℕ) (hn : n + 1 ≤ S.k) (c : Fin 4 × Site (S.cellNum (n + 1))) :
    (S.centralBondAt n hn c).2 = fun σ ↦
      ((S.L * (c.2 σ).val + if σ = c.1 then S.L / 2 else 0 : ℕ) : ZMod (S.cellNum n)) := by
  simp only [centralBondAt, unitCentralBond_snd_eq, Site.cast_natCast]

/-- **The record of the central bond `b_0(c)` is `Scales.centralBond`**: the fine site of the first
end of `b_0(c)` is `y + ((L - 1)/2) a_n e_μ`. -/
theorem fineBond_centralBondAt (n : ℕ) (hn : n + 1 ≤ S.k) (c : Fin 4 × Site (S.cellNum (n + 1))) :
    S.fineBond n (by omega) (S.centralBondAt n hn c) = S.centralBond (n + 1) hn c := by
  refine Prod.ext rfl (funext fun σ ↦ ?_)
  simp only [fineBond, centralBond, centralBondAt_snd, CubeGrid.centre, Pi.add_apply,
    Pi.smul_apply, Nat.add_sub_cancel]
  change (blockCtr (S.L ^ n)
      (((S.L * (c.2 σ).val + if σ = c.1 then S.L / 2 else 0 : ℕ) : ZMod (S.cellNum n))) :
        ZMod S.size) = (blockCtr (S.L ^ (n + 1)) (c.2 σ) : ZMod S.size) + _
  rw [blockCtr_eq_intCast (S.L_pow_mul_cellNum (by omega)) (Int.cast_natCast _),
    blockCtr_eq_intCast (S.L_pow_mul_cellNum (by omega)) (t := (c.2 σ).val) (by simp)]
  have hL2 : S.L / 2 = (S.L - 1) / 2 := by obtain ⟨a, ha⟩ := S.odd_L; omega
  by_cases h : σ = c.1
  · simp only [h, ite_true, unit, Pi.single_eq_same, nsmul_eq_mul, mul_one, hL2]
    generalize (S.L - 1) / 2 = a
    push_cast
    ring
  · simp only [h, ite_false, unit, Pi.single_apply, smul_zero]
    push_cast
    ring

/-- **The bonds `𝖻 \ {b_0(c) | c ∈ 𝖼}`** of a set `𝖻` of positive bonds of `T^{(n)}` and a set
`𝖼` of positive bonds of `T^{(n+1)}` (Core, `def:step-setting`(ii), the remark after
`def:coordinate-setting`, `def:preparatory-tests`): the bonds of `𝖻` which are not central bonds of
bonds of `𝖼`.  The bonds `𝖻^*(𝒪)` of a step (`stepStarBonds`) and the bonds `D*_j` of a stage of
the operation `𝐑` (`Label.stageStarBonds`) are of this form; on the unit lattice they are the star
bonds of a setting of the coordinates (`Scales.starBonds_coordinateSetsOf`). -/
def starBondsOf (n : ℕ) (hn : n + 1 ≤ S.k) (b : Finset (Fin 4 × Site (S.cellNum n)))
    (c : Finset (Fin 4 × Site (S.cellNum (n + 1)))) : Finset (Fin 4 × Site (S.cellNum n)) :=
  b \ c.image (S.centralBondAt n hn)

/-- **The bonds `𝖻^*(𝒪)` of a step** (Core, `def:step-setting`(ii)) of the order `n`, with
`𝒪 = Ω`: the positive bonds of `T^{(n)}` with an end in `Ω` (the set `𝖻(𝒪)`), but the central bonds
of the positive bonds of `T^{(n+1)}` with an end in `Ω` (the set `𝖼(𝒪)`). -/
def stepStarBonds (n : ℕ) (hn : n + 1 ≤ S.k) (Ω : Finset (Site S.size)) :
    Finset (Fin 4 × Site (S.cellNum n)) :=
  S.starBondsOf n hn (S.bondsMeeting n (by omega) Ω) (S.bondsMeeting (n + 1) hn Ω)

variable {S}

theorem mem_starBondsOf {n : ℕ} {hn : n + 1 ≤ S.k} {b : Finset (Fin 4 × Site (S.cellNum n))}
    {c : Finset (Fin 4 × Site (S.cellNum (n + 1)))} {e : Fin 4 × Site (S.cellNum n)} :
    e ∈ S.starBondsOf n hn b c ↔ e ∈ b ∧ ∀ d ∈ c, S.centralBondAt n hn d ≠ e := by
  simp [starBondsOf]

theorem starBondsOf_subset (n : ℕ) (hn : n + 1 ≤ S.k) (b : Finset (Fin 4 × Site (S.cellNum n)))
    (c : Finset (Fin 4 × Site (S.cellNum (n + 1)))) : S.starBondsOf n hn b c ⊆ b :=
  sdiff_subset

/-- The central bond of a bond of `𝖼` is not a bond of `𝖻 \ {b_0(c) | c ∈ 𝖼}`. -/
theorem centralBondAt_notMem_starBondsOf {n : ℕ} {hn : n + 1 ≤ S.k}
    {b : Finset (Fin 4 × Site (S.cellNum n))} {c : Finset (Fin 4 × Site (S.cellNum (n + 1)))}
    {d : Fin 4 × Site (S.cellNum (n + 1))} (hd : d ∈ c) :
    S.centralBondAt n hn d ∉ S.starBondsOf n hn b c :=
  fun h ↦ (mem_starBondsOf.1 h).2 d hd rfl

theorem mem_stepStarBonds {n : ℕ} {hn : n + 1 ≤ S.k} {Ω : Finset (Site S.size)}
    {b : Fin 4 × Site (S.cellNum n)} :
    b ∈ S.stepStarBonds n hn Ω ↔
      b ∈ S.bondsMeeting n (by omega) Ω ∧
        ∀ c ∈ S.bondsMeeting (n + 1) hn Ω, S.centralBondAt n hn c ≠ b :=
  mem_starBondsOf

theorem stepStarBonds_subset (n : ℕ) (hn : n + 1 ≤ S.k) (Ω : Finset (Site S.size)) :
    S.stepStarBonds n hn Ω ⊆ S.bondsMeeting n (by omega) Ω :=
  starBondsOf_subset ..

/-- The central bond of a bond of `𝖼(𝒪)` is not a bond of `𝖻^*(𝒪)`. -/
theorem centralBondAt_notMem_stepStarBonds {n : ℕ} {hn : n + 1 ≤ S.k}
    {Ω : Finset (Site S.size)} {c : Fin 4 × Site (S.cellNum (n + 1))}
    (hc : c ∈ S.bondsMeeting (n + 1) hn Ω) : S.centralBondAt n hn c ∉ S.stepStarBonds n hn Ω :=
  centralBondAt_notMem_starBondsOf hc

@[simp]
theorem stepStarBonds_empty (n : ℕ) (hn : n + 1 ≤ S.k) : S.stepStarBonds n hn ∅ = ∅ := by
  simp [stepStarBonds, starBondsOf]

/-- **The records of the bonds `𝖻^*(𝒪)` are `Scales.starBonds`.** -/
theorem starBonds_succ (n : ℕ) (hn : n + 1 ≤ S.k) (Ω : Finset (Site S.size)) :
    S.starBonds (n + 1) hn Ω = S.fineBond n (by omega) '' ↑(S.stepStarBonds n hn Ω) := by
  rw [stepStarBonds, starBondsOf, coe_sdiff, Set.image_sdiff (S.fineBond_injective n _), coe_image,
    Set.image_image]
  simp only [fineBond_centralBondAt]
  rfl

/-- **The bonds of `𝖻^*(𝒪)` are the bonds whose records lie in `Scales.starBonds`.** -/
theorem preimage_fineBond_starBonds_succ (n : ℕ) (hn : n + 1 ≤ S.k) (Ω : Finset (Site S.size)) :
    S.fineBond n (by omega) ⁻¹' S.starBonds (n + 1) hn Ω = ↑(S.stepStarBonds n hn Ω) := by
  rw [starBonds_succ, Set.preimage_image_eq _ (S.fineBond_injective n _)]

/-! ### The bonds of a step on the unit lattice -/

variable (S) in
/-- **A bond of `T^{(n)}` as a bond of the unit lattice of `T^{(n+1)}`**, along
`cellNum n = L · cellNum (n + 1)`: an equivalence. -/
def unitBond (n : ℕ) (hn : n + 1 ≤ S.k) :
    (Fin 4 × Site (S.cellNum n)) ≃ (Fin 4 × Site (S.L * S.cellNum (n + 1))) where
  toFun b := (b.1, b.2.cast (S.L_mul_cellNum_succ (by omega)).symm)
  invFun b := (b.1, b.2.cast (S.L_mul_cellNum_succ (by omega)))
  left_inv b := Prod.ext rfl (Site.cast_cast_symm _ _)
  right_inv b := Prod.ext rfl (Site.cast_symm_cast _ _)

@[simp]
theorem unitBond_apply {n : ℕ} {hn : n + 1 ≤ S.k} (b : Fin 4 × Site (S.cellNum n)) :
    S.unitBond n hn b = (b.1, b.2.cast (S.L_mul_cellNum_succ (by omega)).symm) :=
  rfl

/-- **The central bond of the unit lattice is the central bond `b_0(c)` of `T^{(n)}`.** -/
@[simp]
theorem unitBond_centralBondAt {n : ℕ} {hn : n + 1 ≤ S.k} (c : Fin 4 × Site (S.cellNum (n + 1))) :
    S.unitBond n hn (S.centralBondAt n hn c) = unitCentralBond S.L c :=
  Prod.ext rfl (Site.cast_symm_cast _ _)

variable (S) in
/-- **The bonds `𝖻^*(𝒪)` of a step** (Core, `def:step-setting`(ii)), with `𝒪 = Ω`, as bonds of
the unit lattice of `T^{(n+1)}`. -/
def unitStarBonds (n : ℕ) (hn : n + 1 ≤ S.k) (Ω : Finset (Site S.size)) :
    Finset (Fin 4 × Site (S.L * S.cellNum (n + 1))) :=
  (S.stepStarBonds n hn Ω).map (S.unitBond n hn).toEmbedding

variable (S) in
/-- **The bonds `𝖻^*(Λ) = 𝖻^*(𝒪) ∩ Λ^{(n)}_b`** (Core, `def:unit-form`(iii)), with `𝒪 = Ω`, as
bonds of the unit lattice of `T^{(n+1)}`. -/
def unitStarBondsIn (n : ℕ) (hn : n + 1 ≤ S.k) (Ω Λ : Finset (Site S.size)) :
    Finset (Fin 4 × Site (S.L * S.cellNum (n + 1))) :=
  (S.stepStarBonds n hn Ω ∩ S.bondsWithin n (by omega) Λ).map (S.unitBond n hn).toEmbedding

theorem mem_unitStarBonds {n : ℕ} {hn : n + 1 ≤ S.k} {Ω : Finset (Site S.size)}
    {b : Fin 4 × Site (S.cellNum n)} :
    S.unitBond n hn b ∈ S.unitStarBonds n hn Ω ↔ b ∈ S.stepStarBonds n hn Ω := by
  simp only [unitStarBonds, mem_map_equiv, Equiv.symm_apply_apply]

theorem mem_unitStarBondsIn {n : ℕ} {hn : n + 1 ≤ S.k} {Ω Λ : Finset (Site S.size)}
    {b : Fin 4 × Site (S.cellNum n)} :
    S.unitBond n hn b ∈ S.unitStarBondsIn n hn Ω Λ ↔
      b ∈ S.stepStarBonds n hn Ω ∧ b ∈ S.bondsWithin n (by omega) Λ := by
  simp only [unitStarBondsIn, mem_map_equiv, Equiv.symm_apply_apply, mem_inter]

theorem unitStarBondsIn_subset (n : ℕ) (hn : n + 1 ≤ S.k) (Ω Λ : Finset (Site S.size)) :
    S.unitStarBondsIn n hn Ω Λ ⊆ S.unitStarBonds n hn Ω :=
  map_subset_map.2 inter_subset_left

/-- **`𝖻^*(Λ) = 𝖻^*(𝒪)` for `Λ` the whole torus.** -/
@[simp]
theorem unitStarBondsIn_univ (n : ℕ) (hn : n + 1 ≤ S.k) (Ω : Finset (Site S.size)) :
    S.unitStarBondsIn n hn Ω univ = S.unitStarBonds n hn Ω := by
  rw [unitStarBondsIn, bondsWithin_univ, inter_univ, unitStarBonds]

variable (S) in
/-- **The outer bonds `𝖡^out = 𝖻^*(Ω_{n+1}) \ 𝖻^*(Λ_{n+1})`** (Core, `def:step-operation`,
`def:component-weight`), as bonds of the unit lattice of `T^{(n+1)}`; the inner bonds
`𝖡^in = 𝖻^*(Λ_{n+1})` are `Scales.unitStarBondsIn`. -/
def unitStarBondsOut (n : ℕ) (hn : n + 1 ≤ S.k) (Ω Λ : Finset (Site S.size)) :
    Finset (Fin 4 × Site (S.L * S.cellNum (n + 1))) :=
  S.unitStarBonds n hn Ω \ S.unitStarBondsIn n hn Ω Λ

theorem disjoint_unitStarBondsIn_unitStarBondsOut (n : ℕ) (hn : n + 1 ≤ S.k)
    (Ω Λ : Finset (Site S.size)) :
    Disjoint (S.unitStarBondsIn n hn Ω Λ) (S.unitStarBondsOut n hn Ω Λ) :=
  disjoint_sdiff

/-- **`𝖻^*(Ω_{n+1}) = 𝖡^in ⊔ 𝖡^out`.** -/
theorem unitStarBondsIn_union_unitStarBondsOut (n : ℕ) (hn : n + 1 ≤ S.k)
    (Ω Λ : Finset (Site S.size)) :
    S.unitStarBondsIn n hn Ω Λ ∪ S.unitStarBondsOut n hn Ω Λ = S.unitStarBonds n hn Ω :=
  union_sdiff_of_subset (S.unitStarBondsIn_subset n hn Ω Λ)

variable (S) in
/-- **The values of a gauge transformation of `T^{(0)}` at the sites of `T^{(n)}`**, as a function
on the unit lattice of `T^{(n+1)}`: the value at the fine point (the centre of the cell) of a
site. -/
def unitGauge {α : Type*} (n : ℕ) (hn : n + 1 ≤ S.k) (u : Site S.size → α) :
    Site (S.L * S.cellNum (n + 1)) → α :=
  fun x ↦ u ((S.cells n (by omega)).centre (x.cast (S.L_mul_cellNum_succ (by omega))))

@[simp]
theorem unitGauge_apply {α : Type*} {n : ℕ} {hn : n + 1 ≤ S.k} (u : Site S.size → α)
    (x : Site (S.cellNum n)) :
    S.unitGauge n hn u (x.cast (S.L_mul_cellNum_succ (by omega)).symm) =
      u ((S.cells n (by omega)).centre x) :=
  congrArg (fun z : Site (S.cellNum n) ↦ u ((S.cells n (by omega)).centre z))
    (Site.cast_symm_cast _ x)

end Scales

end WilsonLoop

end CoreLean
