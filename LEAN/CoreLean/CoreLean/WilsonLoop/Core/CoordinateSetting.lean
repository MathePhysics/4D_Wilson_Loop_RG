module

public import CoreLean.WilsonLoop.Core.UnitAverageFixedPoint
public import CoreLean.UnitLinearising
public import CoreLean.WilsonLoop.ForMathlib.MeasureTheory.PiSumSplit

/-!
# A setting of the coordinates and the linearising transformation on the unit lattice

A step of the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`, `sec:fluctuation-field`) writes the
field near a reference configuration `V^ref` as `e^{iB} V^ref` and removes the non-linear part
of the constraint on its averages by the transformation `B ↦ B' = B - h D̃(B)`, where `D̃(B)` is
the solution of `D̃(B) = C̃(B - h D̃(B))` (`eq:unit-linearising`).  This file formalises the
setting in which the Core forms these coordinates (`def:coordinate-setting`), and proves the
existence, uniqueness and locality of `D̃` and the properties of the linearising transformation
(`prop:unit-linearising`(ii), (iii)) from the estimates at one bond of
`Core/UnitAverageEstimates.lean` and `Core/UnitAverageFixedPoint.lean`
(`lem:unit-average-bond`).

## Main definitions

* `CoreLean.WilsonLoop.CoordinateSets L m`: the sets `𝖼'` (bonds of the block lattice) and `𝖻'`
  (bonds of the unit lattice, containing the central bonds) of `def:coordinate-setting`(i);
  `CoordinateSets.starBonds` is `𝖻'^* = 𝖻' \ {b_0(c) | c ∈ 𝖼'}` and
  `CoordinateSets.fixedBonds` the set `𝖿'` of `def:coordinate-setting`(ii).
* `CoreLean.WilsonLoop.CoordinateSets.bondEquiv`, `CoordinateSets.bondSplit`:
  `𝖻' = 𝖻'^* ⊔ b_0(𝖼')`, and the splitting of the functions on `𝖻'` into their values on `𝖻'^*`
  and at the central bonds.
* `CoreLean.WilsonLoop.IsCoordinateSetting G r S F V`: the sets `S`, the fixed field `F` and the
  configuration `V = V^ref` form a setting of the coordinates (`def:coordinate-setting`(ii),
  (iii)).
* `CoreLean.WilsonLoop.unitLinearising r L V cs B`: the linearising transformation
  `B' = B - h D̃(B)` of `prop:unit-linearising`(iii).

## Main statements

* `CoreLean.WilsonLoop.IsCoordinateSetting.mono`: a setting restricts to smaller sets.
* `CoreLean.WilsonLoop.unitH_apply_of_mem_bondsIn`: on the bonds of the two blocks of `c ∈ 𝖼'`,
  `h μ` is `δ_c (L q_c)⁻¹ μ(c)` (the central bond of `c` is the only central bond there);
  `unitC_sub_unitH_apply`: hence `C̃(B - h D)(c) = Φ_c(D(c))` (the decoupling of
  `eq:unit-linearising`, the proof of `prop:unit-linearising`(ii)).
* `CoreLean.WilsonLoop.unitD_apply_congr`: `D̃(B)(c)` depends on `B` on the bonds of `B^1(c)`
  only.
* `prop:unit-linearising`(i): `IsCoordinateSetting.norm_unitQ_apply_le`.
* `prop:unit-linearising`(ii): `IsCoordinateSetting.unitD_apply_eq_unitC` (`D̃(B)` solves
  `eq:unit-linearising`), `IsCoordinateSetting.differentiableOn_unitD_apply` (holomorphy),
  `IsCoordinateSetting.norm_unitD_apply_le` (the bounds `a_7` and `C_ul ‖B‖²_∞`),
  `IsCoordinateSetting.unitD_apply_eq_of_unitC` (uniqueness).
* `prop:unit-linearising`(iii): `IsCoordinateSetting.unitQ_unitLinearising_add_unitC` (the
  identity `L Q̃ B' + C̃(B') = L Q̃ B`), `IsCoordinateSetting.injOn_unitLinearising`,
  `IsCoordinateSetting.exists_unitLinearising_eq` (the image contains the ball of radius `a_7/2`),
  `IsCoordinateSetting.eq_unitLinearising_add_unitH_unitC` (the inverse `B = B' + h C̃(B')`).
* The bounds used by `thm:fluctuation-coordinates`: `IsCoordinateSetting.isUnit_unitQc`,
  `IsCoordinateSetting.norm_unitProj_le` (`‖C B‖_∞ ≤ (1 + 2 L³ C_ul) ‖B‖_∞`),
  `IsCoordinateSetting.norm_unitLinearising_sub_le`,
  `IsCoordinateSetting.norm_unitLinearising_sub_le_div_six`,
  `IsCoordinateSetting.norm_unitLinearising_le`.

## Implementation notes

* **Forms on all bonds.**  The Core's `B` is a function on `𝖻'` extended by zero to `𝖿'`, and
  `D̃(B)` a function on `𝖼'`.  Here `B` is any form of the unit lattice (a generalisation: its
  values off `𝖻'` are not required to vanish), `‖B‖_∞` its supremum norm over all bonds, and
  `D̃(B)` is `unitD`, defined at all bonds of the block lattice; the statements concern its
  values on `𝖼'`, and `h` reads only these (`unitH_congr`).
* **The fixed field** is a configuration `F` of the unit lattice whose values on `𝖿'` are the
  Core's fixed field; `V^ref` agrees with it there.
* **Lattice size.**  The decoupling uses that the central bond of `c' ≠ c` is not a bond of the
  two blocks of `c`, which needs a block lattice with at least three points per side
  (`not_blockPair_unitCentralBond`); the Core's lattices have at least `2L` points per side.
* The holomorphy of `D̃` in `B` (`prop:unit-linearising`(ii)) is
  `IsCoordinateSetting.differentiableOn_unitD_apply`; its holomorphy in `A` at fixed `u_c`, its
  part of the second order and its reality are the statements of `lem:unit-average-bond`(iii),
  (iv) at each bond (`differentiableOn_unitD_apply_gauge`, `iteratedFDeriv_two_unitD_apply`,
  `unitD_apply_mem_lie`).
* `prop:unit-linearising`(iv), the first part (a gauge field with small plaquettes has the
  property of `def:coordinate-setting`(iii) at a bond, with `u_c(z_c) = V(γ_c)`), and the case of
  a step are in `Core/StepCoordinateSetting.lean` (`exists_isNearTrivialWith_of_plaqBoundHS`,
  `DomainSeq.exists_isNearTrivialWith_stepBackground`).  The second part (the configurations
  `e^{iY} V` near such a field) is not stated here; upstream's is
  `CoreLean.RetainedUnit.unit_perturbed_bondHyp`.

## References

* Core, `def:unit-average`, `lem:unit-average-bond`, `def:coordinate-setting`,
  `prop:unit-linearising`.
* Upstream's abstract arithmetic: `CoreLean.UnitLinearising.surjective_bounds`.
-/

@[expose] public section

open Matrix

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

namespace WilsonLoop

/-! ### The sets of a setting -/

/-- **The sets of a setting of the coordinates** (Core, `def:coordinate-setting`(i)) on the unit
lattice of the block lattice with `m` sites per side: a finite set `𝖼'` of positive bonds of the
block lattice, and a finite set `𝖻'` of positive bonds of the unit lattice which contains the
central bond `b_0(c)` of every `c ∈ 𝖼'`. -/
@[ext]
structure CoordinateSets (L m : ℕ) where
  /-- The set `𝖼'` of positive bonds of the block lattice. -/
  coarse : Finset (Fin 4 × Site m)
  /-- The set `𝖻'` of positive bonds of the unit lattice. -/
  fine : Finset (Fin 4 × Site (L * m))
  /-- `𝖻'` contains the central bonds of the bonds of `𝖼'`. -/
  unitCentralBond_mem : ∀ c ∈ coarse, unitCentralBond L c ∈ fine

namespace CoordinateSets

variable {L m : ℕ} (S : CoordinateSets L m)

/-- **The bonds `𝖻'^* = 𝖻' \ {b_0(c) | c ∈ 𝖼'}`** (Core, after `def:coordinate-setting`). -/
def starBonds : Finset (Fin 4 × Site (L * m)) :=
  S.fine.filter fun b ↦ ∀ c ∈ S.coarse, unitCentralBond L c ≠ b

variable {S} in
theorem mem_starBonds {b : Fin 4 × Site (L * m)} :
    b ∈ S.starBonds ↔ b ∈ S.fine ∧ ∀ c ∈ S.coarse, unitCentralBond L c ≠ b :=
  Finset.mem_filter

theorem starBonds_subset : S.starBonds ⊆ S.fine := Finset.filter_subset _ _

variable [NeZero (L * m)]

/-- **The bonds `𝖿'` of the fixed field** (Core, `def:coordinate-setting`(ii)): the positive bonds
of the unit lattice which are not in `𝖻'` and have both ends in one of the sets `B^1(c)`,
`c ∈ 𝖼'`, of the two blocks of `c`. -/
def fixedBonds : Set (Fin 4 × Site (L * m)) :=
  {b | b ∉ S.fine ∧ ∃ c ∈ S.coarse, b ∈ Form1.bondsIn (blockPair L c.1 c.2)}

variable {S}

/-- A bond of the two blocks of `c ∈ 𝖼'` lies in `𝖻'` or in `𝖿'`. -/
theorem mem_fine_or_mem_fixedBonds {c : Fin 4 × Site m} (hc : c ∈ S.coarse)
    {b : Fin 4 × Site (L * m)} (hb : b ∈ Form1.bondsIn (blockPair L c.1 c.2)) :
    b ∈ S.fine ∨ b ∈ S.fixedBonds := by
  by_cases h : b ∈ S.fine
  · exact Or.inl h
  · exact Or.inr ⟨h, c, hc, hb⟩

end CoordinateSets

/-! ### The splitting `𝖻' = 𝖻'^* ⊔ b_0(𝖼')` -/

namespace CoordinateSets

variable {L m : ℕ} [NeZero m] (S : CoordinateSets L m) (hL : Odd L)

/-- **The bonds of `𝖻'` are those of `𝖻'^*` and the central bonds of `𝖼'`** (Core,
`def:coordinate-setting` and the remark after it): `b ↦ b` on `𝖻'^*` and `c ↦ b_0(c)` on `𝖼'` is a
bijection `𝖻'^* ⊕ 𝖼' ≃ 𝖻'`, the central bonds of different bonds being different
(`unitCentralBond_injective`). -/
def bondEquiv : S.starBonds ⊕ S.coarse ≃ S.fine :=
  Equiv.ofBijective (Sum.elim (fun b ↦ ⟨b.1, S.starBonds_subset b.2⟩)
      fun c ↦ ⟨unitCentralBond L c.1, S.unitCentralBond_mem c.1 c.2⟩) <| by
    refine ⟨Function.Injective.sumElim (fun b b' h ↦ Subtype.ext (Subtype.mk.inj h))
      (fun c c' h ↦ Subtype.ext (unitCentralBond_injective hL (congrArg Subtype.val h)))
      fun b c h ↦ (mem_starBonds.1 b.2).2 c.1 c.2 (congrArg Subtype.val h).symm, fun b ↦ ?_⟩
    by_cases hb : b.1 ∈ S.starBonds
    · exact ⟨.inl ⟨b.1, hb⟩, rfl⟩
    · obtain ⟨c, hc, hcb⟩ : ∃ c ∈ S.coarse, unitCentralBond L c = b.1 := by
        by_contra! h
        exact hb (mem_starBonds.2 ⟨b.2, h⟩)
      exact ⟨.inr ⟨c, hc⟩, Subtype.ext hcb⟩

@[simp]
theorem bondEquiv_inl (b : S.starBonds) : (S.bondEquiv hL (.inl b)).1 = b.1 := rfl

@[simp]
theorem bondEquiv_inr (c : S.coarse) : (S.bondEquiv hL (.inr c)).1 = unitCentralBond L c.1 :=
  rfl

variable (R E : Type*) [Semiring R] [AddCommMonoid E] [Module R E] [TopologicalSpace E]

/-- **The splitting of the functions on `𝖻'`** into their restriction to `𝖻'^*` and their values
at the central bonds of `𝖼'`: the continuous linear equivalence of the functions defined by
`bondEquiv` (`ContinuousLinearEquiv.piSumSplit`). -/
def bondSplit : (S.fine → E) ≃L[R] (S.starBonds → E) × (S.coarse → E) :=
  ContinuousLinearEquiv.piSumSplit (S.bondEquiv hL) R E

variable {R E}

@[simp]
theorem bondSplit_apply_fst (B : S.fine → E) (b : S.starBonds) :
    (S.bondSplit hL R E B).1 b = B ⟨b.1, S.starBonds_subset b.2⟩ :=
  rfl

@[simp]
theorem bondSplit_apply_snd (B : S.fine → E) (c : S.coarse) :
    (S.bondSplit hL R E B).2 c = B ⟨unitCentralBond L c.1, S.unitCentralBond_mem c.1 c.2⟩ :=
  rfl

/-- The functions on `𝖻'` from a function on `𝖻'^*` and values at the central bonds, at a bond
`bondEquiv s`. -/
theorem bondSplit_symm_apply_bondEquiv (p : (S.starBonds → E) × (S.coarse → E))
    (s : S.starBonds ⊕ S.coarse) :
    (S.bondSplit hL R E).symm p (S.bondEquiv hL s) = Sum.elim p.1 p.2 s := by
  rcases s with b | c
  exacts [Equiv.piSumSplit_symm_apply_inl p b, Equiv.piSumSplit_symm_apply_inr p c]

/-- The function on `𝖻'` which vanishes on `𝖻'^*` and has the values `ν(c)` at the central bonds
is the extension by zero of `ν` along `bondEquiv`. -/
@[simp]
theorem bondSplit_symm_zero (ν : S.coarse → E) :
    (S.bondSplit hL R E).symm (0, ν) = ContinuousLinearMap.piInr (S.bondEquiv hL) R E ν :=
  ContinuousLinearEquiv.piSumSplit_symm_zero _ R E ν

end CoordinateSets

/-! ### A setting of the coordinates -/

variable {m : ℕ} {r : ℝ} {L : ℕ} [NeZero (L * m)]

/-- **A setting of the coordinates** (Core, `def:coordinate-setting`(ii), (iii)): the sets `S`, the
fixed field `F` (its values on the bonds `𝖿'`, which lie in `G`) and the configuration `V = V^ref`,
which equals the fixed field on `𝖿'` and is, at every `c ∈ 𝖼'`, after a gauge transformation `u_c`
with values in `G` and `u_c(c_-) = 1`, the small field `e^{iA}` with `‖A‖_c ≤ r_0²/(32 L³)` on the
bonds of the two blocks of `c` (`IsNearTrivialWith`). -/
structure IsCoordinateSetting (G : GaugeGroup N) (r : ℝ) (S : CoordinateSets L m)
    (F V : Config N (L * m)) : Prop where
  /-- The fixed field is a gauge field on `𝖿'`. -/
  fixed_mem : ∀ b ∈ S.fixedBonds, F b.1 b.2 ∈ G.carrier
  /-- `V^ref` equals the fixed field on `𝖿'`. -/
  eq_fixed : ∀ b ∈ S.fixedBonds, V b.1 b.2 = F b.1 b.2
  /-- The hypothesis of `lem:unit-average-bond` at every `c ∈ 𝖼'`. -/
  near : ∀ c ∈ S.coarse, ∃ (u : Site (L * m) → (Matrix (Fin N) (Fin N) ℂ)ˣ) (A : Form1 N (L * m)),
    IsNearTrivialWith L G V c (unitNearRadius r L) u A

/-- **A setting of the coordinates restricts to smaller sets** (Core, `def:coordinate-setting`): if
`𝖼'` is a subset and the bonds `𝖿'` of the fixed field are among those of the larger sets, the same
reference field forms a setting with every fixed field which is the same on `𝖿'`. -/
theorem IsCoordinateSetting.mono {G : GaugeGroup N} {S S' : CoordinateSets L m}
    {F F' V : Config N (L * m)} (h : IsCoordinateSetting G r S F V)
    (hc : S'.coarse ⊆ S.coarse) (hf : S'.fixedBonds ⊆ S.fixedBonds)
    (hF : ∀ b ∈ S'.fixedBonds, F b.1 b.2 = F' b.1 b.2) : IsCoordinateSetting G r S' F' V where
  fixed_mem b hb := hF b hb ▸ h.fixed_mem b (hf hb)
  eq_fixed b hb := (h.eq_fixed b (hf hb)).trans (hF b hb)
  near c hc' := h.near c (hc hc')

/-! ### The decoupling of `eq:unit-linearising` -/

section Decoupling

variable [NeZero m] {V : Config N (L * m)}

/-- **On the bonds of the two blocks of `c ∈ 𝖼'`, `h μ = δ_c (L q_c)⁻¹ μ(c)`**: the central bond of
`c` is the only central bond of a bond of `𝖼'` with both ends in `B^1(c)`
(`not_blockPair_unitCentralBond`; the proof of `prop:unit-linearising`(ii)). -/
theorem unitH_apply_of_mem_bondsIn (hL : Odd L) (hm : 3 ≤ m) {cs : Finset (Fin 4 × Site m)}
    {c : Fin 4 × Site m} (hc : c ∈ cs) (μ : Form1 N m) {b : Fin 4 × Site (L * m)}
    (hb : b ∈ Form1.bondsIn (blockPair L c.1 c.2)) :
    unitH r L V cs μ b.1 b.2 = Form1.single (unitCentralBond L c)
      (Ring.inverse ((L : ℂ) • unitQc r L V c) (μ c.1 c.2)) b.1 b.2 := by
  rw [unitH_apply, Finset.sum_apply, Finset.sum_apply, Finset.sum_eq_single c _ (absurd hc)]
  intro c' _ hne
  refine Form1.single_apply_of_ne _ fun he ↦ not_blockPair_unitCentralBond hL hm hne ?_
  rw [← fst_unitCentralBond (L := L) c', ← he]
  exact hb

/-- **The decoupling of `eq:unit-linearising`** (Core, the proof of `prop:unit-linearising`(ii)):
at a bond `c ∈ 𝖼'`, `C̃(B - h D)(c) = Φ_c(D(c))`, the map of `lem:unit-average-bond`(iii)
(`unitFixedMap`), since `C̃(·)(c)` reads the bonds of `B^1(c)` only and `h D` is
`δ_c (L q_c)⁻¹ D(c)` there. -/
theorem unitC_sub_unitH_apply (hL : Odd L) (hm : 3 ≤ m) {cs : Finset (Fin 4 × Site m)}
    {c : Fin 4 × Site m} (hc : c ∈ cs) (B : Form1 N (L * m)) (D : Form1 N m) :
    unitC r L V (B - unitH r L V cs D) c.1 c.2 = unitFixedMap r L V c B (D c.1 c.2) :=
  unitC_apply_congr hL (by omega) fun σ w hw hw' ↦ by
    rw [Pi.sub_apply, Pi.sub_apply, Pi.sub_apply, Pi.sub_apply,
      unitH_apply_of_mem_bondsIn (b := (σ, w)) hL hm hc D ⟨hw, hw'⟩]

omit [NeZero m] in
/-- **Locality of `D̃`** (Core, `prop:unit-linearising`(ii)): `D̃(B)(c)` depends on `B` on the
bonds of the two blocks `B^1(c)` only. -/
theorem unitD_apply_congr (hL : Odd L) (hm : 2 ≤ m) {B B' : Form1 N (L * m)}
    {c : Fin 4 × Site m}
    (h : ∀ σ w, blockPair L c.1 c.2 w → blockPair L c.1 c.2 (w + unit _ σ) → B σ w = B' σ w) :
    unitD r L V B c.1 c.2 = unitD r L V B' c.1 c.2 := by
  have e : unitFixedMap r L V c B = unitFixedMap r L V c B' := by
    funext z
    rw [unitFixedMap_eq_restrictOn hL hm, unitFixedMap_eq_restrictOn hL hm,
      Form1.restrictOn_eq_restrictOn_iff.2 fun b hb ↦ h b.1 b.2 hb.1 hb.2]
  by_cases hu : ∃! z : Mat, ‖z‖ ≤ unitFixedRadius r L ∧ z = unitFixedMap r L V c B z
  · have hs := unitD_apply_spec hu
    exact (unitD_apply_eq (e ▸ hu) hs.1 (hs.2.trans (congrFun e _))).symm
  · have hu' : ¬ ∃! z : Mat, ‖z‖ ≤ unitFixedRadius r L ∧ z = unitFixedMap r L V c B' z := e ▸ hu
    obtain ⟨μ, y⟩ := c
    simp only [unitD, hu, hu', ↓reduceDIte]

end Decoupling

/-! ### `prop:unit-linearising` -/

variable (r L) in
/-- **The linearising transformation** (Core, `prop:unit-linearising`(iii)): `B' = B - h D̃(B)`,
with the solution `D̃(B)` of `eq:unit-linearising` (`unitD`) and the map `h` of `cs`. -/
def unitLinearising (V : Config N (L * m)) (cs : Finset (Fin 4 × Site m)) (B : Form1 N (L * m)) :
    Form1 N (L * m) :=
  B - unitH r L V cs (unitD r L V B)

theorem unitLinearising_apply (V : Config N (L * m)) (cs : Finset (Fin 4 × Site m))
    (B : Form1 N (L * m)) : unitLinearising r L V cs B = B - unitH r L V cs (unitD r L V B) :=
  rfl

section Linearising

variable [NeZero m] {G : GaugeGroup N} {S : CoordinateSets L m} {F V : Config N (L * m)}

namespace IsCoordinateSetting

variable (hV : IsCoordinateSetting G r S F V) (hr : G.IsLogRadius r) (hL : Odd L)
include hV hr hL

omit [NeZero m] in
/-- **`prop:unit-linearising`(i), the bound of `Q̃`**: `‖L (Q̃ B)(c)‖ ≤ C_ul ‖B‖_∞` at every
`c ∈ 𝖼'`, from `‖L (Q̃ B)(c)‖ ≤ ‖B‖_c / r_0` and `1/r_0 ≤ 16/r_0²`.  The form of `q_c`, its
invertibility and the bound of its inverse are `exists_unitQc_eq`, `isUnit_unitQc` and
`norm_inverse_unitQc_le` at the gauge `u_c` of the setting. -/
theorem norm_unitQ_apply_le (hm : 2 ≤ m) {c : Fin 4 × Site m} (hc : c ∈ S.coarse)
    (B : Form1 N (L * m)) :
    ‖(L : ℂ) • unitQ r L V B c.1 c.2‖ ≤ unitConst r L * ‖B‖ := by
  obtain ⟨u, A, h⟩ := hV.near c hc
  have h0 := unitRadius_pos hr.pos hL.pos
  have h1 := unitRadius_le_one (r := r) hL.pos
  refine (WilsonLoop.norm_unitQ_apply_le hr hL hm h B).trans ?_
  have hb := blockNorm_le_norm c B
  have e : unitConst r L * ‖B‖ = ‖B‖ / unitRadius r L * (16 / unitRadius r L) := by
    rw [unitConst]
    field_simp
  rw [e]
  have h16 : 1 ≤ 16 / unitRadius r L := by rw [le_div_iff₀ h0]; linarith
  calc blockNorm L c B / unitRadius r L ≤ ‖B‖ / unitRadius r L := by gcongr
    _ ≤ _ := le_mul_of_one_le_right (by positivity) h16

/-- **`prop:unit-linearising`(ii), the equation**: for `‖B‖_∞ ≤ a_7`, `D̃(B)` solves
`D̃(B) = C̃(B - h D̃(B))` (`eq:unit-linearising`) at every `c ∈ 𝖼'`. -/
theorem unitD_apply_eq_unitC (hm : 3 ≤ m) {B : Form1 N (L * m)} (hB : ‖B‖ ≤ unitFixedRadius r L)
    {c : Fin 4 × Site m} (hc : c ∈ S.coarse) :
    unitD r L V B c.1 c.2 = unitC r L V (B - unitH r L V S.coarse (unitD r L V B)) c.1 c.2 := by
  obtain ⟨u, A, h⟩ := hV.near c hc
  rw [unitC_sub_unitH_apply hL hm hc]
  exact (unitD_apply_spec_of_le hr hL (by omega) h ((blockNorm_le_norm c B).trans hB)).2

omit [NeZero m] in
/-- **`prop:unit-linearising`(ii), the bound `a_7`**: `‖D̃(B)(c)‖ ≤ a_7` for `‖B‖_∞ ≤ a_7`. -/
theorem norm_unitD_apply_le_unitFixedRadius (hm : 2 ≤ m) {B : Form1 N (L * m)}
    (hB : ‖B‖ ≤ unitFixedRadius r L) {c : Fin 4 × Site m} (hc : c ∈ S.coarse) :
    ‖unitD r L V B c.1 c.2‖ ≤ unitFixedRadius r L := by
  obtain ⟨u, A, h⟩ := hV.near c hc
  exact (unitD_apply_spec_of_le hr hL hm h ((blockNorm_le_norm c B).trans hB)).1

omit [NeZero m] in
/-- **`prop:unit-linearising`(ii), the quadratic bound**: `‖D̃(B)(c)‖ ≤ C_ul ‖B‖²_∞` for
`‖B‖_∞ ≤ a_7`. -/
theorem norm_unitD_apply_le (hm : 2 ≤ m) {B : Form1 N (L * m)} (hB : ‖B‖ ≤ unitFixedRadius r L)
    {c : Fin 4 × Site m} (hc : c ∈ S.coarse) :
    ‖unitD r L V B c.1 c.2‖ ≤ unitConst r L * ‖B‖ ^ 2 := by
  obtain ⟨u, A, h⟩ := hV.near c hc
  refine (WilsonLoop.norm_unitD_apply_le hr hL hm h ((blockNorm_le_norm c B).trans hB)).trans ?_
  have h0 := unitRadius_pos hr.pos hL.pos
  gcongr
  · exact (div_pos (by norm_num) (pow_pos h0 2)).le
  · exact blockNorm_nonneg c B
  · exact blockNorm_le_norm c B

/-- **`prop:unit-linearising`(ii), uniqueness**: for `‖B‖_∞ ≤ a_7`, a form `D` of the block
lattice with `‖D(c)‖ ≤ a_7` and `D(c) = C̃(B - h D)(c)` at every `c ∈ 𝖼'` is `D̃(B)` on `𝖼'`. -/
theorem unitD_apply_eq_of_unitC (hm : 3 ≤ m) {B : Form1 N (L * m)}
    (hB : ‖B‖ ≤ unitFixedRadius r L) {D : Form1 N m}
    (hD : ∀ c ∈ S.coarse, ‖D c.1 c.2‖ ≤ unitFixedRadius r L ∧
      D c.1 c.2 = unitC r L V (B - unitH r L V S.coarse D) c.1 c.2)
    {c : Fin 4 × Site m} (hc : c ∈ S.coarse) : D c.1 c.2 = unitD r L V B c.1 c.2 := by
  obtain ⟨u, A, h⟩ := hV.near c hc
  obtain ⟨h1, h2⟩ := hD c hc
  rw [unitC_sub_unitH_apply hL hm hc] at h2
  exact (unitD_apply_eq_of_le hr hL (by omega) h ((blockNorm_le_norm c B).trans hB) h1 h2).symm

omit [NeZero m] in
/-- **`prop:unit-linearising`(ii), holomorphy in `B`**: at every `c ∈ 𝖼'`, `D̃(B)(c)` is a
holomorphic function of `B` on the ball `‖B‖_∞ < a_7`, by `lem:unit-average-bond`(iii) at the
gauge `u_c` of the setting (`differentiableOn_unitD_apply`).  The holomorphy in the form `A` of
`def:coordinate-setting`(iii) at a fixed `u_c` is `differentiableOn_unitD_apply_gauge`, a statement
at one bond. -/
theorem differentiableOn_unitD_apply (hm : 2 ≤ m) {c : Fin 4 × Site m} (hc : c ∈ S.coarse) :
    DifferentiableOn ℂ (fun B ↦ unitD r L V B c.1 c.2)
      (Metric.ball 0 (unitFixedRadius r L)) := by
  obtain ⟨u, A, h⟩ := hV.near c hc
  exact (WilsonLoop.differentiableOn_unitD_apply hr hL hm h).mono fun B hB ↦
    (blockNorm_le_norm c B).trans_lt (mem_ball_zero_iff.1 hB)

/-- **The norm of `h μ`**: `‖h μ‖_∞ ≤ 2 L³ a` if `‖μ(c)‖ ≤ a` for `c ∈ 𝖼'`, by
`‖(L q_c)⁻¹‖ ≤ 2 L³` (the proof of `prop:unit-linearising`(iii)). -/
theorem norm_unitH_le (hm : 2 ≤ m) {μ : Form1 N m} {a : ℝ} (ha : 0 ≤ a)
    (hμ : ∀ c ∈ S.coarse, ‖μ c.1 c.2‖ ≤ a) : ‖unitH r L V S.coarse μ‖ ≤ 2 * L ^ 3 * a := by
  refine pi_norm_le_iff_of_nonneg (by positivity) |>.2 fun σ ↦
    pi_norm_le_iff_of_nonneg (by positivity) |>.2 fun w ↦ ?_
  by_cases hb : ∃ c ∈ S.coarse, unitCentralBond L c = (σ, w)
  · obtain ⟨c, hc, he⟩ := hb
    obtain ⟨u, A, h⟩ := hV.near c hc
    have e : unitH r L V S.coarse μ σ w =
        Ring.inverse ((L : ℂ) • unitQc r L V c) (μ c.1 c.2) := by
      rw [← unitH_apply_unitCentralBond hL hc μ, he]
    rw [e]
    refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
    exact mul_le_mul (norm_inverse_unitQc_le hr hL hm h unitNearRadius_le_two_mul) (hμ c hc)
      (norm_nonneg _)
      (by positivity)
  · simp only [not_exists, not_and] at hb
    rw [unitH_apply_of_forall_ne hb, norm_zero]
    positivity

omit [NeZero m] in
/-- **`prop:unit-linearising`(i), invertibility**: `L q_c` is invertible at every `c ∈ 𝖼'`
(`isUnit_unitQc` at the gauge `u_c` of the setting). -/
theorem isUnit_unitQc (hm : 2 ≤ m) {c : Fin 4 × Site m} (hc : c ∈ S.coarse) :
    IsUnit ((L : ℂ) • unitQc r L V c) := by
  obtain ⟨u, A, h⟩ := hV.near c hc
  exact WilsonLoop.isUnit_unitQc hr hL hm h unitNearRadius_le_two_mul

/-- **`prop:unit-linearising`(iii), the identity** `L Q̃ B' + C̃(B') = L Q̃ B` at every `c ∈ 𝖼'`,
for `‖B‖_∞ ≤ a_7` and `B' = B - h D̃(B)`: from `L Q̃ h = I` and `eq:unit-linearising`. -/
theorem unitQ_unitLinearising_add_unitC (hm : 3 ≤ m) {B : Form1 N (L * m)}
    (hB : ‖B‖ ≤ unitFixedRadius r L) {c : Fin 4 × Site m} (hc : c ∈ S.coarse) :
    (L : ℂ) • unitQ r L V (unitLinearising r L V S.coarse B) c.1 c.2 +
        unitC r L V (unitLinearising r L V S.coarse B) c.1 c.2 =
      (L : ℂ) • unitQ r L V B c.1 c.2 := by
  have h1 := unitQ_unitH hL hm hc (hV.isUnit_unitQc hr hL (by omega) hc) (unitD r L V B)
  rw [unitLinearising, ← unitD_apply_eq_unitC hV hr hL hm hB hc, map_sub, Pi.sub_apply,
    Pi.sub_apply, smul_sub, h1, sub_add_cancel]

/-- **The inverse of the linearising transformation** (Core, the proof of
`prop:unit-linearising`(iii)): if `‖B‖_∞ ≤ a_7`, then `B = B' + h C̃(B')` with `B' = B - h D̃(B)`,
since `D̃(B) = C̃(B')` on `𝖼'` (`eq:unit-linearising`). -/
theorem eq_unitLinearising_add_unitH_unitC (hm : 3 ≤ m) {B : Form1 N (L * m)}
    (hB : ‖B‖ ≤ unitFixedRadius r L) :
    B = unitLinearising r L V S.coarse B +
      unitH r L V S.coarse (unitC r L V (unitLinearising r L V S.coarse B)) := by
  have e : unitH r L V S.coarse (unitD r L V B) =
      unitH r L V S.coarse (unitC r L V (unitLinearising r L V S.coarse B)) :=
    unitH_congr fun c hc ↦ hV.unitD_apply_eq_unitC hr hL hm hB hc
  rw [← e, unitLinearising, sub_add_cancel]

/-- **`prop:unit-linearising`(iii), injectivity**: the linearising transformation is injective on
the ball `‖B‖_∞ ≤ a_7`, since `B` is recovered from `B'` (`eq_unitLinearising_add_unitH_unitC`). -/
theorem injOn_unitLinearising (hm : 3 ≤ m) :
    Set.InjOn (unitLinearising r L V S.coarse) (Metric.closedBall 0 (unitFixedRadius r L)) := by
  intro B₁ h₁ B₂ h₂ he
  rw [mem_closedBall_zero_iff] at h₁ h₂
  rw [hV.eq_unitLinearising_add_unitH_unitC hr hL hm h₁,
    hV.eq_unitLinearising_add_unitH_unitC hr hL hm h₂, he]

/-- **`prop:unit-linearising`(iii), the image**: every `B'` with `‖B'‖_∞ ≤ a_7/2` is the image of
`B = B' + h C̃(B')`, with `‖B‖_∞ ≤ a_7`. -/
theorem exists_unitLinearising_eq (hm : 3 ≤ m) {B' : Form1 N (L * m)}
    (hB' : ‖B'‖ ≤ unitFixedRadius r L / 2) :
    ∃ B, ‖B‖ ≤ unitFixedRadius r L ∧ unitLinearising r L V S.coarse B = B' := by
  have h0 := unitRadius_pos hr.pos hL.pos
  have ha7 := unitFixedRadius_le_unitRadius_div_two hr.pos hL.pos
  set a := unitFixedRadius r L
  set c₀ := 4 * (a / 2) ^ 2 / unitRadius r L ^ 2
  have hB'0 : ‖B'‖ ≤ unitRadius r L / 4 := hB'.trans (by linarith)
  have hC : ∀ c ∈ S.coarse, ‖unitC r L V B' c.1 c.2‖ ≤ c₀ := fun c hc ↦ by
    obtain ⟨u, A, h⟩ := hV.near c hc
    refine (norm_unitC_apply_le_of_norm_le hr hL (by omega) h hB'0).trans ?_
    change _ ≤ 4 * (a / 2) ^ 2 / unitRadius r L ^ 2
    gcongr
  set B := B' + unitH r L V S.coarse (unitC r L V B')
  have hBn : ‖B‖ ≤ a / 2 + 2 * L ^ 3 * c₀ :=
    (norm_add_le _ _).trans (add_le_add hB' (hV.norm_unitH_le hr hL (by omega) (by positivity) hC))
  obtain ⟨hc₀, hB⟩ := UnitLinearising.surjective_bounds (Nat.one_le_cast.2 hL.pos) h0
    (unitRadius_le_one hL.pos) hBn le_rfl
  have hsub : B - unitH r L V S.coarse (unitC r L V B') = B' := add_sub_cancel_right _ _
  have hDB : unitH r L V S.coarse (unitD r L V B) = unitH r L V S.coarse (unitC r L V B') :=
    unitH_congr fun c hc ↦ (hV.unitD_apply_eq_of_unitC hr hL hm hB
      (fun c hc ↦ ⟨(hC c hc).trans hc₀, by rw [hsub]⟩) hc).symm
  exact ⟨B, hB, by rw [unitLinearising, hDB, hsub]⟩

/-- **The bound of `C`** (Core, the proof of `thm:fluctuation-coordinates`):
`‖C B‖_∞ ≤ (1 + 2 L³ C_ul) ‖B‖_∞`, by the two bounds `‖L (Q̃ B)(c)‖ ≤ C_ul ‖B‖_∞` and
`‖(L q_c)⁻¹‖ ≤ 2 L³` of `prop:unit-linearising`(i). -/
theorem norm_unitProj_le (hm : 2 ≤ m) (B : Form1 N (L * m)) :
    ‖unitProj r L V S.coarse B‖ ≤ (1 + 2 * L ^ 3 * unitConst r L) * ‖B‖ := by
  have hC := (unitConst_pos hr.pos hL.pos).le
  have h₁ := hV.norm_unitH_le hr hL hm (μ := (L : ℂ) • unitQ r L V B) (by positivity)
    fun c hc ↦ hV.norm_unitQ_apply_le hr hL hm hc B
  calc ‖unitProj r L V S.coarse B‖
      = ‖B - unitH r L V S.coarse ((L : ℂ) • unitQ r L V B)‖ := by rw [unitProj_apply]
    _ ≤ ‖B‖ + 2 * L ^ 3 * (unitConst r L * ‖B‖) := (norm_sub_le _ _).trans (by gcongr)
    _ = (1 + 2 * L ^ 3 * unitConst r L) * ‖B‖ := by ring

/-- **The linearising transformation moves `B` to the second order**: `B' - B = -h D̃(B)` has
`‖B' - B‖_∞ ≤ 2 L³ C_ul ‖B‖²_∞` for `‖B‖_∞ ≤ a_7` (`prop:unit-linearising`(i), (ii)). -/
theorem norm_unitLinearising_sub_le (hm : 2 ≤ m) {B : Form1 N (L * m)}
    (hB : ‖B‖ ≤ unitFixedRadius r L) :
    ‖unitLinearising r L V S.coarse B - B‖ ≤ 2 * L ^ 3 * (unitConst r L * ‖B‖ ^ 2) := by
  have hC := (unitConst_pos hr.pos hL.pos).le
  rw [unitLinearising, sub_sub_cancel_left, norm_neg]
  exact hV.norm_unitH_le hr hL hm (by positivity) fun c hc ↦ hV.norm_unitD_apply_le hr hL hm hB hc

/-- **The linearising transformation moves `B` by at most `‖B‖_∞/6`** for `‖B‖_∞ ≤ a_7`:
`‖B' - B‖_∞ ≤ 2 L³ C_ul ‖B‖²_∞` and `12 L³ C_ul a_7 ≤ 1` (the proofs of
`thm:fluctuation-coordinates` and of its part (ii)). -/
theorem norm_unitLinearising_sub_le_div_six (hm : 2 ≤ m) {B : Form1 N (L * m)}
    (hB : ‖B‖ ≤ unitFixedRadius r L) : ‖unitLinearising r L V S.coarse B - B‖ ≤ ‖B‖ / 6 := by
  have hC := (unitConst_pos hr.pos hL.pos).le
  have h12 := twelve_mul_unitConst_mul_unitFixedRadius hr.pos hL.pos
  have hL3 : ((L : ℝ) ^ 3)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (Nat.one_le_cast.2 hL.pos))
  have hB0 := norm_nonneg B
  refine (hV.norm_unitLinearising_sub_le hr hL hm hB).trans ?_
  have : 2 * (L : ℝ) ^ 3 * unitConst r L * ‖B‖ ≤ 1 / 6 := by
    have : 2 * (L : ℝ) ^ 3 * unitConst r L * ‖B‖ ≤
        2 * (L : ℝ) ^ 3 * unitConst r L * unitFixedRadius r L := by gcongr
    nlinarith
  nlinarith

/-- **The bound of the linearising transformation**: `‖B'‖_∞ ≤ a_7` for `‖B‖_∞ ≤ a_7/2`
(`norm_unitLinearising_sub_le_div_six`; the proof of `thm:fluctuation-coordinates`). -/
theorem norm_unitLinearising_le (hm : 2 ≤ m) {B : Form1 N (L * m)}
    (hB : ‖B‖ ≤ unitFixedRadius r L / 2) :
    ‖unitLinearising r L V S.coarse B‖ ≤ unitFixedRadius r L := by
  have ha := unitFixedRadius_pos hr.pos hL.pos
  have h₁ := hV.norm_unitLinearising_sub_le_div_six hr hL hm (hB.trans (by linarith))
  calc ‖unitLinearising r L V S.coarse B‖ ≤ ‖B‖ + ‖unitLinearising r L V S.coarse B - B‖ := by
        simpa using norm_add_le B (unitLinearising r L V S.coarse B - B)
    _ ≤ unitFixedRadius r L := by linarith

end IsCoordinateSetting

end Linearising

end WilsonLoop

end CoreLean
