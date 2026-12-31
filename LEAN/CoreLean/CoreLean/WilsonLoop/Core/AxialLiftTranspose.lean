module

public import CoreLean.ConcretePairing
public import CoreLean.CubicCauchy
public import CoreLean.HessianBound
public import CoreLean.UnitFormBound
public import CoreLean.WilsonLoop.Core.AxialLift
public import CoreLean.WilsonLoop.Core.CovariantLinearMaps

/-!
# The transposes of the axial lift and of its commutator

Let `X` be a gauge field of the lattice with `L n` sites per side and `W` a configuration of the
block lattice.  The axial lift `𝓛` of `Core/AxialLift.lean` satisfies `D_X 𝓛 = 𝓛₂ D_W + 𝒫`, with a
commutator `𝒫` of the size of the curvature.  The first variation of the action of the fine lattice
along `𝓛Y` is the pairing of `D_X 𝓛 Y` with the curvature `F(X)`, so it is read on the block lattice
through the transposes `𝓛₂ᵀ` and `𝒫ᵀ` with respect to the pairings of the two lattices (Supplement,
`Continuum Limit Manuscripts/BALABAN_SUPPLEMENT.tex`, `lem:artefact-variation`).

## Main definitions

* `CoreLean.WilsonLoop.IsCornerPlaquette`: the corner plaquettes.
* `CoreLean.WilsonLoop.axialLift₂Transpose`: `𝓛₂ᵀ`, by the formula of `eq:artefact-parts`.
* `CoreLean.WilsonLoop.axialLiftCommutator`: `𝒫 = D_X 𝓛 - 𝓛₂ D_W`, a linear map.
* `CoreLean.WilsonLoop.axialLiftCommutatorTranspose`: `𝒫ᵀ`.

## Main statements

* `CoreLean.WilsonLoop.card_filter_blockSite_exits`: a block of side `L` has `L^{4 - |S|}` sites
  whose bonds in the directions of `S` all leave the block; so a plaquette of the block lattice has
  `L²` corner plaquettes, and a bond is crossed by `L³` bonds.
* `CoreLean.WilsonLoop.card_filter_isCrossedBy_le`: a bond of the block lattice is crossed by the
  boundaries of at most `6 L³` positive plaquettes.
* `CoreLean.WilsonLoop.pair2_axialLift₂`, `CoreLean.WilsonLoop.pair1_axialLiftCommutatorTranspose`:
  the two transposes.
* `CoreLean.WilsonLoop.norm_axialLift₂Transpose_sub_le`: `𝓛₂ᵀF` is a mean of the values of `F`.
* `CoreLean.WilsonLoop.norm_axialLiftCommutatorTranspose_le`: a bound of `𝒫` at the plaquettes which
  cross a bond `c` bounds `(𝒫ᵀF)(c)`.

## References

* Supplement, `lem:average-lift`, `lem:artefact-variation`, `eq:artefact-parts`; Core, `eq:pairing`.
-/

@[expose] public section

open Finset Matrix

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

variable {N n : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

open ConcretePairing RegularAverages RelativeAverage

/-! ### The sites of a block at its faces -/

section Count

variable [NeZero n] {L : ℕ} [NeZero (L * n)]

omit [NeZero n] [NeZero (L * n)] in
/-- Whether a bond leaves its block is read off the coordinate of its direction. -/
theorem blockSite_add_unit_eq_iff {μ : Fin 4} {x : Site (L * n)} :
    blockSite L n (x + unit _ μ) = blockSite L n x ↔
      blockIdx L n (x μ + 1) = blockIdx L n (x μ) := by
  refine ⟨fun h ↦ by simpa [blockSite, unit] using congrFun h μ, fun h ↦ funext fun σ ↦ ?_⟩
  by_cases hσ : σ = μ
  · subst hσ; simpa [blockSite, unit] using h
  · simp [blockSite, unit, Pi.single_eq_of_ne hσ]

/-- An arc has one last point, for at least two arcs. -/
theorem card_filter_blockIdx_eq_and_ne (hL : Odd L) (hn : 2 ≤ n) (u : ZMod n) :
    (univ.filter fun v : ZMod (L * n) ↦
      blockIdx L n v = u ∧ blockIdx L n (v + 1) ≠ u).card = 1 := by
  obtain ⟨h, hh⟩ := hL
  have hL' : Odd L := ⟨h, hh⟩
  have hL2 : (L - 1) / 2 = h := by omega
  have : Fact (1 < n) := ⟨hn⟩
  -- the last point is `L u + h`
  refine card_eq_one.2 ⟨blockCtr L u + ((h : ℤ) : ZMod (L * n)),
    eq_singleton_iff_unique_mem.2 ⟨?_, fun v hv ↦ ?_⟩⟩
  · refine mem_filter.2 ⟨mem_univ _, blockIdx_blockCtr_add_intCast rfl hL' u (by omega), ?_⟩
    have e : (blockCtr L u + ((h : ℤ) : ZMod (L * n)) + 1 : ZMod (L * n)) =
        blockCtr L (u + 1) + ((-h : ℤ) : ZMod (L * n)) := by
      have h1 : (blockCtr L (1 : ZMod n) : ZMod (L * n)) = ((2 * h + 1 : ℕ) : ZMod (L * n)) := by
        rw [blockCtr, ZMod.val_one, mul_one, ← hh]
      rw [blockCtr_add rfl, h1]
      push_cast
      ring
    rw [e, blockIdx_blockCtr_add_intCast rfl hL' _ (by omega)]
    simp
  · obtain ⟨h1, h2⟩ := (mem_filter.1 hv).2
    set t := (v - blockCtr L u).valMinAbs with ht
    have hvt : v = blockCtr L u + (t : ZMod (L * n)) := by
      rw [ht, ZMod.coe_valMinAbs, add_sub_cancel]
    have h3 : t.natAbs ≤ (L - 1) / 2 := (cd_sub_blockCtr_le_iff_eq rfl hL' v u).2 h1
    have h4 : ¬ (t + 1).natAbs ≤ (L - 1) / 2 := fun h4 ↦ h2 <| by
      rw [← blockIdx_blockCtr_add_intCast (n := L * n) rfl hL' u h4, hvt]
      push_cast
      rw [add_assoc]
    rw [hvt, show t = h by omega]

/-- **The sites of a block at its faces**: `L^{4 - |S|}` sites of the block of `y` have a neighbour
outside the block in every direction of `S`. -/
theorem card_filter_blockSite_exits (hL : Odd L) (hn : 2 ≤ n) (y : Site n) (S : Finset (Fin 4)) :
    (univ.filter fun x : Site (L * n) ↦ blockSite L n x = y ∧
      ∀ ρ ∈ S, blockSite L n (x + unit _ ρ) ≠ blockSite L n x).card = L ^ (4 - S.card) := by
  have e : (univ.filter fun x : Site (L * n) ↦ blockSite L n x = y ∧
      ∀ ρ ∈ S, blockSite L n (x + unit _ ρ) ≠ blockSite L n x) =
      Fintype.piFinset fun σ ↦ univ.filter fun v : ZMod (L * n) ↦
        blockIdx L n v = y σ ∧ (σ ∈ S → blockIdx L n (v + 1) ≠ y σ) := by
    ext x
    simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset, ne_eq,
      blockSite_add_unit_eq_iff, forall_and]
    constructor
    · rintro ⟨rfl, h⟩
      exact ⟨fun _ ↦ rfl, h⟩
    · rintro ⟨h1, h2⟩
      exact ⟨funext h1, fun ρ hρ ↦ by rw [h1]; exact h2 ρ hρ⟩
  have h1 (σ : Fin 4) : (univ.filter fun v : ZMod (L * n) ↦
      blockIdx L n v = y σ ∧ (σ ∈ S → blockIdx L n (v + 1) ≠ y σ)).card =
        if σ ∈ S then 1 else L := by
    split_ifs with hσ
    · simpa only [hσ, true_implies] using card_filter_blockIdx_eq_and_ne hL hn (y σ)
    · simpa only [hσ, false_implies, and_true] using card_filter_blockIdx_eq rfl hL (y σ)
  rw [e, Fintype.card_piFinset, prod_congr rfl fun σ _ ↦ h1 σ, prod_ite, prod_const_one, one_mul,
    prod_const, filter_notMem_eq_sdiff, card_sdiff_of_subset (subset_univ S), card_univ,
    Fintype.card_fin]

/-- **The corner plaquettes** (Supplement, before `lem:average-lift`): both bonds of `p_{μν}(x)` at
`x` leave the block of `x`. -/
def IsCornerPlaquette (L : ℕ) (μ ν : Fin 4) (x : Site (L * n)) : Prop :=
  blockSite L n (x + unit _ μ) ≠ blockSite L n x ∧ blockSite L n (x + unit _ ν) ≠ blockSite L n x

instance (L : ℕ) (μ ν : Fin 4) : DecidablePred (IsCornerPlaquette (n := n) L μ ν) :=
  fun _ ↦ instDecidableAnd

/-- The `L²` corner plaquettes of a plaquette of the block lattice (Supplement, before
`lem:average-lift`). -/
theorem card_filter_corner (hL : Odd L) (hn : 2 ≤ n) (y : Site n) {μ ν : Fin 4} (hμν : μ ≠ ν) :
    (univ.filter fun x : Site (L * n) ↦
      blockSite L n x = y ∧ IsCornerPlaquette L μ ν x).card = L ^ 2 := by
  have h := card_filter_blockSite_exits hL hn y {μ, ν}
  rw [card_pair hμν] at h
  exact (congrArg card (filter_congr fun x _ ↦ by simp [IsCornerPlaquette])).trans h

open Classical in
/-- **A bond of the block lattice is crossed by the boundaries of at most `6 L³` positive
plaquettes** (Supplement, `lem:artefact-variation`): each of the `L³` bonds which cross it lies in
six plaquettes. -/
theorem card_filter_isCrossedBy_le (hL : Odd L) (hn : 2 ≤ n) (ρ : Fin 4) (y : Site n) :
    (univ.filter fun p : Fin 4 × Fin 4 × Site (L * n) ↦
      p.1 < p.2.1 ∧ IsCrossedBy L p.1 p.2.1 p.2.2 ρ y).card ≤ 6 * L ^ 3 := by
  set Z := univ.filter fun z : Site (L * n) ↦ blockSite L n z = y ∧
    ∀ σ ∈ ({ρ} : Finset (Fin 4)), blockSite L n (z + unit _ σ) ≠ blockSite L n z with hZ
  have hcard : Z.card = L ^ 3 := by
    rw [hZ, card_filter_blockSite_exits hL hn y {ρ}, card_singleton]
  -- the plaquette of the directions `ρ`, `σ` which contains the bond from `z`, and its translate
  let f : (Fin 4 × Bool) × Site (L * n) → Fin 4 × Fin 4 × Site (L * n) := fun q ↦
    (min ρ q.1.1, max ρ q.1.1, if q.1.2 then q.2 - unit _ q.1.1 else q.2)
  have hsub : (univ.filter fun p : Fin 4 × Fin 4 × Site (L * n) ↦
      p.1 < p.2.1 ∧ IsCrossedBy L p.1 p.2.1 p.2.2 ρ y) ⊆
        (((univ.erase ρ) ×ˢ univ) ×ˢ Z).image f := by
    rintro ⟨μ, ν, x⟩ hp
    obtain ⟨hμν, z, hz, hzy, hzc⟩ := (mem_filter.1 hp).2
    have hzZ : z ∈ Z := mem_filter.2 ⟨mem_univ _, hzy, by simpa using hzc⟩
    simp only [mem_image, mem_product, mem_erase, mem_univ, and_true]
    rcases hz with ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩
    · exact ⟨((ν, false), z), ⟨hμν.ne', hzZ⟩, by simp [f, hμν.le]⟩
    · exact ⟨((ν, true), _), ⟨hμν.ne', hzZ⟩, by simp [f, hμν.le]⟩
    · exact ⟨((μ, false), z), ⟨hμν.ne, hzZ⟩, by simp [f, hμν.le]⟩
    · exact ⟨((μ, true), _), ⟨hμν.ne, hzZ⟩, by simp [f, hμν.le]⟩
  refine (card_le_card hsub).trans (card_image_le.trans (le_of_eq ?_))
  rw [card_product, card_product, card_erase_of_mem (mem_univ ρ), hcard]
  simp

end Count

/-! ### The transpose of the lift of the `2`-forms -/

section Transpose₂

variable [NeZero n] {L : ℕ} [NeZero (L * n)] {X : Config N (L * n)}

omit [NeZero n] in
/-- `𝓛₂Z` at a corner plaquette. -/
theorem axialLift₂_apply_of_isCornerPlaquette (Z : Form2 N n) {μ ν : Fin 4} {x : Site (L * n)}
    (h : IsCornerPlaquette L μ ν x) : axialLift₂ L X Z μ ν x = ((L : ℂ) ^ 2) •
      Ad (uG X (scaleSite L (blockSite L n x)) (L / 2) x)⁻¹ (Z μ ν (blockSite L n x)) :=
  ite_eq_right (not_or.2 h)

omit [NeZero n] in
/-- `𝓛₂Z` vanishes at the plaquettes which are no corner plaquettes. -/
theorem axialLift₂_apply_of_not_isCornerPlaquette (Z : Form2 N n) {μ ν : Fin 4} {x : Site (L * n)}
    (h : ¬ IsCornerPlaquette L μ ν x) : axialLift₂ L X Z μ ν x = 0 :=
  ite_eq_left (not_not.1 fun h' ↦ h (not_or.1 h'))

/-- **The transpose `𝓛₂ᵀ`** (Supplement, `eq:artefact-parts`): at the plaquette `p_{μν}(y)` of the
block lattice, `L⁻² Σ_p Ad_{X_ax(L y, p₋)} F(p)`, the sum over its corner plaquettes. -/
def axialLift₂Transpose (L : ℕ) [NeZero (L * n)] (X : Config N (L * n)) :
    Form2 N (L * n) →ₗ[ℂ] Form2 N n where
  toFun F μ ν y := ((L : ℂ) ^ 2)⁻¹ • ∑ x with blockSite L n x = y ∧ IsCornerPlaquette L μ ν x,
    Ad (uG X (scaleSite L y) (L / 2) x) (F μ ν x)
  map_add' F F' := by
    funext μ ν y
    simp only [Pi.add_apply, Ad_add, sum_add_distrib, smul_add]
  map_smul' c F := by
    funext μ ν y
    simp only [Pi.smul_apply, Ad_smul, ← smul_sum, RingHom.id_apply]
    exact smul_comm _ _ _

omit [NeZero n] in
theorem axialLift₂Transpose_apply (F : Form2 N (L * n)) (μ ν : Fin 4) (y : Site n) :
    axialLift₂Transpose L X F μ ν y = ((L : ℂ) ^ 2)⁻¹ •
      ∑ x with blockSite L n x = y ∧ IsCornerPlaquette L μ ν x,
        Ad (uG X (scaleSite L y) (L / 2) x) (F μ ν x) := rfl

/-- **`⟨𝓛₂Z, F⟩ = ⟨Z, 𝓛₂ᵀF⟩`** for the pairings of the fine lattice, of the spacing `a / L`, and of
the block lattice, of the spacing `a` (Supplement, `lem:artefact-variation`). -/
theorem pair2_axialLift₂ (hL : L ≠ 0) (a : ℂ) (Z : Form2 N n) (F : Form2 N (L * n)) :
    pair2 (a / L) (axialLift₂ L X Z) F = pair2 a Z (axialLift₂Transpose L X F) := by
  have hL0 : (L : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hL
  unfold pair2 pair0
  refine sum_congr rfl fun μ _ ↦ sum_congr rfl fun ν _ ↦ ?_
  split_ifs
  swap
  · rfl
  simp only [axialLift₂Transpose_apply, Matrix.mul_smul, ntr_smul, Matrix.mul_sum, ntr_sum]
  rw [← sum_fiberwise univ (blockSite L n)]
  refine sum_congr rfl fun y _ ↦ ?_
  conv_rhs => rw [← filter_filter, sum_filter, mul_sum, mul_sum]
  refine sum_congr rfl fun x hx ↦ ?_
  obtain rfl := (mem_filter.1 hx).2
  by_cases hc : IsCornerPlaquette L μ ν x
  swap
  · simp [axialLift₂_apply_of_not_isCornerPlaquette _ hc, hc, ntr]
  · rw [axialLift₂_apply_of_isCornerPlaquette _ hc, ite_eq_left hc, Matrix.smul_mul, ntr_smul,
      ntr_Ad_mul, inv_inv]
    field_simp

/-- **`(𝓛₂ᵀF)(p')` is a mean** of the transported values of `F` at the corner plaquettes of `p'`,
with weights which add up to one (Supplement, `eq:artefact-parts`, the proof of
`lem:artefact-minimiser`): its distance from `Z` is at most that of these values. -/
theorem norm_axialLift₂Transpose_sub_le (hL : Odd L) (hn : 2 ≤ n) {F : Form2 N (L * n)}
    {μ ν : Fin 4} (hμν : μ ≠ ν) {y : Site n} {Z : Mat} {ω : ℝ}
    (h : ∀ x, blockSite L n x = y → IsCornerPlaquette L μ ν x →
      ‖Ad (uG X (scaleSite L y) (L / 2) x) (F μ ν x) - Z‖ ≤ ω) :
    ‖axialLift₂Transpose L X F μ ν y - Z‖ ≤ ω := by
  have hL0 : (0 : ℝ) < (L : ℝ) ^ 2 := by have := hL.pos; positivity
  have hL1 : ((L : ℂ) ^ 2) ≠ 0 := pow_ne_zero 2 (Nat.cast_ne_zero.2 hL.pos.ne')
  have hcard := card_filter_corner hL hn y hμν
  set s := univ.filter fun x : Site (L * n) ↦
    blockSite L n x = y ∧ IsCornerPlaquette L μ ν x with hs
  have e : axialLift₂Transpose L X F μ ν y - Z = ((L : ℂ) ^ 2)⁻¹ •
      ∑ x ∈ s, (Ad (uG X (scaleSite L y) (L / 2) x) (F μ ν x) - Z) := by
    rw [sum_sub_distrib, sum_const, hcard, smul_sub, axialLift₂Transpose_apply,
      ← Nat.cast_smul_eq_nsmul ℂ, Nat.cast_pow, inv_smul_smul₀ hL1]
  have h1 : ‖∑ x ∈ s, (Ad (uG X (scaleSite L y) (L / 2) x) (F μ ν x) - Z)‖ ≤ (L : ℝ) ^ 2 * ω := by
    refine (norm_sum_le_of_le _ fun x hx ↦ ?_).trans_eq
      (by rw [sum_const, hcard, nsmul_eq_mul, Nat.cast_pow])
    obtain ⟨h1, h2⟩ := (mem_filter.1 hx).2
    exact h x h1 h2
  rw [e, norm_smul, norm_inv, norm_pow, Complex.norm_natCast]
  exact (inv_mul_le_iff₀ hL0).2 h1

end Transpose₂

/-! ### The commutator and its transpose -/

section Commutator

variable [NeZero n]

/-- The pairing of the `2`-forms (Core, `eq:pairing`) as a bilinear form. -/
def pairForm2 (a : ℂ) : LinearMap.BilinForm ℂ (Form2 N n) :=
  LinearMap.mk₂ ℂ (pair2 a) (pair2_add_left a) (pair2_smul_left a) (pair2_add_right a)
    (pair2_smul_right a)

@[simp]
theorem pairForm2_apply (a : ℂ) (F F' : Form2 N n) : pairForm2 a F F' = pair2 a F F' := rfl

/-- The right inverse `𝓛` of the average as a linear map (`axialLift`). -/
def axialLiftLinearMap (L : ℕ) [NeZero (L * n)] (X : Config N (L * n)) :
    Form1 N n →ₗ[ℂ] Form1 N (L * n) :=
  axialLift₀ L X ∘ₗ LinearMap.pi fun μ ↦ LinearMap.pi fun y ↦
    (Ring.inverse (axialFaceMean X (scaleSite L y) μ (L / 2)) : Mat →L[ℂ] Mat).toLinearMap ∘ₗ
      LinearMap.proj y ∘ₗ LinearMap.proj μ

omit [NeZero n] in
@[simp]
theorem axialLiftLinearMap_apply (L : ℕ) [NeZero (L * n)] (X : Config N (L * n)) (Y : Form1 N n) :
    axialLiftLinearMap L X Y = axialLift L X Y := rfl

/-- **The commutator `𝒫 = D_X 𝓛 - 𝓛₂ D_W`** (Supplement, `lem:average-lift`(ii)), for the spacings
`a / L` of the fine lattice and `a` of the block lattice; there `W = M(X)`. -/
def axialLiftCommutator (a : ℂ) (L : ℕ) [NeZero (L * n)] (X : Config N (L * n)) (W : Config N n) :
    Form1 N n →ₗ[ℂ] Form2 N (L * n) :=
  D1LinearMap (a / L) X ∘ₗ axialLiftLinearMap L X - axialLift₂ L X ∘ₗ D1LinearMap a W

variable {L : ℕ} [NeZero (L * n)] {X : Config N (L * n)} {W : Config N n}

omit [NeZero n] in
theorem axialLiftCommutator_apply (a : ℂ) (Y : Form1 N n) :
    axialLiftCommutator a L X W Y =
      D1 (a / L) X (axialLift L X Y) - axialLift₂ L X (D1 a W Y) := rfl

omit [NeZero n] in
/-- `𝓛Y` vanishes at a bond if `Y` vanishes at the bond of the block lattice which it crosses. -/
theorem axialLift_apply_eq_zero {Y : Form1 N n} {ρ : Fin 4} {z : Site (L * n)}
    (h : blockSite L n (z + unit _ ρ) ≠ blockSite L n z → Y ρ (blockSite L n z) = 0) :
    axialLift L X Y ρ z = 0 := by
  rw [axialLift]
  by_cases hz : blockSite L n (z + unit _ ρ) = blockSite L n z
  · exact axialLift₀_apply_of_eq _ hz
  · rw [axialLift₀_apply_of_ne _ hz, h hz, map_zero]
    simp [Ad]

/-- **`(𝒫Y)(p)` depends on `Y` at the bonds crossed by `∂p` only** (Supplement,
`eq:lift-commutator`): it vanishes if `Y` vanishes there. -/
theorem axialLiftCommutator_apply_eq_zero (hL : Odd L) (hn : 2 * L + 2 ≤ L * n) (a : ℂ)
    {Y : Form1 N n} {μ ν : Fin 4} {x : Site (L * n)}
    (hY : ∀ ρ y, IsCrossedBy L μ ν x ρ y → Y ρ y = 0) :
    axialLiftCommutator a L X W Y μ ν x = 0 := by
  have hD : D1 (a / L) X (axialLift L X Y) μ ν x = 0 := by
    have h1 {ρ : Fin 4} {z : Site (L * n)}
        (hz : ρ = μ ∧ (z = x ∨ z = x + unit _ ν) ∨ ρ = ν ∧ (z = x ∨ z = x + unit _ μ)) :
        axialLift L X Y ρ z = 0 := axialLift_apply_eq_zero fun hc ↦ hY ρ _ ⟨z, hz, rfl, hc⟩
    rw [D1, Dfw, Dfw, h1 (.inr ⟨rfl, .inr rfl⟩), h1 (.inr ⟨rfl, .inl rfl⟩),
      h1 (.inl ⟨rfl, .inr rfl⟩), h1 (.inl ⟨rfl, .inl rfl⟩)]
    simp [Ad]
  have hD₂ : axialLift₂ L X (D1 a W Y) μ ν x = 0 := by
    by_cases hc : IsCornerPlaquette L μ ν x
    swap
    · exact axialLift₂_apply_of_not_isCornerPlaquette _ hc
    obtain ⟨hμ, hν⟩ := id hc
    suffices h : D1 a W Y μ ν (blockSite L n x) = 0 by
      rw [axialLift₂_apply_of_isCornerPlaquette _ hc, h]
      simp [Ad]
    rcases eq_or_ne μ ν with rfl | hμν
    · exact sub_self _
    have e {ρ : Fin 4} (h : blockSite L n (x + unit _ ρ) ≠ blockSite L n x) :
        blockSite L n (x + unit _ ρ) = blockSite L n x + unit _ ρ :=
      ((blockSite_add_unit hL hn x ρ).resolve_left fun h' ↦ h h'.1).1
    have h1 : Y ν (blockSite L n x + unit _ μ) = 0 := hY _ _ ⟨x + unit _ μ,
      .inr ⟨rfl, .inr rfl⟩, e hμ, mt (blockSite_add_unit_add_unit_eq_iff hμν.symm x).1 hν⟩
    have h2 : Y μ (blockSite L n x + unit _ ν) = 0 := hY _ _ ⟨x + unit _ ν,
      .inl ⟨rfl, .inr rfl⟩, e hν, mt (blockSite_add_unit_add_unit_eq_iff hμν x).1 hμ⟩
    have h3 : Y ν (blockSite L n x) = 0 := hY _ _ ⟨x, .inr ⟨rfl, .inl rfl⟩, rfl, hν⟩
    have h4 : Y μ (blockSite L n x) = 0 := hY _ _ ⟨x, .inl ⟨rfl, .inl rfl⟩, rfl, hμ⟩
    simp only [D1, Dfw, h1, h2, h3, h4]
    simp [Ad]
  rw [axialLiftCommutator_apply]
  exact (congrArg₂ _ hD hD₂).trans (sub_zero _)

/-- **The transpose `𝒫ᵀ`** of the commutator, with respect to the pairings of the two lattices
(Supplement, `lem:artefact-variation`). -/
def axialLiftCommutatorTranspose {a : ℝ} (ha : 0 < a) (L : ℕ) [NeZero (L * n)]
    (X : Config N (L * n)) (W : Config N n) : Form2 N (L * n) →ₗ[ℂ] Form1 N n :=
  transpose (pairForm1 (a : ℂ)) (pairForm2 ((a : ℂ) / L)) (pairForm1_nondegenerate ha)
    (axialLiftCommutator a L X W)

/-- **`⟨Y, 𝒫ᵀF⟩ = ⟨𝒫Y, F⟩`** (Supplement, `lem:artefact-variation`). -/
theorem pair1_axialLiftCommutatorTranspose {a : ℝ} (ha : 0 < a) (Y : Form1 N n)
    (F : Form2 N (L * n)) :
    pair1 (a : ℂ) Y (axialLiftCommutatorTranspose ha L X W F) =
      pair2 ((a : ℂ) / L) (axialLiftCommutator a L X W Y) F := by
  rw [← pairForm1_apply, pairForm1_symm, axialLiftCommutatorTranspose, transpose_spec,
    pairForm2_apply, pair2_comm]

omit [NeZero n] in
/-- **The pairing of `2`-forms, one of which lives on a set of plaquettes**: `|⟨P, F⟩_b|` is at most
`#s |b|⁴ K`, if `P` vanishes at the positive plaquettes off `s` and `‖P(p)‖ ‖F(p)‖ ≤ K` on `s`. -/
theorem norm_pair2_le_card_mul [NeZero N] {m : ℕ} [NeZero m] {b : ℂ} {P F : Form2 N m} {K : ℝ}
    (s : Finset (Fin 4 × Fin 4 × Site m)) (hK : 0 ≤ K)
    (h0 : ∀ p : Fin 4 × Fin 4 × Site m, p.1 < p.2.1 → p ∉ s → P p.1 p.2.1 p.2.2 = 0)
    (h : ∀ p ∈ s, ‖P p.1 p.2.1 p.2.2‖ * ‖F p.1 p.2.1 p.2.2‖ ≤ K) :
    ‖pair2 b P F‖ ≤ s.card * (‖b‖ ^ 4 * K) := by
  have e : pair2 b P F = ∑ p : Fin 4 × Fin 4 × Site m,
      if p.1 < p.2.1 then b ^ 4 * ntr (P p.1 p.2.1 p.2.2 * F p.1 p.2.1 p.2.2) else 0 := by
    simp only [pair2, pair0, Fintype.sum_prod_type]
    refine sum_congr rfl fun μ _ ↦ sum_congr rfl fun ν _ ↦ ?_
    split_ifs <;> simp
  rw [e, ← sum_subset (subset_univ s) fun p _ hp ↦ ?_]
  · refine (norm_sum_le_of_le _ (n := fun _ ↦ ‖b‖ ^ 4 * K) fun p hp ↦ ?_).trans_eq
      (by rw [sum_const, nsmul_eq_mul])
    split_ifs
    · rw [norm_mul, norm_pow]
      gcongr
      exact (RetainedUnit.norm_ntr_le_mul _ _).trans (h p hp)
    · rw [norm_zero]
      positivity
  · split_ifs with hlt
    · rw [h0 p hlt hp, zero_mul]
      simp [ntr]
    · rfl

/-- **The bound of `𝒫ᵀF` at a bond `c`** (Supplement, the proof of the second part of
`eq:artefact-parts`): if `‖(𝒫Y)(p)‖ ≤ B ‖Z‖` for the forms `Y` with the value `Z` at `c` and `0`
elsewhere, and `‖F(p)‖ ≤ φ`, at the plaquettes `p` with a bond which crosses `c`, then
`‖(𝒫ᵀF)(c)‖ ≤ 6 N L⁻¹ B φ`. -/
theorem norm_axialLiftCommutatorTranspose_le (hL : Odd L) (hn : 2 * L + 2 ≤ L * n) {a : ℝ}
    (ha : 0 < a) {F : Form2 N (L * n)} {ρ : Fin 4} {y : Site n} {B φ : ℝ} (hB : 0 ≤ B) (hφ : 0 ≤ φ)
    (hP : ∀ μ ν x, IsCrossedBy L μ ν x ρ y → ∀ Z : Mat,
      ‖axialLiftCommutator a L X W (single1 ρ y Z) μ ν x‖ ≤ B * ‖Z‖)
    (hF : ∀ μ ν x, IsCrossedBy L μ ν x ρ y → ‖F μ ν x‖ ≤ φ) :
    ‖axialLiftCommutatorTranspose ha L X W F ρ y‖ ≤ 6 * N * (L : ℝ)⁻¹ * B * φ := by
  classical
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · rw [Subsingleton.elim (axialLiftCommutatorTranspose ha L X W F ρ y) 0]
    simp
  have : NeZero N := ⟨hN.ne'⟩
  have hL0 : (0 : ℝ) < L := by exact_mod_cast hL.pos
  have hn2 : 2 ≤ n := (Nat.lt_of_mul_lt_mul_left (a := L) (by omega) : 2 < n).le
  refine (WalkFamilies.norm_le_of_ntr_le (K := 6 * (L : ℝ)⁻¹ * B * φ) (by positivity)
    fun Z ↦ ?_).trans_eq (by ring)
  have e := pair1_axialLiftCommutatorTranspose (X := X) (W := W) ha (single1 ρ y Z) F
  rw [pair1_single1] at e
  -- the pairing is a sum over the plaquettes which cross `c`
  have h1 := norm_pair2_le_card_mul (b := (a : ℂ) / L) (F := F) (K := B * ‖Z‖ * φ)
    (P := axialLiftCommutator (a : ℂ) L X W (single1 ρ y Z))
    (univ.filter fun p : Fin 4 × Fin 4 × Site (L * n) ↦
      p.1 < p.2.1 ∧ IsCrossedBy L p.1 p.2.1 p.2.2 ρ y) (by positivity)
    (fun p hlt hp ↦ axialLiftCommutator_apply_eq_zero hL hn _ fun ρ' y' h ↦ by
      rw [single1_apply, ite_eq_right]
      rintro ⟨rfl, rfl⟩
      exact hp (mem_filter.2 ⟨mem_univ _, hlt, h⟩))
    fun p hp ↦ mul_le_mul (hP _ _ _ (mem_filter.1 hp).2.2 Z) (hF _ _ _ (mem_filter.1 hp).2.2)
      (norm_nonneg _) (by positivity)
  replace h1 := h1.trans (mul_le_mul_of_nonneg_right
    (Nat.cast_le.2 (card_filter_isCrossedBy_le hL hn2 ρ y)) (by positivity))
  rw [norm_div, Complex.norm_real, Complex.norm_natCast, Real.norm_of_nonneg ha.le] at h1
  rw [← e, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg ha.le] at h1
  refine le_of_mul_le_mul_left (h1.trans_eq ?_) (pow_pos ha 4)
  push_cast
  field_simp

end Commutator

end CoreLean.WilsonLoop
