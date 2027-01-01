module

public import CoreLean.WilsonLoop.Core.CellKernelMoments
public import CoreLean.WilsonLoop.Core.CellsOn
public import CoreLean.WilsonLoop.Core.CriticalAffineField
public import CoreLean.WilsonLoop.Core.FieldForm
public import CoreLean.WilsonLoop.Core.LinearSizeDiameter

/-!
# The sum over the domains of a cell

The end of the step "The fine field" of the proof of Core `lem:cell-energy`. The energy of a cell is
the value of the bilinear form `fieldForm` at the affine field `L^F` (`Core/FieldForm.lean`), a sum
over the domains which meet the cell. This file sums Cauchy's estimate of the single domains: a
product of the numbers of `eq:shift-domain` which grows at most like `e^{d(X)}` is summed with the
decay `e^{−κ d(X)}` of the terms.

## Main definitions

* `CoreLean.WilsonLoop.domainSumBound`: the bound of the sum over the domains at a point.
* `CoreLean.WilsonLoop.CubeSystem.lieLift`: a field with values in `𝔤` as a field of upstream.

## Main statements

* `CoreLean.WilsonLoop.HasRealFieldBounds.norm_fieldForm_sub_le_cell`: the sum over the domains.
* `CoreLean.WilsonLoop.CubeSystem.unionSites_subset_siteBox_or_one_le_exp`: the near and the far
  domains.
* `CoreLean.WilsonLoop.RegularFamily.norm_cellEnergy_le_sq`: the bound of the energy of a cell which
  serves for the tori with a bounded number of cells.
* `CoreLean.WilsonLoop.RegularFamily.norm_fieldForm_sub_cellEnergy_le`: the energy of a cell and the
  form at a field near `L^F`.
* `CoreLean.WilsonLoop.RegularFamily.norm_fieldForm_halfRadius_sub_cellEnergy_le`: the same for the
  form over the domains in less than half the torus.

## References

* Core `lem:cell-energy`, the proof, "The fine field"; `eq:shift-domain`; `def:regular-terms`.
-/

@[expose] public section

noncomputable section

namespace CoreLean.WilsonLoop

open RetainedSmallField MultiscaleAverages SequenceAverages Lattices SequenceIndex RetainedGauge
open GaugeGroup Blocks
open Polarisation (nc)
open scoped Matrix.Norms.L2Operator

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

/-- The bound `2⁸(2^{6·2^{10}} + 1)` of the sum of `e^{−κ d(X)}` over the domains which contain a
point, for `κ` above the threshold (upstream's `domain_sum_point`). -/
def domainSumBound : ℝ := 2 ^ 8 * (2 ^ (6 * 2 ^ 10) + 1)

/-- The bound is not negative. -/
theorem domainSumBound_nonneg : 0 ≤ domainSumBound := by
  unfold domainSumBound
  positivity

/-! ### The sum over the domains at the points -/

section Sum

variable {S : SeqDom} {j : ℕ} {hG : G.LieInput} {Q : PairSetting hG S} {hj : j ≤ S.k}
  {E : TermFamily (N := N) S} {ρ E₀ κ : ℝ}
  {D : Site (nn (hS S) S.mT S.k j) → Finset (Set (Tor (ellT S.L S.mT)))}

/-- **The sum over the domains of a part of the terms** (Core `lem:cell-energy`, "The fine field"):
if the products of the numbers of `eq:shift-domain` in `norm_fieldForm_sub_le` grow at most like
`w e^{d(X)}`, the values of the form at two fields differ by at most `C E₀ ρ⁻² w` for each base
point. -/
theorem HasRealFieldBounds.norm_fieldForm_sub_le_card_mul (h : HasRealFieldBounds Q hj E ρ E₀ κ)
    (hρ : 0 < ρ) (hE₀ : 0 ≤ E₀) (hκ : 2 ^ 9 * (6 * Real.log 2 + 1) + 1 ≤ κ)
    (hD : ∀ y, D y ⊆ polDomains S hj (levelPoint S j y))
    {T : Finset (Site (nn (hS S) S.mT S.k j))} (hT : ∀ y ∉ T, D y = ∅)
    {A B : Fin 4 → Site (SequenceAverages.N0 S) → G.lieCSubmodule hG} {w : ℝ} (hw : 0 ≤ w)
    (hAB : ∀ y, ∀ X ∈ D y, xNorm hG X j Q.βd (A - B) *
      (2 * xNorm hG X j Q.βd B + xNorm hG X j Q.βd (A - B)) ≤ w * Real.exp (linearSize S j X)) :
    ‖fieldForm hG E D A A - fieldForm hG E D B B‖ ≤
      T.card * domainSumBound * (4 * E₀ / ρ ^ 2) * w := by
  refine (h.norm_fieldForm_sub_le hρ hD A B).trans ?_
  have h₁ (y) : ∑ X ∈ D y, 4 * (E₀ * Real.exp (-κ * linearSize S j X)) / ρ ^ 2 *
      (xNorm hG X j Q.βd (A - B) * (2 * xNorm hG X j Q.βd B + xNorm hG X j Q.βd (A - B))) ≤
      4 * E₀ / ρ ^ 2 * w * domainSumBound := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (domain_sum_point S hj (κ := κ - 1)
      (by linarith) (levelPoint S j y)) (by positivity))
    rw [Finset.mul_sum]
    refine le_trans (Finset.sum_le_sum fun X hX ↦ ?_) (Finset.sum_le_sum_of_subset_of_nonneg (hD y)
      fun _ _ _ ↦ mul_nonneg (by positivity) (Real.exp_pos _).le)
    refine (mul_le_mul_of_nonneg_left (hAB y X hX) (by positivity)).trans_eq ?_
    rw [show -(κ - 1) * linearSize S j X = -κ * linearSize S j X + linearSize S j X by ring,
      Real.exp_add]
    ring
  rw [← Finset.sum_subset (Finset.subset_univ T) fun y _ hy ↦ by rw [hT y hy, Finset.sum_empty]]
  refine (Finset.sum_le_card_nsmul _ _ _ fun y _ ↦ h₁ y).trans_eq ?_
  rw [nsmul_eq_mul]
  ring

/-- Special case of `HasRealFieldBounds.norm_fieldForm_sub_le_card_mul`. -/
theorem HasFieldBounds.norm_fieldForm_sub_le_card_mul (h : HasFieldBounds Q hj E ρ E₀ κ)
    (hρ : 0 < ρ) (hE₀ : 0 ≤ E₀) (hκ : 2 ^ 9 * (6 * Real.log 2 + 1) + 1 ≤ κ)
    (hD : ∀ y, D y ⊆ polDomains S hj (levelPoint S j y))
    {T : Finset (Site (nn (hS S) S.mT S.k j))} (hT : ∀ y ∉ T, D y = ∅)
    {A B : Fin 4 → Site (SequenceAverages.N0 S) → G.lieCSubmodule hG} {w : ℝ} (hw : 0 ≤ w)
    (hAB : ∀ y, ∀ X ∈ D y, xNorm hG X j Q.βd (A - B) *
      (2 * xNorm hG X j Q.βd B + xNorm hG X j Q.βd (A - B)) ≤ w * Real.exp (linearSize S j X)) :
    ‖fieldForm hG E D A A - fieldForm hG E D B B‖ ≤
      T.card * domainSumBound * (4 * E₀ / ρ ^ 2) * w :=
  h.hasRealFieldBounds.norm_fieldForm_sub_le_card_mul hρ hE₀ hκ hD hT hw hAB

end Sum

/-! ### The domains of a cell -/

variable {C : CubeSystem} {j : ℕ} {hj : j + 1 ≤ C.k}

omit [NeZero N] in
/-- **The domains of a cell** are the unions of the cubes of the connected sets which contain it. -/
theorem CubeSystem.exists_of_mem_cellDomains_sites {Λ : Finset (Site C.size)}
    {b : (C.pi (j + 1) hj).Idx} {y : Site (nn (hS C.seqDom) C.seqDom.mT C.seqDom.k (j + 1))}
    {X : Set (Tor (ellT C.seqDom.L C.seqDom.mT))}
    (hX : X ∈ C.cellDomains hj Λ ((C.pi (j + 1) hj).sites b) y) :
    ∃ F : Finset (C.pi (j + 1) hj).Idx, b ∈ F ∧ Cubes.IsConn F ∧
      X = C.toTorus ((C.pi (j + 1) hj).unionSites F) ∧ (C.pi (j + 1) hj).unionSites F ⊆ Λ ∧
      linearSize C.seqDom (j + 1) X = (C.pi (j + 1) hj).linSize F := by
  by_cases hy : C.levelCellEquiv hj y ∈ (C.cells (j + 1) hj).pointsIn ((C.pi (j + 1) hj).sites b)
  swap
  · rw [cellDomains_eq_empty hy] at hX
    exact absurd hX (Finset.notMem_empty _)
  rw [cellDomains, ite_eq_left hy] at hX
  obtain ⟨F, hF, rfl⟩ := Finset.mem_image.1 hX
  obtain ⟨hF, hyF, hΛ⟩ := Finset.mem_filter.1 hF
  have hc := Cubes.mem_domains.1 hF
  refine ⟨F, ?_, hc, rfl, hΛ, DomainSeq.linearSize_toTorus_unionSites
    (D := DomainSeq.torus C.toScales C.eM C.eM_le_mT 1 0 (Nat.zero_le _)) hj (Or.inr hc)⟩
  rw [CubeGrid.mem_pointsIn] at hy hyF
  rw [CubeGrid.mem_unionSites] at hyF
  rwa [CubeGrid.mem_sites.1 hy] at hyF

omit [NeZero N] in
/-- **The near and the far domains of a cell** (Core `lem:cell-energy`, "The fine field"): a domain
with the cell of the centre `c` lies in the cube of the side `⅛ ℓ_𝕋` about `c`, or has
`d(X) ≥ N/(16 M) − 3`, `N = ℓ_𝕋/a_{j+1}`. -/
theorem CubeSystem.unionSites_subset_siteBox_or_one_le_exp {b : (C.pi (j + 1) hj).Idx}
    {F : Finset (C.pi (j + 1) hj).Idx} (hF : Cubes.IsConn F) (hb : b ∈ F) :
    (C.pi (j + 1) hj).unionSites F ⊆ siteBox ((C.pi (j + 1) hj).centre b) (C.size / 16) ∨
      1 ≤ Real.exp 3 * Real.exp (-(C.cellNum (j + 1) / (16 * C.M))) *
        Real.exp ((C.pi (j + 1) hj).linSize F) := by
  set d := (C.pi (j + 1) hj).linSize F
  by_cases h : 16 * ((⌈d⌉₊ + 2) * (C.pi (j + 1) hj).side) ≤ C.size
  · refine Or.inl ((CubeGrid.unionSites_subset_siteBox_centre hF (Nat.le_ceil d) hb).trans
      fun x hx ↦ ?_)
    rw [mem_siteBox] at hx ⊢
    omega
  · refine Or.inr ?_
    have hL : (0 : ℝ) < (C.L : ℝ) ^ (j + 1) := pow_pos (Nat.cast_pos.2 C.L_pos) _
    have hM : (0 : ℝ) < C.M := Nat.cast_pos.2 (pow_pos C.L_pos _)
    have hd : 0 ≤ d := CubeGrid.linSize_nonneg _
    have h₁ : ((C.L : ℝ) ^ (j + 1) * C.cellNum (j + 1)) <
        16 * ((⌈d⌉₊ + 2) * (C.M * (C.L : ℝ) ^ (j + 1))) := by
      have := not_le.1 h
      rw [CubeSystem.pi_side, ← C.L_pow_mul_cellNum (hj.trans (Nat.le_add_left _ _))] at this
      exact_mod_cast this
    have h₂ : (C.cellNum (j + 1) : ℝ) < 16 * C.M * (⌈d⌉₊ + 2) :=
      lt_of_mul_lt_mul_left (h₁.trans_eq (by ring)) hL.le
    have h₃ : (C.cellNum (j + 1) : ℝ) / (16 * C.M) ≤ ⌈d⌉₊ + 2 := by
      rw [div_le_iff₀ (by positivity)]
      linarith
    rw [← Real.exp_add, ← Real.exp_add]
    refine Real.one_le_exp ?_
    linarith [Nat.ceil_lt_add_one hd]

/-! ### The affine field in a cell -/

/-- **A field with values in `𝔤` as a field of upstream with values in `𝔤^c`**, on the torus of a
cube system: `DomainSeq.lieLift` for the sequence `C.seqDom`. -/
def CubeSystem.lieLift (C : CubeSystem) (hG : G.LieInput) :
    (Fin 4 × Site C.size → LieSpace hG) →ₗ[ℝ]
      (Fin 4 → Site (SequenceAverages.N0 C.seqDom) → G.lieCSubmodule hG) :=
  (DomainSeq.torus C.toScales C.eM C.eM_le_mT 1 0 (Nat.zero_le _)).lieLift hG

omit [NeZero N] in
/-- The configuration form of `lieLift` is the field itself. -/
theorem CubeSystem.ofLiftForm_lieLift {hG : G.LieInput} (A : Fin 4 × Site C.size → LieSpace hG)
    (μ : Fin 4) (x : Site C.size) :
    C.ofLiftForm (C.lieLift hG A) μ x = LieSpace.val (A (μ, x)) := by
  rw [ofLiftForm, Form1.cast_apply_eq]
  change LieSpace.val (A (μ, (x.cast _).cast _)) = _
  rw [Site.cast_cast_symm]

omit [NeZero N] in
/-- The field `L^F` of Core `lem:cell-energy` as a field of upstream. -/
theorem CubeSystem.ofLiftForm_lieLift_affineField {hG : G.LieInput} (x₀ : Site C.size)
    (F : Fin 4 → Fin 4 → LieSpace hG) :
    C.ofLiftForm (C.lieLift hG (affineField x₀ (C.spacing 0 • F))) =
      constCurvatureForm (C.spacing 0) x₀ fun κ ν ↦ LieSpace.val (F κ ν) := by
  funext μ x
  rw [← smul_map_affineField (LieSpace.val (hG := hG)), Complex.coe_smul, ← map_smul,
    C.ofLiftForm_lieLift]
  congr 1
  simp only [affineField, Pi.smul_apply, Finset.smul_sum]
  exact Finset.sum_congr rfl fun κ _ ↦ by simp only [smul_comm (C.spacing 0)]

/-- A torus of 16 points of `T^{(p)}` per side is longer than two bonds of `T^{(p)}` and a bit. -/
private theorem two_mul_pow_add_two_lt_size {S : Scales} {p : ℕ} (hp : p ≤ S.mT + S.k)
    (hn : 16 ≤ S.cellNum p) : 2 * (S.L ^ p + 2) < S.size := by
  have h₁ := S.L_pow_mul_cellNum hp
  have h₂ := Nat.mul_le_mul_left (S.L ^ p) hn
  have h₃ : 0 < S.L ^ p := pow_pos S.L_pos _
  omega

omit [NeZero N] in
/-- The numbers of `eq:shift-domain` are not negative. -/
theorem xNorm_nonneg {S : SeqDom} (hG : G.LieInput) (X : Set (Tor (ellT S.L S.mT))) (j : ℕ)
    (β : ℝ) (A : Fin 4 → Site (SequenceAverages.N0 S) → G.lieCSubmodule hG) :
    0 ≤ xNorm hG X j β A :=
  xNormF_nonneg S X j β (liftFormL hG A)

section Cell

variable {hG : G.LieInput} {Q : PairSetting hG C.seqDom}
  {E : RegularFamily N (C.pi (j + 1) hj) (C.cells (j + 1) hj)} {β ρ E₁ κ : ℝ}
  {b : (C.pi (j + 1) hj).Idx} {x₀ : Site C.size} {F : Fin 4 → Fin 4 → LieSpace hG} {f : ℝ}

omit [NeZero N] in
/-- The sites of a cell are near its centre, in coordinates. -/
theorem CubeSystem.abs_nc_centre_sub_le (h8 : 8 * (C.pi (j + 1) hj).side ≤ C.size)
    (hx₀ : x₀ ∈ (C.pi (j + 1) hj).sites b) (i : Fin 4) :
    8 * |nc ((C.pi (j + 1) hj).centre b - x₀) i| ≤ C.size := by
  have h₁ : dinf x₀ ((C.pi (j + 1) hj).centre b) ≤ ((C.pi (j + 1) hj).side - 1) / 2 :=
    mem_siteBox.1 hx₀
  rw [dinf_comm] at h₁
  have h₂ := (cd_le_dinf _ _ i).trans h₁
  rw [cd] at h₂
  rw [Int.abs_eq_natAbs, nc, Pi.sub_apply]
  omega

omit [NeZero N] in
/-- **The affine field in `Q_c`** (Core `lem:cell-energy`, "The fine field"): the number of
`eq:shift-domain` of `L^F` on a domain in `Q_c` is at most `√N n a_{j+1}² |F|`,
`n = ℓ_𝕋/a_{j+1}`. -/
theorem xNorm_lieLift_affineField_le (h8 : 8 * (C.pi (j + 1) hj).side ≤ C.size)
    (hn : 16 ≤ C.cellNum (j + 1)) (hx₀ : x₀ ∈ (C.pi (j + 1) hj).sites b)
    (hF : ∀ κ ν, ‖F κ ν‖ ≤ f) {Z : Finset (Site C.size)}
    (hZ : Z ⊆ siteBox ((C.pi (j + 1) hj).centre b) (C.size / 4)) (β : ℝ) :
    xNorm (S := C.seqDom) hG (C.toTorus Z) (j + 1) β
        (C.lieLift hG (affineField x₀ (C.spacing 0 • F))) ≤
      √N * (C.cellNum (j + 1) * C.spacing (j + 1) ^ 2 * f) := by
  have hf : 0 ≤ f := (norm_nonneg _).trans (hF 0 0)
  have hp : j + 1 ≤ C.mT + C.k := hj.trans (Nat.le_add_left _ _)
  have hs := C.spacing_pos 0
  have hF' (κ ν : Fin 4) : ‖(C.spacing 0 • F) κ ν‖ ≤ C.spacing 0 * f := by
    rw [Pi.smul_apply, Pi.smul_apply, norm_smul, Real.norm_of_nonneg hs.le]
    exact mul_le_mul_of_nonneg_left (hF κ ν) hs.le
  have h := (DomainSeq.torus C.toScales C.eM C.eM_le_mT 1 0 (Nat.zero_le _)).xNorm_lieLift_le
    (j := j + 1) (two_mul_pow_add_two_lt_size hp hn) (by positivity)
    (hasUnitBounds_affineField hp hn (CubeSystem.abs_nc_centre_sub_le h8 hx₀) hF' hZ β)
  refine h.trans_eq ?_
  rw [C.toScales.spacing_eq_pow_mul (j + 1)]
  ring

/-! ### The energy of a cell -/

/-- **The sum over the domains of a cell**: `norm_fieldForm_sub_le_card_mul` for the `M⁴` base
points of the cell and the domains in `Λ`. -/
theorem HasRealFieldBounds.norm_fieldForm_sub_le_cell {E : TermFamily (N := N) C.seqDom}
    (h : HasRealFieldBounds Q hj E ρ E₁ κ) (hρ : 0 < ρ) (hE₁ : 0 ≤ E₁)
    (hκ : 2 ^ 9 * (6 * Real.log 2 + 1) + 1 ≤ κ) {Λ : Finset (Site C.size)}
    {A B : Fin 4 → Site (SequenceAverages.N0 C.seqDom) → G.lieCSubmodule hG} {w : ℝ} (hw : 0 ≤ w)
    (hAB : ∀ Z : Finset (C.pi (j + 1) hj).Idx, b ∈ Z → Cubes.IsConn Z →
      (C.pi (j + 1) hj).unionSites Z ⊆ Λ →
      xNorm (S := C.seqDom) hG (C.toTorus ((C.pi (j + 1) hj).unionSites Z)) (j + 1) Q.βd (A - B) *
        (2 * xNorm (S := C.seqDom) hG (C.toTorus ((C.pi (j + 1) hj).unionSites Z)) (j + 1) Q.βd B +
          xNorm (S := C.seqDom) hG (C.toTorus ((C.pi (j + 1) hj).unionSites Z)) (j + 1) Q.βd
            (A - B)) ≤ w * Real.exp ((C.pi (j + 1) hj).linSize Z)) :
    ‖fieldForm hG E (C.cellDomains hj Λ ((C.pi (j + 1) hj).sites b)) A A -
        fieldForm hG E (C.cellDomains hj Λ ((C.pi (j + 1) hj).sites b)) B B‖ ≤
      C.M ^ 4 * domainSumBound * (4 * E₁ / ρ ^ 2) * w := by
  have key := h.norm_fieldForm_sub_le_card_mul hρ hE₁ hκ (C.cellDomains_subset _ _)
    (D := C.cellDomains hj Λ ((C.pi (j + 1) hj).sites b))
    (T := C.cellPoints hj b) (fun y hy ↦ CubeSystem.cellDomains_eq_empty_of_notMem_cellPoints hy)
    (A := A) (B := B) hw fun y X hX ↦ ?_
  · rwa [CubeSystem.card_cellPoints, Nat.cast_pow] at key
  obtain ⟨Z, hb, hZ, rfl, hZΛ, hd⟩ := CubeSystem.exists_of_mem_cellDomains_sites hX
  rw [hd]
  exact hAB Z hb hZ hZΛ

/-- **The energy of a cell is at most a multiple of `n² E₁ a_{j+1}⁴ |F|²`**, `n = ℓ_𝕋/a_{j+1}` (Core
`lem:cell-energy` for bounded `n`): each term is bounded by Cauchy's estimate and the size of `L^F`
in `Q_c`. The constant is explicit: it depends on the block size `M` and on the bounds `ρ`, `E₁` of
the terms, not on the step or on the torus. -/
theorem RegularFamily.norm_cellEnergy_le_sq
    (h : HasRealFieldBounds Q hj (E.subAction β).toTermFamily ρ E₁ κ) (hρ : 0 < ρ) (hE₁ : 0 ≤ E₁)
    (hκ : 2 ^ 9 * (6 * Real.log 2 + 1) + 1 ≤ κ) (h8 : 8 * (C.pi (j + 1) hj).side ≤ C.size)
    (hn : 16 ≤ C.cellNum (j + 1)) (hx₀ : x₀ ∈ (C.pi (j + 1) hj).sites b)
    (hF : ∀ κ ν, ‖F κ ν‖ ≤ f) :
    ‖E.cellEnergy (C.spacing 0) hG β (siteBox ((C.pi (j + 1) hj).centre b) (C.size / 4))
        ((C.pi (j + 1) hj).sites b) x₀ fun κ ν ↦ LieSpace.val (F κ ν)‖ ≤
      C.M ^ 4 * domainSumBound * (4 * E₁ / ρ ^ 2) *
        (N * (C.cellNum (j + 1) * C.spacing (j + 1) ^ 2 * f) ^ 2) := by
  rw [cellEnergy_eq_fieldForm h hρ.le h8 b x₀ (C.ofLiftForm_lieLift_affineField x₀ F)]
  have key := h.norm_fieldForm_sub_le_cell hρ hE₁ hκ (b := b)
    (Λ := siteBox ((C.pi (j + 1) hj).centre b) (C.size / 4))
    (A := C.lieLift hG (affineField x₀ (C.spacing 0 • F))) (B := 0)
    (w := N * (C.cellNum (j + 1) * C.spacing (j + 1) ^ 2 * f) ^ 2) (by positivity)
    fun Z _ _ hZΛ ↦ ?_
  · rwa [map_zero, sub_zero] at key
  have h₁ := xNorm_lieLift_affineField_le (hG := hG) h8 hn hx₀ hF hZΛ Q.βd
  have h₀ := xNorm_nonneg (S := C.seqDom) hG (C.toTorus ((C.pi (j + 1) hj).unionSites Z)) (j + 1)
    Q.βd (C.lieLift hG (affineField x₀ (C.spacing 0 • F)))
  have hz : xNorm (S := C.seqDom) hG (C.toTorus ((C.pi (j + 1) hj).unionSites Z)) (j + 1) Q.βd
      0 = 0 := (xNorm_isSupOf _ _ _ _).zero_le.antisymm (xNorm_nonneg _ _ _ _ _)
  rw [sub_zero, hz, mul_zero, zero_add]
  refine le_trans ?_ (le_mul_of_one_le_right (by positivity)
    (Real.one_le_exp (CubeGrid.linSize_nonneg _)))
  refine (mul_self_le_mul_self h₀ h₁).trans_eq ?_
  rw [mul_mul_mul_comm, Real.mul_self_sqrt N.cast_nonneg, ← sq]

/-- The two cases of the near and the far domains. -/
private theorem mul_le_of_near_or_far {u v t x z d K s : ℝ} (hu : 0 ≤ u) (ht : 0 ≤ t) (hx : 0 ≤ x)
    (hz : 0 ≤ z) (hK : 0 ≤ K) (hs : 0 ≤ s) (hd : 1 ≤ d) (hv : v ≤ s * t) (hu' : u ≤ K * t)
    (h : u ≤ K * (x * t) ∨ 1 ≤ z * d) :
    u * (2 * v + u) ≤ K * (2 * s + K) * (x + z) * t ^ 2 * d := by
  have hv' : 2 * v + u ≤ (2 * s + K) * t := by linarith
  have hK' : 0 ≤ K * (2 * s + K) * t ^ 2 := by positivity
  have hxz : 0 ≤ z * d := mul_nonneg hz (zero_le_one.trans hd)
  rcases h with h | h
  · have h₄ : x ≤ (x + z) * d := by nlinarith
    linear_combination mul_le_mul_of_nonneg_left hv' hu +
      mul_le_mul_of_nonneg_right h (show 0 ≤ (2 * s + K) * t by positivity) +
      mul_le_mul_of_nonneg_left h₄ hK'
  · have h₄ : 1 ≤ (x + z) * d := by nlinarith
    linear_combination mul_le_mul_of_nonneg_left hv' hu +
      mul_le_mul_of_nonneg_right hu' (show 0 ≤ (2 * s + K) * t by positivity) +
      mul_le_mul_of_nonneg_left h₄ hK'

/-- **The fine field may be replaced** (Core `lem:cell-energy`, "The fine field"): if `W − L^F` is
at most `K n a_{j+1}² |F|` on the domains in `Q_c`, and `e^{−rn}` times this in the cube of the side
`⅛ ℓ_𝕋` about the centre, the form at `W` is the energy of the cell up to
`C n² (e^{−rn} + e³ e^{−n/(16M)}) E₁ a_{j+1}⁴ |F|²`. The near domains lie in the smaller cube, and
the far domains have `d(X) ≥ n/(16M) − 3`. -/
theorem RegularFamily.norm_fieldForm_sub_cellEnergy_le
    (h : HasRealFieldBounds Q hj (E.subAction β).toTermFamily ρ E₁ κ) (hρ : 0 < ρ) (hE₁ : 0 ≤ E₁)
    (hκ : 2 ^ 9 * (6 * Real.log 2 + 1) + 1 ≤ κ) (h8 : 8 * (C.pi (j + 1) hj).side ≤ C.size)
    (hn : 16 ≤ C.cellNum (j + 1)) (hx₀ : x₀ ∈ (C.pi (j + 1) hj).sites b)
    (hF : ∀ κ ν, ‖F κ ν‖ ≤ f) {W : Fin 4 × Site C.size → LieSpace hG} {K r : ℝ} (hK : 0 ≤ K)
    (hW : ∀ Z : Finset (Site C.size),
      (Z ⊆ siteBox ((C.pi (j + 1) hj).centre b) (C.size / 4) →
        xNorm (S := C.seqDom) hG (C.toTorus Z) (j + 1) Q.βd
          (C.lieLift hG (W - affineField x₀ (C.spacing 0 • F))) ≤
            K * (C.cellNum (j + 1) * C.spacing (j + 1) ^ 2 * f)) ∧
      (Z ⊆ siteBox ((C.pi (j + 1) hj).centre b) (C.size / 16) →
        xNorm (S := C.seqDom) hG (C.toTorus Z) (j + 1) Q.βd
          (C.lieLift hG (W - affineField x₀ (C.spacing 0 • F))) ≤
            K * (Real.exp (-r * C.cellNum (j + 1)) *
              (C.cellNum (j + 1) * C.spacing (j + 1) ^ 2 * f)))) :
    ‖fieldForm hG (E.subAction β).toTermFamily (C.cellDomains hj
          (siteBox ((C.pi (j + 1) hj).centre b) (C.size / 4)) ((C.pi (j + 1) hj).sites b))
          (C.lieLift hG W) (C.lieLift hG W) -
        E.cellEnergy (C.spacing 0) hG β (siteBox ((C.pi (j + 1) hj).centre b) (C.size / 4))
          ((C.pi (j + 1) hj).sites b) x₀ fun κ ν ↦ LieSpace.val (F κ ν)‖ ≤
      C.M ^ 4 * domainSumBound * (4 * E₁ / ρ ^ 2) *
        (K * (2 * √N + K) * (Real.exp (-r * C.cellNum (j + 1)) +
          Real.exp 3 * Real.exp (-(C.cellNum (j + 1) / (16 * C.M)))) *
            (C.cellNum (j + 1) * C.spacing (j + 1) ^ 2 * f) ^ 2) := by
  rw [cellEnergy_eq_fieldForm h hρ.le h8 b x₀ (C.ofLiftForm_lieLift_affineField x₀ F)]
  have hf : 0 ≤ f := (norm_nonneg _).trans (hF 0 0)
  refine h.norm_fieldForm_sub_le_cell hρ hE₁ hκ (by positivity) fun Z hb hZ hZΛ ↦ ?_
  obtain ⟨hW₁, hW₂⟩ := hW ((C.pi (j + 1) hj).unionSites Z)
  rw [← map_sub]
  exact mul_le_of_near_or_far (xNorm_nonneg _ _ _ _ _) (by positivity) (Real.exp_pos _).le
    (by positivity) hK (Real.sqrt_nonneg _) (Real.one_le_exp (CubeGrid.linSize_nonneg _))
    (xNorm_lieLift_affineField_le h8 hn hx₀ hF hZΛ Q.βd) (hW₁ hZΛ)
    ((C.unionSites_subset_siteBox_or_one_le_exp hZ hb).imp_left hW₂)

/-- **The domains in a smaller set** (Core `lem:cell-energy`, the proof, (P)): the form over the
domains in `Λ` and that over the domains in `Λ' ⊆ Λ` differ by the terms of the domains which leave
`Λ'`, summed as in `norm_fieldForm_sub_le_cell`. -/
theorem HasRealFieldBounds.norm_fieldForm_cellDomains_sub_le {E : TermFamily (N := N) C.seqDom}
    (h : HasRealFieldBounds Q hj E ρ E₁ κ) (hρ : 0 < ρ) (hE₁ : 0 ≤ E₁)
    (hκ : 2 ^ 9 * (6 * Real.log 2 + 1) + 1 ≤ κ) {Λ Λ' : Finset (Site C.size)} (hΛ : Λ' ⊆ Λ)
    {A : Fin 4 → Site (SequenceAverages.N0 C.seqDom) → G.lieCSubmodule hG} {w : ℝ} (hw : 0 ≤ w)
    (hA : ∀ Z : Finset (C.pi (j + 1) hj).Idx, b ∈ Z → Cubes.IsConn Z →
      (C.pi (j + 1) hj).unionSites Z ⊆ Λ → ¬(C.pi (j + 1) hj).unionSites Z ⊆ Λ' →
      xNorm (S := C.seqDom) hG (C.toTorus ((C.pi (j + 1) hj).unionSites Z)) (j + 1) Q.βd A ^ 2 ≤
        w * Real.exp ((C.pi (j + 1) hj).linSize Z)) :
    ‖fieldForm hG E (C.cellDomains hj Λ ((C.pi (j + 1) hj).sites b)) A A -
        fieldForm hG E (C.cellDomains hj Λ' ((C.pi (j + 1) hj).sites b)) A A‖ ≤
      C.M ^ 4 * domainSumBound * (4 * E₁ / ρ ^ 2) * w := by
  classical
  have hsub (y) : C.cellDomains hj Λ' ((C.pi (j + 1) hj).sites b) y ⊆
      C.cellDomains hj Λ ((C.pi (j + 1) hj).sites b) y := by
    unfold CubeSystem.cellDomains
    split_ifs
    · exact Finset.image_subset_image (Finset.monotone_filter_right _ fun _ _ hF ↦
        ⟨hF.1, hF.2.trans hΛ⟩)
    · exact subset_rfl
  have key := h.norm_fieldForm_sub_le_card_mul hρ hE₁ hκ
    (D := fun y ↦ C.cellDomains hj Λ ((C.pi (j + 1) hj).sites b) y \
      C.cellDomains hj Λ' ((C.pi (j + 1) hj).sites b) y)
    (fun y ↦ Finset.sdiff_subset.trans (C.cellDomains_subset _ _ y))
    (T := C.cellPoints hj b)
    (fun y hy ↦ by rw [CubeSystem.cellDomains_eq_empty_of_notMem_cellPoints hy, Finset.empty_sdiff])
    (A := A) (B := 0) hw fun y X hX ↦ ?_
  · rw [CubeSystem.card_cellPoints, Nat.cast_pow, map_zero, sub_zero] at key
    refine le_of_eq_of_le (congrArg _ ?_) key
    simp only [fieldForm_apply]
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun y _ ↦ (Finset.sum_sdiff_eq_sub (hsub y)).symm
  obtain ⟨hX, hX'⟩ := Finset.mem_sdiff.1 hX
  obtain ⟨Z, hb, hZ, rfl, hZΛ, hd⟩ := CubeSystem.exists_of_mem_cellDomains_sites hX
  have hz : xNorm (S := C.seqDom) hG (C.toTorus ((C.pi (j + 1) hj).unionSites Z)) (j + 1) Q.βd
      0 = 0 := (xNorm_isSupOf _ _ _ _).zero_le.antisymm (xNorm_nonneg _ _ _ _ _)
  rw [hd, sub_zero, hz, mul_zero, zero_add, ← sq]
  refine hA Z hb hZ hZΛ fun hZ' ↦ hX' ?_
  by_cases hy : C.levelCellEquiv hj y ∈ (C.cells (j + 1) hj).pointsIn ((C.pi (j + 1) hj).sites b)
  · rw [CubeSystem.cellDomains, ite_eq_left hy]
    refine Finset.mem_image.2 ⟨Z, Finset.mem_filter.2 ⟨Cubes.mem_domains.2 hZ, ?_, hZ'⟩, rfl⟩
    rw [CubeGrid.mem_pointsIn] at hy ⊢
    rwa [CubeGrid.mem_unionSites, CubeGrid.mem_sites.1 hy]
  · rw [CubeSystem.cellDomains_eq_empty hy] at hX
    exact absurd hX (Finset.notMem_empty _)

/-- **The fine field and the domains in half the torus** (Core `lem:cell-energy`, "The fine field"
and (P)): `norm_fieldForm_sub_cellEnergy_le` for the form over the domains in the ball of the radius
`Scales.halfRadius`, where the terms are covariant.  The domains which fill `Q_c` are among the far
domains, and add the constant `(√N + K)²`. -/
theorem RegularFamily.norm_fieldForm_halfRadius_sub_cellEnergy_le
    (h : HasRealFieldBounds Q hj (E.subAction β).toTermFamily ρ E₁ κ) (hρ : 0 < ρ) (hE₁ : 0 ≤ E₁)
    (hκ : 2 ^ 9 * (6 * Real.log 2 + 1) + 1 ≤ κ) (h8 : 8 * (C.pi (j + 1) hj).side ≤ C.size)
    (hn : 16 ≤ C.cellNum (j + 1)) (hx₀ : x₀ ∈ (C.pi (j + 1) hj).sites b)
    (hF : ∀ κ ν, ‖F κ ν‖ ≤ f) {W : Fin 4 × Site C.size → LieSpace hG} {K r : ℝ} (hK : 0 ≤ K)
    (hW : ∀ Z : Finset (Site C.size),
      (Z ⊆ siteBox ((C.pi (j + 1) hj).centre b) (C.size / 4) →
        xNorm (S := C.seqDom) hG (C.toTorus Z) (j + 1) Q.βd
          (C.lieLift hG (W - affineField x₀ (C.spacing 0 • F))) ≤
            K * (C.cellNum (j + 1) * C.spacing (j + 1) ^ 2 * f)) ∧
      (Z ⊆ siteBox ((C.pi (j + 1) hj).centre b) (C.size / 16) →
        xNorm (S := C.seqDom) hG (C.toTorus Z) (j + 1) Q.βd
          (C.lieLift hG (W - affineField x₀ (C.spacing 0 • F))) ≤
            K * (Real.exp (-r * C.cellNum (j + 1)) *
              (C.cellNum (j + 1) * C.spacing (j + 1) ^ 2 * f)))) :
    ‖fieldForm hG (E.subAction β).toTermFamily (C.cellDomains hj
          (siteBox ((C.pi (j + 1) hj).centre b) C.halfRadius) ((C.pi (j + 1) hj).sites b))
          (C.lieLift hG W) (C.lieLift hG W) -
        E.cellEnergy (C.spacing 0) hG β (siteBox ((C.pi (j + 1) hj).centre b) (C.size / 4))
          ((C.pi (j + 1) hj).sites b) x₀ fun κ ν ↦ LieSpace.val (F κ ν)‖ ≤
      C.M ^ 4 * domainSumBound * (4 * E₁ / ρ ^ 2) *
        ((K * (2 * √N + K) + (√N + K) ^ 2) * (Real.exp (-r * C.cellNum (j + 1)) +
          Real.exp 3 * Real.exp (-(C.cellNum (j + 1) / (16 * C.M)))) *
            (C.cellNum (j + 1) * C.spacing (j + 1) ^ 2 * f) ^ 2) := by
  have hf : 0 ≤ f := (norm_nonneg _).trans (hF 0 0)
  set t := C.cellNum (j + 1) * C.spacing (j + 1) ^ 2 * f
  have ht : 0 ≤ t := by positivity
  set z := Real.exp 3 * Real.exp (-(C.cellNum (j + 1) / (16 * C.M) : ℝ))
  have hside := (C.pi (j + 1) hj).side_pos
  have h₁ := h.norm_fieldForm_cellDomains_sub_le hρ hE₁ hκ (b := b)
    (siteBox_mono ((C.pi (j + 1) hj).centre b) (Nat.sub_le (C.size / 4) 1))
    (A := C.lieLift hG W) (w := (√N + K) ^ 2 * z * t ^ 2) (by positivity)
    fun Z hb hZ hZΛ hZ' ↦ ?_
  · have h₂ := norm_fieldForm_sub_cellEnergy_le h hρ hE₁ hκ h8 hn hx₀ hF hK hW
    rw [norm_sub_rev] at h₁
    refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans ((add_le_add h₁ h₂).trans ?_)
    rw [← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (mul_nonneg (by positivity)
      domainSumBound_nonneg) (by positivity))
    linarith [show 0 ≤ (√N + K) ^ 2 * Real.exp (-r * C.cellNum (j + 1)) * t ^ 2 by positivity]
  -- a domain which leaves the ball is a far one
  have hfar := (C.unionSites_subset_siteBox_or_one_le_exp hZ hb).resolve_left fun h₀ ↦
    hZ' (h₀.trans (siteBox_mono _ (show C.size / 16 ≤ C.size / 4 - 1 by omega)))
  have hsup := xNorm_isSupOf (S := C.seqDom) hG (C.toTorus ((C.pi (j + 1) hj).unionSites Z)) (j + 1)
    Q.βd
  have hx : xNorm (S := C.seqDom) hG (C.toTorus ((C.pi (j + 1) hj).unionSites Z)) (j + 1) Q.βd
      (C.lieLift hG W) ≤ (√N + K) * t := by
    have e : C.lieLift hG W = C.lieLift hG (affineField x₀ (C.spacing 0 • F)) +
        C.lieLift hG (W - affineField x₀ (C.spacing 0 • F)) := by
      rw [← map_add, add_sub_cancel]
    rw [e, add_mul]
    refine hsup.2 _ _ (by positivity) fun k ↦ ?_
    rw [map_add]
    exact (norm_add_le _ _).trans (add_le_add
      ((hsup.1 _ k).trans (xNorm_lieLift_affineField_le h8 hn hx₀ hF hZΛ Q.βd))
      ((hsup.1 _ k).trans ((hW _).1 hZΛ)))
  refine (pow_le_pow_left₀ (xNorm_nonneg _ _ _ _ _) hx 2).trans ?_
  linarith [mul_le_mul_of_nonneg_left hfar (show 0 ≤ (√N + K) ^ 2 * t ^ 2 by positivity)]

/-- Special case of `HasRealFieldBounds.norm_fieldForm_sub_le_cell`. -/
theorem HasFieldBounds.norm_fieldForm_sub_le_cell {E : TermFamily (N := N) C.seqDom}
    (h : HasFieldBounds Q hj E ρ E₁ κ) (hρ : 0 < ρ) (hE₁ : 0 ≤ E₁)
    (hκ : 2 ^ 9 * (6 * Real.log 2 + 1) + 1 ≤ κ) {Λ : Finset (Site C.size)}
    {A B : Fin 4 → Site (SequenceAverages.N0 C.seqDom) → G.lieCSubmodule hG} {w : ℝ} (hw : 0 ≤ w)
    (hAB : ∀ Z : Finset (C.pi (j + 1) hj).Idx, b ∈ Z → Cubes.IsConn Z →
      (C.pi (j + 1) hj).unionSites Z ⊆ Λ →
      xNorm (S := C.seqDom) hG (C.toTorus ((C.pi (j + 1) hj).unionSites Z)) (j + 1) Q.βd (A - B) *
        (2 * xNorm (S := C.seqDom) hG (C.toTorus ((C.pi (j + 1) hj).unionSites Z)) (j + 1) Q.βd B +
          xNorm (S := C.seqDom) hG (C.toTorus ((C.pi (j + 1) hj).unionSites Z)) (j + 1) Q.βd
            (A - B)) ≤ w * Real.exp ((C.pi (j + 1) hj).linSize Z)) :
    ‖fieldForm hG E (C.cellDomains hj Λ ((C.pi (j + 1) hj).sites b)) A A -
        fieldForm hG E (C.cellDomains hj Λ ((C.pi (j + 1) hj).sites b)) B B‖ ≤
      C.M ^ 4 * domainSumBound * (4 * E₁ / ρ ^ 2) * w :=
  h.hasRealFieldBounds.norm_fieldForm_sub_le_cell hρ hE₁ hκ hw hAB

/-- Special case of `HasRealFieldBounds.norm_fieldForm_cellDomains_sub_le`. -/
theorem HasFieldBounds.norm_fieldForm_cellDomains_sub_le {E : TermFamily (N := N) C.seqDom}
    (h : HasFieldBounds Q hj E ρ E₁ κ) (hρ : 0 < ρ) (hE₁ : 0 ≤ E₁)
    (hκ : 2 ^ 9 * (6 * Real.log 2 + 1) + 1 ≤ κ) {Λ Λ' : Finset (Site C.size)} (hΛ : Λ' ⊆ Λ)
    {A : Fin 4 → Site (SequenceAverages.N0 C.seqDom) → G.lieCSubmodule hG} {w : ℝ} (hw : 0 ≤ w)
    (hA : ∀ Z : Finset (C.pi (j + 1) hj).Idx, b ∈ Z → Cubes.IsConn Z →
      (C.pi (j + 1) hj).unionSites Z ⊆ Λ → ¬(C.pi (j + 1) hj).unionSites Z ⊆ Λ' →
      xNorm (S := C.seqDom) hG (C.toTorus ((C.pi (j + 1) hj).unionSites Z)) (j + 1) Q.βd A ^ 2 ≤
        w * Real.exp ((C.pi (j + 1) hj).linSize Z)) :
    ‖fieldForm hG E (C.cellDomains hj Λ ((C.pi (j + 1) hj).sites b)) A A -
        fieldForm hG E (C.cellDomains hj Λ' ((C.pi (j + 1) hj).sites b)) A A‖ ≤
      C.M ^ 4 * domainSumBound * (4 * E₁ / ρ ^ 2) * w :=
  h.hasRealFieldBounds.norm_fieldForm_cellDomains_sub_le hρ hE₁ hκ hΛ hw hA

end Cell

end CoreLean.WilsonLoop
