module

public import CoreLean.WilsonLoop.Core.CellCentreDistance
public import CoreLean.WilsonLoop.Core.CellIdentity
public import CoreLean.WilsonLoop.Core.NearRegular
public import CoreLean.WilsonLoop.Proof.AffineCellTerm

/-!
# The energy of a cell as a sum over integer lifts

Supplement `lem:cell-identity`(ii), (iii): on one torus the domains in the cube `Q_c` of half the
side about the centre of a cell are the images of the finite sets of integer cube indices in a box
about the cell, each of exactly one. The energy of Core `eq:cell-energy` is therefore the sum of
the affine Hessians over these lifts, less the coefficient times the Hessian of the action.

## Main definitions

* `CubeGrid.cellLifts`: the integer lifts, in a box about a cell, of the sets of cubes in `Q`.

## Main statements

* `CubeGrid.injOn_image_cellLifts`, `CubeGrid.image_cellLifts`: reduction modulo the number `m` of
  cubes is a bijection from the lifts in the box of radius `R` onto the sets of cubes in `Q ⊆ Q_c`,
  if `m / 4 ≤ R` and `2 R < m`.
* `RegularFamily.cellEnergy_eq_sub_action`: the counterterm of Core `eq:cell-energy`
  separated from the energy of the family.
* `RegularFamily.IsNearRegular.cellEnergy_eq_sum_affineCellTerm`: the energy as a sum over the
  lifts.

## References

* Supplement `lem:cell-identity`; Core `lem:cell-energy`, `eq:cell-energy`.
-/

@[expose] public section

open Finset Filter
open scoped Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean.WilsonLoop

open RetainedSmallField Blocks

/-! ### Integer lifts of sets of cubes -/

section Box

variable {m R : ℕ} {b : Fin 4 → ℤ}

/-- Reduction modulo `m` is injective on a box of side less than `m`. -/
theorem injOn_intCast_piFinset_Icc (hR : 2 * R < m) :
    Set.InjOn (fun (x : Fin 4 → ℤ) μ ↦ (x μ : ZMod m))
      (Fintype.piFinset fun μ ↦ Icc (b μ - R) (b μ + R) : Finset (Fin 4 → ℤ)) := by
  intro x hx y hy h
  funext μ
  have hx' := mem_Icc.mp (Fintype.mem_piFinset.mp (mem_coe.mp hx) μ)
  have hy' := mem_Icc.mp (Fintype.mem_piFinset.mp (mem_coe.mp hy) μ)
  have hd := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp (congrFun h μ)
  have h₀ := Int.eq_zero_of_abs_lt_dvd hd (abs_lt.mpr ⟨by omega, by omega⟩)
  omega

/-- A point within `R` of the image of `b` has a lift in the box of radius `R` about `b`. -/
theorem exists_intCast_eq_of_dinf_le [NeZero m] {y : Site m}
    (h : dinf y (fun μ ↦ (b μ : ZMod m)) ≤ R) :
    ∃ x ∈ Fintype.piFinset fun μ ↦ Icc (b μ - R) (b μ + R), (fun μ ↦ (x μ : ZMod m)) = y := by
  refine ⟨fun μ ↦ b μ + (y μ - b μ).valMinAbs, Fintype.mem_piFinset.mpr fun μ ↦ ?_, ?_⟩
  · have hμ : (y μ - b μ).valMinAbs.natAbs ≤ R := dinf_le_iff.mp h μ
    exact mem_Icc.mpr ⟨by omega, by omega⟩
  · funext μ
    simp

end Box

namespace CubeGrid

variable {n : ℕ} [NeZero n] {π : CubeGrid n} {b : Fin 4 → ℤ} {R : ℕ} {Q : Finset (Site n)}

/-- The integer lifts, in the box of radius `R` about the cell `b`, of the sets of cubes whose
sites lie in `Q` (Supplement, the proof of `lem:cell-identity`(iii)). -/
def cellLifts (π : CubeGrid n) (b : Fin 4 → ℤ) (R : ℕ) (Q : Finset (Site n)) :
    Finset (Finset (Fin 4 → ℤ)) :=
  (Fintype.piFinset fun μ ↦ Icc (b μ - R) (b μ + R)).powerset.filter fun X ↦
    π.unionSites (X.image fun x μ ↦ (x μ : ZMod π.num)) ⊆ Q

@[simp]
theorem mem_cellLifts {X : Finset (Fin 4 → ℤ)} :
    X ∈ π.cellLifts b R Q ↔ (X ⊆ Fintype.piFinset fun μ ↦ Icc (b μ - R) (b μ + R)) ∧
      π.unionSites (X.image fun x μ ↦ (x μ : ZMod π.num)) ⊆ Q := by
  rw [cellLifts, mem_filter, mem_powerset]

/-- A cube with its sites in the cube of half the side of the torus about the centre of the
cube `c` is at most a quarter of the period from `c`. -/
theorem dinf_le_of_unionSites_subset {Y : Finset π.Idx} {c y : π.Idx}
    (hY : π.unionSites Y ⊆ siteBox (π.centre c) (n / 4)) (hy : y ∈ Y) :
    dinf y c ≤ π.num / 4 := by
  have h := mem_siteBox.mp (hY (mem_unionSites.mpr ((cubeOf_centre y).symm ▸ hy)))
  rw [dinf_centre_centre, Nat.le_div_iff_mul_le four_pos, mul_assoc] at h
  exact (Nat.le_div_iff_mul_le four_pos).mpr
    (le_of_mul_le_mul_left (h.trans_eq π.side_mul_num.symm) π.side_pos)

/-- Distinct lifts in a box of side less than the period have distinct images. -/
theorem injOn_image_cellLifts (hR : 2 * R < π.num) :
    Set.InjOn (fun X : Finset (Fin 4 → ℤ) ↦ X.image fun x μ ↦ (x μ : ZMod π.num))
      (π.cellLifts b R Q) := by
  intro X hX X' hX' h
  have hi := injOn_intCast_piFinset_Icc (b := b) hR
  have hs := coe_subset.mpr (mem_cellLifts.mp (mem_coe.mp hX)).1
  have hs' := coe_subset.mpr (mem_cellLifts.mp (mem_coe.mp hX')).1
  refine coe_injective ((hi.image_eq_image_iff hs hs').mp ?_)
  rw [← coe_image, ← coe_image]
  exact congrArg _ h

/-- Every set of cubes with its sites in `Q`, a part of the cube of half the side of the torus
about the cell, has a lift in the box. -/
theorem image_cellLifts (hQ : Q ⊆ siteBox (π.centre fun μ ↦ b μ) (n / 4)) (hR : π.num / 4 ≤ R) :
    (π.cellLifts b R Q).image (fun X ↦ X.image fun x μ ↦ (x μ : ZMod π.num)) =
      univ.filter fun Y : Finset π.Idx ↦ π.unionSites Y ⊆ Q := by
  ext Y
  rw [mem_image, mem_filter]
  refine ⟨?_, fun ⟨_, hY⟩ ↦ ?_⟩
  · rintro ⟨X, hX, rfl⟩
    exact ⟨mem_univ _, (mem_cellLifts.mp hX).2⟩
  let X := (Fintype.piFinset fun μ ↦ Icc (b μ - R) (b μ + R)).filter
    fun x ↦ (fun μ ↦ (x μ : ZMod π.num)) ∈ Y
  have hX : X.image (fun x μ ↦ (x μ : ZMod π.num)) = Y := by
    ext y
    refine ⟨fun h ↦ ?_, fun hy ↦ ?_⟩
    · obtain ⟨x, hx, rfl⟩ := mem_image.mp h
      exact (mem_filter.mp hx).2
    · obtain ⟨x, hx, rfl⟩ := exists_intCast_eq_of_dinf_le
        ((dinf_le_of_unionSites_subset (hY.trans hQ) hy).trans hR)
      exact mem_image_of_mem _ (mem_filter.mpr ⟨hx, hy⟩)
  exact ⟨X, mem_cellLifts.mpr ⟨filter_subset _ _, hX.symm ▸ hY⟩, hX⟩

/-- A sum over the lifts is the sum over the sets of cubes with their sites in `Q`. -/
theorem sum_cellLifts {M : Type*} [AddCommMonoid M]
    (hQ : Q ⊆ siteBox (π.centre fun μ ↦ b μ) (n / 4)) (hR : π.num / 4 ≤ R)
    (hR' : 2 * R < π.num) (f : Finset π.Idx → M) :
    ∑ X ∈ π.cellLifts b R Q, f (X.image fun x μ ↦ (x μ : ZMod π.num)) =
      ∑ Y : Finset π.Idx with π.unionSites Y ⊆ Q, f Y := by
  rw [← image_cellLifts hQ hR, sum_image (injOn_image_cellLifts hR')]

end CubeGrid

variable {N : ℕ} {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- The sum of the affine cell terms over the lifts is the sum over the points `z` of the cell
and the domains `Y ∋ z` in `Q` on the torus (Supplement, the proof of `lem:cell-identity`(iii)). -/
theorem RegularFamily.sum_cellLifts_affineCellTerm {n : ℕ} [NeZero n] {π c : CubeGrid n}
    (E : RegularFamily N π c) (hG : G.LieInput) (a : ℝ) {b : Fin 4 → ℤ} (o : Fin 4 → ℤ)
    (F F' : Fin 4 → Fin 4 → Mat) {R : ℕ} {Q : Finset (Site n)}
    (hQ : Q ⊆ siteBox (π.centre fun μ ↦ b μ) (n / 4)) (hR : π.num / 4 ≤ R)
    (hR' : 2 * R < π.num) :
    ∑ X ∈ π.cellLifts b R Q, E.affineCellTerm hG a b o F F' X =
      ∑ z ∈ c.pointsIn (π.sites fun μ ↦ b μ), ∑ Y ∈ Cubes.domains π.num with
        z ∈ c.pointsIn (π.unionSites Y) ∧ π.unionSites Y ⊆ Q,
          E.mixedAffineForm hG a (fun μ ↦ o μ) F F' Y z := by
  unfold affineCellTerm
  rw [CubeGrid.sum_cellLifts hQ hR hR' fun Y ↦
    if Y ∈ Cubes.domains π.num ∧ (fun μ ↦ (b μ : ZMod π.num)) ∈ Y then
      ∑ z ∈ c.pointsIn (π.sites fun μ ↦ b μ), E.mixedAffineForm hG a (fun μ ↦ o μ) F F' Y z
    else 0, ← sum_filter, sum_comm]
  refine sum_congr rfl fun z hz ↦ sum_congr ?_ fun _ _ ↦ rfl
  have hb := CubeGrid.mem_sites.mp (CubeGrid.mem_pointsIn.mp hz)
  ext Y
  simp only [mem_filter, mem_univ, true_and, CubeGrid.mem_pointsIn, CubeGrid.mem_unionSites, hb]
  tauto

/-! ### The counterterm -/

namespace RegularFamily

variable [NeZero N] [CompactSpace G.carrier] [ConnectedSpace G.carrier] {C : CubeSystem}
  {P : PairSpaceParams N C G} {P₀ : DerivedConstants P.setting.hG C.L} {j : ℕ}
  {α₀ α₁ E₀ κ : ℝ}

/-- The pairs of the chart near `0` lie in the spaces of pairs of every set of cubes, for all
radii `α₀, α₁ > 0` (Core `lem:cell-smooth`, the radius of "The third order"). -/
theorem eventually_nearChart_mem_pairSpace (hP₀ : P₀.Good)
    (hP : P.setting.consts.SameNumbers P₀) (hL : 28 ≤ C.L) (hα₀ : 0 < α₀) (hα₁ : 0 < α₁)
    (hj : j ≤ C.k) (X : Finset (C.pi j hj).Idx) :
    ∀ᶠ v in 𝓝 (0 : NearForms C.size P.setting.hG),
      nearChart P.setting.hG (C.spacing 0 : ℂ) ((C.pi j hj).unionSites X) v ∈
        pairSpace P j ((C.pi j hj).unionSites X) α₀ α₁ α₀ := by
  obtain ⟨ρ, hρ, hm⟩ := exists_mem_pairSpace_of_isFieldOfSize hL hP₀ hα₀ hα₁
  exact IsRegular.eventually_nearChart_mem (S := C.toScales) (j := j) (β := P.βd)
    (D := fun X ↦ pairSpace P j ((C.pi j hj).unionSites X) α₀ α₁ α₀) hρ fun {v} hv ↦
      hm P rfl hP hj (fun i _ ↦ hv.fst_mem i.1 i.2) (fun _ ↦ rfl) hv.field
        (fun i ↦ hv.snd_mem i.val.1 i.val.2) hv.entry

omit [CompactSpace G.carrier] [ConnectedSpace G.carrier] in
/-- **The counterterm of the energy of a cell** (Core `eq:cell-energy`, Supplement
`lem:cell-identity`(ii)): at an antisymmetric curvature the energy with the coefficient `β` is that
with the coefficient zero less `β M⁴ a_j⁴ ∑_{μ<ν} tr F_{μν}²`, with the normalised trace, if the sum
of the cell is twice differentiable along the affine field. -/
theorem cellEnergy_eq_sub_action {hj : j ≤ C.k}
    {E : RegularFamily N (C.pi j hj) (C.cells j hj)} {hG : G.LieInput}
    (h32 : 32 * (C.pi j hj).side ≤ C.size) (β : ℝ) (Q : Finset (Site C.size))
    {b : (C.pi j hj).Idx} {o : Site C.size} (ho : o ∈ (C.pi j hj).sites b)
    {F : Fin 4 → Fin 4 → Mat} (hs : ∀ μ ν, F ν μ = -F μ ν)
    (hc : ContDiffAt ℝ 2 (fun s : ℝ ↦ E.cellSum (C.spacing 0) hG (0 : ℝ) Q ((C.pi j hj).sites b)
      (expMul (C.spacing 0 : ℂ) ((s : ℂ) • constCurvatureForm (C.spacing 0) o F) 1)) 0) :
    E.cellEnergy (C.spacing 0) hG β Q ((C.pi j hj).sites b) o F =
      E.cellEnergy (C.spacing 0) hG 0 Q ((C.pi j hj).sites b) o F -
        (β : ℂ) * ((C.M : ℂ) ^ 4 * (C.spacing j : ℂ) ^ 4 *
          ∑ μ : Fin 4, ∑ ν : Fin 4, if μ < ν then ntr (F μ ν * F μ ν) else 0) := by
  let U (s : ℝ) := expMul (C.spacing 0 : ℂ) ((s : ℂ) • constCurvatureForm (C.spacing 0) o F) 1
  let S := (C.cells j hj).pointsIn ((C.pi j hj).sites b)
  have hw (z) := iteratedDeriv_two_line (analyticAt_weightedAction_expMul_one
    ((C.cells j hj).hat z) (C.spacing 0 : ℂ)) (constCurvatureForm (C.spacing 0) o F)
  have hsum := iteratedDeriv_two_sum S fun z _ ↦ (hw z).1
  have hsplit : (fun s ↦ E.cellSum (C.spacing 0) hG β Q ((C.pi j hj).sites b) (U s)) =
      fun s ↦ E.cellSum (C.spacing 0) hG (0 : ℝ) Q ((C.pi j hj).sites b) (U s) -
        (β : ℂ) * ∑ z ∈ S, weightedAction ((C.cells j hj).hat z) (U s) := by
    funext s
    simp only [cellSum, sum_sub_distrib, mul_sum, Complex.ofReal_zero, zero_mul, sub_zero, S]
  have hact := sum_iteratedDeriv_weightedAction_constCurvatureForm
    (Nat.le_of_dvd (C.pi j hj).side_pos (CubeSystem.cells_side_dvd_pi hj)) b _
    (C.spacing_pos 0) o ho h32 F hs
  rw [CubeSystem.card_pointsIn_pi hj, Scales.cells_side] at hact
  unfold cellEnergy
  rw [hsplit, iteratedDeriv_fun_sub hc (contDiffAt_const.mul hsum.1),
    iteratedDeriv_const_mul_field, hsum.2, hact, Scales.spacing_eq_pow_mul j]
  push_cast
  ring

omit [CompactSpace G.carrier] [ConnectedSpace G.carrier] in
/-- **The energy of a cell on one torus as a sum over integer lifts** (Supplement, the proof of
`lem:cell-identity`(iii); Core `eq:cell-energy`): at a real antisymmetric curvature the energy is
the sum of the affine cell terms over the lifts of the domains in the cube of half the side of the
torus about the cell, less the coefficient times the Hessian of the action. The box of the lifts
has a radius `R` from a quarter of the number of cubes up to less than a half. The family is of
either kind (`RegularFamily.IsNearRegular`). -/
theorem IsNearRegular.cellEnergy_eq_sum_affineCellTerm {hj : j ≤ C.k}
    {E : RegularFamily N (C.pi j hj) (C.cells j hj)} {hG : G.LieInput}
    (hE : E.IsNearRegular hG (C.spacing 0 : ℂ)) (h32 : 32 * (C.pi j hj).side ≤ C.size)
    (β : ℝ) (b o : Fin 4 → ℤ) (ho : (fun μ ↦ ↑(o μ)) ∈ (C.pi j hj).sites (fun μ ↦ b μ)) {R : ℕ}
    (hR : (C.pi j hj).num / 4 ≤ R) (hR' : 2 * R < (C.pi j hj).num)
    {F : Fin 4 → Fin 4 → Mat} (hF : ∀ μ ν, F μ ν ∈ G.lie) (hs : ∀ μ ν, F ν μ = -F μ ν) :
    E.cellEnergy (C.spacing 0) hG β (siteBox ((C.pi j hj).centre fun μ ↦ b μ) (C.size / 4))
        ((C.pi j hj).sites fun μ ↦ b μ) (fun μ ↦ ↑(o μ)) F =
      ∑ X ∈ (C.pi j hj).cellLifts b R (siteBox ((C.pi j hj).centre fun μ ↦ b μ) (C.size / 4)),
        E.affineCellTerm hG (C.spacing 0) b o F F X -
      (β : ℂ) * ((C.M : ℂ) ^ 4 * (C.spacing j : ℂ) ^ 4 *
        ∑ μ : Fin 4, ∑ ν : Fin 4, if μ < ν then ntr (F μ ν * F μ ν) else 0) := by
  have h₀ : E.subAction ((0 : ℝ) : ℂ) = E := by simp [subAction]
  obtain ⟨hc, he⟩ := IsNearRegular.cellEnergy_eq_sum_affineForm (S := C.toScales) (β := 0)
    (by rwa [h₀]) (Nat.le_of_dvd (C.pi j hj).side_pos (CubeSystem.cells_side_dvd_pi hj)) h32 ho hF
  rw [cellEnergy_eq_sub_action h32 β _ ho hs hc, he,
    E.sum_cellLifts_affineCellTerm hG _ o F F Subset.rfl hR hR']
  simp only [h₀, mixedAffineForm_self]

/-- Special case of `RegularFamily.cellEnergy_eq_sub_action`. -/
theorem IsRegular.cellEnergy_eq_sub_action {hj : j ≤ C.k}
    {E : RegularFamily N (C.pi j hj) (C.cells j hj)}
    (hE : E.IsRegular G (fun X ↦ pairSpace P j ((C.pi j hj).unionSites X) α₀ α₁ α₀) E₀ κ)
    (hP₀ : P₀.Good) (hP : P.setting.consts.SameNumbers P₀) (hL : 28 ≤ C.L)
    (h32 : 32 * (C.pi j hj).side ≤ C.size) (hα₀ : 0 < α₀) (hα₁ : 0 < α₁) (β : ℝ)
    (Q : Finset (Site C.size)) {b : (C.pi j hj).Idx} {o : Site C.size}
    (ho : o ∈ (C.pi j hj).sites b) {F : Fin 4 → Fin 4 → Mat} (hF : ∀ μ ν, F μ ν ∈ G.lieC)
    (hs : ∀ μ ν, F ν μ = -F μ ν) :
    E.cellEnergy (C.spacing 0) P.setting.hG β Q ((C.pi j hj).sites b) o F =
      E.cellEnergy (C.spacing 0) P.setting.hG 0 Q ((C.pi j hj).sites b) o F -
        (β : ℂ) * ((C.M : ℂ) ^ 4 * (C.spacing j : ℂ) ^ 4 *
          ∑ μ : Fin 4, ∑ ν : Fin 4, if μ < ν then ntr (F μ ν * F μ ν) else 0) := by
  have hA (μ x) : constCurvatureForm (C.spacing 0) o F μ x ∈ G.lieC := by
    rw [constCurvatureForm_eq_linExp]
    exact linExp_crdAt_mem P.setting.hG
      (fun κ ↦ (G.lieCSubmodule P.setting.hG).smul_mem _ (hF κ μ)) x
  have hc := ((hE.analyticAt_cellSum_expMul hP₀ hP hL hα₀ hα₁ 0 Q ((C.pi j hj).sites b) hA
    ).contDiffAt (n := 2)).restrict_scalars ℝ
  rw [← Complex.ofReal_zero] at hc
  exact E.cellEnergy_eq_sub_action h32 β Q ho hs
    (hc.comp (0 : ℝ) Complex.ofRealCLM.contDiff.contDiffAt)

/-- Special case of `RegularFamily.IsNearRegular.cellEnergy_eq_sum_affineCellTerm`. -/
theorem cellEnergy_eq_sum_affineCellTerm (hsimple : G.IsSimple) (hL : 28 ≤ C.L)
    (hP₀ : P₀.Good) (hP : P.setting.consts.SameNumbers P₀) (hj : j ≤ C.k)
    (h32 : 32 * (C.pi j hj).side ≤ C.size)
    {E : RegularFamily N (C.pi j hj) (C.cells j hj)} (hα₀ : 0 < α₀) (hα₁ : 0 < α₁)
    (hE : E.IsRegular G (fun X ↦ pairSpace P j ((C.pi j hj).unionSites X) α₀ α₁ α₀) E₀ κ)
    (β : ℝ) (b o : Fin 4 → ℤ) (ho : (fun μ ↦ ↑(o μ)) ∈ (C.pi j hj).sites (fun μ ↦ b μ)) {R : ℕ}
    (hR : (C.pi j hj).num / 4 ≤ R) (hR' : 2 * R < (C.pi j hj).num)
    {F : Fin 4 → Fin 4 → Mat} (hF : ∀ μ ν, F μ ν ∈ G.lie) (hs : ∀ μ ν, F ν μ = -F μ ν) :
    E.cellEnergy (C.spacing 0) P.setting.hG β
        (siteBox ((C.pi j hj).centre fun μ ↦ b μ) (C.size / 4))
        ((C.pi j hj).sites fun μ ↦ b μ) (fun μ ↦ ↑(o μ)) F =
      ∑ X ∈ (C.pi j hj).cellLifts b R (siteBox ((C.pi j hj).centre fun μ ↦ b μ) (C.size / 4)),
        E.affineCellTerm P.setting.hG (C.spacing 0) b o F F X -
      (β : ℂ) * ((C.M : ℂ) ^ 4 * (C.spacing j : ℂ) ^ 4 *
        ∑ μ : Fin 4, ∑ ν : Fin 4, if μ < ν then ntr (F μ ν * F μ ν) else 0) :=
  (hE.isNearRegular hsimple (eventually_nearChart_mem_pairSpace hP₀ hP hL hα₀ hα₁ hj)
    ).cellEnergy_eq_sum_affineCellTerm h32 β b o ho hR hR' hF hs

end RegularFamily

end CoreLean.WilsonLoop
