module

public import CoreLean.CloseTransports
public import CoreLean.WilsonLoop.Core.AverageLift
public import CoreLean.WilsonLoop.Core.AveragePlaquettes
public import CoreLean.WilsonLoop.Core.BlockAverageLocality
public import CoreLean.WilsonLoop.Core.LabelShift

/-!
# The axial lift: a right inverse of the average, and the covariant difference

Let `X` be a gauge field of the lattice with `L n` sites per side, `L` odd, and `W = M(X)` its
average. The Supplement (`lem:average-lift`) lifts a form `Y` of the block lattice to the fine
lattice: `𝓛⁰Y` is `L Ad_{X_ax(c_-, z)}⁻¹ Y(c)` on the bonds `(z, z')` which cross the bond `c` of
the block lattice, and `0` on the bonds inside a block. With the endomorphisms `𝒯_c` of
`Core/AverageLift.lean`, the lift `𝓛 = 𝓛⁰𝒯⁻¹` is a right inverse of the linear part `Q^{pl}(X)` of
the average, and it commutes with the covariant differences up to the curvature: `𝒫 = D_X 𝓛 - 𝓛₂
D_W` is of the order of the plaquettes. In the comparison of two runs these maps carry the variation
of the action on the block lattice to the fine lattice (`lem:artefact-variation`).

## Main definitions

* `CoreLean.WilsonLoop.axialLift₀`, `CoreLean.WilsonLoop.axialLift`,
  `CoreLean.WilsonLoop.axialLift₂`: the maps `𝓛⁰`, `𝓛` and `𝓛₂`.
* `CoreLean.WilsonLoop.averageLiftConst`: the number `c_𝓛` of `lem:average-lift`.
* `CoreLean.WilsonLoop.IsCrossedBy`: the bonds of the block lattice crossed by the boundary of a
  plaquette of the fine lattice.

## Main statements

* `CoreLean.WilsonLoop.blockSite_add_unit`: a bond stays in a block or goes to the next one.
* `CoreLean.WilsonLoop.Qpl_axialLift₀`: `(Q^{pl}(X)𝓛⁰Y)(c) = 𝒯_c Y(c)`;
  `CoreLean.WilsonLoop.Qpl_axialLift_of_plaqBoundHS`: **`Q^{pl}(X)𝓛 = 1`**.
* `CoreLean.WilsonLoop.norm_curl_axialLift_sub_le`: **`‖(𝒫Y)(p)‖ ≤ 2¹⁶ L⁴ a⁻¹ α M`**, and
  `CoreLean.WilsonLoop.norm_curl_axialLift_blockAverage_sub_le` for `W = M(X)`;
  `CoreLean.WilsonLoop.curl_axialLift_eq_zero`: `(𝒫Y)(p) = 0` if `∂p` stays in the blocks.
* `CoreLean.WilsonLoop.mapsTo_axialFaceMean_lie_of_plaqBoundHS`,
  `CoreLean.WilsonLoop.axialLift_mem_lie_of_plaqBoundHS`: `𝒯_c` and `𝓛` preserve `𝔤`.

## Implementation notes

* The closed paths of the source are values in the axial gauge of the first block of the bond:
  `u(z) X(b) u(z')⁻¹` on a bond inside the two blocks (`HasPlaqBoundAt.norm_Ad_Ad_uG_sub_le`), and
  the comparison with the average on a bond which crosses
  (`IsSmallAt.norm_Ad_Ad_uG_cPlus_sub_le`).
* The general statements take `W` as a configuration equal to upstream's average `avgM` at the bonds
  crossed; the statement for the block average with values in `G` adds the condition that the loops
  lie in the ball of its radius, on which the two agree.
* The spacing of the block lattice is `a`, that of the fine lattice `a / L`.  The constants are
  absolute.

## References

* Supplement, `lem:average-lift`, `eq:lift-commutator`; Core, `def:differences`, `def:average`.
-/

@[expose] public section

open Matrix

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

variable {N n : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

open LatticePaths AxialReference RegularAverages RelativeAverage RetainedUnit

/-! ### The blocks of a site and of its neighbours -/

namespace WilsonLoop

section Blocks

variable [NeZero n] {L : ℕ} [NeZero (L * n)]

/-- Every site lies in the block of its image under the blocking. -/
theorem bm_blockSite (hL : Odd L) (hn : 2 ≤ n) (z : Site (L * n)) :
    Bm (scaleSite L (blockSite L n z)) (L / 2) z := by
  have hLn : 2 * L ≤ L * n := by nlinarith [hL.pos]
  obtain ⟨h, rfl⟩ := hL
  rw [show (2 * h + 1) / 2 = h by omega]
  set y := scaleSite (2 * h + 1) (blockSite (2 * h + 1) n z) with hy
  have h1 (σ : Fin 4) : Blocks.cd (z σ - y σ) ≤ h := by
    have := (cd_sub_blockCtr_le_iff_eq rfl (odd_two_mul_add_one h) (z σ) _).2
      (rfl : blockIdx (2 * h + 1) n (z σ) = blockSite (2 * h + 1) n z σ)
    rwa [show (2 * h + 1 - 1) / 2 = h by omega] at this
  have h2 : ofs y (fun σ ↦ (z σ - y σ).valMinAbs) = z := by
    funext σ
    simp [ofs]
  rw [← h2]
  refine bm_ofs (by omega) fun σ ↦ ?_
  have h3 := h1 σ
  rw [Blocks.cd] at h3
  omega

/-- **A bond stays in a block or goes to the next one**: the two cases, with the regions of the two
blocks of the bond from the block of `z`. -/
theorem blockSite_add_unit (hL : Odd L) (hn : 2 * L + 2 ≤ L * n) (z : Site (L * n)) (ν : Fin 4) :
    (blockSite L n (z + unit _ ν) = blockSite L n z ∧
        Bm (scaleSite L (blockSite L n z)) (L / 2) (z + unit _ ν)) ∨
      (blockSite L n (z + unit _ ν) = blockSite L n z + unit _ ν ∧
        Bp (scaleSite L (blockSite L n z)) (L / 2) ν (z + unit _ ν)) := by
  have hn2 : 1 < n := (Nat.lt_of_mul_lt_mul_left (a := L) (by omega) : 2 < n).le
  have hz := bm_blockSite hL hn2 z
  obtain ⟨h, rfl⟩ := hL
  rw [show (2 * h + 1) / 2 = h by omega] at hz ⊢
  set y := blockSite (2 * h + 1) n z
  have hr := StraightExtension.rep_succ (μ := ν) (by omega) (.inl hz) ν
  by_cases hc : rep (scaleSite (2 * h + 1) y) h z ν < h
  · have hb : Bm (scaleSite (2 * h + 1) y) h (z + unit _ ν) := fun σ ↦ by
      rw [hr, Pi.add_apply, Pi.single_apply]
      have := hz σ
      split_ifs with hσ
      · subst hσ; omega
      · omega
    exact .inl ⟨funext fun σ ↦ blockIdx_of_bm hb σ, hb⟩
  · have hb : Bp (scaleSite (2 * h + 1) y) h ν (z + unit _ ν) := fun σ ↦ by
      rw [hr, Pi.add_apply, Pi.single_apply]
      have := hz σ
      split_ifs with hσ
      · subst hσ; omega
      · exact ⟨fun _ ↦ by omega, fun h ↦ absurd h hσ⟩
    exact .inr ⟨funext fun σ ↦ blockIdx_of_bp hb σ, hb⟩

omit [NeZero n] [NeZero (L * n)] in
/-- Whether a bond in the direction `μ` crosses to the next block is read off its `μ`-coordinate:
it is the same for the parallel bond moved in another direction. -/
theorem blockSite_add_unit_add_unit_eq_iff {μ ν : Fin 4} (hμν : μ ≠ ν) (z : Site (L * n)) :
    blockSite L n (z + unit _ ν + unit _ μ) = blockSite L n (z + unit _ ν) ↔
      blockSite L n (z + unit _ μ) = blockSite L n z := by
  have h1 (w : Site (L * n)) : blockSite L n (w + unit _ μ) = blockSite L n w ↔
      blockIdx L n (w μ + 1) = blockIdx L n (w μ) := by
    refine ⟨fun h ↦ by simpa [blockSite, unit] using congrFun h μ, fun h ↦ funext fun σ ↦ ?_⟩
    by_cases hσ : σ = μ
    · subst hσ; simpa [blockSite, unit] using h
    · simp [blockSite, unit, Pi.single_eq_of_ne hσ]
  rw [h1, h1]
  simp [unit, Pi.single_eq_of_ne hμν]

end Blocks

/-! ### The axial lift of a form -/

section Lift

variable [NeZero n]

/-- **The axial lift `𝓛⁰Y`** of a form `Y` of the block lattice (Supplement, `lem:average-lift`): on
the bonds `(z, z')` of the fine lattice which cross from the block of `y` to the next one, `L
Ad_{X_ax(L y, z)}⁻¹ Y(c)` with the bond `c` of the block lattice from `y` in the same direction, and
`0` on the bonds with both ends in one block. -/
def axialLift₀ (L : ℕ) [NeZero (L * n)] (X : Config N (L * n)) :
    Form1 N n →ₗ[ℂ] Form1 N (L * n) where
  toFun Y ν z := if blockSite L n (z + unit _ ν) = blockSite L n z then 0 else
    (L : ℂ) • Ad (uG X (scaleSite L (blockSite L n z)) (L / 2) z)⁻¹ (Y ν (blockSite L n z))
  map_add' Y Y' := by
    funext ν z
    simp only [Pi.add_apply]
    split_ifs <;> simp [Ad_add]
  map_smul' c Y := by
    funext ν z
    simp only [Pi.smul_apply, RingHom.id_apply]
    split_ifs
    · rw [smul_zero]
    · rw [Ad_smul, smul_comm]

variable {L : ℕ} [NeZero (L * n)] {X : Config N (L * n)}

omit [NeZero n] in
/-- `𝓛⁰Y` vanishes on the bonds inside a block. -/
theorem axialLift₀_apply_of_eq (Y : Form1 N n) {ν : Fin 4} {z : Site (L * n)}
    (hz : blockSite L n (z + unit _ ν) = blockSite L n z) : axialLift₀ L X Y ν z = 0 :=
  ite_eq_left hz

omit [NeZero n] in
/-- `𝓛⁰Y` on a bond which crosses to the next block. -/
theorem axialLift₀_apply_of_ne (Y : Form1 N n) {ν : Fin 4} {z : Site (L * n)}
    (hz : blockSite L n (z + unit _ ν) ≠ blockSite L n z) : axialLift₀ L X Y ν z =
      (L : ℂ) • Ad (uG X (scaleSite L (blockSite L n z)) (L / 2) z)⁻¹ (Y ν (blockSite L n z)) :=
  ite_eq_right hz

/-- **On the two blocks of a bond the lift of a form is the lift of its value at the bond.** -/
theorem axialLift₀_apply_eq_axialFaceLift₀ (hL : Odd L) (hn : 2 * L + 2 ≤ L * n) (Y : Form1 N n)
    (μ : Fin 4) (y : Site n) {ν : Fin 4} {z : Site (L * n)}
    (hz : BoxBond (scaleSite L y) (L / 2) μ ν z) :
    axialLift₀ L X Y ν z = axialFaceLift₀ X (scaleSite L y) μ (L / 2) (Y μ y) ν z := by
  have hn2 : 1 < n := (Nat.lt_of_mul_lt_mul_left (a := L) (by omega) : 2 < n).le
  obtain ⟨h, rfl⟩ := hL
  rw [show (2 * h + 1) / 2 = h by omega] at hz ⊢
  have hn4 : 4 * h + 4 ≤ (2 * h + 1) * n := by omega
  rcases hz with ⟨hz1 | hz1, hz2 | hz2⟩
  · rw [axialLift₀_apply_of_eq, axialFaceLift₀_apply_of_not_cross _ _ fun h' ↦ disj hz2 h'.2]
    exact funext fun σ ↦ (blockIdx_of_bm hz2 σ).trans (blockIdx_of_bm hz1 σ).symm
  · obtain rfl := eq_of_bm_of_bp hn4 hz1 hz2
    have e1 : blockSite (2 * h + 1) n z = y := funext fun σ ↦ blockIdx_of_bm hz1 σ
    have e2 : blockSite (2 * h + 1) n (z + unit _ ν) = y + unit _ ν :=
      funext fun σ ↦ blockIdx_of_bp hz2 σ
    rw [axialLift₀_apply_of_ne _ (by rw [e1, e2]; exact add_unit_ne hn2 y ν), e1,
      axialFaceLift₀_apply_of_cross _ _ hz1 hz2, show (2 * h + 1) / 2 = h by omega]
  · exact absurd hz2 (not_bm_add_unit_of_bp hn4 hz1 ν)
  · rw [axialLift₀_apply_of_eq, axialFaceLift₀_apply_of_not_cross _ _ fun h' ↦ disj h'.1 hz1]
    exact funext fun σ ↦ (blockIdx_of_bp hz2 σ).trans (blockIdx_of_bp hz1 σ).symm

/-- **`(Q^{pl}(X)𝓛⁰Y)(c) = 𝒯_c Y(c)`** (Supplement, `lem:average-lift`(i)). -/
theorem Qpl_axialLift₀ (hL : Odd L) (hn : 2 * L + 2 ≤ L * n) (Y : Form1 N n) (μ : Fin 4)
    (y : Site n) : Qpl X (scaleSite L y) μ (L / 2) (axialLift₀ L X Y) =
      axialFaceMean X (scaleSite L y) μ (L / 2) (Y μ y) := by
  have hh : 4 * (L / 2) + 2 ≤ L * n := by omega
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · exact Subsingleton.elim _ _
  have : NeZero N := ⟨hN.ne'⟩
  have h1 := WalkFamilies.Qt_restrictC' hh X (scaleSite L y) μ
  refine (h1 _).trans (Eq.trans (congrArg _ ?_) (h1 _).symm)
  funext ν z
  simp only [restrictC]
  split_ifs with hz
  · exact axialLift₀_apply_eq_axialFaceLift₀ hL hn Y μ y hz
  · rfl

/-- **The right inverse `𝓛 = 𝓛⁰𝒯⁻¹`** (Supplement, `lem:average-lift`(ii)), with the inverse `0` at
the bonds where `𝒯_c` is not invertible. -/
def axialLift (L : ℕ) [NeZero (L * n)] (X : Config N (L * n)) (Y : Form1 N n) : Form1 N (L * n) :=
  axialLift₀ L X fun μ y ↦ Ring.inverse (axialFaceMean X (scaleSite L y) μ (L / 2)) (Y μ y)

/-- **`Q^{pl}(X)𝓛 = 1`** (Supplement, `lem:average-lift`(ii)) at a bond where `𝒯_c` is invertible,
as it is for a field with small plaquettes on the two blocks (`IsSmallAt.isUnit_axialFaceMean`). -/
theorem Qpl_axialLift (hL : Odd L) (hn : 2 * L + 2 ≤ L * n) (Y : Form1 N n) {μ : Fin 4}
    {y : Site n}
    (hu : IsUnit (axialFaceMean X (scaleSite L y) μ (L / 2))) :
    Qpl X (scaleSite L y) μ (L / 2) (axialLift L X Y) = Y μ y := by
  rw [axialLift, Qpl_axialLift₀ hL hn]
  exact congrArg (fun T : Mat →L[ℂ] Mat ↦ T (Y μ y)) (Ring.mul_inverse_cancel _ hu)

end Lift

/-! ### Closed paths in the two blocks of a bond -/

/-- A unitary matrix has norm at most `1`, also for `N = 0`. -/
theorem norm_le_one_of_isU {g : GLN} (hg : IsU g) : ‖(g : Mat)‖ ≤ 1 := by
  rw [← one_mul (g : Mat), CStarRing.norm_mul_mem_unitary (1 : Mat) hg]
  exact opNorm_one_le

/-- `‖Ad_g Z - Z‖ ≤ 2 ‖g - 1‖ ‖Z‖` for a unitary matrix `g`. -/
theorem norm_Ad_sub_le_of_isU {g : GLN} (hg : IsU g) (Z : Mat) :
    ‖Ad g Z - Z‖ ≤ 2 * ‖(g : Mat) - 1‖ * ‖Z‖ := by
  refine (norm_Ad_sub_le g Z).trans (mul_le_of_le_one_right (by positivity) ?_)
  exact norm_le_one_of_isU hg.inv

end WilsonLoop

namespace RelativeAverage

section Transports

open AverageHolo BlockPaths WilsonLoop

variable [NeZero n] {y : Site n} {μ : Fin 4} {h : ℕ} {U : Config N n} {α : ℝ}

/-- **The axial transports of the two ends of a bond in a block**: with `u(z) = U_ax(y, z)`,
`‖Ad_{U(b)} Ad_{u(z')}⁻¹ Z - Ad_{u(z)}⁻¹ Z‖ ≤ 8 L α ‖Z‖` for the bond `b = (z, z')` of the two
blocks of `c`; `u(z) U(b) u(z')⁻¹` is the value of `U` on a closed path (Supplement, the proof of
`lem:average-lift`(ii), the case that `p` is no corner plaquette). -/
theorem HasPlaqBoundAt.norm_Ad_Ad_uG_sub_le (H : HasPlaqBoundAt U y μ h α) {ν : Fin 4} {z : Site n}
    (hz : BoxBond y h μ ν z) (Z : Mat) :
    ‖Ad (U ν z) (Ad (uG U y h (z + unit n ν))⁻¹ Z) - Ad (uG U y h z)⁻¹ Z‖ ≤
      8 * (Lr h * α) * ‖Z‖ := by
  have hU := H.isGaugeField
  have hu (z : Site n) : IsU (uG U y h z) := hol_unitary' U hU _
  obtain ⟨W, hW, hWa⟩ := H.exists_eq_gauge_uG_and_norm_sub_one_le
  have h1 := hWa ν z
  rw [← hW ν z hz] at h1
  set g := U.gauge (uG U y h) ν z with hg
  have hgU : IsU g := ((hu z).mul (hU ν z)).mul (hu _).inv
  have e : Ad (U ν z) (Ad (uG U y h (z + unit n ν))⁻¹ Z) - Ad (uG U y h z)⁻¹ Z =
      Ad (uG U y h z)⁻¹ (Ad g Z - Z) := by
    rw [Ad_sub, ← Ad_mul, ← Ad_mul, hg, Config.gauge]
    simp only [mul_assoc, inv_mul_cancel_left]
  rw [e, SupportCont.opNorm_Ad_unitary (hu z).inv]
  refine (norm_Ad_sub_le_of_isU hgU Z).trans ?_
  exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg Z)

/-- The average in the axial gauge: `M(U)(c) = M(U^u)(c) u(c_+)`, and `M(U^u)(c)` and its inverse
are near `1`. -/
theorem IsSmallAt.avgM_eq_mul_uG (H : IsSmallAt U y μ h α) :
    ∃ M : GLN, avgM U y μ h = M * uG U y h (cPlus y μ h) ∧ ‖(M : Mat)‖ ≤ 101 / 100 ∧
      ‖((M⁻¹ : GLN) : Mat)‖ ≤ 101 / 100 ∧ ‖((M⁻¹ : GLN) : Mat) - 1‖ ≤ 162 * (Lr h ^ 2 * α) := by
  have hq : 0 ≤ Lr h ^ 2 * α := mul_nonneg (sq_nonneg _) H.nonneg
  have hs := H.small
  have h1 := H.norm_avgM_gauge_uG_sub_one_le
  have e := avgM_gauge U (uG U y h) y μ h
  rw [uG_base U H.le_sites, one_mul] at e
  set M := avgM (U.gauge (uG U y h)) y μ h
  have h2 := norm_inv_le_of_near_one (a := 1 / 101) (by norm_num) (h1.trans (by linarith))
  have h3 : ‖((M⁻¹ : GLN) : Mat)‖ ≤ 101 / 100 := h2.trans_eq (by norm_num)
  refine ⟨M, by rw [e, inv_mul_cancel_right], ?_, h3, ?_⟩
  · have h4 := norm_add_le ((M : Mat) - 1) 1
    rw [sub_add_cancel] at h4
    linarith [opNorm_one_le (N := N)]
  · have e1 : ((M⁻¹ : GLN) : Mat) - 1 = -((M⁻¹ : GLN) * ((M : Mat) - 1)) := by
      rw [mul_sub, Units.inv_mul, mul_one, neg_sub]
    rw [e1, norm_neg]
    calc _ ≤ ‖((M⁻¹ : GLN) : Mat)‖ * ‖(M : Mat) - 1‖ := norm_mul_le _ _
      _ ≤ 101 / 100 * (160 * (Lr h ^ 2 * α)) := by gcongr
      _ ≤ 162 * (Lr h ^ 2 * α) := by linarith

/-- `‖Ad_{M(U)(c)} Z‖ ≤ (11/10) ‖Z‖` for a gauge field `U` with small plaquettes. -/
theorem IsSmallAt.norm_Ad_avgM_le (H : IsSmallAt U y μ h α) (Z : Mat) :
    ‖Ad (avgM U y μ h) Z‖ ≤ 11 / 10 * ‖Z‖ := by
  obtain ⟨M, hM, h1, h2, -⟩ := H.avgM_eq_mul_uG
  rw [hM, Ad_mul]
  have h3 := SupportCont.opNorm_Ad_unitary (hol_unitary' U H.isGaugeField
    (stair y (rep y h (cPlus y μ h)) [0, 1, 2, 3] 0)) Z
  set Z' := Ad (uG U y h (cPlus y μ h)) Z
  replace h3 : ‖Z'‖ = ‖Z‖ := h3
  rw [Ad]
  calc _ ≤ ‖(M : Mat)‖ * ‖Z'‖ * ‖((M⁻¹ : GLN) : Mat)‖ :=
        (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
    _ ≤ 101 / 100 * ‖Z'‖ * (101 / 100) := by gcongr
    _ ≤ 11 / 10 * ‖Z‖ := by rw [h3]; linarith [norm_nonneg Z]

/-- **The axial transport of the second block in the axial gauge of the first**: for `z'` in the
block of `c_+`, `‖u(c_+) U_ax(c_+, z') u(z')⁻¹ - 1‖ ≤ 8 L² α` with `u(z) = U_ax(c_-, z)`: it is the
value of `U^u` on a path of at most `4h` bonds of `B(c_+)`. -/
theorem HasPlaqBoundAt.norm_uG_cPlus_sub_one_le (H : HasPlaqBoundAt U y μ h α) {z' : Site n}
    (hz' : Bm (cPlus y μ h) h z') :
    ‖((uG U y h (cPlus y μ h) * uG U (cPlus y μ h) h z' * (uG U y h z')⁻¹ : GLN) : Mat) - 1‖ ≤
      8 * (Lr h ^ 2 * α) := by
  have hL := Lr_pos h
  have hn := H.le_sites
  have hU := H.isGaugeField
  have hα := H.nonneg
  set γ := stair (cPlus y μ h) (rep (cPlus y μ h) h z') [0, 1, 2, 3] 0 with hγ
  have hc := chain_endpt_stair (cPlus y μ h) (rep (cPlus y μ h) h z') [0, 1, 2, 3] 0
  rw [ofs_zero, zero_add, offs_perm _ (List.Perm.refl _), StraightExtension.ofs_rep, ← hγ] at hc
  have e := RegularAverages.hol_gauge U (uG U y h) γ _ hc.1
  rw [hc.2] at e
  change ‖((uG U y h (cPlus y μ h) * U.hol γ * (uG U y h z')⁻¹ : GLN) : Mat) - 1‖ ≤ _
  rw [← e]
  have hu (z : Site n) : IsU (uG U y h z) := hol_unitary' U hU _
  have hV : (U.gauge (uG U y h)).IsGaugeField := fun ν z ↦ ((hu z).mul (hU ν z)).mul (hu _).inv
  obtain ⟨W, hW, hWa⟩ := H.exists_eq_gauge_uG_and_norm_sub_one_le
  have hpos {ν : Fin 4} {z : Site n} (h1 : Bm (cPlus y μ h) h z)
      (h2 : Bm (cPlus y μ h) h (z + unit n ν)) :
      ‖(U.gauge (uG U y h) ν z : Mat) - 1‖ ≤ 4 * Lr h * α := by
    rw [hW ν z ⟨.inr (bp_of_bm_plus (by omega) h1), .inr (bp_of_bm_plus (by omega) h2)⟩]
    exact hWa ν z
  have h1 := LatticeKappa.hol_ratio hV (fun _ _ ↦ by simp [oneC]) (V0 := oneC) γ
    (α := 4 * Lr h * α) fun t ht ↦ by
      obtain ⟨h1, h2⟩ := stair_in_block (by omega) hz' _ (by decide) t ht
      have h3 : (oneC (N := N) (n := n)).val t = 1 := by simpa [Config.hol] using hol_oneC [t]
      rw [h3, _root_.inv_one, mul_one]
      obtain ⟨z, ν, b⟩ := t
      cases b
      · change ‖(((U.gauge (uG U y h) ν (z - unit n ν))⁻¹ : GLN) : Mat) - 1‖ ≤ _
        rw [norm_inv_sub_one (hV _ _)]
        exact hpos (by simpa [Bond.plus] using h2) (by simpa using h1)
      · exact hpos h1 h2
  rw [hol_oneC, _root_.inv_one, mul_one] at h1
  have h2 : (γ.length : ℝ) ≤ 2 * Lr h := by
    have h3 := BlockHolonomies.length_stair_le (cPlus y μ h) hz' (List.Perm.refl [0, 1, 2, 3])
    have h4 : γ.length ≤ 2 * (2 * h + 1) := h3.trans (by omega)
    exact_mod_cast h4
  refine h1.trans ((mul_le_mul_of_nonneg_right h2 (by positivity)).trans_eq (by ring))

/-- **The axial transports of the two ends of a bond which crosses from `B(c_-)` to `B(c_+)`,
compared with the average** (Supplement, the proof of `lem:average-lift`(ii), the bound of
`Ad_{H₁₂} - Ad_{W(c₁)}`): for `z ∈ B(c_-)`, `z' = z + e_μ ∈ B(c_+)`,
`‖Ad_{U(z, z')} Ad_{U_ax(c_+, z')}⁻¹ Z - Ad_{U_ax(c_-, z)}⁻¹ Ad_{M(U)(c)} Z‖ ≤ 2⁹ L² α ‖Z‖`. -/
theorem IsSmallAt.norm_Ad_Ad_uG_cPlus_sub_le (H : IsSmallAt U y μ h α) {z : Site n}
    (hz : Bm y h z) (hz' : Bm (cPlus y μ h) h (z + unit n μ)) (Z : Mat) :
    ‖Ad (U μ z) (Ad (uG U (cPlus y μ h) h (z + unit n μ))⁻¹ Z) -
        Ad (uG U y h z)⁻¹ (Ad (avgM U y μ h) Z)‖ ≤ 2 ^ 9 * (Lr h ^ 2 * α) * ‖Z‖ := by
  have hn := H.le_sites
  have hU := H.isGaugeField
  have hα := H.nonneg
  have hu (z : Site n) : IsU (uG U y h z) := hol_unitary' U hU _
  have hL1 : (1 : ℝ) ≤ Lr h := by exact_mod_cast (by omega : 1 ≤ 2 * h + 1)
  have hq : 0 ≤ Lr h ^ 2 * α := by positivity
  have hLα : Lr h * α ≤ Lr h ^ 2 * α := mul_le_mul_of_nonneg_right (by nlinarith) hα
  obtain ⟨M, hM, hM1, hM2, hM3⟩ := H.avgM_eq_mul_uG
  have hT := H.norm_uG_cPlus_sub_one_le hz'
  obtain ⟨W, hW, hWa⟩ := H.exists_eq_gauge_uG_and_norm_sub_one_le
  have hg := hWa μ z
  rw [← hW μ z ⟨.inl hz, .inr (bp_of_bm_plus (by omega) hz')⟩] at hg
  set z' := z + unit n μ
  set τ := uG U (cPlus y μ h) h z'
  have hτ : IsU τ := hol_unitary' U hU _
  set g := U.gauge (uG U y h) μ z with hgdef
  set T : GLN := uG U y h (cPlus y μ h) * τ * (uG U y h z')⁻¹ with hTdef
  have hgU : IsU g := ((hu z).mul (hU μ z)).mul (hu _).inv
  have hTU : IsU T := ((hu _).mul hτ).mul (hu _).inv
  set w := avgM U y μ h
  -- `q = u(z) U(z, z') τ⁻¹ M(U)(c)⁻¹`
  set q : GLN := g * T⁻¹ * M⁻¹ with hq'
  have e : Ad (U μ z) (Ad τ⁻¹ Z) - Ad (uG U y h z)⁻¹ (Ad w Z) =
      Ad (uG U y h z)⁻¹ (Ad q (Ad w Z) - Ad w Z) := by
    have e1 : U μ z * τ⁻¹ = (uG U y h z)⁻¹ * (q * w) := by
      have e2 : g = uG U y h z * U μ z * (uG U y h z')⁻¹ := rfl
      rw [hq', hM, hTdef, e2]
      group
    rw [Ad_sub, ← Ad_mul, ← Ad_mul q, ← Ad_mul _ (q * w), e1]
  have hq1 : ‖(q : Mat) - 1‖ ≤ 174 * (Lr h ^ 2 * α) := by
    have e1 : (q : Mat) - 1 = ((g * T⁻¹ : GLN) : Mat) * ((M⁻¹ : GLN) - 1) +
        ((g : Mat) * ((T⁻¹ : GLN) - 1) + ((g : Mat) - 1)) := by
      simp only [hq', Units.val_mul]
      noncomm_ring
    rw [e1]
    refine (norm_add_le _ _).trans ((add_le_add ((norm_mul_le _ _).trans (mul_le_of_le_one_left
      (norm_nonneg _) (norm_le_one_of_isU (hgU.mul hTU.inv)))) ((norm_add_le _ _).trans
        (add_le_add ((norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _)
          (norm_le_one_of_isU hgU))) le_rfl))).trans ?_)
    rw [norm_inv_sub_one hTU]
    linarith
  have hq2 : ‖((q⁻¹ : GLN) : Mat)‖ ≤ 101 / 100 := by
    have e1 : q⁻¹ = M * (g * T⁻¹)⁻¹ := by rw [hq']; group
    rw [e1, Units.val_mul]
    exact (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _)
      (norm_le_one_of_isU (hgU.mul hTU.inv).inv)).trans hM1)
  have hw := H.norm_Ad_avgM_le Z
  rw [e, SupportCont.opNorm_Ad_unitary (hu z).inv]
  refine (norm_Ad_sub_le q _).trans ?_
  calc _ ≤ 2 * (174 * (Lr h ^ 2 * α)) * (11 / 10 * ‖Z‖) * (101 / 100) := by gcongr
    _ ≤ 2 ^ 9 * (Lr h ^ 2 * α) * ‖Z‖ := by nlinarith [mul_nonneg hq (norm_nonneg Z)]

end Transports

end RelativeAverage

namespace WilsonLoop

/-! ### The commutator with the covariant difference -/

section Commutator

variable [NeZero n]

/-- **The lift `𝓛₂Z`** of a `2`-form `Z` of the block lattice (Supplement, `lem:average-lift`(ii)):
at a corner plaquette `p_{μν}(x)` of the plaquette `p_{μν}(y)` of the block lattice, one both of
whose bonds at `x`, in the block of `y`, cross to the next block, `L² Ad_{X_ax(L y, x)}⁻¹
Z(p_{μν}(y))`, and `0` at the other plaquettes. -/
def axialLift₂ (L : ℕ) [NeZero (L * n)] (X : Config N (L * n)) :
    Form2 N n →ₗ[ℂ] Form2 N (L * n) where
  toFun Z μ ν x := if blockSite L n (x + unit _ μ) = blockSite L n x ∨
      blockSite L n (x + unit _ ν) = blockSite L n x then 0 else
    ((L : ℂ) ^ 2) • Ad (uG X (scaleSite L (blockSite L n x)) (L / 2) x)⁻¹ (Z μ ν (blockSite L n x))
  map_add' Z Z' := by
    funext μ ν x
    simp only [Pi.add_apply]
    split_ifs <;> simp [Ad_add]
  map_smul' c Z := by
    funext μ ν x
    simp only [Pi.smul_apply, RingHom.id_apply]
    split_ifs
    · rw [smul_zero]
    · rw [Ad_smul, smul_comm]

/-- **The bonds of the block lattice crossed by the boundary of a plaquette** `p_{μν}(x)` of the
fine lattice: the bond from `y` in the direction `ρ` is crossed if one of the four bonds of `∂p` has
the direction `ρ` and goes from the block of `y` to the next block. -/
def IsCrossedBy (L : ℕ) (μ ν : Fin 4) (x : Site (L * n)) (ρ : Fin 4) (y : Site n) : Prop :=
  ∃ z, (ρ = μ ∧ (z = x ∨ z = x + unit _ ν) ∨ ρ = ν ∧ (z = x ∨ z = x + unit _ μ)) ∧
    blockSite L n z = y ∧ blockSite L n (z + unit _ ρ) ≠ blockSite L n z

omit [NeZero n] in
theorem IsCrossedBy.swap {L : ℕ} {μ ν : Fin 4} {x : Site (L * n)} {ρ : Fin 4} {y : Site n}
    (h : IsCrossedBy L μ ν x ρ y) : IsCrossedBy L ν μ x ρ y :=
  let ⟨z, h1, h2⟩ := h; ⟨z, h1.symm, h2⟩

variable {L : ℕ} [NeZero (L * n)] {X : Config N (L * n)} {α M : ℝ}

/-- One of the two differences of `D_X 𝓛Y - 𝓛₂ D_W Y` at a plaquette (Supplement, the proof of
`lem:average-lift`(ii)), without the powers of the spacing: the covariant difference in the
direction `μ` of the component `ν`. -/
theorem norm_diff_axialLift_sub_le (hL : Odd L) (hn : 2 * L + 2 ≤ L * n) (hX : X.IsGaugeField)
    (hα : 0 ≤ α) (hs : 2 ^ 14 * ((L : ℝ) ^ 2 * α) ≤ 1) (hM : 0 ≤ M) {Y : Form1 N n} {W : Config N n}
    {μ ν : Fin 4} (hμν : μ ≠ ν) {x : Site (L * n)}
    (hP : ∀ ρ y, IsCrossedBy L μ ν x ρ y →
      PlaqBound X (boxR (scaleSite L y) (loD (L / 2)) (hiD (L / 2) ρ ρ)) α)
    (hY : ∀ ρ y, IsCrossedBy L μ ν x ρ y → ‖Y ρ y‖ ≤ M)
    (hW : ∀ ρ y, IsCrossedBy L μ ν x ρ y → W ρ y = avgM X (scaleSite L y) ρ (L / 2)) :
    ‖(Ad (X μ x) (axialLift L X Y ν (x + unit _ μ)) - axialLift L X Y ν x) -
        (if blockSite L n (x + unit _ μ) = blockSite L n x ∨
            blockSite L n (x + unit _ ν) = blockSite L n x then 0 else
          (L : ℂ) • Ad (uG X (scaleSite L (blockSite L n x)) (L / 2) x)⁻¹
            (Ad (W μ (blockSite L n x)) (Y ν (blockSite L n x + unit _ μ)) -
              Y ν (blockSite L n x)))‖ ≤ 2 ^ 15 * ((L : ℝ) ^ 3 * α) * M := by
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast hL.pos
  have hLr : Lr (L / 2) = L := by rw [Lr, Nat.two_mul_div_two_add_one_of_odd hL]
  have hn4 : 4 * (L / 2) + 4 ≤ L * n := by
    have := Nat.two_mul_div_two_add_one_of_odd hL
    omega
  have hn2 : 1 < n := (Nat.lt_of_mul_lt_mul_left (a := L) (by omega) : 2 < n).le
  by_cases hν : blockSite L n (x + unit _ ν) = blockSite L n x
  · rw [ite_eq_left (.inr hν), axialLift, axialLift₀_apply_of_eq _ hν,
      axialLift₀_apply_of_eq _ ((blockSite_add_unit_add_unit_eq_iff hμν.symm x).2 hν)]
    simp only [Ad, mul_zero, zero_mul, sub_zero, norm_zero]
    positivity
  have hν' := mt (blockSite_add_unit_add_unit_eq_iff hμν.symm x).1 hν
  obtain ⟨Y', hY'⟩ : ∃ Y' : Form1 N n, Y' = fun μ y ↦
    Ring.inverse (axialFaceMean X (scaleSite L y) μ (L / 2)) (Y μ y) := ⟨_, rfl⟩
  rw [axialLift, ← hY', axialLift₀_apply_of_ne _ hν, axialLift₀_apply_of_ne _ hν']
  have hS {ρ : Fin 4} {y : Site n} (hc : IsCrossedBy L μ ν x ρ y) :
      IsSmallAt X (scaleSite L y) ρ (L / 2) α := ⟨⟨hn4, hX, hα, hP ρ y hc⟩, by rwa [hLr]⟩
  have hY1 {ρ : Fin 4} {y : Site n} (hc : IsCrossedBy L μ ν x ρ y) : ‖Y' ρ y‖ ≤ 2 * M := by
    rw [hY']
    exact ((hS hc).norm_inverse_axialFaceMean_le _).trans
      (by linarith [hY ρ y hc])
  have hY2 {ρ : Fin 4} {y : Site n} (hc : IsCrossedBy L μ ν x ρ y) :
      ‖Y' ρ y - Y ρ y‖ ≤ 2 ^ 13 * ((L : ℝ) ^ 2 * α) * M := by
    rw [hY']
    refine ((hS hc).norm_inverse_axialFaceMean_sub_le _).trans ?_
    rw [hLr]
    exact mul_le_mul_of_nonneg_left (hY ρ y hc) (by positivity)
  have hcν : IsCrossedBy L μ ν x ν (blockSite L n x) := ⟨x, .inr ⟨rfl, .inl rfl⟩, rfl, hν⟩
  have hcν' : IsCrossedBy L μ ν x ν (blockSite L n (x + unit _ μ)) :=
    ⟨x + unit _ μ, .inr ⟨rfl, .inr rfl⟩, rfl, hν'⟩
  have hx := bm_blockSite hL hn2 x
  rw [Ad_smul]
  rcases blockSite_add_unit hL hn x μ with ⟨hμ, hxμ⟩ | ⟨hμ, hxμ⟩
  · -- the bonds in the direction `μ` stay in the blocks: `p` is no corner plaquette
    rw [ite_eq_left (.inl hμ), sub_zero, hμ, ← smul_sub, norm_smul, Complex.norm_natCast]
    have h1 := (hS hcν).norm_Ad_Ad_uG_sub_le (ν := μ) ⟨.inl hx, .inl hxμ⟩
      (Y' ν (blockSite L n x))
    rw [hLr] at h1
    calc _ ≤ (L : ℝ) * (8 * (L * α) * (2 * M)) := by
          refine mul_le_mul_of_nonneg_left (h1.trans ?_) (by positivity)
          exact mul_le_mul_of_nonneg_left (hY1 hcν) (by positivity)
      _ = 16 * ((L : ℝ) ^ 2 * α * M) := by ring
      _ ≤ 16 * ((L : ℝ) ^ 3 * α * M) := by gcongr; norm_num
      _ ≤ _ := by linarith [show 0 ≤ (L : ℝ) ^ 3 * α * M by positivity]
  · -- `p` is a corner plaquette
    have hμ0 : blockSite L n (x + unit _ μ) ≠ blockSite L n x := hμ ▸ add_unit_ne hn2 _ _
    have hcμ : IsCrossedBy L μ ν x μ (blockSite L n x) := ⟨x, .inl ⟨rfl, .inl rfl⟩, rfl, hμ0⟩
    have hx' := bm_blockSite hL hn2 (x + unit _ μ)
    have hc : scaleSite L (blockSite L n x + unit _ μ) =
        cPlus (scaleSite L (blockSite L n x)) μ (L / 2) := by
      rw [scaleSite_add_unit, cPlus, Nat.two_mul_div_two_add_one_of_odd hL]
    rw [hμ] at hx' hcν'
    rw [ite_eq_right (not_or.2 ⟨hμ0, hν⟩), hμ, hW _ _ hcμ]
    rw [hc] at hx' ⊢
    have h1 := (hS hcμ).norm_Ad_Ad_uG_cPlus_sub_le hx hx'
      (Y' ν (blockSite L n x + unit _ μ))
    have h2 := (hS hcμ).norm_Ad_avgM_le
      (Y' ν (blockSite L n x + unit _ μ) - Y ν (blockSite L n x + unit _ μ))
    rw [hLr] at h1
    set w := avgM X (scaleSite L (blockSite L n x)) μ (L / 2)
    set τ := uG X (scaleSite L (blockSite L n x)) (L / 2) x
    have hτ : IsU τ := hol_unitary' X hX _
    set Z₁ := Y ν (blockSite L n x + unit _ μ)
    set Z₁' := Y' ν (blockSite L n x + unit _ μ)
    set Z₀ := Y ν (blockSite L n x)
    set Z₀' := Y' ν (blockSite L n x)
    set A := Ad (X μ x) (Ad (uG X (cPlus (scaleSite L (blockSite L n x)) μ (L / 2)) (L / 2)
      (x + unit _ μ))⁻¹ Z₁')
    have e : (L : ℂ) • A - (L : ℂ) • Ad τ⁻¹ Z₀' - (L : ℂ) • Ad τ⁻¹ (Ad w Z₁ - Z₀) =
        (L : ℂ) • ((A - Ad τ⁻¹ (Ad w Z₁')) + (Ad τ⁻¹ (Ad w (Z₁' - Z₁)) - Ad τ⁻¹ (Z₀' - Z₀))) := by
      simp only [Ad_sub]
      module
    rw [e, norm_smul, Complex.norm_natCast]
    have hq : 0 ≤ (L : ℝ) ^ 2 * α * M := by positivity
    have h3 : ‖A - Ad τ⁻¹ (Ad w Z₁')‖ ≤ 2 ^ 9 * ((L : ℝ) ^ 2 * α) * (2 * M) :=
      h1.trans (mul_le_mul_of_nonneg_left (hY1 hcν') (by positivity))
    have h4 : ‖Ad τ⁻¹ (Ad w (Z₁' - Z₁))‖ ≤ 11 / 10 * (2 ^ 13 * ((L : ℝ) ^ 2 * α) * M) := by
      rw [SupportCont.opNorm_Ad_unitary hτ.inv]
      exact h2.trans (mul_le_mul_of_nonneg_left (hY2 hcν') (by norm_num))
    have h5 : ‖Ad τ⁻¹ (Z₀' - Z₀)‖ ≤ 2 ^ 13 * ((L : ℝ) ^ 2 * α) * M := by
      rw [SupportCont.opNorm_Ad_unitary hτ.inv]
      exact hY2 hcν
    calc _ ≤ (L : ℝ) * (2 ^ 15 * ((L : ℝ) ^ 2 * α * M)) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          refine (norm_add_le _ _).trans ((add_le_add h3 ((norm_sub_le _ _).trans
            (add_le_add h4 h5))).trans ?_)
          linarith
      _ = _ := by ring

/-- **`𝓛` commutes with the covariant differences up to the curvature** (Supplement,
`lem:average-lift`(ii), `eq:lift-commutator`): there `𝒫 = D_X 𝓛 - 𝓛₂ D_W`, `W = M(X)`, satisfies
`‖(𝒫Y)(p)‖ ≤ 2¹⁶ L⁴ a₀⁻¹ α M` at a plaquette `p` of the fine lattice, if the plaquettes of `X` on
the blocks of the at most four bonds `c` crossed by `∂p` are within `α` of `1`, `2¹⁴ L² α ≤ 1`, and
`‖Y(c)‖ ≤ M` for these bonds. If no bond of `∂p` crosses, `M = 0` is allowed and `(𝒫Y)(p) = 0`
(`curl_axialLift_eq_zero`). The spacing `a` is that of the block lattice. -/
theorem norm_curl_axialLift_sub_le (hL : Odd L) (hn : 2 * L + 2 ≤ L * n) (hX : X.IsGaugeField)
    (hα : 0 ≤ α) (hs : 2 ^ 14 * ((L : ℝ) ^ 2 * α) ≤ 1) (hM : 0 ≤ M) (a : ℂ) {Y : Form1 N n}
    {W : Config N n} {μ ν : Fin 4} {x : Site (L * n)}
    (hP : ∀ ρ y, IsCrossedBy L μ ν x ρ y →
      PlaqBound X (boxR (scaleSite L y) (loD (L / 2)) (hiD (L / 2) ρ ρ)) α)
    (hY : ∀ ρ y, IsCrossedBy L μ ν x ρ y → ‖Y ρ y‖ ≤ M)
    (hW : ∀ ρ y, IsCrossedBy L μ ν x ρ y → W ρ y = avgM X (scaleSite L y) ρ (L / 2)) :
    ‖D1 (a / L) X (axialLift L X Y) μ ν x - axialLift₂ L X (D1 a W Y) μ ν x‖ ≤
      2 ^ 16 * (L : ℝ) ^ 4 * ‖a‖⁻¹ * α * M := by
  rcases eq_or_ne μ ν with rfl | hμν
  · have h1 : D1 a W Y μ μ = 0 := funext fun y ↦ sub_self _
    have h2 : axialLift₂ L X (D1 a W Y) μ μ x = 0 := by
      change ite _ _ _ = _
      rw [h1]
      simp [Ad]
    rw [h2, D1, sub_self, sub_zero, norm_zero]
    positivity
  have h1 := norm_diff_axialLift_sub_le hL hn hX hα hs hM hμν hP hY hW
  have h2 := norm_diff_axialLift_sub_le hL hn hX hα hs hM hμν.symm (fun ρ y h ↦ hP ρ y h.swap)
    (fun ρ y h ↦ hY ρ y h.swap) (fun ρ y h ↦ hW ρ y h.swap)
  have hL0 : (L : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hL.pos.ne'
  have ha : (a / L)⁻¹ = (L : ℂ) * a⁻¹ := by rw [inv_div, div_eq_mul_inv]
  set τ := uG X (scaleSite L (blockSite L n x)) (L / 2) x
  have e : D1 (a / L) X (axialLift L X Y) μ ν x - axialLift₂ L X (D1 a W Y) μ ν x =
      ((L : ℂ) * a⁻¹) • (((Ad (X μ x) (axialLift L X Y ν (x + unit _ μ)) - axialLift L X Y ν x) -
        (if blockSite L n (x + unit _ μ) = blockSite L n x ∨
            blockSite L n (x + unit _ ν) = blockSite L n x then 0 else
          (L : ℂ) • Ad τ⁻¹ (Ad (W μ (blockSite L n x)) (Y ν (blockSite L n x + unit _ μ)) -
              Y ν (blockSite L n x)))) -
        ((Ad (X ν x) (axialLift L X Y μ (x + unit _ ν)) - axialLift L X Y μ x) -
        (if blockSite L n (x + unit _ ν) = blockSite L n x ∨
            blockSite L n (x + unit _ μ) = blockSite L n x then 0 else
          (L : ℂ) • Ad τ⁻¹ (Ad (W ν (blockSite L n x)) (Y μ (blockSite L n x + unit _ ν)) -
              Y μ (blockSite L n x))))) := by
    change _ - ite _ _ _ = _
    simp only [D1, Dfw, ha, or_comm (a := blockSite L n (x + unit _ ν) = blockSite L n x)]
    split_ifs
    · simp only [sub_zero, smul_sub]
    · simp only [Ad_sub, Ad_smul, smul_sub, smul_smul]
      module
  rw [e, norm_smul, norm_mul, norm_inv, Complex.norm_natCast]
  calc _ ≤ (L : ℝ) * ‖a‖⁻¹ * (2 ^ 15 * ((L : ℝ) ^ 3 * α) * M + 2 ^ 15 * ((L : ℝ) ^ 3 * α) * M) := by
        gcongr
        exact (norm_sub_le _ _).trans (add_le_add h1 h2)
    _ = _ := by ring

omit [NeZero n] in
/-- **`(𝒫Y)(p) = 0` if no bond of `∂p` crosses to another block** (Supplement,
`lem:average-lift`(ii)). -/
theorem curl_axialLift_eq_zero (a : ℂ) (Y : Form1 N n) (W : Config N n) {μ ν : Fin 4}
    {x : Site (L * n)} (h : ∀ ρ y, ¬ IsCrossedBy L μ ν x ρ y) :
    D1 (a / L) X (axialLift L X Y) μ ν x - axialLift₂ L X (D1 a W Y) μ ν x = 0 := by
  have hc {ρ : Fin 4} {z : Site (L * n)}
      (hz : ρ = μ ∧ (z = x ∨ z = x + unit _ ν) ∨ ρ = ν ∧ (z = x ∨ z = x + unit _ μ)) :
      blockSite L n (z + unit _ ρ) = blockSite L n z := by
    by_contra hne
    exact h ρ _ ⟨z, hz, rfl, hne⟩
  have h1 : axialLift₂ L X (D1 a W Y) μ ν x = 0 := ite_eq_left (.inl (hc (.inl ⟨rfl, .inl rfl⟩)))
  rw [h1, D1, Dfw, Dfw]
  simp only [axialLift]
  rw [axialLift₀_apply_of_eq _ (hc (.inr ⟨rfl, .inr rfl⟩)),
    axialLift₀_apply_of_eq _ (hc (.inr ⟨rfl, .inl rfl⟩)),
    axialLift₀_apply_of_eq _ (hc (.inl ⟨rfl, .inr rfl⟩)),
    axialLift₀_apply_of_eq _ (hc (.inl ⟨rfl, .inl rfl⟩))]
  simp [Ad]

omit [NeZero n] in
/-- Plaquettes at most `α` in the normalised Hilbert–Schmidt norm on the two blocks of a bond are at
most `√N α` in the operator norm on the box of the bond. -/
theorem plaqBound_boxR_of_plaqBoundHS (hn : 2 * L + 2 ≤ L * n) {μ : Fin 4} {y : Site n}
    (hP : BlockHolonomies.PlaqBoundHS X {z | blockPair L μ y z} α) :
    PlaqBound X (boxR (scaleSite L y) (loD (L / 2)) (hiD (L / 2) μ μ)) (Real.sqrt N * α) := by
  have hsub : boxR (scaleSite L y) (loD (L / 2)) (hiD (L / 2) μ μ) ⊆ {z | blockPair L μ y z} :=
    fun z hz ↦ bm_or_bp_of_mem_boxR (by omega) hz
  exact fun μ' ν' z _ hz ↦ (opNorm_le_sqrt_mul_hs _).trans (mul_le_mul_of_nonneg_left
    (hP μ' ν' z ⟨hsub hz.1, hsub hz.2.1, hsub hz.2.2.1, hsub hz.2.2.2⟩) (Real.sqrt_nonneg _))

omit [NeZero n] in
/-- **Small plaquettes in the norm of the source** (Supplement, the hypothesis of
`lem:average-lift`(i)): a gauge field `X` with plaquettes at most `α` on `B¹(c)`,
`2¹⁴ √N L² α ≤ 1`, satisfies the hypothesis `IsSmallAt` at the bond `c` with `√N α`. -/
theorem isSmallAt_of_plaqBoundHS (hL : Odd L) (hn : 2 * L + 2 ≤ L * n) (hX : X.IsGaugeField)
    (hα : 0 ≤ α) (hs : 2 ^ 14 * ((L : ℝ) ^ 2 * (Real.sqrt N * α)) ≤ 1) {μ : Fin 4} {y : Site n}
    (hP : BlockHolonomies.PlaqBoundHS X {z | blockPair L μ y z} α) :
    IsSmallAt X (scaleSite L y) μ (L / 2) (Real.sqrt N * α) where
  le_sites := by have := Nat.two_mul_div_two_add_one_of_odd hL; omega
  isGaugeField := hX
  nonneg := mul_nonneg (Real.sqrt_nonneg _) hα
  plaqBound := plaqBound_boxR_of_plaqBoundHS hn hP
  small := by rwa [Lr, Nat.two_mul_div_two_add_one_of_odd hL]

/-- **`Q^{pl}(X)𝓛Y = Y`** (Supplement, `lem:average-lift`(ii)) at a bond `c` for a gauge field `X`
with plaquettes at most `α` on `B¹(c)`, `2¹⁴ √N L² α ≤ 1`. -/
theorem Qpl_axialLift_of_plaqBoundHS (hL : Odd L) (hn : 2 * L + 2 ≤ L * n) (hX : X.IsGaugeField)
    (hα : 0 ≤ α) (hs : 2 ^ 14 * ((L : ℝ) ^ 2 * (Real.sqrt N * α)) ≤ 1) (Y : Form1 N n)
    {μ : Fin 4} {y : Site n}
    (hP : BlockHolonomies.PlaqBoundHS X {z | blockPair L μ y z} α) :
    Qpl X (scaleSite L y) μ (L / 2) (axialLift L X Y) = Y μ y :=
  Qpl_axialLift hL hn Y (isSmallAt_of_plaqBoundHS hL hn hX hα hs hP).isUnit_axialFaceMean

end Commutator

/-! ### Values in the Lie algebra -/

section Lie

variable [NeZero n] {L : ℕ} [NeZero (L * n)] {G : GaugeGroup N} [CompactSpace G.carrier] {r α : ℝ}

omit [CompactSpace G.carrier] in
/-- **The loops of the average lie in the ball of the radius of the logarithm** at a bond `c`, for a
gauge field with values in `G` whose plaquettes on `B¹(c)` are at most `α`, `4 √N L² α < r` (Core,
`lem:block-holonomies`(ii), in the form of the hypothesis of `mapsTo_axialFaceMean_lie`). -/
theorem loopsIn_ball_of_plaqBoundHS (hL : Odd L) (hn : 2 * L + 2 ≤ L * n) (X : GField G (L * n))
    (hα : 0 ≤ α) (hs : Real.sqrt N * (4 * (L : ℝ) ^ 2 * α) < r) {μ : Fin 4} {y : Site n}
    (hP : BlockHolonomies.PlaqBoundHS X.toConfig {z | blockPair L μ y z} α) :
    LoopsIn (fun W ↦ ‖(W : Mat) - 1‖ < r) X.toConfig (scaleSite L y) μ (L / 2) := by
  have h2 := Nat.two_mul_div_two_add_one_of_odd hL
  refine (loopsIn_of_plaqBoundHS X.isGaugeField_toConfig hα (hP.mono (fun z hz ↦
    blockPair_of_mem_regB hL hn (by rwa [cPlus, h2] at hz)) le_rfl)).mono fun W hW ↦
      lt_of_le_of_lt hW ?_
  rwa [Nat.two_mul_cast_div_two_add_one_of_odd hL]

/-- **`𝒯_c` maps `𝔤` into itself** (Supplement, `lem:average-lift`(i)) for a gauge field with values
in `G` whose plaquettes on `B¹(c)` are at most `α`, `4 √N L² α < r`. -/
theorem mapsTo_axialFaceMean_lie_of_plaqBoundHS (hr : G.IsLogRadius r) (hG : G.LieInput)
    (hL : Odd L) (hn : 2 * L + 2 ≤ L * n) (X : GField G (L * n)) (hα : 0 ≤ α)
    (hs : Real.sqrt N * (4 * (L : ℝ) ^ 2 * α) < r) {μ : Fin 4} {y : Site n}
    (hP : BlockHolonomies.PlaqBoundHS X.toConfig {z | blockPair L μ y z} α) :
    Set.MapsTo (axialFaceMean X.toConfig (scaleSite L y) μ (L / 2)) G.lie G.lie :=
  mapsTo_axialFaceMean_lie hr hG X.isGField_toConfig (loopsIn_ball_of_plaqBoundHS hL hn X hα hs hP)

/-- **`𝒯_c⁻¹` maps `𝔤` into itself** (Supplement, `lem:average-lift`) for a gauge field with values
in `G` whose plaquettes on `B¹(c)` are at most `α`, `4 √N L² α < r` and `2¹⁴ √N L² α ≤ 1`. -/
theorem mapsTo_inverse_axialFaceMean_lie_of_plaqBoundHS (hr : G.IsLogRadius r) (hG : G.LieInput)
    (hL : Odd L) (hn : 2 * L + 2 ≤ L * n) (X : GField G (L * n)) (hα : 0 ≤ α)
    (hs : Real.sqrt N * (4 * (L : ℝ) ^ 2 * α) < r)
    (hs' : 2 ^ 14 * ((L : ℝ) ^ 2 * (Real.sqrt N * α)) ≤ 1) {μ : Fin 4} {y : Site n}
    (hP : BlockHolonomies.PlaqBoundHS X.toConfig {z | blockPair L μ y z} α) :
    Set.MapsTo (Ring.inverse (axialFaceMean X.toConfig (scaleSite L y) μ (L / 2)) :
      Mat →L[ℂ] Mat) G.lie G.lie :=
  mapsTo_inverse_axialFaceMean_lie hr hG X.isGField_toConfig
    (loopsIn_ball_of_plaqBoundHS hL hn X hα hs hP)
    (isSmallAt_of_plaqBoundHS hL hn X.isGaugeField_toConfig hα hs' hP).isUnit_axialFaceMean

omit [NeZero n] [CompactSpace G.carrier] in
/-- `𝓛Y` has its value at a bond `(z, z')` in `𝔤`, if `𝒯_c⁻¹ Y(c) ∈ 𝔤` for the bond `c` which
`(z, z')` crosses, if any. -/
theorem axialLift_mem_lie {X : Config N (L * n)} (hX : LatticeKappa.IsGField G X) {Y : Form1 N n}
    {ν : Fin 4} {z : Site (L * n)}
    (hY : blockSite L n (z + unit _ ν) ≠ blockSite L n z →
      Ring.inverse (axialFaceMean X (scaleSite L (blockSite L n z)) ν (L / 2))
        (Y ν (blockSite L n z)) ∈ G.lie) : axialLift L X Y ν z ∈ G.lie := by
  rw [axialLift]
  by_cases hz : blockSite L n (z + unit _ ν) = blockSite L n z
  · rw [axialLift₀_apply_of_eq _ hz]
    exact G.zero_mem_lie
  · rw [axialLift₀_apply_of_ne _ hz]
    have := G.smul_mem_lie (G.Ad_mem_lie
      (U := (uG X (scaleSite L (blockSite L n z)) (L / 2) z)⁻¹)
      (G.carrier.inv_mem (hX.hol_mem _)) (hY hz)) (L : ℝ)
    rwa [Complex.ofReal_natCast] at this

/-- **The lift `𝓛` preserves `𝔤`** (Supplement, `lem:average-lift`; used for the variations of
`lem:artefact-variation`): for a gauge field `X` with values in `G` with small plaquettes on
`B¹(c)`, `𝓛Y` has its values in `𝔤` on the bonds which cross `c` if `Y(c) ∈ 𝔤`.  The bond `c` is the
one from the block of `z` in the direction `ν`. -/
theorem axialLift_mem_lie_of_plaqBoundHS (hr : G.IsLogRadius r) (hG : G.LieInput) (hL : Odd L)
    (hn : 2 * L + 2 ≤ L * n) (X : GField G (L * n)) (hα : 0 ≤ α)
    (hs : Real.sqrt N * (4 * (L : ℝ) ^ 2 * α) < r)
    (hs' : 2 ^ 14 * ((L : ℝ) ^ 2 * (Real.sqrt N * α)) ≤ 1) {Y : Form1 N n} {ν : Fin 4}
    {z : Site (L * n)}
    (hP : BlockHolonomies.PlaqBoundHS X.toConfig {w | blockPair L ν (blockSite L n z) w} α)
    (hY : Y ν (blockSite L n z) ∈ G.lie) : axialLift L X.toConfig Y ν z ∈ G.lie :=
  axialLift_mem_lie X.isGField_toConfig fun _ ↦
    mapsTo_inverse_axialFaceMean_lie_of_plaqBoundHS hr hG hL hn X hα hs hs' hP hY

end Lie

/-! ### The number `c_𝓛` and the commutator at the block average -/

/-- **The number `c_𝓛`** of the Supplement, `lem:average-lift`, for the average with the ball of the
radius `r`: for `L² α ≤ c_𝓛` the maps `𝒯_c` are invertible and the loops lie inside the ball.  The
source also asks for `c_𝓛 ≤ c₂`, with the number `c₂` of the regular averages; that is not claimed
here, and not used. -/
def averageLiftConst (N : ℕ) (r : ℝ) : ℝ :=
  min (1 / (2 ^ 14 * Real.sqrt N)) (r / (8 * Real.sqrt N))

theorem averageLiftConst_pos [NeZero N] {r : ℝ} (hr : 0 < r) : 0 < averageLiftConst N r := by
  have hN : 0 < Real.sqrt N := Real.sqrt_pos.2 (by exact_mod_cast NeZero.pos N)
  exact lt_min (by positivity) (by positivity)

section Const

variable [NeZero n] {L : ℕ} [NeZero (L * n)] [NeZero N] {r α : ℝ}
  (hs : (L : ℝ) ^ 2 * α ≤ averageLiftConst N r)
include hs

omit [NeZero n] [NeZero (L * n)] in
/-- `2¹⁴ √N L² α ≤ 1`, the smallness of `IsSmallAt` for the plaquettes in the norm of the source. -/
theorem two_pow_mul_le_one_of_le_averageLiftConst :
    2 ^ 14 * ((L : ℝ) ^ 2 * (Real.sqrt N * α)) ≤ 1 := by
  have hN : 0 < Real.sqrt N := Real.sqrt_pos.2 (by exact_mod_cast NeZero.pos N)
  have h := (le_div_iff₀ (by positivity)).1 (hs.trans (min_le_left _ _))
  linarith

variable {G : GaugeGroup N} {μ : Fin 4} {y : Site n}

omit [NeZero n] [NeZero (L * n)] in
/-- `4 √N L² α < r`: the loops of the average lie in the ball of the radius `r`. -/
theorem sqrt_mul_lt_of_le_averageLiftConst (hr : 0 < r) :
    Real.sqrt N * (4 * (L : ℝ) ^ 2 * α) < r := by
  have hN : 0 < Real.sqrt N := Real.sqrt_pos.2 (by exact_mod_cast NeZero.pos N)
  have h := (le_div_iff₀ (by positivity)).1 (hs.trans (min_le_right _ _))
  linarith

/-- The loops of a bond lie strictly inside the ball of the average if the plaquettes on its two
blocks are at most `α`, `L² α ≤ c_𝓛` (Core, `lem:average-domain`(i)). -/
theorem GField.avgLoopsLtAt_of_le_averageLiftConst (hr : G.IsLogRadius r) (hL : Odd L)
    (hn : 2 * L + 2 ≤ L * n) (X : GField G (L * n)) (hα : 0 ≤ α)
    (hP : BlockHolonomies.PlaqBoundHS X.toConfig {z | blockPair L μ y z} α) :
    X.toConfig.AvgLoopsLtAt r L μ y :=
  (Config.avgLoopsLtAt_iff_loopsIn hL).2
    (loopsIn_ball_of_plaqBoundHS hL hn X hα (sqrt_mul_lt_of_le_averageLiftConst hs hr.pos) hP)

end Const

/-- **The commutator bound for the block average** (Supplement, `lem:average-lift`(ii),
`eq:lift-commutator`): for a gauge field `X` with values in `G`, `W = M(X)`, and a plaquette `p` of
the fine lattice, `‖((D_X 𝓛 - 𝓛₂ D_W)Y)(p)‖ ≤ 2¹⁶ √N L⁴ a⁻¹ α M`, if `L² α ≤ c_𝓛` and the plaquettes
of `X` with corners in `B¹(c)` are at most `α` and `‖Y(c)‖ ≤ M` for the bonds `c` crossed by
`∂p`. -/
theorem norm_curl_axialLift_blockAverage_sub_le [NeZero N] [NeZero n] {L : ℕ} [NeZero (L * n)]
    {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ} (hr : G.IsLogRadius r) (hL : Odd L)
    (hn : 2 * L + 2 ≤ L * n) (X : GField G (L * n)) (a : ℂ) {Y : Form1 N n} {α M : ℝ} (hα : 0 ≤ α)
    (hs : (L : ℝ) ^ 2 * α ≤ averageLiftConst N r) (hM : 0 ≤ M) {μ ν : Fin 4} {x : Site (L * n)}
    (hP : ∀ ρ y, IsCrossedBy L μ ν x ρ y →
      BlockHolonomies.PlaqBoundHS X.toConfig {z | blockPair L ρ y z} α)
    (hY : ∀ ρ y, IsCrossedBy L μ ν x ρ y → ‖Y ρ y‖ ≤ M) :
    ‖D1 (a / L) X.toConfig (axialLift L X.toConfig Y) μ ν x -
        axialLift₂ L X.toConfig (D1 a (blockAverage G hr L X).toConfig Y) μ ν x‖ ≤
      2 ^ 16 * (L : ℝ) ^ 4 * ‖a‖⁻¹ * (Real.sqrt N * α) * M :=
  norm_curl_axialLift_sub_le hL hn X.isGaugeField_toConfig
    (mul_nonneg (Real.sqrt_nonneg _) hα) (two_pow_mul_le_one_of_le_averageLiftConst hs) hM a
    (fun ρ y h ↦ plaqBound_boxR_of_plaqBoundHS hn (hP ρ y h)) hY
    fun ρ y h ↦ (coe_blockAverage_apply G hr L X ρ y).trans (Config.blockAverage_eq_avgM hL
      (X.avgLoopsLtAt_of_le_averageLiftConst hs hr hL hn hα (hP ρ y h)).avgLoopsAt)

/-- **The commutator bound for the block average** (Supplement, `lem:average-lift`(ii),
`eq:lift-commutator`): there is `c > 0`, depending on `G` and the radius of the average only, such
that for every odd `L`, `2L + 2 ≤ L n`, every gauge field `X` with values in `G`, `W = M(X)`, and
every plaquette `p` of the fine lattice, `‖((D_X 𝓛 - 𝓛₂ D_W)Y)(p)‖ ≤ 2¹⁶ √N L⁴ a⁻¹ α M`, if
`L² α ≤ c` and the plaquettes of `X` with corners in `B¹(c)` are at most `α` and `‖Y(c)‖ ≤ M` for
the bonds `c` crossed by `∂p`. -/
theorem exists_norm_curl_axialLift_blockAverage_sub_le {G : GaugeGroup N} [CompactSpace G.carrier]
    [NeZero N] {r : ℝ} (hr : G.IsLogRadius r) :
    ∃ c : ℝ, 0 < c ∧ ∀ {n : ℕ} [NeZero n] {L : ℕ} [NeZero (L * n)], Odd L → 2 * L + 2 ≤ L * n →
      ∀ (X : GField G (L * n)) (a : ℂ) (Y : Form1 N n) {α M : ℝ}, 0 ≤ α → (L : ℝ) ^ 2 * α ≤ c →
      0 ≤ M → ∀ (μ ν : Fin 4) (x : Site (L * n)),
      (∀ ρ y, IsCrossedBy L μ ν x ρ y →
        BlockHolonomies.PlaqBoundHS X.toConfig {z | blockPair L ρ y z} α) →
      (∀ ρ y, IsCrossedBy L μ ν x ρ y → ‖Y ρ y‖ ≤ M) →
      ‖D1 (a / L) X.toConfig (axialLift L X.toConfig Y) μ ν x -
          axialLift₂ L X.toConfig (D1 a (blockAverage G hr L X).toConfig Y) μ ν x‖ ≤
        2 ^ 16 * (L : ℝ) ^ 4 * ‖a‖⁻¹ * (Real.sqrt N * α) * M :=
  ⟨averageLiftConst N r, averageLiftConst_pos hr.pos, fun hL hn X a _ _ _ hα hs hM _ _ _ hP hY ↦
    norm_curl_axialLift_blockAverage_sub_le hr hL hn X a hα hs hM hP hY⟩

end WilsonLoop

end CoreLean
