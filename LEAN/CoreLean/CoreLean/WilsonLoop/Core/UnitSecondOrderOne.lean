module

public import CoreLean.WilsonLoop.Core.FaceSpread
public import CoreLean.WilsonLoop.Core.RelativeAverageBondLocal
public import CoreLean.WilsonLoop.Core.UnitFormBridge
public import CoreLean.WilsonLoop.Core.UnitProjOne
public import CoreLean.WilsonLoop.Core.UnitSecondOrder

/-!
# The second-order part of the average of the unit lattice at the trivial configuration

The second-order part `C̃^{(2)}` of the average of the unit lattice (Core `def:unit-average`(i)) at
`V = 1` is one bilinear function of the values of the two forms around a block, that of the
reference torus of side `4h + 2`, `L = 2h + 1`.  The map `h` of the central bonds is there `L³`
times the inclusion of the central bonds, so that the pairing of `h C̃^{(2)}` with a form reads the
form at the central bonds only.  On the central bonds the transpose of one step `L² Q(1)` of the
averages is `L⁻²` times the reading of the coarse bond.

## Main definitions

* `unitLogSecond`: the coefficients of `C̃^{(2)}` at `V = 1` on the `𝔤`-valued forms.

## Main statements

* `RetainedUnit.Ct2bil_one_apply`: `C̃^{(2)}` at `1` through the reference torus.
* `proj_unitC2Bilin_one_apply`: the same for the `𝔤`-valued forms, with the coefficients
  `unitLogSecond`.
* `inner_unitSecondOrderL2_one`: the pairing of `h C̃^{(2)}` with a form.
* `MultiscaleAverages.sq_smul_Qstep_one_single_faceSite`: one step of the averages on a form carried
  by one bond between two blocks.

## References

* Core `def:unit-average`(i), (ii), `lem:unit-average-bond`(iv), `prop:relative-average`(v),
  (viii), `eq:unit-form`.
-/

@[expose] public section

open Filter Topology
open scoped Matrix.Norms.L2Operator RealInnerProductSpace

noncomputable section

namespace CoreLean

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-! ### One function for all the tori -/

namespace RetainedUnit

open AverageHolo BlockPaths LatticePaths RelativeAverage

variable {n : ℕ} [NeZero n] {h : ℕ}

/-- **The left side of `eq:unit-average` at `V = 1` is one function of the form around the block**
(Core `prop:relative-average`(viii)): that of the reference torus. -/
theorem unitLog_one_apply (B : Form1 N n) (y : Site n) (μ : Fin 4) :
    unitLog (1 : Config N n) B y μ h =
      unitLog (1 : Config N (4 * h + 2)) (boxTransport h y (0 : Site (4 * h + 2)) B) 0 μ h := by
  have e := avgM_agree μ (agree_ref h (1 : Config N n) B y)
  have h1 : refConfig h (1 : Config N n) y = 1 := rfl
  rw [h1] at e
  rw [unitLog, unitLog, e.1, e.2, refForm_eq_boxTransport]

theorem analyticAt_unitLog_one (y : Site n) (μ : Fin 4) :
    AnalyticAt ℂ (fun B : Form1 N n ↦ unitLog (1 : Config N n) B y μ h) 0 := by
  have h1 := analyticAt_unitLog_move0 (V := (1 : Config N n)) (y := y) (μ := μ) (h := h)
    fun x Γ Γ' ↦ by
      have e : (1 : Config N n).hol (lpath (ι := Pts h) (P := fun x ↦ Ords (offP h x)) y μ
          (2 * h + 1) (offP h) (ordG h) x Γ Γ') = 1 := hol_oneC _
      rw [e, Units.val_one, sub_self, norm_zero]
      exact one_pos
  have hι : AnalyticAt ℂ (ContinuousLinearMap.inr ℂ (Form1 N n) (Form1 N n)) 0 :=
    ContinuousLinearMap.analyticAt _ _
  have h2 := AnalyticAt.comp_of_eq h1 hι (map_zero _)
  refine h2.congr (.of_forall fun B ↦ ?_)
  change unitLog (moveC 1 0) B y μ h = _
  rw [moveC_zero]

/-- **The remainder `C̃` at `V = 1` is one function of the form around the block** (Core
`prop:relative-average`(viii)). -/
theorem Ct_one_apply (B : Form1 N n) (y : Site n) (μ : Fin 4) :
    Ct (1 : Config N n) B y μ h =
      Ct (1 : Config N (4 * h + 2)) (boxTransport h y (0 : Site (4 * h + 2)) B) 0 μ h := by
  have e : (fun B : Form1 N n ↦ unitLog (1 : Config N n) B y μ h) =
      (fun B ↦ unitLog (1 : Config N (4 * h + 2)) B 0 μ h) ∘
        boxTransport h y (0 : Site (4 * h + 2)) :=
    funext fun B ↦ unitLog_one_apply B y μ
  have hd : HasFDerivAt (fun B ↦ unitLog (1 : Config N (4 * h + 2)) B 0 μ h)
      (fderiv ℂ (fun B ↦ unitLog (1 : Config N (4 * h + 2)) B 0 μ h) 0)
        (boxTransport h y (0 : Site (4 * h + 2)) (0 : Form1 N n)) := by
    rw [map_zero]
    exact (analyticAt_unitLog_one 0 μ).differentiableAt.hasFDerivAt
  have e' := (hd.comp (0 : Form1 N n) (boxTransport h y _).hasFDerivAt).fderiv
  rw [← e] at e'
  rw [Ct, Ct, unitLog_one_apply, Qt, Qt, Qpl_eq_smul_fderiv, Qpl_eq_smul_fderiv, e']
  rfl

/-- **`C̃^{(2)}` at `V = 1` is one bilinear function of the forms around the block** (Core
`def:unit-average`(i), `prop:relative-average`(viii)): that of the reference torus. -/
theorem Ct2bil_one_apply (B B' : Form1 N n) (y : Site n) (μ : Fin 4) :
    Ct2bil (1 : Config N n) B B' y μ h =
      Ct2bil (1 : Config N (4 * h + 2)) (boxTransport h y (0 : Site (4 * h + 2)) B)
        (boxTransport h y (0 : Site (4 * h + 2)) B') 0 μ h := by
  have hc : ContDiffAt ℂ 2 (fun B ↦ Ct (1 : Config N (4 * h + 2)) B 0 μ h)
      (boxTransport h y (0 : Site (4 * h + 2)) (0 : Form1 N n)) := by
    rw [map_zero]
    refine (analyticAt_unitLog_one 0 μ).contDiffAt.sub ?_
    exact ((((2 * h + 1 : ℕ) : ℂ)) • Qt (1 : Config N (4 * h + 2)) 0 μ h).contDiff.contDiffAt
  rw [Ct2bil, Ct2bil, funext fun B ↦ Ct_one_apply B y μ]
  rw [(boxTransport h y (0 : Site (4 * h + 2))).fderiv_fderiv_comp_right_apply hc, map_zero]

end RetainedUnit

/-! ### One step of the averages on the bonds between two blocks -/

namespace MultiscaleAverages

open BlockPaths LatticePaths

variable {h m k j : ℕ}

/-- **One step of the averages on a form carried by one bond between two blocks** (Core
`prop:relative-average`(v)): the bond `Ly + p_⊥ + h e_μ` lies on `L` of the straight paths of the
block, all of them of the bond `(μ, y)` of the coarse lattice. -/
theorem sq_smul_Qstep_one_single_faceSite (hj : j < k) (μ : Fin 4)
    (y : Site (nn h m k (j + 1))) (p : Pts h) (Z : Mat) :
    ((2 * h + 1 : ℕ) : ℂ) ^ 2 • Qstep h m k j 1 (Form1.single (μ, faceSite h m k j μ y p) Z) =
      (((2 * h + 1 : ℕ) : ℂ) ^ 2)⁻¹ • Form1.single (μ, y) Z := by
  have hL : ((2 * h + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  funext ν y'
  rw [sq_smul_Qstep_one_apply, Pi.smul_apply, Pi.smul_apply, Form1.single_apply]
  simp only [Form1.single_apply, Prod.mk.injEq]
  by_cases hν : ν = μ
  · subst hν
    simp only [true_and]
    have hline (x : Pts h) : ∑ i ∈ Finset.range (2 * h + 1),
        (if ofs (up h m k j y') (offP h x) + i • unit _ ν = faceSite h m k j ν y p
          then Z else 0) = if y' = y then if ∀ σ ≠ ν, x σ = p σ then Z else 0 else 0 := by
      have hx := (x ν).isLt
      rw [Finset.sum_eq_single (2 * h - x ν)]
      · rw [← ite_and]
        refine if_congr ?_ rfl rfl
        rw [ofs_up_offP_add_nsmul_eq_faceSite_iff hj ν y' y x p (by omega)]
        have : (x ν : ℕ) + (2 * h - x ν) = 2 * h := by omega
        tauto
      · refine fun i hi hne ↦ ite_eq_right_iff.2 fun e ↦ absurd ?_ hne
        have := ((ofs_up_offP_add_nsmul_eq_faceSite_iff hj ν y' y x p
          (Finset.mem_range.1 hi)).1 e).2.2
        omega
      · exact fun hn ↦ absurd (Finset.mem_range.2 (by omega)) hn
    rw [Finset.sum_congr rfl fun x _ ↦ hline x]
    by_cases hy : y' = y
    · simp only [hy, ite_true]
      rw [Fintype.sum_ite_forall_ne_eq, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
      congr 1
      field_simp
    · simp only [hy, ite_false, Finset.sum_const_zero, smul_zero]
  · simp only [hν, false_and, ite_false, Finset.sum_const_zero, smul_zero]

end MultiscaleAverages

namespace WilsonLoop

open GaugeGroup LatticePaths RelativeAverage

variable {G : GaugeGroup N} (hG : G.LieInput)

/-- **The coefficients of the second-order part `C̃^{(2)}` of the average of the unit lattice at
`V = 1`** (Core `def:unit-average`(i), `prop:relative-average`(viii)): the values of `C̃^{(2)}` at
the bond in the direction `μ` of the reference torus, on the `𝔤`-valued fields, projected onto `𝔤`
(its values are in `𝔤`, `unitC2Bilin_one_apply_mem_lie`). -/
def unitLogSecond (h : ℕ) (μ : Fin 4) :
    (Fin 4 × Site (4 * h + 2) → LieSpace hG) →ₗ[ℝ]
      (Fin 4 × Site (4 * h + 2) → LieSpace hG) →ₗ[ℝ] LieSpace hG :=
  LinearMap.mk₂ ℝ (fun X Y ↦ LieSpace.proj hG (RetainedUnit.Ct2bil (1 : Config N (4 * h + 2))
      (fun ν z ↦ LieSpace.val (X (ν, z))) (fun ν z ↦ LieSpace.val (Y (ν, z))) 0 μ h))
    (fun X X' Y ↦ by
      rw [← map_add, ← RetainedUnit.Ct2bil_add_left]
      rfl)
    (fun r X Y ↦ by
      rw [← map_smul, ← Complex.coe_smul, ← RetainedUnit.Ct2bil_smul_left]
      exact congrArg (fun Z ↦ LieSpace.proj hG (RetainedUnit.Ct2bil _ Z _ _ _ _))
        (funext₂ fun _ _ ↦ (map_smul _ _ _).trans (Complex.coe_smul r _).symm))
    (fun X Y Y' ↦ by
      rw [← map_add, ← RetainedUnit.Ct2bil_add_right]
      rfl)
    fun r X Y ↦ by
      rw [← map_smul, ← Complex.coe_smul, ← RetainedUnit.Ct2bil_smul_right]
      exact congrArg (fun Z ↦ LieSpace.proj hG (RetainedUnit.Ct2bil _ _ Z _ _ _))
        (funext₂ fun _ _ ↦ (map_smul _ _ _).trans (Complex.coe_smul r _).symm)

theorem unitLogSecond_apply (h : ℕ) (μ : Fin 4) (X Y : Fin 4 × Site (4 * h + 2) → LieSpace hG) :
    unitLogSecond hG h μ X Y = LieSpace.proj hG (RetainedUnit.Ct2bil (1 : Config N (4 * h + 2))
      (fun ν z ↦ LieSpace.val (X (ν, z))) (fun ν z ↦ LieSpace.val (Y (ν, z))) 0 μ h) :=
  rfl

variable {r : ℝ} {L m : ℕ} [NeZero (L * m)]

/-- **`C̃^{(2)}` at `V = 1` on the `𝔤`-valued forms** (Core `def:unit-average`(i)): the bilinear map
of the coefficients `unitLogSecond` of the values around the block. -/
theorem proj_unitC2Bilin_one_apply (hr : 0 < r) (hL : Odd L) {h : ℕ} (hh : h = L / 2)
    (A A' : LieSpace.L2 hG (Fin 4 × Site (L * m))) (μ : Fin 4) (y : Site m) :
    LieSpace.proj hG (unitC2Bilin r L (1 : Config N (L * m)) (LieSpace.valForm1L2 hG _ A)
        (LieSpace.valForm1L2 hG _ A') μ y) =
      unitLogSecond hG h μ
        (fun s ↦ A.ofLp (s.1, ofs (scaleSite L y) (AxialReference.rep 0 h s.2)))
        fun s ↦ A'.ofLp (s.1, ofs (scaleSite L y) (AxialReference.rep 0 h s.2)) := by
  subst hh
  rw [unitC2Bilin_apply_eq_Ct2bil hL (Config.avgLoopsLtAt_one hr), RetainedUnit.Ct2bil_one_apply,
    ← refForm_eq_boxTransport, ← refForm_eq_boxTransport]
  rfl

/-- **The pairing of `h Z` with a form reads it at the central bonds** (Core
`def:unit-average`(ii)): `h Z` is `(L q_c)⁻¹ Z(c)` at the central bond of `c`, and `0` elsewhere. -/
theorem inner_projForm1L2_unitH [NeZero m] (V : Config N (L * m)) (Z : Form1 N m)
    (X : LieSpace.L2 hG (Fin 4 × Site (L * m))) :
    ⟪LieSpace.projForm1L2 hG (L * m) (unitH r L V Finset.univ Z), X⟫ =
      ∑ c : Fin 4 × Site m, ⟪LieSpace.proj hG (Ring.inverse ((L : ℂ) • unitQc r L V c) (Z c.1 c.2)),
        X.ofLp (unitCentralBond L c)⟫ := by
  have hb (b : Fin 4 × Site (L * m)) :
      (LieSpace.projForm1L2 hG (L * m) (unitH r L V Finset.univ Z)).ofLp b =
        ∑ c : Fin 4 × Site m, if b = unitCentralBond L c then
          LieSpace.proj hG (Ring.inverse ((L : ℂ) • unitQc r L V c) (Z c.1 c.2)) else 0 := by
    rw [LieSpace.ofLp_projForm1L2_apply, unitH_apply, Finset.sum_apply, Finset.sum_apply, map_sum]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [Form1.single_apply, apply_ite (LieSpace.proj hG), map_zero]
  rw [PiLp.inner_apply]
  simp only [hb, sum_inner]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [Finset.sum_eq_single (unitCentralBond L c)
    (fun b _ hne ↦ by rw [ite_eq_right hne, inner_zero_left]) (by simp), ite_eq_left rfl]

/-- **The pairing of `h Z` at `V = 1` with a form reads it at the central bonds** (Core
`def:unit-average`(ii)): there `h` is `L³` times the inclusion of the central bonds. -/
theorem inner_projForm1L2_unitH_one [NeZero m] (hr : 0 < r) (hL : Odd L) (hm : 2 ≤ m)
    (Z : Form1 N m) (X : LieSpace.L2 hG (Fin 4 × Site (L * m))) :
    ⟪LieSpace.projForm1L2 hG (L * m) (unitH r L 1 Finset.univ Z), X⟫ =
      (L : ℝ) ^ 3 * ∑ c : Fin 4 × Site m,
        ⟪LieSpace.proj hG (Z c.1 c.2), X.ofLp (unitCentralBond L c)⟫ := by
  rw [inner_projForm1L2_unitH, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [ringInverse_smul_unitQc_one hr hL hm, ← real_inner_smul_left, ← map_smul, ← Complex.coe_smul]
  push_cast
  rfl

/-- **The pairing of `h C̃^{(2)}` at `V = 1` with a form reads it at the central bonds** (Core
`def:unit-average`(ii), `eq:unit-form`). -/
theorem inner_unitSecondOrderL2_one [NeZero m] (hr : 0 < r) (hL : Odd L) (hm : 2 ≤ m)
    (B B' X : LieSpace.L2 hG (Fin 4 × Site (L * m))) :
    ⟪unitSecondOrderL2 r L 1 hG B B', X⟫ = (L : ℝ) ^ 3 * ∑ c : Fin 4 × Site m,
      ⟪LieSpace.proj hG (unitC2Bilin r L 1 (LieSpace.valForm1L2 hG _ B)
        (LieSpace.valForm1L2 hG _ B') c.1 c.2), X.ofLp (unitCentralBond L c)⟫ := by
  rw [unitSecondOrderL2_apply, inner_projForm1L2_unitH_one hG hr hL hm]

end WilsonLoop

end CoreLean
