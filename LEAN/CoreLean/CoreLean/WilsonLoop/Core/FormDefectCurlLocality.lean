module

public import CoreLean.WilsonLoop.Core.FormDefectCurl
public import CoreLean.WilsonLoop.Core.RegularFields
import CoreLean.WilsonLoop.Core.AverageStepCongr
import CoreLean.WilsonLoop.Core.ChangeOfBaseForms
import CoreLean.WilsonLoop.Core.ConeAveragesCongr
import CoreLean.WilsonLoop.Core.FirstRemainderLocal
import CoreLean.WilsonLoop.Core.SourceMapLocality
import CoreLean.WilsonLoop.Core.StraightLiftPerturbation

/-!
# The curl part of the form defect reads the gauge field near the cut-off domain

The estimates of `lem:curl-average` are stated for a gauge field on the whole torus. A cube
condition gives a unitary field on the bonds of a cube only. Here we replace the field by one which
agrees with it near the domain `D` of the cut-off.

## Main statements

* `MultiscaleAverages.Qstep_congr_of_inBoxB`: the average at a bond reads the field in the box of
  the bond.
* `MultiscaleAverages.Qstep_congr_of_collar`, `Q2stepT_interiorPlaq_congr`,
  `QstepT_restrictOn_congr`: the averages and their transposes, cut to `D`, read the field in the
  collar of `D`.
* `MultiscaleAverages.curlPart_eq_of_eqOnBondsIn`: the four terms of `curlPart_eq` at the other
  field. Only the local term `D_U A` keeps the original one.
* `MultiscaleAverages.curlGradientSource`, `curlValueSource`, `curlPart_eq_sources`: the two
  source fields of the curl part.
* `MultiscaleAverages.curlRemainderT_apply_eq_zero`: the transposed remainder vanishes at the bonds
  which no box of a plaquette of its source contains.

## References

Supplement `lem:curl-average`, `prop:form-defect`, `def:two-local-sequences`(iii).
Core `prop:relative-average`(i), `def:walk-cubes`(iv).
-/

@[expose] public section

noncomputable section

open scoped Matrix.Norms.L2Operator

namespace CoreLean

open ConcretePairing PairConcrete Transports WilsonLoop LatticePaths RelativeAverage RegularAverages
  BlockPaths Blocks SmallFieldBlocks

variable {N : ℕ}

namespace MultiscaleAverages

variable {h m k j : ℕ}

/-- The pairing of `1`-forms at a complex spacing `a ≠ 0` separates the forms
(Core `eq:pairings`). -/
theorem eq_of_forall_pairForm1 {n : ℕ} [NeZero n] {a : ℂ} (ha : a ≠ 0) {X Y : Form1 N n}
    (h : ∀ B, pairForm1 a X B = pairForm1 a Y B) : X = Y := by
  funext μ x
  refine sub_eq_zero.1 (ntr_star_mul_self_eq_zero_iff.1
    (mul_left_cancel₀ (pow_ne_zero 4 ha) ?_))
  rw [mul_sub, ntr_sub, mul_sub, ← pairForm1_single1, ← pairForm1_single1, pairForm1_symm, h,
    pairForm1_symm, sub_self, mul_zero]

/-- The box of a coarse plaquette lies in the collar of its first corner. -/
theorem dinf_le_of_mem_plaqBox_up {y : Site (nn h m k (j + 1))} {z : Site (nn h m k j)}
    {μ ν : Fin 4} (hz : z ∈ boxR (up h m k j y) (loD h) (hiD h μ ν)) :
    dinf z (up h m k j y) ≤ 3 * h + 1 := by
  refine dinf_le_of_mem_boxR_of_bounds hz fun σ ↦ ?_
  simp only [loD, hiD]
  split_ifs <;> push_cast <;> omega

variable {U U' : Config N (nn h m k j)} {Y : Finset (Site (nn h m k j))}
  {D : Set (Site (nn h m k (j + 1)))}

/-- **`Q(U)A` at the bond `c` from `y` in the direction `κ`** (Core `eq:linear-part`) reads `U` on
the bonds of the box `B(c₋) ∪ B(c₊)` (`RelativeAverage.InBoxB`) only
(Core `prop:relative-average`(i)). -/
theorem Qstep_congr_of_inBoxB (hn : 4 * h + 2 ≤ nn h m k j) (hU : EqOnBondsIn Y U U')
    {y : Site (nn h m k (j + 1))} {κ : Fin 4}
    (hY : ∀ z, InBoxB (up h m k j y) h κ z → z ∈ Y) (A : Form1 N (nn h m k j)) :
    Qstep h m k j U A κ y = Qstep h m k j U' A κ y := by
  rw [Qstep_apply, Qstep_apply]
  exact Qlin_congr hn (fun ρ z hz ↦ hU (ρ, z) (mem_bondsIn.2 ⟨hY _ hz.1, hY _ hz.2⟩))
    fun _ _ _ ↦ rfl

/-- **`Q(U)A` at a bond from `y`** (Core `prop:relative-average`(i)) reads `U` in the collar
of `y`. -/
theorem Qstep_congr_of_collar (hn : 4 * h + 2 ≤ nn h m k j) (hU : EqOnBondsIn Y U U')
    {y : Site (nn h m k (j + 1))} (hY : ∀ x, dinf x (up h m k j y) ≤ 6 * (2 * h + 1) → x ∈ Y)
    (A : Form1 N (nn h m k j)) (κ : Fin 4) :
    Qstep h m k j U A κ y = Qstep h m k j U' A κ y :=
  Qstep_congr_of_inBoxB hn hU (fun z hz ↦ hY z ((dinf_le_of_inBoxB_up hz).trans (by omega))) A

variable (hY : ∀ y ∈ D, ∀ x, dinf x (up h m k j y) ≤ 6 * (2 * h + 1) → x ∈ Y)
include hY

/-- The average cut to the bonds of `D` reads the field in the collar of `D`
(Supplement `prop:form-defect`). -/
theorem restrictOn_Qstep_congr (hn : 4 * h + 2 ≤ nn h m k j) (hU : EqOnBondsIn Y U U')
    (A : Form1 N (nn h m k j)) :
    Form1.restrictOn (· ∈ D) (Qstep h m k j U A) =
      Form1.restrictOn (· ∈ D) (Qstep h m k j U' A) :=
  Form1.restrictOn_eq_restrictOn_iff.2 fun b hb ↦
    Qstep_congr_of_collar hn hU (hY b.2 hb.1) A b.1

/-- The curl of the average at the interior plaquettes reads the fine field in the collar of `D`
(Supplement `prop:form-defect`). -/
theorem interiorPlaq_D1_Qstep_congr (hn : 4 * h + 2 ≤ nn h m k j) (hU : EqOnBondsIn Y U U')
    (b : ℂ) (W : Config N (nn h m k (j + 1))) (A : Form1 N (nn h m k j)) :
    interiorPlaq D (D1 b W (Qstep h m k j U A)) =
      interiorPlaq D (D1 b W (Qstep h m k j U' A)) := by
  rw [← interiorPlaq_D1_restrictOn, restrictOn_Qstep_congr hY hn hU, interiorPlaq_D1_restrictOn]

/-- The average of a curl at the interior plaquettes reads the field in the collar of `D`
(Supplement `eq:two-form-average`, `prop:form-defect`). -/
theorem interiorPlaq_Q2step_D1_congr (hU : EqOnBondsIn Y U U') (a : ℂ)
    (A : Form1 N (nn h m k j)) :
    interiorPlaq D (Q2step h m k j U (D1 a U A)) =
      interiorPlaq D (Q2step h m k j U' (D1 a U' A)) := by
  funext μ ν y
  by_cases hy : PlaqIn D μ ν y
  · rw [interiorPlaq_apply_of_plaqIn _ hy, interiorPlaq_apply_of_plaqIn _ hy,
      Q2step_congr_of_collar hU (hY y hy.1) (K' := D1 a U A) rfl]
    refine Q2step_apply_congr U' fun w hw ↦ ?_
    have h₀ : dinf (ofs (up h m k j y) w) (up h m k j y) ≤ 5 * h :=
      dinf_le_of_mem_boxR_of_bounds (lo := fun _ ↦ -(5 * h : ℕ)) (hi := fun _ ↦ (5 * h : ℕ))
        ⟨w, fun σ ↦ by have := abs_le.1 (hw σ); push_cast; exact this, rfl⟩ fun _ ↦ ⟨le_rfl, le_rfl⟩
    have h₁ (ρ : Fin 4) : dinf (ofs (up h m k j y) w + unit _ ρ) (up h m k j y) ≤ 5 * h + 1 := by
      refine (dinf_triangle _ (ofs (up h m k j y) w) _).trans ((add_le_add ?_ h₀).trans_eq
        (add_comm _ _))
      rw [dinf_comm]
      exact (dinf_le_d1 _ _).trans (WalkLocal.d1_add_unit_le _ ρ)
    have hb (ρ : Fin 4) : U ρ (ofs (up h m k j y) w) = U' ρ (ofs (up h m k j y) w) :=
      hU (ρ, _) (mem_bondsIn.2
        ⟨hY y hy.1 _ (h₀.trans (by omega)), hY y hy.1 _ ((h₁ ρ).trans (by omega))⟩)
    simp only [D1, Dfw, hb μ, hb ν]
  · rw [interiorPlaq_apply_of_not_plaqIn _ hy, interiorPlaq_apply_of_not_plaqIn _ hy]

/-- The transposed average of a `2`-form carried by the interior plaquettes reads the field in the
collar of `D` (Supplement `lem:curl-average`, `prop:form-defect`). -/
theorem Q2stepT_interiorPlaq_congr (hj : j < k) (hU : EqOnBondsIn Y U U')
    (Z : Form2 N (nn h m k (j + 1))) :
    Q2stepT hj U (interiorPlaq D Z) = Q2stepT hj U' (interiorPlaq D Z) := by
  funext μ ν z
  simp only [Q2stepT]
  refine congrArg _ (Finset.sum_congr rfl fun s hs ↦ Finset.sum_congr rfl fun t ht ↦ ?_)
  set w := z - s • unit _ μ - t • unit _ ν with hw
  by_cases hy : PlaqIn D μ ν (blockIndex hj w)
  · obtain ⟨x, hx⟩ := exists_eq_ofs_blockIndex hj w
    have e := uG_congr_of_collar hU (hY _ hy.1) (offP_inM h x) μ ν (Finset.mem_range.1 hs)
      (Finset.mem_range.1 ht)
    rw [← hx, show w + s • unit _ μ + t • unit _ ν = z by rw [hw]; abel] at e
    rw [e]
  · rw [interiorPlaq_apply_of_not_plaqIn _ hy, BlockAverageTransports.Ad_zero,
      BlockAverageTransports.Ad_zero]

/-- The transposed average of a source carried by the bonds of `D` reads the field in the collar
of `D` (the duality of Supplement `lem:average-square`). -/
theorem QstepT_restrictOn_congr (hn : 4 * h + 2 ≤ nn h m k j) (hU : EqOnBondsIn Y U U')
    (Z : Form1 N (nn h m k (j + 1))) :
    QstepT h m k j U (Form1.restrictOn (· ∈ D) Z) =
      QstepT h m k j U' (Form1.restrictOn (· ∈ D) Z) := by
  refine sub_eq_zero.1 ((pairForm1_nondegenerate one_pos).1 _ fun B ↦ ?_)
  rw [map_sub, LinearMap.sub_apply, pairForm1_QstepT, pairForm1_QstepT, pairForm1_restrict,
    pairForm1_restrict, restrictOn_Qstep_congr hY hn hU, sub_self]

/-- The boundary source reads the field in the collar of `D` (Supplement `prop:form-defect`). -/
theorem curlBoundary_congr (hn : 4 * h + 2 ≤ nn h m k j) (hU : EqOnBondsIn Y U U') (a : ℂ)
    (W : Config N (nn h m k (j + 1))) (A : Form1 N (nn h m k j)) :
    curlBoundary a U W D A = curlBoundary a U' W D A := by
  rw [curlBoundary, curlBoundary, restrictOn_Qstep_congr hY hn hU,
    interiorPlaq_D1_Qstep_congr hY hn hU]

/-- The transposed remainder of `eq:curl-average` at a source carried by the interior plaquettes
reads the field in the collar of `D` (Supplement `prop:form-defect`). -/
theorem curlRemainderT_congr (hj : j < k) (hU : EqOnBondsIn Y U U') {a : ℂ} (ha : a ≠ 0)
    (W : Config N (nn h m k (j + 1))) {Z : Form2 N (nn h m k (j + 1))}
    (hZ : ∀ μ ν, Z ν μ = fun y ↦ -Z μ ν y) :
    QstepT h m k j U (Ds2 (a * (2 * h + 1 : ℕ)) W (interiorPlaq D Z)) -
        Ds2 a U (Q2stepT hj U (interiorPlaq D Z)) =
      QstepT h m k j U' (Ds2 (a * (2 * h + 1 : ℕ)) W (interiorPlaq D Z)) -
        Ds2 a U' (Q2stepT hj U' (interiorPlaq D Z)) := by
  have hn := four_mul_add_two_le_nn h m k j hj
  refine eq_of_forall_pairForm1 ha fun B ↦ ?_
  have hsub (V : Config N (nn h m k j)) := pair2_sub_right (a * (2 * h + 1 : ℕ)) (interiorPlaq D Z)
    (D1 (a * (2 * h + 1 : ℕ)) W (Qstep h m k j V B)) (Q2step h m k j V (D1 a V B))
  rw [pairForm1_curlRemainderT hj U W a fun μ ν _ ↦ interiorPlaq_swap D (hZ μ ν),
    pairForm1_curlRemainderT hj U' W a fun μ ν _ ↦ interiorPlaq_swap D (hZ μ ν)]
  refine (hsub U).trans (Eq.trans ?_ (hsub U').symm)
  rw [← pair2_interiorPlaq, ← pair2_interiorPlaq, ← pair2_interiorPlaq, ← pair2_interiorPlaq,
    interiorPlaq_D1_Qstep_congr hY hn hU, interiorPlaq_Q2step_D1_congr hY hU]

/-- **The curl part at another field** (Supplement `prop:form-defect`): the four terms of
`curlPart_eq` can be read at any field which agrees with `U` in the collar of `D`. The local term
`D_U A` and the test forms keep the field `U`. -/
theorem curlPart_eq_of_eqOnBondsIn (hj : j < k) (hU : EqOnBondsIn Y U U') {a : ℂ} (ha : a ≠ 0)
    (W : Config N (nn h m k (j + 1))) (F A : Form1 N (nn h m k j)) :
    pair2 (a * (2 * h + 1 : ℕ))
        (D1 (a * (2 * h + 1 : ℕ)) W (Form1.restrictOn (· ∈ D) (Qstep h m k j U F)))
        (D1 (a * (2 * h + 1 : ℕ)) W (Form1.restrictOn (· ∈ D) (Qstep h m k j U A))) -
      pair2 a (D1 a U F) (D1 a U A) =
    pair2 a (D1 a U F)
      (Q2stepT hj U' (interiorPlaq D (Q2step h m k j U' (D1 a U' A))) - D1 a U A) +
    pair2 a (D1 a U F) (Q2stepT hj U' (interiorPlaq D
      (D1 (a * (2 * h + 1 : ℕ)) W (Qstep h m k j U' A) - Q2step h m k j U' (D1 a U' A)))) +
    pairForm1 a F (QstepT h m k j U' (Ds2 (a * (2 * h + 1 : ℕ)) W
        (interiorPlaq D (D1 (a * (2 * h + 1 : ℕ)) W (Qstep h m k j U' A)))) -
      Ds2 a U' (Q2stepT hj U'
        (interiorPlaq D (D1 (a * (2 * h + 1 : ℕ)) W (Qstep h m k j U' A))))) +
    pairForm1 a F (QstepT h m k j U' (curlBoundary a U' W D A)) := by
  have hn := four_mul_add_two_le_nn h m k j hj
  have hsub (V : Config N (nn h m k j)) :
      interiorPlaq D (D1 (a * (2 * h + 1 : ℕ)) W (Qstep h m k j V A) -
        Q2step h m k j V (D1 a V A)) =
      interiorPlaq D (D1 (a * (2 * h + 1 : ℕ)) W (Qstep h m k j V A)) -
        interiorPlaq D (Q2step h m k j V (D1 a V A)) := by
    funext μ ν
    exact Set.indicator_sub _ _ _
  have hb := QstepT_restrictOn_congr hY hn hU (Ds2 (a * (2 * h + 1 : ℕ)) W
    (D1 (a * (2 * h + 1 : ℕ)) W (Form1.restrictOn (· ∈ D) (Qstep h m k j U' A)) -
      interiorPlaq D (D1 (a * (2 * h + 1 : ℕ)) W (Qstep h m k j U' A))))
  rw [← curlBoundary] at hb
  rw [curlPart_eq hj, hsub, hsub, curlBoundary_congr hY hn hU, hb,
    curlRemainderT_congr hY hj hU ha W (D1_antisymm _ W _),
    interiorPlaq_D1_Qstep_congr hY hn hU, interiorPlaq_Q2step_D1_congr hY hU, ← hsub,
    Q2stepT_interiorPlaq_congr hY hj hU, Q2stepT_interiorPlaq_congr hY hj hU]

omit hY in
/-- **The gradient source of the curl part** (Supplement `prop:form-defect`): the first two terms
of `curlPart_eq_of_eqOnBondsIn`. The averages are taken at `U'` and the local curl at `U`. -/
def curlGradientSource (hj : j < k) (a : ℂ) (U U' : Config N (nn h m k j))
    (W : Config N (nn h m k (j + 1))) (D : Set (Site (nn h m k (j + 1))))
    (A : Form1 N (nn h m k j)) : Form2 N (nn h m k j) :=
  (Q2stepT hj U' (interiorPlaq D (Q2step h m k j U' (D1 a U' A))) - D1 a U A) +
    Q2stepT hj U' (interiorPlaq D
      (D1 (a * (2 * h + 1 : ℕ)) W (Qstep h m k j U' A) - Q2step h m k j U' (D1 a U' A)))

/-- **The value source of the curl part** (Supplement `prop:form-defect`): the transposed
remainder and the boundary source, at the field `U'`. -/
def curlValueSource (hj : j < k) (a : ℂ) (U' : Config N (nn h m k j))
    (W : Config N (nn h m k (j + 1))) (D : Set (Site (nn h m k (j + 1))))
    (A : Form1 N (nn h m k j)) : Form1 N (nn h m k j) :=
  (QstepT h m k j U' (Ds2 (a * (2 * h + 1 : ℕ)) W
      (interiorPlaq D (D1 (a * (2 * h + 1 : ℕ)) W (Qstep h m k j U' A)))) -
    Ds2 a U' (Q2stepT hj U'
      (interiorPlaq D (D1 (a * (2 * h + 1 : ℕ)) W (Qstep h m k j U' A))))) +
  QstepT h m k j U' (curlBoundary a U' W D A)

omit hY in
/-- The gradient source is a `2`-form (Supplement `prop:form-defect`). -/
theorem curlGradientSource_swap (hj : j < k) (a : ℂ) (W : Config N (nn h m k (j + 1)))
    (A : Form1 N (nn h m k j)) (μ ν : Fin 4) :
    curlGradientSource hj a U U' W D A ν μ =
      fun x ↦ -curlGradientSource hj a U U' W D A μ ν x := by
  have h₁ : Q2step h m k j U' (D1 a U' A) ν μ =
      fun y ↦ -Q2step h m k j U' (D1 a U' A) μ ν y :=
    funext fun y ↦ Q2step_swap fun _ _ _ _ _ ↦ congrFun (D1_antisymm a U' A μ ν) _
  have h₂ : (D1 (a * (2 * h + 1 : ℕ)) W (Qstep h m k j U' A) -
      Q2step h m k j U' (D1 a U' A)) ν μ = fun y ↦
        -(D1 (a * (2 * h + 1 : ℕ)) W (Qstep h m k j U' A) -
          Q2step h m k j U' (D1 a U' A)) μ ν y := by
    funext y
    rw [Pi.sub_apply, Pi.sub_apply, h₁, D1_antisymm _ W _ μ ν]
    simp only [Pi.sub_apply]
    abel
  funext x
  simp only [curlGradientSource, Pi.add_apply, Pi.sub_apply,
    Q2stepT_swap hj U' (interiorPlaq_swap D h₁), Q2stepT_swap hj U' (interiorPlaq_swap D h₂),
    D1_antisymm a U A μ ν]
  abel

/-- **The sources of the curl part** (Supplement `prop:form-defect`): it is the pairing of the
covariant gradient of the test form with the gradient source and of the test form with the value
source. -/
theorem curlPart_eq_sources (hj : j < k) (hU : EqOnBondsIn Y U U') {a : ℂ} (ha : a ≠ 0)
    (W : Config N (nn h m k (j + 1))) (F A : Form1 N (nn h m k j)) :
    pair2 (a * (2 * h + 1 : ℕ))
        (D1 (a * (2 * h + 1 : ℕ)) W (Form1.restrictOn (· ∈ D) (Qstep h m k j U F)))
        (D1 (a * (2 * h + 1 : ℕ)) W (Form1.restrictOn (· ∈ D) (Qstep h m k j U A))) -
      pair2 a (D1 a U F) (D1 a U A) =
    (∑ μ, ∑ ν, pair0 a (gradU a U F (μ, ν)) (curlGradientSource hj a U U' W D A μ ν)) +
      pairForm1 a F (curlValueSource hj a U' W D A) := by
  rw [curlPart_eq_of_eqOnBondsIn hY hj hU ha, ← pair2_add_right, add_assoc, ← map_add]
  exact congrArg (· + _) ((pair2_comm ..).trans
    (pair2_eq_sum_gradU a U F (curlGradientSource_swap hj a W A)))

omit hY in
/-- **The transposed remainder is local** (Supplement `lem:curl-average`): it vanishes at a bond if
its source vanishes at all plaquettes whose boxes contain the bond. -/
theorem curlRemainderT_apply_eq_zero (hj : j < k) (V : Config N (nn h m k j))
    (W : Config N (nn h m k (j + 1))) {a : ℂ} (ha : a ≠ 0) {Z : Form2 N (nn h m k (j + 1))}
    (hZ : ∀ μ ν, Z ν μ = fun y ↦ -Z μ ν y) {μ : Fin 4} {s : Site (nn h m k j)}
    (h₀ : ∀ κ ν y, κ ≠ ν → s ∈ boxR (up h m k j y) (loD h) (hiD h κ ν) →
      s + unit _ μ ∈ boxR (up h m k j y) (loD h) (hiD h κ ν) → Z κ ν y = 0) :
    (QstepT h m k j V (Ds2 (a * (2 * h + 1 : ℕ)) W Z) - Ds2 a V (Q2stepT hj V Z)) μ s = 0 := by
  refine ntr_star_mul_self_eq_zero_iff.1 (mul_left_cancel₀ (pow_ne_zero 4 ha) ?_)
  rw [← pairForm1_single1, pairForm1_symm, pairForm1_curlRemainderT hj V W a
    fun κ ν _ ↦ hZ κ ν, mul_zero, pair2]
  refine Finset.sum_eq_zero fun κ _ ↦ Finset.sum_eq_zero fun ν _ ↦ ?_
  split_ifs with hκν
  swap
  · rfl
  refine Finset.sum_eq_zero fun y _ ↦ mul_eq_zero_of_right _ ?_
  by_cases hs : s ∈ boxR (up h m k j y) (loD h) (hiD h κ ν) ∧
      s + unit _ μ ∈ boxR (up h m k j y) (loD h) (hiD h κ ν)
  · rw [h₀ κ ν y hκν.ne hs.1 hs.2, zero_mul, ntr, Matrix.trace_zero, mul_zero]
  · have hr (X) := curlRemainder_eq_zero hj V W a (a * (2 * h + 1 : ℕ)) (A := single1 μ s X) hκν.ne
      fun ρ z hz hz' ↦ (single1_apply ..).trans
        (ite_eq_right fun ⟨hρ, hz₀⟩ ↦ hs ⟨hz₀ ▸ hz, hρ ▸ hz₀ ▸ hz'⟩)
    exact (congrArg (fun T ↦ ntr (Z κ ν y * T)) (hr _)).trans
      (by rw [mul_zero, ntr, Matrix.trace_zero, mul_zero])

end MultiscaleAverages

end CoreLean
