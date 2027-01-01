module

public import CoreLean.WilsonLoop.Core.GradientProductGauge
public import CoreLean.WilsonLoop.Core.TransportCorrectionDifference
import CoreLean.LAGridExtend
import CoreLean.WilsonLoop.Core.FirstRemainderLocal
import CoreLean.WilsonLoop.Core.GradientCoefficientDifference
import CoreLean.WilsonLoop.Core.HessCoefficientDifference
import CoreLean.WilsonLoop.Core.SourceMapLocality

/-!
# The tensor form of the local products of two lattices

The gradients of Supplement `prop:two-run-gradients` contain two products of a coefficient with the
curvature: those of `eq:gradient-products` and the commutator part of the Hessian.  Both satisfy
the hypotheses of `lem:two-lattice-products`, and this file applies the lemma to them in a flat
gauge, on the window of the transposed lift.

## Main definitions

* `localProductCoeff first a U A`: the coefficients of the first product (`first = true`) and of
  the commutator part of the Hessian (`first = false`).

## Main statements

* `bondProduct_localProductCoeff_gauge`: the products are gauge covariant.
* `localProductCoeff_mem_lie_and_norm_le`, `norm_localProductCoeff_sub_apply_le`: the coefficients
  preserve `𝔤` and are bounded, and those of two lattices are close.
* `exists_bondProduct_sub_tensor`: the difference of the lifted product of the fine lattice and of
  the coarse product is the divergence of a small tensor up to a small `1`-form.

## References

* Supplement `prop:two-run-gradients`, `eq:gradient-products`, `lem:two-lattice-products`.
-/

public section

noncomputable section

open scoped Matrix.Norms.L2Operator

namespace CoreLean.WilsonLoop

open Lattices SeqDom SequenceAverages SequenceIndex MultiscaleAverages WalkBridge WalkLocal
  WalkFamilies PairConcrete LatticePaths BlockHolonomies RelativeAverage RegularAverages Blocks

variable {N : ℕ} {G : GaugeGroup N}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

open BlockPaths LatticeKappa
variable {n m : ℕ}

/-- **The two coefficient families** of the local products in Supplement `prop:two-run-gradients`:
for `first = true` those of the cubic gradient (`gradientCoeff`, `eq:gradient-products`), and for
`first = false` those of the commutator part of the Hessian (`hessCommCoeff`). -/
@[expose] def localProductCoeff (first : Bool) (a : ℝ) (U : Config N n) (A : Form1 N n) :
    (μ ν : Fin 4) → Site n → Bool → Mat →L[ℂ] Mat :=
  if first then gradientCoeff a U A else hessCommCoeff U A

@[simp]
theorem localProductCoeff_true (a : ℝ) (U : Config N n) (A : Form1 N n) :
    localProductCoeff true a U A = gradientCoeff a U A :=
  rfl

@[simp]
theorem localProductCoeff_false (a : ℝ) (U : Config N n) (A : Form1 N n) :
    localProductCoeff false a U A = hessCommCoeff U A :=
  rfl

theorem bondProduct_localProductCoeff_gauge (first : Bool) (a : ℝ) (U : Config N n) (A : Form1 N n)
    (R : Form2 N n) (u : Site n → GLN) :
    bondProduct (localProductCoeff first a (U.gauge u) (AdF1 u A)) (AdF2 u R) =
      AdF1 u (bondProduct (localProductCoeff first a U A) R) := by
  cases first
  · exact bondProduct_hessCommCoeff_gauge U A R u
  · exact bondProduct_gradientCoeff_gauge a U A R u

/-- The coefficients preserve the real Lie algebra in Supplement `eq:gradient-products`
and the commutator part of `prop:two-run-gradients`. -/
theorem localProductCoeff_mem_lie_and_norm_le [NeZero n] (hG : G.LieInput) (first : Bool) {a M : ℝ}
    (ha : 0 < a) (hM : 0 ≤ M) {U : Config N n} {A : Form1 N n} (i : GradientIndex)
    (x : Site n) (H : ∀ κ y, dinf y x ≤ 2 →
      U κ y ∈ G.carrier ∧ A κ y ∈ G.lie ∧ ‖A κ y‖ ≤ M) {Z : Mat} (hZ : Z ∈ G.lie) :
    localProductCoeff first a U A i.1 i.2.1 x i.2.2 Z ∈ G.lie ∧
      ‖localProductCoeff first a U A i.1 i.2.1 x i.2.2 Z‖ ≤ 6 * M * ‖Z‖ := by
  have h := H i.1 x (by simp)
  have hv := H i.2.1 (x - unit n i.2.1) ((dinf_sub_unit ..).trans (by decide))
  cases first
  · let y := if i.2.2 then x - unit n i.2.1 else x
    have hy : dinf y x ≤ 1 := by unfold y; split <;> simp [dinf_sub_unit]
    have hu := H i.1 y (hy.trans (by decide))
    have h₁ := H i.2.1 y (hy.trans (by decide))
    have h₂ := H i.2.1 (y + unit n i.1) (dinf_add_succ hy)
    have h₃ := H i.1 (if i.2.2 then x - unit n i.2.1 else x + unit n i.2.1) (by
      split <;> first | exact (dinf_sub_unit ..).trans (by decide)
                      | exact (dinf_add_unit ..).trans (by decide))
    exact ⟨hessCommCoeff_mem_lie hG _ _ _ _ hu.1 h₁.1 h₁.2.1 h₂.2.1 h₃.2.1 hZ,
      ContinuousLinearMap.le_of_opNorm_le _ ((norm_hessCommCoeff_le _ _ _ _
        (G.unitary _ hu.1) (G.unitary _ h₁.1) h₁.2.2 h₂.2.2 h₃.2.2).trans (by linarith)) Z⟩
  · exact ⟨gradientCoeff_mem_lie hG a _ _ _ _ hv.1 h.2.1 hv.2.1 hZ,
      ContinuousLinearMap.le_of_opNorm_le _ (norm_gradientCoeff_le ha _ _ _ _
        (G.unitary _ hv.1) h.2.1.1 hv.2.1.1 h.2.2 hv.2.2) Z⟩

/-- Coefficient comparison in Supplement `lem:two-lattice-products` for the two offsets. -/
theorem norm_localProductCoeff_sub_apply_le [NeZero n] [NeZero m] (first : Bool)
    {a b M η : ℝ} (ha : 0 < a) (hb : 0 < b) (hM : 0 ≤ M) (hη : 0 ≤ η)
    (haM : a * M ≤ η) (hbM : b * M ≤ η)
    {U : Config N n} {A : Form1 N n} {V : Config N m} {B : Form1 N m}
    (i : GradientIndex) (x : Site n) (z : Site m)
    (H : ∀ κ y, dinf y x ≤ 2 → IsU (U κ y) ∧ ‖AdL (U κ y) - 1‖ ≤ 2 * η ∧
      IsSelfAdjoint (A κ y) ∧ ‖A κ y‖ ≤ M)
    (J : ∀ κ w, dinf w z ≤ 2 → IsU (V κ w) ∧ ‖AdL (V κ w) - 1‖ ≤ 2 * η ∧
      IsSelfAdjoint (B κ w) ∧ ‖B κ w‖ ≤ M)
    (D : ∀ κ y w, dinf y x ≤ 2 → dinf w z ≤ 2 → ‖B κ w - A κ y‖ ≤ M * η) (Z : Mat) :
    ‖localProductCoeff first b V B i.1 i.2.1 (ofs z (-i.shift.d)) i.2.2 Z -
      localProductCoeff first a U A i.1 i.2.1 x i.2.2 Z‖ ≤ 10 * η * (6 * M) * ‖Z‖ := by
  have hMη := mul_nonneg hM hη
  have hy : dinf (ofs x i.shift.d) x ≤ 1 :=
    GridMaps.dinf_ofs_self_le x (by simpa using i.shift.bound)
  have hw : dinf (ofs z (-i.shift.d)) z ≤ 1 :=
    GridMaps.dinf_ofs_self_le z (by simpa using i.shift.bound)
  cases first
  · let y := ofs x i.shift.d
    have hy' : dinf y x ≤ 2 := hy.trans (by decide)
    have hz : dinf z z ≤ 2 := by simp
    have ht : dinf (if i.2.2 then y else y + unit n i.2.1) x ≤ 2 := by
      split <;> first | exact hy' | exact dinf_add_succ hy
    have hs : dinf (if i.2.2 then z else z + unit m i.2.1) z ≤ 2 := by
      split <;> first | exact hz | exact (dinf_add_unit ..).trans (by decide)
    have hν := H i.2.1 y hy'
    have jν := J i.2.1 z hz
    have hu := dinf_add_succ (μ := i.1) hy
    have hv : dinf (z + unit m i.1) z ≤ 2 := (dinf_add_unit ..).trans (by decide)
    exact norm_hessCommCoeff_apply_sub_le (U := U) (V := V) (A := A) (B := B) i x rfl z
      hν.1 jν.1 (H _ _ hy').2.1 hν.2.1 (J _ _ hz).2.1 jν.2.1
      hν.2.2.2 (H _ _ hu).2.2.2 (H _ _ ht).2.2.2
      jν.2.2.2 (J _ _ hv).2.2.2 (J _ _ hs).2.2.2
      (D _ _ _ hy' hz) (D _ _ _ hu hv) (D _ _ _ ht hs) (by linarith) Z
  · have hy' : dinf x x ≤ 2 := by simp
    have hw' := hw.trans (show 1 ≤ 2 by decide)
    have hp : dinf (x - unit n i.shift.ν) x ≤ 2 := (dinf_sub_unit ..).trans (by decide)
    have hq := dinf_sub_succ (μ := i.shift.ν) hw
    exact i.norm_gradientCoeff_sub_apply_le (U := U) (V := V) (A := A) (B := B) x z
      ha hb hMη (H _ _ hp).1 (J _ _ hq).1 (H _ _ hy').2.2 (H _ _ hp).2.2
      (J _ _ hw').2.2 (J _ _ hq).2.2 (H _ _ hp).2.1 (J _ _ hq).2.1
      (D _ _ _ hy' hw') (D _ _ _ hp hq) (by
        linarith only [hMη, mul_le_mul_of_nonneg_right haM hM,
          mul_le_mul_of_nonneg_right hbM hM]) Z

variable {h k : ℕ}
local notation "Fine" => nn h m (k + 1) 0
local notation "Coarse" => nn h m (k + 1) 1
local notation "L" => (2 * h + 1 : ℕ)
local notation "base" => up h m (k + 1) 0

private theorem dinf_ofs_shift_le {n : ℕ} [NeZero n] (i : GradientIndex) (y : Site n) :
    dinf (ofs y i.shift.d) y ≤ 1 :=
  GridMaps.dinf_ofs_self_le y (by simpa using i.shift.bound)

private theorem dinf_up_ofs_shift_le (i : GradientIndex) (y : Site Coarse) :
    dinf (base (ofs y i.shift.d)) (base y) ≤ L :=
  (dinf_up_le (Nat.succ_pos k) _ _).trans
    (mul_le_of_le_one_right (by omega) (dinf_ofs_shift_le i y))

/-- The fine sites which the average of `2`-forms reads for the coarse product at `y` lie within
`5h + 2` of the centre of the block of `y`. -/
private theorem dinf_up_le_of_mem_boxR_shift (i : GradientIndex) (y : Site Coarse) {z}
    (hz : z ∈ boxR (base (ofs y i.shift.d)) (loD h) (hiD h i.shift.ν i.shift.κ)) :
    dinf z (base y) ≤ 5 * h + 2 := by
  refine (dinf_triangle _ _ _).trans ((add_le_add
    (dinf_le_of_mem_boxR_of_bounds (d := 3 * h + 1) hz ?_) (dinf_up_ofs_shift_le i y)).trans
    (by omega))
  simp only [loD, hiD]
  intro σ
  split <;> omega

/-- Supplement `lem:two-lattice-products` for either family of 24 triples in the flat gauge.
The coefficient and curvature bounds are unscaled. Only values in the lift window enter. -/
theorem exists_bondProduct_sub_tensor (hG : G.LieInput) (hh : 1 ≤ h)
    (e : Coarse = n) (first : Bool) (S : Set (Site Coarse)) {a b M D η r K : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hM : 0 ≤ M) (hD : 0 ≤ D) (hr : 0 ≤ r) (hrη : r ≤ η)
    (haM : a * M ≤ η) (hbM : b * M ≤ η)
    (U : Config N n) (V : Config N Fine) (A : Form1 N n) (B : Form1 N Fine)
    (F : Form2 N n) (R : Form2 N Fine) (hV : IsGField G V)
    (H : ∀ y ∈ S, ∀ κ x, dinf x (Site.cast e y) ≤ 2 →
      U κ x ∈ G.carrier ∧ ‖(U κ x : Mat) - 1‖ ≤ η ∧ A κ x ∈ G.lie ∧ ‖A κ x‖ ≤ M)
    (J : ∀ y ∈ S, ∀ κ z, dinf z (base y) ≤ 8 * L →
      ‖(V κ z : Mat) - 1‖ ≤ r / L ∧ B κ z ∈ G.lie ∧ ‖B κ z‖ ≤ M)
    (E : ∀ y ∈ S, ∀ κ x z, dinf x (Site.cast e y) ≤ 2 → dinf z (base y) ≤ 8 * L →
      ‖B κ z - A κ x‖ ≤ M * η)
    (hR : ∀ μ κ z, PlaqIn (liftWindow S) μ κ z → R μ κ z ∈ G.lie ∧ ‖R μ κ z‖ ≤ D)
    (hF : ∀ y ∈ S, ∀ μ κ w, dinf w y ≤ 1 → F μ κ (Site.cast e w) ∈ G.lie ∧
      ‖F μ κ (Site.cast e w) - Q2step h m (k + 1) 0 V R μ κ w‖ ≤ 10 * η * D)
    (hT : IsNearTranspose (straightLiftWeight (Nat.succ_pos k))
      (straightLiftT V (Nat.succ_pos k) ⊤) (G.lieSubmodule hG) (fun _ ↦ S) K r) :
    ∃ (Y : Form2 N n) (p : Form1 N n),
      (∀ ρ μ x, Y ρ μ x ∈ G.lie ∧
        ‖Y ρ μ x‖ ≤ 24 * (13 ^ 4 * (2 * (L : ℝ) + 1) * (6 * M * D) * a)) ∧
      ∀ μ y, y ∈ S →
        straightLiftT V (Nat.succ_pos k) ⊤ (bondProduct (localProductCoeff first b V B) R) μ y -
          bondProduct (localProductCoeff first a U A) F μ (Site.cast e y) =
            Ds1 a 1 (fun ρ ↦ Y ρ μ) (Site.cast e y) + p μ (Site.cast e y) ∧
        p μ (Site.cast e y) ∈ G.lie ∧
          ‖p μ (Site.cast e y)‖ ≤ 24 * (6 * M * D) * (2 * (10 * η) + (K + 8) * r) := by
  subst n
  have hη := hr.trans hrη
  let c := localProductCoeff first a U A
  let d := localProductCoeff first b V B
  refine Exists.elim (exists_localFormProduct_tensor (N := N) (h := h) (m := m)
    (k := k + 1) (j := 0) (V := G.lieSubmodule hG) (C := 6 * M) (D := D) (η := 10 * η)
    (Nat.succ_pos k) (isUnitStencil_straightLiftWeight h m (Nat.succ_pos k)) ha hr
    (by positivity) hD (by positivity) GradientIndex.shift (fun _ ↦ S)
    (fun i x ↦ (c i.1 i.2.1 x i.2.2).toLinearMap.restrictScalars ℝ)
    (fun i ↦ {x | ofs x i.shift.d ∈ liftWindow S}.indicator
      (fun x ↦ (d i.1 i.2.1 x i.2.2).toLinearMap.restrictScalars ℝ))
    F (interiorPlaq (liftWindow S) R) hV.gauge ?_ ?_ ?_ ?_ ?_ ?_
    (straightLiftT V (Nat.succ_pos k) ⊤) K hT) ?_
  · intro i y hy κ z hz
    exact (J y hy κ z ((dinf_up_le_of_mem_boxR_shift i y hz.1).trans (by omega))).1
  · intro i z
    by_cases hz : PlaqIn (liftWindow S) i.shift.ν i.shift.κ z
    · rw [interiorPlaq_apply_of_plaqIn R hz]
      exact hR _ _ _ hz
    · rw [interiorPlaq, Set.indicator_of_notMem
        (s := {x | PlaqIn (liftWindow S) i.shift.ν i.shift.κ x}) hz, norm_zero]
      exact ⟨G.zero_mem_lie, hD⟩
  · intro i y hy
    rw [Q2step_apply_congr V (F' := R) fun w hw ↦ interiorPlaq_apply_of_plaqIn R
      (plaqIn_liftWindow hy _ _ ((dinf_triangle _ _ _).trans ((add_le_add
        (GridMaps.dinf_ofs_self_le _ (B := 5 * h) (by exact_mod_cast hw))
        (dinf_up_ofs_shift_le i y)).trans (by omega))))]
    exact hF y hy _ _ _ (dinf_ofs_shift_le i y)
  · intro i y hy Z hZ
    exact localProductCoeff_mem_lie_and_norm_le hG first ha hM (U := U) (A := A) i y (fun κ x hx ↦
      ⟨(H y hy κ x hx).1, (H y hy κ x hx).2.2⟩) hZ
  · intro i x Z hZ
    by_cases hx : ofs x i.shift.d ∈ liftWindow S
    · rw [Set.indicator_of_mem (s := {x | ofs x i.shift.d ∈ liftWindow S}) hx]
      obtain ⟨y, hy, hz⟩ := hx
      refine localProductCoeff_mem_lie_and_norm_le hG first hb hM (U := V) (A := B) i x
        (fun κ w hw ↦ ⟨hV _ _, (J y hy κ w ?_).2⟩) hZ
      have := (dinf_triangle x _ _).trans (add_le_add
        ((dinf_comm ..).trans_le (GridMaps.dinf_ofs_self_le x (B := 1)
          (by simpa using i.shift.bound))) hz)
      exact (dinf_triangle _ _ _).trans ((add_le_add hw this).trans (by omega))
    · rw [Set.indicator_of_notMem (s := {x | ofs x i.shift.d ∈ liftWindow S}) hx,
        LinearMap.zero_apply, norm_zero]
      exact ⟨G.zero_mem_lie, by positivity⟩
  · intro i y hy z hz Z _
    have hz' := dinf_up_le_of_mem_boxR_shift i y hz.1
    have hw {w} (h : dinf w z ≤ 2) : dinf w (base y) ≤ 8 * L :=
      (dinf_triangle _ _ _).trans ((add_le_add h hz').trans (by omega))
    rw [Set.indicator_of_mem (s := {x | ofs x i.shift.d ∈ liftWindow S}) (by
      rw [Set.mem_ofPred_eq, ofs_ofs, neg_add_cancel, ofs_zero]
      exact ⟨y, hy, by omega⟩)]
    refine norm_localProductCoeff_sub_apply_le first ha hb hM hη haM hbM (U := U) (V := V) (A := A)
      (B := B) i y z ?_ ?_ (fun κ x w hx h ↦ E y hy κ x w hx (hw h)) Z
    · intro κ x hx
      obtain ⟨hu, he, hm, hn⟩ := H y hy κ x hx
      exact ⟨G.unitary _ hu, norm_AdL_sub_one_le (G.unitary _ hu) he, hm.1, hn⟩
    · intro κ w h
      obtain ⟨he, hm, hn⟩ := J y hy κ w (hw h)
      have hv := G.unitary _ (hV κ w)
      exact ⟨hv, norm_AdL_sub_one_le hv (he.trans ((div_le_self hr
        (by exact_mod_cast Nat.le_add_left 1 (2 * _))).trans hrη)), hm.1, hn⟩
  · rintro Y ⟨p, hY, hp⟩
    rw [card_gradientIndex] at hY hp
    refine ⟨Y, p, hY, fun μ y hy ↦ ?_⟩
    obtain ⟨he, hm, hn⟩ := hp μ y hy
    refine ⟨(congrArg₂ (· - ·) ?_ (congrFun (congrFun
      (bondProduct_eq_localFormProduct c F) μ) y)).trans he, hm, hn⟩
    refine straightLiftT_congr_form (k := k + 1) (j := 0) (Nat.succ_pos k) V y
      (fun κ b hb ↦ ?_) μ
    rw [bondProduct_eq_localFormProduct]
    refine (localFormProduct_indicator fun i _ ↦ plaqIn_liftWindow hy _ _ ?_).symm
    exact (dinf_triangle _ _ _).trans ((add_le_add
      (GridMaps.dinf_ofs_self_le b (B := 1) (by simpa using i.shift.bound)) hb).trans (by omega))

end CoreLean.WilsonLoop
