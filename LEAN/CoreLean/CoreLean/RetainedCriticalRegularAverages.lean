module

public import CoreLean.RetainedCriticalRegularVariation
public import CoreLean.RelativeAverageTransfer
public import CoreLean.SFTwoLayers

@[expose] public section

/-! Transfer of the physical averages through matched integer boxes on
different tori. -/

namespace CoreLean.RetainedVariational

open Lattices LatticePaths RelativeAverage MultiscaleAverages BlockPaths RetainedGauge
  SeqDom SequenceAverages SequenceIndex RetainedInteriorStraddling SFBounds BlockFormDirichlet.LayerBump
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "logUnit" => fun g : Matˣ => LogM (g : Mat)

private def criticalRegularReferenceForm (n h : ℕ) [NeZero n] (y : Site n) :
    Form1 N n →L[ℂ] Form1 N (4 * h + 2) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun B => refForm h B y
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

private def criticalRegularExtendReference (n h : ℕ) [NeZero n] (y : Site n) :
    Form1 N (4 * h + 2) →L[ℂ] Form1 N n :=
  LinearMap.toContinuousLinearMap
    { toFun := fun B i x => B i (ofs 0 (AxialReference.rep y h x))
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

private theorem critical_regular_reference_rightInverse {n h : ℕ} [NeZero n]
    (hn : 4 * h + 2 ≤ n) (y : Site n) :
    Function.RightInverse (criticalRegularExtendReference (N := N) n h y)
      (criticalRegularReferenceForm n h y) := by
  intro B
  funext i z
  let v := AxialReference.rep (0 : Site (4 * h + 2)) h z
  have hv (σ : Fin 4) : -(h : ℤ) ≤ v σ ∧ v σ ≤ (n : ℤ) - 1 - h := by
    have h₀ := AxialReference.rep_range (0 : Site (4 * h + 2)) h z σ
    have hN : ((4 * h + 2 : ℕ) : ℤ) ≤ n := by exact_mod_cast hn
    exact ⟨h₀.1, h₀.2.trans (by omega)⟩
  change B i (ofs 0 (AxialReference.rep y h (ofs y v))) = B i z
  rw [AxialReference.rep_ofs y h hv, StraightExtension.ofs_rep]

private theorem critical_regular_Qlin_reference {n h : ℕ} [NeZero n]
    (hn : 4 * h + 2 ≤ n) (V : Config N n) (B : Form1 N n) (y : Site n) (i : Fin 4) :
    Qlin V y i h B = Qlin (refConfig h V y) 0 i h (refForm h B y) := by
  let R : Form1 N n →L[ℂ] Form1 N (4 * h + 2) := criticalRegularReferenceForm n h y
  let E : Form1 N (4 * h + 2) →L[ℂ] Form1 N n := criticalRegularExtendReference n h y
  let F := fun B' : Form1 N n => relLog V B' y i h
  let F' := fun B' : Form1 N (4 * h + 2) => relLog (refConfig h V y) B' 0 i h
  have hF : F = F' ∘ R := funext fun B' => by
    change relLog V B' y i h = relLog (refConfig h V y) (refForm h B' y) 0 i h
    simp only [relLog, relAvg_reference h V B' y i]
  have hsub : F' = F ∘ E := funext fun B' => by
    rw [hF]
    exact congrArg F' (critical_regular_reference_rightInverse hn y B').symm
  have hD : fderiv ℂ F 0 = (fderiv ℂ F' 0).comp R := by
    by_cases hd : DifferentiableAt ℂ F' 0
    · have hdR : DifferentiableAt ℂ F' (R 0) := by simpa only [map_zero] using hd
      rw [hF, fderiv_comp 0 hdR R.differentiableAt, R.fderiv, map_zero]
    have hdf : ¬ DifferentiableAt ℂ F 0 := by
      intro hdF
      have hE : DifferentiableAt ℂ F (E 0) := by simpa only [map_zero] using hdF
      apply hd
      rw [hsub]
      exact hE.comp 0 E.differentiableAt
    rw [fderiv_zero_of_not_differentiableAt hdf, fderiv_zero_of_not_differentiableAt hd]
    rfl
  change (((2 * h + 1 : ℕ) : ℂ)⁻¹ • fderiv ℂ F 0) B =
    (((2 * h + 1 : ℕ) : ℂ)⁻¹ • fderiv ℂ F' 0) (R B)
  rw [hD]
  rfl

/-- The relative-average derivative is the same on matching integer
boxes, including when the common reference function is singular. -/
theorem critical_regular_Qlin_transfer {n n' h : ℕ} [NeZero n] [NeZero n']
    (hn : 4 * h + 2 ≤ n) (hn' : 4 * h + 2 ≤ n')
    (V : Config N n) (V' : Config N n') (B : Form1 N n) (B' : Form1 N n')
    (y : Site n) (y' : Site n') (i : Fin 4) (hA : Agree h V B y V' B' y') :
    Qlin V y i h B = Qlin V' y' i h B' := by
  have hBox (z : Site (4 * h + 2)) : InR h (AxialReference.rep 0 h z) := by
    intro ν
    have h := AxialReference.rep_range (0 : Site (4 * h + 2)) h z ν
    exact ⟨h.1, h.2.trans (by push_cast; omega)⟩
  have hRef : refConfig h V y = refConfig h V' y' := by
    funext ν z
    exact (hA _ (hBox z) ν).1
  have hRefB : refForm h B y = refForm h B' y' := by
    funext ν z
    exact (hA _ (hBox z) ν).2
  rw [critical_regular_Qlin_reference hn, critical_regular_Qlin_reference hn', hRef, hRefB]

/-- Two averaging cones are matched when they read the same initial
configuration and variation at each corresponding offset. At each
higher level the lower boxes include all offsets used by the average. -/
def CriticalRegularAveragingAgreement (h m m' k : ℕ)
    (U : Config N (nn h m k 0)) (U' : Config N (nn h m' k 0))
    (A : Form1 N (nn h m k 0)) (A' : Form1 N (nn h m' k 0)) :
    ∀ j, Fin 4 → Site (nn h m k j) → Site (nn h m' k j) → Prop
  | 0, i, x, x' => U i x = U' i x' ∧ A i x = A' i x'
  | j + 1, _, x, x' => ∀ v, InR h v → ∀ i,
    CriticalRegularAveragingAgreement h m m' k U U' A A' j i
      (ofs (up h m k j x) v) (ofs (up h m' k j x') v)

/-- Matching averaging cones give the same physical nonlinear averages
and the same linear variations at the final bond. -/
theorem critical_regular_averaging_transfer (h m m' k : ℕ)
    (U : Config N (nn h m k 0)) (U' : Config N (nn h m' k 0))
    (A : Form1 N (nn h m k 0)) (A' : Form1 N (nn h m' k 0)) :
    ∀ j ≤ k, ∀ i x x', CriticalRegularAveragingAgreement h m m' k U U' A A' j i x x' →
      Mpow h m k (fun _ => True) logUnit U j i x = Mpow h m' k (fun _ => True) logUnit U' j i x' ∧
      Qcomp h m k (fun _ => True) logUnit U j A i x =
        Qcomp h m' k (fun _ => True) logUnit U' j A' i x' := by
  intro j
  induction j with
  | zero => exact fun _ _ _ _ hA => hA
  | succ j ih =>
    intro hj i x x' hA
    let V := Mpow h m k (fun _ => True) logUnit U j
    let V' := Mpow h m' k (fun _ => True) logUnit U' j
    let B := Qcomp h m k (fun _ => True) logUnit U j A
    let B' := Qcomp h m' k (fun _ => True) logUnit U' j A'
    let y := up h m k j x
    let y' := up h m' k j x'
    have hAgree : Agree h V B y V' B' y' := by
      intro v hv ν
      exact ih (Nat.le_of_succ_le hj) ν (ofs y v) (ofs y' v) (hA v hv ν)
    constructor
    · change Mcfg h m k (fun _ => True) logUnit j V i x =
        Mcfg h m' k (fun _ => True) logUnit j V' i x'
      rw [Mcfg_LogM, Mcfg_LogM]
      exact (avgM_agree i hAgree).1
    · change Qlin V y i h B = Qlin V' y' i h B'
      exact critical_regular_Qlin_transfer (CoreLean.MultiscaleAverages.four_mul_add_two_le_nn h m k j hj)
        (CoreLean.MultiscaleAverages.four_mul_add_two_le_nn h m' k j hj) V V' B B' y y' i hAgree

/-- Reduction between two tori for which the larger period is a
multiple of the smaller period. -/
def criticalRegularPeriodReduction {n n' : ℕ} (hd : n ∣ n') (x : Site n') : Site n :=
  fun ν => ZMod.castHom hd (ZMod n) (x ν)

theorem critical_regular_periodReduction_ofs {n n' : ℕ} (hd : n ∣ n') (x : Site n')
    (v : Fin 4 → ℤ) :
    criticalRegularPeriodReduction hd (ofs x v) = ofs (criticalRegularPeriodReduction hd x) v := by
  funext ν
  change ZMod.castHom hd (ZMod n) (x ν + (v ν : ZMod n')) =
    ZMod.castHom hd (ZMod n) (x ν) + (v ν : ZMod n)
  rw [map_add, map_intCast]

/-- The actual mean transport and its logarithms are unchanged by
periodic pullback. -/
theorem critical_regular_periodic_transports {n n' : ℕ} [NeZero n] [NeZero n']
    (hd : n ∣ n') (U : Config N n) (y : Site n') (h : ℕ) (p : Pts h) :
    let V : Config N n' := fun i z => U i (criticalRegularPeriodReduction hd z)
    trans V y h p = trans U (criticalRegularPeriodReduction hd y) h p ∧
    expsG V y h p = expsG U (criticalRegularPeriodReduction hd y) h p := by
  intro V
  have hAgree : RelativeAverage.Agree h V (0 : Form1 N n') y U
      (0 : Form1 N n) (criticalRegularPeriodReduction hd y) := by
    intro d _ i
    refine ⟨?_, rfl⟩
    change U i (criticalRegularPeriodReduction hd (ofs y d)) = _
    rw [critical_regular_periodReduction_ofs]
  have hEnd : EndOK h 0 := fun i => by simp; omega
  have hHol (Γ : Ords (offP h p)) :
      holG V y h p Γ = holG U (criticalRegularPeriodReduction hd y) h p Γ := by
    simpa only [ofs_zero] using (holG_agree hAgree hEnd p Γ).1
  exact ⟨by simpa only [ofs_zero] using (trans_agree hAgree hEnd p).1,
    funext fun i => by simp only [expsG, hHol]⟩

theorem critical_regular_period_dvd (h : ℕ) {m m' : ℕ} (hm : m ≤ m') (k j : ℕ) :
    nn h m k j ∣ nn h m' k j := by
  unfold nn
  exact Nat.mul_dvd_mul_left _ (pow_dvd_pow _ (Nat.add_le_add_right hm _))

theorem critical_regular_periodReduction_up (h : ℕ) {m m' : ℕ} (hm : m ≤ m') (k j : ℕ)
    (hj : j < k) (y : Site (nn h m' k (j + 1))) :
    criticalRegularPeriodReduction (critical_regular_period_dvd h hm k j) (up h m' k j y) =
      up h m k j (criticalRegularPeriodReduction (critical_regular_period_dvd h hm k (j + 1)) y) := by
  funext ν
  let q := y ν
  let d := critical_regular_period_dvd h hm k (j + 1)
  have hVal : (ZMod.castHom d (ZMod (nn h m k (j + 1))) q).val =
      q.val % nn h m k (j + 1) := by
    rw [ZMod.castHom_apply, ZMod.cast_eq_val, ZMod.val_natCast]
  change ZMod.castHom (critical_regular_period_dvd h hm k j) (ZMod (nn h m k j))
      (((2 * h + 1) * q.val : ℕ) : ZMod (nn h m' k j)) =
    (((2 * h + 1) * (ZMod.castHom d (ZMod (nn h m k (j + 1))) q).val : ℕ) : ZMod (nn h m k j))
  rw [map_natCast, hVal, ZMod.natCast_eq_natCast_iff', nn_succ h m k j hj]
  simp only [Nat.mul_mod_mul_left, Nat.mod_mod]

private theorem critical_regular_lift_up_fibre (h : ℕ) {m m' : ℕ} (hm : m ≤ m') (k j : ℕ)
    (hj : j < k) (x : Site (nn h m k (j + 1))) (z : Site (nn h m' k j))
    (hz : criticalRegularPeriodReduction (critical_regular_period_dvd h hm k j) z = up h m k j x) :
    ∃ y : Site (nn h m' k (j + 1)), up h m' k j y = z ∧
      criticalRegularPeriodReduction (critical_regular_period_dvd h hm k (j + 1)) y = x := by
  let L := 2 * h + 1
  have hL : 0 < L := by omega
  let y : Site (nn h m' k (j + 1)) := fun ν => (((z ν).val / L : ℕ) : ZMod (nn h m' k (j + 1)))
  have hMap : up h m' k j y = z := by
    funext ν
    have hRec : L * nn h m' k (j + 1) = nn h m' k j := (nn_succ h m' k j hj).symm
    have hRec₀ : L * nn h m k (j + 1) = nn h m k j := (nn_succ h m k j hj).symm
    have hSmall : L * (x ν).val < nn h m k j := by
      rw [← hRec₀]
      exact Nat.mul_lt_mul_of_pos_left (ZMod.val_lt (x ν)) hL
    have hMod := congrArg ZMod.val (congrFun hz ν)
    change (ZMod.castHom (critical_regular_period_dvd h hm k j) (ZMod (nn h m k j)) (z ν)).val =
      ((L * (x ν).val : ℕ) : ZMod (nn h m k j)).val at hMod
    rw [ZMod.castHom_apply, ZMod.cast_eq_val, ZMod.val_natCast, ZMod.val_cast_of_lt hSmall] at hMod
    have hDL : L ∣ nn h m k j := hRec₀ ▸ dvd_mul_right L (nn h m k (j + 1))
    have hRem : (z ν).val % L = 0 := by
      rw [← Nat.mod_mod_of_dvd (z ν).val hDL, hMod, Nat.mul_mod_right]
    have hDiv : (z ν).val / L < nn h m' k (j + 1) := by
      apply (Nat.div_lt_iff_lt_mul hL).2
      rw [Nat.mul_comm, hRec]
      exact ZMod.val_lt (z ν)
    have hv : (y ν).val = (z ν).val / L := ZMod.val_cast_of_lt hDiv
    change ((L * (y ν).val : ℕ) : ZMod (nn h m' k j)) = z ν
    rw [hv, Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hRem), ZMod.natCast_zmod_val]
  refine ⟨y, hMap, up_injective h m k j hj ?_⟩
  rw [← critical_regular_periodReduction_up h hm k j hj, hMap, hz]

/-- The lifts of a site at an offset from a coarse centre are exactly
the same offsets from the lifts of that centre. -/
theorem critical_regular_period_fibre_sum {F : Type*} [AddCommMonoid F]
    (h : ℕ) {m m' : ℕ} (hm : m ≤ m') (k j : ℕ) (hj : j < k)
    (x : Site (nn h m k (j + 1))) (v : Fin 4 → ℤ) (f : Site (nn h m' k j) → F) :
    (∑ z ∈ Finset.univ.filter
      (fun z => criticalRegularPeriodReduction (critical_regular_period_dvd h hm k j) z =
        ofs (up h m k j x) v), f z) =
    ∑ y ∈ Finset.univ.filter
      (fun y => criticalRegularPeriodReduction (critical_regular_period_dvd h hm k (j + 1)) y = x),
      f (ofs (up h m' k j y) v) := by
  classical
  symm
  apply Finset.sum_bij (fun y _ => ofs (up h m' k j y) v)
  · intro y hy
    have hr := (Finset.mem_filter.mp hy).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rw [critical_regular_periodReduction_ofs, critical_regular_periodReduction_up h hm k j hj, hr]
  · intro y _ z _ hEq
    apply up_injective h m' k j hj
    exact add_right_cancel hEq
  · intro z hz
    have hr := (Finset.mem_filter.mp hz).2
    let z₀ := ofs z (-v)
    have h₀ : criticalRegularPeriodReduction (critical_regular_period_dvd h hm k j) z₀ = up h m k j x := by
      rw [show z₀ = ofs z (-v) from rfl, critical_regular_periodReduction_ofs, hr, ofs_ofs, add_neg_cancel,
        ofs_zero]
    obtain ⟨y, hy, hRed⟩ := critical_regular_lift_up_fibre h hm k j hj x z₀ h₀
    refine ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hRed⟩, ?_⟩
    rw [hy, show z₀ = ofs z (-v) from rfl, ofs_ofs, neg_add_cancel, ofs_zero]
  · intros
    rfl

/-- The linear pushforward takes the sum over the complete fibre of
each site of the smaller torus. -/
def criticalRegularPeriodPush {n n' : ℕ} [NeZero n'] (hd : n ∣ n') (B : Form1 N n') : Form1 N n := by
  classical
  exact fun i x => ∑ y ∈ Finset.univ.filter (fun y => criticalRegularPeriodReduction hd y = x), B i y

private theorem critical_regular_period_qlin_push (h : ℕ) {m m' : ℕ} (hm : m ≤ m') (k j : ℕ)
    (hj : j < k) (V : Config N (nn h m k j)) (V' : Config N (nn h m' k j))
    (B' : Form1 N (nn h m' k j)) (i : Fin 4) (x : Site (nn h m k (j + 1)))
    (hV : ∀ ν z, V' ν z = V ν (criticalRegularPeriodReduction (critical_regular_period_dvd h hm k j) z)) :
    Qlin V (up h m k j x) i h (criticalRegularPeriodPush (critical_regular_period_dvd h hm k j) B') =
      ∑ y ∈ Finset.univ.filter
        (fun y => criticalRegularPeriodReduction (critical_regular_period_dvd h hm k (j + 1)) y = x),
        Qlin V' (up h m' k j y) i h B' := by
  classical
  let d := critical_regular_period_dvd h hm k j
  let d' := critical_regular_period_dvd h hm k (j + 1)
  let red := criticalRegularPeriodReduction d
  let red' := criticalRegularPeriodReduction d'
  have hSurj : Function.Surjective red' := by
    intro x₀
    choose y hy using fun ν => ZMod.castHom_surjective d' (x₀ ν)
    exact ⟨y, funext hy⟩
  obtain ⟨x₀, hx₀⟩ := hSurj x
  let Y := Finset.univ.filter (fun y => red' y = x)
  let z := up h m k j x
  let z₀ := up h m' k j x₀
  let shifted (y : Site (nn h m' k (j + 1))) : Form1 N (nn h m' k j) :=
    fun ν q => B' ν (q + (up h m' k j y - z₀))
  let B₀ : Form1 N (nn h m' k j) := ∑ y ∈ Y, shifted y
  let B := criticalRegularPeriodPush d B'
  have hn := CoreLean.MultiscaleAverages.four_mul_add_two_le_nn h m k j hj
  have hn' := CoreLean.MultiscaleAverages.four_mul_add_two_le_nn h m' k j hj
  have hUp (y : Site (nn h m' k (j + 1))) (hy : red' y = x) :
      red (up h m' k j y) = z := by
    calc
      _ = up h m k j (red' y) := critical_regular_periodReduction_up h hm k j hj y
      _ = z := congrArg (up h m k j) hy
  have hz₀ : red z₀ = z := hUp x₀ hx₀
  have hShift (y : Site (nn h m' k (j + 1))) (v : Fin 4 → ℤ) (ν : Fin 4) :
      shifted y ν (ofs z₀ v) = B' ν (ofs (up h m' k j y) v) := by
    change B' ν (ofs z₀ v + (up h m' k j y - z₀)) = _
    congr 1
    unfold ofs
    abel
  have hAgree : Agree h V B z V' B₀ z₀ := by
    intro v _ ν
    constructor
    · have hz : red (ofs z₀ v) = ofs z v :=
        (critical_regular_periodReduction_ofs d z₀ v).trans (congrArg (fun z => ofs z v) hz₀)
      exact (congrArg (V ν) hz).symm.trans (hV ν (ofs z₀ v)).symm
    · change (∑ q ∈ Finset.univ.filter (fun q => red q = ofs z v), B' ν q) =
        ((∑ y ∈ Y, shifted y) ν) (ofs z₀ v)
      simp only [Finset.sum_apply, hShift]
      exact critical_regular_period_fibre_sum h hm k j hj x v (B' ν)
  have hOne (y : Site (nn h m' k (j + 1))) (hy : y ∈ Y) :
      Qlin V' z₀ i h (shifted y) = Qlin V' (up h m' k j y) i h B' := by
    have hY : red' y = x := (Finset.mem_filter.mp hy).2
    have hZ : red (up h m' k j y) = z := hUp y hY
    have hMatch : Agree h V' (shifted y) z₀ V' B' (up h m' k j y) := by
      intro v _ ν
      refine ⟨?_, hShift y v ν⟩
      rw [hV, hV, critical_regular_periodReduction_ofs, critical_regular_periodReduction_ofs]
      change V ν (ofs (red z₀) v) = V ν (ofs (red (up h m' k j y)) v)
      rw [hz₀, hZ]
    exact critical_regular_Qlin_transfer hn' hn' V' V' (shifted y) B' z₀ (up h m' k j y) i hMatch
  change Qlin V z i h B = ∑ y ∈ Y, Qlin V' (up h m' k j y) i h B'
  rw [critical_regular_Qlin_transfer hn hn' V V' B B₀ z z₀ i hAgree]
  unfold B₀
  rw [map_sum]
  exact Finset.sum_congr rfl hOne

/-- Periodic pullback commutes with the actual averages and
linearised averages on every level. -/
theorem critical_regular_averaging_periodic_pullback (h : ℕ) {m m' : ℕ} (hm : m ≤ m') (k : ℕ)
    (U : Config N (nn h m k 0)) (A : Form1 N (nn h m k 0)) :
    let red := fun j => criticalRegularPeriodReduction (critical_regular_period_dvd h hm k j)
    let U' : Config N (nn h m' k 0) := fun i x => U i (red 0 x)
    let A' : Form1 N (nn h m' k 0) := fun i x => A i (red 0 x)
    ∀ j ≤ k, ∀ i (x : Site (nn h m' k j)),
      Mpow h m k (fun _ => True) logUnit U j i (red j x) =
        Mpow h m' k (fun _ => True) logUnit U' j i x ∧
      Qcomp h m k (fun _ => True) logUnit U j A i (red j x) =
        Qcomp h m' k (fun _ => True) logUnit U' j A' i x := by
  intro red U' A' j hj i x
  have hMatch (l : ℕ) (hl : l ≤ k) (i : Fin 4) (y : Site (nn h m' k l)) :
      CriticalRegularAveragingAgreement h m m' k U U' A A' l i (red l y) y := by
    induction l generalizing i with
    | zero => exact ⟨rfl, rfl⟩
    | succ l ih =>
      intro v _ ν
      have hLower := ih (Nat.le_of_succ_le hl) ν (ofs (up h m' k l y) v)
      have hOfs : red l (ofs (up h m' k l y) v) = ofs (up h m k l (red (l + 1) y)) v := by
        dsimp only [red]
        rw [critical_regular_periodReduction_ofs, critical_regular_periodReduction_up h hm k l hl]
      rwa [hOfs] at hLower
  exact critical_regular_averaging_transfer h m m' k U U' A A' j hj i (red j x) x (hMatch j hj i x)

/-- For a periodic background, summing arbitrary variations over the
fibres commutes with the iterated linearised averages. -/
theorem critical_regular_averaging_periodic_push (h : ℕ) {m m' : ℕ} (hm : m ≤ m') (k : ℕ)
    (U : Config N (nn h m k 0)) (B' : Form1 N (nn h m' k 0)) :
    let red := fun j => criticalRegularPeriodReduction (critical_regular_period_dvd h hm k j)
    let U' : Config N (nn h m' k 0) := fun i x => U i (red 0 x)
    let B := criticalRegularPeriodPush (critical_regular_period_dvd h hm k 0) B'
    ∀ j ≤ k, Qcomp h m k (fun _ => True) logUnit U j B =
      criticalRegularPeriodPush (critical_regular_period_dvd h hm k j)
        (Qcomp h m' k (fun _ => True) logUnit U' j B') := by
  intro red U' B j hj
  induction j with
  | zero => rfl
  | succ j ih =>
    have hj' : j < k := hj
    let V := Mpow h m k (fun _ => True) logUnit U j
    let V' := Mpow h m' k (fun _ => True) logUnit U' j
    let A := Qcomp h m k (fun _ => True) logUnit U j B
    let A' := Qcomp h m' k (fun _ => True) logUnit U' j B'
    have hA : A = criticalRegularPeriodPush (critical_regular_period_dvd h hm k j) A' := ih hj'.le
    have hV (ν : Fin 4) (z : Site (nn h m' k j)) : V' ν z = V ν (red j z) :=
      ((critical_regular_averaging_periodic_pullback h hm k U B j hj'.le ν z).1).symm
    funext i x
    change Qlin V (up h m k j x) i h A =
      ∑ y ∈ Finset.univ.filter (fun y => red (j + 1) y = x),
        Qlin V' (up h m' k j y) i h A'
    rw [hA]
    exact critical_regular_period_qlin_push h hm k j hj' V V' A' i x hV

theorem critical_regular_periodReduction_cover {n n' : ℕ} (hd : n ∣ n') (x : CoverSite) :
    criticalRegularPeriodReduction hd (reduceCover n' x) = reduceCover n x := by
  funext ν
  exact map_intCast (ZMod.castHom hd (ZMod n)) (x ν)

/-- The sum over the full period fibre equals the sum over the
embedded covering support of the variation. -/
theorem critical_regular_cover_push_eq_period_push {n n' : ℕ} [NeZero n] [NeZero n']
    (hd : n ∣ n') (P : Finset CoverSite) (B : Form1 N n')
    (hInj : Set.InjOn (reduceCover n') (↑P : Set CoverSite))
    (hSupp : ∀ i x, x ∉ (reduceCover n') '' (↑P : Set CoverSite) → B i x = 0) :
    criticalRegularPushForm n P (fun i y => B i (reduceCover n' y)) = criticalRegularPeriodPush hd B := by
  classical
  funext i x
  let F := P.filter (fun y => reduceCover n y = x)
  let F' := Finset.univ.filter (fun z => criticalRegularPeriodReduction hd z = x)
  let im := F.image (reduceCover n')
  have him : im ⊆ F' := by
    intro z hz
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hz
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, (critical_regular_periodReduction_cover hd y).trans (Finset.mem_filter.mp hy).2⟩
  have hZero (z : Site n') (hz : z ∈ F') (hOff : z ∉ im) : B i z = 0 := by
    apply hSupp i z
    rintro ⟨y, hy, rfl⟩
    exact hOff (Finset.mem_image.mpr ⟨y,
      Finset.mem_filter.mpr ⟨hy,
        (critical_regular_periodReduction_cover hd y).symm.trans (Finset.mem_filter.mp hz).2⟩, rfl⟩)
  change (∑ y ∈ F, B i (reduceCover n' y)) = ∑ z ∈ F', B i z
  rw [← Finset.sum_subset him hZero]
  symm
  exact Finset.sum_image fun y hy z hz h => hInj (Finset.mem_filter.mp hy).1 (Finset.mem_filter.mp hz).1 h

/-- A change of the background outside the collar of a variation has no
effect on any averaged variation whose two-block diameter fits in the collar. -/
theorem critical_regular_averaging_same_on_collar [NeZero N]
    (S : SeqDom) (U V : Config N (SequenceAverages.N0 S))
    (B : Form1 N (SequenceAverages.N0 S)) (P Q : Set (Site (SequenceAverages.N0 S)))
    {t : ℕ} (ht : t ≤ S.k)
    (hCollar : ∀ x ∈ P, ∀ y, Blocks.dinf y x ≤ 2 * S.L ^ t → y ∈ Q)
    (hUV : ∀ i x, x ∈ Q → x + unit _ i ∈ Q → U i x = V i x)
    (hB : ∀ i x, x ∉ P → B i x = 0) :
    ∀ j ≤ t,
      Qcomp (hS S) S.mT S.k (fun _ => True) logUnit U j B =
      Qcomp (hS S) S.mT S.k (fun _ => True) logUnit V j B := by
  classical
  intro j hj
  funext i x
  have hjk : j ≤ S.k := hj.trans ht
  let T := oneLayer S j hjk
  let y : Tor (ellT S.L S.mT) := levelPoint S j x
  have hc : SequenceIndex.IsLayerBond T (j, y, i) := by
    have hy0 : y ∈ T.Ω j := by change y ∈ (if j ≤ j then Set.univ else ∅); simp
    have hy1 : T.Ω (j + 1) = ∅ := by
      change (if j + 1 ≤ j then Set.univ else ∅) = ∅
      rw [ite_eq_right (by omega)]
    exact ⟨hjk, levelPoint_mem_lattice S hjk x, Or.inl hy0,
      hy1 ▸ Set.notMem_empty _, hy1 ▸ Set.notMem_empty _⟩
  let c : LBond T := ⟨_, hc⟩
  have hUQ : Qseq T (fun _ => True) logUnit U B c =
      Qcomp (hS S) S.mT S.k (fun _ => True) logUnit U j B i x := by
    change Qcomp (hS S) S.mT S.k (fun _ => True) logUnit U j B i
      (crd S j (levelPoint S j x)) = _
    rw [levelCoordinates S hjk x]
  have hVQ : Qseq T (fun _ => True) logUnit V B c =
      Qcomp (hS S) S.mT S.k (fun _ => True) logUnit V j B i x := by
    change Qcomp (hS S) S.mT S.k (fun _ => True) logUnit V j B i
      (crd S j (levelPoint S j x)) = _
    rw [levelCoordinates S hjk x]
  let U' : Config N (SequenceAverages.N0 T) := U
  let V' : Config N (SequenceAverages.N0 T) := V
  let B' : Form1 N (SequenceAverages.N0 T) := B
  rw [← hUQ, ← hVQ]
  change Qseq T (fun _ => True) logUnit U' B' c = Qseq T (fun _ => True) logUnit V' B' c
  rw [qseq_rowIndex T U' B' c, qseq_rowIndex T V' B' c]
  let R := Bq T c.scale (initialFine T c) c.val.2.2
  have hSize := fun l hl => RetainedInteriorAveragesStep.level_size T (j := l) hl
  by_cases hMeet : ∃ b ∈ R, b.1 ∈ P
  · obtain ⟨b, hb, hbP⟩ := hMeet
    have hbX := (Finset.mem_filter.mp hb).2.1
    apply Qat_congr_config_active T hSize B' (rowIndex_mem T c)
    intro e he
    have hActual : e ∈ R := he
    obtain ⟨heX, heX'⟩ := (Finset.mem_filter.mp hActual).2
    have hjScale : 2 * T.L ^ c.scale ≤ 2 * S.L ^ t :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_right S.Lpos hj)
    exact hUV e.2 e.1
      (hCollar b.1 hbP e.1 ((dinf_Xc_pair T heX hbX).trans hjScale))
      (hCollar b.1 hbP _ ((dinf_Xc_pair T heX' hbX).trans hjScale))
  have hZero (b : Site (SequenceAverages.N0 S) × Fin 4) (hb : b ∈ R) :
      B b.2 b.1 = 0 := hB b.2 b.1 (fun hbP => hMeet ⟨b, hb, hbP⟩)
  have hZ (W : Config N (SequenceAverages.N0 T)) :
      Qat T W B' (rowIndex T c) = Qat T W 0 (rowIndex T c) :=
    Qat_congrB_active T hSize W B' 0 (rowIndex_mem T c)
      (fun b hb => by simpa only [Pi.zero_apply] using hZero b hb)
  rw [hZ U', hZ V', ← qseq_rowIndex, ← qseq_rowIndex, map_zero, map_zero]

end

end CoreLean.RetainedVariational
