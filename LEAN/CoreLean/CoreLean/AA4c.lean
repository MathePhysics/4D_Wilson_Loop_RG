module

public import CoreLean.WalkSupport
public import CoreLean.AA3b
public import CoreLean.SA1f
public import CoreLean.SA2c
public import CoreLean.LAPairBoxGeom

@[expose] public section

/-! # `lem:argument-admissible`(ii), AA4c: the facts on `□̃⁹` for the second entry

For a walk cube `□` of `𝒟_j` with `□̃⁹ ⊂ Y^♯`: every site of `□̃⁹` lies in `Y^♯` with `j ≤ sc(x) + 1` and `a_j ≤ La(x)`
(AA1, AA3b); the box of a pair of cells whose corners lie in `□̃⁹` has its sites in `□̃⁹`, so that it lies in the union `Y^♯` of
cubes of `π_n` (`pairBox_sub_cubes_of_enl`).
* `pairBox_sub_cubes_of_enl`, `enl9_facts`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkLocal SFBounds BlockFormDirichlet WalkBridge PartitionUnity
  SequenceOperators CompressedInverse RetainedUnit ConcretePairing MultiscaleAverages RetainedGauge PairConcrete
  RetainedSmallField LatticePaths RetainedVariational

/-- **The box of a pair of cells of `□̃^m` lies in every union of cubes of `π_n` which contains `□̃^m`**: the sites of the box lie in `□̃^m`. -/
theorem pairBox_sub_cubes_of_enl {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R} (q : Cube S hM hR) (m : ℕ)
    (hT : (m + 1) * S.L ^ (S.mM + (q.1 : ℕ)) + 1 ≤ S.L ^ (S.mT + S.k)) (h2 : 2 * (m + 1) * S.L ^ (S.mM + (q.1 : ℕ)) ≤ S.L ^ (S.mT + S.k))
    {s : ℝ} {h : ℕ} (hs : s = ((2 * h + 1 : ℕ) : ℝ) * SequenceAverages.a0 S) {Z : Set (Tor (ellT S.L S.mT))} (hZ : IsCubeUnion S s Z)
    (hsub : ∀ y ∈ enl q m, S.ef y ∈ Z) {x x' : Site (SequenceAverages.N0 S)} (hx : x ∈ enl q m) (hx' : x' ∈ enl q m)
    (O : Finset (Fin 4 → ℤ)) (hO : O.Nonempty) (hO0 : ∀ o ∈ O, ∀ ν, 0 ≤ o ν) (hO1 : ∀ o ∈ O, ∀ ν, o ν ≤ 1)
    (hOx : ∀ o ∈ O, offSite S x o ∈ enl q m) (hOx' : ∀ o ∈ O, offSite S x' o ∈ enl q m) :
    pairBox S O hO x x' ⊆ Z := by
  subst hs
  obtain ⟨C, hC, rfl⟩ := hZ
  set c := cubeCI hM hR q with hc
  have hN : (SequenceAverages.N0 S : ℤ) = 2 * ((S.L ^ (S.mT + S.k) : ℕ) : ℤ) := by rw [SequenceAverages.N0_eq S]; push_cast; ring
  have hw1 : 1 ≤ S.L ^ (S.mM + (q.1 : ℕ)) := Nat.one_le_pow _ _ S.Lpos
  have h2Z : 2 * ((m + 1 : ℕ) : ℤ) * ((S.L ^ (S.mM + (q.1 : ℕ)) : ℕ) : ℤ) ≤ ((S.L ^ (S.mT + S.k) : ℕ) : ℤ) := by exact_mod_cast h2
  have hw2 : (2 : ℤ) ≤ 2 * ((m + 1 : ℕ) : ℤ) * ((S.L ^ (S.mM + (q.1 : ℕ)) : ℕ) : ℤ) := by
    have : 2 * 1 * 1 ≤ 2 * (m + 1) * S.L ^ (S.mM + (q.1 : ℕ)) := Nat.mul_le_mul (Nat.mul_le_mul_left 2 (Nat.le_add_left 1 m)) hw1
    exact_mod_cast this
  -- the lift of a corner of a cell
  have hoff : ∀ y ∈ enl q m, ∀ o ∈ O, offSite S y o ∈ enl q m → ∀ ν, liftZ c (offSite S y o) ν = liftZ c y ν + o ν := by
    intro y hy o ho hyo ν
    have e1 := valMinAbs_lift (m := m) h2 hy hyo ν
    have e2 : offSite S y o ν - y ν = ((o ν : ℤ) : ZMod (SequenceAverages.N0 S)) := by
      show y ν + ((o ν : ℤ) : ZMod (SequenceAverages.N0 S)) - y ν = _
      ring
    have h0 := hO0 o ho ν
    have h1 := hO1 o ho ν
    rw [e2, Blocks.valMinAbs_intCast (by omega) (by omega)] at e1
    linarith only [e1]
  have hd : ∀ ν, (x' ν - x ν).valMinAbs = liftZ c x' ν - liftZ c x ν := valMinAbs_lift h2 hx hx'
  -- the bounds of the box in the lift
  have hlo : ∀ ν, cubeLo hM hR q m ν ≤ liftZ c x ν + (min 0 (x' ν - x ν).valMinAbs + O.inf' hO (fun o => o ν)) := fun ν => by
    obtain ⟨o, ho, e⟩ := O.exists_mem_eq_inf' hO (fun o => o ν)
    have a1 := (lift_mem_box (m := m) (hOx o ho) ν).1
    have a2 := (lift_mem_box (m := m) (hOx' o ho) ν).1
    rw [hoff x hx o ho (hOx o ho) ν] at a1
    rw [hoff x' hx' o ho (hOx' o ho) ν] at a2
    rw [hd ν, e]
    rcases le_total 0 (liftZ c x' ν - liftZ c x ν) with h | h
    · rw [min_eq_left h]; linarith only [a1]
    · rw [min_eq_right h]; linarith only [a2]
  have hhi : ∀ ν, liftZ c x ν + (max 0 (x' ν - x ν).valMinAbs + O.sup' hO (fun o => o ν)) ≤ cubeHi hM hR q m ν := fun ν => by
    obtain ⟨o, ho, e⟩ := O.exists_mem_eq_sup' hO (fun o => o ν)
    have a1 := (lift_mem_box (m := m) (hOx o ho) ν).2
    have a2 := (lift_mem_box (m := m) (hOx' o ho) ν).2
    rw [hoff x hx o ho (hOx o ho) ν] at a1
    rw [hoff x' hx' o ho (hOx' o ho) ν] at a2
    rw [hd ν, e]
    rcases le_total 0 (liftZ c x' ν - liftZ c x ν) with h | h
    · rw [max_eq_right h]; linarith only [a2]
    · rw [max_eq_left h]; linarith only [a1]
  refine (GridMaps.pairBox_sub_iff S hC hO x x' fun ν => ?_).2 fun p hp => hsub p ?_
  · have hX := lift_mem_box (m := m) hx ν
    have b1 := hlo ν
    have b2 := hhi ν
    simp only [cubeLo, cubeHi] at hX b1 b2
    rw [hN]
    constructor
    · linarith only [hX.2, b1, h2Z, hw2]
    · linarith only [hX.1, b2, h2Z, hw2]
  · have e : projZ S (fun ν => liftZ c x ν + (p ν - x ν).valMinAbs) = p := by
      funext ν
      have e1 := congrFun (projZ_liftZ c x) ν
      simp only [projZ] at e1 ⊢
      push_cast
      rw [e1, add_sub_cancel]
    rw [← e]
    exact projZ_mem_tcube (m := m) hT fun ν => ⟨(hlo ν).trans (by linarith only [(hp ν).1]), le_trans (by linarith only [(hp ν).2]) (hhi ν)⟩

/-- **The facts on `□̃⁹`** (see the module documentation). -/
theorem enl9_facts {S : SeqDom} {n mw RW : ℕ} {hmw : mw ≤ (oldSeq S n).mM}
    {hC : RetainedBaseCells (oldSeq S n) mw}
    {hM : 12 ≤ (walkSeq S n mw hmw hC).L ^ (walkSeq S n mw hmw hC).mM}
    {hR : 12 * (walkSeq S n mw hmw hC).L ≤ (walkSeq S n mw hmw hC).R}
    {ΩD : Set (Tor (ellT (walkSeq S n mw hmw hC).L (walkSeq S n mw hmw hC).mT))} (hD : GridDirichlet (walkSeq S n mw hmw hC) hM hR ΩD) [Fact (S.IsWide ΩD)]
    (hnk : n ≤ S.k) (hT10 : 10 * S.L ^ S.mM < S.L ^ S.mT) (hsz : (20 + 2 * RW) * S.L * S.L ^ mw ≤ S.L ^ S.mM)
    {Ysh : Set (Tor (ellT S.L S.mT))} {W : Set (Site (SequenceAverages.N0 S))} (hWs : IsWalkSupport S n mw RW ΩD W) (hY : IsCubeUnion S (gridSide S (S.L ^ S.mM) n) Ysh)
    {q : Cube (walkSeq S n mw hmw hC) hM hR} (hq : (toDomainsDirichlet _ hM hR hD).InD q)
    (hsub : enl q 9 ⊆ fineSet S (Ysh ∩ latSupport S W)) :
    (∀ x ∈ enl q 9, x ∈ fineSet S (Ysh ∩ latSupport S W) ∧
      (q.1 : ℕ) ≤ S.toDomSeq.sc x + 1 ∧ sp S.L S.k q.1 ≤ (S.L : ℝ) * vectorBlockSpacing S x) ∧
    ∀ x ∈ enl q 9, ∀ x' ∈ enl q 9, ∀ (O : Finset (Fin 4 → ℤ)) (hO : O.Nonempty), (∀ o ∈ O, ∀ ν, 0 ≤ o ν) →
      (∀ o ∈ O, ∀ ν, o ν ≤ 1) → (∀ o ∈ O, offSite S x o ∈ enl q 9) → (∀ o ∈ O, offSite S x' o ∈ enl q 9) → pairBox S O hO x x' ⊆ Ysh ∩ latSupport S W := by
  have hj : (q.1 : ℕ) ≤ n := scale_le_of_InD hD hq
  refine ⟨fun x hx => ⟨hsub hx, ?_, ?_⟩, fun x hx x' hx' O hO hO0 hO1 hOx hOx' => ?_⟩
  · have hd : dist ((walkSeq S n mw hmw hC).ef x) (cubeC (S := walkSeq S n mw hmw hC) hM hR (q := q)) ≤
        ((RW : ℝ) + 12) * sM (walkSeq S n mw hmw hC) q.1 := by
      refine (show dist _ _ ≤ (((9 : ℕ) : ℝ) + 1) * sM _ q.1 from hx).trans
        (mul_le_mul_of_nonneg_right ?_ (sM_pos _).le)
      have : (0 : ℝ) ≤ RW := by positivity
      push_cast; linarith
    exact sc_ge_near_walk hD hsz hq hd
  · exact aj_le_L_unit hD hsz hq (r := 0) (Nat.zero_le _) hx
  · obtain ⟨-, hT⟩ := box_sizes (L := S.L) (mM := S.mM) (mT := S.mT) (k := S.k) (mw := mw) (m := 9) (RW := RW)
      S.Lpos hj hnk (by omega) hsz S.mM_le
    have hT' : (9 + 1) * (walkSeq S n mw hmw hC).L ^ ((walkSeq S n mw hmw hC).mM + (q.1 : ℕ)) + 1 ≤
        (walkSeq S n mw hmw hC).L ^ ((walkSeq S n mw hmw hC).mT + (walkSeq S n mw hmw hC).k) := hT
    have h2' : 2 * (9 + 1) * (walkSeq S n mw hmw hC).L ^ ((walkSeq S n mw hmw hC).mM + (q.1 : ℕ)) ≤
        (walkSeq S n mw hmw hC).L ^ ((walkSeq S n mw hmw hC).mT + (walkSeq S n mw hmw hC).k) := by
      show 2 * (9 + 1) * S.L ^ (mw + (q.1 : ℕ)) ≤ S.L ^ (S.mT + S.k)
      calc 2 * (9 + 1) * S.L ^ (mw + (q.1 : ℕ)) = 20 * S.L ^ mw * S.L ^ (q.1 : ℕ) := by rw [pow_add]; ring
        _ ≤ (20 + 2 * RW) * S.L * S.L ^ mw * S.L ^ n :=
          Nat.mul_le_mul (Nat.mul_le_mul_right _ ((Nat.le_add_right 20 _).trans (Nat.le_mul_of_pos_right _ S.Lpos)))
            (Nat.pow_le_pow_right S.Lpos hj)
        _ ≤ S.L ^ S.mM * S.L ^ n := Nat.mul_le_mul_right _ hsz
        _ ≤ S.L ^ S.mT * S.L ^ S.k := Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right S.Lpos hnk)
        _ = S.L ^ (S.mT + S.k) := (pow_add _ _ _).symm
    have hball : ∀ y ∈ enl q 9, ∀ z, dist ((walkSeq S n mw hmw hC).ef y) z ≤
        SequenceAverages.a0 (walkSeq S n mw hmw hC) → z ∈ latSupport S W :=
      fun y hy (z : Tor (ellT S.L S.mT)) hz => by
        intro w hw
        refine hWs.mem_of_near_cube hq ?_
        have h1 : dist (S.ef y) (cubeC (S := walkSeq S n mw hmw hC) hM hR (q := q)) ≤ (((9 : ℕ) : ℝ) + 1) * sM (walkSeq S n mw hmw hC) q.1 := hy
        have h2 : dist (S.ef y) z ≤ SequenceAverages.a0 S := hz
        have h3 : 12 * SequenceAverages.a0 S ≤ sM (walkSeq S n mw hmw hC) q.1 :=
          a0_le_sM (S := walkSeq S n mw hmw hC) q.1 hM
        have ha0 := SequenceAverages.a0_pos S
        have h4 : dist (S.ef w) (cubeC (S := walkSeq S n mw hmw hC) hM hR (q := q)) ≤ dist (S.ef y) z + dist (S.ef y) (cubeC (S := walkSeq S n mw hmw hC) hM hR (q := q)) := by
          rw [hw]; exact dist_triangle_left _ _ _
        have hs0 := sM_pos (S := walkSeq S n mw hmw hC) q.1
        have h5 : ((((9 : ℕ) : ℝ) + 1) + 1) * sM (walkSeq S n mw hmw hC) q.1 ≤
            ((RW : ℝ) + 13) * sM (walkSeq S n mw hmw hC) q.1 := by
          refine mul_le_mul_of_nonneg_right ?_ hs0.le
          have : (0 : ℝ) ≤ RW := Nat.cast_nonneg _
          push_cast; linarith only [this]
        linarith only [h1, h2, h3, h4, h5, ha0]
    obtain ⟨h, hh⟩ := boxWidth_odd S n
    have hs : gridSide S (S.L ^ S.mM) n = ((2 * h + 1 : ℕ) : ℝ) * SequenceAverages.a0 (walkSeq S n mw hmw hC) := by
      rw [← hh, mul_comm]
      show gridSide S (S.L ^ S.mM) n = SequenceAverages.a0 S * _
      unfold gridSide boxWidth sp SequenceAverages.a0
      push_cast
      ring
    exact Set.subset_inter (pairBox_sub_cubes_of_enl q 9 hT' h2' hs hY (fun y hy => (hsub hy).1) hx hx' O hO hO0 hO1 hOx hOx')
      (pairBox_sub_of_enl q 9 hT' h2' hball hx hx' O hO hO0 hO1)

end WalkFamilies
end CoreLean

end
