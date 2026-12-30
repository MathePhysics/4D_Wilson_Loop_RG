module

public import CoreLean.GD14
public import CoreLean.VW1a
public import CoreLean.AA1
public import CoreLean.RegularOn
public import CoreLean.WalkSupport
public import CoreLean.SA2b
public import CoreLean.BGA2

@[expose] public section

/-! # `lem:background-admissible`, BGA3: the second entry of the background quadruple

The step "the cubes of the walks", `r = 0`, of the proof of `lem:background-admissible`: for a cube `□ ∈ 𝒟_j` of the
walk sequence, the bonds of `□̃⁹` lie in `Ω_{j-1}` (for `j ≥ 1`; `near_mem_prev_gen` on the walk sequence, whose
separation exceeds `11L`), so that for a field which is regular with the constant `α` on a support of the step,
`a_j³‖J(U)(b)‖ ≤ L³α` there, `a_j = La_{j-1}`; and the size of the second entry of the quadruple `(U, 0, 0, J(U))` in the
condition of `𝔔^γ_v(□)` is at most `L³α`.
* `current_near_walk`, `vxSize_background`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkLocal SFBounds BlockFormDirichlet WalkBridge PartitionUnity
  SequenceOperators CompressedInverse RetainedUnit ConcretePairing MultiscaleAverages RetainedGauge PairConcrete
  RetainedSmallField LatticePaths RetainedVariational

variable {N : ℕ}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- **The current near a cube of the walks**: `a_j³‖J(U)(b)‖ ≤ L³α` at the bonds of `□̃⁹`. -/
theorem current_near_walk {G : GaugeGroup N} (hG : G.LieInput) {S : SeqDom} {n mw RW : ℕ}
    {hmw : mw ≤ (oldSeq S n).mM} {hC : RetainedBaseCells (oldSeq S n) mw}
    {hM : 12 ≤ (walkSeq S n mw hmw hC).L ^ (walkSeq S n mw hmw hC).mM}
    {hR : 12 * (walkSeq S n mw hmw hC).L ≤ (walkSeq S n mw hmw hC).R}
    {ΩD : Set (Tor (ellT (walkSeq S n mw hmw hC).L (walkSeq S n mw hmw hC).mT))} (hD : GridDirichlet (walkSeq S n mw hmw hC) hM hR ΩD) [Fact (S.IsWide ΩD)]
    (hnk : n ≤ S.k) (hsz : (20 + 2 * RW) * S.L * S.L ^ mw ≤ S.L ^ S.mM)
    {q : Cube (walkSeq S n mw hmw hC) hM hR} (hq : (toDomainsDirichlet _ hM hR hD).InD q)
    {W : Set (Site (SequenceAverages.N0 S))} (hW : IsWalkSupport S n mw RW ΩD W)
    {U : Config N (SequenceAverages.N0 S)} {α : ℝ} (hreg : RetainedBaseFieldBounds (S := S) hG W U α)
    {μ : Fin 4} {x : Site (SequenceAverages.N0 S)} (hb : bondIn (enl q 9) μ x) :
    sp S.L S.k q.1 ^ 3 * ‖current (PairConcrete.aC S) hG U μ x‖ ≤ (S.L : ℝ) ^ 3 * α := by
  have hL1 : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have hjn : (q.1 : ℕ) ≤ n := scale_le_of_InD hD hq
  -- the index at which the ends of the bond lie
  obtain ⟨j', hj'k, hmem, hsp⟩ : ∃ j' ≤ S.k, (∀ y ∈ enl q 9, S.ef y ∈ S.Ω j') ∧
      sp S.L S.k q.1 ≤ S.L * sp S.L S.k j' := by
    rcases Nat.eq_zero_or_pos (q.1 : ℕ) with h0 | hpos
    · refine ⟨0, Nat.zero_le _, fun y _ => by rw [S.Ω_zero]; trivial, ?_⟩
      rw [h0]
      have := Lattices.sp_pos S.Lpos (k := S.k) 0
      nlinarith
    · refine ⟨(q.1 : ℕ) - 1, by omega, fun y hy => ?_, ?_⟩
      · have hW := isWalkCube_of_InD hM hR (inD_of_inDdir _ hM hR hD hq)
        have hRT := walkSeq_R_ge S n mw RW hmw hC hsz
        have hR' : ((10 : ℝ) + 1) * (walkSeq S n mw hmw hC).L ≤ ((walkSeq S n mw hmw hC).R : ℝ) := by
          have : ((10 : ℝ) + 1) * (walkSeq S n mw hmw hC).L ≤ (((20 + 2 * RW) * S.L : ℕ) : ℝ) := by
            push_cast
            change ((10 : ℝ) + 1) * (S.L : ℝ) ≤ _
            have hL : (0 : ℝ) ≤ S.L := by positivity
            nlinarith
          exact this.trans (by exact_mod_cast hRT)
        have hy' : dist ((walkSeq S n mw hmw hC).ef y) (cubeC hM hR (q := q)) ≤
            (10 : ℝ) * sM (walkSeq S n mw hmw hC) q.1 := by
          have := hy
          change dist _ _ ≤ (((9 : ℕ) : ℝ) + 1) * sM _ q.1 at this
          norm_num at this
          exact this
        have hm := near_mem_prev_gen (S := walkSeq S n mw hmw hC) hR' hW hpos hy'
        have hjn' : (q.1 : ℕ) - 1 ≤ n := by omega
        rw [walkSeq_Ω, oldSeq_Ω_le S hjn'] at hm
        exact hm
      · have e : sp S.L S.k q.1 = S.L * sp S.L S.k ((q.1 : ℕ) - 1) := by
          rw [← sp_succ]; congr 1; omega
        rw [e]
  -- the sites within `2a₀` of `x` lie in the support
  have hsMa : SequenceAverages.a0 S ≤ sM (walkSeq S n mw hmw hC) q.1 := by
    have h1 : (1 : ℝ) ≤ ((S.L ^ mw : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_pow _ _ S.Lpos
    have h2 : (1 : ℝ) ≤ (S.L : ℝ) ^ (q.1 : ℕ) := one_le_pow₀ hL1
    have h3 : (0 : ℝ) ≤ eta S.L S.k := (eta_pos S.Lpos).le
    exact (le_mul_of_one_le_left h3 h2).trans (le_mul_of_one_le_left (mul_nonneg (by positivity) h3) h1)
  have hnear : ∀ y, dist (S.ef y) (S.ef x) ≤ 2 * SequenceAverages.a0 S → y ∈ W := fun y hy => by
    have h1 : @dist (Tor (ellT S.L S.mT)) _ (S.ef x) (cubeC (S := walkSeq S n mw hmw hC) hM hR (q := q)) ≤ (((9 : ℕ) : ℝ) + 1) * sM (walkSeq S n mw hmw hC) q.1 := hb.1
    refine hW.mem_of_near_cube hq ?_
    have t1 : @dist (Tor (ellT S.L S.mT)) _ (S.ef y) (cubeC (S := walkSeq S n mw hmw hC) hM hR (q := q)) ≤ @dist (Tor (ellT S.L S.mT)) _ (S.ef y) (S.ef x) +
        @dist (Tor (ellT S.L S.mT)) _ (S.ef x) (cubeC (S := walkSeq S n mw hmw hC) hM hR (q := q)) := dist_triangle _ _ _
    refine t1.trans ?_
    have h2 := mul_nonneg (Nat.cast_nonneg (α := ℝ) RW) (sM_pos (S := walkSeq S n mw hmw hC) q.1).le
    push_cast at h1
    linarith only [h1, h2, hy, hsMa, (sM_pos (S := walkSeq S n mw hmw hC) q.1).le]
  have ha0 : 0 < SequenceAverages.a0 S := SequenceAverages.a0_pos S
  have hx0 : x ∈ W := hnear x (by rw [dist_self]; linarith only [ha0])
  have hadd : ∀ ν, x + unit _ ν ∈ W := fun ν => hnear _ (by linarith only [ha0, dist_ef_add_unit x ν])
  have hsub : ∀ ν, dist (S.ef (x - unit _ ν)) (S.ef x) ≤ SequenceAverages.a0 S := fun ν => by
    rw [dist_comm]; exact dist_ef_sub_unit x ν
  have hSix : SupportCont.Six (PlaqIn W) μ x := fun ν _ => by
    refine ⟨⟨hx0, hadd ν, hadd μ, hnear _ (dist_ef_add_two S x ν μ)⟩, hnear _ (by linarith only [ha0, hsub ν]),
      by rw [sub_add_cancel]; exact hx0, hnear _ ?_, by rw [sub_add_cancel]; exact hadd μ⟩
    linarith only [dist_triangle (S.ef (x - unit _ ν + unit _ μ)) (S.ef (x - unit _ ν)) (S.ef x), hsub ν,
      dist_ef_add_unit (S := S) (x - unit _ ν) μ]
  have hJ := (hreg j' hj'k).2 μ x ⟨hx0, hmem x hb.1⟩ ⟨hadd μ, hmem _ hb.2⟩ hSix
  have hspj := Lattices.sp_pos S.Lpos (k := S.k) j'
  have hspq := Lattices.sp_pos S.Lpos (k := S.k) (q.1 : ℕ)
  have hc : sp S.L S.k q.1 ^ 3 ≤ (S.L : ℝ) ^ 3 * sp S.L S.k j' ^ 3 := by
    rw [← mul_pow]; exact pow_le_pow_left₀ hspq.le hsp 3
  calc sp S.L S.k q.1 ^ 3 * ‖current (PairConcrete.aC S) hG U μ x‖
      ≤ (S.L : ℝ) ^ 3 * sp S.L S.k j' ^ 3 * (α / sp S.L S.k j' ^ 3) :=
        mul_le_mul hc hJ (norm_nonneg _) (by positivity)
    _ = (S.L : ℝ) ^ 3 * α := by field_simp

lemma supIn_zero {S : SeqDom} {ι : Type*} (P : ι → Site (SequenceAverages.N0 S) → Prop) :
    supIn (S := S) (fun _ _ => (0 : Mat)) P ≤ 0 :=
  Real.sSup_nonpos fun y ⟨a, _, ha⟩ => by rw [← ha]; simp

lemma holdIn_zero {S : SeqDom} {ι : Type*} (j : ℕ) (U : Config N (SequenceAverages.N0 S)) (β : ℝ)
    (P : ι → Site (SequenceAverages.N0 S) → Prop) (X : Set (Site (SequenceAverages.N0 S))) :
    holdIn j U β (fun _ _ => (0 : Mat)) P X ≤ 0 :=
  Real.sSup_nonpos fun y ⟨a, _, ha⟩ => by
    rw [← ha]; unfold holdTerm
    simp [Ad]

/-- **The size of the second entry of the background quadruple** `(U, 0, 0, J(U))` on `□̃⁹` is at most `L³α`. -/
theorem vxSize_background {G : GaugeGroup N} (hG : G.LieInput) {S : SeqDom} {n mw RW : ℕ}
    {hmw : mw ≤ (oldSeq S n).mM} {hC : RetainedBaseCells (oldSeq S n) mw}
    {hM : 12 ≤ (walkSeq S n mw hmw hC).L ^ (walkSeq S n mw hmw hC).mM}
    {hR : 12 * (walkSeq S n mw hmw hC).L ≤ (walkSeq S n mw hmw hC).R}
    {ΩD : Set (Tor (ellT (walkSeq S n mw hmw hC).L (walkSeq S n mw hmw hC).mT))} (hD : GridDirichlet (walkSeq S n mw hmw hC) hM hR ΩD) [Fact (S.IsWide ΩD)]
    (hnk : n ≤ S.k) (hsz : (20 + 2 * RW) * S.L * S.L ^ mw ≤ S.L ^ S.mM)
    {q : Cube (walkSeq S n mw hmw hC) hM hR} (hq : (toDomainsDirichlet _ hM hR hD).InD q)
    {W : Set (Site (SequenceAverages.N0 S))} (hW : IsWalkSupport S n mw RW ΩD W)
    {U : Config N (SequenceAverages.N0 S)} {α : ℝ} (hα : 0 ≤ α) (hreg : RetainedBaseFieldBounds (S := S) hG W U α) (β : ℝ) :
    vxSize q β (⟨U, 0, 0, current (PairConcrete.aC S) hG U⟩ : Quad (walkSeq S n mw hmw hC) N) ≤
      (S.L : ℝ) ^ 3 * α := by
  have hspq := Lattices.sp_pos S.Lpos (k := S.k) (q.1 : ℕ)
  have hp : supIn (S := walkSeq S n mw hmw hC) (current (PairConcrete.aC S) hG U) (bondIn (enl q 9)) ≤
      (S.L : ℝ) ^ 3 * α / sp S.L S.k q.1 ^ 3 := by
    refine Real.sSup_le (fun y ⟨a, ha, hya⟩ => ?_) (by positivity)
    rw [← hya, le_div_iff₀ (by positivity), mul_comm]
    exact current_near_walk hG hD hnk hsz hq hW hreg ha
  have e3 : sp S.L S.k q.1 ^ 3 * ((S.L : ℝ) ^ 3 * α / sp S.L S.k q.1 ^ 3) = (S.L : ℝ) ^ 3 * α := by
    field_simp
  unfold vxSize
  calc _ ≤ 0 + 0 + (S.L : ℝ) ^ 3 * α := by
        refine add_le_add (add_le_add ?_ ?_) ?_
        · exact mul_nonpos_of_nonneg_of_nonpos (by positivity)
            (add_nonpos (supIn_zero (N := N) _) (holdIn_zero (N := N) _ _ _ _ _))
        · exact mul_nonpos_of_nonneg_of_nonpos (by positivity)
            (add_nonpos (supIn_zero (N := N) _) (holdIn_zero (N := N) _ _ _ _ _))
        · rw [← e3]; exact mul_le_mul_of_nonneg_left hp (pow_nonneg hspq.le 3)
    _ = (S.L : ℝ) ^ 3 * α := by ring

end WalkFamilies
end CoreLean
