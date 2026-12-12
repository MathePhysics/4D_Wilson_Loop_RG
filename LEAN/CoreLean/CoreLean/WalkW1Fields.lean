import CoreLean.WalkW1Bound
import CoreLean.KindsBlockNorm0

/-! # The supports of the walk terms of `G′`

BALABAN_CORE.tex, l. 9820–9826 ((W1) of `lem:scalar-walk-expansion`). A walk term `h_qG_qh_q E_{q₁}⋯E_{q_n}`,
`E_r = K′(h_r)G_rh_r`, begins with the cutoff `h_q` and ends with the cutoff `h_{q_n}`. So it reads its input where
`h_{q_n} ≠ 0`, within `(2/3)sM` of the centre of `q_n` (`dist_lt_of_hW_ne`), and its block norm `N_y` vanishes unless
the closed ball of radius `a_{j(y)}` about `y` meets the support of `h_q`, which puts `y` in `□̃²` (`near_of_close`). -/

namespace CoreLean.WalkFamilies

open Lattices SeqDom SequenceAverages WalkBridge WalkLocal PartitionUnity SFBounds SmallFieldDecay
  CompressedInverse
open scoped Matrix.Norms.L2Operator

/-- **A walk term ends with the cutoff of its last cube.** -/
lemma walkTerm_eq_mul_last {R : Type*} [Ring R] {D : Type*} (Δ : R) (h G : D → R) :
    ∀ (q : D) (l : List D), ∃ B : R, WalksG.walkTerm Δ h G q l = B * h (WalksG.lastCube q l) := by
  -- `(C h_q)(E_{q₁}⋯E_{q_n}) = B h_{q_n}` for every `C`
  have key : ∀ (l : List D) (q : D) (C : R), ∃ B : R,
      C * h q * (l.map fun r => WalksG.Kp Δ (h r) * G r * h r).prod = B * h (WalksG.lastCube q l) := by
    intro l
    induction l with
    | nil => intro q C; exact ⟨C, by simp [WalksG.lastCube]⟩
    | cons a l ih =>
        intro q C
        obtain ⟨B, hB⟩ := ih a (C * h q * (WalksG.Kp Δ (h a) * G a))
        refine ⟨B, ?_⟩
        simp only [List.map_cons, List.prod_cons, WalksG.lastCube]
        rw [← hB]
        noncomm_ring
  intro q l
  obtain ⟨B, hB⟩ := key l q (h q * G q)
  exact ⟨B, by rw [← hB]; rfl⟩

/-- **A walk term begins with the cutoff of its first cube.** -/
lemma walkTerm_eq_first_mul {R : Type*} [Ring R] {D : Type*} (Δ : R) (h G : D → R) (q : D) (l : List D) :
    WalksG.walkTerm Δ h G q l = h q * (G q * h q * (l.map fun r => WalksG.Kp Δ (h r) * G r * h r).prod) := by
  simp only [WalksG.walkTerm, mul_assoc]

/-- `lastCube q l` is the last cube of `q :: l`. -/
lemma lastCube_eq_getLast' {Q : Type*} : ∀ (q : Q) (l : List Q),
    WalksG.lastCube q l = (q :: l).getLast (List.cons_ne_nil q l)
  | _, [] => rfl
  | _, a :: l => by
      rw [WalksG.lastCube, lastCube_eq_getLast' a l, List.getLast_cons (List.cons_ne_nil a l)]

variable {N : ℕ} {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}

/-- **The last cube of the walk of an index.** -/
lemma scalarWalk_last {hD : GridDirichlet S hM hR (Set.univ : Set (Tor (ellT S.L S.mT)))} {RW : ℕ}
    (q : Cube S hM hR) (l : List (Cube S hM hR)) (hq) (hc) :
    (scalarWalk hD RW (wideDom_univ S) q l hq hc).last = (WalksG.lastCube q l, 0) := by
  simp only [RWalk.last, scalarWalk, lastCube_eq_getLast', List.getLast_map]

/-- **The first cube of the walk of an index.** -/
lemma scalarWalk_first {hD : GridDirichlet S hM hR (Set.univ : Set (Tor (ellT S.L S.mT)))} {RW : ℕ}
    (q : Cube S hM hR) (l : List (Cube S hM hR)) (hq) (hc) :
    (scalarWalk hD RW (wideDom_univ S) q l hq hc).first = (q, 0) := by
  simp [RWalk.first, scalarWalk]

open Classical in
/-- **The cutoff of a cube reads its argument on `□̃⁴`.** -/
lemma hCDir_rest {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD) (q : Cube S hM hR)
    (f : Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ) :
    hCDir (N := N) S hM hR hD q (fun x => if x ∈ enl q 4 then f x else 0) = hCDir (N := N) S hM hR hD q f := by
  funext x
  show (hWDir S hM hR hD q x : ℂ) • (if x ∈ enl q 4 then f x else 0) = (hWDir S hM hR hD q x : ℂ) • f x
  by_cases hx : hWDir S hM hR hD q x = 0
  · rw [hx]; simp
  · have h1 := dist_lt_of_hW_ne hM hR (q := q) (dir_cutoff_ne_zero hM hR hD hx)
    have := sM_pos (S := S) q.1
    have hmem : x ∈ enl q 4 := by
      show dist (S.ef x) (cubeC hM hR (q := q)) ≤ (((4 : ℕ) : ℝ) + 1) * sM S q.1
      push_cast; linarith
    rw [if_pos hmem]

/-- **(W1) reads the input on the last cube.** -/
lemma walkTerm_reads_last {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD)
    (Δ : Module.End ℂ (Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ))
    (G : Cube S hM hR → Module.End ℂ (Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ))
    (q : Cube S hM hR) (l : List (Cube S hM hR)) (f : Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ) :
    WalksG.walkTerm Δ (hCDir (N := N) S hM hR hD) G q l f =
      WalksG.walkTerm Δ (hCDir (N := N) S hM hR hD) G q l
        (sourceKind.rest (enl (WalksG.lastCube q l) 4) f) := by
  obtain ⟨B, hB⟩ := walkTerm_eq_mul_last Δ (hCDir (N := N) S hM hR hD) G q l
  rw [hB, Module.End.mul_apply, Module.End.mul_apply]
  congr 1
  exact (hCDir_rest hD _ f).symm

/-- **(W1) the output vanishes off the first cube**: `N_y(c·G′_ωf) = 0` for `y ∉ □̃⁴`. -/
lemma walkTerm_vanishes_first {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD) (hM3 : 3 ≤ S.mM)
    (U : Config N (SequenceAverages.N0 S)) (β : ℝ)
    (Δ : Module.End ℂ (Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ))
    (G : Cube S hM hR → Module.End ℂ (Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ))
    (q : Cube S hM hR) (hq : (toDomainsDirichlet S hM hR hD).InD q) (l : List (Cube S hM hR)) (c : ℂ)
    (f : Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ) (y : Bp S) (hy : y.1 ∉ enl q 4) :
    (fieldKind (N := N) (S := S) β).blk U (c • WalksG.walkTerm Δ (hCDir (N := N) S hM hR hD) G q l f) y = 0 := by
  refine le_antisymm ?_ ((fieldKind_isBlockNorm β).nonneg U _ y)
  refine fieldNorm_of_vanish β y _ fun x hx => ?_
  have hq' := inD_of_inDdir S hM hR hD hq
  have h0 : hWDir S hM hR hD q x = 0 := by
    by_contra hne
    have hd := near_of_close hM hR hq' hM3 (x2 := x) (x' := x) (y' := y.1) (p := y.1) (by exact_mod_cast hx)
      (by rw [SFBounds.dinf_self'' S]; omega) (dir_cutoff_ne_zero hM hR hD hne)
      (by rw [SFBounds.dinf_self'' S]; push_cast; positivity)
    apply hy
    have := sM_pos (S := S) q.1
    show dist (S.ef y.1) (cubeC hM hR (q := q)) ≤ (((4 : ℕ) : ℝ) + 1) * sM S q.1
    push_cast; linarith
  have hz : ∀ g : Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ,
      hCDir (N := N) S hM hR hD q g x = 0 := fun g => by
    show (hWDir S hM hR hD q x : ℂ) • g x = 0
    rw [h0]; simp
  rw [walkTerm_eq_first_mul, Pi.smul_apply, Module.End.mul_apply, hz, smul_zero]

end CoreLean.WalkFamilies
