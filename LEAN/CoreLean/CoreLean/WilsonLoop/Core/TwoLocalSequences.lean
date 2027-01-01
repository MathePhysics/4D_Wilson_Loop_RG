module

public import CoreLean.WilsonLoop.Core.TwoRunAverages
public import CoreLean.RetainedAdmissibleIdentity
public import CoreLean.SFProjBridge

/-!
# Two local sequences and the scalar averages on their common layers

## Main definitions and statements

* `SeqDom.IsLocalShift` builds run B from A and the domain at B's first positive scale.
* `fine_Γ_succ` identifies the layers and `Qpseq_shift` compares the Dirichlet averages.

## Implementation notes and references

Supplement `def:two-local-sequences`, `lem:two-run-averages`(i), [WL] `eq:shared-shells`.
`SeqDom` has the whole torus at scale zero. Thus the common layer there is cut down by
the Dirichlet domain. Only the coordinates at the shared scales need a size cast.
-/

@[expose] public section

noncomputable section

namespace CoreLean

open Set Lattices SequenceAverages SequenceIndex SequenceOperators MultiscaleAverages
  SFBounds SmallFieldBlocks SmallFieldDecay RetainedGauge

namespace Lattices.SeqDom

/-- The shared spacings of [WL] `eq:shared-shells`. -/
theorem sp_shift (S : SeqDom) (j : ℕ) : sp S.L (S.k + 1) (j + 1) = sp S.L S.k j := by
  have hL : (S.L : ℝ) ≠ 0 := by exact_mod_cast S.Lpos.ne'
  rw [sp, sp, eta, eta, pow_succ, pow_succ]
  field_simp

/-- Data for one more step below `A` (Supplement `def:two-local-sequences`(i)).
The extra domain must satisfy the sequence axioms at B's index one. -/
structure IsLocalShift (A : SeqDom) where
  /-- The domain at B's index one. -/
  E : Set (Tor (ellT A.L A.mT))
  /-- Nesting at the new scale. -/
  sub : A.Ω 1 ⊆ E
  /-- The grid condition at the new scale. -/
  cells : ∃ C : Set (Tor (ellT A.L A.mT)),
    C ⊆ Lat (ellT A.L A.mT) ((A.L ^ A.mM : ℕ) * sp A.L A.k 0) ∧
    E = ⋃ c ∈ C, cell ((A.L ^ A.mM : ℕ) * sp A.L A.k 0) c
  /-- Separation at the new scale. -/
  sep : 0 < A.k → Eᶜ.Nonempty → (A.Ω 1).Nonempty →
    ((A.R * A.L ^ A.mM : ℕ) : ℝ) * sp A.L A.k 0 < setDist Eᶜ (A.Ω 1)

namespace IsLocalShift

variable {A : SeqDom} (s : A.IsLocalShift)

/-- Run B of Supplement `def:two-local-sequences`, with the same torus, grid and separation. -/
abbrev fine : SeqDom where
  L := A.L
  L_odd := A.L_odd
  three_le_L := A.three_le_L
  k := A.k + 1
  mT := A.mT
  one_le_mT := A.one_le_mT
  mM := A.mM
  mM_le := A.mM_le
  R := A.R
  one_le_R := A.one_le_R
  Ω
    | 0 => univ
    | 1 => s.E
    | n + 2 => A.Ω (n + 1)
  Ω_zero := rfl
  Ω_succ
    | 0 => subset_univ _
    | 1 => s.sub
    | n + 2 => A.Ω_succ (n + 1)
  Ω_top
    | 0, h | 1, h => by omega
    | n + 2, h => A.Ω_top (n + 1) (by omega)
  cubes
    | 0, h, _ => by omega
    | 1, _, _ => by rw [A.sp_shift]; exact s.cells
    | n + 2, _, h => by rw [A.sp_shift]; exact A.cubes (n + 1) (by omega) (by omega)
  sep
    | 0, h, _ => by omega
    | 1, _, h => by rw [A.sp_shift]; exact s.sep (by omega)
    | n + 2, _, h => by rw [A.sp_shift]; exact A.sep (n + 1) (by omega) (by omega)

@[simp] theorem fine_L : s.fine.L = A.L := rfl
@[simp] theorem fine_k : s.fine.k = A.k + 1 := rfl
@[simp] theorem fine_mT : s.fine.mT = A.mT := rfl
@[simp] theorem fine_mM : s.fine.mM = A.mM := rfl
@[simp] theorem fine_R : s.fine.R = A.R := rfl

/-- The size of B's fine lattice in A's parameters. -/
theorem N0_fine : SequenceAverages.N0 s.fine = nn (hS A) A.mT (A.k + 1) 0 := rfl

variable {s} in
/-- The spacing of run A is `L` times that of run B. -/
theorem L_mul_a0_fine : (A.L : ℝ) * a0 s.fine = a0 A := by
  have h := A.sp_shift 0
  simp only [sp, pow_zero, one_mul, pow_one, zero_add] at h
  exact h

/-- The two sequences have the same lattice on each shared scale. -/
@[simp] theorem fine_TL_succ (n : ℕ) : s.fine.TL (n + 1) = A.TL n := by
  exact congrArg (Lat (ellT A.L A.mT)) (A.sp_shift n)

/-- A's Dirichlet domain, read on its fine sites (Supplement `def:two-local-sequences`(ii)). -/
def dir : Set (Site (SequenceAverages.N0 A)) := A.ef ⁻¹' s.E

@[simp] theorem fine_Ω_one : s.fine.Ω 1 = s.E := rfl

/-- [WL] `eq:shared-shells` at positive scales. -/
theorem fine_Ω_succ {n : ℕ} (hn : 0 < n) : s.fine.Ω (n + 1) = A.Ω n := by
  cases n with
  | zero => omega
  | succ => rfl

/-- At positive shared scales the whole layer agrees ([WL] `eq:shared-shells`). -/
theorem fine_Γ_succ_of_pos {n : ℕ} (hn : 0 < n) : s.fine.Γ (n + 1) = A.Γ n := by
  rw [Γ, s.fine_Ω_succ hn, s.fine_TL_succ, s.fine_Ω_succ (Nat.succ_pos n), Γ]

/-- The shared layers of Supplement `def:two-local-sequences`(i), including the cut at zero. -/
theorem fine_Γ_succ (n : ℕ) : s.fine.Γ (n + 1) = A.Γ n ∩ s.E := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [Γ, s.fine_Ω_one, s.fine_TL_succ, s.fine_Ω_succ one_pos, Γ, A.Ω_zero]
    grind
  rw [s.fine_Γ_succ_of_pos hn]
  symm
  exact inter_eq_left.mpr fun _ hy ↦ s.sub (A.Ω_anti hn hy.1.1)

/-- The same determining point on B's layer (Supplement `lem:two-run-averages`(iv)). -/
def shift (y : BPt A) (hy : y.1.2 ∈ s.E) : BPt s.fine :=
  ⟨(y.1.1 + 1, y.1.2), Nat.succ_le_succ y.2.1, (s.fine_Γ_succ _).symm ▸ ⟨y.2.2, hy⟩⟩

@[simp] theorem shift_fst (y : BPt A) (hy : y.1.2 ∈ s.E) :
    (s.shift y hy).1 = (y.1.1 + 1, y.1.2) := rfl

@[simp] theorem ay_shift (y : BPt A) (hy : y.1.2 ∈ s.E) : (s.shift y hy).ay = y.ay :=
  A.sp_shift _

/-- Coordinates agree on a shared lattice ([WL] `eq:shared-shells`). -/
theorem crd_shift (y : BPt A) :
    (crd s.fine (y.1.1 + 1) y.1.2).cast (nn_succ_succ (hS A) A.mT A.k y.1.1) =
      crd A y.1.1 y.1.2 := by
  have hN : nn (hS A) A.mT A.k y.1.1 = 2 * A.L ^ (A.mT + (A.k - y.1.1)) := by
    rw [nn, ← L_eq]
  apply emb_injective (m := A.mT) (k := A.k - y.1.1) A.Lpos hN
  change levelPoint A y.1.1 _ = levelPoint A y.1.1 _
  rw [levelPoint_crd A y.2.1 y.2.2.1.2]
  have ht : y.1.2 ∈ s.fine.TL (y.1.1 + 1) := by
    rw [s.fine_TL_succ]
    exact y.2.2.1.2
  have hk : y.1.1 + 1 ≤ s.fine.k := Nat.succ_le_succ y.2.1
  refine Eq.trans ?_ (levelPoint_crd s.fine hk ht)
  funext ν
  rw [levelPoint_apply A y.2.1, levelPoint_apply s.fine hk]
  simp only [fine_L, fine_k, fine_mT, A.sp_shift]
  exact congrArg (fun a : ℕ ↦ ((a * sp A.L A.k y.1.1 : ℝ) : AddCircle (ellT A.L A.mT)))
    (Site.val_cast_apply (nn_succ_succ (hS A) A.mT A.k y.1.1) _ ν)

variable {N : ℕ}

local notation "logM" => fun W : (Matrix (Fin N) (Fin N) ℂ)ˣ ↦ LogM (W : Matrix (Fin N) (Fin N) ℂ)

/-- The cutoff acts as the identity on every shared block (Supplement `prop:scalar-defect`). -/
theorem Qpseq_indicator (V : Config N (SequenceAverages.N0 A))
    (f : Form0 N (SequenceAverages.N0 A)) (y : BPt A) (hy : y.1.2 ∈ s.E) :
    Qpseq A (fun _ ↦ True) logM V (s.dir.indicator f) y =
      Qpseq A (fun _ ↦ True) logM V f y := by
  rcases Nat.eq_zero_or_pos y.1.1 with h | h
  · rw [Qpseq_scale_zero _ _ _ _ _ _ h, Qpseq_scale_zero _ _ _ _ _ _ h]
    apply indicator_of_mem
    change A.ef (crd A 0 y.1.2) ∈ s.E
    rwa [BlockFormDirichlet.LayerBump.ef_crd0 A (T_zero_of_mem A y.2.2.1.2)]
  obtain ⟨hz, he⟩ := ptOfBP_spec A y
  have hj : 1 ≤ A.toDomSeq.sc (ptOfBP A y) :=
    h.trans_eq (congrArg (fun b : BPt A ↦ b.1.1) he.symm)
  rw [Qpseq_eq, Qpseq_eq, avgW_blk _ _ hz, avgW_blk _ _ hz]
  congr 1
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  have hmem : x ∈ s.dir := s.sub (A.mem_toDomSeq_Ω.mp ((A.toDomSeq.mem_iff x 1).mpr
    (hj.trans_eq (sc_mem_blk _ hz hx).1.symm)))
  rw [indicator_of_mem hmem]

/-- The scalar averages on the shared shells (Supplement `lem:two-run-averages`(i)). -/
theorem Qpseq_shift (U : Config N (SequenceAverages.N0 s.fine))
    (f : Form0 N (SequenceAverages.N0 s.fine)) (y : BPt A) (hy : y.1.2 ∈ s.E) :
    Qpseq s.fine (fun _ ↦ True) logM U f (s.shift y hy) =
      Qpseq A (fun _ ↦ True) logM (firstAverage (fun _ ↦ True) logM U)
        (s.dir.indicator (firstQp U f)) y := by
  refine Eq.trans ?_ (s.Qpseq_indicator _ _ y hy).symm
  have he := congrFun (castₗ_Qpcomp_succ (h := hS A) (m := A.mT) (k := A.k)
    (fun _ ↦ True) logM U f y.1.1) (crd A y.1.1 y.1.2)
  refine Eq.trans ?_ he
  rw [← s.crd_shift y]
  symm
  apply Form0.castₗ_apply_cast

/-- Transfer a sum on A with zero terms off the Dirichlet domain to B with zero terms
on the extra shell (Supplement `prop:scalar-defect`, averaging part). -/
theorem sum_shift {M : Type*} [AddCommMonoid M] (f : BPt A → M) (g : BPt s.fine → M)
    (hA : ∀ y, y.1.2 ∉ s.E → f y = 0) (hB : ∀ y, y.1.1 = 0 → g y = 0)
    (h : ∀ y hy, f y = g (s.shift y hy)) : ∑ y, f y = ∑ y, g y := by
  refine Finset.sum_bij_ne_zero (fun y _ hn ↦ s.shift y (not_not.mp (mt (hA y) hn)))
    (fun _ _ _ ↦ Finset.mem_univ _) ?_ ?_ (fun y _ _ ↦ h y _)
  · intro y _ _ z _ _ he
    apply Subtype.ext
    simpa [Prod.ext_iff] using congrArg Subtype.val he
  · rintro ⟨⟨_ | n, p⟩, hk, hp⟩ _ hn
    · exact (hn (hB _ rfl)).elim
    rw [s.fine_Γ_succ] at hp
    let y : BPt A := ⟨(n, p), Nat.le_of_succ_le_succ hk, hp.1⟩
    exact ⟨y, Finset.mem_univ _, by rw [h y hp.2]; exact hn, rfl⟩

end IsLocalShift
end Lattices.SeqDom
end CoreLean
