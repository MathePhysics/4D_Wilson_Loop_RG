module

public import CoreLean.WilsonLoop.Core.TwoRunFields

/-!
# The cubes of the walks of two runs

The cubes `□ ∈ 𝒟` of the scale `j` of run A are cubes of the scale `j + 1` of run B, when the
additional domain of run B is the torus. If the first positive domain of run A is also the
torus, every walk cube of run B arises this way.

## Main statements

* `exists_isSameCube`, `exists_isSameCube_of_fine`: matching cubes of `𝒟` in the two runs.
* `IsSameCube.enl_subset_ySigma`, `IsSameCube.enl_subset_ySigma_of_fine`: transport of the
  condition `□̃^r ⊆ Y(σ)` in both directions.
* `TwoRunStep.zA_subset_zB`, `TwoRunStep.mem_zA_of_mem_zB`: the sets `Z(σ)` agree at sites of A.

## Implementation notes

The grid indices at shared scales correspond by equality of periods. The scale-zero
Dirichlet condition in A is automatic when its next domain is the torus, since no
scale-zero cube can then belong to `𝒟`.

## References

* Supplement `sec:two-run-families`, `def:two-run-step`, `lem:two-run-parameter-operators`.
* Core `def:walk-cubes`(i), `def:parameter-operators`(iii), `prop:parameter-field`.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

open Lattices SeqDom SequenceAverages WalkBridge WalkLocal WalkFamilies

namespace Lattices.SeqDom.IsLocalShift

variable {A : SeqDom} (sh : A.IsLocalShift)

/-- The domains of run B at the shared scales are those of run A, also at the scale `0` of run A
(Supplement `def:two-run-step`). -/
theorem fine_Ω_succ_of_E_eq (hE : sh.E = Set.univ) (j : ℕ) : sh.fine.Ω (j + 1) = A.Ω j := by
  rcases j.eq_zero_or_pos with rfl | hj
  · rw [sh.fine_Ω_one, hE, A.Ω_zero]
  · exact sh.fine_Ω_succ hj

end Lattices.SeqDom.IsLocalShift

namespace WilsonLoop

section Cubes

variable {A : SeqDom} {sh : A.IsLocalShift} {hM : 12 ≤ A.L ^ A.mM} {hR : 12 * A.L ≤ A.R}
  {hM' : 12 ≤ sh.fine.L ^ sh.fine.mM} {hR' : 12 * sh.fine.L ≤ sh.fine.R}
  {ΩA : Set (Tor (ellT A.L A.mT))} {ΩB : Set (Tor (ellT sh.fine.L sh.fine.mT))}

variable (hM hR) in
/-- The common grid at scales `i` and `i + 1` (Core `def:walk-cubes`(i)). The test for membership
in `𝒟` in B is the one in A with the torus as Dirichlet domain. -/
private theorem exists_cubeIndexEquiv (hD' : GridDirichlet sh.fine hM' hR' ΩB)
    (hE : sh.E = Set.univ) (i : Fin (A.k + 1)) :
    ∃ e : (Fin 4 → ZMod ((toScales A hM hR).P i)) ≃
        (Fin 4 → ZMod ((toScales sh.fine hM' hR').P (i + 1))), ∀ c,
      IsSameCube sh (⟨i, c⟩ : Cube A hM hR) (⟨i.succ, e c⟩ : Cube sh.fine hM' hR') ∧
        ((toDomainsDirichlet sh.fine hM' hR' hD').InD ⟨i.succ, e c⟩ ↔
          (toDomains A hM hR).InD ⟨i, c⟩) := by
  have hP : (toScales sh.fine hM' hR').P (i + 1) = (toScales A hM hR).P i := by
    change 2 * A.L ^ (A.mT - A.mM + (A.k + 1 - (i.val + 1))) =
      2 * A.L ^ (A.mT - A.mM + (A.k - i.val))
    rw [Nat.add_sub_add_right]
  obtain ⟨e, he⟩ : ∃ e : (Fin 4 → ZMod ((toScales A hM hR).P i)) ≃
      (Fin 4 → ZMod ((toScales sh.fine hM' hR').P (i + 1))), ∀ c μ, (e c μ).val = (c μ).val := by
    rw [hP]
    exact ⟨Equiv.refl _, fun _ _ ↦ rfl⟩
  have hs : (toScales sh.fine hM' hR').s (i + 1) = (toScales A hM hR).s i :=
    congrArg (((A.L ^ A.mM : ℕ) : ℝ) * ·) (A.sp_shift i)
  have hΩ (j : ℕ) : (toDomainsDirichlet sh.fine hM' hR' hD').Ω (j + 1) =
      (toDomains A hM hR).Ω j :=
    congrArg (qT (ellT A.L A.mT) ⁻¹' ·) (sh.fine_Ω_succ_of_E_eq hE j)
  refine ⟨e, fun c ↦ ?_⟩
  have hcen : PartitionUnity.cen ((toScales sh.fine hM' hR').s (i + 1)) (e c) =
      PartitionUnity.cen ((toScales A hM hR).s i) c := by
    funext μ
    simp only [PartitionUnity.cen, PartitionUnity.corner, he, hs]
  refine ⟨⟨rfl, congrArg (qT (ellT A.L A.mT)) hcen⟩, ?_⟩
  unfold PartitionUnity.Domains.InD
  refine exists_congr fun ε ↦ ?_
  have hg : PartitionUnity.gcube (toScales sh.fine hM' hR') (i + 1)
      (PartitionUnity.gc (toScales sh.fine hM' hR') i.succ (e c) ε) =
      PartitionUnity.gcube (toScales A hM hR) i (PartitionUnity.gc (toScales A hM hR) i c ε) := by
    unfold PartitionUnity.gc
    simp only [Fin.val_succ, hcen]
    simp only [PartitionUnity.gcube, hs]
    rfl
  have hD : (toDomains A hM hR).ΩD = Set.univ := rfl
  simp only [Fin.val_succ, hg, hΩ, Nat.succ_ne_zero, false_implies, hD, Set.subset_univ,
    implies_true]

/-- **The cubes of run A are cubes of run B** (Supplement `sec:two-run-families`): if the additional
domain of run B is the torus, each cube of `𝒟` of the scale `j` of run A is a cube of `𝒟` of the
scale `j + 1` of run B.  The Dirichlet domains restrict the cubes of the scale zero only. -/
theorem exists_isSameCube (hD : GridDirichlet A hM hR ΩA) (hD' : GridDirichlet sh.fine hM' hR' ΩB)
    (hE : sh.E = Set.univ) {q : Cube A hM hR} (hq : (toDomainsDirichlet A hM hR hD).InD q) :
    ∃ q' : Cube sh.fine hM' hR', (toDomainsDirichlet sh.fine hM' hR' hD').InD q' ∧
      IsSameCube sh q q' := by
  obtain ⟨i, c⟩ := q
  obtain ⟨e, he⟩ := exists_cubeIndexEquiv hM hR hD' hE i
  obtain ⟨ε, h₁, h₂, -⟩ := hq
  refine ⟨⟨i.succ, e c⟩, (he c).2.mpr ?_, (he c).1⟩
  exact ⟨ε, h₁, h₂, fun _ ↦ Set.subset_univ _⟩

/-- **Every walk cube of B comes from A** (Supplement `def:two-run-step`(i), Core
`def:walk-cubes`(i)) when the first positive domain of each run is the torus. -/
theorem exists_isSameCube_of_fine (hD : GridDirichlet A hM hR ΩA)
    (hD' : GridDirichlet sh.fine hM' hR' ΩB) (hE : sh.E = Set.univ) (h₁ : A.Ω 1 = Set.univ)
    {q' : Cube sh.fine hM' hR'} (hq' : (toDomainsDirichlet sh.fine hM' hR' hD').InD q') :
    ∃ q : Cube A hM hR, (toDomainsDirichlet A hM hR hD).InD q ∧ IsSameCube sh q q' := by
  obtain ⟨⟨j, hj⟩, c'⟩ := q'
  cases j with
  | zero =>
    obtain ⟨_, _, h, _⟩ := hq'
    refine absurd (fun x _ ↦ ?_) h
    change _ ∈ sh.fine.Ω 1
    rw [sh.fine_Ω_one, hE]
    exact Set.mem_univ _
  | succ j =>
    let i : Fin (A.k + 1) := ⟨j, Nat.lt_of_succ_lt_succ hj⟩
    obtain ⟨e, he⟩ := exists_cubeIndexEquiv hM hR hD' hE i
    obtain ⟨c, rfl⟩ := e.surjective c'
    obtain ⟨ε, hsub, hnsub, -⟩ := (he c).2.mp hq'
    refine ⟨⟨i, c⟩, ⟨ε, hsub, hnsub, fun hi ↦ ?_⟩, (he c).1⟩
    refine absurd (fun x _ ↦ ?_) hnsub
    change _ ∈ A.Ω (i.val + 1)
    rw [hi, h₁]
    exact Set.mem_univ _

/-- **The enlargement of the same cube lies in `Y(σ)` for both runs**: `Y(σ)` is a union of cubes of
`π_n` (Core `def:parameter-operators`(i)), and a cube of `π_n` meets `□̃^r` in the sites of run B
only if it does in those of run A. -/
theorem IsSameCube.enl_subset_ySigma {q : Cube A hM hR} {q' : Cube sh.fine hM' hR'}
    (h : IsSameCube sh q q') {r m n : ℕ} (hmn : m + n ≤ A.mT + A.k)
    {Yc : Set (Tor (ellT A.L A.mT))} {σ : Finset (Tor (ellT A.L A.mT))}
    (hc : IsCellUnion A m n Yc) (hσ : (σ : Set _) ⊆ paramCubes (S := A) m n Yc)
    (hq : enl q r ⊆ YSigma (S := A) m n Yc σ) :
    enl q' r ⊆ YSigma (S := sh.fine) m (n + 1) Yc σ := by
  intro y hy
  rw [ParameterFamilies.ySigma_eq, region_fine_succ]
  obtain ⟨c, hcL, hyc⟩ := cells_cover (piSide_pos (S := A) m n) (sh.fine.ef y)
  obtain ⟨x, hx, hxc⟩ := (h.exists_mem_cell_iff r hcL).1 ⟨y, hy, hyc⟩
  obtain ⟨C, hC, rfl⟩ := hc
  rcases hq hx with hx' | hx'
  · obtain ⟨c', hc', hxc'⟩ := Set.mem_iUnion₂.1 hx'
    obtain rfl := cell_unique hmn hcL (hC hc') hxc hxc'
    exact Or.inl (Set.mem_biUnion hc' hyc)
  · obtain ⟨c', hc', hxc'⟩ := Set.mem_iUnion₂.1 hx'
    obtain rfl := cell_unique hmn hcL (hσ hc').1 hxc hxc'
    exact Or.inr (Set.mem_biUnion hc' hyc)

/-- Containment of the enlargement in `Y(σ)` passes from B to A at any centre and set of
parameter cubes (Supplement `def:two-run-step`(i), Core `def:parameter-operators`(iii)). -/
theorem IsSameCube.enl_subset_ySigma_of_fine {q : Cube A hM hR} {q' : Cube sh.fine hM' hR'}
    (h : IsSameCube sh q q') {r m n : ℕ} {Yc σ : Set (Tor (ellT A.L A.mT))}
    (hq : enl q' r ⊆ YSigma (S := sh.fine) m (n + 1) Yc σ) :
    enl q r ⊆ YSigma (S := A) m n Yc σ := by
  intro x hx
  obtain ⟨y, hy⟩ := sh.exists_fine_ef_eq x
  have hyq := hq ((h.mem_enl_iff r y).2 (hy ▸ hx))
  rwa [YSigma, Set.mem_preimage, hy, piSide_fine_succ] at hyq

end Cubes

namespace TwoRunStep

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {hG : G.LieInput} {ν : TwoRunNumbers}
  {T : TwoRunStep hG ν} {Yc : Set (Tor (ellT T.A.L T.A.mT))} {σ : Finset (Tor (ellT T.A.L T.A.mT))}
  {s : Tor (ellT T.A.L T.A.mT) → ℂ}

/-- **`Z^A(σ) ⊆ Z^B(σ)`**: the set `Z(σ)` formed with the cubes and the sites of run A lies in that
of run B (Supplement `def:two-run-step`; Core `def:parameter-operators`). -/
theorem zA_subset_zB (hs : T.IsParameter Yc σ s) : T.zA Yc σ ⊆ T.zB Yc σ := by
  rintro _ ⟨q, hq, hY, x, hx, rfl⟩
  obtain ⟨q', hq', h⟩ := exists_isSameCube T.famA.hD T.famB.hD T.E_eq hq
  obtain ⟨z, hz⟩ := T.shift.exists_fine_ef_eq x
  exact ⟨q', hq', h.enl_subset_ySigma T.famA.le_top hs.centre hs.cells hY, z,
    (h.mem_enl_iff 4 z).2 (hz ▸ hx), hz⟩

/-- At a site of run A, membership in `Z^B(σ)` implies membership in `Z^A(σ)`
(Supplement `def:two-run-step`(i), Core `prop:parameter-field`). -/
theorem mem_zA_of_mem_zB (x : Site (SequenceAverages.N0 T.A)) (hx : T.A.ef x ∈ T.zB Yc σ) :
    T.A.ef x ∈ T.zA Yc σ := by
  obtain ⟨q', hq', hY, y, hy, hyx⟩ := hx
  obtain ⟨q, hq, h⟩ := exists_isSameCube_of_fine T.famA.hD T.famB.hD T.E_eq
    (T.Ω_eq 1 T.one_le_n) hq'
  refine ⟨q, hq, h.enl_subset_ySigma_of_fine hY, x, ?_, rfl⟩
  have hx := (h.mem_enl_iff 4 y).mp hy
  rwa [hyx] at hx

end TwoRunStep

end WilsonLoop

end CoreLean
