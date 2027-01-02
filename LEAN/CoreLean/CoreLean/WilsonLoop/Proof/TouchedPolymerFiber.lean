module

public import CoreLean.WilsonLoop.Proof.MarkedComponentContact
public import CoreLean.WilsonLoop.Proof.MemberlessVertices
public import CoreLean.WilsonLoop.Proof.PolymerComponentSum

/-!
# Summing polymer vertices at a fixed polymer and set of touched members

In the proof of [WL] `prop:rooted-sums`(iv),(v) after `eq:root-reduction`, first sum over
the fine components and retained clusters. The resulting bound depends only on the polymer
`M` and the set `T` of members it touches.

## Main statements

* `Cubes.PolymerKPInput.of_forall_zero_reference` supplies the cluster estimates in the
  absence of a collar.
* `StepGroup.polymerFiber_of_touched_eq` encodes the remaining choices at fixed `M` and `T`.
* `StepGroup.sum_polymerMajorant_mul_le_of_touched_eq` bounds the sum by the product of
  the component and member weights, with one common prefactor.

## Implementation notes

Occurrence supplies the marked polymer and forgets the link choices. The full mark covers
lie in the polymer, so the selected fine cubes meet every connected component of `M`.
This allows a disconnected polymer. The product over touched members may be empty or zero.

## References

[WL] `eq:polymer-activity`, `prop:rooted-sums`(iv),(v), `eq:root-reduction`.
-/

public section

open Finset Real
open scoped ENNReal

namespace CoreLean.WilsonLoop

/-- The uniform cluster estimate of [WL] `prop:rooted-sums`(iv),(v) gives the two estimates
of `prop:collar-count` with zero reference weight. The empty subsum bounds the zero sum. -/
theorem Cubes.PolymerKPInput.of_forall_zero_reference {m : ℕ}
    {B : Multiset (Finset (PolymerGrid.Cube m)) → ℝ} {u : ℝ}
    (hu : (6 * exp 1 + 1) * u + 1 / 800 ≤ 1)
    (hB : ∀ M, Cubes.WeightedClusterBound M B (u * #M)) (M : Finset (PolymerGrid.Cube m)) :
    Cubes.PolymerKPInput M B 0 u := by
  refine Cubes.PolymerKPInput.of_forall hu hB (fun P ↦ ?_) M
  refine ⟨fun _ ↦ le_rfl, fun s _ ↦ ?_⟩
  simpa using (hB P).sum_le ∅ (by simp)

namespace StepGroup

variable {C : CubeSystem} {κ : Type*} [DecidableEq κ] {γ : κ → List (Bond C.size)} {k : ℕ}

/-- At fixed polymer and touched members, an occurring vertex is determined by the union of
its fine components and its retained clusters. These are the choices summed over just after
[WL] `eq:root-reduction` in `prop:rooted-sums`(iv),(v). -/
theorem polymerFiber_of_touched_eq {hk : k + 1 ≤ C.k}
    {N : ℕ} {G : GaugeGroup N} {t : CoreTerm C G k} {d : κ → ℕ}
    {F : DressedLoopForm t γ (d := d)}
    {P : Finset (Finset (C.pi (k + 1) hk).Idx)} {M : Finset (C.pi (k + 1) hk).Idx}
    {T : Finset (TermGroup C γ t.label.ord_le)}
    {s : Finset (MarkedConstituent (C.pi k t.label.ord_le) (C.pi (k + 1) hk)
      (TermGroup C γ t.label.ord_le))}
    (hs : ∀ v ∈ s, .inr v ∈ occurringVertices hk F P ∧ v.polymer = M ∧ v.touched = T) :
    Cubes.PolymerFiber s M (CubeGrid.refine (C.pi k t.label.ord_le) (C.pi (k + 1) hk) M)
      (fun v ↦ v.components.sup id) (fun v ↦ v.clusters) (fun _ ↦ ∅) := by
  refine ⟨?_, ?_, ?_, fun _ _ Γ hΓ ↦ absurd hΓ (notMem_empty Γ)⟩
  · intro v hv w hw he
    obtain ⟨hv', hvM, hvT⟩ := hs v hv
    obtain ⟨hw', hwM, hwT⟩ := hs w hw
    obtain ⟨hY, hKK'⟩ := Prod.mk.inj he
    obtain ⟨hK, -⟩ := Prod.mk.inj hKK'
    exact eq_of_mem_occurringVertices hv' hw' (hvM.trans hwM.symm) hY (hvT.trans hwT.symm) hK
  · intro v hv
    have h := isMarked_of_mem_occurringVertices (hs v hv).1
    rw [← (hs v hv).2.1]
    exact ⟨h.sup_components_nonempty, h.sup_components_subset_refine⟩
  · intro v hv Γ hΓ
    rw [← (hs v hv).2.1]
    exact clusterNotSim_of_mem_occurringVertices (hs v hv).1 hΓ

/-- **The sum over decorations at fixed `M` and `T`** ([WL] `prop:rooted-sums`(iv),(v),
after `eq:root-reduction`). For any finite family of occurring vertices with these coordinates,
each component of `M` contributes one factor `L⁴ exp (-κ') exp (-(r - 3) #Q)`. The prefactor
`exp (198 ν) ϖ` and the product over the members of `T` occur once for the whole family. -/
theorem sum_polymerMajorant_mul_weight_le_of_touched_eq (hk : k + 1 ≤ C.k)
    {N : ℕ} {G : GaugeGroup N} {t : CoreTerm C G k} {d : κ → ℕ}
    (F : DressedLoopForm t γ (d := d)) (P : Finset (Finset (C.pi (k + 1) hk).Idx))
    (B : Multiset (Finset (C.pi (k + 1) hk).Idx) → ℝ) (ν r u κ' ϖ : ℝ)
    (M : Finset (C.pi (k + 1) hk).Idx) (T : Finset (TermGroup C γ t.label.ord_le))
    (s : Finset (MarkedConstituent (C.pi k t.label.ord_le) (C.pi (k + 1) hk)
      (TermGroup C γ t.label.ord_le)))
    (hϖ : 0 ≤ ϖ) (hκ : (C.L : ℝ) ^ 4 * exp (-κ') ≤ 1)
    (hu : (6 * exp 1 + 1) * u + 1 / 800 ≤ 1)
    (hB : ∀ M, Cubes.WeightedClusterBound M B (u * #M))
    (y : TermGroup C γ t.label.ord_le → ℝ≥0∞)
    (hs : ∀ v ∈ s, .inr v ∈ occurringVertices hk F P ∧ v.polymer = M ∧ v.touched = T) :
    (∑ v ∈ s, Cubes.polymerMajorant B 0 ν ϖ r u κ' v.polymer (v.components.sup id)
        v.clusters ∅ * ∏ W ∈ v.touched, (y W).toReal *
          exp (1 / 60 + ν / 64 + 3 / 64 * ν * W.2.size)) ≤
      exp (198 * ν) * ϖ *
        ((∏ Q ∈ Cubes.components M, ((C.L : ℝ) ^ 4 * exp (-κ')) * exp (-(r - 3) * #Q)) *
          ∏ W ∈ T, (y W).toReal * exp (1 / 60 + ν / 64 + 3 / 64 * ν * W.2.size)) := by
  have hside : (C.pi (k + 1) hk).side = C.L * (C.pi k t.label.ord_le).side := by
    rw [C.pi_side, C.pi_side, pow_succ, ← mul_assoc, mul_comm _ C.L]
  have hit (v) (hv : v ∈ s) (Q) (hQ : Q ∈ Cubes.components M) :
      (v.components.sup id ∩
        CubeGrid.refine (C.pi k t.label.ord_le) (C.pi (k + 1) hk) Q).Nonempty := by
    rw [← (hs v hv).2.1] at hQ
    exact (isMarked_of_mem_occurringVertices (hs v hv).1).sup_components_inter_refine_nonempty
      (C.pi_side_dvd_pi_of_le (Nat.le_succ k) hk) hQ
  have hsum := Cubes.sum_polymerMajorant_le_prod_components (C.pi k t.label.ord_le)
    (C.pi (k + 1) hk) M s _ _ _ B 0 C.L ν ϖ r u κ' hside hϖ hκ hu
    (Cubes.PolymerKPInput.of_forall_zero_reference hu hB M) (polymerFiber_of_touched_eq hs) hit
  rw [← mul_assoc]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right hsum
    (prod_nonneg fun W _ ↦ mul_nonneg ENNReal.toReal_nonneg (exp_pos _).le))
  rw [sum_mul]
  refine sum_congr rfl fun v hv ↦ ?_
  rw [(hs v hv).2.1, (hs v hv).2.2]

/-- [WL] `prop:rooted-sums`(v) with the step norms as member weights. -/
theorem sum_polymerMajorant_mul_le_of_touched_eq (hk : k + 1 ≤ C.k)
    {N : ℕ} {G : GaugeGroup N} {t : CoreTerm C G k} {d : κ → ℕ}
    (F : DressedLoopForm t γ (d := d)) (P : Finset (Finset (C.pi (k + 1) hk).Idx))
    (B : Multiset (Finset (C.pi (k + 1) hk).Idx) → ℝ) (ν r u κ' ϖ : ℝ)
    (M : Finset (C.pi (k + 1) hk).Idx) (T : Finset (TermGroup C γ t.label.ord_le))
    (s : Finset (MarkedConstituent (C.pi k t.label.ord_le) (C.pi (k + 1) hk)
      (TermGroup C γ t.label.ord_le)))
    (hϖ : 0 ≤ ϖ) (hκ : (C.L : ℝ) ^ 4 * exp (-κ') ≤ 1)
    (hu : (6 * exp 1 + 1) * u + 1 / 800 ≤ 1)
    (hB : ∀ M, Cubes.WeightedClusterBound M B (u * #M))
    (hs : ∀ v ∈ s, .inr v ∈ occurringVertices hk F P ∧ v.polymer = M ∧ v.touched = T) :
    (∑ v ∈ s, Cubes.polymerMajorant B 0 ν ϖ r u κ' v.polymer (v.components.sup id)
        v.clusters ∅ * ∏ W ∈ v.touched, (F.stepNorm W).toReal *
          exp (1 / 60 + ν / 64 + 3 / 64 * ν * W.2.size)) ≤
      exp (198 * ν) * ϖ *
        ((∏ Q ∈ Cubes.components M, ((C.L : ℝ) ^ 4 * exp (-κ')) * exp (-(r - 3) * #Q)) *
          ∏ W ∈ T, (F.stepNorm W).toReal * exp (1 / 60 + ν / 64 + 3 / 64 * ν * W.2.size)) :=
  sum_polymerMajorant_mul_weight_le_of_touched_eq hk F P B ν r u κ' ϖ M T s hϖ hκ hu hB
    F.stepNorm hs

end StepGroup

end CoreLean.WilsonLoop
