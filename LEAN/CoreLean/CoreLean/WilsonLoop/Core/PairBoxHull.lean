import CoreLean.RetainedPairGeometry
import CoreLean.RetainedPairSpace
import CoreLean.WilsonLoop.Core.CoverGridBox
import CoreLean.WilsonLoop.Core.DivergenceForm
import CoreLean.WilsonLoop.Core.TorusLatticesPatches

/-!
# Upstream's boxes of pairs of sites and the Hölder bounds on a set

The Hölder numbers of the Core's `def:local-divergence-form` count a pair of sites `x ≠ x'` of a
domain `X` when the smallest rectangular box containing the cells of the two values lies in `X`.
Upstream forms this box as a set of real points of the torus (`RetainedSmallField.pairBox`, from
the representative `δ` of `x' - x` of least norm and the offsets `O` of the cell), ours as the box
hull in `ℤ⁴` of `O ∪ (δ + O)`, read at `x` (`HolderBoundOn`, `boxHull`, `displacement`).  This file
shows that a real box in `X` has the sites of the hull in `X`, and that our Hölder bounds on the
fine sites of `X` bound upstream's restricted Hölder numbers (`holderNormOn`) on `X`.

## Main statements

* `CoreLean.WilsonLoop.mem_Icc_of_mem_boxHull_union_vadd`: the coordinates of a point of the hull
  of `O ∪ (d + O)` lie between those of upstream's box.
* `CoreLean.WilsonLoop.ofs_mem_fineSet_of_pairBox_subset`: when upstream's box of `x, x'` lies in
  a set `X` of the torus, the sites of the hull read at `x` are fine sites of `X`.
* `CoreLean.RetainedSmallField.PairBox.reduceCover_mem_fineSet`: the fine sites of a box of
  upstream's condition (i) of `def:pair-space` in `X` are fine sites of `X`.
* `CoreLean.WilsonLoop.HolderBoundOn.holderNormOn_le`: our Hölder bound on the fine sites of `X`
  bounds upstream's Hölder number restricted to pairs whose boxes lie in `X`.

## References

* Core `def:local-divergence-form`, `eq:holder`.
-/

open Finset

open scoped Pointwise

noncomputable section

namespace CoreLean

namespace WilsonLoop

open Lattices SeqDom SequenceAverages RetainedSmallField Transports LatticePaths Blocks

/-- **The coordinates of a point of the hull of `O ∪ (d + O)`** lie between `min(0, d_ν) + min O_ν`
and `max(0, d_ν) + max O_ν`: the bounds of upstream's box of a pair (`pairBox`). -/
theorem mem_Icc_of_mem_boxHull_union_vadd {O : Finset (Fin 4 → ℤ)} (hO : O.Nonempty)
    {d z : Fin 4 → ℤ} (hz : z ∈ boxHull ((O : Set (Fin 4 → ℤ)) ∪ (d +ᵥ (O : Set (Fin 4 → ℤ)))))
    (ν : Fin 4) :
    min 0 (d ν) + O.inf' hO (fun o ↦ o ν) ≤ z ν ∧ z ν ≤ max 0 (d ν) + O.sup' hO (fun o ↦ o ν) := by
  obtain ⟨p, hp, p', hp', h₁, h₂⟩ := hz ν
  constructor
  · refine le_trans ?_ h₁
    rcases hp with hp | ⟨o, ho, rfl⟩
    · have := O.inf'_le (fun o ↦ o ν) (mem_coe.1 hp)
      have := min_le_left 0 (d ν)
      linarith
    · have := O.inf'_le (fun o ↦ o ν) (mem_coe.1 ho)
      have := min_le_right 0 (d ν)
      simp only [vadd_eq_add, Pi.add_apply]
      linarith
  · refine h₂.trans ?_
    rcases hp' with hp' | ⟨o, ho, rfl⟩
    · have := O.le_sup' (fun o ↦ o ν) (mem_coe.1 hp')
      have := le_max_left 0 (d ν)
      linarith
    · have := O.le_sup' (fun o ↦ o ν) (mem_coe.1 ho)
      have := le_max_right 0 (d ν)
      simp only [vadd_eq_add, Pi.add_apply]
      linarith

variable {S : SeqDom}

/-- **A box of upstream's Hölder numbers in `X` has the sites of its hull in `X`**: if upstream's
box `pairBox` of the cells with the offsets `O` at `x` and `x'` lies in a set `X` of the torus,
every site `x + z`, `z` in the box hull of `O ∪ (δ + O)` with `δ` the displacement from `x` to
`x'`, is a fine site of `X`: its point `(x + z) a₀` is a point of the real box. -/
theorem ofs_mem_fineSet_of_pairBox_subset {O : Finset (Fin 4 → ℤ)} (hO : O.Nonempty)
    {x x' : Site (SequenceAverages.N0 S)} {X : Set (Tor (ellT S.L S.mT))}
    (h : pairBox S O hO x x' ⊆ X)
    {z : Fin 4 → ℤ}
    (hz : z ∈ boxHull ((O : Set (Fin 4 → ℤ)) ∪ (displacement x x' +ᵥ (O : Set (Fin 4 → ℤ))))) :
    ofs x z ∈ fineSet S X := by
  have ha : 0 < a0 S := eta_pos S.Lpos
  refine h ⟨fun ν ↦ a0 S * ((x ν).val + z ν), fun ν ↦ ?_, ?_⟩
  · obtain ⟨h₁, h₂⟩ := mem_Icc_of_mem_boxHull_union_vadd hO hz ν
    have h₁' : ((min 0 (displacement x x' ν) + O.inf' hO (fun o ↦ o ν) : ℤ) : ℝ) ≤ z ν := by
      exact_mod_cast h₁
    have h₂' :
        (z ν : ℝ) ≤ ((max 0 (displacement x x' ν) + O.sup' hO (fun o ↦ o ν) : ℤ) : ℝ) := by
      exact_mod_cast h₂
    exact ⟨mul_le_mul_of_nonneg_left (add_le_add le_rfl h₁') ha.le,
      mul_le_mul_of_nonneg_left (add_le_add le_rfl h₂') ha.le⟩
  · funext ν
    change ((((ofs x z ν).val : ℝ) * eta S.L S.k : ℝ) : AddCircle (ellT S.L S.mT)) = _
    rw [coe_val_mul_eta (t := (x ν).val + z ν) S.Lpos (SequenceAverages.N0_eq S) (by simp [ofs])]
    congr 1
    push_cast
    ring

/-- **The fine sites of a box of upstream's condition (i) are fine sites of the set**
(`def:pair-space`(i)): if the real box of a grid box of cells of `π_j` lies in a set `X` of the
torus (`PairBox`), the reductions of its fine sites are fine sites of `X`. -/
theorem _root_.CoreLean.RetainedSmallField.PairBox.reduceCover_mem_fineSet
    {X : Set (Tor (ellT S.L S.mT))} {j : ℕ} {B : RetainedGauge.CoverGridBox}
    (hB : PairBox S X j B) {z : Fin 4 → ℤ} (hz : z ∈ B.fineSites (boxWidth S j) 0) :
    RetainedGauge.reduceCover (SequenceAverages.N0 S) z ∈ fineSet S X := by
  have hm := hB.2 _ (B.smul_mem_minimalOrbitCoverBox (eta_pos S.Lpos).le hz)
  have e : S.ef (RetainedGauge.reduceCover _ z) =
      RetainedVariational.minimalOrbitCoverProjection S fun μ ↦ eta S.L S.k * z μ := by
    funext ν
    change ((((RetainedGauge.reduceCover _ z ν).val : ℝ) * eta S.L S.k : ℝ) :
      AddCircle (ellT S.L S.mT)) = ((eta S.L S.k * z ν : ℝ) : AddCircle (ellT S.L S.mT))
    rw [coe_val_mul_eta (t := z ν) S.Lpos (SequenceAverages.N0_eq S)
      (by simp [RetainedGauge.reduceCover]), mul_comm]
  change S.ef _ ∈ X
  rw [e]
  exact hm

/-- **Our Hölder bound bounds upstream's restricted Hölder number** (Core, `eq:holder`,
`def:local-divergence-form`): for a set `X'` of the torus with the fine sites `X`, components `f i`
with the cells of offsets `O i ∋ 0`, and a property `P` of the pairs whose boxes (`pairBox`) lie in
`X'`, a Hölder bound `c ≥ 0` of `f` on `X` (`HolderBoundOn`, at the scale `L^j`) bounds upstream's
Hölder number of `f` restricted to `P` (`holderNormOn`). -/
theorem HolderBoundOn.holderNormOn_le {N : ℕ} {V : Config N (SequenceAverages.N0 S)}
    {X : Finset (Site (SequenceAverages.N0 S))}
    {X' : Set (Tor (ellT S.L S.mT))} (hX : fineSet S X' = X) {ι : Type*} [Finite ι]
    {O : ι → Finset (Fin 4 → ℤ)} (hO : ∀ i, (O i).Nonempty) (h0 : ∀ i, (0 : Fin 4 → ℤ) ∈ O i)
    {f : ι → Form0 N (SequenceAverages.N0 S)} {j : ℕ} {c β : ℝ} (hc : 0 ≤ c)
    (hF : HolderBoundOn V X X (S.L ^ j) (fun i ↦ (O i : Set (Fin 4 → ℤ))) f c β)
    {P : ι → Site (SequenceAverages.N0 S) → Site (SequenceAverages.N0 S) → Prop}
    (hP : ∀ i x x', P i x x' → pairBox S (O i) (hO i) x x' ⊆ X') :
    holderNormOn S.L j V β f P ≤ c := by
  refine (holderNormOn_le_iff hc).2 fun i x x' γ hPi hne hd hγ ↦ ?_
  have hmem : ∀ z ∈ boxHull ((O i : Set (Fin 4 → ℤ)) ∪
      (displacement x x' +ᵥ (O i : Set (Fin 4 → ℤ)))), ofs x z ∈ X := fun z hz ↦ by
    have := ofs_mem_fineSet_of_pairBox_subset (hO i) (hP i x x' hPi) hz
    rwa [hX] at this
  have hx : x ∈ X := by
    simpa [ofs_zero] using hmem 0 (subset_boxHull _ (Or.inl (h0 i)))
  have hx' : x' ∈ X := by
    have hδ : displacement x x' ∈ displacement x x' +ᵥ (O i : Set (Fin 4 → ℤ)) :=
      ⟨0, h0 i, by simp⟩
    simpa using hmem _ (subset_boxHull _ (Or.inr hδ))
  rw [term_le_iff hne S.Lpos]
  have := hF i x x' γ hx hx' hγ (d1_pos hne) hd hmem
  push_cast at this
  rwa [mul_comm]

end WilsonLoop

end CoreLean
