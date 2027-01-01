module

public import CoreLean.WilsonLoop.Core.AffinePairRepresentative
public import CoreLean.WilsonLoop.Core.RegularAverageSecondValues
import CoreLean.WilsonLoop.GaugeGroup.Logarithm

/-!
# Backward links of the averaged field for affine representatives

## Main statements

* `IsRegularAverageSetting.exists_twoRunAverage_backward_mem` gives a positive radius depending
  only on `G` and `L` for which the backward links at the first ends of bonds of `X` lie in `G`.
* `IsRegularFamily.exists_pullBack_rep_comb_of_univ` and
  `IsRegularFamily.exists_norm_sub_le_of_defect_univ` are conditional: for correction forms given
  on the whole coarse torus, with their five bounds there, they use these links for the affine disc
  of the pull-back and for the Schwarz estimate.

## Implementation notes

The backward difference at `x` reads a link from `x - e_ν`, possibly outside `X`. Its averaging
box of radius `5L` in fine steps lies in the collar of radius `6L` about `X`. Thus the plaquette
bound on `X⁺` suffices, including at the boundary. The condition `αr ≤ c(L, G)` is a smallness
condition of its own, to be arranged where the theorems are used; it is not derived here from
`eq:regular-conditions`.

The two corollaries assume more on the correction than the source has. Both the form property and
the five bounds are assumed on the whole coarse torus with the transports of `M(U)`, while
`lem:change-of-base`(iii) bounds the correction only at the sites and bonds of `X`. The global
bounds of `exists_comparison_pullForms` are formed with the averaged field of the data of the change
of base, which agrees with `M(U)` only locally, so they do not give these premises. The proof from
local bounds on `X` is `exists_current_defect_of_isRegularFamily` for the correction, then
`IsRegularFamily.norm_sub_le_of_quadMap_pair` and `exists_quadruple_comparison_of_isRegularFamily`.

## References

Supplement `eq:pull-back`, `def:regular-families`, `eq:regular-conditions`,
`lem:regular-real-points`(iii)–(iv), `lem:regular-averages`. Core `lem:average-domain`(i).
-/

public section

open scoped Matrix.Norms.L2Operator

namespace CoreLean

open Lattices SeqDom SequenceAverages MultiscaleAverages RetainedSmallField RetainedVariational
  PairConcrete LatticePaths WilsonLoop

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

namespace WilsonLoop

/-- In the setting of Supplement `lem:regular-averages`, the links read by the backward
differences at every bond of `X` belong to `G` for `αr ≤ c(L, G)` (Core `lem:average-domain`(i)).
This includes the direction of the bond itself. -/
theorem IsRegularAverageSetting.exists_twoRunAverage_backward_mem
    (hGc : IsClosed G.mats) (L : ℕ) :
    ∃ c : ℝ, 0 < c ∧
    ∀ {A : SeqDom} {s : A.IsLocalShift}, A.L = L →
    ∀ {j : ℕ} {X : Set (Tor (ellT A.L A.mT))} {U : Config N (SequenceAverages.N0 s.fine)} {αr : ℝ},
      IsRegularAverageSetting G s j X U αr → αr ≤ c →
      ∀ b : XBonds A X, ∀ ν, s.twoRunAverage U ν (b.val.2 - unit _ ν) ∈ G.carrier := by
  obtain ⟨c, hc, hmem⟩ := IsRegularAverageSetting.exists_twoRunAverage_mem hGc L
  refine ⟨c, hc, ?_⟩
  rintro A s hL j X U αr h hαr ⟨⟨μ, x⟩, hx⟩ ν
  obtain ⟨y, rfl⟩ : ∃ y, Site.cast (nn_succ_succ (hS A) A.mT A.k 0) y = x :=
    ⟨x.cast (nn_succ_succ (hS A) A.mT A.k 0).symm, Site.cast_cast_symm _ x⟩
  have hy : y ∈ coarseSites A X := mem_coarseSites.2 hx.1
  simpa only [Site.cast_sub, Site.cast_unit] using
    hmem hL h hαr (y - unit _ ν) (fun _ ↦ mem_plusCollar_of_dinf_up_sub_unit_le hy ν) ν

end WilsonLoop

namespace Lattices.SeqDom.IsLocalShift.IsRegularFamily

/-- For a regular family on a domain of its own scale (Supplement `def:regular-families`),
the plaquette bound on `X⁺` suffices for the backward links of `M(U)` in `eq:pull-back` when
`αr ≤ c(L, G)`. -/
theorem exists_twoRunAverage_backward_mem (hGc : IsClosed G.mats) (L : ℕ) :
    ∃ c : ℝ, 0 < c ∧
    ∀ {A : SeqDom} {s : A.IsLocalShift}, A.L = L →
    ∀ {hG : G.LieInput} {QA : PairSetting hG A} {QB : PairSetting hG s.fine}
      {Lt : Form1 N (SequenceAverages.N0 s.fine) →ₗ[ℂ] Form1 N (SequenceAverages.N0 A)}
      {j : ℕ} {X : Set (Tor (ellT A.L A.mT))} {α₀ α₁ αr : ℝ}
      {U : Config N (SequenceAverages.N0 s.fine)} {F : ℂ → BaseForms N s.fine},
      s.IsRegularFamily QA QB Lt j X α₀ α₁ αr U F →
      IsLocDomain A j X → 1 ≤ j → j ≤ A.k → 0 ≤ αr → αr ≤ c →
      ∀ b : XBonds A X, ∀ ν, s.twoRunAverage U ν (b.val.2 - unit _ ν) ∈ G.carrier := by
  obtain ⟨c, hc, hmem⟩ := IsRegularAverageSetting.exists_twoRunAverage_backward_mem hGc L
  refine ⟨c, hc, ?_⟩
  intro A s hL hG QA QB Lt j X α₀ α₁ αr U F h hX hj hjk hr hrc
  exact hmem hL (h.isRegularAverageSetting hr (Set.Subset.refl X) hX hj le_rfl hjk) hrc

/-- The affine representatives on `X` of Supplement `lem:regular-real-points`(iii) for
`αr ≤ c(L, G)`, including the boundary of the parameter disc, for a given correction `T`. It is
assumed here that `T` has the form property and its five bounds on the whole coarse torus, with the
transports of `M(U)`. This is stronger than `lem:change-of-base`(iii), which bounds the correction
on `X` only; `IsRegularFamily.pullBack_rep_comb` takes the bounds on `X`, with the values in `𝔤ᶜ`
of the current of the correction there. -/
theorem exists_pullBack_rep_comb_of_univ (hGc : IsClosed G.mats) (L : ℕ) :
    ∃ c : ℝ, 0 < c ∧
    ∀ {A : SeqDom} [NeZero (hS A)] [NeZero A.mT] {s : A.IsLocalShift}, A.L = L →
    ∀ {hG : G.LieInput} {QA : PairSetting hG A} {QB : PairSetting hG s.fine}
      {Lt : Form1 N (SequenceAverages.N0 s.fine) →ₗ[ℂ] Form1 N (SequenceAverages.N0 A)}
      {j : ℕ} {X : Set (Tor (ellT A.L A.mT))} {α₀ α₁ αr : ℝ}
      {U : Config N (SequenceAverages.N0 s.fine)} {F : ℂ → BaseForms N s.fine},
      s.IsRegularFamily QA QB Lt j X α₀ α₁ αr U F →
      IsLocDomain A j X → 1 ≤ j → j ≤ A.k → 0 ≤ αr → αr ≤ c →
    ∀ {t : ℝ}, t ∈ Set.Icc (-2 : ℝ) 2 →
    ∀ {T : SecondEntryForms N (SequenceAverages.N0 A)} {Ccb βΔ : ℝ},
      T.IsFormOf G (aC A) (s.twoRunAverage U) Finset.univ
        (fun b ↦ T.secondEntry (aC A) (s.twoRunAverage U) b.1.1 b.1.2) →
      T.IsOfSizeOn (S := ChangeOfBase.grid (hS A) A.mT A.k) (s.twoRunAverage U)
        Finset.univ Finset.univ j QA.βd (Ccb * α₁ * (a0 A / sp A.L A.k j) ^ βΔ * α₀ / 4) →
    ∀ w : ℂ, Ccb * α₁ * (a0 A / sp A.L A.k j) ^ βΔ * ‖w‖ ≤ 1 →
      PairSpaceRep QA j X α₀ α₁ α₀
        (((s.pullForms U Lt (F t)).comb w { A := 0, K := T.K, ψ := T.ψ, p := T.p }).pairOn X
          (s.twoRunAverage U))
        (restrictSupport A (fineSet A X) (s.twoRunAverage U))
        (restrictForm A X (s.pullForms U Lt (F t)).A) := by
  obtain ⟨c, hc, hbw⟩ := exists_twoRunAverage_backward_mem hGc L
  refine ⟨c, hc, ?_⟩
  intro A _ _ s hL hG QA QB Lt j X α₀ α₁ αr U F h hX hj hjk hr hrc t ht T Ccb βΔ hT hs
  exact h.pullBack_rep_comb_of_univ ht hjk hT hs (hbw hL h hX hj hjk hr hrc)

/-- The Schwarz bound of Supplement `lem:regular-real-points`(iv) for `αr ≤ c(L, G)`, comparing the
pull-back on `X` with the transform by `v` of the pair with the correction `T` added to its current.
As in `exists_pullBack_rep_comb_of_univ`, the form property and the five bounds of `T` are assumed
on the whole coarse torus with the transports of `M(U)`, more than `lem:change-of-base`(iii) gives;
`IsRegularFamily.norm_sub_le_of_defect` takes the bounds on `X`. The values of `v` in `G` are
assumed at the sites of `X` only (expected from `lem:change-of-base`(i)). That the transformed pair
is the pair of run A at the moved field is not stated here; for the site factors `v_U(A')` see
`IsRealPointDefect.restrictPair_quadMap_eq_gaugePair`. -/
theorem exists_norm_sub_le_of_defect_univ [CompactSpace G.carrier] [ConnectedSpace G.carrier]
    (L : ℕ) :
    ∃ c : ℝ, 0 < c ∧
    ∀ {A : SeqDom} [NeZero (hS A)] [NeZero A.mT] {s : A.IsLocalShift}, A.L = L →
    ∀ {hG : G.LieInput} {QA : PairSetting hG A} {QB : PairSetting hG s.fine}
      {Lt : Form1 N (SequenceAverages.N0 s.fine) →ₗ[ℂ] Form1 N (SequenceAverages.N0 A)}
      {j : ℕ} {X : Set (Tor (ellT A.L A.mT))} {α₀ α₁ αr : ℝ}
      {U : Config N (SequenceAverages.N0 s.fine)} {F : ℂ → BaseForms N s.fine},
      s.IsRegularFamily QA QB Lt j X α₀ α₁ αr U F →
      IsLocDomain A j X → 1 ≤ j → j ≤ A.k → 0 ≤ αr → αr ≤ c →
    ∀ {t : ℝ}, t ∈ Set.Icc (-2 : ℝ) 2 →
    ∀ {T : SecondEntryForms N (SequenceAverages.N0 A)} {Ccb βΔ : ℝ},
      T.IsFormOf G (aC A) (s.twoRunAverage U) Finset.univ
        (fun b ↦ T.secondEntry (aC A) (s.twoRunAverage U) b.1.1 b.1.2) →
      T.IsOfSizeOn (S := ChangeOfBase.grid (hS A) A.mT A.k) (s.twoRunAverage U)
        Finset.univ Finset.univ j QA.βd (Ccb * α₁ * (a0 A / sp A.L A.k j) ^ βΔ * α₀ / 4) →
      0 ≤ Ccb * α₁ → Ccb * α₁ ≤ 1 / 2 → 0 ≤ βΔ →
    ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
      {f : RetainedSmallField.PairOn (N := N) A X → E} {B : ℝ}
      {v : Site (SequenceAverages.N0 A) → (Matrix (Fin N) (Fin N) ℂ)ˣ},
      HolomorphicOnSet (pairCoords A) (PairManifold A G X) (pairSpace₂ QA j X α₀ α₁) f →
      (∀ p ∈ pairSpace₂ QA j X α₀ α₁, ‖f p‖ ≤ B) →
      (∀ p ∈ pairSpace₂ QA j X α₀ α₁, ∀ u, (∀ x ∈ fineSet A X, u x ∈ G.carrier) →
        f (gaugePair A u p) = f p) →
      (∀ x ∈ fineSet A X, v x ∈ G.carrier) →
      ‖f (gaugePair A v (X := X) (((s.pullForms U Lt (F t)).pairOn X (s.twoRunAverage U)).1,
          ((s.pullForms U Lt (F t)).pairOn X (s.twoRunAverage U)).2 +
            restrictForm A X (T.secondEntry (aC A) (s.twoRunAverage U)))) -
        f ((s.pullForms U Lt (F t)).pairOn X (s.twoRunAverage U))‖ ≤
          2 * Ccb * α₁ * (a0 A / sp A.L A.k j) ^ βΔ * B := by
  obtain ⟨c, hc, hbw⟩ := exists_twoRunAverage_backward_mem G.isClosed_mats L
  refine ⟨c, hc, ?_⟩
  intro A _ _ s hL hG QA QB Lt j X α₀ α₁ αr U F h hX hj hjk hr hrc t ht T Ccb βΔ hT hs
    hC₀ hC hβ E _ _ f B v hf hB hinv hv
  exact h.norm_sub_le_of_defect_univ ht hjk hT hs (hbw hL h hX hj hjk hr hrc)
    hC₀ hC hβ hf hB hinv hv

end Lattices.SeqDom.IsLocalShift.IsRegularFamily

end CoreLean
