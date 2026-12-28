module

public import CoreLean.WilsonLoop.Core.TorusCollectedSum

@[expose] public section

/-!
# The New Families of Regular Terms on Two Tori

The families `𝐄^{(n+1)}` and `𝐄_c^{(n+1)}` of two steps of one construction on tori of different sizes agree on the small domains, if the old families do (`thm:small-field-step`(ii),
`thm:collected-step`(ii)): the new terms and the gain agree at a pair and at its complex conjugate, hence so do their real parts, and the collected sums agree.

## Main Statements

* `TorusStep.IsShift.E_eq`, `TorusStep.IsShift.Ec_eq`: **the two families along a shift of a domain**.
-/

open Set Filter
open scoped Classical Matrix Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean.WilsonLoop

open RetainedUnit Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge RetainedVariational MultiscaleAverages
  LatticePaths RelativeAverage WalkLocal PairConcrete WalkFamilies WalkBridge RetainedSmallField SequenceOperators GridMaps

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]

omit [NeZero N] in
/-- The complex conjugates of corresponding pairs correspond. -/
theorem LocalShift.Corr.conj {n n' d : ℕ} [NeZero n] [NeZero n'] {X : Set (Site n)} {τ : LocalShift n n' d X} {Y : Finset (Site n)} {Y' : Finset (Site n')} {q : PairOn N Y} {q' : PairOn N Y'}
    (h : τ.Corr q q') : τ.Corr q.conj q'.conj := fun μ x hb hb' => ⟨congrArg ConjAlgebra.conjU (h μ x hb hb').1, congrArg (fun A : Matrix (Fin N) (Fin N) ℂ => Aᴴ) (h μ x hb hb').2⟩

omit [NeZero N] in
/-- Finite sums of families whose terms have the same values have the same values. -/
theorem RegularFamily.sum_eq_sum {n n' : ℕ} [NeZero n] [NeZero n'] {ι : Type*} [Fintype ι] {π c : CubeGrid n} {π' c' : CubeGrid n'} {E : ι → RegularFamily N π c} {E' : ι → RegularFamily N π' c'}
    {X : Finset π.Idx} {X' : Finset π'.Idx} {q : PairOn N (π.unionSites X)} {q' : PairOn N (π'.unionSites X')} {z : c.Idx} {z' : c'.Idx} (h : ∀ i, E' i X' q' z' = E i X q z) :
    RegularFamily.sum E' X' q' z' = RegularFamily.sum E X q z :=
  Finset.sum_congr rfl fun i _ => h i

namespace TorusStep.IsShift

variable {C₁ C₂ : CubeSystem} {Φ : StepFrame C₁ G} {Φ' : StepFrame C₂ G} {𝒲 : StepWorld Φ} {𝒲' : StepWorld Φ'} {n : ℕ} {hk₁ : n < C₁.k} {hk₂ : n < C₂.k}
  {Rf : ∀ j (hj : j ≤ C₁.k), RTermFamily N (C₁.pi j hj)} {Rf' : ∀ j (hj : j ≤ C₂.k), RTermFamily N (C₂.pi j hj)} {Dc : DensityCouplings N C₁} {Dc' : DensityCouplings N C₂}
  {𝒯 : TorusStep 𝒲 hk₁ Rf Dc} {𝒯' : TorusStep 𝒲' hk₂ Rf' Dc'} {F : Finset (C₁.pi (n + 1) hk₁).Idx} {F' : Finset (C₂.pi (n + 1) hk₂).Idx}
  {τ : LocalShift C₁.size C₂.size (C₁.r (n + 1) hk₁).side ((C₁.pi (n + 1) hk₁).unionSites F)} (h : IsShift 𝒯 𝒯' F F' τ)
  {q : PairOn N ((C₁.pi (n + 1) hk₁).unionSites F)} {q' : PairOn N ((C₂.pi (n + 1) hk₂).unionSites F')}
include h

/-- **The new terms of the first family along a shift.** -/
theorem E_eq (hq : q ∈ Φ.Sp.regularPairs Φ.c (n + 1) hk₁ F) (hqq : τ.Corr q q') (z z') : 𝒯'.E F' q' z' = 𝒯.E F q z := by
  have key : ∀ {p : PairOn N ((C₁.pi (n + 1) hk₁).unionSites F)} {p' : PairOn N ((C₂.pi (n + 1) hk₂).unionSites F')}, p ∈ Φ.Sp.regularPairs Φ.c (n + 1) hk₁ F → τ.Corr p p' →
      regularFamilyOf Φ'.D₀ hk₂ (𝒯'.X₀.newE (𝒲'.pot hk₂) Φ'.Q₀.Br 𝒲'.Br_eq) F' p' z' = regularFamilyOf Φ.D₀ hk₁ (𝒯.X₀.newE (𝒲.pot hk₁) Φ.Q₀.Br 𝒲.Br_eq) F p z := fun {p p'} hp hpp =>
    h.newE_eq (𝒲.classes.regular_mem (n + 1) hk₁ F p hp) (hpp.pairCorrOn (Φ.D₀.ef_preimage_toTorus _) (Φ'.D₀.ef_preimage_toTorus _)) (C₁.emb ((C₁.cells (n + 1) hk₁).centre z)) (C₂.emb ((C₂.cells (n + 1) hk₂).centre z'))
  exact congrArg₂ (fun a b : ℂ => 1 / 2 * (a + star b)) (key hq hqq) (key (𝒲.classes.regular_conj _ _ F q hq) hqq.conj)

/-- **The gain along a shift**, at the pairs of the open class. -/
theorem Eg_eq (hq : q ∈ overPairs (torusOver Φ.D₀ hk₁ (Φ.openOver Rf (n + 1))) F) (hqq : τ.Corr q q') (z z') : 𝒯'.Eg F' q' z' = 𝒯.Eg F q z := by
  have key : ∀ {p : PairOn N ((C₁.pi (n + 1) hk₁).unionSites F)} {p' : PairOn N ((C₂.pi (n + 1) hk₂).unionSites F')} {U : Config N C₁.size},
      (p, U) ∈ torusOver Φ.D₀ hk₁ (Φ.openOver Rf (n + 1)) F → τ.Corr p p' →
      regularFamilyOf Φ'.D₀ hk₂ (gain (𝒢 := 𝒯'.geo) 𝒯'.X₀ 𝒯'.X₁ (𝒲'.pot hk₂) Φ'.Q₀.Br 𝒲'.Br_eq) F' p' z' =
        regularFamilyOf Φ.D₀ hk₁ (gain (𝒢 := 𝒯.geo) 𝒯.X₀ 𝒯.X₁ (𝒲.pot hk₁) Φ.Q₀.Br 𝒲.Br_eq) F p z := fun {p p' U} hp hpp =>
    h.gain_eq hp (hpp.pairCorrOn (Φ.D₀.ef_preimage_toTorus _) (Φ'.D₀.ef_preimage_toTorus _)) (C₁.emb ((C₁.cells (n + 1) hk₁).centre z)) (C₂.emb ((C₂.cells (n + 1) hk₂).centre z'))
  obtain ⟨U, hU⟩ := hq
  exact congrArg₂ (fun a b : ℂ => 1 / 2 * (a + star b)) (key hU hqq)
    (key (𝒲.classes.torusOver_conj hk₁ (fun j hj h1 h2 => h.rFamily j hj h1 (Nat.lt_succ_iff.1 h2)) F _ hU) hqq.conj)

/-- **The new terms of the second family along a shift**, at the pairs of the open class. -/
theorem Ec_eq (hq : q ∈ overPairs (torusOver Φ.D₀ hk₁ (Φ.openOver Rf (n + 1))) F) (hqq : τ.Corr q q') (z z') : 𝒯'.Ec F' q' z' = 𝒯.Ec F q z := by
  have hdep : Φ'.c.collection.depth C₂ = Φ.c.collection.depth C₁ := congrArg StepConsts.depth h.consts
  refine congrArg₂ (· + ·) (h.Eg_eq hq hqq z z') (RegularFamily.sum_eq_sum fun j => ?_)
  rw [hdep]
  by_cases hj : (j + 1 : ℕ) + Φ.c.collection.depth C₁ (j + 1) = n + 1
  · rw [dite_eq_left hj, dite_eq_left hj]
    have h1 : 1 ≤ (j + 1 : ℕ) := Nat.le_add_left 1 j
    have hj₁ : (j + 1 : ℕ) ≤ C₁.k := j.2.trans hk₁
    have hj₂ : (j + 1 : ℕ) ≤ C₂.k := j.2.trans hk₂
    have hw : (Rf (j + 1) hj₁).width ≤ 3 := (h.rFamily (j + 1) hj₁ h1 j.2).bounded.width_eq.elim (fun e => e.trans_le (Nat.zero_le 3)) fun e => e.le
    exact RTermFamily.collectedInto_shift (D₁ := Φ.D₀) (D₂ := Φ'.D₀) h.same hj hk₁ hk₂ hj₁ hj₂ (fun i hi => (h.same.sameScales 𝒲 𝒲' hk₁ hk₂).of_le (Nat.lt_succ_iff.1 hi))
      (h.rTerm (j + 1) hj₁ hj₂ h1 j.2) hw (𝒲.classes.two_le_depth _ h1 (hj.le.trans hk₁)) (𝒲.rn.r_dvd n hk₁ (j + 1) j.2 h1) (pow_dvd_r_side hk₁) τ h.image
      (StepFrame.overPairs_subset_fullPairs hj₁ hk₁ h1 hj F hq) hqq z z'
  · rw [dite_eq_right hj, dite_eq_right hj]

end TorusStep.IsShift

end CoreLean.WilsonLoop

end
