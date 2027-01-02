module

public import CoreLean.WilsonLoop.Core.ChainPairSetting
public import CoreLean.WilsonLoop.Core.CloseOldFamilies
public import CoreLean.WilsonLoop.Proof.WLConstruction
import CoreLean.WilsonLoop.Core.OldTermData
import CoreLean.WilsonLoop.Core.LocalShiftUniv

/-!
# The chains of two histories as a local shift; close old families at the first orders

The first families of two runs at adjacent cutoffs are formed on the tori of the chain `𝔗_∞`
([WL] `eq:beta-definition`): the coefficient `β_{j+1}` of run A at the step `j` and the coefficient
of run B at the step `j + 1` read the same torus `𝕋_m`, with one more fine scale in run B. This file
shows that the two sequences of domains are those of two runs in the sense of Supplement
`def:two-local-sequences`(i) (a local shift, `SeqDom.IsLocalShift`, whose new domain is the whole
torus), that the thresholds of the two runs agree at the shared scales, and gives the closeness of
the old families (Supplement `def:close-old-families`) at the first orders.

## Main statements

* `IsLocalShift.familiesClose_zero`: at the order zero the old families of any two runs are close.
* `IsLocalShift.familiesClose_of_norm_le_add`, `IsLocalShift.familiesClose_of_norm_le`: the
  individual bounds of the terms and the coefficients of the two runs give the closeness with the
  sum of the constants; with the constants `E₀` of both runs, the closeness with `2E₀` (Supplement
  `sec:two-run-old-terms`, first paragraph; the hypothesis `e_j ≤ 2E₀` of
  `lem:two-run-recursion`).
* `IsLocalShift.FamiliesClose.mono`: closeness with larger constants.
* `ZeroCouplingSetting.levelShift`, `ZeroCouplingSetting.exists_levelShift`: the sequence of the
  level `j + 2` of the torus `𝕋_m` of the chain for the step `n + 2` is the finer run of the
  sequence of the level `j + 1` of the same torus for the step `n + 1`, with the new domain the
  whole torus; `levelShift_fine_Ω` and the lemmas around it compare the fields.
* `ParameterConstants.tubeThreshold_succ_succ`: the thresholds of the step `j + 1` at the cutoff
  `K + 1` and of the step `j` at the cutoff `K` agree ([WL] `lem:shared-parameters`).

## Implementation notes

* The transpose of the lift `Lt` stays a parameter of `FamiliesClose`, as in
  `Core/CloseOldFamilies.lean`. For the chains it is `IsLocalShift.torusLiftT` of the shift
  `levelShift`.

## References

* Supplement `def:two-local-sequences`(i), `def:close-old-families`, `sec:two-run-old-terms`,
  `lem:two-run-recursion`.
* [WL] `eq:beta-definition`, `lem:shared-parameters`, `def:tube-parameters`.
-/

public section

open Set

noncomputable section

namespace CoreLean

open SequenceAverages SequenceOperators MultiscaleAverages RetainedSmallField PairConcrete
  WilsonLoop

namespace Lattices.SeqDom.IsLocalShift

variable {N : ℕ} {A : SeqDom} (s : A.IsLocalShift)
  (Fam : ℕ → Set (Tor (ellT A.L A.mT)) → Config N (SequenceAverages.N0 s.fine) →
    (ℂ → BaseForms N s.fine) → Prop)
  (Lt : Config N (SequenceAverages.N0 s.fine) →
    Form1 N (SequenceAverages.N0 s.fine) →ₗ[ℂ] Form1 N (SequenceAverages.N0 A))
  (EA : ℕ → TermFamily (N := N) A) (EB : ℕ → TermFamily (N := N) s.fine)
  (βA βB : ℕ → ℝ) (κ Cβ : ℝ) {n : ℕ}

/-- **At the order zero the old families of any two runs are close** (Supplement
`def:close-old-families`): the scales of the definition are `1 ≤ j ≤ n`, and there is none for
`n = 0`. -/
theorem familiesClose_zero (EΔ : ℕ → ℝ) :
    s.FamiliesClose Fam Lt 0 EA EB βA βB κ Cβ EΔ where
  term _ h₁ h₀ := by omega
  coeff _ h₁ h₀ := by omega

variable {Fam Lt EA EB βA βB κ Cβ}

/-- **The old families are close with the sum of the individual constants** (Supplement
`sec:two-run-old-terms`, first paragraph): if at every scale `1 ≤ j ≤ n` the terms of run B at the
points of the families of the class, and those of run A at their pull-backs, are bounded by
`E^B_j e^{-κd_j(X)}` and `E^A_j e^{-κd_j(X)}`, and the coefficients by `Cβ E^B_j` and `Cβ E^A_j`,
then the old families are close with the constants `E^A_j + E^B_j`: the triangle inequality. -/
theorem familiesClose_of_norm_le_add {EA' EB' : ℕ → ℝ}
    (hB : ∀ j, 1 ≤ j → j ≤ n → ∀ X, IsLocDomain A j X → ∀ z ∈ A.TL j ∩ X, ∀ U F, Fam j X U F →
      ‖EB j X ((s.familyPoint F).pairOn X U) z‖ ≤ EB' j * Real.exp (-κ * linearSize A j X))
    (hA : ∀ j, 1 ≤ j → j ≤ n → ∀ X, IsLocDomain A j X → ∀ z ∈ A.TL j ∩ X, ∀ U F, Fam j X U F →
      ‖EA j X ((s.pullForms U (Lt U) (s.familyPoint F)).pairOn X (s.twoRunAverage U)) z‖ ≤
        EA' j * Real.exp (-κ * linearSize A j X))
    (hβA : ∀ j, 1 ≤ j → j ≤ n → |βA j| ≤ Cβ * EA' j)
    (hβB : ∀ j, 1 ≤ j → j ≤ n → |βB j| ≤ Cβ * EB' j) :
    s.FamiliesClose Fam Lt n EA EB βA βB κ Cβ fun j ↦ EA' j + EB' j where
  term j h₁ hn X hX z hz U F hF := by
    have h := (norm_sub_le _ _).trans
      (add_le_add (hB j h₁ hn X hX z hz U F hF) (hA j h₁ hn X hX z hz U F hF))
    linarith
  coeff j h₁ hn := by
    have h := (abs_sub _ _).trans (add_le_add (hβB j h₁ hn) (hβA j h₁ hn))
    linarith

/-- **The first orders from the individual bounds** (Supplement `sec:two-run-old-terms`, first
paragraph; the hypothesis `e_j ≤ 2E₀, j ≤ n₀` of `lem:two-run-recursion`): if the terms of both
runs at the points of the families of the class and at their pull-backs are bounded by
`E₀ e^{-κ d_j(X)}` (Core `def:regular-terms`(iii)) and both coefficients by `Cβ E₀`, the old
families are close with the constants `2E₀` at every order. -/
theorem familiesClose_of_norm_le {E₀ : ℝ}
    (hB : ∀ j, 1 ≤ j → j ≤ n → ∀ X, IsLocDomain A j X → ∀ z ∈ A.TL j ∩ X, ∀ U F, Fam j X U F →
      ‖EB j X ((s.familyPoint F).pairOn X U) z‖ ≤ E₀ * Real.exp (-κ * linearSize A j X))
    (hA : ∀ j, 1 ≤ j → j ≤ n → ∀ X, IsLocDomain A j X → ∀ z ∈ A.TL j ∩ X, ∀ U F, Fam j X U F →
      ‖EA j X ((s.pullForms U (Lt U) (s.familyPoint F)).pairOn X (s.twoRunAverage U)) z‖ ≤
        E₀ * Real.exp (-κ * linearSize A j X))
    (hβA : ∀ j, 1 ≤ j → j ≤ n → |βA j| ≤ Cβ * E₀) (hβB : ∀ j, 1 ≤ j → j ≤ n → |βB j| ≤ Cβ * E₀) :
    s.FamiliesClose Fam Lt n EA EB βA βB κ Cβ fun _ ↦ 2 * E₀ := by
  simpa only [two_mul] using
    s.familiesClose_of_norm_le_add (EA' := fun _ ↦ E₀) (EB' := fun _ ↦ E₀) hB hA hβA hβB

variable {s} in
/-- **Closeness with larger constants** (Supplement `def:close-old-families`): closeness with the
constants `E^Δ_j` gives closeness with constants `E'_j ≥ E^Δ_j` at the scales `1 ≤ j ≤ n`, for a
nonnegative number `Cβ` of the bound of the coefficients. -/
theorem FamiliesClose.mono {EΔ EΔ' : ℕ → ℝ} (hCβ : 0 ≤ Cβ)
    (h : s.FamiliesClose Fam Lt n EA EB βA βB κ Cβ EΔ)
    (hle : ∀ j, 1 ≤ j → j ≤ n → EΔ j ≤ EΔ' j) :
    s.FamiliesClose Fam Lt n EA EB βA βB κ Cβ EΔ' where
  term j h₁ hn X hX z hz U F hF := (h.term j h₁ hn X hX z hz U F hF).trans
    (mul_le_mul_of_nonneg_right (hle j h₁ hn) (Real.exp_pos _).le)
  coeff j h₁ hn := (h.coeff j h₁ hn).trans (mul_le_mul_of_nonneg_left (hle j h₁ hn) hCβ)

end Lattices.SeqDom.IsLocalShift

namespace WilsonLoop

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {L : ℕ}

namespace ZeroCouplingSetting

variable (P : ZeroCouplingSetting G L) (n m j : ℕ) (hj : j ≤ n)

/-- **The chain tori of the steps `n + 1` and `n + 2` carry two runs** (Supplement
`def:two-local-sequences`(i) in the torus setting; [WL] `eq:beta-definition`): the local shift of
the sequence of the level `j + 1` of the torus `𝕋_m` of the chain for the step `n + 1` whose new
domain is the whole torus. Its run B is the sequence of the level `j + 2` of the same torus for the
step `n + 2` (`levelShift_fine_Ω` and the lemmas after it, `levelShift_fine`). -/
def levelShift : (P.levelSeqDom n m j hj).IsLocalShift :=
  Lattices.SeqDom.IsLocalShift.univ _

@[simp] theorem levelShift_E : (P.levelShift n m j hj).E = univ :=
  Lattices.SeqDom.IsLocalShift.univ_E _

/-! The fields of run B of the level shift are those of the level `j + 2` for the step `n + 2`.
They are stated one by one, since the domains `Ω` depend on the other fields, so that an equality
of the two sequences cannot be rewritten at a field. -/

theorem levelShift_fine_L :
    (P.levelShift n m j hj).fine.L = (P.levelSeqDom (n + 1) m (j + 1) (Nat.succ_le_succ hj)).L :=
  rfl

theorem levelShift_fine_k :
    (P.levelShift n m j hj).fine.k = (P.levelSeqDom (n + 1) m (j + 1) (Nat.succ_le_succ hj)).k :=
  rfl

theorem levelShift_fine_mT :
    (P.levelShift n m j hj).fine.mT = (P.levelSeqDom (n + 1) m (j + 1) (Nat.succ_le_succ hj)).mT :=
  rfl

theorem levelShift_fine_mM :
    (P.levelShift n m j hj).fine.mM = (P.levelSeqDom (n + 1) m (j + 1) (Nat.succ_le_succ hj)).mM :=
  rfl

theorem levelShift_fine_R :
    (P.levelShift n m j hj).fine.R = (P.levelSeqDom (n + 1) m (j + 1) (Nat.succ_le_succ hj)).R :=
  rfl

/-- The domains of run B of the level shift: the torus up to the order `j + 2`, `∅` above. -/
theorem levelShift_fine_Ω_eq_ite (i : ℕ) :
    (P.levelShift n m j hj).fine.Ω i = if i ≤ j + 2 then univ else ∅ := by
  match i with
  | 0 => exact (ite_eq_left (Nat.zero_le _)).symm
  | 1 => exact (ite_eq_left (by omega)).symm
  | i + 2 =>
    rw [Lattices.SeqDom.IsLocalShift.fine_Ω_succ _ i.succ_pos, levelSeqDom_Ω]
    simp only [Nat.succ_le_succ_iff]

/-- Run B of the level shift has, at every index, the domain of the level `j + 2` for the step
`n + 2`. -/
theorem levelShift_fine_Ω (i : ℕ) :
    (P.levelShift n m j hj).fine.Ω i =
      (P.levelSeqDom (n + 1) m (j + 1) (Nat.succ_le_succ hj)).Ω i := by
  rw [levelShift_fine_Ω_eq_ite, levelSeqDom_Ω]
  rfl

/-- Run B of the level shift is the sequence of the level `j + 2` of the torus `𝕋_m` of the chain
for the step `n + 2`. For a rewrite at a field prefer the lemmas `levelShift_fine_Ω`, … -/
theorem levelShift_fine :
    (P.levelShift n m j hj).fine = P.levelSeqDom (n + 1) m (j + 1) (Nat.succ_le_succ hj) :=
  (Lattices.SeqDom.mk.injEq ..).mpr
    ⟨rfl, rfl, rfl, rfl, rfl, heq_of_eq (funext (P.levelShift_fine_Ω n m j hj))⟩

/-- **The chain tori of the steps `n + 1` and `n + 2` carry two runs** (Supplement
`def:two-local-sequences`(i) in the torus setting; [WL] `eq:beta-definition`): the sequence of the
level `j + 2` of the torus `𝕋_m` of the chain for the step `n + 2` is the finer run of the sequence
of the level `j + 1` of the same torus of the chain for the step `n + 1`, with the new domain the
whole torus. Both have `m_𝕋 = e + m + 1`, the same torus in the units of the last scale. The shift
is `levelShift`. -/
theorem exists_levelShift :
    ∃ s : (P.levelSeqDom n m j hj).IsLocalShift, s.E = univ ∧
      s.fine = P.levelSeqDom (n + 1) m (j + 1) (Nat.succ_le_succ hj) :=
  ⟨P.levelShift n m j hj, P.levelShift_E n m j hj, P.levelShift_fine n m j hj⟩

end ZeroCouplingSetting

/-- **The thresholds at the shared scales** ([WL] `lem:shared-parameters`, `def:tube-parameters`):
the threshold of the step `j + 1` of the run with the cutoff `K + 1` is that of the step `j` of the
run with the cutoff `K`. -/
theorem ParameterConstants.tubeThreshold_succ_succ {PC : ParameterConstants L}
    (tube : Tube PC.toTubeClass) (K j : ℕ) :
    PC.tubeThreshold tube (K + 1) (j + 1) = PC.tubeThreshold tube K j := by
  simp only [ParameterConstants.tubeThreshold, Nat.add_sub_add_right]

end WilsonLoop

end CoreLean
