module

public import CoreLean.UnitInverseIV10
public import CoreLean.GridU17
public import CoreLean.SRAsm
public import CoreLean.WilsonLoop.Core.StepWalks
public import CoreLean.WilsonLoop.Core.StepWalksParam
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Normed.Operator.LogIntegral

/-!
# The inverse square root and the logarithm of `Γ_S` from their eigenvectors

`lem:square-root-walks` and `lem:logarithm-walks` are proved for the real form
`formB μ ν = Σ_c Re tr μ(c)^*ν(c)` on the real subspace `realOn hG (sBondSet S n Sb)` of the data on
`S` with values in `𝔤`.  `StepWalks.lean` states them with the bilinear form `ConcretePairing.wpair 1`
on `lieData ∩ fixedPoints 1_S`.  The two subspaces are the same (`mem_lieData_inter_iff`), and the two
forms agree on them, the elements of `𝔤` being Hermitian (`wpair_one_eq_formB`).

* `isInvSqrtOn_restrS`: an operator with the properties in the conclusion of
  `lem:square-root-walks` is `IsInvSqrtOn`.
* `isLogOn_restrS`: an operator which multiplies each eigenvector of `Γ_S` with the eigenvalue
  `l > 0` by `log(l/γ_r)` is `IsLogOn` for `Γ_S/γ_r`
  (`ContinuousLinearMap.IsSymmPosDefOn.isLogOn_of_forall_apply_eq_smul`).
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator Matrix

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SeqDom SequenceAverages SequenceIndex WalkBridge WalkLocal WalkFamilies RetainedUnit
  MultiscaleAverages ContinuousLinearMap Function

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) {S : SeqDom} {n : ℕ}
  {Sb : Set (Fin 4 × Site (nn (hS S) S.mT S.k n))}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Dat" => LBond (oldSeq S n) → Matrix (Fin N) (Fin N) ℂ

/-- The data on `S` with values in `𝔤`, in the two forms. -/
theorem mem_lieData_inter_iff {μ : Dat} :
    μ ∈ lieData G (oldSeq S n) ∩ fixedPoints (restrS S n Sb) ↔ μ ∈ realOn hG (sBondSet S n Sb) := by
  rw [mem_realOn, ← restrS_eq]
  exact and_comm

omit [NeZero N] in
/-- **The two forms agree on the data with values in `𝔤`**, whose values are Hermitian. -/
theorem wpair_one_eq_formB {T : SeqDom} {μ ν : LBond T → Mat} (hμ : ∀ c, μ c ∈ G.lie)
    (hν : ∀ c, ν c ∈ G.lie) : ConcretePairing.wpair 1 μ ν = ((formB μ ν : ℝ) : ℂ) := by
  rw [ConcretePairing.wpair_apply, formB, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  have h : starRingEnd ℂ (ntr (μ c * ν c)) = ntr (μ c * ν c) := by
    rw [← ntr_conjTranspose, Matrix.conjTranspose_mul, (hμ c).1, (hν c).1]
    unfold ntr
    rw [Matrix.trace_mul_comm]
  rw [Pi.one_apply, one_mul, (hμ c).1]
  exact (Complex.conj_eq_iff_re.1 h).symm

omit [NeZero N] in
/-- `Σ_c Re ntr(μ(c)^*ν(c)) = Re Σ_c ntr(μ(c)ν(c))` for `μ` with values in `𝔤` (`ν` arbitrary). -/
theorem formB_eq_re_wpair {T : SeqDom} {μ : LBond T → Mat} (hμ : μ ∈ lieData G T)
    (ν : LBond T → Mat) : formB μ ν = (ConcretePairing.wpair 1 μ ν).re := by
  have h c : (μ c).conjTranspose = μ c := (hμ c).1
  change _ = (∑ c, (1 : LBond T → ℂ) c * ntr (μ c * ν c)).re
  simp [formB, h]

section RealForm

variable {Γ X : (LBond (oldSeq S n) → Matrix (Fin N) (Fin N) ℂ) →L[ℂ]
  (LBond (oldSeq S n) → Matrix (Fin N) (Fin N) ℂ)}

/-- **A symmetric and positive definite operator, in the form of the main statements.** -/
theorem real_of_isSymmPosDefOn
    (h : IsSymmPosDefOn (restrS S n Sb) (lieData G (oldSeq S n)) (ConcretePairing.wpair 1) Γ) :
    (∀ μ ∈ realOn hG (sBondSet S n Sb), ∀ c, Γ μ c ∈ G.lie) ∧
    (∀ μ ∈ realOn hG (sBondSet S n Sb), ∀ ν ∈ realOn hG (sBondSet S n Sb),
      formB (Γ μ) ν = formB μ (Γ ν)) ∧
    ∀ μ ∈ realOn hG (sBondSet S n Sb), μ ≠ 0 → 0 < formB (Γ μ) μ := by
  have h1 : ∀ μ ∈ realOn hG (sBondSet S n Sb), ∀ c, Γ μ c ∈ G.lie := fun μ hμ ↦
    (h.mapsTo ((mem_lieData_inter_iff hG).2 hμ)).1
  refine ⟨h1, fun μ hμ ν hν ↦ ?_, fun μ hμ hμ0 ↦ ?_⟩
  · have h2 := h.symm μ ((mem_lieData_inter_iff hG).2 hμ) ν ((mem_lieData_inter_iff hG).2 hν)
    rw [wpair_one_eq_formB hμ.2 (h1 ν hν), wpair_one_eq_formB (h1 μ hμ) hν.2] at h2
    exact (Complex.ofReal_inj.1 h2).symm
  · have h2 := h.pos μ ((mem_lieData_inter_iff hG).2 hμ) hμ0
    rw [wpair_one_eq_formB hμ.2 (h1 μ hμ)] at h2
    rw [formB_symm]
    exact h2

/-- **`Γ_S^{-1/2}`** (Core, `lem:square-root-walks`). -/
theorem isInvSqrtOn_restrS (hX : X = (restrS S n Sb).comp (X.comp (restrS S n Sb)))
    (h : ∀ μ ∈ realOn hG (sBondSet S n Sb), X μ ∈ realOn hG (sBondSet S n Sb) ∧ X (X (Γ μ)) = μ ∧
      (∀ ν ∈ realOn hG (sBondSet S n Sb), formB (X μ) ν = formB μ (X ν)) ∧
      (μ ≠ 0 → 0 < formB (X μ) μ)) :
    IsInvSqrtOn (restrS S n Sb) (lieData G (oldSeq S n)) (ConcretePairing.wpair 1) Γ X where
  eq_compress := hX
  isSymmPosDefOn :=
    { mapsTo := fun μ hμ ↦ (mem_lieData_inter_iff hG).2 (h μ ((mem_lieData_inter_iff hG).1 hμ)).1
      symm := fun μ hμ ν hν ↦ by
        rw [mem_lieData_inter_iff hG] at hμ hν
        rw [wpair_one_eq_formB hμ.2 (h ν hν).1.2, wpair_one_eq_formB (h μ hμ).1.2 hν.2,
          (h μ hμ).2.2.1 ν hν]
      pos := fun μ hμ hμ0 ↦ by
        rw [mem_lieData_inter_iff hG] at hμ
        rw [wpair_one_eq_formB hμ.2 (h μ hμ).1.2, formB_symm]
        exact (h μ hμ).2.2.2 hμ0 }
  sq_comp_apply := fun μ hμ ↦ (h μ ((mem_lieData_inter_iff hG).1 hμ)).2.1

/-- **`log(Γ_S/γ_r)`** (Core, `lem:logarithm-walks`): an operator `X = 1_S X 1_S` which multiplies
each eigenvector of `Γ_S` with values in `𝔤` and eigenvalue `l > 0` by `log(l/γ_r)` is the logarithm
of `Γ_S/γ_r` on the data on `S` with values in `𝔤`; the eigenvectors span these data
(`ContinuousLinearMap.IsSymmPosDefOn.isLogOn_of_forall_apply_eq_smul`). -/
theorem isLogOn_restrS {γr : ℝ} (hγr : 0 < γr)
    (hΓ : IsSymmPosDefOn (restrS S n Sb) (lieData G (oldSeq S n)) (ConcretePairing.wpair 1) Γ)
    (hX : X = (restrS S n Sb).comp (X.comp (restrS S n Sb)))
    (h : ∀ v ∈ realOn hG (sBondSet S n Sb), ∀ l : ℝ, 0 < l → Γ v = (l : ℂ) • v →
      X v = ((Real.log (l / γr) : ℝ) : ℂ) • v) :
    IsLogOn (restrS S n Sb) (lieData G (oldSeq S n)) (ConcretePairing.wpair 1)
      ((γr⁻¹ : ℂ) • Γ) X :=
  hΓ.isLogOn_of_forall_apply_eq_smul (isRealFormOn_lieData hG _) hγr hX fun μ hμ ↦
    h μ ((mem_lieData_inter_iff hG).1 hμ)

end RealForm

end CoreLean.WilsonLoop
