module

public import CoreLean.UnitInverseIV8
public import CoreLean.UnitInverseSums
public import CoreLean.DataKindBlockNorm

@[expose] public section

/-! # `lem:unit-inverse-walks`(iv): the norm of `Γ_S`

BALABAN_CORE.tex, l. 10768 (the test of Schur). An operator `A = 1_TA1_T` on the data whose entries are at most
`k(c, c')‖Z‖` has the norm (the supremum over the bonds of the norms of the values) at most the largest row sum
`sup_{c ∈ T}Σ_{c' ∈ T}k(c, c')` (`schur_sup`). For `Γ_S`, expanded by a family with `(C_U, 0, δ_U)`, the entries are at
most `N_𝒟C_Ue^{-δ_Ud(c₋, c'₋)}` (`expansion_entry_le`), which gives `‖Γ_S‖ ≤ N_𝒟C_U·Crow` for the row sums `Crow` of
`e^{-δ_Ud}` over `S` (`gammaS_norm_le`). -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkLocal WalkBridge PartitionUnity BlockFormDirichlet SFBounds
open scoped Classical

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}
variable {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}
variable {ΩD : Set (Tor (ellT S.L S.mT))} {hD : GridDirichlet S hM hR ΩD} {RW : ℕ}

/-- **The test of Schur in the supremum norm**: `‖A‖ ≤ sup_{c ∈ T}Σ_{c' ∈ T}k(c, c')` for `A = 1_TA1_T` with
`‖A[c, c']Z‖ ≤ k(c, c')‖Z‖`, `k ≥ 0`. -/
theorem schur_sup (T : Set (LBond S))
    (A : (LBond S → Matrix (Fin N) (Fin N) ℂ) →L[ℂ] (LBond S → Matrix (Fin N) (Fin N) ℂ))
    (hAl : (restrBonds T).comp A = A) (hAr : A.comp (restrBonds T) = A) {k : LBond S → LBond S → ℝ}
    (hk0 : ∀ c c', 0 ≤ k c c') (hk : ∀ c c' Z, ‖entry A c c' Z‖ ≤ k c c' * ‖Z‖) {M : ℝ} (hM : 0 ≤ M)
    (hrow : ∀ c ∈ T, ∑ c' ∈ Finset.univ.filter (· ∈ T), k c c' ≤ M) : ‖A‖ ≤ M := by
  refine ContinuousLinearMap.opNorm_le_bound A hM fun f => ?_
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg hM (norm_nonneg f))).2 fun c => ?_
  by_cases hc : c ∈ T
  · have e : A f c = ∑ c' ∈ Finset.univ.filter (· ∈ T), entry A c c' (f c') := by
      have e1 : A f c = A (restrBonds T f) c := by rw [← ContinuousLinearMap.comp_apply A, hAr]
      rw [e1, apply_eq_sum_entry, Finset.sum_filter]
      refine Finset.sum_congr rfl fun c' _ => ?_
      rw [restr_apply]
      split_ifs
      · rfl
      · unfold entry
        rw [Pi.single_zero, map_zero, Pi.zero_apply]
    rw [e]
    calc ‖∑ c' ∈ Finset.univ.filter (· ∈ T), entry A c c' (f c')‖
        ≤ ∑ c' ∈ Finset.univ.filter (· ∈ T), ‖entry A c c' (f c')‖ := norm_sum_le _ _
      _ ≤ ∑ c' ∈ Finset.univ.filter (· ∈ T), k c c' * ‖f‖ :=
          Finset.sum_le_sum fun c' _ => (hk c c' (f c')).trans
            (mul_le_mul_of_nonneg_left (norm_le_pi_norm f c') (hk0 c c'))
      _ = (∑ c' ∈ Finset.univ.filter (· ∈ T), k c c') * ‖f‖ := by rw [Finset.sum_mul]
      _ ≤ M * ‖f‖ := mul_le_mul_of_nonneg_right (hrow c hc) (norm_nonneg f)
  · rw [← hAl, ContinuousLinearMap.comp_apply, restr_apply, if_neg hc, norm_zero]
    exact mul_nonneg hM (norm_nonneg f)

/-- **The norm of `Γ_S`** at a pair admissible on the torus where a family with `(C_U, 0, δ_U)` expands it and
`Γ_S = 1_SΓ_S1_S`: `‖Γ_S‖ ≤ N_𝒟C_U·Crow` for the row sums `Crow` of `e^{-δ_Ud(c₋, c'₋)}` over `S`. -/
theorem gammaS_norm_le (hsep : 27 * ((20 + 2 * RW) * S.L) ≤ S.R)
    {𝔔 : DomFamily (S := S) (hM := hM) (hR := hR) (N := N)} {CU δU : ℝ} (hCU : 0 ≤ CU) (hδU : 0 ≤ δU)
    {I : Type} {ω : I → RWalk hD RW} {b : I → ℝ}
    {K : I → Quad S N → (LBond S → Matrix (Fin N) (Fin N) ℂ) →L[ℂ] (LBond S → Matrix (Fin N) (Fin N) ℂ)}
    (hK : IsWalkFamily G (dataKind S) (dataKind S) 𝔔 CU 0 δU ω b K) (Φ : Quad S N)
    (hΦ : Admissible hD RW 𝔔 Set.univ Φ)
    (Γs : (LBond S → Matrix (Fin N) (Fin N) ℂ) →L[ℂ] (LBond S → Matrix (Fin N) (Fin N) ℂ))
    (hexp : IsWalkExpansion K Φ Γs) (Sbs : Set (LBond S))
    (hΓl : (restrBonds Sbs).comp Γs = Γs) (hΓr : Γs.comp (restrBonds Sbs) = Γs) {Crow : ℝ} (hCrow : 0 ≤ Crow)
    (hrow : ∀ c ∈ Sbs, ∑ c' ∈ Finset.univ.filter (· ∈ Sbs), Real.exp (-(δU * S.dF (cm c) (cm c'))) ≤ Crow) :
    ‖Γs‖ ≤ countND RW * CU * Crow := by
  have hND : (0 : ℝ) ≤ countND RW := by unfold countND; positivity
  refine schur_sup Sbs Γs hΓl hΓr (k := fun c c' => countND RW * CU * Real.exp (-(δU * S.dF (cm c) (cm c'))))
    (fun c c' => by positivity) (fun c c' Z => ?_) (by positivity) (fun c hc => ?_)
  · have h := expansion_entry_le hsep hδU hCU hK Φ hΦ Γs hexp c c' Z
    rw [zpow_zero, mul_one] at h
    exact h
  · rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (hrow c hc) (by positivity)

end WalkFamilies
end CoreLean

end
