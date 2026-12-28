module

public import CoreLean.SA2j
public import CoreLean.SA2k

@[expose] public section

/-! # `lem:space-admissible` (core l. 11125): the proof

`space_admissible_T : SpaceAdmissibleStatementT G hG`. The quadruple `(𝐔, K, ψ, p'')` is `q_1` with the identity in
place of `X ↦ X_R + itX_I`; both are admissible on `Z⁻` by `admissible_of_parts`, the smallness from
`qSmall_of_space` and `qSmall_mix`, the size of the second entry from `vx_of` (`< 7γ₀ < γ`, resp.
`< 7(1 + |t|)γ₀ < γ`). The numbers: `α₁/L < c'_Γ/2 ≤ 1/96` from `eq:space-admissible` and `c'_Γ ≤ c_cube ≤ 1/48`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkLocal SFBounds BlockFormDirichlet WalkBridge PartitionUnity
  SequenceOperators CompressedInverse RetainedUnit ConcretePairing MultiscaleAverages RetainedGauge PairConcrete
  RetainedSmallField LatticePaths RetainedVariational Transports AverageHolo Set

variable {N : ℕ} [NeZero N]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

open Classical in
/-- **`lem:space-admissible`** on the torus. -/
theorem space_admissible_T (G : GaugeGroup N) (hG : G.LieInput) : SpaceAdmissibleStatementT G hG := by
  intro S n _ hnk _ mw RW hmw hsz hC hM hR ΩD hD _ ccube cE cGam cGam' γ β βd RX hc0 hc1 hc2 hc3 hc48 _ hβ hββ hβd1
    𝔔 𝔔X Z _ hZ α₀ α₁ γ₀ Br hα₀ hα₁ hγ₀ hBr hc h7 q U A' K ψ p j Ur hrep hU hbox hA' hsup hgrad hdiv hKa
    Ub a p'' Zm Φ
  have hL0 : (0 : ℝ) < S.L := by exact_mod_cast S.Lpos
  have hM0 : 0 < 4 * (S.L : ℝ) ^ S.mM * Br * α₀ := by positivity
  have hc' : cGam' ≤ 1 / 48 := hc1.trans (hc2.trans (hc3.trans hc48))
  have hZm : ∀ qc : Cube (walkSeq S n mw hmw hC) hM hR, enl qc 9 ⊆ Zm →
      ∀ x ∈ enl qc 9, S.ef x ∈ Z ∧ ∀ y, y ∉ Z → SequenceAverages.a0 S ≤ dist (S.ef x) y :=
    fun qc h x hx => h hx
  have hUb : Ub = moveC Ur (aC S • formValue S Z A') := pairConfig_eq_moveC q U A' hrep
  have hp'' : ∀ (m : Mat → Mat) μ x, IsInteriorBond S (fineSet S Z) μ x → m (p'' μ x) =
      m (p μ x + (Ds2 (aC S) Ur K μ x - Ds2 (aC S) (moveC Ur (aC S • formValue S Z A')) K μ x) +
        (D0 (aC S) Ur ψ μ x - D0 (aC S) (moveC Ur (aC S • formValue S Z A')) ψ μ x)) := by
    intro m μ x h
    show m (if IsInteriorBond S (fineSet S Z) μ x then
      p μ x + (Ds2 a Ur K μ x - Ds2 a Ub K μ x) + (D0 a Ur ψ μ x - D0 a Ub ψ μ x) else 0) = _
    rw [if_pos h, hUb]
  refine ⟨(admissible_of_parts G hD RW n RX hc1 hc2 hc3 Zm Φ ?_ ?_).1,
    (admissible_of_parts G hD RW n RX hc1 hc2 hc3 Zm Φ ?_ ?_).2, fun t hct h7t => ?_⟩
  -- `(𝐔, K, ψ, p'')`, the smallness
  · intro qc r hqc hr hY
    exact qSmall_of_space G hG hD hnk hsz hZ hBr hα₀ hα₁ hc q U A' hrep hA' hsup hgrad hbox hqc hr
      (fun x hx => (hY hx).1) Φ rfl
  -- `(𝐔, K, ψ, p'')`, the second entry
  · intro qc hqc hY
    have hs : 1 * (α₁ / S.L) ≤ 1 / 96 := by
      rw [one_mul, div_le_iff₀ hL0]; nlinarith
    have hv := vx_of G hG hD hnk hsz hZ hU A' hα₁ hγ₀ hβ.le hββ hβd1 hsup hdiv hKa id le_rfl rfl
      (fun X => by simp) (fun _ _ => rfl) (fun _ _ _ => rfl) hs Φ hUb (fun _ _ _ => rfl) (fun _ => rfl)
      (fun μ x h => hp'' id μ x h) hqc (hZm qc hY)
    linarith
  · intro qc r hqc hr hY
    exact qSmall_of_space G hG hD hnk hsz hZ hBr hα₀ hα₁ hc q U A' hrep hA' hsup hgrad hbox hqc hr
      (fun x hx => (hY hx).1) Φ rfl
  · intro qc hqc hY
    have hs : 1 * (α₁ / S.L) ≤ 1 / 96 := by
      rw [one_mul, div_le_iff₀ hL0]; nlinarith
    have hv := vx_of G hG hD hnk hsz hZ hU A' hα₁ hγ₀ hβ.le hββ hβd1 hsup hdiv hKa id le_rfl rfl
      (fun X => by simp) (fun _ _ => rfl) (fun _ _ _ => rfl) hs Φ hUb (fun _ _ _ => rfl) (fun _ => rfl)
      (fun μ x h => hp'' id μ x h) hqc (hZm qc hY)
    linarith
  -- `q_t`
  · have ht0 : (1 : ℝ) ≤ 1 + ‖t‖ := by linarith [norm_nonneg t]
    have hs : (1 + ‖t‖) * (α₁ / S.L) ≤ 1 / 96 := by
      rw [← mul_div_assoc, div_le_iff₀ hL0]; nlinarith
    refine (admissible_of_parts G hD RW n RX hc1 hc2 hc3 Zm
      (Quad.mix (S := walkSeq S n mw hmw hC) Ur (formValue S Z A') K ψ p'' t) ?_ ?_).1
    · intro qc r hqc hr hY
      exact qSmall_mix G hG hD hnk hsz hZ hBr hα₀ hα₁ t hct U hU A' hA' hsup hgrad hbox hqc hr
        (fun x hx => (hY hx).1) _ rfl
    · intro qc hqc hY
      have hv := vx_of G hG hD hnk hsz hZ hU A' hα₁ hγ₀ hβ.le hββ hβd1 hsup hdiv hKa (mixMat t) ht0
        (mixMat_zero t) (mixMat_norm_le t) (fun X Y => mixMat_sub t X Y) (fun W hW X => Ad_mixMat hW t X) hs
        (Quad.mix (S := walkSeq S n mw hmw hC) Ur (formValue S Z A') K ψ p'' t) rfl
        (fun _ _ _ => rfl) (fun _ => rfl) (fun μ x h => hp'' (mixMat t) μ x h) hqc (hZm qc hY)
      linarith

end WalkFamilies
end CoreLean

end
