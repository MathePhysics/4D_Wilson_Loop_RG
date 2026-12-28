module

public import CoreLean.SA2g
public import CoreLean.SA2h

@[expose] public section

/-! # `lem:space-admissible`, SA2i: the size of the second entry of `q_1` and of `q_t`

For a map `m` of the matrices with `m(0) = 0`, `‖m(X)‖ ≤ λ‖X‖`, `m(X) - m(Y) = m(X - Y)` and `Ad_W m = m Ad_W` for `W`
unitary (the identity with `λ = 1`, and `X ↦ X_R + itX_I` with `λ = 1 + |t|`), the quadruple
`(e^{ia₀m(A')}U, m(K), m(ψ), m(p''))` has the size at most `λ(5 + 54/96)γ₀ < 7λγ₀` on every `□̃⁹ ⊂ Z⁻` if
`λα₁/L ≤ 1/96` (the step "The second entry" and the step "The quadruples `q_t`" of the proof).
* `p''_scaled_le`, `vx_of`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkLocal SFBounds BlockFormDirichlet WalkBridge PartitionUnity
  SequenceOperators CompressedInverse RetainedUnit ConcretePairing MultiscaleAverages RetainedGauge PairConcrete
  RetainedSmallField LatticePaths RetainedVariational Transports AverageHolo Set

variable {N : ℕ} [NeZero N]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

lemma supportedValue_mem (G : GaugeGroup N) {S : SeqDom} {W : Set (Site (SequenceAverages.N0 S))}
    {U : SupportedConfig S W N} (hU : ∀ b, U b ∈ G.carrier) (μ : Fin 4) (x : Site (SequenceAverages.N0 S)) :
    supportedConfigValue S W U μ x ∈ G.carrier := by
  unfold supportedConfigValue
  split_ifs
  · exact hU _
  · exact G.carrier.one_mem

lemma norm_aC (S : SeqDom) : ‖aC S‖ = SequenceAverages.a0 S := by
  simp only [aC, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (a0_pos S)]

/-- `a₀/a_{n+1} = L^{-(n+1)}` and `L^n a₀/a_{n+1} = 1/L`. -/
lemma Ln_a0_sp (S : SeqDom) (n : ℕ) :
    (S.L : ℝ) ^ n * (SequenceAverages.a0 S / sp S.L S.k (n + 1)) = 1 / S.L := by
  have hL : (0 : ℝ) < S.L := by exact_mod_cast S.Lpos
  have heta := eta_pos (k := S.k) S.Lpos
  simp only [sp, SequenceAverages.a0, pow_succ]
  field_simp

/-- **The remainder `p''` at a bond of `Z⁻`, in the unit `a_j`, `j ≤ n`.** -/
theorem p''_scaled_le (G : GaugeGroup N) (hG : G.LieInput) {S : SeqDom} {n : ℕ} (hn : n + 1 ≤ S.k)
    {Z : Set (Tor (ellT S.L S.mT))} (hZ : IsCubeUnion S (gridSide S (S.L ^ S.mM) (n + 1)) Z)
    {U : SupportedConfig S (fineSet S Z) N} (hU : ∀ b, U b ∈ G.carrier) (A' : XBonds S Z → Mat)
    {α₁ γ₀ βd : ℝ} (hα₁ : 0 < α₁) (hγ₀ : 0 < γ₀) (hsmall : α₁ / S.L ≤ 1 / 96)
    (hsup : sp S.L S.k (n + 1) * sup1On S Z (formValue S Z A') ≤ α₁)
    {J : Form1 N (SequenceAverages.N0 S)} {K : Form2 N (SequenceAverages.N0 S)} {ψ : Form0 N (SequenceAverages.N0 S)}
    {p : Form1 N (SequenceAverages.N0 S)}
    (hdiv : DivergenceFormsOn S hG βd Z (supportedConfigValue S (fineSet S Z) U) (n + 1) γ₀ J K ψ p)
    {j : ℕ} (hj : j ≤ n) {μ : Fin 4} {x : Site (SequenceAverages.N0 S)}
    (hx : S.ef x ∈ Z ∧ ∀ y, y ∉ Z → SequenceAverages.a0 S ≤ dist (S.ef x) y)
    (hx' : S.ef (x + unit _ μ) ∈ Z ∧ ∀ y, y ∉ Z → SequenceAverages.a0 S ≤ dist (S.ef (x + unit _ μ)) y) :
    sp S.L S.k j ^ 3 * ‖p μ x + (Ds2 (aC S) (supportedConfigValue S (fineSet S Z) U) K μ x -
        Ds2 (aC S) (moveC (supportedConfigValue S (fineSet S Z) U) (aC S • formValue S Z A')) K μ x) +
      (D0 (aC S) (supportedConfigValue S (fineSet S Z) U) ψ μ x -
        D0 (aC S) (moveC (supportedConfigValue S (fineSet S Z) U) (aC S • formValue S Z A')) ψ μ x)‖ ≤
      γ₀ + 30 * (α₁ / S.L) * γ₀ := by
  set Ur := supportedConfigValue S (fineSet S Z) U with hUr
  set s := sp S.L S.k (n + 1) with hs
  have heta := eta_pos (k := S.k) S.Lpos
  have hL1 : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have hL0 : (0 : ℝ) < S.L := by linarith
  have hs0 : 0 < s := by rw [hs]; simp only [sp]; positivity
  have hUr' : ∀ μ x, Ur μ x ∈ G.carrier := supportedValue_mem G hU
  have hint := interior_of_Zm hn hZ μ hx hx'
  have ha0 : SequenceAverages.a0 S / s ≤ 1 / S.L := by
    have e := Ln_a0_sp S n
    rw [← hs] at e
    have hLn : (1 : ℝ) ≤ (S.L : ℝ) ^ n := one_le_pow₀ hL1
    have h0 : 0 ≤ SequenceAverages.a0 S / s := by have := a0_pos S; positivity
    calc SequenceAverages.a0 S / s ≤ (S.L : ℝ) ^ n * (SequenceAverages.a0 S / s) := le_mul_of_one_le_left h0 hLn
      _ = 1 / S.L := e
  set ε0 := SequenceAverages.a0 S * (α₁ / s) with hε0
  have hε0' : ε0 = α₁ * (SequenceAverages.a0 S / s) := by rw [hε0]; ring
  have hε0le : ε0 ≤ α₁ / S.L := by
    rw [hε0']; calc α₁ * (SequenceAverages.a0 S / s) ≤ α₁ * (1 / S.L) := by gcongr
      _ = α₁ / S.L := by ring
  have hB : ∀ ν y, y ∈ fineSet S Z → y + unit _ ν ∈ fineSet S Z → ‖(aC S • formValue S Z A') ν y‖ ≤ ε0 := by
    intro ν y hy hy'
    have h := formValue_le hsup hy hy'
    rw [Pi.smul_apply, Pi.smul_apply, norm_smul, norm_aC, hε0]
    refine mul_le_mul_of_nonneg_left ?_ (a0_pos S).le
    rw [le_div_iff₀ hs0, mul_comm]; exact h
  have hcK : 0 ≤ γ₀ / s ^ 2 := by positivity
  have hK : ∀ ν, ν ≠ μ → ‖K ν μ (x - unit _ ν)‖ ≤ γ₀ / s ^ 2 := by
    intro ν hν
    have hpl := (hint.2 ν hν).2
    have hpl' : PlaqIn (fineSet S Z) ν μ (x - unit _ ν) :=
      ⟨hpl.1, hpl.2.2.1, hpl.2.1, by rw [add_right_comm]; exact hpl.2.2.2⟩
    have h := div_K_le hdiv hν hpl'
    rw [le_div_iff₀ (by positivity), mul_comm]; exact h
  have hψ : ‖ψ (x + unit _ μ)‖ ≤ γ₀ / s ^ 2 := by
    have h := div_ψ_le hdiv hx'.1
    rw [le_div_iff₀ (by positivity), mul_comm]; exact h
  have hpp := norm_p''_le G hUr' (aC S • formValue S Z A') (hε0le.trans (by linarith)) hB K ψ p hint hcK hK hψ (aC S)
  rw [norm_aC] at hpp
  have hp := div_p_le hdiv hint
  rw [← hs] at hp
  -- the units
  have hsj0 : 0 < sp S.L S.k j := by simp only [sp]; positivity
  have hsj : sp S.L S.k j ≤ s / S.L := by
    rw [hs]; simp only [sp]
    rw [pow_succ, le_div_iff₀ hL0]
    calc (S.L : ℝ) ^ j * eta S.L S.k * S.L ≤ (S.L : ℝ) ^ n * eta S.L S.k * S.L := by
          gcongr
      _ = (S.L : ℝ) ^ n * S.L * eta S.L S.k := by ring
  set r := sp S.L S.k j / s with hr
  have hr0 : 0 < r := div_pos hsj0 hs0
  have hr1 : r ≤ 1 / S.L := by rw [hr, div_le_iff₀ hs0]; calc sp S.L S.k j ≤ s / S.L := hsj
    _ = 1 / S.L * s := by ring
  have hr1' : r ≤ 1 := hr1.trans (by rw [div_le_one hL0]; exact hL1)
  have esj : sp S.L S.k j = r * s := by rw [hr]; field_simp
  have e1 : (SequenceAverages.a0 S)⁻¹ * (6 * ε0 * (γ₀ / s ^ 2)) = 6 * (α₁ / s) * (γ₀ / s ^ 2) := by
    rw [hε0]; field_simp [(a0_pos S).ne']
  rw [e1] at hpp
  have hpn := norm_nonneg (p μ x)
  calc sp S.L S.k j ^ 3 * ‖_‖ ≤ sp S.L S.k j ^ 3 * (‖p μ x‖ + 4 * (6 * (α₁ / s) * (γ₀ / s ^ 2)) +
        6 * (α₁ / s) * (γ₀ / s ^ 2)) := by gcongr
    _ = r ^ 3 * (s ^ 3 * ‖p μ x‖) + 30 * α₁ * γ₀ * r ^ 3 := by
        rw [esj]; field_simp; ring
    _ ≤ 1 * γ₀ + 30 * α₁ * γ₀ * r := by
        gcongr
        · exact pow_le_one₀ hr0.le hr1'
        · calc r ^ 3 = r * (r * r) := by ring
            _ ≤ r * (1 * 1) := by gcongr
            _ = r := by ring
    _ ≤ γ₀ + 30 * (α₁ / S.L) * γ₀ := by
        have : 30 * α₁ * γ₀ * r ≤ 30 * α₁ * γ₀ * (1 / S.L) := by gcongr
        have e : 30 * α₁ * γ₀ * (1 / S.L) = 30 * (α₁ / S.L) * γ₀ := by ring
        linarith

end WalkFamilies
end CoreLean

end
