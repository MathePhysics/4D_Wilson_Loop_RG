module

public import CoreLean.SA2i

@[expose] public section

/-! # `lem:space-admissible`, SA2j: the size bound for `(e^{ia₀m(A')}U, m(K), m(ψ), m(p''))`

* `K_diag`: a `2`-form vanishes on the diagonal.
* `vx_of`: the size of the second entry on `□̃⁹ ⊂ Z⁻` is less than `7λγ₀` (see SA2i). -/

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

lemma K_diag {n : ℕ} {K : Form2 N n} (hKa : ∀ μ ν x, K ν μ x = -K μ ν x) (μ : Fin 4) (x : Site n) : K μ μ x = 0 := by
  have h := hKa μ μ x
  have h2 : (2 : ℂ) • K μ μ x = 0 := by
    rw [two_smul]
    nth_rewrite 1 [h]
    exact neg_add_cancel _
  rcases smul_eq_zero.1 h2 with h3 | h3
  · norm_num at h3
  · exact h3

open Classical in
/-- **The size of the second entry of `(e^{ia₀m(A')}U, m(K), m(ψ), m(p''))` on `□̃⁹ ⊂ Z⁻` is less than `7λγ₀`.** -/
theorem vx_of (G : GaugeGroup N) (hG : G.LieInput) {S : SeqDom} {n mw : ℕ}
    {hmw : mw ≤ (oldSeq S n).mM} {hC : RetainedBaseCells (oldSeq S n) mw}
    {hM : 12 ≤ (walkSeq S n mw hmw hC).L ^ (walkSeq S n mw hmw hC).mM}
    {hR : 12 * (walkSeq S n mw hmw hC).L ≤ (walkSeq S n mw hmw hC).R}
    {ΩD : Set (Tor (ellT (walkSeq S n mw hmw hC).L (walkSeq S n mw hmw hC).mT))} (hD : GridDirichlet (walkSeq S n mw hmw hC) hM hR ΩD) [Fact (S.IsWide ΩD)]
    {RW : ℕ} (hnk : n < S.k) (hsz : (20 + 2 * RW) * S.L * S.L ^ mw ≤ S.L ^ S.mM)
    {Z : Set (Tor (ellT S.L S.mT))} (hZ : IsCubeUnion S (gridSide S (S.L ^ S.mM) (n + 1)) Z)
    {U : SupportedConfig S (fineSet S Z) N} (hU : ∀ b, U b ∈ G.carrier) (A' : XBonds S Z → Mat)
    {α₁ γ₀ β βd : ℝ} (hα₁ : 0 < α₁) (hγ₀ : 0 < γ₀) (hβ0 : 0 ≤ β) (hββ : β ≤ βd) (hβd1 : βd < 1)
    (hsup : sp S.L S.k (n + 1) * sup1On S Z (formValue S Z A') ≤ α₁)
    {J : Form1 N (SequenceAverages.N0 S)} {K : Form2 N (SequenceAverages.N0 S)} {ψ : Form0 N (SequenceAverages.N0 S)}
    {p : Form1 N (SequenceAverages.N0 S)}
    (hdiv : DivergenceFormsOn S hG βd Z (supportedConfigValue S (fineSet S Z) U) (n + 1) γ₀ J K ψ p)
    (hKa : ∀ μ ν x, K ν μ x = -K μ ν x)
    (m : Mat → Mat) {lam : ℝ} (hlam : 1 ≤ lam) (hm0 : m 0 = 0) (hmn : ∀ X, ‖m X‖ ≤ lam * ‖X‖)
    (hms : ∀ X Y, m X - m Y = m (X - Y))
    (hmAd : ∀ W : GLN, (W : Mat) ∈ Matrix.unitaryGroup (Fin N) ℂ → ∀ X, Ad W (m X) = m (Ad W X))
    (hsmall : lam * (α₁ / S.L) ≤ 1 / 96)
    (Φ : Quad (walkSeq S n mw hmw hC) N)
    (hΦU : Φ.U = moveC (supportedConfigValue S (fineSet S Z) U) (aC S • fun μ x => m (formValue S Z A' μ x)))
    (hΦK : ∀ μ ν x, Φ.K μ ν x = m (K μ ν x)) (hΦψ : ∀ x, Φ.ψ x = m (ψ x))
    (hΦp : ∀ μ x, IsInteriorBond S (fineSet S Z) μ x → Φ.p μ x =
      m (p μ x + (Ds2 (aC S) (supportedConfigValue S (fineSet S Z) U) K μ x -
        Ds2 (aC S) (moveC (supportedConfigValue S (fineSet S Z) U) (aC S • formValue S Z A')) K μ x) +
      (D0 (aC S) (supportedConfigValue S (fineSet S Z) U) ψ μ x -
        D0 (aC S) (moveC (supportedConfigValue S (fineSet S Z) U) (aC S • formValue S Z A')) ψ μ x)))
    {qc : Cube (walkSeq S n mw hmw hC) hM hR} (hqc : (toDomainsDirichlet _ hM hR hD).InD qc)
    (hsub : ∀ x ∈ enl qc 9, S.ef x ∈ Z ∧ ∀ y, y ∉ Z → SequenceAverages.a0 S ≤ dist (S.ef x) y) :
    vxSize qc β Φ < 7 * lam * γ₀ := by
  set Ur := supportedConfigValue S (fineSet S Z) U with hUr
  set s := sp S.L S.k (n + 1) with hs
  have heta := eta_pos (k := S.k) S.Lpos
  have hL1 : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have hL0 : (0 : ℝ) < S.L := by linarith
  have hs0 : 0 < s := by rw [hs]; simp only [sp]; positivity
  have hlam0 : 0 < lam := by linarith
  have hUr' : ∀ μ x, Ur μ x ∈ G.carrier := supportedValue_mem G hU
  have hunit : ∀ γ : List (Bond (SequenceAverages.N0 S)), ((Ur.hol γ : GLN) : Mat) ∈ Matrix.unitaryGroup (Fin N) ℂ :=
    fun γ => G.unitary _ (hol_mem_G G fun t _ => val_mem_G G hUr' t)
  have ha : 0 ≤ α₁ / S.L := by positivity
  have hsmall' : α₁ / S.L ≤ 1 / 96 := le_trans (le_mul_of_one_le_left ha hlam) hsmall
  -- the exponents of the bonds
  set ε := lam * (SequenceAverages.a0 S * (α₁ / s)) with hε
  have hε0 : 0 ≤ ε := by have := a0_pos S; positivity
  have hLε : (S.L : ℝ) ^ n * ε = lam * (α₁ / S.L) := by
    have e := Ln_a0_sp S n
    rw [← hs] at e
    calc (S.L : ℝ) ^ n * ε = lam * α₁ * ((S.L : ℝ) ^ n * (SequenceAverages.a0 S / s)) := by rw [hε]; ring
      _ = lam * (α₁ / S.L) := by rw [e]; ring
  have hεle : ε ≤ 1 / 32 := by
    have hLn : (1 : ℝ) ≤ (S.L : ℝ) ^ n := one_le_pow₀ hL1
    have : ε ≤ (S.L : ℝ) ^ n * ε := le_mul_of_one_le_left hε0 hLn
    linarith
  have hLε6 : 6 * ((S.L : ℝ) ^ n * ε) ≤ 1 / 2 := by rw [hLε]; linarith
  have hB : ∀ μ x, x ∈ fineSet S Z → x + unit _ μ ∈ fineSet S Z →
      ‖(aC S • fun μ x => m (formValue S Z A' μ x)) μ x‖ ≤ ε := by
    intro μ x hx hx'
    have h := formValue_le hsup hx hx'
    rw [← hs] at h
    have hF : ‖formValue S Z A' μ x‖ ≤ α₁ / s := by rw [le_div_iff₀ hs0, mul_comm]; exact h
    rw [Pi.smul_apply, Pi.smul_apply, norm_smul, norm_aC, hε]
    calc SequenceAverages.a0 S * ‖m (formValue S Z A' μ x)‖ ≤ SequenceAverages.a0 S * (lam * (α₁ / s)) := by
          gcongr
          exact (hmn _).trans (by gcongr)
      _ = lam * (SequenceAverages.a0 S * (α₁ / s)) := by ring
  -- the bounds of `m(K)`, `m(ψ)`, `m(p'')`
  have hK' : ∀ μ ν x, PlaqIn (fineSet S Z) μ ν x → s ^ 2 * ‖Φ.K μ ν x‖ ≤ lam * γ₀ := by
    intro μ ν x hx
    rw [show Φ.K μ ν x = m (K μ ν x) from hΦK μ ν x]
    by_cases hμν : μ = ν
    · subst hμν; rw [K_diag hKa, hm0, norm_zero, mul_zero]; positivity
    · calc s ^ 2 * ‖m (K μ ν x)‖ ≤ s ^ 2 * (lam * ‖K μ ν x‖) := by gcongr; exact hmn _
        _ = lam * (s ^ 2 * ‖K μ ν x‖) := by ring
        _ ≤ lam * γ₀ := by gcongr; exact div_K_le hdiv hμν hx
  have hKd : ∀ μ x, Φ.K μ μ x = 0 := fun μ x => by
    rw [show Φ.K μ μ x = m (K μ μ x) from hΦK μ μ x, show K μ μ x = 0 from K_diag hKa μ x, hm0]
  have hKh : ∀ μ ν, μ ≠ ν → ∀ x x' (γ : List (Bond (SequenceAverages.N0 S))),
      pairBox S (squareOffsets μ ν) (squareOffsets_nonempty _ _) x x' ⊆ Z → x ≠ x' →
      Blocks.d1 x x' ≤ S.L ^ (n + 1) → IsShortest x x' γ →
      s ^ 2 * (((Blocks.d1 x x' : ℝ) / (S.L : ℝ) ^ (n + 1)) ^ (-βd) *
        ‖Ad (Ur.hol γ) (Φ.K μ ν x') - Φ.K μ ν x‖) ≤ lam * γ₀ := by
    intro μ ν hμν x x' γ hb hne hd hγ
    rw [show Φ.K μ ν x' = m (K μ ν x') from hΦK μ ν x', show Φ.K μ ν x = m (K μ ν x) from hΦK μ ν x,
      hmAd _ (hunit γ), hms]
    have hw : 0 ≤ ((Blocks.d1 x x' : ℝ) / (S.L : ℝ) ^ (n + 1)) ^ (-βd) := Real.rpow_nonneg (by positivity) _
    calc s ^ 2 * (((Blocks.d1 x x' : ℝ) / (S.L : ℝ) ^ (n + 1)) ^ (-βd) *
          ‖m (Ad (Ur.hol γ) (K μ ν x') - K μ ν x)‖) ≤ s ^ 2 * (((Blocks.d1 x x' : ℝ) / (S.L : ℝ) ^ (n + 1)) ^ (-βd) *
          (lam * ‖Ad (Ur.hol γ) (K μ ν x') - K μ ν x‖)) := by gcongr; exact hmn _
      _ = lam * (s ^ 2 * (((Blocks.d1 x x' : ℝ) / (S.L : ℝ) ^ (n + 1)) ^ (-βd) *
          ‖Ad (Ur.hol γ) (K μ ν x') - K μ ν x‖)) := by ring
      _ ≤ lam * γ₀ := by gcongr; exact div_K_holder_le hdiv hμν hb hne hd hγ
  have hψ' : ∀ x, x ∈ fineSet S Z → s ^ 2 * ‖Φ.ψ x‖ ≤ lam * γ₀ := by
    intro x hx
    rw [show Φ.ψ x = m (ψ x) from hΦψ x]
    calc s ^ 2 * ‖m (ψ x)‖ ≤ s ^ 2 * (lam * ‖ψ x‖) := by gcongr; exact hmn _
      _ = lam * (s ^ 2 * ‖ψ x‖) := by ring
      _ ≤ lam * γ₀ := by gcongr; exact div_ψ_le hdiv hx
  have hψh : ∀ x x' (γ : List (Bond (SequenceAverages.N0 S))),
      pairBox S siteOffsets siteOffsets_nonempty x x' ⊆ Z → x ≠ x' →
      Blocks.d1 x x' ≤ S.L ^ (n + 1) → IsShortest x x' γ →
      s ^ 2 * (((Blocks.d1 x x' : ℝ) / (S.L : ℝ) ^ (n + 1)) ^ (-βd) *
        ‖Ad (Ur.hol γ) (Φ.ψ x') - Φ.ψ x‖) ≤ lam * γ₀ := by
    intro x x' γ hb hne hd hγ
    rw [show Φ.ψ x' = m (ψ x') from hΦψ x', show Φ.ψ x = m (ψ x) from hΦψ x, hmAd _ (hunit γ), hms]
    have hw : 0 ≤ ((Blocks.d1 x x' : ℝ) / (S.L : ℝ) ^ (n + 1)) ^ (-βd) := Real.rpow_nonneg (by positivity) _
    calc s ^ 2 * (((Blocks.d1 x x' : ℝ) / (S.L : ℝ) ^ (n + 1)) ^ (-βd) *
          ‖m (Ad (Ur.hol γ) (ψ x') - ψ x)‖) ≤ s ^ 2 * (((Blocks.d1 x x' : ℝ) / (S.L : ℝ) ^ (n + 1)) ^ (-βd) *
          (lam * ‖Ad (Ur.hol γ) (ψ x') - ψ x‖)) := by gcongr; exact hmn _
      _ = lam * (s ^ 2 * (((Blocks.d1 x x' : ℝ) / (S.L : ℝ) ^ (n + 1)) ^ (-βd) *
          ‖Ad (Ur.hol γ) (ψ x') - ψ x‖)) := by ring
      _ ≤ lam * γ₀ := by gcongr; exact div_ψ_holder_le hdiv hb hne hd hγ
  have hj : (qc.1 : ℕ) ≤ n := scale_le_of_InD hD hqc
  have hp' : ∀ μ x, x ∈ enl qc 9 → x + unit _ μ ∈ enl qc 9 →
      sp S.L S.k (qc.1 : ℕ) ^ 3 * ‖Φ.p μ x‖ ≤ lam * (γ₀ + 30 * (α₁ / S.L) * γ₀) := by
    intro μ x hx hx'
    have hint := interior_of_Zm (by omega) hZ μ (hsub x hx) (hsub _ hx')
    rw [show Φ.p μ x = _ from hΦp μ x hint]
    have h := p''_scaled_le G hG (by omega) hZ hU A' hα₁ hγ₀ hsmall' hsup hdiv hj (hsub x hx) (hsub _ hx')
    calc sp S.L S.k (qc.1 : ℕ) ^ 3 * ‖m _‖ ≤ sp S.L S.k (qc.1 : ℕ) ^ 3 * (lam * ‖_‖) := by
          gcongr
          · simp only [sp]; positivity
          · exact hmn _
      _ = lam * (sp S.L S.k (qc.1 : ℕ) ^ 3 * ‖_‖) := by ring
      _ ≤ lam * (γ₀ + 30 * (α₁ / S.L) * γ₀) := by gcongr
  have hv := vxSize_le G hD hnk hsz hZ hqc hsub Ur hUr' _ hε0 hεle hLε6 hB Φ hΦU hβ0 hββ hβd1.le
    (by positivity) (by positivity) hK' hKd hKh hψ' hψh hp'
  rw [hLε] at hv
  have hlg : 0 < lam * γ₀ := by positivity
  have h1 : 24 * (lam * (α₁ / S.L)) * (lam * γ₀) ≤ 24 * (1 / 96) * (lam * γ₀) := by gcongr
  have h2 : lam * (30 * (α₁ / S.L) * γ₀) ≤ lam * (30 * (1 / 96) * γ₀) := by gcongr
  nlinarith

end WalkFamilies
end CoreLean

end
