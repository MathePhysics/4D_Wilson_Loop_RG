module

public import CoreLean.AA0
public import CoreLean.AA2a
public import CoreLean.AA2f
public import CoreLean.AA3d
public import CoreLean.AA4g
public import CoreLean.AA5b
public import CoreLean.AA6b

@[expose] public section

/-! # `lem:argument-admissible`(ii), AA6c: the statement

See AA6b.
* `argument_admissible_ii_T`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkLocal SFBounds BlockFormDirichlet WalkBridge PartitionUnity
  SequenceOperators CompressedInverse RetainedUnit ConcretePairing MultiscaleAverages RetainedGauge PairConcrete
  RetainedSmallField LatticePaths RetainedVariational AverageHolo

variable {N : ℕ} [NeZero N]
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- **`lem:argument-admissible`(ii)** on the torus (see AA6b). -/
theorem argument_admissible_ii_T (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) : ArgumentAdmissibleIIStatementT G hG := by
  intro R₀ hR₀
  obtain ⟨m₁, hBox⟩ := retained_landau_box R₀ G hG hGc hconn
  have hL3 : 3 ≤ R₀.L := R₀.three_le_L
  have hSize : 2 ≤ 21 * R₀.L * R₀.L ^ m₁ := by
    have := pow_pos R₀.Lpos m₁
    nlinarith
  obtain ⟨cB, BB, hcB, hBB, hCube⟩ := cube_box_gauge hG R₀.L m₁ hL3 R₀.L_odd hSize hBox
  have hL0 : (0 : ℝ) < R₀.L := by exact_mod_cast R₀.Lpos
  refine ⟨cB / (R₀.L : ℝ) ^ 3, BB * (R₀.L : ℝ) ^ 3, m₁, by positivity, by positivity, ?_⟩
  intro S n hSL hnk _ hT10 mw RW hmw hsz h126 hC hM hR ΩD hD _ ccube cE cGam cGam' γ β βd RX hc0 hc1 hc2 hc3 hc48 _
    hβ hββ hβd 𝔔 Ysh hYsh W hWs Yt a U A' K ψ p t n' γ₀ hUG hA'lie hKa hPl hJ hn' hLS Ub aC p'' Mstar Φ hM5 hcG h16
  have hSLr : (S.L : ℝ) = R₀.L := by exact_mod_cast hSL
  have hL1 : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have hL4 : 4 ≤ S.L := by rw [hSL]; omega
  have hc' : cGam' ≤ 1 / 48 := hc1.trans (hc2.trans (hc3.trans hc48))
  have hMstar0 : 0 ≤ Mstar := by positivity
  have hinW : ∀ qc r, (toDomainsDirichlet (walkSeq S n mw hmw hC) hM hR hD).InD qc → r ≤ RW →
      enl qc (r + 9) ⊆ fineSet S Ysh → enl qc (r + 9) ⊆ fineSet S (Ysh ∩ latSupport S W) :=
    fun qc r hqc hr hY x hx => ⟨hY hx, ef_mem_latSupport.2 (hWs.enl_subset hqc hr hx)⟩
  -- the smallness, for the forms `A'` and `A'_R + izA'_I`
  have hsmall : ∀ (A'' : Form1 N (SequenceAverages.N0 S)) (n'' : ℝ), (∀ μ x, A'' μ x ∈ G.lieC) → 0 ≤ n'' →
      FormBoundOn S (fineSet S (Ysh ∩ latSupport S W)) U A'' n'' →
      2 * (S.L : ℝ) ^ 2 * (BB * (R₀.L : ℝ) ^ 3) * Mstar * t + (S.L : ℝ) ^ 2 * n'' < cGam' →
      ∀ Φ' : Quad (walkSeq S n mw hmw hC) N, Φ'.U = moveC U (PairConcrete.aC S • A'') →
      ∀ qc r, (toDomainsDirichlet (walkSeq S n mw hmw hC) hM hR hD).InD qc → r ≤ RW →
        enl qc (r + 9) ⊆ fineSet S Ysh → Φ' ∈ QSmall G cGam' (r + 9) qc := by
    intro A'' n'' hlie hn0 hn hc Φ' hΦ' qc r hqc hr hY
    have hsub9 : enl qc 9 ⊆ fineSet S (Ysh ∩ latSupport S W) := fun x hx => hinW qc r hqc hr hY (by
      refine (show dist _ _ ≤ (((9 : ℕ) : ℝ) + 1) * sM _ qc.1 from hx).trans
        (mul_le_mul_of_nonneg_right ?_ (sM_pos _).le)
      push_cast; linarith [(Nat.cast_nonneg r : (0 : ℝ) ≤ r)])
    obtain ⟨ht, -, -⟩ := argument_signs hG hD hnk hsz hqc hsub9 U A' K ψ p hPl hn' hLS
    have hField := argumentRegular_baseBounds (Z := fineSet S Yt) hG U ht hPl hJ
    have hw : Odd (S.L ^ (m₁ + (qc.1 : ℕ))) := S.L_odd.pow
    obtain ⟨hM'le, hgauge⟩ := hCube hD hSL hnk hT10 hsz h126 U ht hUG hField hqc hr hw
      fun x hx => ⟨⟨(bigBox_points hD hnk hT10 hsz h126 hYsh hqc hr hY hw hx).1,
        ef_mem_latSupport.2 (bigBox_support hD hnk hT10 hsz h126 hWs hqc hr hw hx).1⟩,
        (bigBox_points hD hnk hT10 hsz h126 hYsh hqc hr hY hw hx).2⟩
    set M' := (Finset.univ.sup (boxOf (S.L ^ (m₁ + (qc.1 : ℕ))) hw.pos (cubeLo hM hR qc (r + 9))
      (cubeHi hM hR qc (r + 9)) (cubeLo_le_hi hM hR qc (r + 9))).cells) * S.L ^ m₁ with hM'def
    have hM'R : (M' : ℝ) ≤ Mstar := by
      have : ((M' : ℕ) : ℝ) ≤ (((2 * RW + 20) * S.L * S.L ^ mw + 2 * S.L ^ m₁ : ℕ) : ℝ) := by
        exact_mod_cast hM'le
      refine this.trans (le_of_eq ?_)
      push_cast; ring
    have hLt : 0 ≤ (S.L : ℝ) ^ 3 * t := by positivity
    have hbudget : (M' : ℝ) * ((S.L : ℝ) ^ 3 * t) ≤ cB := by
      have h1 : Mstar * t ≤ cB / (S.L : ℝ) ^ 3 := by rw [hSLr]; exact hM5
      have h2 : Mstar * t * (S.L : ℝ) ^ 3 ≤ cB := by
        rwa [le_div_iff₀ (by positivity)] at h1
      calc (M' : ℝ) * ((S.L : ℝ) ^ 3 * t) ≤ Mstar * ((S.L : ℝ) ^ 3 * t) :=
            mul_le_mul_of_nonneg_right hM'R hLt
        _ = Mstar * t * (S.L : ℝ) ^ 3 := by ring
        _ ≤ cB := h2
    obtain ⟨u, A, hu, hA, hg, hKb⟩ := hgauge hbudget
    have hK0 : 0 ≤ BB * M' * ((S.L : ℝ) ^ 3 * t) := by positivity
    refine qSmall_of_argument G hG hD hnk hT10 hsz hqc hr (hinW qc r hqc hr hY) U A'' hlie hn0 hn hw hK0 u A hu hA hg hKb Φ' hΦ' ?_
    have hL2 : (1 : ℝ) ≤ (S.L : ℝ) ^ 2 := one_le_pow₀ hL1
    have h3 : 2 * (BB * M' * ((S.L : ℝ) ^ 3 * t)) ≤ 2 * (S.L : ℝ) ^ 2 * (BB * (R₀.L : ℝ) ^ 3) * Mstar * t := by
      rw [← hSLr]
      have hx : 0 ≤ BB * (S.L : ℝ) ^ 3 * t := by positivity
      calc 2 * (BB * M' * ((S.L : ℝ) ^ 3 * t)) = 2 * (BB * (S.L : ℝ) ^ 3 * t) * M' := by ring
        _ ≤ 2 * (BB * (S.L : ℝ) ^ 3 * t) * Mstar := mul_le_mul_of_nonneg_left hM'R (by positivity)
        _ ≤ 2 * (S.L : ℝ) ^ 2 * (BB * (S.L : ℝ) ^ 3 * t) * Mstar := by
            have : 2 * (BB * (S.L : ℝ) ^ 3 * t) ≤ 2 * (S.L : ℝ) ^ 2 * (BB * (S.L : ℝ) ^ 3 * t) := by nlinarith
            exact mul_le_mul_of_nonneg_right this hMstar0
        _ = 2 * (S.L : ℝ) ^ 2 * (BB * (S.L : ℝ) ^ 3) * Mstar * t := by ring
    linarith
  -- the parts of the admissibility
  have hn'L : ∀ c : ℝ, 0 ≤ t → 2 * (S.L : ℝ) ^ 2 * (BB * (R₀.L : ℝ) ^ 3) * Mstar * t + (S.L : ℝ) ^ 2 * c < cGam' →
      (S.L : ℝ) ^ 2 * c ≤ 1 / 48 := fun c ht h => by
    have : 0 ≤ 2 * (S.L : ℝ) ^ 2 * (BB * (R₀.L : ℝ) ^ 3) * Mstar * t := by positivity
    linarith
  refine ⟨(admissible_of_parts G hD RW n RX hc1 hc2 hc3 (fineSet S Ysh) Φ ?_ ?_).1, fun z hcz h16z => ?_⟩
  · intro qc r hqc hr hY
    have hsub9 : enl qc 9 ⊆ fineSet S (Ysh ∩ latSupport S W) := fun x hx => hinW qc r hqc hr hY (by
      refine (show dist _ _ ≤ (((9 : ℕ) : ℝ) + 1) * sM _ qc.1 from hx).trans
        (mul_le_mul_of_nonneg_right ?_ (sM_pos _).le)
      push_cast; linarith [(Nat.cast_nonneg r : (0 : ℝ) ≤ r)])
    obtain ⟨-, hn'0, -⟩ := argument_signs hG hD hnk hsz hqc hsub9 U A' K ψ p hPl hn' hLS
    exact hsmall A' n' hA'lie hn'0 hn' hcG Φ rfl qc r hqc hr hY
  · intro qc hqc hY
    replace hY := hinW qc 0 hqc (Nat.zero_le _) hY
    obtain ⟨ht, hn'0, hγ₀⟩ := argument_signs hG hD hnk hsz hqc hY U A' K ψ p hPl hn' hLS
    have hv := vx_of_argument G hD hnk hT10 hsz hWs hYsh hqc hY U hUG A' hn'0 hn' (hn'L n' ht hcG) K ψ p hKa hβ.le hββ
      hβd.le hLS hγ₀ hL4
    have : 6 * (S.L : ℝ) ^ 3 * γ₀ ≤ 16 * (S.L : ℝ) ^ 3 * γ₀ := by
      have : 0 ≤ (S.L : ℝ) ^ 3 * γ₀ := by positivity
      linarith
    exact lt_of_le_of_lt (hv.trans this) h16
  · -- `q_z`
    have hz1 : (1 : ℝ) ≤ 1 + ‖z‖ := by linarith [norm_nonneg z]
    refine (admissible_of_parts G hD RW n RX hc1 hc2 hc3 (fineSet S Ysh)
      (Quad.mix (S := walkSeq S n mw hmw hC) U A' K ψ p'' z) ?_ ?_).1
    · intro qc r hqc hr hY
      have hsub9 : enl qc 9 ⊆ fineSet S (Ysh ∩ latSupport S W) := fun x hx => hinW qc r hqc hr hY (by
        refine (show dist _ _ ≤ (((9 : ℕ) : ℝ) + 1) * sM _ qc.1 from hx).trans
          (mul_le_mul_of_nonneg_right ?_ (sM_pos _).le)
        push_cast; linarith [(Nat.cast_nonneg r : (0 : ℝ) ≤ r)])
      obtain ⟨-, hn'0, -⟩ := argument_signs hG hD hnk hsz hqc hsub9 U A' K ψ p hPl hn' hLS
      refine hsmall (fun μ x => mixMat z (A' μ x)) ((1 + ‖z‖) * n')
        (fun μ x => mixMat_mem_lieC G hG z (hA'lie μ x)) (by positivity)
        (formBound_mix G hUG A' z hn') ?_ _ rfl qc r hqc hr hY
      have e : (S.L : ℝ) ^ 2 * ((1 + ‖z‖) * n') = (S.L : ℝ) ^ 2 * (1 + ‖z‖) * n' := by ring
      rw [e]; exact hcz
    · intro qc hqc hY
      replace hY := hinW qc 0 hqc (Nat.zero_le _) hY
      obtain ⟨ht, hn'0, hγ₀⟩ := argument_signs hG hD hnk hsz hqc hY U A' K ψ p hPl hn' hLS
      have hcz' : 2 * (S.L : ℝ) ^ 2 * (BB * (R₀.L : ℝ) ^ 3) * Mstar * t + (S.L : ℝ) ^ 2 * ((1 + ‖z‖) * n') <
          cGam' := by
        have e : (S.L : ℝ) ^ 2 * ((1 + ‖z‖) * n') = (S.L : ℝ) ^ 2 * (1 + ‖z‖) * n' := by ring
        rw [e]; exact hcz
      have hv := vx_of_argument_mix G hD hnk hT10 hsz hWs hYsh hqc hY U hUG A' hn'0 hn' z
        (hn'L _ ht hcz') K ψ p hKa hβ.le hββ hβd.le hLS hγ₀ hL4
      have : 6 * (S.L : ℝ) ^ 3 * ((1 + ‖z‖) * γ₀) ≤ 16 * (S.L : ℝ) ^ 3 * (1 + ‖z‖) * γ₀ := by
        have : 0 ≤ (S.L : ℝ) ^ 3 * ((1 + ‖z‖) * γ₀) := by positivity
        nlinarith
      exact lt_of_le_of_lt (hv.trans this) h16z

end WalkFamilies
end CoreLean

end
