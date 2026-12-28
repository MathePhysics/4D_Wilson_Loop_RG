module

public import CoreLean.SBW57
public import CoreLean.RetainedPlaquetteFields
public import CoreLean.WalkDirichletCommonSeries
public import CoreLean.WalkDirichletTransport
public import CoreLean.WalkIsWide

@[expose] public section

/-! # `lem:scalar-block-inverse-walks`: the hypotheses of the identity at the configurations of `thm:walks`

BALABAN_CORE.tex, `lem:scalar-block-inverse-walks` (l. 9922): the expansion holds "at every admissible pair on `T^{(0)}`
whose configuration is as in Theorem `thm:walks`". The identity of `R_C` (`rc_term_eq`) and the block inverse
(`block_inverse_of_inv`) use, at such a configuration `𝐔 = e^{iA}U₀` near a wide `Ω_D`
(`WalkConfig`): the links in `G^c`; the transports of the given sequence and of the local sequence of every cube of `𝒟` in
`G^c` (`Wf_bounds_dirichlet`, under `L^{m_M}α₀ + α₁ ≤ a_w` with `a_w ≤ c/(2L⁵)`); and `Δ'_𝖺(𝐔)` invertible on the forms on
`Ω_D` (`retained_walk_common_series`, `thm:walks`(ii), at the configuration truncated to the sites near `Ω_D`, which has the
same compressed operator, `ckern_local`).
* `good_config`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages WalkBridge WalkLocal PartitionUnity SequenceOperators SmallFieldBlocks
  SmallFieldDecay SFBounds CompressedInverse WalkIdentities

variable {N : ℕ} [NeZero N]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- **The hypotheses of `rc_term_eq` at the configurations of `thm:walks` on a wide `Ω_D`.** -/
theorem good_config (G : GaugeGroup N) (hGc : IsClosed G.mats) (hG : G.LieInput)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (h₀ : ℕ) (hh₀ : 1 ≤ h₀) (L : ℕ)
    (hL : 3 ≤ L) :
    ∃ m0 mw : ℕ, ∃ aw : ℝ, 0 < aw ∧
      ∀ (S : SeqDom), S.L = L → hS S = h₀ → ∀ (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R) {e m' : ℕ}
        (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM), mw ≤ S.mM → 10 * S.L ^ S.mM < S.L ^ S.mT → 2 ≤ e →
        m0 ≤ m' → 21 * L ≤ S.L ^ (e - m') →
        21 * (S.L : ℝ) * (S.L : ℝ) ^ S.mM ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) →
        (∀ l, 4 * hS S + 4 ≤ MultiscaleAverages.nn (hS S) S.mT S.k l) →
        ∀ {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD) [Fact (S.IsWide ΩD)]
          (U : Config N (SequenceAverages.N0 S)), WalkConfig G S ΩD aw U →
        (∀ μ x, U μ x ∈ G.complexified) ∧
        (∀ y ∈ detB S.toDomSeq, ∀ x ∈ Blk S.toDomSeq ((S.toDomSeq).sc y) y, Wf S U y x ∈ G.complexified) ∧
        (∀ (q : Cube S hM hR) (hq : (toDomainsDirichlet S hM hR hD).InD q),
          let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
          ∀ y ∈ detB T.toDomSeq, ∀ x ∈ Blk T.toDomSeq ((T.toDomSeq).sc y) y, Wf T U y x ∈ G.complexified) ∧
        IsUnit (CompressedInverse.ckern (piD (S.ef ⁻¹' ΩD)) (DeltaS S.toDomSeq U (Wf S U))) := by
  obtain ⟨c, hc, hWf⟩ := Wf_bounds_dirichlet h₀ hh₀ G hGc (NeZero.pos N)
  obtain ⟨m0, e0, mw, hm2, -, aT, _, _, _, _, _, haT, -, -, -, -, -, -, -, -, -, -, -, hT⟩ :=
    retained_walk_common_series G hGc hG hconn L hL (a_sf := 1) (δ_base := 1) (B_base := 0) one_pos one_pos
  have hL₁ : (1 : ℝ) ≤ L := by exact_mod_cast (show 1 ≤ L by omega)
  have hL₅ : (1 : ℝ) ≤ (L : ℝ) ^ 5 := one_le_pow₀ hL₁
  set a₂ : ℝ := c / (2 * (L : ℝ) ^ 5) with ha₂
  have ha₂pos : 0 < a₂ := div_pos hc (by linarith)
  refine ⟨max m0 e0, mw, min aT a₂, lt_min haT ha₂pos, ?_⟩
  intro S hSL hS hM hR e m' hme heM hmw hT10 he hm hRe hRM hn ΩD hD hWD U hU
  obtain ⟨U₀, α₀, A, α₁, hα₀, hGU, hReg, hAG, hα₁, hRC, hUA, hsmall, hUc⟩ := hU
  have hW : WideDom S (S.ef ⁻¹' ΩD) := Fact.out
  have hAgree : ∀ μ x, x ∈ nearD S (S.ef ⁻¹' ΩD) →
      U μ x = AverageHolo.moveC U₀ (truncD S (S.ef ⁻¹' ΩD) A) μ x := fun μ x hx => by
    change U μ x = expU (Complex.I • truncD S (S.ef ⁻¹' ΩD) A μ x) * U₀ μ x
    rw [truncD_of_mem hx]
    exact hUA μ x hx
  -- `Δ'_𝖺(𝐔)` is invertible
  have hRM2 : 2 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) := by
    have hL0 : (0 : ℝ) < S.L := by exact_mod_cast S.Lpos
    have hM12 : (12 : ℝ) ≤ (S.L : ℝ) ^ S.mM := by exact_mod_cast hM
    calc 2 * (S.L : ℝ) ≤ 21 * (S.L : ℝ) * 1 := by linarith
      _ ≤ 21 * (S.L : ℝ) * (S.L : ℝ) ^ S.mM := by gcongr; linarith
      _ ≤ _ := hRM
  have hΔ : IsUnit (CompressedInverse.ckern (piD (S.ef ⁻¹' ΩD)) (DeltaS S.toDomSeq U (Wf S U))) := by
    rw [ckern_local hAgree (Qpseq_local' hRM2 hn (fun x hx => (hW.hwide x hx).1) hW
      fun i x hx _ => hAgree i x (mem_nearD_of_mem hx))]
    exact (hT S hSL hM hR hme heM hT10 he ((le_max_left _ _).trans hm) (by have := (le_max_right m0 e0).trans hm; omega)
      hmw hRe hn hRM hD hW U₀ α₀ hα₀ hGU hReg A hAG α₁ hα₁ hRC U hUA (hsmall.trans (min_le_left _ _))).scalarKernelUnit
  -- the transports
  have hα₀' : (S.L : ℝ) ^ S.mM * α₀ ≤ a₂ :=
    (le_add_of_nonneg_right hα₁).trans (hsmall.trans (min_le_right _ _))
  have hα₁' : α₁ ≤ a₂ :=
    (le_add_of_nonneg_left (by positivity)).trans (hsmall.trans (min_le_right _ _))
  have ha₂mul : (L : ℝ) ^ 5 * a₂ = c / 2 := by
    rw [ha₂]
    field_simp
  have hα₀mul : (S.L : ℝ) ^ 5 * (S.L : ℝ) ^ S.mM * α₀ ≤ c := by
    rw [mul_assoc, hSL]
    have h := mul_le_mul_of_nonneg_left hα₀' (show (0 : ℝ) ≤ (L : ℝ) ^ 5 by positivity)
    rw [hSL, ha₂mul] at h
    linarith
  have hα₁mul : α₁ * S.L < c := by
    have hLle : (L : ℝ) ≤ (L : ℝ) ^ 5 := by
      simpa only [pow_one] using pow_le_pow_right₀ hL₁ (show 1 ≤ 5 by norm_num)
    rw [hSL, mul_comm]
    calc (L : ℝ) * α₁ ≤ (L : ℝ) * a₂ := mul_le_mul_of_nonneg_left hα₁' (zero_le_one.trans hL₁)
      _ ≤ (L : ℝ) ^ 5 * a₂ := mul_le_mul_of_nonneg_right hLle ha₂pos.le
      _ < c := by rw [ha₂mul]; linarith
  have hA₀c : ∀ μ x, truncD S (S.ef ⁻¹' ΩD) A μ x ∈ G.lieC := fun μ x => by
    by_cases hx : x ∈ nearD S (S.ef ⁻¹' ΩD)
    · rw [truncD_of_mem hx]
      exact hAG μ x hx
    · simp only [truncD, ite_eq_right hx]
      exact (G.lieCSubmodule hG).zero_mem
  have hVal := (regCovField_truncD G hGU hα₁ Fact.out hRC).value
  obtain ⟨hWS, hWT⟩ := hWf S hS hRM hn (AverageHolo.carrier_le_complexified G hGc hconn) Fact.out U₀ α₀ hα₀
    hReg hGU hα₀mul _ hA₀c α₁ hα₁ (fun i μ x hi hi' _ _ => hVal i μ x (Set.mem_univ x) hi hi') hα₁mul U
    (fun μ x hx _ => hAgree μ x (mem_nearD_of_mem hx))
  exact ⟨hUc, fun y hy x _ => (hWS y hy x).1, fun q hq y hy x _ => (hWT hM hR hme heM hD hq y hy x).1, hΔ⟩

end WalkFamilies
end CoreLean

end
