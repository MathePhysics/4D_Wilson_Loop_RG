module

public import CoreLean.SBW57
public import CoreLean.RetainedPlaquetteFields
public import CoreLean.WalkSmallThm
public import CoreLean.WalkDirichletTransport

@[expose] public section

/-! # `lem:scalar-block-inverse-walks`: the hypotheses of the identity at the configurations of `thm:walks`

BALABAN_CORE.tex, `lem:scalar-block-inverse-walks` (l. 9922): the expansion holds "at every admissible pair on `T^{(0)}`
whose configuration is as in Theorem `thm:walks`". The identity of `R_C` (`rc_term_eq`) and the block inverse
(`block_inverse_of_inv`) use, at such a configuration `𝐔 = e^{iA}U₀` (`WalkConfig` on the torus): the links in `G^c`
(`U₀` takes values in `G`, `A` in `𝔤^c`); the transports of the given sequence and of the local sequence of every cube of
`𝒟` in `G^c` (`Wf_bounds_dirichlet`, under `L^{m_M}α₀ + α₁ ≤ a_w` with `a_w ≤ c/(2L⁵)`); and `Δ'_𝖺(𝐔)` invertible
(`walks_wide_threshold`, `thm:walks`(ii), the regular sites of the torus being all sites,
`retained_plaquette_fields_torus_region`).
* `good_config`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages WalkBridge WalkLocal PartitionUnity SequenceOperators SmallFieldBlocks
  SmallFieldDecay SFBounds CompressedInverse WalkIdentities

variable {N : ℕ} [NeZero N]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- **The hypotheses of `rc_term_eq` at the configurations of `thm:walks` on the torus.** -/
theorem good_config (G : GaugeGroup N) (hGc : IsClosed G.mats) (hG : G.LieInput)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (h₀ : ℕ) (hh₀ : 1 ≤ h₀) (L : ℕ)
    (hL : 3 ≤ L) :
    ∃ m0 mw : ℕ, ∃ aw : ℝ, 0 < aw ∧
      ∀ (S : SeqDom), S.L = L → hS S = h₀ → ∀ (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R) {e m' : ℕ}
        (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM), mw ≤ S.mM → 10 * S.L ^ S.mM < S.L ^ S.mT → 2 ≤ e →
        m0 ≤ m' → 21 * L ≤ S.L ^ (e - m') →
        21 * (S.L : ℝ) * (S.L : ℝ) ^ S.mM ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) →
        (∀ l, 4 * hS S + 4 ≤ MultiscaleAverages.nn (hS S) S.mT S.k l) →
        ∀ (hD : GridDirichlet S hM hR (Set.univ : Set (Tor (ellT S.L S.mT))))
          (U : Config N (SequenceAverages.N0 S)), WalkConfig G S Set.univ aw U →
        (∀ μ x, U μ x ∈ G.complexified) ∧
        (∀ y ∈ detB S.toDomSeq, ∀ x ∈ Blk S.toDomSeq ((S.toDomSeq).sc y) y, Wf S U y x ∈ G.complexified) ∧
        (∀ (q : Cube S hM hR) (hq : (toDomainsDirichlet S hM hR hD).InD q),
          let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
          ∀ y ∈ detB T.toDomSeq, ∀ x ∈ Blk T.toDomSeq ((T.toDomSeq).sc y) y, Wf T U y x ∈ G.complexified) ∧
        IsUnit (DeltaC S U) := by
  obtain ⟨c, hc, hWf⟩ := Wf_bounds_dirichlet h₀ hh₀ G hGc (NeZero.pos N)
  obtain ⟨m0, mw, -, aT, haT, hT⟩ := walks_wide_threshold G hGc hG (NeZero.pos N) hconn L hL
  have hL₁ : (1 : ℝ) ≤ L := by exact_mod_cast (show 1 ≤ L by omega)
  have hL₅ : (1 : ℝ) ≤ (L : ℝ) ^ 5 := one_le_pow₀ hL₁
  set a₂ : ℝ := c / (2 * (L : ℝ) ^ 5) with ha₂
  have ha₂pos : 0 < a₂ := div_pos hc (by linarith)
  refine ⟨m0, mw, min aT a₂, lt_min haT ha₂pos, ?_⟩
  intro S hSL hS hM hR e m' hme heM hmw hT10 he hm hRe hRM hn hD U hU
  obtain ⟨U₀, α₀, A, α₁, hα₀, hGU, hReg, hAG, hα₁, hRC, hUA, hsmall⟩ := hU
  have hnear : ∀ x, x ∈ nearD S (S.ef ⁻¹' (Set.univ : Set (Tor (ellT S.L S.mT)))) := fun x =>
    mem_nearD_of_mem (Set.mem_univ _)
  have hUe : ∀ μ x, U μ x = expU (Complex.I • A μ x) * U₀ μ x := fun μ x => hUA μ x (hnear x)
  have hUc : ∀ μ x, U μ x ∈ G.complexified := fun μ x => by
    rw [hUe]
    exact G.complexified.mul_mem (Subgroup.subset_closure ⟨A μ x, hAG μ x (hnear x), rfl⟩)
      (AverageHolo.carrier_le_complexified G hGc hconn (hGU μ x))
  -- `Δ'_𝖺(𝐔)` is invertible
  have hReg' : S.toDomSeq.RegWide G S.mM U₀ α₀ Set.univ := by
    have h := hReg
    rwa [RetainedVariational.retained_plaquette_fields_torus_region] at h
  have hΔ := (hT S hM hR hme heM hSL hmw hT10 he hm hRe hRM U₀ α₀ hα₀ hReg' A (fun μ x => hAG μ x (hnear x)) α₁
    hα₁ (fun i μ x hi hi' => hRC.value i μ x (hnear x) hi hi')
    (fun i μ ν x hi hi' hi'' hi''' => hRC.difference i μ ν x (hnear x) (hnear _) hi hi' hi'' hi''')
    U hUe (hsmall.trans (min_le_left _ _))).1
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
  have hA₀c : ∀ μ x, truncD S (S.ef ⁻¹' (Set.univ : Set (Tor (ellT S.L S.mT)))) A μ x ∈ G.lieC := fun μ x => by
    rw [truncD_of_mem (hnear x)]
    exact hAG μ x (hnear x)
  have hVal := (regCovField_truncD G hGU hα₁ (wideDom_univ S) hRC).value
  have hAgree : ∀ μ x, U μ x =
      AverageHolo.moveC U₀ (truncD S (S.ef ⁻¹' (Set.univ : Set (Tor (ellT S.L S.mT)))) A) μ x := fun μ x => by
    change U μ x = expU (Complex.I • truncD S (S.ef ⁻¹' (Set.univ : Set (Tor (ellT S.L S.mT)))) A μ x) * U₀ μ x
    rw [truncD_of_mem (hnear x)]
    exact hUe μ x
  obtain ⟨hWS, hWT⟩ := hWf S hS hRM hn (AverageHolo.carrier_le_complexified G hGc hconn) (wideDom_univ S) U₀ α₀ hα₀
    hReg hGU hα₀mul _ hA₀c α₁ hα₁ (fun i μ x hi hi' _ _ => hVal i μ x (Set.mem_univ x) hi hi') hα₁mul U
    (fun μ x _ _ => hAgree μ x)
  exact ⟨hUc, fun y hy x _ => (hWS y hy x).1, fun q hq y hy x _ => (hWT hM hR hme heM hD hq y hy x).1, hΔ⟩

end WalkFamilies
end CoreLean

end
