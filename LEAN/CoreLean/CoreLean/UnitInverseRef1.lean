module

public import CoreLean.UnitInverseAt

@[expose] public section

/-! # `lem:unit-inverse-walks`(i): the reference operator at the trivial pair

BALABAN_CORE.tex, l. 10763: "`𝒯₀` is the operator at the trivial pair: by `lem:unit-form-trivial` it is real and
`≥ γ_f`". At the pair `(1, 0)` (written `(e^{ia₀·0·𝐁}, 0)`, the point `t = 0` of the path of the lemma of Schwarz) the
family is an expansion of `Γ_S(1, 0)` at a setting with `V^{ref} = Mⁿ(1) = 1`, `c' = 𝖼(𝒪)`, `b' = bOext`; so
`Σ_ι𝒦_ι(1, 0) = Γ_S(1, 0)`, which maps the `𝔤`-valued functions to such functions (`gammaS_oneC_mem_lie`) and is
bounded below by `γ_f` on the `𝔤`-valued functions on the bonds of `S` (`gammaS_trivial_lower`, `pos_on_sBonds`). -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkLocal WalkBridge PartitionUnity BlockFormDirichlet SFBounds
  RetainedUnit SequenceOperators CompressedInverse ConcretePairing MultiscaleAverages RetainedGauge
open scoped Classical

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} (hG : G.LieInput)

/-- **The reference facts at `(1, 0)`**: reality and the lower bound `γ_f` of `Σ_ι𝒦_ι(1, 0)` on the bonds of `S`. -/
theorem ref_facts (hGc : IsClosed G.mats) (S : SeqDom) (n : ℕ) (hn : n < S.k) {mw : ℕ}
    (hmw : mw ≤ (oldSeq S n).mM) (hC : RetainedBaseCells (oldSeq S n) mw)
    {hM : 12 ≤ (walkSeq S n mw hmw hC).L ^ (walkSeq S n mw hmw hC).mM}
    {hR : 12 * (walkSeq S n mw hmw hC).L ≤ (walkSeq S n mw hmw hC).R}
    {ΩD : Set (Tor (ellT (walkSeq S n mw hmw hC).L (walkSeq S n mw hmw hC).mT))} {hD : GridDirichlet (walkSeq S n mw hmw hC) hM hR ΩD} [Fact (S.IsWide ΩD)] {RW : ℕ}
    {𝔔 : DomFamily (S := walkSeq S n mw hmw hC) (hM := hM) (hR := hR) (N := N)}
    {CU δU aw : ℝ} (hδU : 0 ≤ δU) {I : Type} {ω : I → RWalk hD RW} {b : I → ℝ}
    {K : I → Quad (walkSeq S n mw hmw hC) N →
      (LBond (walkSeq S n mw hmw hC) → Matrix (Fin N) (Fin N) ℂ) →L[ℂ]
        (LBond (walkSeq S n mw hmw hC) → Matrix (Fin N) (Fin N) ℂ)}
    (hK : IsWalkFamily G (dataKind _) (dataKind _) 𝔔 CU 0 δU ω b K)
    {rM r : ℝ} (Sb : Set (Fin 4 × Site (nn (hS S) S.mT S.k n))) (hSb : Sb ⊆ bStarO S n)
    (hexpU : ∀ Φ, Admissible hD RW 𝔔 Set.univ Φ → WalkConfig G (walkSeq S n mw hmw hC) ΩD aw Φ.U →
      (∃ σ : CoordSetting G (r0 (hS S) rM) (hS S) S.mT S.k n,
        σ.Vref = RetainedUnit.Vq (hS S) S.mT S.k Φ.U n ∧ (∀ c, c ∈ σ.cset ↔ c ∈ cO S n) ∧
          (∀ b, b ∈ σ.bset ↔ b ∈ bOext S n)) ∧
      ∀ σ : CoordSetting G (r0 (hS S) rM) (hS S) S.mT S.k n,
        (σ.Vref = RetainedUnit.Vq (hS S) S.mT S.k Φ.U n ∧ (∀ c, c ∈ σ.cset ↔ c ∈ cO S n) ∧
          (∀ b, b ∈ σ.bset ↔ b ∈ bOext S n)) →
        IsWalkExpansion K Φ (GammaS hG S n ΩD Φ.U 0 σ Sb))
    (B' : Form1 N (SequenceAverages.N0 (walkSeq S n mw hmw hC)))
    (hadm0 : Admissible hD RW 𝔔 Set.univ
      (Quad.ofPair (AverageHolo.moveC (1 : Config N (SequenceAverages.N0 (walkSeq S n mw hmw hC))) ((0 : ℂ) • B'))
        0))
    (hwc0 : WalkConfig G (walkSeq S n mw hmw hC) ΩD aw
      (AverageHolo.moveC (1 : Config N (SequenceAverages.N0 (walkSeq S n mw hmw hC))) ((0 : ℂ) • B')))
    (hTL : TrivLandau hG (oldSeq S n) ΩD) (hh : 1 ≤ hS S) (hm : 1 ≤ S.mT)
    (hLog : ∀ W : (Matrix (Fin N) (Fin N) ℂ)ˣ, W ∈ G.carrier → ‖(W : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ r →
      (1 / Complex.I : ℂ) • LogM (W : Matrix (Fin N) (Fin N) ℂ) ∈ G.lie)
    (hrM : 0 < rM) (hrMG : rM ≤ r / (16 * Lr (hS S))) {γf : ℝ}
    (hlow : ∀ σ : CoordSetting G (r0 (hS S) rM) (hS S) S.mT S.k n, σ.Vref = RelativeAverage.oneC →
      σ.cset = Finset.univ.filter (· ∈ cO S n) → (∀ b ∈ bStarO S n, b ∈ σ.bStar) →
      ∀ μ : LBond (oldSeq S n) → Matrix (Fin N) (Fin N) ℂ, (∀ c, μ c ∈ G.lie) →
        γf * ∑ b ∈ Finset.univ.filter (· ∈ bStarO S n), hs2 (formOfDataL S n Sb μ b.1 b.2) ≤
          (wpair (fun _ : LBond (oldSeq S n) => (1 : ℂ)) μ
            (GammaS hG S n ΩD RelativeAverage.oneC 0 σ Sb μ)).re) :
    (∀ f : LBond (walkSeq S n mw hmw hC) → Matrix (Fin N) (Fin N) ℂ, (∀ c, f c ∈ G.lie) →
      ∀ c, (∑' ι, K ι (Quad.ofPair (AverageHolo.moveC 1 ((0 : ℂ) • B')) 0)) f c ∈ G.lie) ∧
    ∀ f : LBond (walkSeq S n mw hmw hC) → Matrix (Fin N) (Fin N) ℂ, (∀ c, f c ∈ G.lie) →
      (∀ c, c ∉ sBondSet S n Sb → f c = 0) →
      γf * ∑ c : sBondSet S n Sb, hs2 (f c.1) ≤
        (∑ c : sBondSet S n Sb,
          ntr (f c.1 * (∑' ι, K ι (Quad.ofPair (AverageHolo.moveC 1 ((0 : ℂ) • B')) 0)) f c.1)).re := by
  have hRM := L_le_RM hR
  set Φ₀ := Quad.ofPair (AverageHolo.moveC (1 : Config N (SequenceAverages.N0 (walkSeq S n mw hmw hC)))
    ((0 : ℂ) • B')) 0 with hΦ₀
  have hU : Φ₀.U = RelativeAverage.oneC := by
    show AverageHolo.moveC 1 ((0 : ℂ) • B') = _
    rw [zero_smul, AverageHolo.moveC_zero]
    rfl
  obtain ⟨⟨σ, hσV, hσc, hσb⟩, hexp⟩ := hexpU Φ₀ hadm0 hwc0
  have hs := family_clm_summable hRM hδU hK Φ₀ hadm0
  have hΓ : ∑' ι, K ι Φ₀ = GammaS hG S n ΩD Φ₀.U 0 σ Sb := by
    ext1 f
    rw [clm_tsum_apply hs]
    exact (hexp σ ⟨hσV, hσc, hσb⟩ f).tsum_eq
  rw [hU] at hΓ
  have hV : σ.Vref = RelativeAverage.oneC := by
    rw [hσV, hU]
    exact LevelsBridge.mpow_oneC _ _ _ n
  obtain ⟨hcs, hbs⟩ := setting_hyps hσc hσb
  refine ⟨fun f hf c => ?_, ?_⟩
  · rw [hΓ]
    exact gammaS_oneC_mem_lie hG hGc S n hn hTL σ hV hh hm hLog hrM hrMG Sb hf c
  · rw [hΓ]
    exact pos_on_sBonds S n hn Sb hSb _ (hlow σ hV hcs hbs)

end WalkFamilies
end CoreLean

end
