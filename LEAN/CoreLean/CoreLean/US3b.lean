module

public import CoreLean.MW2g
public import CoreLean.US3a

@[expose] public section

/-! # `lem:unit-second-entry`, US3b: the terms `Δ^{(2)}_κ` on sources

BALABAN_CORE.tex, proof of `lem:unit-second-entry`, "The second-order form on sources": the operators `Δ^{(2)}_κ` of
`lem:minimiser-walks`(iv) form a family from sources to sources with the exponent `-2` and the constants of that lemma
(`C'_ΔC'_Tγ`, rate `δ_T/4`), an expansion of `Δ^{(2)}`. The proof is that of `minimiser_walks_iv_perS2` with the bound of
a term on sources (`delta_term_blk_src`); the conditions (W1) on the supports, (W2) and (W3) do not see the norms, and the
restrictions and the action of `G^c` on sources and on fields are the same.
* `delta_src_perS`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex PairConcrete MultiscaleAverages ConcretePairing WalkBridge WalkLocal
  PartitionUnity SFBounds Transports SmallFieldBlocks AxialStraightLattice



variable {N : ℕ} [NeZero N] {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}
variable {ΩD : Set (Tor (ellT S.L S.mT))} {RW : ℕ}

local notation "logM" => fun W : (Matrix (Fin N) (Fin N) ℂ)ˣ => LogM (W : Matrix (Fin N) (Fin N) ℂ)

open Classical in
/-- **The terms `Δ^{(2)}_κ` on sources** (`lem:unit-second-entry`, "The second-order form on sources"), on one
sequence. -/
theorem delta_src_perS (hD : GridDirichlet S hM hR ΩD) (hLT : 10 < S.L ^ S.mT) (hM3 : 3 ≤ S.mM)
    (hRM : 64 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (hn : ∀ l, 4 * hS S + 4 ≤ nn (hS S) S.mT S.k l)
    {G : GaugeGroup N} {cC2 KC2 cq : ℝ} (hKC2 : 0 ≤ KC2) (hC2 : C2Small G S cC2 KC2) (hQG : QGood1Small G S cq)
    {ccube cE γ β : ℝ} {RX : ℕ} (hcE2 : cE ≤ cC2) (hcEq : cE ≤ cq) (hFr : FrameProviderD G hD ccube)
    (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (hγ : 0 ≤ γ)
    {δT : ℝ} (hδ : 0 < δT) (hδ1 : δT ≤ 1)
    (hk : 3 * (Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ)) ≤ δT / 4)
    (hr1 : (S.toContSeq).r1 (1 / 4) δT ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    {J : Type} {ωT : J → RWalk hD RW} {bT : J → ℝ} {CT' : ℝ}
    {KT : J → Quad S N → (Form2 N (SequenceAverages.N0 S) × Form0 N (SequenceAverages.N0 S) ×
      Form1 N (SequenceAverages.N0 S)) →L[ℂ] (LBond S → Matrix (Fin N) (Fin N) ℂ)}
    (hfT : IsWalkFamily G (divKind β) (dataKind S) (QXT (hM := hM) (hR := hR) G ccube cE RX γ β) CT' 0 δT ωT bT KT)
    (hvanT : ∀ t Φ s (c : LBond S), cm c ∉ enl (ωT t).first.1 0 → KT t Φ s c = 0)
    (hlastT : ∀ t, (ωT t).last.2 = 0) (hfirstT : ∀ t, (ωT t).first.2 = 0 ∨ (ωT t).first.2 = RX) :
    let CΔ' := 48 * N * KC2 * cse S * (S.L : ℝ) ^ 6 * (S.toContSeq).c1 (1 / 4) δT *
      Real.exp ((2 * (2 + 16 * (S.L : ℝ)) + (4 + 16 * (S.L : ℝ))) / 4)
    let KΔ := fun (t : J) (Φ : Quad S N) => deltaTerm (ωT t) (KT t) Φ
    (∀ t, (ωT t).double.cubes = doubledCubes (ωT t).cubes) ∧
    (∃ bΔ : J → ℝ, IsWalkFamily G sourceKind1 sourceKind1 (QXT (hM := hM) (hR := hR) G ccube cE RX γ β)
      (CΔ' * CT' * γ) (-2) (δT / 4) (fun t => (ωT t).double) bΔ KΔ) ∧
    (∀ t (Φ : Quad S N), Admissible hD RW (QXT (hM := hM) (hR := hR) G ccube cE RX γ β) (ωT t).X Φ →
      KΔ t Φ = LinearMap.toContinuousLinearMap (delta2w Φ.U (KT t Φ (Φ.K, Φ.ψ, Φ.p)))) ∧
    ∀ (Φ : Quad S N) (Top : (Form2 N (SequenceAverages.N0 S) × Form0 N (SequenceAverages.N0 S) ×
        Form1 N (SequenceAverages.N0 S)) →L[ℂ] (LBond S → Matrix (Fin N) (Fin N) ℂ)),
      Admissible hD RW (QXT (hM := hM) (hR := hR) G ccube cE RX γ β) Set.univ Φ → IsWalkExpansion KT Φ Top →
      IsWalkExpansion KΔ Φ (LinearMap.toContinuousLinearMap (delta2w Φ.U (Top (Φ.K, Φ.ψ, Φ.p)))) := by
  intro CΔ' KΔ
  have hRM2 : 2 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) := by
    have : (0 : ℝ) ≤ S.L := Nat.cast_nonneg _
    linarith
  have hc1 : 0 ≤ (S.toContSeq).c1 (1 / 4) δT := c1_nonneg (S := S) _ _
  -- the core's term at the admissible quadruples
  have hcore : ∀ t (Φ : Quad S N), Admissible hD RW (QXT (hM := hM) (hR := hR) G ccube cE RX γ β) (ωT t).X Φ →
      KΔ t Φ = LinearMap.toContinuousLinearMap (delta2w Φ.U (KT t Φ (Φ.K, Φ.ψ, Φ.p))) := fun t Φ hadm =>
    deltaTerm_eq_core β (ωT t) (hfT.reads_last t Φ hadm)
  set e := Real.exp ((2 * (2 + 16 * (S.L : ℝ)) + (4 + 16 * (S.L : ℝ))) / 4) with he
  set bΔ : J → ℝ := fun t => 48 * N * KC2 * (bT t * cse S * γ * (S.L : ℝ) ^ 6 * (S.toContSeq).c1 (1 / 4) δT * e)
    with hbΔ
  refine ⟨fun t => rfl, ⟨bΔ, ?_⟩, hcore, ?_⟩
  · refine
      { b_nonneg := fun t => ?_
        reads_last := fun t Φ hadm A => ?_
        vanishes_first := fun t Φ hadm A y hy => ?_
        bound := fun t Φ hadm A y hy => ?_
        local_quad := fun t Φ Φ' h => ?_
        holo := fun t U v W _ _ φ _ hadm => ?_
        covariant := fun t Φ u hu hadm hadm' A => ?_
        majorant := fun q r s hs => ?_ }
    · have := hfT.b_nonneg t
      have := cse_nonneg S
      have := Real.exp_pos ((2 * (2 + 16 * (S.L : ℝ)) + (4 + 16 * (S.L : ℝ))) / 4)
      simp only [hbΔ]
      positivity
    · rw [RWalk.double_X] at hadm
      rw [RWalk.double_last]
      exact delta_term_reads hD hM3 hRM2 hn hC2 hcE2 (ωT t) (hfirstT t) _ Φ (fun c hc => hvanT t Φ _ c hc) hadm A
    · rw [RWalk.double_X] at hadm
      rw [RWalk.double_first] at hy
      exact delta_term_vanishes hD hM3 hRM2 hn hC2 hcE2 (ωT t) (hfirstT t) _ Φ (fun c hc => hvanT t Φ _ c hc)
        hadm A y hy
    · rw [RWalk.double_X] at hadm
      rw [RWalk.double_last]
      have h := delta_term_blk_src hD hLT hM3 hRM hKC2 hC2 hcE2 hFr hβ0 hβ1 hγ hδ hδ1 hk hr1 (ωT t) (hlastT t)
        (hfirstT t) (hfT.b_nonneg t) (KT t Φ) Φ (fun c hc => hvanT t Φ _ c hc) hadm
        (fun y hy => hfT.bound t Φ hadm _ y hy) A y
      rw [hcore t Φ hadm]
      exact h
    · rw [RWalk.double_X] at h
      exact deltaTerm_local hM3 hRM2 hn (ωT t) (hfT.local_quad t) (hvanT t) Φ Φ' h
    · rw [RWalk.double_X] at hadm
      exact deltaTerm_holo hM3 hRM2 hn hQG hcEq (ωT t) (hfirstT t) (hvanT t) U v φ hadm
        (hfT.holo t U v φ ‹_› hadm)
    · rw [RWalk.double_X] at hadm hadm'
      exact deltaTerm_cov hM3 hRM2 hn hQG hcEq (ωT t) (hfirstT t) (hvanT t) Φ u
        (hfT.covariant t Φ u hu hadm hadm') hadm hadm' A
    · have hs' : ∀ t ∈ s, (ωT t).first = (q, r) := fun t ht => by
        rw [← RWalk.double_first]; exact hs t ht
      have hT := hfT.majorant q r s hs'
      have hsum : ∑ t ∈ s, bΔ t = 48 * N * KC2 * (cse S * γ * (S.L : ℝ) ^ 6 * (S.toContSeq).c1 (1 / 4) δT * e) *
          ∑ t ∈ s, bT t := by
        simp only [hbΔ, Finset.mul_sum]
        refine Finset.sum_congr rfl fun t _ => ?_
        ring
      rw [hsum]
      have h0 : 0 ≤ 48 * N * KC2 * (cse S * γ * (S.L : ℝ) ^ 6 * (S.toContSeq).c1 (1 / 4) δT * e) := by
        have := cse_nonneg S
        have := Real.exp_pos ((2 * (2 + 16 * (S.L : ℝ)) + (4 + 16 * (S.L : ℝ))) / 4)
        positivity
      calc 48 * N * KC2 * (cse S * γ * (S.L : ℝ) ^ 6 * (S.toContSeq).c1 (1 / 4) δT * e) * ∑ t ∈ s, bT t
          ≤ 48 * N * KC2 * (cse S * γ * (S.L : ℝ) ^ 6 * (S.toContSeq).c1 (1 / 4) δT * e) * CT' :=
            mul_le_mul_of_nonneg_left hT h0
        _ = CΔ' * CT' * γ := by simp only [CΔ', he]; ring
  · -- the expansion
    intro Φ Top hadm hexp A
    have hval : ∀ t, KΔ t Φ A = delta2wL Φ.U A (KT t Φ (Φ.K, Φ.ψ, Φ.p)) := fun t => by
      rw [hcore t Φ (hadm.mono (Set.subset_univ _))]
      rfl
    have hs := (hexp (Φ.K, Φ.ψ, Φ.p)).mapL (LinearMap.toContinuousLinearMap (delta2wL Φ.U A))
    simp only [LinearMap.coe_toContinuousLinearMap'] at hs
    simp only [hval]
    exact hs

end WalkFamilies
end CoreLean

end
