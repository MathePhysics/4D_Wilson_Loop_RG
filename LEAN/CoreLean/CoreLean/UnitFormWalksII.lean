module

public import CoreLean.UnitFormWalksT
public import CoreLean.UnitFormTrunc

@[expose] public section

/-! # `lem:unit-form-walks`(ii) from a family with the properties of (i)

For a family `(Γ_ι)` on local domains `𝔔`, on the walk sequence `T` of the step, with the exponent `0`, the rate `δ_U`, the
radii `0` and `R_X` and `11L + 2(R_X + 10) ≤ K_Γ`, and for `□ ∈ 𝒟_n`: `F^U_□ = 1_{S_□}(x + Σ_{I^U_□}Γ_ι)1_{S_□}` is defined,
local, holomorphic and covariant at the pairs admissible on `□̃^{K_Γ}` (`unitF_*`); the terms outside `I^U_□` are long
between the first ends of the bonds of `S_□` (`long_dist_ge_le`: the indices of the cubes are at most `n`,
`index_le_of_InD`), which gives `eq:unit-long-terms`; and at a pair admissible on `T^{(0)}` at which the family is an
expansion of an operator `K` fixed by `1_S`, `1_{S_□}(x1_S + K)1_{S_□} - F^U_□` has the entries of `eq:unit-truncation`
(`entry_diff_trunc`, `trunc_entry_le_gen`). -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkLocal SFBounds BlockFormDirichlet WalkBridge PartitionUnity
  SequenceOperators CompressedInverse RetainedUnit ConcretePairing MultiscaleAverages RetainedGauge

variable {N : ℕ} [NeZero N]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

open Classical in
omit [NeZero N] in
/-- `1_S` fixes `δ_cZ` for a bond `c` of `S`. -/
lemma restrS_single (S : SeqDom) (n : ℕ) (Sb : Set (Fin 4 × Site (nn (hS S) S.mT S.k n)))
    {c : LBond (oldSeq S n)}
    (hc : ∃ b ∈ Sb, ((n, levelPoint S n b.2, b.1) : ℕ × Tor (ellT S.L S.mT) × Fin 4) = c.1) (Z : Mat) :
    restrS S n Sb (Pi.single c Z) = Pi.single c Z := by
  funext c''
  rw [restrS_apply]
  split_ifs with h
  · rfl
  · have hne : c'' ≠ c := fun he => h (he ▸ hc)
    rw [Pi.single_eq_of_ne hne]

open Classical in
/-- **The long terms**: a term outside `I^U_□` has `d_{ω(ι)}(c₋, c'₋) ≥ 22M_w` between the first ends in `□̃⁰`. -/
lemma uf_long (S : SeqDom) {n : ℕ} (mw : ℕ) (hmw : mw ≤ (oldSeq S n).mM) (hC : RetainedBaseCells (oldSeq S n) mw)
    {hM : 12 ≤ (walkSeq S n mw hmw hC).L ^ (walkSeq S n mw hmw hC).mM}
    {hR : 12 * (walkSeq S n mw hmw hC).L ≤ (walkSeq S n mw hmw hC).R}
    {ΩD : Set (Tor (ellT (walkSeq S n mw hmw hC).L (walkSeq S n mw hmw hC).mT))} (hD : GridDirichlet (walkSeq S n mw hmw hC) hM hR ΩD) [Fact (S.IsWide ΩD)] {RW RX KΓ : ℕ}
    (hsep : 27 * ((20 + 2 * RW) * (walkSeq S n mw hmw hC).L) ≤ (walkSeq S n mw hmw hC).R)
    (hKΓ : 11 * (walkSeq S n mw hmw hC).L + 2 * (RX + 10) ≤ KΓ) (ω : RWalk hD RW)
    (hrad : ∀ c ∈ ω.cubes, c.2 = 0 ∨ c.2 = RX) (q : Cube (walkSeq S n mw hmw hC) hM hR)
    (hq : (toDomainsDirichlet _ hM hR hD).InD q) (hqn : (q.1 : ℕ) = n) (hlong : ¬ ω.X ⊆ enl q KΓ)
    {y y' : Site (SequenceAverages.N0 (walkSeq S n mw hmw hC))} (hy : y ∈ enl q 0) (hy' : y' ∈ enl q 0) :
    22 * ((walkSeq S n mw hmw hC).L : ℝ) ^ (walkSeq S n mw hmw hC).mM ≤ ω.dist y y' := by
  have hsepR : (27 * ((20 + 2 * RW) * (walkSeq S n mw hmw hC).L) : ℝ) ≤ (walkSeq S n mw hmw hC).R := by
    exact_mod_cast hsep
  refine long_dist_ge_le (hD := hD) hsepR hq ω (RX := RX) (fun c hc => ?_) (fun c hc => ?_) hKΓ hlong hy hy'
  · rcases hrad c hc with h | h <;> omega
  · rw [hqn]
    exact index_le_of_InD S mw hmw hC hD c.1 (ω.mem c hc).1

open Classical in
/-- **`lem:unit-form-walks`(ii)** for a family with the properties of (i). -/
theorem uf_ii (S : SeqDom) {n : ℕ} (mw : ℕ) (hmw : mw ≤ (oldSeq S n).mM) (hC : RetainedBaseCells (oldSeq S n) mw)
    {hM : 12 ≤ (walkSeq S n mw hmw hC).L ^ (walkSeq S n mw hmw hC).mM}
    {hR : 12 * (walkSeq S n mw hmw hC).L ≤ (walkSeq S n mw hmw hC).R}
    {ΩD : Set (Tor (ellT (walkSeq S n mw hmw hC).L (walkSeq S n mw hmw hC).mT))} (hD : GridDirichlet (walkSeq S n mw hmw hC) hM hR ΩD) [Fact (S.IsWide ΩD)] {RW RX KΓ : ℕ}
    (hsep : 27 * ((20 + 2 * RW) * (walkSeq S n mw hmw hC).L) ≤ (walkSeq S n mw hmw hC).R)
    (hKΓ : 11 * (walkSeq S n mw hmw hC).L + 2 * (RX + 10) ≤ KΓ)
    {G : GaugeGroup N} {𝔔 : DomFamily (S := walkSeq S n mw hmw hC) (hM := hM) (hR := hR) (N := N)}
    (h𝔔 : IsLocalDomains G 𝔔) {CU δU : ℝ} (hδU : 0 < δU) {I : Type}
    {ω : I → RWalk hD RW} {b : I → ℝ}
    {K : I → Quad (walkSeq S n mw hmw hC) N →
      (LBond (walkSeq S n mw hmw hC) → Mat) →L[ℂ] (LBond (walkSeq S n mw hmw hC) → Mat)}
    (hfam : IsWalkFamily G (dataKind (walkSeq S n mw hmw hC)) (dataKind (walkSeq S n mw hmw hC)) 𝔔 CU 0 δU ω b K)
    (hrad : ∀ ι, ∀ c ∈ (ω ι).cubes, c.2 = 0 ∨ c.2 = RX) (Sb : Set (Fin 4 × Site (nn (hS S) S.mT S.k n)))
    (q : Cube (walkSeq S n mw hmw hC) hM hR) (hq : (toDomainsDirichlet _ hM hR hD).InD q) (hqn : (q.1 : ℕ) = n)
    (x : ℝ) :
    let E := LBond (walkSeq S n mw hmw hC) → Mat
    let Sq := {c : LBond (walkSeq S n mw hmw hC) |
      (∃ b ∈ Sb, ((n, levelPoint S n b.2, b.1) : ℕ × Tor (ellT S.L S.mT) × Fin 4) = c.1) ∧ cm c ∈ enl q 0}
    let Iq := {ι : I | (ω ι).X ⊆ enl q KΓ}
    let F := fun Φ : Quad (walkSeq S n mw hmw hC) N => (restrBonds Sq).comp
      (((x : ℂ) • ContinuousLinearMap.id ℂ E + ∑' ι : Iq, K ι.1 Φ).comp (restrBonds Sq))
    let Mw : ℝ := ((walkSeq S n mw hmw hC).L : ℝ) ^ (walkSeq S n mw hmw hC).mM
    (∀ Φ, Admissible hD RW 𝔔 (enl q KΓ) Φ → Summable fun ι : Iq => K ι.1 Φ) ∧
    (∀ Φ Φ', Φ.EqOn Φ' (enl q KΓ) → F Φ = F Φ') ∧
    (∀ (U : Config N (SequenceAverages.N0 (walkSeq S n mw hmw hC)))
        (v : Form1 N (SequenceAverages.N0 (walkSeq S n mw hmw hC)) ×
          Form2 N (SequenceAverages.N0 (walkSeq S n mw hmw hC)) ×
          Form0 N (SequenceAverages.N0 (walkSeq S n mw hmw hC)) × Form1 N (SequenceAverages.N0 (walkSeq S n mw hmw hC)))
        {W : Type} [NormedAddCommGroup W] [NormedSpace ℂ W]
        (φ : W →L[ℂ] (Form1 N (SequenceAverages.N0 (walkSeq S n mw hmw hC)) ×
          Form2 N (SequenceAverages.N0 (walkSeq S n mw hmw hC)) ×
          Form0 N (SequenceAverages.N0 (walkSeq S n mw hmw hC)) ×
          Form1 N (SequenceAverages.N0 (walkSeq S n mw hmw hC)))),
      (∀ w, LieCQuad G (v + φ w)) → Admissible hD RW 𝔔 (enl q KΓ) (Quad.move U v) →
      AnalyticAt ℂ (fun w => F (Quad.move U (v + φ w))) 0) ∧
    (∀ Φ (u : Site (SequenceAverages.N0 (walkSeq S n mw hmw hC)) → (Matrix (Fin N) (Fin N) ℂ)ˣ),
      (∀ x, u x ∈ G.complexified) → Admissible hD RW 𝔔 (enl q KΓ) Φ →
      Admissible hD RW 𝔔 (enl q KΓ) (Φ.gauge u) → ∀ f,
        F (Φ.gauge u) ((dataKind (walkSeq S n mw hmw hC)).act u f) =
          (dataKind (walkSeq S n mw hmw hC)).act u (F Φ f)) ∧
    (Sq.Nonempty → ∀ ι, ι ∉ Iq → ∀ Φ, Admissible hD RW 𝔔 (ω ι).X Φ → ∀ c ∈ Sq, ∀ c' ∈ Sq, ∀ Z,
      ‖entry (K ι Φ) c c' Z‖ ≤ b ι * Real.exp (-(11 * δU * Mw)) *
        Real.exp (-(δU / 2 * (ω ι).dist (cm c) (cm c'))) * ‖Z‖) ∧
    ∀ Φ, Admissible hD RW 𝔔 Set.univ Φ →
      ∀ Kop : (LBond (oldSeq S n) → Mat) →L[ℂ] (LBond (oldSeq S n) → Mat), IsWalkExpansion K Φ Kop →
      let Aq := (restrBonds Sq).comp (((x : ℂ) • restrS (N := N) S n Sb + Kop).comp (restrBonds Sq))
      ∀ c ∈ Sq, ∀ c' ∈ Sq, ∀ Z, ‖entry Aq c c' Z - entry (F Φ) c c' Z‖ ≤
        countND RW * CU * Real.exp (-(11 * δU * Mw)) *
          Real.exp (-(δU / 2 * (walkSeq S n mw hmw hC).dF (cm c) (cm c'))) * ‖Z‖ := by
  intro E Sq Iq F Mw
  have hRM : (walkSeq S n mw hmw hC).L ≤ (walkSeq S n mw hmw hC).R * (walkSeq S n mw hmw hC).L ^
      (walkSeq S n mw hmw hC).mM := L_le_RM hR
  have hlongd : ∀ ι, ι ∉ Iq → ∀ {y y'}, y ∈ enl q 0 → y' ∈ enl q 0 → 22 * Mw ≤ (ω ι).dist y y' :=
    fun ι hι y y' hy hy' => uf_long S mw hmw hC hD hsep hKΓ (ω ι) (hrad ι) q hq hqn hι hy hy'
  refine ⟨fun Φ hΦ => trunc_summable hRM hδU.le hfam Iq (enl q KΓ) (fun ι h => h) Φ hΦ,
    fun Φ Φ' h => unitF_local hfam (enl q KΓ) Sq x Φ Φ' h,
    fun U v W _ _ φ hv hΦ => unitF_analytic hRM hδU.le hfam h𝔔 (enl q KΓ) Sq x U v φ hv hΦ,
    fun Φ u hu hΦ hΦu f => unitF_cov hRM hδU.le hfam (enl q KΓ) Sq x Φ u hu hΦ hΦu f, ?_, ?_⟩
  · -- `eq:unit-long-terms`
    intro _ ι hι Φ hΦ c hc c' hc' Z
    have h1 := entry_le_of_family hRM hfam ι Φ hΦ c c' Z
    rw [zpow_zero, mul_one] at h1
    have hl := hlongd ι hι hc.2 hc'.2
    have hb := hfam.b_nonneg ι
    have hexp' : Real.exp (-(δU * (ω ι).dist (cm c) (cm c'))) ≤
        Real.exp (-(11 * δU * Mw)) * Real.exp (-(δU / 2 * (ω ι).dist (cm c) (cm c'))) := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have e1 := mul_le_mul_of_nonneg_left hl hδU.le
      linarith only [e1]
    calc ‖entry (K ι Φ) c c' Z‖ ≤ b ι * Real.exp (-(δU * (ω ι).dist (cm c) (cm c'))) * ‖Z‖ := h1
      _ ≤ b ι * (Real.exp (-(11 * δU * Mw)) * Real.exp (-(δU / 2 * (ω ι).dist (cm c) (cm c')))) * ‖Z‖ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp' hb) (norm_nonneg Z)
      _ = _ := by ring
  · -- `eq:unit-truncation`
    intro Φ hΦ Kop hexp Aq c hc c' hc' Z
    have hRf := restrS_single (N := N) S n Sb hc'.1 Z
    have hdiff := entry_diff_trunc Sq {c | cm c ∈ enl q 0} (restrS S n Sb) Kop (∑' ι : Iq, K ι.1 Φ) (x : ℂ) hc hc'
      hc.2 hc'.2 Z hRf
    have hCU0 : 0 ≤ CU := by
      have h := hfam.majorant q 0 ∅ (fun ι h => absurd h (Finset.notMem_empty ι))
      rwa [Finset.sum_empty] at h
    have htr := trunc_entry_le_gen (hD := hD) hsep hδU.le hCU0 hfam Iq Φ hΦ Kop hexp c c' hc.2 hc'.2
      (fun ι hι => hlongd ι hι hc.2 hc'.2) Z
    rw [zpow_zero, mul_one] at htr
    show ‖entry Aq c c' Z - entry (F Φ) c c' Z‖ ≤ _
    rw [show entry Aq c c' Z - entry (F Φ) c c' Z = _ from hdiff]
    exact htr

end WalkFamilies
end CoreLean

end
