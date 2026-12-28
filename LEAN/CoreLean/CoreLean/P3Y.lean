module

public import CoreLean.AveragingCut
public import CoreLean.SBW64
public import CoreLean.MW4c0
public import CoreLean.MW4c2a

@[expose] public section

/-! # The family of `Y = QGQ^*` on one sequence (for `thm:unit-lattice`(v))

The family of `Y` of `lem:block-walks`(i) (`block_walks_family`, `block_walks_expansion`) from the families of `Qh²`,
`Q^*h̄²` (`lem:local-units`(ii), on `𝔔_u(c_L)` at the rate `δ₁/4`) and of `G` (`thm:walk-structure` with `R_W = 2`, on
`𝔔_w(c_w)` at the rate `δ_sf/2^{17}`), on `𝔔_u(c_cube)`, `c_cube ≤ c_L, c_w`, at the rate `δ₀/16`, `δ₀ ≤ δ₁`,
`δ₀/4 ≤ δ_sf/2^{17}`: the walks have the radii at most `2`, the terms depend on `𝐔` only, and the family is an expansion of
`yop` at the quadruples admissible for `𝔔_u(c_cube)` whose configuration is as in `thm:walks` with `a_w ≤ a_{w,1}`. This is
the part of the proof of `mw_perS3` which builds the family of `Y`.
* `y_family_perS`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkBridge WalkLocal PartitionUnity SequenceOperators
  CompressedInverse ConcretePairing

variable {N : ℕ} [NeZero N]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- **The family of `Y` on one sequence.** -/
theorem y_family_perS {G : GaugeGroup N} (hG : G.LieInput) {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM}
    {hR : 12 * S.L ≤ S.R} {RW : ℕ} (hRW2 : 2 ≤ RW) (hsep : 27 * ((20 + 2 * RW) * S.L) ≤ S.R)
    {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD) [Fact (S.IsWide ΩD)]
    {β ccube cL cw₁ aw aw₁ Clf Bw δ₀ δ₁ δsf : ℝ} (hClf : 0 ≤ Clf) (hBw : 0 ≤ Bw) (hδ₀ : 0 < δ₀)
    (hc1 : ccube ≤ cw₁) (hc3 : ccube ≤ cL) (ha1 : aw ≤ aw₁) (hδQ : δ₀ ≤ δ₁) (hδG : δ₀ / 4 ≤ δsf / 2 ^ 17)
    (hBr4 : (S.toContSeq).r1 (1 / 4) (δ₀ / 4) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (hBr8 : (S.toContSeq).r1 (1 / 4) (δ₀ / 8) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (hBlog : 4 * Real.log S.L ≤ δ₀ / 8 * ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    {bQ bQs : DCube hD → ℝ}
    {KQ : DCube hD → Quad S N → Form1 N (SequenceAverages.N0 S) →L[ℂ] (LBond S → Mat)}
    {KQs : DCube hD → Quad S N → (LBond S → Mat) →L[ℂ] Form1 N (SequenceAverages.N0 S)}
    (hQf : IsWalkFamily G (fieldKind1 β) (dataKind S) (Qu (hM := hM) (hR := hR) (N := N) G cL) Clf 1 (δ₁ / 4)
      (walkZ hD RW) bQ KQ)
    (hQU : ∀ q (Φ Φ' : Quad S N), Φ.U = Φ'.U → KQ q Φ = KQ q Φ')
    (eQ : ∀ Φ : Quad S N, Admissible hD RW (Qu (hM := hM) (hR := hR) (N := N) G cL) Set.univ Φ →
      IsWalkExpansion KQ Φ ((LinearMap.toContinuousLinearMap (Qseq S (fun _ => True) (fun W => LogM (W : Mat)) Φ.U)).comp (sigF1 N hD)))
    (hQsf : IsWalkFamily G (dataKind S) sourceKind1 (Qu (hM := hM) (hR := hR) (N := N) G cL) Clf 0 (δ₁ / 4)
      (walkZ hD RW) bQs KQs)
    (hQsU : ∀ q (Φ Φ' : Quad S N), Φ.U = Φ'.U → KQs q Φ = KQs q Φ')
    (eQs : ∀ Φ : Quad S N, Admissible hD RW (Qu (hM := hM) (hR := hR) (N := N) G cL) Set.univ Φ →
      IsWalkExpansion KQs Φ ((LinearMap.toContinuousLinearMap
        (QseqStar S (fun _ => True) (fun W => LogM (W : Mat)) Φ.U)).comp (sigDat N hD)))
    {IG : Type} {ωG : IG → RWalk hD 2} {bG : IG → ℝ}
    {KG : IG → Quad S N → Form1 N (SequenceAverages.N0 S) →L[ℂ] Form1 N (SequenceAverages.N0 S)}
    (hGf : IsWalkFamily G sourceKind1 (fieldKind1 β) (Qw (hM := hM) (hR := hR) (N := N) G cw₁) (2 * Bw) 1
      (δsf / 2 ^ 17) ωG bG KG)
    (eG : ∀ Φ : Quad S N, Admissible hD 2 (Qw (hM := hM) (hR := hR) (N := N) G cw₁) Set.univ Φ →
      WalkConfig G S ΩD aw₁ Φ.U →
      IsWalkExpansion KG Φ (LinearMap.toContinuousLinearMap (SFBounds.GsD S hG (fun _ => True)
        (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) Φ.U 1 (S.ef ⁻¹' ΩD)
        (PairConcrete.aC_ne S)))) :
    let ωY := tripleWalk (walkZ hD RW) (fun ι => (ωG ι).lift hRW2) (walkZ hD RW)
    let KY := fun (t : TripleIdx (walkZ hD RW) (fun ι => (ωG ι).lift hRW2) (walkZ hD RW)) (Φ : Quad S N) =>
      (KQ t.1.1 Φ).comp ((KG t.1.2.1 Φ.reset).comp (KQs t.1.2.2 Φ))
    ∃ bY : TripleIdx (walkZ hD RW) (fun ι => (ωG ι).lift hRW2) (walkZ hD RW) → ℝ,
      IsWalkFamily G (dataKind S) (dataKind S) (Qu (hM := hM) (hR := hR) (N := N) G ccube)
        ((S.toContSeq).c1 (1 / 4) (δ₀ / 8) * (S.toContSeq).c1 (1 / 4) (δ₀ / 4) * S.L * countN2 S.L RW ^ 2 *
          Clf ^ 2 * (2 * Bw)) 2 (δ₀ / 16) ωY bY KY ∧
      (∀ ι, ∀ c ∈ (ωY ι).cubes, c.2 ≤ 2) ∧ (∀ ι (Φ Φ' : Quad S N), Φ.U = Φ'.U → KY ι Φ = KY ι Φ') ∧
      (∀ Φ : Quad S N, Admissible hD RW (Qu (hM := hM) (hR := hR) (N := N) G ccube) Set.univ Φ →
        WalkConfig G S ΩD aw Φ.U →
        IsWalkExpansion KY Φ (yop S hG (S.ef ⁻¹' ΩD) Φ.U)) := by
  intro ωY KY
  have suL : ∀ q r Φ, Φ ∈ Qu (hM := hM) (hR := hR) (N := N) G ccube q r →
      Φ ∈ Qu (hM := hM) (hR := hR) (N := N) G cL q r := fun q r Φ h => Qu_mono' G hc3 q r h
  have suw : ∀ q r Φ, Φ ∈ Qu (hM := hM) (hR := hR) (N := N) G ccube q r →
      Φ ∈ Qw (hM := hM) (hR := hR) (N := N) G cw₁ q r := fun q r Φ h => Qu_sub_Qw G hc1 q r h
  have fk1 := fieldKind1_isBlockNorm (N := N) (S := S) β
  have sk1 := sourceKind1_isBlockNorm (N := N) (S := S)
  have dk := dataKind_isBlockNorm (N := N) S (L_le_RM hR)
  have h0 : (0 : Mat) ∈ G.lieC := (GaugeGroup.mem_lieCSubmodule hG).1 (zero_mem _)
  have hδ4 : δ₀ / 4 ≤ δ₁ / 4 := div_le_div_of_nonneg_right hδQ (by norm_num)
  have hQu := (hQf.mono_dom suL).mono_rate fk1.nonneg hδ4
  have hQsu := (hQsf.mono_dom suL).mono_rate dk.nonneg hδ4
  have hGu := (((hGf.reset (Qw_reset G cw₁) h0).lift hRW2).mono_dom suw).mono_rate sk1.nonneg hδG
  have hadmG : ∀ Φ : Quad S N, Admissible hD RW (Qu (hM := hM) (hR := hR) (N := N) G ccube) Set.univ Φ →
      Admissible hD 2 (Qw (hM := hM) (hR := hR) (N := N) G cw₁) Set.univ Φ.reset := fun Φ hΦ =>
    Admissible.down hRW2 (fun q r hq hr hX => Qw_reset G cw₁ q r Φ (suw q r Φ (hΦ q r hq hr hX)))
  obtain ⟨bY, hYf⟩ := block_walks_family (hD := hD) hsep hδ₀ hBr4 hBr8 hBlog hQu hGu hQsu
  have hradY : ∀ t, ∀ c ∈ (tripleWalk (walkZ hD RW) (fun ι => (ωG ι).lift hRW2) (walkZ hD RW) t).cubes,
      c.2 ≤ 2 := by
    intro t c hc
    rw [tripleWalk_cubes] at hc
    rcases List.mem_append.mp hc with hc | hc
    · rcases List.mem_append.mp hc with hc | hc
      · rw [walkZ_cubes, List.mem_singleton] at hc
        rw [hc]
        exact Nat.zero_le _
      · exact lift_radius hRW2 ωG _ c hc
    · rw [walkZ_cubes, List.mem_singleton] at hc
      rw [hc]
      exact Nat.zero_le _
  refine ⟨bY, hYf, hradY, fun t Φ Φ' h => ?_, fun Φ hΦ hWC => ?_⟩
  · show (KQ t.1.1 Φ).comp ((KG t.1.2.1 Φ.reset).comp (KQs t.1.2.2 Φ)) =
      (KQ t.1.1 Φ').comp ((KG t.1.2.1 Φ'.reset).comp (KQs t.1.2.2 Φ'))
    rw [hQU _ _ _ h, reset_U KG _ _ _ h, hQsU _ _ _ h]
  · exact IsWalkExpansion.of_eq (block_walks_expansion (hD := hD) hsep hδ₀ hBr4 hBr8 hBlog hQu hGu hQsu
      Φ _ _ _ hΦ (eQ Φ (hΦ.of_sub suL)) (IsWalkExpansion.reset (eG Φ.reset (hadmG Φ hΦ) (walkConfig_mono ha1 hWC)))
      (eQs Φ (hΦ.of_sub suL)))
      (Eq.trans (qgq_sig hG hD _ _ (cinv_piF1_supp hG _) Φ.U) (ContinuousLinearMap.ext fun _ => rfl))

end WalkFamilies
end CoreLean

end
