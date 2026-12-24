module

public import CoreLean.LocalUnitsExpansions

@[expose] public section

/-! # `lem:local-units`(ii) for one sequence

The six local factors `D_𝐔h²_□`, `D^*_𝐔h²_□`, `Q'h²_□`, `Qh²_□`, `Q'^*h²_□`, `Q^*h̄²_□` with the walks `(□)` form families
on `𝔔_u = Qu c_cube` (`Dfac_family`, `Dsfac_family`, `Qpfac_family`, `Qfac_family`, `Qpsfac_family`, `Qsbfac_family`),
with the inputs of these theorems at the pairs of `𝔔_u(□)` from the smallness on `□̃⁹`: the cone conditions
(`ConeHyp`, `qgood_pts_of_cone`, `layer_cone`), the doubling of the transports (`Wf_double_small`), the kernel bound of
`Q` (`hQb_of_small`); with one constant `C_lf` above the six (`IsWalkFamily.mono_B`); and they are expansions of the six
operators on the inputs supported in `Ω_D` (`local_factor_expansions`). -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SFBounds WalkBridge SequenceOperators WalkLocal PartitionUnity SmallFieldBlocks
  ConcretePairing BlockFormDirichlet.LayerBump

variable {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}
variable {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD)
variable {N : ℕ} [NeZero N]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

omit [NeZero N] in
/-- The cone conditions are empty at the level `0`. -/
lemma qgood1_level_zero (U : Config N (SequenceAverages.N0 S)) (κ : Fin 4) :
    ∀ (n : ℕ) (y : Site (MultiscaleAverages.nn (hS S) S.mT S.k n)), n = 0 → SFCov.QGood1 (hS S) S.mT S.k U n κ y := by
  rintro n y rfl
  trivial

omit [NeZero N] in
/-- **The cone conditions at the points of `𝐁` in `□̃⁴`** from `ConeHyp` (`near_facts`). -/
lemma qgood_pts_of_cone {q : Cube S hM hR} (hq : (toDomainsDirichlet S hM hR hD).InD q)
    {U : Config N (SequenceAverages.N0 S)} (hQG : ConeHyp q U) {y : Site (SequenceAverages.N0 S)}
    (hy : y ∈ SmallFieldBlocks.detB S.toDomSeq) (hy4 : y ∈ enl q 4) :
    SFCov.QGood1 (hS S) S.mT S.k U (S.toDomSeq.sc y) 0 (crd S (S.toDomSeq.sc y) (S.ef y)) := by
  obtain ⟨hsc, -, hb0, hb1⟩ := near_facts hD hq hy hy4
  rcases Nat.eq_zero_or_pos (S.toDomSeq.sc y) with h0 | h1
  · exact qgood1_level_zero U 0 _ _ h0
  · exact hQG _ h1 (Blocks.DomSeq.sc_le _ _) hsc 0 _ hb0 hb1

/-- **`lem:local-units`(ii)** for one sequence, at the rate `δ`, with a constant `C_lf` above the constants of the six
families. -/
theorem local_units_ii (RW : ℕ) {G : GaugeGroup N} (hG : G.LieInput) {β δ : ℝ} (hδ : 0 ≤ δ)
    (hn : ∀ l, 4 * hS S + 4 ≤ MultiscaleAverages.nn (hS S) S.mT S.k l)
    (hRM18 : 18 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ)) (hR1 : 1 ≤ S.R * S.L ^ S.mM) (hmM : 2 ≤ S.mM)
    {C1 : ℝ} (hC10 : 0 ≤ C1) (hC1 : ∀ x y, |prof x - prof y| ≤ C1 * |x - y|) {cq cQ cW : ℝ}
    (hcq : ∀ (T : SeqDom), hS T = hS S → (∀ l, 4 * hS T + 4 ≤ MultiscaleAverages.nn (hS T) T.mT T.k l) →
      ∀ (n : ℕ), n ≤ T.k →
      ∀ {j : ℕ} {Q : Set (Site (SequenceAverages.N0 T))} {U0 : Config N (SequenceAverages.N0 T)}
        {B : Form1 N (SequenceAverages.N0 T)} {α α₁ : ℝ}, 0 ≤ α → 0 ≤ α₁ → α + α₁ ≤ cq → n ≤ j + 1 →
      RetainedUnit.SmallWith G T j Q U0 B α α₁ → ∀ U : Config N (SequenceAverages.N0 T),
      (∀ μ x, x ∈ Q → x + unit _ μ ∈ Q → U μ x = AverageHolo.moveC U0 B μ x) →
      ∀ (μ : Fin 4) (y : Site (MultiscaleAverages.nn (hS T) T.mT T.k n)), RetainedUnit.blockN T n y ⊆ Q →
        RetainedUnit.blockN T n (y + unit _ μ) ⊆ Q → SFCov.QGood1 (hS T) T.mT T.k U n μ y)
    (hcQ : ∀ (T : SeqDom), hS T = hS S → (∀ l, 4 * hS T + 4 ≤ MultiscaleAverages.nn (hS T) T.mT T.k l) →
      ∀ {j : ℕ} {y : Site (SequenceAverages.N0 T)} {μ : Fin 4}, (j, y, μ) ∈ QB T →
      ∀ {j' : ℕ} {Q : Set (Site (SequenceAverages.N0 T))} {U0 : Config N (SequenceAverages.N0 T)}
        {B : Form1 N (SequenceAverages.N0 T)} {α α₁ : ℝ}, 0 ≤ α → 0 ≤ α₁ → α + α₁ ≤ cQ → j ≤ j' + 1 →
      RetainedUnit.SmallWith G T j' Q U0 B α α₁ → ∀ U : Config N (SequenceAverages.N0 T),
      (∀ μ x, x ∈ Q → x + unit _ μ ∈ Q → U μ x = AverageHolo.moveC U0 B μ x) →
      (∀ x, dist (T.ef x) (T.ef y) ≤ 2 * sp T.L T.k j → x ∈ Q) → ∀ A : Form1 N (SequenceAverages.N0 T),
      ‖Qat T U A (j, y, μ)‖ ≤ 2 * (((T.L : ℝ) ^ j) ^ 4)⁻¹ * ∑ b ∈ Bq T j y μ, ‖A b.2 b.1‖)
    (hcW : ∀ (T : SeqDom), hS T = hS S → (∀ l, 4 * hS T + 4 ≤ MultiscaleAverages.nn (hS T) T.mT T.k l) →
      ∀ {j : ℕ} {Q : Set (Site (SequenceAverages.N0 T))} {U0 : Config N (SequenceAverages.N0 T)}
        {B : Form1 N (SequenceAverages.N0 T)} {α α₁ : ℝ}, 0 ≤ α → 0 ≤ α₁ → α + α₁ ≤ cW →
      RetainedUnit.SmallWith G T j Q U0 B α α₁ → ∀ U : Config N (SequenceAverages.N0 T),
      (∀ μ x, x ∈ Q → x + unit _ μ ∈ Q → U μ x = AverageHolo.moveC U0 B μ x) →
      ∀ y ∈ SmallFieldBlocks.detB T.toDomSeq, T.toDomSeq.sc y ≤ j + 1 →
      (∀ z, Blocks.dinf z y ≤ T.L ^ T.toDomSeq.sc y → z ∈ Q) →
      ∀ (x : Site (SequenceAverages.N0 T)) (Z : Mat),
        ‖Ad (Wf T U y x) Z‖ ≤ 2 * ‖Z‖ ∧ ‖Ad (Wf T U y x)⁻¹ Z‖ ≤ 2 * ‖Z‖)
    {ccube : ℝ} (hc4 : ccube ≤ cq) (hc5 : ccube ≤ cQ) (hc6 : ccube ≤ cW) (hc7 : ccube ≤ 1 / 4) {Clf : ℝ}
    (hClf : 1 + 2 * (776 * max C1 3 * S.L + 3) ≤ Clf ∧
      Real.exp (δ * (4 * S.L * (S.L + 2))) * (4 * (2 + 2 * (776 * max C1 3 * S.L + 3))) ≤ Clf ∧ 2 ≤ Clf ∧
      Real.exp (δ * (16 * S.L + 4)) * (16 * (S.L : ℝ) ^ 2) ≤ Clf ∧
      Real.exp (δ * (16 * S.L + 4)) * (48 * (N : ℝ)) ≤ Clf)
    (ω : {q : Cube S hM hR // (toDomainsDirichlet S hM hR hD).InD q} → RWalk hD RW)
    (hω : ∀ q, (ω q).cubes = [(q.1, 0)]) :
    let 𝔔 := Qu (hM := hM) (hR := hR) (N := N) G ccube
    let D := {q : Cube S hM hR // (toDomainsDirichlet S hM hR hD).InD q}
    let h2 := fun (q : Cube S hM hR) (x : Site (SequenceAverages.N0 S)) => hWDir S hM hR hD q x ^ 2
    let hbar2 := fun (q : Cube S hM hR) (c : SequenceIndex.LBond S) =>
      (((hWDir S hM hR hD q (initialFine S c)) ^ 2 : ℝ) : ℂ)
    let a := PairConcrete.aC S
    let inN : (Matrix (Fin N) (Fin N) ℂ)ˣ → Prop := fun _ => True
    let lg : (Matrix (Fin N) (Fin N) ℂ)ˣ → Mat := fun W => LogM (W : Mat)
    (∃ b : D → ℝ, IsWalkFamily G (fieldKind β) sourceKind1 𝔔 Clf 0 δ ω b
        (fun q Φ => LinearMap.toContinuousLinearMap (D0L a Φ.U ∘ₗ hmulL (h2 q.1))) ∧
      ∀ Φ, Admissible hD RW 𝔔 Set.univ Φ →
        IsWalkExpansionOn (fieldKind β) (S.ef ⁻¹' ΩD)
          (fun (q : D) Φ => LinearMap.toContinuousLinearMap (D0L a Φ.U ∘ₗ hmulL (h2 q.1))) Φ
          (LinearMap.toContinuousLinearMap (D0L a Φ.U))) ∧
    (∃ b : D → ℝ, IsWalkFamily G (fieldKind1 β) sourceKind 𝔔 Clf 0 δ ω b
        (fun q Φ => LinearMap.toContinuousLinearMap (Ds1L a Φ.U ∘ₗ HL (h2 q.1))) ∧
      ∀ Φ, Admissible hD RW 𝔔 Set.univ Φ →
        IsWalkExpansionOn (fieldKind1 β) (S.ef ⁻¹' ΩD)
          (fun (q : D) Φ => LinearMap.toContinuousLinearMap (Ds1L a Φ.U ∘ₗ HL (h2 q.1))) Φ
          (LinearMap.toContinuousLinearMap (Ds1L a Φ.U))) ∧
    (∃ b : D → ℝ, IsWalkFamily G (fieldKind β) pointDataKind 𝔔 Clf 1 δ ω b
        (fun q Φ => LinearMap.toContinuousLinearMap (Qd S Φ.U * hmulL (h2 q.1))) ∧
      ∀ Φ, Admissible hD RW 𝔔 Set.univ Φ →
        IsWalkExpansionOn (fieldKind β) (S.ef ⁻¹' ΩD)
          (fun (q : D) Φ => LinearMap.toContinuousLinearMap (Qd S Φ.U * hmulL (h2 q.1))) Φ
          (LinearMap.toContinuousLinearMap (Qd S Φ.U))) ∧
    (∃ b : D → ℝ, IsWalkFamily G (fieldKind1 β) (dataKind S) 𝔔 Clf 1 δ ω b
        (fun q Φ => LinearMap.toContinuousLinearMap (Qseq S inN lg Φ.U ∘ₗ HL (h2 q.1))) ∧
      ∀ Φ, Admissible hD RW 𝔔 Set.univ Φ →
        IsWalkExpansionOn (fieldKind1 β) (S.ef ⁻¹' ΩD)
          (fun (q : D) Φ => LinearMap.toContinuousLinearMap (Qseq S inN lg Φ.U ∘ₗ HL (h2 q.1))) Φ
          (LinearMap.toContinuousLinearMap (Qseq S inN lg Φ.U))) ∧
    (∃ b : D → ℝ, IsWalkFamily G pointDataKind sourceKind 𝔔 Clf 0 δ ω b
        (fun q Φ => LinearMap.toContinuousLinearMap (Qsd S Φ.U * hmulL (h2 q.1))) ∧
      ∀ Φ, Admissible hD RW 𝔔 Set.univ Φ →
        IsWalkExpansionOn pointDataKind (S.ef ⁻¹' ΩD)
          (fun (q : D) Φ => LinearMap.toContinuousLinearMap (Qsd S Φ.U * hmulL (h2 q.1))) Φ
          (LinearMap.toContinuousLinearMap (Qsd S Φ.U))) ∧
    (∃ b : D → ℝ, IsWalkFamily G (dataKind S) sourceKind1 𝔔 Clf 0 δ ω b
        (fun q Φ => LinearMap.toContinuousLinearMap (QseqStar S inN lg Φ.U ∘ₗ mulW (hbar2 q.1))) ∧
      ∀ Φ, Admissible hD RW 𝔔 Set.univ Φ →
        IsWalkExpansionOn (dataKind S) (S.ef ⁻¹' ΩD)
          (fun (q : D) Φ => LinearMap.toContinuousLinearMap (QseqStar S inN lg Φ.U ∘ₗ mulW (hbar2 q.1)))
          Φ (LinearMap.toContinuousLinearMap (QseqStar S inN lg Φ.U))) := by
  intro 𝔔 D h2 hbar2 a inN lg
  obtain ⟨hC1f, hC2f, hC3f, hC4f, hC5f⟩ := hClf
  have hRM2 : 2 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) := by
    have : (0 : ℝ) ≤ S.L := Nat.cast_nonneg _
    linarith
  -- the inputs at the pairs of `𝔔_u(□)`
  have hcone : ∀ (q : D) (Φ : Quad S N), Φ ∈ QSmall G ccube 9 q.1 → ConeHyp q.1 Φ.U := by
    intro q Φ hΦ
    obtain ⟨α, α₁, hα, hα₁, hlt, hcfg⟩ := hΦ
    exact coneHyp_of_smallCfg hcq hn q.1 hα hα₁ (hlt.le.trans hc4) hcfg
  have hQGp : ∀ (q : D) (Φ : Quad S N), Φ ∈ QSmall G ccube 9 q.1 → ∀ y (hy : y ∈ SmallFieldBlocks.detB S.toDomSeq),
      y ∈ enl q.1 4 → SFCov.QGood1 (hS S) S.mT S.k Φ.U (S.toDomSeq.sc y) 0 (crd S (S.toDomSeq.sc y) (S.ef y)) :=
    fun q Φ hΦ y hy hy4 => qgood_pts_of_cone hD q.2 (hcone q Φ hΦ) hy hy4
  have hQGl : ∀ (q : D) (Φ : Quad S N), Φ ∈ QSmall G ccube 9 q.1 → ∀ c : SequenceIndex.LBond S,
      (WalkLocal.layerInitialCenter c).1 ∈ enl q.1 4 →
      SFCov.QGood1 (hS S) S.mT S.k Φ.U c.1.1 c.1.2.2 (crd S c.1.1 c.1.2.1) :=
    fun q Φ hΦ c hc => layer_cone hD q.2 hRM2 hmM Φ.U (hcone q Φ hΦ) c hc
  have hQb : ∀ (q : D) (Φ : Quad S N), Φ ∈ QSmall G ccube 9 q.1 → ∀ c : SequenceIndex.LBond S,
      (WalkLocal.layerInitialCenter c).1 ∈ enl q.1 4 → ∀ A : Form1 N (SequenceAverages.N0 S),
      ‖SFBounds.Qat S Φ.U A (rowIndex S c)‖ ≤
        2 * (((S.L : ℝ) ^ c.scale) ^ 4)⁻¹ * ∑ b ∈ SFBounds.Bq S c.scale (initialFine S c) c.1.2.2, ‖A b.2 b.1‖ := by
    intro q Φ hΦ
    obtain ⟨α, α₁, hα, hα₁, hlt, hcfg⟩ := hΦ
    exact hQb_of_small hD hcQ hn q.2 hRM2 hmM hα hα₁ (hlt.le.trans hc5) hcfg
  have hW2 : ∀ (q : D) (Φ : Quad S N), Φ ∈ QSmall G ccube 9 q.1 → ∀ y ∈ SmallFieldBlocks.detB S.toDomSeq,
      y ∈ enl q.1 4 → ∀ x (Z : Mat), ‖Ad (SFBounds.Wf S Φ.U y x) Z‖ ≤ 2 * ‖Z‖ ∧
        ‖Ad (SFBounds.Wf S Φ.U y x)⁻¹ Z‖ ≤ 2 * ‖Z‖ := by
    intro q Φ hΦ y hy hy4 x Z
    obtain ⟨α, α₁, hα, hα₁, hlt, U0, B, hUB, hSW⟩ := hΦ
    obtain ⟨hsc, hball, -, -⟩ := near_facts hD q.2 hy hy4
    exact hcW S rfl hn hα hα₁ (hlt.le.trans hc6) hSW Φ.U hUB y hy hsc hball x Z
  have hexp := fun Φ : Quad S N => local_factor_expansions (N := N) hD β Φ
  refine ⟨⟨fun _ => 1 + 2 * (776 * max C1 3 * S.L + 3),
      IsWalkFamily.mono_B hD (Dfac_family hD RW 𝔔 β hC10 hC1 hδ ω hω) hC1f, fun Φ _ => (hexp Φ).1⟩,
    ⟨_, IsWalkFamily.mono_B hD (Dsfac_family hD RW hc7 β hC10 hC1 hδ ω hω) hC2f, fun Φ _ => (hexp Φ).2.1⟩,
    ⟨_, IsWalkFamily.mono_B hD (Qpfac_family hD RW β hδ hn ω hω
      (fun q Φ hΦ y hy hy4 x Z => (hW2 q Φ hΦ y hy hy4 x Z).1) hQGp) hC3f, fun Φ _ => (hexp Φ).2.2.1⟩,
    ⟨_, IsWalkFamily.mono_B hD (Qfac_family hD RW β hδ hn hRM18 hR1 hmM ω hω hQb hQGl) hC4f,
      fun Φ _ => (hexp Φ).2.2.2.1⟩,
    ⟨_, IsWalkFamily.mono_B hD (Qpsfac_family hD RW hδ hn ω hω
      (fun q Φ hΦ y hy hy4 x Z => (hW2 q Φ hΦ y hy hy4 x Z).2) hQGp) hC3f, fun Φ _ => (hexp Φ).2.2.2.2.1⟩,
    ⟨_, IsWalkFamily.mono_B hD (Qsbfac_family hD RW hδ hn hRM18 hR1 hmM ω hω hQb hQGl) hC5f,
      fun Φ _ => (hexp Φ).2.2.2.2.2⟩⟩

end WalkFamilies
end CoreLean

end
