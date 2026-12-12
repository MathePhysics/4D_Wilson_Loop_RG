import CoreLean.US15e2

/-! # `lem:unit-second-entry`, US15f1: monotonicity in `c_cube`, `c_E`, `a_w`

The local domains `𝔔_Y`, `𝔔_X` are increasing in `c_cube` and `c_E` (`QY_mono_c`, `QXT_mono`), the frames at a smaller
`c_cube` follow (`FrameProviderD.mono`), and the outputs of `use_mw_X` at `(c⁰_cube, c⁰_E, a⁰_w)` give those at smaller
numbers (`hX_mono`): the statement takes `c_cube`, `c_E`, `a_w` below thresholds, the lemmata of the proof are applied at
the thresholds.
* `QY_mono_c`, `QXT_mono`, `FrameProviderD.mono`, `hX_mono`. -/

open scoped Matrix.Norms.L2Operator


noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkLocal SFBounds BlockFormDirichlet WalkBridge PartitionUnity
  SequenceOperators CompressedInverse RetainedUnit ConcretePairing MultiscaleAverages RetainedGauge SmallFieldBlocks

open scoped Classical
open PairConcrete

variable {N : ℕ} [NeZero N]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

variable {S : SeqDom} {n : ℕ}

local notation "Fm" => Form1 N (nn (hS S) S.mT S.k n)
local notation "Dat" => (LBond (oldSeq S n) → Mat)
local notation "Cc" => {c : Fin 4 × Site (nn (hS S) S.mT S.k (n + 1)) // c ∈ cO S n}

variable (mw : ℕ) (hmw : mw ≤ (oldSeq S n).mM) (hC : RetainedBaseCells (oldSeq S n) mw)

local notation "T" => walkSeq S n mw hmw hC
local notation "E3" => (Form2 N (SequenceAverages.N0 T) × Form0 N (SequenceAverages.N0 T) ×
  Form1 N (SequenceAverages.N0 T))

omit [NeZero N] in
/-- **`𝔔_Y` is increasing in `c_cube`.** -/
lemma QY_mono_c {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R} (G : GaugeGroup N) {c c' cE : ℝ}
    (h : c ≤ c') (RX : ℕ) (q : Cube S hM hR) (r : ℕ) :
    QY (hM := hM) (hR := hR) (N := N) G c cE RX q r ⊆ QY (hM := hM) (hR := hR) (N := N) G c' cE RX q r := by
  intro Φ hΦ
  unfold QY at hΦ ⊢
  split_ifs at hΦ ⊢
  · exact ⟨qSmall_mono_c h hΦ.1, hΦ.2⟩
  · exact hΦ
  · exact hΦ

omit [NeZero N] in
/-- **`𝔔_X` is increasing in `c_cube` and `c_E`.** -/
lemma QXT_mono {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R} (G : GaugeGroup N) {c c' cE cE' : ℝ}
    (h : c ≤ c') (hE : cE ≤ cE') (RX : ℕ) (γ β : ℝ) (q : Cube S hM hR) (r : ℕ) :
    QXT (hM := hM) (hR := hR) (N := N) G c cE RX γ β q r ⊆ QXT (hM := hM) (hR := hR) (N := N) G c' cE' RX γ β q r :=
  fun _ hΦ => ⟨QY_mono_cE G hE RX q r (QY_mono_c G h RX q r hΦ.1), QvT_mono G h γ β q r hΦ.2⟩

omit [NeZero N] in
/-- **The frames at the cubes of `𝒟`** at a smaller `c_cube`. -/
lemma FrameProviderD.mono {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R} {G : GaugeGroup N}
    {ΩD : Set (Tor (ellT S.L S.mT))} {hD : GridDirichlet S hM hR ΩD} {c c' : ℝ} (h : c ≤ c')
    (hF : FrameProviderD G hD c') : FrameProviderD G hD c := fun q Φ hq hs => hF q Φ hq (qSmall_mono_c h hs)

/-- **The outputs of `use_mw_X` at smaller `c_cube`, `c_E`, `a_w`.** -/
theorem hX_mono {G : GaugeGroup N} (hG : G.LieInput) {hM : 12 ≤ (T).L ^ (T).mM} {hR : 12 * (T).L ≤ (T).R}
    (hD : GridDirichlet T hM hR (Set.univ : Set (Tor (ellT (T).L (T).mT)))) {RW RX : ℕ}
    (β : ℝ) {ccube cE γ γb δ₀ θΓ aw Clf Bw Cinv Cπ KC2 cc₀ cE₀ aw₀ : ℝ} (hc : ccube ≤ cc₀) (hcE : cE ≤ cE₀)
    (haw : aw ≤ aw₀)
    {bQ bQs : DCube hD → ℝ} {KQ : DCube hD → Quad T N → Form1 N (SequenceAverages.N0 T) →L[ℂ] (LBond T → Mat)}
    {KQs : DCube hD → Quad T N → (LBond T → Mat) →L[ℂ] Form1 N (SequenceAverages.N0 T)}
    (hX₀ :
    let δD := min (θΓ / 8) (δ₀ / 2 ^ 18 / 4)
    let N2 := countN2 (T).L RW
    let CXinv₀ := Cinv * (1 + ((T).toContSeq).c1 (1 / 4) (δD / 4))
    let CT₀ := ((T).toContSeq).c1 (1 / 4) (δD / 2 ^ 3) * ((T).toContSeq).c1 (1 / 4) (δ₀ / 2 ^ 18) * ((T).L : ℝ) ^ 3 * N2 ^ 2 * CXinv₀ * Clf * Cπ
    let CΔs := 48 * N * KC2 * cse T * ((T).L : ℝ) ^ 6 * ((T).toContSeq).c1 (1 / 4) (δD / 2 ^ 4) *
      Real.exp ((2 * (2 + 16 * ((T).L : ℝ)) + (4 + 16 * ((T).L : ℝ))) / 4)
    FamX hD RW G (QXT (hM := hM) (hR := hR) (N := N) G cc₀ cE₀ RX γ β) sourceKind1 sourceKind1 (CΔs * CT₀ * γ) (-2) (δD / 2 ^ 4 / 4) (fun Φ : Quad T N => Admissible hD RW (QXT (hM := hM) (hR := hR) (N := N) G cc₀ cE₀ RX γ β) Set.univ Φ ∧ WalkConfig G T Set.univ aw₀ Φ.U ∧ (∀ μ ν x, Φ.K ν μ x = -Φ.K μ ν x) ∧ ∀ x, Φ.ψ x ∈ G.lieC)
      (fun Φ => LinearMap.toContinuousLinearMap (delta2D hG (SeqDom.ef (walkSeq S n mw hmw hC) ⁻¹' (Set.univ : Set (Tor (ellT (walkSeq S n mw hmw hC).L (walkSeq S n mw hmw hC).mT)))) Φ)) ∧
    (∀ Φ, (fun Φ : Quad T N => Admissible hD RW (QXT (hM := hM) (hR := hR) (N := N) G cc₀ cE₀ RX γ β) Set.univ Φ ∧ WalkConfig G T Set.univ aw₀ Φ.U ∧ (∀ μ ν x, Φ.K ν μ x = -Φ.K μ ν x) ∧ ∀ x, Φ.ψ x ∈ G.lieC) Φ → dirichletG1 hG Set.univ Φ.U Φ.J = g1D hG (SeqDom.ef (walkSeq S n mw hmw hC) ⁻¹' (Set.univ : Set (Tor (ellT (walkSeq S n mw hmw hC).L (walkSeq S n mw hmw hC).mT)))) Φ) ∧
    (∀ Φ : Quad T N, Admissible hD RW (Qu (hM := hM) (hR := hR) (N := N) G cc₀) Set.univ Φ →
      IsWalkExpansion KQ Φ (LinearMap.toContinuousLinearMap (Qseq T (fun _ => True) (fun W => LogM (W : Mat)) Φ.U))) ∧
    IsWalkFamily G (fieldKind1 β) (dataKind T) (Qu (hM := hM) (hR := hR) (N := N) G cc₀) Clf 1 (δ₀ / 4)
      (walkZ hD RW) bQ KQ ∧
    (∀ Φ : Quad T N, Admissible hD RW (Qu (hM := hM) (hR := hR) (N := N) G cc₀) Set.univ Φ →
      IsWalkExpansion KQs Φ (LinearMap.toContinuousLinearMap
        (QseqStar T (fun _ => True) (fun W => LogM (W : Mat)) Φ.U))) ∧
    IsWalkFamily G (dataKind T) sourceKind1 (Qu (hM := hM) (hR := hR) (N := N) G cc₀) Clf 0 (δ₀ / 4)
      (walkZ hD RW) bQs KQs ∧
    (∃ (IGu : Type) (ωGu : IGu → RWalk hD RW) (bGu : IGu → ℝ) (KGu : IGu → Quad T N → Form1 N (SequenceAverages.N0 T) →L[ℂ] Form1 N (SequenceAverages.N0 T)),
      IsWalkFamily G sourceKind1 (fieldKind1 β) (Qu (hM := hM) (hR := hR) (N := N) G cc₀) (2 * Bw) 1 (δ₀ / 4)
        ωGu bGu KGu ∧
      ∀ Φ : Quad T N, Admissible hD RW (Qu (hM := hM) (hR := hR) (N := N) G cc₀) Set.univ Φ →
        WalkConfig G T Set.univ aw₀ Φ.U → IsWalkExpansion KGu Φ (LinearMap.toContinuousLinearMap (gvD hG Φ))) ∧
    ∃ (J : Type) (ωY : J → RWalk hD RW) (bY : J → ℝ) (KY : J → Quad T N → (LBond T → Mat) →L[ℂ] (LBond T → Mat)),
      (∀ j (Φ Φ' : Quad T N), Φ.U = Φ'.U → KY j Φ = KY j Φ') ∧
      (∀ j Φ (f : LBond T → Mat) (c : LBond T), cm c ∉ enl (ωY j).first.1 0 → KY j Φ f c = 0) ∧
      (∀ j, (ωY j).first.2 = RX) ∧
      IsWalkFamily G (dataKind T) (dataKind T) (QY (hM := hM) (hR := hR) (N := N) G cc₀ cE₀ RX) Cinv (-2) (θΓ / 8)
        ωY bY KY ∧
      ∀ Φ, Admissible hD RW (QY (hM := hM) (hR := hR) (N := N) G cc₀ cE₀ RX) Set.univ Φ →
        WalkConfig G T Set.univ aw₀ Φ.U → ∃ Inv : (LBond T → Mat) →L[ℂ] (LBond T → Mat),
          (yop T hG (SeqDom.ef (walkSeq S n mw hmw hC) ⁻¹' (Set.univ : Set (Tor (ellT (walkSeq S n mw hmw hC).L (walkSeq S n mw hmw hC).mT)))) Φ.U + zsum hG γb hD).comp Inv = ContinuousLinearMap.id ℂ _ ∧
          Inv.comp (yop T hG (SeqDom.ef (walkSeq S n mw hmw hC) ⁻¹' (Set.univ : Set (Tor (ellT (walkSeq S n mw hmw hC).L (walkSeq S n mw hmw hC).mT)))) Φ.U + zsum hG γb hD) = ContinuousLinearMap.id ℂ _ ∧ IsWalkExpansion KY Φ Inv) :
    let δD := min (θΓ / 8) (δ₀ / 2 ^ 18 / 4)
    let N2 := countN2 (T).L RW
    let CXinv₀ := Cinv * (1 + ((T).toContSeq).c1 (1 / 4) (δD / 4))
    let CT₀ := ((T).toContSeq).c1 (1 / 4) (δD / 2 ^ 3) * ((T).toContSeq).c1 (1 / 4) (δ₀ / 2 ^ 18) * ((T).L : ℝ) ^ 3 * N2 ^ 2 * CXinv₀ * Clf * Cπ
    let CΔs := 48 * N * KC2 * cse T * ((T).L : ℝ) ^ 6 * ((T).toContSeq).c1 (1 / 4) (δD / 2 ^ 4) *
      Real.exp ((2 * (2 + 16 * ((T).L : ℝ)) + (4 + 16 * ((T).L : ℝ))) / 4)
    FamX hD RW G (QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β) sourceKind1 sourceKind1 (CΔs * CT₀ * γ) (-2) (δD / 2 ^ 4 / 4) (fun Φ : Quad T N => Admissible hD RW (QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β) Set.univ Φ ∧ WalkConfig G T Set.univ aw Φ.U ∧ (∀ μ ν x, Φ.K ν μ x = -Φ.K μ ν x) ∧ ∀ x, Φ.ψ x ∈ G.lieC)
      (fun Φ => LinearMap.toContinuousLinearMap (delta2D hG (SeqDom.ef (walkSeq S n mw hmw hC) ⁻¹' (Set.univ : Set (Tor (ellT (walkSeq S n mw hmw hC).L (walkSeq S n mw hmw hC).mT)))) Φ)) ∧
    (∀ Φ, (fun Φ : Quad T N => Admissible hD RW (QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β) Set.univ Φ ∧ WalkConfig G T Set.univ aw Φ.U ∧ (∀ μ ν x, Φ.K ν μ x = -Φ.K μ ν x) ∧ ∀ x, Φ.ψ x ∈ G.lieC) Φ → dirichletG1 hG Set.univ Φ.U Φ.J = g1D hG (SeqDom.ef (walkSeq S n mw hmw hC) ⁻¹' (Set.univ : Set (Tor (ellT (walkSeq S n mw hmw hC).L (walkSeq S n mw hmw hC).mT)))) Φ) ∧
    (∀ Φ : Quad T N, Admissible hD RW (Qu (hM := hM) (hR := hR) (N := N) G ccube) Set.univ Φ →
      IsWalkExpansion KQ Φ (LinearMap.toContinuousLinearMap (Qseq T (fun _ => True) (fun W => LogM (W : Mat)) Φ.U))) ∧
    IsWalkFamily G (fieldKind1 β) (dataKind T) (Qu (hM := hM) (hR := hR) (N := N) G ccube) Clf 1 (δ₀ / 4)
      (walkZ hD RW) bQ KQ ∧
    (∀ Φ : Quad T N, Admissible hD RW (Qu (hM := hM) (hR := hR) (N := N) G ccube) Set.univ Φ →
      IsWalkExpansion KQs Φ (LinearMap.toContinuousLinearMap
        (QseqStar T (fun _ => True) (fun W => LogM (W : Mat)) Φ.U))) ∧
    IsWalkFamily G (dataKind T) sourceKind1 (Qu (hM := hM) (hR := hR) (N := N) G ccube) Clf 0 (δ₀ / 4)
      (walkZ hD RW) bQs KQs ∧
    (∃ (IGu : Type) (ωGu : IGu → RWalk hD RW) (bGu : IGu → ℝ) (KGu : IGu → Quad T N → Form1 N (SequenceAverages.N0 T) →L[ℂ] Form1 N (SequenceAverages.N0 T)),
      IsWalkFamily G sourceKind1 (fieldKind1 β) (Qu (hM := hM) (hR := hR) (N := N) G ccube) (2 * Bw) 1 (δ₀ / 4)
        ωGu bGu KGu ∧
      ∀ Φ : Quad T N, Admissible hD RW (Qu (hM := hM) (hR := hR) (N := N) G ccube) Set.univ Φ →
        WalkConfig G T Set.univ aw Φ.U → IsWalkExpansion KGu Φ (LinearMap.toContinuousLinearMap (gvD hG Φ))) ∧
    ∃ (J : Type) (ωY : J → RWalk hD RW) (bY : J → ℝ) (KY : J → Quad T N → (LBond T → Mat) →L[ℂ] (LBond T → Mat)),
      (∀ j (Φ Φ' : Quad T N), Φ.U = Φ'.U → KY j Φ = KY j Φ') ∧
      (∀ j Φ (f : LBond T → Mat) (c : LBond T), cm c ∉ enl (ωY j).first.1 0 → KY j Φ f c = 0) ∧
      (∀ j, (ωY j).first.2 = RX) ∧
      IsWalkFamily G (dataKind T) (dataKind T) (QY (hM := hM) (hR := hR) (N := N) G ccube cE RX) Cinv (-2) (θΓ / 8)
        ωY bY KY ∧
      ∀ Φ, Admissible hD RW (QY (hM := hM) (hR := hR) (N := N) G ccube cE RX) Set.univ Φ →
        WalkConfig G T Set.univ aw Φ.U → ∃ Inv : (LBond T → Mat) →L[ℂ] (LBond T → Mat),
          (yop T hG (SeqDom.ef (walkSeq S n mw hmw hC) ⁻¹' (Set.univ : Set (Tor (ellT (walkSeq S n mw hmw hC).L (walkSeq S n mw hmw hC).mT)))) Φ.U + zsum hG γb hD).comp Inv = ContinuousLinearMap.id ℂ _ ∧
          Inv.comp (yop T hG (SeqDom.ef (walkSeq S n mw hmw hC) ⁻¹' (Set.univ : Set (Tor (ellT (walkSeq S n mw hmw hC).L (walkSeq S n mw hmw hC).mT)))) Φ.U + zsum hG γb hD) = ContinuousLinearMap.id ℂ _ ∧ IsWalkExpansion KY Φ Inv
 := by
  intro δD N2 CXinv₀ CT₀ CΔs
  obtain ⟨⟨I, ω, b, K, hK, hA⟩, hd, eQ, hQu, eQs, hQsu, ⟨IGu, ωGu, bGu, KGu, hGu, eGu⟩, J, ωY, bY, KY, hindK,
    hsuppK, hfirstK, hKf, hInv⟩ := hX₀
  have sQX : ∀ q r Φ, Φ ∈ QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β q r →
      Φ ∈ QXT (hM := hM) (hR := hR) (N := N) G cc₀ cE₀ RX γ β q r := fun q r _ h => QXT_mono G hc hcE RX γ β q r h
  have sQu : ∀ q r Φ, Φ ∈ Qu (hM := hM) (hR := hR) (N := N) G ccube q r →
      Φ ∈ Qu (hM := hM) (hR := hR) (N := N) G cc₀ q r := fun q r _ h => Qu_mono' G hc q r h
  have sQY : ∀ q r Φ, Φ ∈ QY (hM := hM) (hR := hR) (N := N) G ccube cE RX q r →
      Φ ∈ QY (hM := hM) (hR := hR) (N := N) G cc₀ cE₀ RX q r := fun q r _ h =>
    QY_mono_cE G hcE RX q r (QY_mono_c G hc RX q r h)
  have hPP : ∀ Φ : Quad T N, (fun Φ : Quad T N => Admissible hD RW (QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β) Set.univ Φ ∧ WalkConfig G T Set.univ aw Φ.U ∧ (∀ μ ν x, Φ.K ν μ x = -Φ.K μ ν x) ∧ ∀ x, Φ.ψ x ∈ G.lieC) Φ →
      (Admissible hD RW (QXT (hM := hM) (hR := hR) (N := N) G cc₀ cE₀ RX γ β) Set.univ Φ ∧
        WalkConfig G T Set.univ aw₀ Φ.U ∧ (∀ μ ν x, Φ.K ν μ x = -Φ.K μ ν x) ∧ ∀ x, Φ.ψ x ∈ G.lieC) :=
    fun Φ h => ⟨h.1.of_sub sQX, walkConfig_mono haw h.2.1, h.2.2.1, h.2.2.2⟩
  exact ⟨⟨I, ω, b, K, hK.mono_dom sQX, fun Φ h => hA Φ (hPP Φ h)⟩, fun Φ h => hd Φ (hPP Φ h),
    fun Φ h => eQ Φ (h.of_sub sQu), hQu.mono_dom sQu, fun Φ h => eQs Φ (h.of_sub sQu), hQsu.mono_dom sQu,
    ⟨IGu, ωGu, bGu, KGu, hGu.mono_dom sQu, fun Φ h hW => eGu Φ (h.of_sub sQu) (walkConfig_mono haw hW)⟩,
    J, ωY, bY, KY, hindK, hsuppK, hfirstK, hKf.mono_dom sQY, fun Φ h hW => hInv Φ (h.of_sub sQY) (walkConfig_mono haw hW)⟩

end WalkFamilies
end CoreLean

end
