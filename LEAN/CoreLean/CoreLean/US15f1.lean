module

public import CoreLean.US15e1

@[expose] public section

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
    {ΩD : Set (Tor (ellT (T).L (T).mT))} (hD : GridDirichlet T hM hR ΩD) [Fact (S.IsWide ΩD)] {RW RX : ℕ}
    (β : ℝ) {ccube cE γ γb δ₀ θΓ aw Clf Bw Cinv Cπ KC2 cc₀ cE₀ aw₀ : ℝ} (hc : ccube ≤ cc₀) (hcE : cE ≤ cE₀)
    (haw : aw ≤ aw₀)
    {bQ bQs : DCube hD → ℝ} {KQ : DCube hD → Quad T N → Form1 N (SequenceAverages.N0 T) →L[ℂ] (LBond T → Mat)}
    {KQs : DCube hD → Quad T N → (LBond T → Mat) →L[ℂ] Form1 N (SequenceAverages.N0 T)}
    {hRW2 : 2 ≤ RW} {hRXW : RX ≤ RW} {IG IPd IW : Type} {ωG : IG → RWalk hD 2}
    {KG : IG → Quad T N → Form1 N (SequenceAverages.N0 T) →L[ℂ] Form1 N (SequenceAverages.N0 T)} {ωPd : IPd → RWalk hD RW}
    {KPd : IPd → Quad T N → Form1 N (SequenceAverages.N0 T) →L[ℂ] Form1 N (SequenceAverages.N0 T)} {ωW : IW → RWalk hD RW}
    {KW : IW → Quad T N → (Form2 N (SequenceAverages.N0 T) × Form0 N (SequenceAverages.N0 T) × Form1 N (SequenceAverages.N0 T)) →L[ℂ] Form1 N (SequenceAverages.N0 T)}
    (hX₀ : USEX mw hmw hC hG hD hRW2 hRXW β cc₀ cE₀ γ γb δ₀ θΓ aw₀ Clf Bw Cinv Cπ KC2 bQ bQs KQ KQs ωG KG ωPd KPd ωW KW) :
    USEX mw hmw hC hG hD hRW2 hRXW β ccube cE γ γb δ₀ θΓ aw Clf Bw Cinv Cπ KC2 bQ bQs KQ KQs ωG KG ωPd KPd ωW KW
 := by
  obtain ⟨⟨b, hK, hA⟩, hd, eQ, hQu, eQs, hQsu, ⟨bGu, hGu, eGu⟩, bY, hindK,
    hsuppK, hfirstK, hKf, hInv⟩ := hX₀
  have sQX : ∀ q r Φ, Φ ∈ QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β q r →
      Φ ∈ QXT (hM := hM) (hR := hR) (N := N) G cc₀ cE₀ RX γ β q r := fun q r _ h => QXT_mono G hc hcE RX γ β q r h
  have sQu : ∀ q r Φ, Φ ∈ Qu (hM := hM) (hR := hR) (N := N) G ccube q r →
      Φ ∈ Qu (hM := hM) (hR := hR) (N := N) G cc₀ q r := fun q r _ h => Qu_mono' G hc q r h
  have sQY : ∀ q r Φ, Φ ∈ QY (hM := hM) (hR := hR) (N := N) G ccube cE RX q r →
      Φ ∈ QY (hM := hM) (hR := hR) (N := N) G cc₀ cE₀ RX q r := fun q r _ h =>
    QY_mono_cE G hcE RX q r (QY_mono_c G hc RX q r h)
  have hPP : ∀ Φ : Quad T N, (fun Φ : Quad T N => Admissible hD RW (QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β) Set.univ Φ ∧ WalkConfig G T ΩD aw Φ.U ∧ (∀ μ ν x, Φ.K ν μ x = -Φ.K μ ν x) ∧ ∀ x, Φ.ψ x ∈ G.lieC) Φ →
      (Admissible hD RW (QXT (hM := hM) (hR := hR) (N := N) G cc₀ cE₀ RX γ β) Set.univ Φ ∧
        WalkConfig G T ΩD aw₀ Φ.U ∧ (∀ μ ν x, Φ.K ν μ x = -Φ.K μ ν x) ∧ ∀ x, Φ.ψ x ∈ G.lieC) :=
    fun Φ h => ⟨h.1.of_sub sQX, walkConfig_mono haw h.2.1, h.2.2.1, h.2.2.2⟩
  delta USEX
  intro δD N2 CXinv₀ CT₀ CΔs ωGr₀ KGr₀ ωYB₀ ωY₀ KY₀ ωM₀ KM₀ ωTm₀ KTm₀
  exact ⟨⟨b, hK.mono_dom sQX, fun Φ h => hA Φ (hPP Φ h)⟩, fun Φ h => hd Φ (hPP Φ h),
    fun Φ h => eQ Φ (h.of_sub sQu), hQu.mono_dom sQu, fun Φ h => eQs Φ (h.of_sub sQu), hQsu.mono_dom sQu,
    ⟨bGu, hGu.mono_dom sQu, fun Φ h hW => eGu Φ (h.of_sub sQu) (walkConfig_mono haw hW)⟩,
    bY, hindK, hsuppK, hfirstK, hKf.mono_dom sQY, fun Φ h hW => hInv Φ (h.of_sub sQY) (walkConfig_mono haw hW)⟩

end WalkFamilies
end CoreLean

end
