module

public import CoreLean.RemEmb
public import CoreLean.RemT2Weight
public import CoreLean.RemRows
public import CoreLean.RemQH

@[expose] public section

/-! # The unit form at the background as the quadratic form `uQuad`

The input `hunit` of `EgF_eq`: for `B` supported on the fine bonds `𝖻'` of the setting (inside `𝖻(𝒪)`) with values in
`𝔤^c`, `⟨B, Δ^{(n)}B⟩ = uQuad(B)` at the background (`unitForm_eq_gamma`), with `QH₁ = I` on `embB B`
(`QH1_self`: `embB B = extend(ΛB)` is `𝔤^c`-valued and `H₁ embB B = H₁ΛB` is `𝔤^c`-valued, `lift_lieC`), and the
supports of `B` and `hC̃^{(2)}(B)` in `𝖻(𝒪)` (`Cmap_support`, `hmap_support`).
* `restrictStar_support`, `hmap_support`, `Cmap_support`, `unitForm_eq_uQuad`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedUnit

open Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge RetainedVariational MultiscaleAverages
  LatticePaths WalkLocal BlockFormDirichlet PairConcrete

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "logM" => (fun W : Matˣ => LogM (W : Mat))

section Support

variable {h m k j : ℕ} {rM : ℝ} (σ : CoordSetting G (r0 h rM) h m k j)

omit [NeZero N] in
/-- `h D` vanishes off the fine bonds `𝖻'` of the setting. -/
theorem hmap_support (D : Fin 4 × CoarseL h m k j → Mat) {ν : Fin 4} {z : FineL h m k j}
    (hb : (ν, z) ∉ σ.bset) : σ.hmap D ν z = 0 := by
  have hc : (ν, z) ∉ σ.central := by
    rintro ⟨c, hc, hcb⟩
    exact hb (hcb ▸ σ.central_mem c hc)
  exact hmap_apply_not_central σ _ hc

omit [NeZero N] in
/-- `CB` vanishes off the fine bonds `𝖻'` of the setting. -/
theorem Cmap_support (B : Form1 N (nn h m k j)) {ν : Fin 4} {z : FineL h m k j} (hb : (ν, z) ∉ σ.bset) :
    σ.Cmap B ν z = 0 := by
  classical
  have hs : (ν, z) ∉ σ.bStar := fun h' => hb h'.1
  have h1 : σ.restrictStar B ν z = 0 := by simp only [CoordSetting.restrictStar, hs, if_false]
  simp only [CoordSetting.Cmap, Pi.sub_apply, h1, hmap_support σ _ hb, sub_zero]

end Support

/-- **`⟨B, Δ^{(n)}B⟩ = uQuad(B)` at the background** for `𝔤^c`-valued `B` supported on the fine bonds of the setting,
which lie in `𝖻(𝒪)`. -/
theorem unitForm_eq_uQuad (hG : G.LieInput) (S : SeqDom) {n : ℕ} {Ω : Set (Tor (ellT (oldSeq S n).L (oldSeq S n).mT))} (hn : n ≤ S.k) {rM : ℝ}
    (σ : CoordSetting G (r0 (hS S) rM) (hS S) S.mT S.k n) (U : Config N (SequenceAverages.N0 (oldSeq S n)))
    (hbO : ∀ b ∈ σ.bset, b ∈ bO S n) (B : Form1 N (nn (hS S) S.mT S.k n))
    (hRM : 2 * S.L ≤ S.R * S.L ^ S.mM) (hWide : S.IsWide Ω) (hBs : ∀ ν z, (ν, z) ∉ σ.bset → B ν z = 0) (hBl : ∀ ν z, B ν z ∈ G.lieC)
    (hK : IsUnit (CompressedInverse.ckern (SequenceOperators.piF1 hG ((oldSeq S n).ef ⁻¹' Ω))
      (WalkLocal.dirichletG1Operator hG Ω U (current (PairConcrete.aC (oldSeq S n)) hG U))))
    (hL : IsUnit (kerLin (ι := retainedLayerBonds (oldSeq S n) Ω) (V := lieCE hG)
      (WalkLocal.retainedLayerGreenKernel hG U
        (WalkLocal.dirichletG1 hG Ω U (current (PairConcrete.aC (oldSeq S n)) hG U)) (ΩD := Ω))))
    (hRD : ∀ ν : LBond (oldSeq S n) → Mat, SFBounds.RsD (oldSeq S n) hG (fun _ => True) logM U 1
      ((oldSeq S n).ef ⁻¹' Ω) (SequenceOperators.Ds1L (PairConcrete.aC (oldSeq S n)) U
        (WalkLocal.dirichletH1 hG Ω U (current (PairConcrete.aC (oldSeq S n)) hG U) ν)) = 0)
    (hQc : ∀ A : Form1 N (SequenceAverages.N0 (oldSeq S n)),
      SequenceOperators.piF1 hG ((oldSeq S n).ef ⁻¹' Ω)
        A = A →
      ∀ c : retainedLayerBonds (oldSeq S n) Ω, Qseq (oldSeq S n) (fun _ => True) logM U A c.val ∈ G.lieC) :
    unitForm hG S n Ω U (current (PairConcrete.aC (oldSeq S n)) hG U) σ B = uQuad hG S n Ω σ U B := by
  have hBO : ∀ μ x, (μ, x) ∉ bO S n → B μ x = 0 := fun μ x hx => hBs μ x fun hb => hx (hbO _ hb)
  have hB2 : ∀ μ x, (μ, x) ∉ bO S n → σ.hmap (fun c => σ.Ct2 B c) μ x = 0 := fun μ x hx =>
    hmap_support σ _ fun hb => hx (hbO _ hb)
  have hext := embB_eq_extend (Ω := Ω) S hn B hRM hWide hBO
  have hQH : ∀ c, Qseq (oldSeq S n) (fun _ => True) logM U
      (WalkLocal.dirichletH1 hG Ω U (current (PairConcrete.aC (oldSeq S n)) hG U) (embB S n B)) c =
        embB S n B c := by
    intro c
    refine QH1_self (S := oldSeq S n) hG U _ (retainedFluctuation_wideDom_of_isWide (WalkFamilies.isWide_oldSeq (S := S) n hWide)) hRM hL hQc
      (embB S n B) (fun c' => ?_) (fun c' hc' => ?_) c
    · unfold embB
      split_ifs
      · exact (G.lieCSubmodule hG).smul_mem _ (hBl _ _)
      · exact (G.lieCSubmodule hG).zero_mem
    · rw [hext, WalkLocal.retainedLayerExtendL_eq]
      simp only [extendLayerData, dif_neg hc']
  rw [unitForm_eq_gamma hG S hn U σ B hRM hWide hBO hB2 hK hL hRD hQH]
  rfl

end RetainedUnit
end CoreLean
