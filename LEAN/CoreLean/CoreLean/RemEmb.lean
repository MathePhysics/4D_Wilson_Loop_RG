module

public import CoreLean.SupW23
public import CoreLean.ActionChartFacts
public import CoreLean.RAF29
public import CoreLean.RemUnitGamma

@[expose] public section

/-! # The two embeddings of the functions on `𝖻(𝒪)` agree

`def:unit-form` regards a function `B` on `𝖻(𝒪)` as the function `a_n^{-1}B` on the bonds of `𝖻(𝒪)` among the bonds of
the layers of the old sequence and `0` elsewhere (`embB`); `prop:action-fluctuation` uses `Λ`, `(ΛB)(c) = a_c^{-1}B(c)` at
all the bonds of the scale `n` (`constraintRowL`). For `B` vanishing outside `𝖻(𝒪)` the two agree.
* `embB_eq_extend`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedUnit

open Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge BlockFormDirichlet MultiscaleAverages

variable {N : ℕ} [NeZero N]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- **`embB B = ΛB`** (extended to all the bonds of the layers) for `B` vanishing outside `𝖻(𝒪)`. -/
theorem embB_eq_extend (S : SeqDom) {n : ℕ} {Ω : Set (Tor (ellT (oldSeq S n).L (oldSeq S n).mT))} (hn : n ≤ S.k) (B : Form1 N (nn (hS S) S.mT S.k n))
    (hRM : 2 * S.L ≤ S.R * S.L ^ S.mM) (hWide : S.IsWide Ω) (hB : ∀ μ x, (μ, x) ∉ bO S n → B μ x = 0) :
    embB S n B = WalkLocal.retainedLayerExtendL (S := oldSeq S n) Ω (constraintRowL S n B) := by
  classical
  funext c
  rw [WalkLocal.retainedLayerExtendL_eq (S := oldSeq S n) Ω]
  simp only [extendLayerData]
  have hTL : c.scale = n → c.1.2.1 ∈ S.TL n := fun h => by
    have key : c.1.2.1 ∈ S.TL c.1.1 := c.property.2.1
    exact cast (congrArg (fun j => c.1.2.1 ∈ S.TL j) h) key
  unfold embB
  by_cases hex : ∃ b ∈ bO S n, ((n, levelPoint S n b.2, b.1) : ℕ × Tor (ellT S.L S.mT) × Fin 4) = c.1
  · rw [dif_pos hex]
    obtain ⟨hb, he⟩ := hex.choose_spec
    have hsc : c.scale = n := (congrArg Prod.fst he).symm
    have h2 : c.1.2.2 = hex.choose.1 := (congrArg (fun p => p.2.2) he).symm
    have h1 : crd S n c.1.2.1 = hex.choose.2 := by
      apply levelPoint_injective S hn
      rw [levelPoint_crd S hn (hTL hsc)]
      exact (congrArg (fun p => p.2.1) he).symm
    have hcL : c ∈ retainedLayerBonds (oldSeq S n) Ω := bond_mem_retained S hRM hWide c hsc (by
      rw [show crd S n c.val.2.1 = hex.choose.2 from h1, show c.val.2.2 = hex.choose.1 from h2]; exact hb)
    rw [dif_pos hcL, constraintRowL_apply, if_pos hsc]
    show _ = (((c.ac : ℝ) : ℂ))⁻¹ • B c.1.2.2 (crd S n c.1.2.1)
    rw [h1, h2]
  · rw [dif_neg hex]
    by_cases hcL : c ∈ retainedLayerBonds (oldSeq S n) Ω
    swap
    · rw [dif_neg hcL]
    rw [dif_pos hcL, constraintRowL_apply]
    split_ifs with hsc
    · have hnot : (c.1.2.2, crd S n c.1.2.1) ∉ bO S n := by
        intro hmem
        apply hex
        refine ⟨(c.1.2.2, crd S n c.1.2.1), hmem, ?_⟩
        show ((n, levelPoint S n (crd S n c.1.2.1), c.1.2.2) : ℕ × Tor (ellT S.L S.mT) × Fin 4) = c.1
        rw [levelPoint_crd S hn (hTL hsc)]
        ext
        · exact hsc.symm
        · rfl
        · rfl
      show (0 : Mat) = (((c.ac : ℝ) : ℂ))⁻¹ • B c.1.2.2 (crd S n c.1.2.1)
      rw [hB _ _ hnot, smul_zero]
    · rfl


section Form

variable {G : GaugeGroup N} (hG : G.LieInput)

local notation "logM" => (fun W : Matˣ => LogM (W : Mat))

/-- **The unit form at the background in the terms of `prop:action-fluctuation`**:
`⟨B, Δ^{(n)}B⟩ = ⟨H₁ΛB, ΓH₁ΛB⟩ − 2⟨H₁ΛhC̃^{(2)}(B), 𝐉⟩ + 𝐆^{(2)}(B)` at `(U, J(U))`, for `B` and `hC̃^{(2)}(B)` vanishing
outside `𝖻(𝒪)`, where `G₁` and the inverse of the layer kernel exist, the Landau gauge identities hold, and
`QH₁(ΛB) = ΛB`. -/
theorem unitForm_eq_gamma (S : SeqDom) {n : ℕ} {Ω : Set (Tor (ellT (oldSeq S n).L (oldSeq S n).mT))} (hn : n ≤ S.k) (U : Config N (SequenceAverages.N0 (oldSeq S n)))
    {rM : ℝ} (σ : CoordSetting G (r0 (hS S) rM) (hS S) S.mT S.k n) (B : Form1 N (nn (hS S) S.mT S.k n))
    (hRM : 2 * S.L ≤ S.R * S.L ^ S.mM) (hWide : S.IsWide Ω) (hB : ∀ μ x, (μ, x) ∉ bO S n → B μ x = 0)
    (hB2 : ∀ μ x, (μ, x) ∉ bO S n → σ.hmap (fun c => σ.Ct2 B c) μ x = 0)
    (hK : IsUnit (CompressedInverse.ckern (SequenceOperators.piF1 hG ((oldSeq S n).ef ⁻¹' Ω))
      (WalkLocal.dirichletG1Operator hG Ω U (current (PairConcrete.aC (oldSeq S n)) hG U))))
    (hL : IsUnit (kerLin (ι := retainedLayerBonds (oldSeq S n) Ω) (V := lieCE hG)
      (WalkLocal.retainedLayerGreenKernel hG U
        (WalkLocal.dirichletG1 hG Ω U (current (PairConcrete.aC (oldSeq S n)) hG U)) (ΩD := Ω))))
    (hRD : ∀ ν : LBond (oldSeq S n) → Mat, SFBounds.RsD (oldSeq S n) hG (fun _ => True) logM U 1
      ((oldSeq S n).ef ⁻¹' Ω) (SequenceOperators.Ds1L (PairConcrete.aC (oldSeq S n)) U
        (WalkLocal.dirichletH1 hG Ω U (current (PairConcrete.aC (oldSeq S n)) hG U) ν)) = 0)
    (hQH : ∀ c, Qseq (oldSeq S n) (fun _ => True) logM U
      (WalkLocal.dirichletH1 hG Ω U (current (PairConcrete.aC (oldSeq S n)) hG U) (embB S n B)) c =
        embB S n B c) :
    unitForm hG S n Ω U (current (PairConcrete.aC (oldSeq S n)) hG U) σ B =
      ConcretePairing.pairForm1 (PairConcrete.aC (oldSeq S n))
          (WalkLocal.retainedCriticalLiftOne (ΩD := Ω) hG U (constraintRowL S n B))
          (WalkLocal.GammaOp hG Ω U (WalkLocal.retainedCriticalLiftOne (ΩD := Ω) hG U (constraintRowL S n B))) -
        2 * ConcretePairing.pairForm1 (PairConcrete.aC (oldSeq S n))
          (WalkLocal.retainedCriticalLiftOne (ΩD := Ω) hG U (constraintRowL S n (σ.hmap fun c => σ.Ct2 B c)))
          (current (PairConcrete.aC (oldSeq S n)) hG U) +
        G2 S n σ.Vref B := by
  have h1 := firstForm_eq_gamma hG (oldSeq S n) U hK hL hRD (embB S n B) hQH
  have h1' : pairLB (oldSeq S n) N (embB S n B)
      (firstOp hG S n Ω U (current (PairConcrete.aC (oldSeq S n)) hG U) (embB S n B)) =
      ConcretePairing.pairForm1 (PairConcrete.aC (oldSeq S n))
        (WalkLocal.dirichletH1 hG Ω U (current (PairConcrete.aC (oldSeq S n)) hG U) (embB S n B))
        (WalkLocal.GammaOp hG Ω U
          (WalkLocal.dirichletH1 hG Ω U (current (PairConcrete.aC (oldSeq S n)) hG U) (embB S n B))) := h1
  unfold unitForm
  rw [h1', embB_eq_extend S hn B hRM hWide hB, embB_eq_extend S hn _ hRM hWide hB2]
  rfl

end Form

end RetainedUnit
end CoreLean
