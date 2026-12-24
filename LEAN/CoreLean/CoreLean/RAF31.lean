module

public import CoreLean.RAF30

@[expose] public section

/-! # `prop:action-fluctuation`, RAF31: the last statement

"If `B' = B − hD̃(B)` with `Q̃B = 0`, then `⟨H₁𝔟, J(U_{n+1})⟩` vanishes to the second order in `B`." In the coordinates
`B̃` of `thm:fluctuation-coordinates`, `B = CB̃` (`LQ̃CB̃ = 0`), `B' = B'(B̃) = CB̃ − hD̃(CB̃)`, and `𝔟 = ΛB'` (RAF28).
The linear part `B̃ ↦ ⟨H₁ΛCB̃, J⟩` vanishes on the `𝔤`-valued `B̃` (RAF30), hence on the `𝔤^c`-valued ones, being
complex linear; what remains is `−⟨H₁ΛhD̃(CB̃), J⟩`, bounded by `C‖B̃‖²` (`prop:unit-linearising`(ii)).
* `lift_current_Cmap_zero`, `action_fluctuation_last`. -/

namespace CoreLean
namespace RetainedUnit

open Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge RetainedVariational
open MultiscaleAverages LatticePaths RelativeAverage AxialReference WalkLocal BlockFormDirichlet PairConcrete
open CompressedInverse SequenceOperators ConcretePairing SFBounds
open Filter Topology
open scoped Matrix.Norms.L2Operator

set_option quotPrecheck false

noncomputable section

variable {N : ℕ}
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "ΩT[" S "," n "]" => (Set.univ : Set (Tor (ellT (oldSeq S n).L (oldSeq S n).mT)))

/-- The linear part `B̃ ↦ ⟨H₁ΛCB̃, J⟩` as a linear map. -/
def linCoord {G : GaugeGroup N} [NeZero N] (hG : G.LieInput) (S : SeqDom) (n : ℕ) {rM : ℝ}
    (σ : CoordSetting G (r0 (hS S) rM) (hS S) S.mT S.k n) (U : Config N (SequenceAverages.N0 S)) :
    Form1 N (nn (hS S) S.mT S.k n) →ₗ[ℂ] ℂ :=
  (pairForm1 (aC (oldSeq S n))).flip (current (aC (oldSeq S n)) hG U) ∘ₗ
    retainedCriticalLiftOne (S := oldSeq S n) hG U ∘ₗ (constraintRowL (N := N) S n).toLinearMap ∘ₗ CmapL σ

/-- **`⟨H₁ΛCB̃, J⟩ = 0` for `B̃` with values in `𝔤^c`.** -/
theorem lift_current_Cmap_zero {G : GaugeGroup N} [NeZero N] {hG : G.LieInput} (hGc : IsClosed G.mats)
    {S : SeqDom} {aV0 : ℝ} {U : Config N (SequenceAverages.N0 S)} {V : LBond S → GLN}
    (hVG0 : ∀ c, V c ∈ G.carrier) (hmin : MinimalField S hG aV0 V U) {n : ℕ} (hn : n < S.k)
    (hΩ2 : S.Ω (n + 2) = ∅) (hRM : 2 * S.L ≤ S.R * S.L ^ S.mM) (hh : 1 ≤ hS S) (hm : 1 ≤ S.mT)
    {rM r a8 : ℝ} (σ : CoordSetting G (r0 (hS S) rM) (hS S) S.mT S.k n)
    (hσV : σ.Vref = averaged S U n) (hσc : ∀ c, c ∈ σ.cset ↔ c ∈ cO S n) (hσb : ∀ b, b ∈ σ.bset ↔ b ∈ bO S n)
    (hreal : σ.IsReal)
    (hLog : ∀ W : GLN, W ∈ G.carrier → ‖(W : Mat) - 1‖ ≤ r → (1 / Complex.I : ℂ) • LogM (W : Mat) ∈ G.lie)
    (hrM : 0 < rM) (hrMG : rM ≤ r / (16 * Lr (hS S))) (ha8 : (2 + 4 * Lr (hS S) ^ 3 * Cul (hS S) rM) * a8 ≤ a7 (hS S) rM)
    (ha8p : 0 < a8)
    (hAvgG : ∀ μ x, levelPoint S n x ∈ S.Ω n ∨ levelPoint S n (x + unit _ μ) ∈ S.Ω n →
      averaged S U n μ x ∈ G.carrier)
    {α Cpf a₄ B_H C₆ a₅ B₅ c₄ cb CJ : ℝ}
    (hPair : RetainedNearbyCriticalPairFAt hG (oldSeq S n) U α Cpf a₄ B_H C₆ a₅ B₅ c₄ cb CJ)
    (hCritT : CriticalField (oldSeq S n) hG U)
    (hΔ₂ : ∀ A C : Form1 N (SequenceAverages.N0 (oldSeq S n)),
      pairForm1 (aC (oldSeq S n)) (dirichletDelta2 (S := oldSeq S n) hG ΩT[S, n] U
        (current (aC (oldSeq S n)) hG U) A) C =
      pairForm1 (aC (oldSeq S n)) A (dirichletDelta2 (S := oldSeq S n) hG ΩT[S, n] U
        (current (aC (oldSeq S n)) hG U) C))
    (ha₄ : 0 < a₄) {b₀ : ℝ} (hb₀ : 0 < b₀) (hblog : b₀ < Real.log 2)
    (hb5 : b₀ ≤ a₅) (hb4 : B_H * b₀ ≤ a₄) (hs1 : (S.L : ℝ) * B₅ * (Cpf * α + b₀) < c₄)
    (hs2 : (1 + 10 * B₅) * (Cpf * α + b₀) ≤ cb) (hs3 : 512 * (B₅ + Real.sqrt N * Cpf) * (Cpf * α + b₀) ≤ 1)
    (hCpf : 0 ≤ Cpf) (hα : 0 ≤ α) (hB₅ : 0 ≤ B₅) (hCJ : 0 ≤ CJ) (hBH : 0 ≤ B_H)
    (hreg : (S.L : ℝ) ^ 3 * ((1 + CJ) * (1 + 10 * B₅) * (Cpf * α + b₀)) ≤ aV0)
    (B : Form1 N (nn (hS S) S.mT S.k n)) (hB : ∀ ν z, B ν z ∈ G.lieC) :
    linCoord hG S n σ U B = 0 := by
  have hreal0 : ∀ X : Form1 N (nn (hS S) S.mT S.k n), (∀ ν z, X ν z ∈ G.lie) → linCoord hG S n σ U X = 0 :=
    fun X hX => lift_current_Cmap_zero_real hGc hVG0 hmin hn hΩ2 hRM hh hm σ hσV hσc hσb hreal hLog hrM hrMG ha8 ha8p
      hAvgG hPair hCritT hΔ₂ ha₄ hb₀ hblog hb5 hb4 hs1 hs2 hs3 hCpf hα hB₅ hCJ hBH hreg X hX
  choose B₁ hB₁ B₂ hB₂ hsplit using hB
  have e : B = (fun ν z => B₁ ν z) + Complex.I • (fun ν z => B₂ ν z) := by
    funext ν z; exact hsplit ν z
  rw [e, map_add, map_smul, hreal0 _ hB₁, hreal0 _ hB₂, smul_zero, add_zero]

/-- **`prop:action-fluctuation`, the last statement**: `⟨H₁𝔟(B̃), J(U_{n+1})⟩` vanishes to the second order in the
coordinates, `‖⟨H₁ΛB'(B̃), J⟩‖ ≤ C‖B̃‖²` for `𝔤^c`-valued `B̃` with `‖B̃‖ ≤ a₈`. -/
theorem action_fluctuation_last {G : GaugeGroup N} [NeZero N] {hG : G.LieInput} (hGc : IsClosed G.mats)
    {S : SeqDom} {aV0 : ℝ} {U : Config N (SequenceAverages.N0 S)} {V : LBond S → GLN}
    (hVG0 : ∀ c, V c ∈ G.carrier) (hmin : MinimalField S hG aV0 V U) {n : ℕ} (hn : n < S.k)
    (hΩ2 : S.Ω (n + 2) = ∅) (hRM : 2 * S.L ≤ S.R * S.L ^ S.mM) (hh : 1 ≤ hS S) (hm : 1 ≤ S.mT)
    {rM r a8 : ℝ} (σ : CoordSetting G (r0 (hS S) rM) (hS S) S.mT S.k n)
    (hσV : σ.Vref = averaged S U n) (hσc : ∀ c, c ∈ σ.cset ↔ c ∈ cO S n) (hσb : ∀ b, b ∈ σ.bset ↔ b ∈ bO S n)
    (hreal : σ.IsReal)
    (hLog : ∀ W : GLN, W ∈ G.carrier → ‖(W : Mat) - 1‖ ≤ r → (1 / Complex.I : ℂ) • LogM (W : Mat) ∈ G.lie)
    (hrM : 0 < rM) (hrMG : rM ≤ r / (16 * Lr (hS S))) (ha8 : (2 + 4 * Lr (hS S) ^ 3 * Cul (hS S) rM) * a8 ≤ a7 (hS S) rM)
    (ha8p : 0 < a8)
    (hAvgG : ∀ μ x, levelPoint S n x ∈ S.Ω n ∨ levelPoint S n (x + unit _ μ) ∈ S.Ω n →
      averaged S U n μ x ∈ G.carrier)
    {α Cpf a₄ B_H C₆ a₅ B₅ c₄ cb CJ : ℝ}
    (hPair : RetainedNearbyCriticalPairFAt hG (oldSeq S n) U α Cpf a₄ B_H C₆ a₅ B₅ c₄ cb CJ)
    (hCritT : CriticalField (oldSeq S n) hG U)
    (hΔ₂ : ∀ A C : Form1 N (SequenceAverages.N0 (oldSeq S n)),
      pairForm1 (aC (oldSeq S n)) (dirichletDelta2 (S := oldSeq S n) hG ΩT[S, n] U
        (current (aC (oldSeq S n)) hG U) A) C =
      pairForm1 (aC (oldSeq S n)) A (dirichletDelta2 (S := oldSeq S n) hG ΩT[S, n] U
        (current (aC (oldSeq S n)) hG U) C))
    (ha₄ : 0 < a₄) {b₀ : ℝ} (hb₀ : 0 < b₀) (hblog : b₀ < Real.log 2)
    (hb5 : b₀ ≤ a₅) (hb4 : B_H * b₀ ≤ a₄) (hs1 : (S.L : ℝ) * B₅ * (Cpf * α + b₀) < c₄)
    (hs2 : (1 + 10 * B₅) * (Cpf * α + b₀) ≤ cb) (hs3 : 512 * (B₅ + Real.sqrt N * Cpf) * (Cpf * α + b₀) ≤ 1)
    (hCpf : 0 ≤ Cpf) (hα : 0 ≤ α) (hB₅ : 0 ≤ B₅) (hCJ : 0 ≤ CJ) (hBH : 0 ≤ B_H)
    (hreg : (S.L : ℝ) ^ 3 * ((1 + CJ) * (1 + 10 * B₅) * (Cpf * α + b₀)) ≤ aV0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ B : Form1 N (nn (hS S) S.mT S.k n), (∀ ν z, B ν z ∈ G.lieC) → ‖B‖ ≤ a8 →
      ‖pairForm1 (aC (oldSeq S n))
        (retainedCriticalLiftOne (S := oldSeq S n) hG U (constraintRowL S n (Bprime σ B)))
        (current (aC (oldSeq S n)) hG U)‖ ≤ C * ‖B‖ ^ 2 := by
  set ℓ : (retainedLayerBonds (oldSeq S n) ΩT[S, n] → Mat) →L[ℂ] ℂ := linPart (S := oldSeq S n) hG U with hℓ
  set C' : Form1 N (nn (hS S) S.mT S.k n) →L[ℂ] Form1 N (nn (hS S) S.mT S.k n) :=
    LinearMap.toContinuousLinearMap (CmapL σ) with hC'
  set K := ‖ℓ‖ * (‖constraintRowL (N := N) S n‖ * (2 * Lr (hS S) ^ 3 * Cul (hS S) rM) * ‖C'‖ ^ 2) with hK
  have hCul : 0 ≤ Cul (hS S) rM := by unfold Cul; positivity
  have hLr := Lr_pos (hS S)
  refine ⟨K, by positivity, fun B hB hBn => ?_⟩
  have hz := lift_current_Cmap_zero hGc hVG0 hmin hn hΩ2 hRM hh hm σ hσV hσc hσb hreal hLog hrM hrMG ha8 ha8p hAvgG hPair
    hCritT hΔ₂ ha₄ hb₀ hblog hb5 hb4 hs1 hs2 hs3 hCpf hα hB₅ hCJ hBH hreg B hB
  have hsplit : pairForm1 (aC (oldSeq S n))
      (retainedCriticalLiftOne (S := oldSeq S n) hG U (constraintRowL S n (Bprime σ B)))
      (current (aC (oldSeq S n)) hG U) =
      linCoord hG S n σ U B - ℓ (constraintRowL S n (σ.hmap (Dset σ (a7 (hS S) rM) (σ.Cmap B)))) := by
    have e1 : ℓ (constraintRowL S n (σ.hmap (Dset σ (a7 (hS S) rM) (σ.Cmap B)))) =
        pairForm1 (aC (oldSeq S n)) (retainedCriticalLiftOne (S := oldSeq S n) hG U
          (constraintRowL S n (σ.hmap (Dset σ (a7 (hS S) rM) (σ.Cmap B))))) (current (aC (oldSeq S n)) hG U) := rfl
    have e2 : linCoord hG S n σ U B = pairForm1 (aC (oldSeq S n)) (retainedCriticalLiftOne (S := oldSeq S n) hG U
          (constraintRowL S n (σ.Cmap B))) (current (aC (oldSeq S n)) hG U) := rfl
    have e3 : Bprime σ B = σ.Cmap B - σ.hmap (Dset σ (a7 (hS S) rM) (σ.Cmap B)) := rfl
    rw [e1, e2, e3, map_sub, map_sub, map_sub, LinearMap.sub_apply]
  rw [hsplit, hz, zero_sub, norm_neg]
  have hCa := (norm_Bprime_le σ hh hm hn hrM ha8 B hBn).1
  have ha7 := a7_pos (h := hS S) hrM
  have h1 := rem_bound S σ hh hm hn hrM (σ.Cmap B) (hCa.trans (by linarith))
  have h2 : ‖σ.Cmap B‖ ≤ ‖C'‖ * ‖B‖ := C'.le_opNorm B
  calc ‖ℓ (constraintRowL S n (σ.hmap (Dset σ (a7 (hS S) rM) (σ.Cmap B))))‖
      ≤ ‖ℓ‖ * ‖constraintRowL S n (σ.hmap (Dset σ (a7 (hS S) rM) (σ.Cmap B)))‖ := ℓ.le_opNorm _
    _ ≤ ‖ℓ‖ * (‖constraintRowL (N := N) S n‖ * (2 * Lr (hS S) ^ 3 * Cul (hS S) rM) * ‖σ.Cmap B‖ ^ 2) := by
        gcongr
    _ ≤ ‖ℓ‖ * (‖constraintRowL (N := N) S n‖ * (2 * Lr (hS S) ^ 3 * Cul (hS S) rM) * (‖C'‖ * ‖B‖) ^ 2) := by
        gcongr
    _ = K * ‖B‖ ^ 2 := by rw [hK]; ring

end

end RetainedUnit
end CoreLean
