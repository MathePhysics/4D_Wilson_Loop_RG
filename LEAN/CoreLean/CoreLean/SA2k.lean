module

public import CoreLean.SA2i

@[expose] public section

/-! # `lem:space-admissible`, SA2k: the smallness of `q_t`

The configuration of `q_t` is `e^{ia₀(A'_R + itA'_I)}U`, the configuration of the pair with the complex part
`A'_R + itA'_I`; its numbers (ii) of `def:pair-space` are at most `(1 + |t|)α₁` (the values and the covariant gradient of
`X_R + itX_I` are those of `X` multiplied by at most `1 + |t|`, the transports of `U` being unitary), so the units, the
real part and the complex part give its smallness with `α₁` replaced by `(1 + |t|)α₁`.
* `formValue_mix`, `sup1On_mix_le`, `supGradOn_mix_le`, `qSmall_mix`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkLocal SFBounds BlockFormDirichlet WalkBridge PartitionUnity
  SequenceOperators CompressedInverse RetainedUnit ConcretePairing MultiscaleAverages RetainedGauge PairConcrete
  RetainedSmallField LatticePaths RetainedVariational Transports AverageHolo Set

variable {N : ℕ} [NeZero N]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

lemma formValue_mix {S : SeqDom} {Z : Set (Tor (ellT S.L S.mT))} (A' : XBonds S Z → Mat) (t : ℂ) (μ : Fin 4)
    (x : Site (SequenceAverages.N0 S)) :
    formValue S Z (fun b => mixMat t (A' b)) μ x = mixMat t (formValue S Z A' μ x) := by
  unfold formValue
  split_ifs <;> simp

lemma sup1On_mix_le {S : SeqDom} {Z : Set (Tor (ellT S.L S.mT))} (A' : XBonds S Z → Mat) (t : ℂ) {j : ℕ} {α₁ : ℝ}
    (hα₁ : 0 ≤ α₁) (hsup : sp S.L S.k j * sup1On S Z (formValue S Z A') ≤ α₁) :
    sp S.L S.k j * sup1On S Z (formValue S Z (fun b => mixMat t (A' b))) ≤ (1 + ‖t‖) * α₁ := by
  have hs0 : 0 < sp S.L S.k j := by simp only [sp]; have := eta_pos (k := S.k) S.Lpos; have := S.Lpos; positivity
  rw [mul_comm, ← le_div_iff₀ hs0]
  refine (supOn_le_iff (by positivity)).2 fun q hq => ?_
  rw [formValue_mix, le_div_iff₀ hs0]
  have h := formValue_le hsup hq.1 hq.2
  calc ‖mixMat t (formValue S Z A' q.1 q.2)‖ * sp S.L S.k j ≤ (1 + ‖t‖) * ‖formValue S Z A' q.1 q.2‖ *
      sp S.L S.k j := by gcongr; exact mixMat_norm_le t _
    _ = (1 + ‖t‖) * (sp S.L S.k j * ‖formValue S Z A' q.1 q.2‖) := by ring
    _ ≤ (1 + ‖t‖) * α₁ := by gcongr

lemma supGradOn_mix_le (G : GaugeGroup N) {S : SeqDom} {Z : Set (Tor (ellT S.L S.mT))}
    {Ur : Config N (SequenceAverages.N0 S)} (hUr : ∀ μ x, Ur μ x ∈ G.carrier) (A' : XBonds S Z → Mat) (t : ℂ)
    {j : ℕ} {α₁ : ℝ} (hα₁ : 0 ≤ α₁) (hgrad : sp S.L S.k j ^ 2 * supGradOn S Z Ur (formValue S Z A') ≤ α₁) :
    sp S.L S.k j ^ 2 * supGradOn S Z Ur (formValue S Z (fun b => mixMat t (A' b))) ≤ (1 + ‖t‖) * α₁ := by
  have hs0 : 0 < sp S.L S.k j ^ 2 := by
    simp only [sp]; have := eta_pos (k := S.k) S.Lpos; have := S.Lpos; positivity
  rw [mul_comm, ← le_div_iff₀ hs0]
  refine (supOn_le_iff (by positivity)).2 fun q hq => ?_
  have hle : ‖Transports.gradU (aC S) Ur (formValue S Z A') (q.1, q.2.1) q.2.2‖ ≤ supGradOn S Z Ur (formValue S Z A') :=
    le_supOn (P := fun q : Fin 4 × Fin 4 × Site (SequenceAverages.N0 S) => PlaqIn (fineSet S Z) q.1 q.2.1 q.2.2)
      (f := fun q => ‖Transports.gradU (aC S) Ur (formValue S Z A') (q.1, q.2.1) q.2.2‖) hq
  have e : Transports.gradU (aC S) Ur (formValue S Z (fun b => mixMat t (A' b))) (q.1, q.2.1) q.2.2 =
      (aC S)⁻¹ • mixMat t (Ad (Ur q.1 q.2.2) (formValue S Z A' q.2.1 (q.2.2 + unit _ q.1)) -
        formValue S Z A' q.2.1 q.2.2) := by
    simp only [Transports.gradU, Dfw, formValue_mix]
    rw [Ad_mixMat (G.unitary _ (hUr _ _)), mixMat_sub]
  have e2 : Transports.gradU (aC S) Ur (formValue S Z A') (q.1, q.2.1) q.2.2 =
      (aC S)⁻¹ • (Ad (Ur q.1 q.2.2) (formValue S Z A' q.2.1 (q.2.2 + unit _ q.1)) - formValue S Z A' q.2.1 q.2.2) := by
    simp only [Transports.gradU, Dfw]
  show ‖Transports.gradU (aC S) Ur (formValue S Z (fun b => mixMat t (A' b))) (q.1, q.2.1) q.2.2‖ ≤ _
  rw [e, norm_smul]
  rw [e2, norm_smul] at hle
  have hsup : supGradOn S Z Ur (formValue S Z A') ≤ α₁ / sp S.L S.k j ^ 2 := by
    rw [le_div_iff₀ hs0, mul_comm]; exact hgrad
  calc ‖(aC S)⁻¹‖ * ‖mixMat t _‖ ≤ ‖(aC S)⁻¹‖ * ((1 + ‖t‖) * ‖Ad (Ur q.1 q.2.2)
      (formValue S Z A' q.2.1 (q.2.2 + unit _ q.1)) - formValue S Z A' q.2.1 q.2.2‖) := by
        gcongr; exact mixMat_norm_le t _
    _ = (1 + ‖t‖) * (‖(aC S)⁻¹‖ * ‖Ad (Ur q.1 q.2.2) (formValue S Z A' q.2.1 (q.2.2 + unit _ q.1)) -
        formValue S Z A' q.2.1 q.2.2‖) := by ring
    _ ≤ (1 + ‖t‖) * (α₁ / sp S.L S.k j ^ 2) := by gcongr; exact hle.trans hsup
    _ = (1 + ‖t‖) * α₁ / sp S.L S.k j ^ 2 := by ring

open Classical in
/-- **The smallness of `q_t` on `□̃^{r+9}`.** -/
theorem qSmall_mix (G : GaugeGroup N) (hG : G.LieInput) {S : SeqDom} {n mw RW : ℕ}
    {hmw : mw ≤ (oldSeq S n).mM} {hC : RetainedBaseCells (oldSeq S n) mw}
    {hM : 12 ≤ (walkSeq S n mw hmw hC).L ^ (walkSeq S n mw hmw hC).mM}
    {hR : 12 * (walkSeq S n mw hmw hC).L ≤ (walkSeq S n mw hmw hC).R}
    {ΩD : Set (Tor (ellT (walkSeq S n mw hmw hC).L (walkSeq S n mw hmw hC).mT))} (hD : GridDirichlet (walkSeq S n mw hmw hC) hM hR ΩD) [Fact (S.IsWide ΩD)]
    (hnk : n < S.k) (hsz : (20 + 2 * RW) * S.L * S.L ^ mw ≤ S.L ^ S.mM)
    {Z : Set (Tor (ellT S.L S.mT))} (hZ : IsCubeUnion S (gridSide S (S.L ^ S.mM) (n + 1)) Z)
    {Br α₀ α₁ c : ℝ} (hBr : 1 ≤ Br) (hα₀ : 0 < α₀) (hα₁ : 0 < α₁) (t : ℂ)
    (hc : 4 * (S.L : ℝ) ^ S.mM * Br * α₀ + 2 * (1 + ‖t‖) * α₁ < S.L * c)
    (U : SupportedConfig S (fineSet S Z) N) (hU : ∀ b, U b ∈ G.carrier) (A' : XBonds S Z → Mat)
    (hA' : ∀ b, A' b ∈ G.lieC)
    (hsup : sp S.L S.k (n + 1) * sup1On S Z (formValue S Z A') ≤ α₁)
    (hgrad : sp S.L S.k (n + 1) ^ 2 * supGradOn S Z (supportedConfigValue S (fineSet S Z) U) (formValue S Z A') ≤ α₁)
    (hbox : ∀ B : CoverGridBox, PairBox S Z (n + 1) B →
      BoxGaugeG G S (supportedConfigValue S (fineSet S Z) U) (n + 1) B
        (boxSide S (n + 1) B / sp S.L S.k (n + 1) * Br * α₀))
    {qc : Cube (walkSeq S n mw hmw hC) hM hR} (hqc : (toDomainsDirichlet _ hM hR hD).InD qc) {r : ℕ} (hr : r ≤ RW)
    (hsub : ∀ x ∈ enl qc (r + 9), S.ef x ∈ Z)
    (Φ : Quad (walkSeq S n mw hmw hC) N)
    (hΦ : Φ.U = moveC (supportedConfigValue S (fineSet S Z) U) (aC S • fun μ x => mixMat t (formValue S Z A' μ x))) :
    Φ ∈ QSmall G c (r + 9) qc := by
  set U' : SupportedConfig S (fineSet S Z) N := fun b => expU ((Complex.I * aC S) • mixMat t (A' b)) * U b with hU'
  set q' : PairOn (N := N) S Z := (U', fun _ => 0) with hq'
  have hc' : 4 * (S.L : ℝ) ^ S.mM * Br * α₀ + 2 * ((1 + ‖t‖) * α₁) < S.L * c := by
    have e : 2 * ((1 + ‖t‖) * α₁) = 2 * (1 + ‖t‖) * α₁ := by ring
    rw [e]; exact hc
  have hΦ' : Φ.U = pairConfig S q' := by
    rw [hΦ]
    funext μ x
    simp only [moveC, pairConfig, supportedConfigValue, formValue, Pi.smul_apply, hq', hU']
    split_ifs with h
    · rw [mul_smul]
    · simp
  exact qSmall_of_space G hG hD hnk hsz hZ hBr hα₀ (by positivity) hc' q' U (fun b => mixMat t (A' b))
    (fun b => rfl) (fun b => mixMat_mem_lieC G hG t (hA' b)) (sup1On_mix_le A' t hα₁.le hsup)
    (supGradOn_mix_le G (supportedValue_mem G hU) A' t hα₁.le hgrad) hbox hqc hr hsub Φ hΦ'

end WalkFamilies
end CoreLean

end
