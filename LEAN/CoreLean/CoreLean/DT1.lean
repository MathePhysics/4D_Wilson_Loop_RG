module

public import CoreLean.LR5
public import CoreLean.SS6a

@[expose] public section

/-! # `cor:direct-terms`(iii): the restriction to a domain of a pair of the step

`cor:direct-terms`(iii): "Let `j ≤ n`, `Y ∈ 𝐃_{n+1}` with `X ⊂ Y`, and `λ ≔ a_j/a_{n+1}`. The restriction to `X` of a
representative of `𝔘^c_{n+1}(Y; α'₀, α'₁)` with `6λα'₀ ≤ α₀` and `2λα'₁ ≤ α₁` is a representative of
`𝔘^c_j(X; ½α₀, ½α₁)`." Proof: "By Lemma `lem:restriction` the restriction of the representative to the bonds of `X`
is a representative of `𝔘^c_j(X; 3λα'₀, λα'₁)` [...] and this set is contained in `𝔘^c_j(X; ½α₀, ½α₁)` [...] since the
sets of Definition `def:pair-space` increase with the constants."

The monotonicity of the conditions (i)–(iv) in the constants (`PairSpaceRep.mono`, `pairSpace_mono`) and (iii)
(`direct_terms_iii`), from `restriction_pairSpace₂`.
* `IsOfSize.mono`, `PairSpaceRep.mono`, `pairSpace_mono`, `direct_terms_iii`. -/

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceOperators RetainedGauge RetainedVariational PairConcrete LatticePaths

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

variable {S : SeqDom} {hG : G.LieInput}

omit [NeZero N] in
theorem IsOfSize.mono {βd : ℝ} {X : Set (Tor (ellT S.L S.mT))} {U : Config N (SequenceAverages.N0 S)} {j : ℕ}
    {γ γ' : ℝ} {J : Form1 N (SequenceAverages.N0 S)} (h : IsOfSize S hG βd X U j γ J) (hγ : γ ≤ γ') :
    IsOfSize S hG βd X U j γ' J := by
  obtain ⟨hγ0, K, ψ, p, hD⟩ := h
  exact ⟨hγ0.trans hγ, K, ψ, p, hD.K_mem, hD.ψ_mem, hD.p_mem, hD.eq, hD.K_sup.trans hγ, hD.K_holder.trans hγ,
    hD.ψ_sup.trans hγ, hD.ψ_holder.trans hγ, hD.p_sup.trans hγ, hD.K_skew⟩

/-- **The conditions (i)–(iv) increase with the constants.** -/
theorem PairSpaceRep.mono {Q : PairSetting hG S} {j : ℕ} {X : Set (Tor (ellT S.L S.mT))} {α₀ α₁ γ₀ α₀' α₁' γ₀' : ℝ}
    {q : PairOn (N := N) S X} {U : SupportedConfig S (fineSet S X) N} {A' : XBonds S X → Mat}
    (h : PairSpaceRep Q j X α₀ α₁ γ₀ q U A') (h0 : α₀ ≤ α₀') (h1 : α₁ ≤ α₁') (h2 : γ₀ ≤ γ₀') :
    PairSpaceRep Q j X α₀' α₁' γ₀' q U A' := by
  have hsq : ∀ m : ℕ, 0 ≤ (a0 S / sp S.L S.k m) ^ 2 := fun m => sq_nonneg _
  refine ⟨h.second_mem, h.rep, h.real_mem, fun μ ν x h₁ h₂ => (h.real_plaq μ ν x h₁ h₂).trans
    (mul_le_mul_of_nonneg_right h0 (hsq j)), fun B hB => BoxGauge.mono (h.real_boxes B hB) ?_, h.form_mem,
    h.form_sup.trans h1, h.form_grad.trans h1, fun μ ν x h₁ h₂ => (h.plaq_bound μ ν x h₁ h₂).trans
    (mul_le_mul_of_nonneg_right h0 (hsq j)), h.second_size.mono h2, h.derived.mono h0⟩
  have hb : 0 ≤ boxSide S j B / sp S.L S.k j * Q.Br := by
    have := gridSide_pos S S.mM j
    have hsp := Lattices.sp_pos (k := S.k) S.Lpos j
    have hBr : 0 ≤ Q.Br := zero_le_one.trans Q.one_le_Br
    unfold boxSide
    positivity
  exact mul_le_mul_of_nonneg_left h0 hb

theorem pairSpace_mono {Q : PairSetting hG S} {j : ℕ} {X : Set (Tor (ellT S.L S.mT))} {α₀ α₁ α₀' α₁' : ℝ}
    (h0 : α₀ ≤ α₀') (h1 : α₁ ≤ α₁') : pairSpace₂ Q j X α₀ α₁ ⊆ pairSpace₂ Q j X α₀' α₁' := by
  rintro q ⟨U, A', hR⟩
  exact ⟨U, A', hR.mono h0 h1 h0⟩

/-- **`cor:direct-terms`(iii).** -/
theorem direct_terms_iii {Q : PairSetting hG S} {j n : ℕ} (hjn : j ≤ n) (hnk : n + 1 ≤ S.k)
    {X Y : Set (Tor (ellT S.L S.mT))} (hXY : X ⊆ Y) (hY : IsCubeUnion S (gridSide S (S.L ^ S.mM) (n + 1)) Y)
    {α₀ α₁ α₀' α₁' : ℝ} (hα₀' : 0 ≤ α₀')
    (h6 : 6 * (sp S.L S.k j / sp S.L S.k (n + 1)) * α₀' ≤ α₀) (h2 : 2 * (sp S.L S.k j / sp S.L S.k (n + 1)) * α₁' ≤ α₁)
    {q : PairOn (N := N) S Y} (hq : q ∈ pairSpace₂ Q (n + 1) Y α₀' α₁') :
    restrictPairTo S Y X q ∈ pairSpace₂ Q j X (α₀ / 2) (α₁ / 2) :=
  pairSpace_mono (by linarith only [h6]) (by linarith only [h2])
    (restriction_pairSpace₂ S hXY (Nat.lt_succ_of_le hjn) hnk hY hα₀' hq)

end RetainedSmallField
end CoreLean

end
