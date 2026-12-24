module

public import CoreLean.DT3
public import CoreLean.FT4
public import CoreLean.DD2

@[expose] public section

/-! # `cor:direct-terms`(i): the moved pair at the interior bonds

The proof of `cor:direct-terms`(i): "The moved pair on `X` is formed from `𝐀` on the bonds of `X` [...] if `ζ` vanishes
at the sites of `X`, the moved pair does not depend on `τ`", with "the second entry is formed at the interior bonds of
`X`". The pair spaces see the second entry at the interior bonds only (condition (iii) of `def:pair-space`), so a pair
with the same first entry and the same second entry there, with values in `𝔤^c`, lies in the same space
(`pairSpace₂_of_interior`). The second entry of the moved pair with `ψ' = 0` is `𝐉 + J(e^{ia₀𝐀}𝐔) − J(𝐔)`
(`movedSecond_zero`, `eq:current-expansion`), so at an interior bond it reads `𝐀` on the bonds of the plaquettes of the
bond, which are bonds of `X` (`nbhd_mem`); the first entry reads `𝐀` on the bonds of `X`. Hence two
fields which agree at the bonds with the first end in `X` give the same first entry and the same second entry at the
interior bonds (`movedPair_local`).
* `pairSpace₂_of_interior`, `movedSecond_zero`, `nbhd_mem`, `movedPair_local`. -/

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators LatticePaths PairConcrete
  RetainedVariational RetainedGauge

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

variable (S : SeqDom)

/-- **A pair with the first entry and the second entry at the interior bonds of a pair of `𝔘^c_j(X; α₀, α₁)`, and
with values in `𝔤^c`, lies in `𝔘^c_j(X; α₀, α₁)`.** -/
theorem pairSpace₂_of_interior {hG : G.LieInput} {Q : PairSetting hG S} {j : ℕ} {X : Set (Tor (ellT S.L S.mT))}
    {α₀ α₁ : ℝ} {p p' : PairOn (N := N) S X} (hp : p ∈ pairSpace₂ Q j X α₀ α₁) (h1 : p'.1 = p.1)
    (h2 : ∀ b : XBonds S X, IsInteriorBond S (fineSet S X) b.val.1 b.val.2 → p'.2 b = p.2 b)
    (hmem : ∀ b, p'.2 b ∈ G.lieC) : p' ∈ pairSpace₂ Q j X α₀ α₁ := by
  obtain ⟨U, A', hR⟩ := hp
  obtain ⟨p'1, p'2⟩ := p'
  simp only at h1 h2 hmem
  subst h1
  obtain ⟨hγ, K, ψ, pp, hD⟩ := hR.second_size
  refine ⟨U, A', hmem, hR.rep, hR.real_mem, hR.real_plaq, hR.real_boxes, hR.form_mem, hR.form_sup, hR.form_grad,
    hR.plaq_bound, ⟨hγ, K, ψ, pp, hD.K_mem, hD.ψ_mem, hD.p_mem, fun μ x hint => ?_, hD.K_sup, hD.K_holder,
      hD.ψ_sup, hD.ψ_holder, hD.p_sup, hD.K_skew⟩, hR.derived⟩
  rw [formValue_on S _ hint.1]
  dsimp only
  rw [h2 ⟨(μ, x), hint.1⟩ hint, ← formValue_on S p.2 hint.1]
  exact hD.eq μ x hint

omit [NeZero N] in
/-- **The second entry of the moved pair with `ψ' = 0`**: `𝐉 + J(e^{ia₀𝐀}𝐔) − J(𝐔)`. -/
theorem movedSecond_zero (hG : G.LieInput) (U : Config N (SequenceAverages.N0 S)) (J A : Form1 N (SequenceAverages.N0 S))
    (μ : Fin 4) (x : Site (SequenceAverages.N0 S)) :
    movedSecond S hG U J A 0 μ x =
      J μ x + (current (aC S) hG (expMul (aC S) A U) μ x - current (aC S) hG U μ x) := by
  simp only [movedSecond, Fcur, D0_zero, Pi.zero_apply, add_zero]
  abel

/-- **The bonds of the plaquettes of an interior bond are bonds of the set.** -/
theorem nbhd_mem {W : Set (Site (SequenceAverages.N0 S))} {μ : Fin 4} {x : Site (SequenceAverages.N0 S)}
    (hint : IsInteriorBond S W μ x) {c : Fin 4 × Site (SequenceAverages.N0 S)} (hc : c ∈ nbhd S (μ, x)) :
    c ∈ supportBondSet S W := by
  simp only [nbhd, Set.mem_iUnion, Set.mem_union, plaqPos, Set.mem_insert_iff, Set.mem_singleton_iff] at hc
  obtain ⟨ν, hν, hc⟩ := hc
  obtain ⟨⟨a1, a2, a3, a4⟩, ⟨b1, b2, b3, b4⟩⟩ := hint.2 ν hν
  have a4' : x + unit _ ν + unit _ μ ∈ W := by rwa [add_right_comm]
  have b4' : x - unit _ ν + unit _ ν + unit _ μ ∈ W := by rwa [add_right_comm]
  rcases hc with (rfl | rfl | rfl | rfl) | (rfl | rfl | rfl | rfl)
  · exact ⟨a1, a3⟩
  · exact ⟨a3, a4'⟩
  · exact ⟨a2, a4⟩
  · exact ⟨a1, a2⟩
  · exact ⟨b1, b3⟩
  · exact ⟨b3, b4'⟩
  · exact ⟨b2, b4⟩
  · exact ⟨b1, b2⟩

omit [NeZero N] in
/-- **The moved pair reads the field at the bonds with the first end in `X`**: two such fields give the same first
entry and the same second entry at the interior bonds. -/
theorem movedPair_local (hG : G.LieInput) {X : Set (Tor (ellT S.L S.mT))} (q : PairOn (N := N) S X)
    {A A' : Form1 N (SequenceAverages.N0 S)} (hA : ∀ ν y, y ∈ fineSet S X → A ν y = A' ν y) :
    (movedPair S hG q A 0).1 = (movedPair S hG q A' 0).1 ∧
      ∀ b : XBonds S X, IsInteriorBond S (fineSet S X) b.val.1 b.val.2 →
        (movedPair S hG q A 0).2 b = (movedPair S hG q A' 0).2 b := by
  refine ⟨funext fun b => ?_, fun b hb => ?_⟩
  · show expU (Complex.I • (((a0 S : ℝ) : ℂ) • A b.val.1 b.val.2)) * _ =
      expU (Complex.I • (((a0 S : ℝ) : ℂ) • A' b.val.1 b.val.2)) * _
    rw [hA _ _ b.2.1]
  · show movedSecond S hG (pairConfig S q) (formValue S X q.2) A 0 b.val.1 b.val.2 =
      movedSecond S hG (pairConfig S q) (formValue S X q.2) A' 0 b.val.1 b.val.2
    rw [movedSecond_zero, movedSecond_zero, current_local S hG (expMul (aC S) A (pairConfig S q))
      (expMul (aC S) A' (pairConfig S q)) b.val.1 b.val.2 fun c hc => ?_]
    show expU ((Complex.I * aC S) • A c.1 c.2) * _ = expU ((Complex.I * aC S) • A' c.1 c.2) * _
    rw [hA _ _ (nbhd_mem S hb hc).1]

end RetainedSmallField
end CoreLean

end
