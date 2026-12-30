module

public import CoreLean.PolarisationChart
public import CoreLean.BGA1
public import CoreLean.BGA3

@[expose] public section

/-! # `lem:background-admissible`, BGA4: the background quadruple is admissible

`lem:background-admissible` (core l. 11149), the admissibility: a configuration with values in `G` which is regular for
the new sequence on a support `W` of the step with the constant `α` (for `U_{n+1}`, `α = B₃ε₁`, the remark after `def:step-setting`) gives the
quadruple `(U, 0, 0, J(U))` on `T^{(0)}` admissible for `𝔔_{ΓX}` formed with `c'_Γ` and `γ`, when
`M_⋆L³α ≤ c'_5`, `2L²B'_2M_⋆L³α < c'_Γ` and `L³α < γ` (`eq:background-admissible`, with the constants `c'_5`, `B'_2` of
the gauge on the cover box and its bound `M_⋆` of the side of the box, `M_⋆ ≤ 2M`). The proof is the core's: the
plaquettes and the current near a cube of scale `j` are bounded at the index `j - 1` (`current_near_walk`), the
configuration is small on the cubes of the walks (`background_small`), and the second entry is at most
`L³α` on `□̃⁹` (`vxSize_background`).
* `background_admissible`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkLocal SFBounds BlockFormDirichlet WalkBridge PartitionUnity
  SequenceOperators CompressedInverse RetainedUnit ConcretePairing MultiscaleAverages RetainedGauge PairConcrete
  RetainedSmallField LatticePaths RetainedVariational AverageHolo

variable {N : ℕ} [NeZero N]
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- **`lem:background-admissible`**, the admissibility of the background quadruple (see the module documentation). -/
theorem background_admissible (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (R₀ : SeqDom) (hR₀ : 28 ≤ R₀.L) :
    ∃ (c5' B2' : ℝ) (m₁ : ℕ), 0 < c5' ∧ 0 ≤ B2' ∧
    ∀ (S : SeqDom) (n : ℕ), S.L = R₀.L → n ≤ S.k → 10 * S.L ^ S.mM < S.L ^ S.mT →
    ∀ (mw RW : ℕ) (hmw : mw ≤ (oldSeq S n).mM), (20 + 2 * RW) * S.L * S.L ^ mw ≤ S.L ^ S.mM →
      6 * S.L * (21 * S.L) * S.L ^ m₁ ≤ S.L ^ mw →
    ∀ (hC : RetainedBaseCells (oldSeq S n) mw),
    ∀ (hM : 12 ≤ (walkSeq S n mw hmw hC).L ^ (walkSeq S n mw hmw hC).mM)
      (hR : 12 * (walkSeq S n mw hmw hC).L ≤ (walkSeq S n mw hmw hC).R)
      {ΩD : Set (Tor (ellT (walkSeq S n mw hmw hC).L (walkSeq S n mw hmw hC).mT))} (hD : GridDirichlet (walkSeq S n mw hmw hC) hM hR ΩD) [Fact (S.IsWide ΩD)],
    ∀ (ccube cE cGam cGam' γ β : ℝ) (RX : ℕ), cGam' ≤ cGam → cGam ≤ cE → cE ≤ ccube →
    ∀ (W : Set (Site (SequenceAverages.N0 S))), IsWalkSupport S n mw RW ΩD W →
    ∀ (U : Config N (SequenceAverages.N0 S)) (α : ℝ), 0 ≤ α → (∀ μ x, U μ x ∈ G.carrier) →
      RetainedBaseFieldBounds (S := S) hG W U α →
    let Mstar : ℝ := (2 * RW + 20) * S.L * (S.L : ℝ) ^ mw + 2 * (S.L : ℝ) ^ m₁
    Mstar * ((S.L : ℝ) ^ 3 * α) ≤ c5' → 2 * (S.L : ℝ) ^ 2 * B2' * Mstar * ((S.L : ℝ) ^ 3 * α) < cGam' →
    (S.L : ℝ) ^ 3 * α < γ →
    let Φ : Quad (walkSeq S n mw hmw hC) N := ⟨U, 0, 0, current (PairConcrete.aC S) hG U⟩
    Admissible hD RW (QGamXT (hM := hM) (hR := hR) G ccube cE RX cGam RW n cGam' γ β) Set.univ Φ ∧
      Admissible hD RW (QXT (hM := hM) (hR := hR) G ccube cE RX γ β) Set.univ Φ := by
  obtain ⟨c5', B2', m₁, hc5, hB2, hsmall⟩ := background_small G hG hGc hconn R₀ hR₀
  refine ⟨c5', B2', m₁, hc5, hB2, ?_⟩
  intro S n hSL hnk hT10 mw RW hmw hsz h126 hC hM hR ΩD hD hWD ccube cE cGam cGam' γ β RX hc1 hc2 hc3 W hW U α hα hUG hreg
    Mstar hM5 hcG hγ Φ
  have hL3 : (1 : ℝ) ≤ (S.L : ℝ) ^ 3 := one_le_pow₀ (by exact_mod_cast S.Lpos)
  have hle : α ≤ (S.L : ℝ) ^ 3 * α := le_mul_of_one_le_left hα hL3
  have hField : RetainedBaseFieldBounds (S := S) hG W U ((S.L : ℝ) ^ 3 * α) := fun j hj => by
    obtain ⟨h1, h2⟩ := hreg j hj
    exact ⟨fun μ ν x hP => (h1 μ ν x hP).trans (mul_le_mul_of_nonneg_right hle (sq_nonneg _)), fun μ x hx hx' h6 =>
      (h2 μ x hx hx' h6).trans (div_le_div_of_nonneg_right hle (pow_nonneg (Lattices.sp_pos S.Lpos j).le 3))⟩
  refine admissible_of_parts G hD RW n RX hc1 hc2 hc3 Set.univ Φ (fun q r hq hr _ => ?_) (fun q hq _ => ?_)
  · exact hsmall S n hSL hnk hT10 mw RW hmw hsz h126 hC hM hR hD cGam' W hW U ((S.L : ℝ) ^ 3 * α) (by positivity) hUG
      hField hM5 hcG Φ rfl q r hq hr
  · exact (vxSize_background hG hD hnk hsz hq hW hα hreg β).trans_lt hγ

end WalkFamilies
end CoreLean
