module

public import CoreLean.BGA3
public import CoreLean.PolarisationChart

@[expose] public section

/-! # `lem:background-admissible`, BGA4: the background quadruple is admissible

`lem:background-admissible` (core l. 11149), the admissibility: a configuration with values in `G` which is regular for
the new sequence with the constant `α` (for `U_{n+1}`, `α = B₃ε₁`, the remark after `def:step-setting`) gives the
quadruple `(U, 0, 0, J(U))` on `T^{(0)}` admissible for `𝔔_{ΓX}` formed with `c'_Γ` and `γ`, when
`M_⋆L³α ≤ c'_5`, `2L²B'_2M_⋆L³α < c'_Γ` and `L³α < γ` (`eq:background-admissible`, with the constants `c'_5`, `B'_2` of
the gauge on the cover box and its bound `M_⋆` of the side of the box, `M_⋆ ≤ 2M`). The proof is the core's: the
plaquettes and the current near a cube of scale `j` are bounded at the index `j - 1` (`regular_argument`), the
configuration is small on the cubes of the walks (`argument_small` with the form `0`), and the second entry is at most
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
    ∀ (S : SeqDom) (n : ℕ), S.L = R₀.L → n < S.k → 10 * S.L ^ S.mM < S.L ^ S.mT →
    ∀ (mw RW : ℕ) (hmw : mw ≤ (oldSeq S n).mM), (20 + 2 * RW) * S.L * S.L ^ mw ≤ S.L ^ S.mM →
      6 * S.L * (21 * S.L) * S.L ^ m₁ ≤ S.L ^ mw →
    ∀ (hC : RetainedBaseCells (oldSeq S n) mw),
    ∀ (hM : 12 ≤ (walkSeq S n mw hmw hC).L ^ (walkSeq S n mw hmw hC).mM)
      (hR : 12 * (walkSeq S n mw hmw hC).L ≤ (walkSeq S n mw hmw hC).R)
      (hD : GridDirichlet (walkSeq S n mw hmw hC) hM hR
        (Set.univ : Set (Tor (ellT (walkSeq S n mw hmw hC).L (walkSeq S n mw hmw hC).mT)))),
    ∀ (ccube cE cGam cGam' γ β : ℝ) (RX : ℕ), cGam' ≤ cGam → cGam ≤ cE → cE ≤ ccube →
    ∀ (U : Config N (SequenceAverages.N0 S)) (α : ℝ), 0 ≤ α → RegularField S hG U α →
    let Mstar : ℝ := (2 * RW + 20) * S.L * (S.L : ℝ) ^ mw + 2 * (S.L : ℝ) ^ m₁
    Mstar * ((S.L : ℝ) ^ 3 * α) ≤ c5' → 2 * (S.L : ℝ) ^ 2 * B2' * Mstar * ((S.L : ℝ) ^ 3 * α) < cGam' →
    (S.L : ℝ) ^ 3 * α < γ →
    let Φ : Quad (walkSeq S n mw hmw hC) N := ⟨U, 0, 0, current (PairConcrete.aC S) hG U⟩
    Admissible hD RW (QGamXT (hM := hM) (hR := hR) G ccube cE RX cGam RW n cGam' γ β) Set.univ Φ ∧
      Admissible hD RW (QXT (hM := hM) (hR := hR) G ccube cE RX γ β) Set.univ Φ := by
  obtain ⟨c5', B2', m₁, hc5, hB2, hsmall⟩ := argument_small G hG hGc hconn R₀ hR₀
  refine ⟨c5', B2', m₁, hc5, hB2, ?_⟩
  intro S n hSL hnk hT10 mw RW hmw hsz h126 hC hM hR hD ccube cE cGam cGam' γ β RX hc1 hc2 hc3 U α hα hreg Mstar
    hM5 hcG hγ Φ
  -- `2 ≤ RM` for the separation
  have hR2 : 2 ≤ S.R * S.L ^ S.mM := by
    have h1 := walkSeq_R_ge S n mw RW hmw hC hsz
    have h2 : (walkSeq S n mw hmw hC).R ≤ S.R * S.L ^ S.mM := by
      change S.R * S.L ^ (S.mM - mw) ≤ S.R * S.L ^ S.mM
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right S.Lpos (Nat.sub_le _ _))
    have h3 : 2 ≤ (20 + 2 * RW) * S.L := by have := S.Lpos; nlinarith
    omega
  have hra := regular_argument hG S hR2 hα hreg
  have ht : 0 ≤ (S.L : ℝ) ^ 3 * α := by positivity
  have hUG : ∀ μ x, U μ x ∈ G.carrier := fun μ x => hreg.1 μ x
  have hz : ∀ x : Site (SequenceAverages.N0 S), vectorBlockSpacing S x * ‖fun μ => (0 : Form1 N _) μ x‖ +
      vectorBlockSpacing S x ^ 2 * ‖fun q : Fin 4 × Fin 4 =>
        Transports.gradU (PairConcrete.aC S) U (0 : Form1 N _) q x‖ ≤ 0 := fun x => by
    have e1 : (fun μ => (0 : Form1 N (SequenceAverages.N0 S)) μ x) = 0 := rfl
    have e2 : (fun q : Fin 4 × Fin 4 => Transports.gradU (PairConcrete.aC S) U (0 : Form1 N _) q x) = 0 := by
      funext q
      funext y
      simp [Transports.gradU, Dfw, Ad]
    rw [e1, e2, norm_zero, norm_zero, mul_zero, mul_zero, add_zero]
  refine admissible_of_parts G hD RW n RX hc1 hc2 hc3 Set.univ Φ (fun q r hq hr _ => ?_) (fun q hq _ => ?_)
  · exact hsmall S n hSL hnk hT10 mw RW hmw hsz h126 hC hM hR hD cGam' Set.univ (isCubeUnion_univ S S.mM n) U
      ((S.L : ℝ) ^ 3 * α) ht hUG (fun μ ν x h _ => hra.1 μ ν x h) (fun μ x _ => hra.2 μ x) hM5 0 0
      (fun _ _ => (G.lieCSubmodule hG).zero_mem) le_rfl (fun x _ => hz x) (by simpa using hcG) Φ
      (by show U = moveC U (PairConcrete.aC S • (0 : Form1 N _)); rw [smul_zero, moveC_zero]) q r hq hr (fun _ _ => Set.mem_univ _)
  · exact (vxSize_background hG hD hnk hsz hq hα hreg β).trans_lt hγ

end WalkFamilies
end CoreLean
