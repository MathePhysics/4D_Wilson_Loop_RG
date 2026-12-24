module

public import CoreLean.WalkLemmaStatements
public import CoreLean.SBW61

@[expose] public section

/-! # The statement of `lem:scalar-block-inverse-walks` at `Ω_D = 𝕋`

BALABAN_CORE.tex, l. 9922–9928. `ScalarBlockInverseWalksStatementT` is the first clause of `WalkStructureStatement`
(`WalkLemmaStatements.lean`) with the torus as the Dirichlet domain (decision (A) of the plan of §10, as for
`SupWalksStatementT`), in the setting of `lem:scalar-walk-expansion` as `SupWalksStatementT` states it:
* the hypothesis `c₁N''θ_C ≤ ½`, which the core states to hold "for `M_w` larger than a number which depends on `L` and
  `G` only", is the threshold `m_w ≤ m_M` of the block size `M_w = L^{m_M}`; since `N''` grows with `R_W`, the radius
  `R_W` is quantified before the constants (in the core `R_W = 200L` is fixed by `L`; FINDINGS, 8 Dec 2026, 12:09);
* the walks have the radii `0` and `2` (the terms `𝒵_□`, `𝒵'_□` of the proof are formed with the radius `2`), so
  `2 ≤ R_W` (core l. 9690: `R_W = 4R_X = 200L`), and the count `N''` of `lem:walk-expansion-product` uses the separation
  `27(20 + 2R_W)L ≤ R` (`M ≥ (20 + 2R_W)LM_w`, core l. 9690);
* the block inverse is `(Q'G'²Q'^*)^{-1}` of the formalisation, `blockSiteInverse` (the compressed inverse on the
  `𝔤`-valued data at the points of `𝐁`, carried to the sites), an operator of data, with the block norm `‖μ(y)‖`
  (`pointDataKind`). -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages WalkBridge WalkLocal PartitionUnity SmallFieldDecay CompressedInverse

variable {N : ℕ} [NeZero N]

open Classical in
/-- **`lem:scalar-block-inverse-walks`** (core l. 9922) at `Ω_D = 𝕋`: the family of walk terms on `𝔔_w`, as maps of
data, of the proof (the walks `sbiWalk`, the terms `sbiOp` formed with the families `supKA`, `supKG` of
`lem:sup-walks` and the walks `(□, 0)`, `(□, 2)` of one cube), with the constants `(2B_sf, -4, 2^{-8}δ_sf)`, is an
expansion of `(Q'G'²Q'^*)^{-1}` at every admissible quadruple on `T^{(0)}` whose configuration is as in `thm:walks`. -/
def ScalarBlockInverseWalksStatementT (G : GaugeGroup N) (hG : G.LieInput) : Prop :=
  ∀ R₀ : SeqDom, 28 ≤ R₀.L → ∀ (RW : ℕ) (hRW : 2 ≤ RW),
  ∃ (m₀ e₀ mw : ℕ) (aw cw Bsf δsf : ℝ), 0 < aw ∧ 0 < cw ∧ 0 < Bsf ∧ 0 < δsf ∧
  ∀ S : SeqDom, S.L = R₀.L → ∀ (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R) {e m' : ℕ} (hme : m' + 1 ≤ e)
    (heM : e + 1 ≤ S.mM),
    10 * S.L ^ S.mM < S.L ^ S.mT → 2 ≤ e → m₀ ≤ m' → e₀ ≤ e → mw ≤ S.mM → 21 * R₀.L ≤ S.L ^ (e - m') →
    (∀ l, 4 * SequenceAverages.hS S + 4 ≤ MultiscaleAverages.nn (SequenceAverages.hS S) S.mT S.k l) →
    21 * (S.L : ℝ) * (S.L : ℝ) ^ S.mM ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) →
  27 * ((20 + 2 * RW) * S.L) ≤ S.R →
  ∀ (hD : GridDirichlet S hM hR (Set.univ : Set (Tor (ellT S.L S.mT)))),
  let 𝔔 := Qw (hM := hM) (hR := hR) (N := N) G cw
  let D := S.ef ⁻¹' (Set.univ : Set (Tor (ellT S.L S.mT)))
  let Cinv := fun U : Config N (SequenceAverages.N0 S) =>
    LinearMap.toContinuousLinearMap (blockSiteInverse hG S D U)
  let good := fun Φ : Quad S N => Admissible hD RW 𝔔 Set.univ Φ ∧ WalkConfig G S Set.univ aw Φ.U
  ∃ b : SbiIdx hD (supWalk hD RW) (supWalk hD RW) (cubeWalk hD RW 0 (Nat.zero_le _)) (cubeWalk hD RW 2 hRW)
      (cubeWalk hD RW 2 hRW) (cubeWalk hD RW 0 (Nat.zero_le _)) (cubeWalk hD RW 0 (Nat.zero_le _)) → ℝ,
    IsWalkFamily G pointDataKind pointDataKind 𝔔 (2 * Bsf) (-4) (δsf / 2 ^ 8)
      (sbiWalk hD (cubeWalk hD RW 0 (Nat.zero_le _)) (cubeWalk hD RW 0 (Nat.zero_le _))) b
      (sbiOp hG hme heM hD (supKA hme heM hD) (supKG hme heM hD)) ∧
    ∀ Φ, good Φ → IsWalkExpansion (sbiOp hG hme heM hD (ωA := supWalk hD RW) (ωG := supWalk hD RW)
      (ωQ := cubeWalk hD RW 0 (Nat.zero_le _)) (ωZ1 := cubeWalk hD RW 2 hRW) (ωZ2 := cubeWalk hD RW 2 hRW)
      (ωE := cubeWalk hD RW 0 (Nat.zero_le _)) (ωI := cubeWalk hD RW 0 (Nat.zero_le _))
      (supKA hme heM hD) (supKG hme heM hD)) Φ (Cinv Φ.U)

end WalkFamilies
end CoreLean

end
