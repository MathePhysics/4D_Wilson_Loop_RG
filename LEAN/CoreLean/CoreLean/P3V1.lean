module

public import CoreLean.P3V0
public import CoreLean.UnitLatticeVStatementT

@[expose] public section

/-! # `thm:unit-lattice`(v) on the torus: the form of the repaired statement

The statement `UnitLatticeVStatementT'` (P3V2b, after `ULVBody`, on the explicit families) is `UnitLatticeVStatementT` (core l. 7869–7878, 10648–10660) in the form in which the lemmata of
the walk layer prove it (FINDINGS 9 Dec 2026, 19:14):
* the order of the choices: the bound `r_max` of the radius of the coordinate settings first (`G`, `L` only), the numbers
  `c_cube, c_E, c_Γ, c'_Γ, a_w, γ_r` and the thresholds on `m₀, e₀, m_w, M⋆` next, then for every `m_M` the constants
  `B, δ` of the families and the bound `γ_U` of `γ` (the constants of `lem:unit-second-entry` depend on `m_M`);
* the local domains `𝔔_{ΓX}` of `lem:unit-second-entry` (`QGamXT`, reading the second entry on `□̃⁹`);
* the good quadruples with `K` a `2`-form and `ψ` with values in `𝔤^c` (as in `lem:unit-second-entry`);
* the hypotheses on the sequence of `lem:unit-inverse-walks` and `thm:walks` (`WalkSetting`, `27(20 + 2R_W)L ≤ R`, the
  thresholds `M₁, R₁, ϱ_b`, the old sequence wide), and `R_X = 50L`, `R_W = 200L`.
(b) is stated, as in `UnitLatticeVStatementT`, on the functions with values in `𝔤^c`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkBridge WalkLocal PartitionUnity MultiscaleAverages
  RetainedGauge RetainedUnit

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} (hG : G.LieInput)


end WalkFamilies
end CoreLean

end
