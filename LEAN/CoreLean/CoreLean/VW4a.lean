module

public import CoreLean.VW3e7

@[expose] public section

/-! # `lem:vertex-walks` at `Ω_D = 𝕋`: the statement

BALABAN_CORE.tex, l. 10172–10183. `VertexWalksStatementT` states `lem:vertex-walks` with the torus as the Dirichlet
domain, in the setting of `DivergenceWalksStatementT`, with three repairs of `VertexWalksStatement`:
* the local domains are `QvT` (FINDINGS 9 Dec 02:21: `Qv` reads `K` and `p` on plaquettes and bonds leaving `□̃⁹`);
* the good quadruples carry a `2`-form `K` (`K_{νμ} = -K_{μν}`) and a `𝔤^c`-valued `ψ`, and the `𝐉`-only clause is
  stated for two quadruples with antisymmetric `K` (FINDINGS 9 Dec 02:46 for `K`; for `ψ`, the identity
  `f_{𝔰_A} = Δ'_π(𝐔, 𝐉)A` uses `π₀[ψ, λ_A] = [ψ, λ_A]`, which needs `ψ` in `𝔤^c`, `dirichletDeltaPi_divergence_vertex`);
* the block size `M_w = L^{m_M}` is quantified before `C_vx`, which contains `C_u` of `lem:local-units`(ii) through
  the family of `D^*_𝐔h_□²` (as in `DivergenceWalksStatementT`, FINDINGS 9 Dec 02:18 (c)).
The constants `(C_vx, 0, (½)⁶¼δ₀)`, `(C_vx, 1, (½)⁷¼δ₀)`, `(C_vxγ, -1, (½)^{13}¼δ₀)` are those of the core.
The statement `VertexWalksStatementT` itself is in `VW4g4a`, after the constructors of its families. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages WalkBridge WalkLocal PartitionUnity SmallFieldDecay CompressedInverse
open SequenceOperators ConcretePairing SFBounds PairConcrete

variable {N : ℕ} [NeZero N]

end WalkFamilies
end CoreLean

end
