module

public import CoreLean.WalkSupportSet
public import CoreLean.USE0
public import CoreLean.AA3c

@[expose] public section

/-! # `lem:argument-admissible`(ii) (core l. 20586): the statement on a wide Dirichlet domain `Ω_D`

`WalkLemmaStatements.ArgumentAdmissibleIIStatement` with the repairs of FINDINGS (9 Dec 2026, 22:02), those of
`SpaceAdmissibleStatementT` (FINDINGS 9 Dec 02:21, 15:53, 15:58) carried over:
* the walk sequence `walkSeq S n m_w` with the Dirichlet domain the torus and the domains `QGamXT` (those of the proved
  `lem:unit-second-entry`, which read the second entry on `□̃⁹` only), and `10M < L^{m_𝕋}`;
* the exponents `β ≤ β_d < 1` (the Hölder moduli of `𝔔^γ_v` are read from those of `eq:local-divergence-size`);
* `K` a `2`-form (`K_{νμ} = -K_{μν}`);
* `M_w ≥ 6LR₁M₁` with `R₁ = 21L` (the core's `M_w ≥ ϱ_s ≥ 6LR₁M₁`, `lem:local-units`, used in the step "The gauge of
  the cube"; `M₁ = L^{m₁}` and `R₁` are those of `prop:landau-variants`, `retained_landau_box`).
* the bounds of `A'` and the five numbers `eq:local-divergence-size` are asked on `Y^♯` only (`FormBoundOn`, `LocalSizeAt`): the quotients of
  `𝔔^γ_v(□)` run over the pairs of cells of `□̃⁹`, whose boxes lie in `Y^♯`. The gauge field is regular on `Y^{♯∼}`, where the gauges of the
  walk cubes are formed.
* `ArgumentAdmissibleIIStatementT`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkLocal SFBounds BlockFormDirichlet WalkBridge PartitionUnity
  SequenceOperators CompressedInverse RetainedUnit ConcretePairing MultiscaleAverages RetainedGauge PairConcrete
  RetainedSmallField LatticePaths RetainedVariational

variable {N : ℕ} [NeZero N]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

open Classical in
/-- **`lem:argument-admissible`(ii)** (core l. 20586) on a wide Dirichlet domain `Ω_D`, with the repairs of the module documentation. -/
def ArgumentAdmissibleIIStatementT (G : GaugeGroup N) (hG : G.LieInput) : Prop :=
  ∀ R₀ : SeqDom, 28 ≤ R₀.L → ∃ (c5' B2' : ℝ) (m₁ : ℕ), 0 < c5' ∧ 0 ≤ B2' ∧
  ∀ (S : SeqDom) (n : ℕ), S.L = R₀.L → n ≤ S.k → S.Ω (n + 2) = ∅ → 10 * S.L ^ S.mM < S.L ^ S.mT →
  ∀ (mw RW : ℕ) (hmw : mw ≤ (oldSeq S n).mM), (20 + 2 * RW) * S.L * S.L ^ mw ≤ S.L ^ S.mM →
    6 * S.L * (21 * S.L) * S.L ^ m₁ ≤ S.L ^ mw →
  ∀ (hC : RetainedBaseCells (oldSeq S n) mw),
  ∀ (hM : 12 ≤ (walkSeq S n mw hmw hC).L ^ (walkSeq S n mw hmw hC).mM)
    (hR : 12 * (walkSeq S n mw hmw hC).L ≤ (walkSeq S n mw hmw hC).R)
    {ΩD : Set (Tor (ellT (walkSeq S n mw hmw hC).L (walkSeq S n mw hmw hC).mT))} (hD : GridDirichlet (walkSeq S n mw hmw hC) hM hR ΩD) [Fact (S.IsWide ΩD)],
  ∀ (ccube cE cGam cGam' γ β βd : ℝ) (RX : ℕ), 0 < cGam' → cGam' ≤ cGam → cGam ≤ cE → cE ≤ ccube →
    ccube ≤ 1 / 48 → 0 < γ → 0 < β → β ≤ βd → βd < 1 →
  let 𝔔 := QGamXT (hM := hM) (hR := hR) (N := N) G ccube cE RX cGam RW n cGam' γ β
  ∀ (Ysh : Set (Tor (ellT S.L S.mT))), IsCubeUnion S (gridSide S (S.L ^ S.mM) n) Ysh →
  ∀ (W : Set (Site (SequenceAverages.N0 S))), IsWalkSupport S n mw RW ΩD W →
  let Yt := tilde S (gridSide S (S.L ^ S.mM) n) Ysh ∩ latSupport S W
  let a := fun x : Site (SequenceAverages.N0 S) => vectorBlockSpacing S x
  ∀ (U : Config N (SequenceAverages.N0 S)) (A' : Form1 N (SequenceAverages.N0 S)) (K : Form2 N (SequenceAverages.N0 S))
    (ψ : Form0 N (SequenceAverages.N0 S)) (p : Form1 N (SequenceAverages.N0 S)) (t n' γ₀ : ℝ),
    (∀ μ x, U μ x ∈ G.carrier) → (∀ μ x, A' μ x ∈ G.lieC) → (∀ μ ν x, K ν μ x = -K μ ν x) →
    -- `eq:argument-regular`
    (∀ μ ν x, μ ≠ ν → PlaqIn (fineSet S Yt) μ ν x →
      hs ((plaq U μ ν x : Mat) - 1) ≤ t * (SequenceAverages.a0 S / a x) ^ 2) →
    (∀ μ x, IsInteriorBond S (fineSet S Yt) μ x → a x ^ 3 * ‖current (PairConcrete.aC S) hG U μ x‖ ≤ t) →
    FormBoundOn S (fineSet S (Ysh ∩ latSupport S W)) U A' n' →
    LocalSizeAt (Ysh ∩ latSupport S W) U βd γ₀ K ψ p →
  let Ub := AverageHolo.moveC U (PairConcrete.aC S • A')
  let aC := PairConcrete.aC S
  let p'' : Form1 N (SequenceAverages.N0 S) := fun μ x =>
    if IsInteriorBond S (fineSet S (Ysh ∩ latSupport S W)) μ x then
      p μ x + (Ds2 aC U K μ x - Ds2 aC Ub K μ x) + (D0 aC U ψ μ x - D0 aC Ub ψ μ x)
    else 0
  let Mstar : ℝ := (2 * RW + 20) * S.L * (S.L : ℝ) ^ mw + 2 * (S.L : ℝ) ^ m₁
  let Φ : Quad (walkSeq S n mw hmw hC) N := ⟨Ub, K, ψ, p''⟩
  Mstar * t ≤ c5' → 2 * (S.L : ℝ) ^ 2 * B2' * Mstar * t + (S.L : ℝ) ^ 2 * n' < cGam' →
    16 * (S.L : ℝ) ^ 3 * γ₀ < γ →
  Admissible hD RW 𝔔 (fineSet S Ysh) Φ ∧
  ∀ z : ℂ, 2 * (S.L : ℝ) ^ 2 * B2' * Mstar * t + (S.L : ℝ) ^ 2 * (1 + ‖z‖) * n' < cGam' →
    16 * (S.L : ℝ) ^ 3 * (1 + ‖z‖) * γ₀ < γ →
    Admissible hD RW 𝔔 (fineSet S Ysh) (Quad.mix (S := walkSeq S n mw hmw hC) U A' K ψ p'' z)

end WalkFamilies
end CoreLean

end
