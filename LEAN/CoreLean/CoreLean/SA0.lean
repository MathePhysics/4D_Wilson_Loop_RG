import CoreLean.US15f7

/-! # `lem:space-admissible` (core l. 11125): the statement on the torus

`WalkLemmaStatements.SpaceAdmissibleStatement` with the repairs of FINDINGS (9 Dec 2026, 15:53 and 15:58):
* the walk sequence `walkSeq S n m_w` with the Dirichlet domain the torus and the domains `QGamXT`, `QXT` (those of the
  proved `lem:unit-second-entry`, which read the second entry on `□̃⁹` only);
* the exponents `β ≤ β_d < 1` (the Hölder moduli of `𝔔^γ_v` are read from those of the pair space);
* `K` a `2`-form (`K_{νμ} = -K_{μν}`);
* the gauges of the condition (i) of `def:pair-space` with `A ∈ 𝔤` on the bonds of the box (`BoxGaugeG`);
* `10M < L^{m_𝕋}` (the torus is larger than the cubes of the walks, as in the setting of `thm:unit-lattice`(v)).
* `BoxGaugeG`, `SpaceAdmissibleStatementT`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkLocal SFBounds BlockFormDirichlet WalkBridge PartitionUnity
  SequenceOperators CompressedInverse RetainedUnit ConcretePairing MultiscaleAverages RetainedGauge PairConcrete
  RetainedSmallField LatticePaths RetainedVariational

variable {N : ℕ} [NeZero N]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-- **The gauge of the condition (i) of `def:pair-space` on a box**, with the form `A` in `𝔤` on the bonds of the
box: `BoxGauge` and `A ∈ 𝔤` (the core writes `U^v = e^{ia₀A}` for a gauge field, with `A` a `𝔤`-valued form). -/
def BoxGaugeG (G : GaugeGroup N) (S : SeqDom) (U : Config N (SequenceAverages.N0 S)) (j : ℕ) (B : CoverGridBox)
    (K : ℝ) : Prop :=
  ∃ (v : CoverSite → GLN) (A : Fin 4 → CoverSite → Mat),
    (∀ x ∈ B.fineSites (boxWidth S j) 0, v x ∈ G.carrier) ∧
    (∀ μ x, x ∈ B.fineSites (boxWidth S j) 0 → x + coverUnit μ ∈ B.fineSites (boxWidth S j) 0 → A μ x ∈ G.lie) ∧
    (∀ μ x, x ∈ B.fineSites (boxWidth S j) 0 → x + coverUnit μ ∈ B.fineSites (boxWidth S j) 0 →
      v x * U μ (reduceCover (SequenceAverages.N0 S) x) * (v (x + coverUnit μ))⁻¹ =
        expU (Complex.I • ((a0 S : ℂ) • A μ x))) ∧
    (∀ μ x, x ∈ B.fineSites (boxWidth S j) 0 → x + coverUnit μ ∈ B.fineSites (boxWidth S j) 0 →
      sp S.L S.k j * ‖A μ x‖ ≤ K) ∧
    (∀ μ ν x, x ∈ B.fineSites (boxWidth S j) 0 → x + coverUnit μ ∈ B.fineSites (boxWidth S j) 0 →
      x + coverUnit ν ∈ B.fineSites (boxWidth S j) 0 →
      x + coverUnit μ + coverUnit ν ∈ B.fineSites (boxWidth S j) 0 →
      sp S.L S.k j ^ 2 * ‖((a0 S : ℂ))⁻¹ • (A ν (x + coverUnit μ) - A ν x)‖ ≤ K)

open Classical in
/-- **`lem:space-admissible`** (core l. 11125) on the torus, with the repairs of the module documentation. -/
def SpaceAdmissibleStatementT (G : GaugeGroup N) (hG : G.LieInput) : Prop :=
  ∀ (S : SeqDom) (n : ℕ), 28 ≤ S.L → n < S.k → S.Ω (n + 2) = ∅ → 10 * S.L ^ S.mM < S.L ^ S.mT →
  ∀ (mw RW : ℕ) (hmw : mw ≤ (oldSeq S n).mM), (20 + 2 * RW) * S.L * S.L ^ mw ≤ S.L ^ S.mM →
  ∀ (hC : RetainedBaseCells (oldSeq S n) mw),
  ∀ (hM : 12 ≤ (walkSeq S n mw hmw hC).L ^ (walkSeq S n mw hmw hC).mM)
    (hR : 12 * (walkSeq S n mw hmw hC).L ≤ (walkSeq S n mw hmw hC).R)
    (hD : GridDirichlet (walkSeq S n mw hmw hC) hM hR
      (Set.univ : Set (Tor (ellT (walkSeq S n mw hmw hC).L (walkSeq S n mw hmw hC).mT)))),
  ∀ (ccube cE cGam cGam' γ β βd : ℝ) (RX : ℕ), 0 < cGam' → cGam' ≤ cGam → cGam ≤ cE → cE ≤ ccube →
    ccube ≤ 1 / 48 → 0 < γ → 0 < β → β ≤ βd → βd < 1 →
  let 𝔔 := QGamXT (hM := hM) (hR := hR) (N := N) G ccube cE RX cGam RW n cGam' γ β
  let 𝔔X := QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β
  ∀ (Z : Set (Tor (ellT S.L S.mT))), Z ⊆ S.Ω (n + 1) → IsCubeUnion S (gridSide S (S.L ^ S.mM) (n + 1)) Z →
  ∀ (α₀ α₁ γ₀ Br : ℝ), 0 < α₀ → 0 < α₁ → 0 < γ₀ → 1 ≤ Br →
    4 * (S.L : ℝ) ^ S.mM * Br * α₀ + 2 * α₁ < S.L * cGam' → 7 * γ₀ < γ →
  ∀ (q : PairOn (N := N) S Z) (U : SupportedConfig S (fineSet S Z) N) (A' : XBonds S Z → Mat)
    (K : Form2 N (SequenceAverages.N0 S)) (ψ : Form0 N (SequenceAverages.N0 S)) (p : Form1 N (SequenceAverages.N0 S)),
  let j := n + 1
  let Ur := supportedConfigValue S (fineSet S Z) U
  -- (i)–(iii) of `def:pair-space`
  (∀ b, q.2 b ∈ G.lieC) → (∀ b, q.1 b = expU ((Complex.I * PairConcrete.aC S) • A' b) * U b) →
  (∀ b, U b ∈ G.carrier) →
  (∀ μ ν x, μ ≠ ν → PlaqIn (fineSet S Z) μ ν x →
    hs ((plaq Ur μ ν x : Mat) - 1) ≤ α₀ * (SequenceAverages.a0 S / sp S.L S.k j) ^ 2) →
  (∀ B : CoverGridBox, PairBox S Z j B → BoxGaugeG G S Ur j B (boxSide S j B / sp S.L S.k j * Br * α₀)) →
  (∀ b, A' b ∈ G.lieC) → sp S.L S.k j * sup1On S Z (formValue S Z A') ≤ α₁ →
  sp S.L S.k j ^ 2 * supGradOn S Z Ur (formValue S Z A') ≤ α₁ →
  (∀ μ ν x, μ ≠ ν → PlaqIn (fineSet S Z) μ ν x →
    hs ((plaq (pairConfig S q) μ ν x : Mat) - 1) ≤ α₀ * (SequenceAverages.a0 S / sp S.L S.k j) ^ 2) →
  DivergenceFormsOn S hG βd Z Ur j γ₀ (formValue S Z q.2) K ψ p →
  (∀ μ ν x, K ν μ x = -K μ ν x) →
  let Ub := pairConfig S q
  let a := PairConcrete.aC S
  let p'' : Form1 N (SequenceAverages.N0 S) := fun μ x =>
    if IsInteriorBond S (fineSet S Z) μ x then
      p μ x + (Ds2 a Ur K μ x - Ds2 a Ub K μ x) + (D0 a Ur ψ μ x - D0 a Ub ψ μ x)
    else 0
  let Zm : Set (Site (SequenceAverages.N0 S)) :=
    {x | S.ef x ∈ Z ∧ ∀ y, y ∉ Z → SequenceAverages.a0 S ≤ dist (S.ef x) y}
  let Φ : Quad (walkSeq S n mw hmw hC) N := ⟨Ub, K, ψ, p''⟩
  Admissible hD RW 𝔔 Zm Φ ∧ Admissible hD RW 𝔔X Zm Φ ∧
  ∀ t : ℂ, 4 * (S.L : ℝ) ^ S.mM * Br * α₀ + 2 * (1 + ‖t‖) * α₁ < S.L * cGam' → 7 * (1 + ‖t‖) * γ₀ < γ →
    Admissible hD RW 𝔔 Zm (Quad.mix (S := walkSeq S n mw hmw hC) Ur (formValue S Z A') K ψ p'' t)

end WalkFamilies
end CoreLean

end
