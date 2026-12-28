module

public import CoreLean.GridDom1
public import Mathlib.Analysis.Normed.Unbundled.RingSeminorm
public import Mathlib.LinearAlgebra.Matrix.AbsoluteValue

@[expose] public section

/-! # The quadruple of the critical pair and its transform

BALABAN_CORE.tex, proof of `prop:localised-action`, "(c) the quadruple of the critical pair `q^Y`", and "(ii): the
function of the pair": the quadruples of the critical pairs formed with two real parts are transforms of each other by
the transformation `v` of `lem:domain-pair`(v) on the bonds of `Y`, and both are admissible on `Y^{∼−2}`.

* `Quad.EqOn.symm`: the agreement of two quadruples is symmetric.
* `admissible_QXT_eqOn`: admissibility for `𝔔_X` on `W` depends only on the quadruple on `W` (`QXT_corr` for the
  identity correspondence).
* `critQuad_move`, `critQuad_gauge`: the quadruple `(𝐔, 0, 0, p)` is `Quad.move 𝐔 (0, 0, 0, p)`, and its transform by
  `u` is `Quad.move 𝐔^u (0, 0, 0, Ad_up)`.
* `critQuad_eqOn`: two such quadruples agree on `W` when their configurations agree on the bonds of `W` and their second
  entries at these bonds. -/

open scoped Classical Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices WalkBridge

variable {N : ℕ} {S : SeqDom}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- **Agreement is symmetric.** -/
theorem Quad.EqOn.symm {Φ Φ' : Quad S N} {X : Set (Site (SequenceAverages.N0 S))} (h : Φ.EqOn Φ' X) :
    Φ'.EqOn Φ X :=
  ⟨fun x hx => (h.1 x hx).symm, fun μ x hx hx' => ⟨(h.2.1 μ x hx hx').1.symm, (h.2.1 μ x hx hx').2.symm⟩,
    fun μ ν x h1 h2 h3 h4 => (h.2.2 μ ν x h1 h2 h3 h4).symm⟩

/-- **Admissibility for `𝔔_X` on `W` depends only on the quadruple on `W`.** -/
theorem admissible_QXT_eqOn [NeZero N] {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}
    {ΩD : Set (Tor (ellT S.L S.mT))} {hD : GridDirichlet S hM hR ΩD} [Fact (S.IsWide ΩD)] {RW : ℕ} (G : GaugeGroup N)
    (ccube cE : ℝ) (RX : ℕ) (γ β : ℝ) {W : Set (Site (SequenceAverages.N0 S))} {Φ Φ' : Quad S N}
    (h : Admissible hD RW (QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β) W Φ) (hE : Φ'.EqOn Φ W) :
    Admissible hD RW (QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β) W Φ' := by
  intro q r hq hr hsub
  have hC : GridMaps.SiteCorr (enl q (r + 9)) (enl q (r + 9)) :=
    ⟨1, id, fun _ hy => hy, fun _ _ _ _ => rfl, fun _ _ _ _ _ => rfl⟩
  exact GridMaps.QXT_corr (S := S) (S' := S) rfl rfl G ccube cE RX γ β q q r rfl
    ⟨1, id, fun _ hy => hy, fun _ _ _ _ => rfl, fun _ _ _ _ _ => rfl⟩ Φ Φ' (hE.mono hsub) (h q r hq hr hsub)

/-- **Admissibility passes to a quadruple which agrees on the enlargements of the cubes of the walks in `W`.** -/
theorem admissible_QXT_eqOn_cubes [NeZero N] {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}
    {ΩD : Set (Tor (ellT S.L S.mT))} {hD : GridDirichlet S hM hR ΩD} [Fact (S.IsWide ΩD)] {RW : ℕ} (G : GaugeGroup N)
    (ccube cE : ℝ) (RX : ℕ) (γ β : ℝ) {W W' : Set (Site (SequenceAverages.N0 S))} {Φ Φ' : Quad S N}
    (h : Admissible hD RW (QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β) W Φ) (hE : Φ'.EqOn Φ W')
    (hW : ∀ q r, (toDomainsDirichlet S hM hR hD).InD q → r ≤ RW → enl q (r + 9) ⊆ W → enl q (r + 9) ⊆ W') :
    Admissible hD RW (QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β) W Φ' := fun q r hq hr hsub =>
  admissible_QXT_eqOn G ccube cE RX γ β (h.mono hsub) (hE.mono (hW q r hq hr hsub)) q r hq hr subset_rfl

/-- **The quadruple `(𝐔, 0, 0, p)`.** -/
theorem critQuad_move (U : Config N (SequenceAverages.N0 S)) (p : Form1 N (SequenceAverages.N0 S)) :
    Quad.move U ((0 : Form1 N (SequenceAverages.N0 S)), (0 : Form2 N (SequenceAverages.N0 S)),
      (0 : Form0 N (SequenceAverages.N0 S)), p) = ⟨U, 0, 0, p⟩ := by
  simp only [Quad.move, smul_zero, AverageHolo.moveC_zero]

/-- **The transform of `(𝐔, 0, 0, p)` by `u`.** -/
theorem critQuad_gauge (U : Config N (SequenceAverages.N0 S)) (p : Form1 N (SequenceAverages.N0 S))
    (u : Site (SequenceAverages.N0 S) → Mat ˣ) :
    (Quad.move U ((0 : Form1 N (SequenceAverages.N0 S)), (0 : Form2 N (SequenceAverages.N0 S)),
      (0 : Form0 N (SequenceAverages.N0 S)), p)).gauge u =
    Quad.move (U.gauge u) ((0 : Form1 N (SequenceAverages.N0 S)), (0 : Form2 N (SequenceAverages.N0 S)),
      (0 : Form0 N (SequenceAverages.N0 S)), RelativeAverage.AdF u p) := by
  rw [critQuad_move, critQuad_move]
  simp only [Quad.gauge, Ad, Pi.zero_apply, mul_zero, zero_mul]
  rfl

/-- **Two quadruples `(𝐔, 0, 0, p)` agree on `W`** when their configurations and second entries agree at the bonds of
`W`. -/
theorem critQuad_eqOn {U U' : Config N (SequenceAverages.N0 S)} {p p' : Form1 N (SequenceAverages.N0 S)}
    {W : Set (Site (SequenceAverages.N0 S))}
    (hU : ∀ μ x, x ∈ W → x + unit _ μ ∈ W → U μ x = U' μ x)
    (hp : ∀ μ x, x ∈ W → x + unit _ μ ∈ W → p μ x = p' μ x) :
    (Quad.move U ((0 : Form1 N (SequenceAverages.N0 S)), (0 : Form2 N (SequenceAverages.N0 S)),
      (0 : Form0 N (SequenceAverages.N0 S)), p)).EqOn
    (Quad.move U' ((0 : Form1 N (SequenceAverages.N0 S)), (0 : Form2 N (SequenceAverages.N0 S)),
      (0 : Form0 N (SequenceAverages.N0 S)), p')) W := by
  rw [critQuad_move, critQuad_move]
  exact ⟨fun _ _ => rfl, fun μ x hx hx' => ⟨hU μ x hx hx', hp μ x hx hx'⟩, fun _ _ _ _ _ _ _ => rfl⟩

end WalkFamilies
end CoreLean
