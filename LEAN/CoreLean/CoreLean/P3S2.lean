module

public import CoreLean.WalkSupportSet
public import CoreLean.USE0
public import CoreLean.P3S1

@[expose] public section

/-! # `lem:layer-pair`(vi): the repaired statement `LayerPairVIStatementT`

`LayerPairVIStatement` (LayerPairStatement) with the repairs of FINDINGS (9 Dec 2026, 22:02, last sentence; 22:59):
* the domains `QGamXT` of the proved `lem:unit-second-entry`, on the walk sequence `walkSeq S n m_w` with the torus as
  the Dirichlet domain, and `10M < L^{m_𝕋}` (the setting of `lem:argument-admissible`(ii), `ArgumentAdmissibleIIStatementT`);
* the constants `P₀` of `def:derived-minimiser` fixed before `c_dl`, with the orbit clause, and `ϱ ≤ ϱ_b`, as in
  `LayerPairItoVStatementT` (FINDINGS 19:58, 20:01), on which (vi) rests through (i).
The rest of the statement is unchanged.
* `LayerPairVIStatementT`. -/

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators LatticePaths PairConcrete
  RetainedVariational RetainedGauge MultiscaleAverages Logarithm BlockFormDirichlet BlockPaths WalkLocal

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

open WalkFamilies WalkBridge PartitionUnity RetainedUnit Classical in
/-- **`lem:layer-pair`(vi)**, repaired (see the module documentation and `LayerPairVIStatement`). -/
def LayerPairVIStatementT (hG : G.LieInput) : Prop :=
  ∀ R₀ : SeqDom, 28 ≤ R₀.L → ∀ P₀ : DerivedConstants hG R₀.L, P₀.Good →
  ∃ (cdl Cdl c5' B2' ϱs : ℝ), 0 < cdl ∧ 0 < Cdl ∧ 0 < c5' ∧ 0 < B2' ∧
  ∀ (S : SeqDom) (n : ℕ) (Q : PairSetting hG S), S.L = R₀.L → Q.P.SameNumbers P₀ → Q.P.ϱ ≤ Q.layer.ϱb →
    (hn : n < S.k) → S.Ω (n + 2) = ∅ →
    (h27 : 27 ≤ S.R) → (hmc : Q.mc ≤ S.mM) → 2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM →
    10 * S.L ^ S.mM < S.L ^ S.mT →
  ∀ (mw RW : ℕ) (hmw : mw ≤ (oldSeq S n).mM), Q.layer.Mw = (S.L : ℝ) ^ mw → Q.layer.RW = RW →
    ϱs ≤ (S.L : ℝ) ^ mw →
  ∀ hC : RetainedBaseCells (oldSeq S n) mw,
  let T' := walkSeq S n mw hmw hC
  ∀ (hM : 12 ≤ T'.L ^ T'.mM) (hR : 12 * T'.L ≤ T'.R)
    {ΩD : Set (Tor (ellT (T').L (T').mT))} (hD : GridDirichlet T' hM hR ΩD) [Fact (S.IsWide ΩD)],
  ∀ (ccube cE cGam cGam' γ β : ℝ) (RX : ℕ), 0 < cGam' → cGam' ≤ cGam → cGam ≤ cE → cE ≤ ccube →
    ccube ≤ 1 / 48 → 0 < γ → 0 < β → β < 1 →
  ∀ Y : Set (Tor (ellT S.L S.mT)), IsCubeUnion S (gridSide S (S.L ^ S.mM) n) Y →
  ∀ Ys : Set (Tor (ellT S.L S.mT)), LayerSupport S Y Ys →
  ∀ W : Set (Site (SequenceAverages.N0 S)), IsWalkSupport S n mw RW ΩD W → Y ∩ latSupport S W ⊆ Ys →
  let SY := localisedSeq S Q.P.m₁ Q.mc (n + 1) Y hn hmc h27
  let TY := retainedBaseReblock SY Q.P.m₁ Q.m₁_le (retained_base_cells (S := SY) Q.m₁_le)
  let Yf := SeqDom.ef TY ⁻¹' Ys
  ∀ α₀ α₁ : ℝ, 0 < α₀ → 0 < α₁ → (S.L : ℝ) ^ S.mM * (α₀ + α₁) ≤ cdl →
  ∀ (U V : SupportedConfig TY Yf N) (A' : supportBondSet TY Yf → Mat),
    (∀ b, U b ∈ G.carrier) → (∀ b, V b = expU ((Complex.I * aC TY) • A' b) * U b) → (∀ b, A' b ∈ G.lieC) →
    (∀ i ≤ n + 1, ∀ μ ν x, μ ≠ ν → PlaqIn (SeqDom.ef TY ⁻¹' (Ys ∩ S.Ω i)) μ ν x →
      hs ((plaq (supportedConfigValue TY Yf U) μ ν x : Mat) - 1) ≤ α₀ * (a0 S / sp S.L S.k i) ^ 2) →
    (∀ i ≤ n + 1, ∀ b : supportBondSet TY Yf, b.val ∈ supportBondSet TY (SeqDom.ef TY ⁻¹' (Ys ∩ S.Ω i)) →
      sp S.L S.k i * ‖A' b‖ ≤ α₁) →
  ∀ d : SupportChart hG SY Q.P Q.m₁_le Ys U V,
  let Ym := SeqDom.ef T' ⁻¹' tildeNeg S (gridSide S (S.L ^ S.mM) n) 2 Y
  let UY : Config N (SequenceAverages.N0 T') := d.critical
  let p'' : Form1 N (SequenceAverages.N0 T') := by
    classical
    exact fun μ x => if IsInteriorBond T' (fineSet S (tildeNeg S (gridSide S (S.L ^ S.mM) n) 2 Y ∩ latSupport S W)) μ x then current (aC T') hG UY μ x else 0
  let Mstar : ℝ := (2 * RW + 20) * S.L * (S.L : ℝ) ^ mw + 2 * (S.L : ℝ) ^ Q.P.m₁
  let 𝔔 := QGamXT (hM := hM) (hR := hR) (N := N) G ccube cE RX cGam RW n cGam' γ β
  ∀ z : ℂ, Mstar * Cdl * (α₀ + α₁) ≤ c5' → 16 * (S.L : ℝ) ^ 3 * (1 + ‖z‖) * Cdl * (α₀ + α₁) < γ →
    2 * (S.L : ℝ) ^ 2 * B2' * Mstar * Cdl * (α₀ + α₁) + (S.L : ℝ) ^ 2 * (1 + ‖z‖) * Cdl * α₁ < cGam' →
    WalkFamilies.Admissible hD RW 𝔔 Ym ⟨UY, 0, 0, p''⟩ ∧
    WalkFamilies.Admissible hD RW 𝔔 Ym
      (Quad.mix (supportedConfigValue TY Yf d.U₀ : Config N (SequenceAverages.N0 T')) d.field 0 0 p'' z)

end RetainedSmallField
end CoreLean

end
