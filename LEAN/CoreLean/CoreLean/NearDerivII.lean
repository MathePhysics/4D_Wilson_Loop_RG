module

public import CoreLean.NearDerivChart

@[expose] public section

/-! # `prop:near-derivatives`(ii)

Proof of `prop:near-derivatives`(ii): "Let `c₂₀ ≔ c₁₅/(4C_𝓗)`, so that `2c₂₀min{α₀, α₁} = α₂/(2C_𝓗)`; on the polydisc of
this radius `𝐄̃_X = F ∘ 𝓗` by the proof of (i), with `‖𝓗(B'')‖_X ⩽ ½α₂`, so that `𝐄̃_X` is holomorphic there and bounded by
`S`. We prove `eq:near-derivatives` at every `B''` with `eq:near-derivatives-point` […] With `δ₆ ≔ ½δ₂`,
`α₂ = c₁₅min{α₀, α₁}`, and `C₂₀ ≔ max{52(10C' + 1), 8C_𝓗r_o}/c₁₅` this is `eq:near-derivatives`."

The term at the pair of `W^Z_j(B'')` on `X` is `𝐄̃_X(B'') = 𝐄(X, (e^{ia₀𝓗(B'')}, J(e^{ia₀𝓗(B'')}))|_X, z)` (`nearTerm`), on
the `𝔤^c`-valued data; on the polydisc of the chart it is `F ∘ 𝓗_𝔤` (`nearTerm_eq`), with the function `F` of
`NearDerivField` and the field `𝓗_𝔤` of `NearDerivChart`. The bound is `comp_iter_bound` with
`r_H = C_dε_*` (the radius of the chart), `C_H` of `eq:near-field-derivative`, `α₂ = c'min{α₀, α₁}`,
`c' = min{c₁₅, 1/a₆}` (so that `α₂ ⩽ 1` and `F` is holomorphic and bounded on `‖·‖_X < α₂`), and the weight
`w(u) = e^{−½δ supportDist(X, u)}`; the number of partitions of `{1, …, m}` enters the constant (`nearC20`), as the `52` of
the core. The decay is stated with the weight of every direction `B_{i₀}`, which for the direction of the largest distance
is the core's `e^{−δ₆max_i dist(X, supp B_i)/a_j}`. The constants depend on `L` and the numbers of `P₀` only.
* `zoneE_eq`, `nearTerm`, `nearTerm_eq`, `nearCH0`, `nearRH0`, `nearC20` (the bounds are in `NearDerivIV`). -/

open Set Filter Metric
open scoped Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators LatticePaths PairConcrete
  RetainedVariational RetainedGauge

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

variable {S : SeqDom}

/-- **`e^{ia₀𝓗(B)}` in terms of `𝓗_𝔤`** on the polydisc. -/
theorem zoneE_eq {hG : G.LieInput} {Q : PairSetting hG S} {Z : Set (Tor (ellT S.L S.mT))} {j : ℕ} {hj : j ≤ S.k}
    (c : ZoneChart S Q Z j hj) {B : LBond (zoneT S Q Z j hj) → G.lieCSubmodule hG}
    (hB : ‖B‖ < Q.P.C_d * cubeEps S Q) :
    zoneE c (dataL hG _ B) = expMul (aC S) (liftForm hG (zoneHK c B)) (fun _ _ => 1) := by
  have h1 : zoneE c (dataL hG _ B) = expMul (aC (zoneT S Q Z j hj)) (zoneH c (dataL hG _ B))
      (supportedConfigValue (zoneT S Q Z j hj) (SeqDom.ef (zoneT S Q Z j hj) ⁻¹' Z) (zoneOne S Q Z j hj)) :=
    (WalkLocal.expMul_eq_moveC (S := zoneT S Q Z j hj) _ _).symm
  rw [h1, zoneOne_value S Q Z hj, ← zoneHK_lift c hB]
  rfl

/-- **`𝐄̃_X(B'')`**, the term at the pair of `W^Z_j(B'')` on `X`, on the `𝔤^c`-valued data. -/
def nearTerm {hG : G.LieInput} {Q : PairSetting hG S} {Z : Set (Tor (ellT S.L S.mT))} {j : ℕ} {hj : j ≤ S.k}
    (c : ZoneChart S Q Z j hj) (E : TermFamily (N := N) S) (X : Set (Tor (ellT S.L S.mT))) (z : Tor (ellT S.L S.mT))
    (B : LBond (zoneT S Q Z j hj) → G.lieCSubmodule hG) : ℂ :=
  E X (restrictPair S X (zoneE c (dataL hG _ B)) (current (aC S) hG (zoneE c (dataL hG _ B)))) z

theorem nearTerm_eq {hG : G.LieInput} {Q : PairSetting hG S} {Z : Set (Tor (ellT S.L S.mT))} {j : ℕ}
    {hj : j ≤ S.k} (c : ZoneChart S Q Z j hj) (E : TermFamily (N := N) S) (X : Set (Tor (ellT S.L S.mT)))
    (z : Tor (ellT S.L S.mT)) {B : LBond (zoneT S Q Z j hj) → G.lieCSubmodule hG}
    (hB : ‖B‖ < Q.P.C_d * cubeEps S Q) : nearTerm c E X z B = fieldTerm hG E X z (zoneHK c B) := by
  unfold nearTerm fieldTerm fieldPair
  rw [zoneE_eq c hB]

/-- `c₁(½, δ)` for the numbers of `P₀`. -/
def nearC1 {hG : G.LieInput} (L : ℕ) (P₀ : DerivedConstants hG L) : ℝ :=
  2 ^ 21 * (L : ℝ) ^ 8 * Real.exp (2 * (1 / 2 * P₀.δ)) * (1 / 2 * P₀.δ)⁻¹ ^ 4

/-- **`C_H` for the numbers of `P₀`.** -/
def nearCH0 {hG : G.LieInput} (L : ℕ) (P₀ : DerivedConstants hG L) : ℝ :=
  max (8 * P₀.B₆ * nearC1 L P₀) (768 * (L : ℝ) ^ 3 * P₀.B₆' * (2 ^ 15 * (L : ℝ) ^ 2 + 1) * nearC1 L P₀) *
    Real.exp (P₀.δ / 2)

/-- **The radius `C_dε_* = C_da^v_1'/C'_d` of the chart** for the numbers of `P₀`. -/
def nearRH0 {hG : G.LieInput} (L : ℕ) (P₀ : DerivedConstants hG L) : ℝ := P₀.C_d * (P₀.aV1' / P₀.C_d')

/-- **`C₂₀`**, from the number of partitions and the constant of `comp_iter_bound`, for `m ⩽ 5`. -/
def nearC20 {hG : G.LieInput} (L : ℕ) (P₀ : DerivedConstants hG L) (c' : ℝ) : ℝ :=
  (∑ m ∈ Finset.range 6, (Fintype.card (OrderedFinpartition m) : ℝ) * compConst m (nearCH0 L P₀) (nearRH0 L P₀) / c')
    + 1

end RetainedSmallField
end CoreLean

end
