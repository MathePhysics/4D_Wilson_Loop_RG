module

public import CoreLean.PolarisationSeq
public import CoreLean.NearDerivII

@[expose] public section

/-! # `def:polarisation`: the function `Φ` and the polarisation

BALABAN_CORE.tex (`7b1bc7ee4571`), `def:polarisation`(i): "The polarisation of the family with the base point `z` is
`Π_z(B₁, B₂) ≔ ∂²/∂s∂t 𝐄(U_j(e^{i(sB₁ + tB₂)}), z)|_{s=t=0}`, with the sum `eq:regular-covariance`, and `Π ≔ Σ_zΠ_z`",
and the proof of `prop:polarisation`: "`Φ(V) ≔ Σ_z𝐄(U_j(V), z)`, so that `Π(B₁, B₂) = ∂_s∂_tΦ(e^{i(sB₁ + tB₂)})`".

The sequence of `def:polarisation` is the minimal sequence of `𝕋` (`PolarisationSeq`), and `U_j(e^{iB})` is the
configuration of `thm:background-field` at the trivial pair for it, given by a chart `c : ZoneChart S Q univ j hj`
(`zoneE c`; its gauge transform `W` has the same terms, `def:regular-terms`(ii)). For data `B` with values in `𝔤^c` on
the bonds of the layer `T^{(j)}`:
* `polPhi c E B = Σ_{z ∈ T^{(j)}} 𝐄(U_j(e^{iB}), z)`, the sum `eq:regular-covariance` over the domains `X ∈ 𝐃_j` which
  contain `z` (`regularSumAt`); it is the sum of the terms `nearTerm c E X z B` of `prop:near-derivatives`
  (`polPhi_eq_nearTerm`), a finite sum (`locDomains_finite`);
* `polForm c E B₁ B₂ = D²Φ(0)[B₁, B₂]`, the polarisation `Π(B₁, B₂)` (the mixed second derivative of
  `(s, t) ↦ Φ(sB₁ + tB₂)` at `0`).
* `locDomains_finite`, `polPhi`, `polPhi_eq_nearTerm`, `polForm`. -/

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge MultiscaleAverages

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- **The domains of `𝐃_j` are finitely many.** -/
theorem locDomains_finite (S : SeqDom) {j : ℕ} (hj : j ≤ S.k) :
    {X : Set (Tor (ellT S.L S.mT)) | IsLocDomain S j X}.Finite := by
  have hp := ellT_eq_gridSide S (m := S.mM) (j := j) (by have := S.mM_le; omega)
  have hM : 0 < 2 * S.L ^ (S.mT + S.k - (S.mM + j)) := by have := S.Lpos; positivity
  have hL := Lattices.lat_finite (p := ellT S.L S.mT) hM hp
  refine ((hL.powerset).image (cubesOf S (gridSide S (S.L ^ S.mM) j))).subset ?_
  rintro X ⟨C, hC, hX, -⟩
  exact ⟨C, hC, hX.symm⟩

variable (S : SeqDom) {hG : G.LieInput} {Q : PairSetting hG S} {j : ℕ} {hj : j ≤ S.k}

/-- **`Φ(e^{iB}) = Σ_{z ∈ T^{(j)}} 𝐄(U_j(e^{iB}), z)`.** -/
def polPhi (c : ZoneChart S Q univ j hj) (E : TermFamily (N := N) S)
    (B : LBond (zoneT S Q univ j hj) → G.lieCSubmodule hG) : ℂ :=
  ∑ y : Site (nn (hS S) S.mT S.k j), regularSumAt hG j E (zoneE c (dataL hG _ B)) (levelPoint S j y)

/-- `Φ` is the sum of the terms of `prop:near-derivatives` over the points of `T^{(j)}` and the domains containing
them. -/
theorem polPhi_eq_nearTerm (c : ZoneChart S Q univ j hj) (E : TermFamily (N := N) S)
    (B : LBond (zoneT S Q univ j hj) → G.lieCSubmodule hG) :
    polPhi S c E B = ∑ y : Site (nn (hS S) S.mT S.k j),
      ∑ᶠ (X : Set (Tor (ellT S.L S.mT))) (_ : IsLocDomain S j X ∧ levelPoint S j y ∈ X),
        nearTerm c E X (levelPoint S j y) B := rfl

/-- **The polarisation `Π(B₁, B₂) = D²Φ(0)[B₁, B₂]`.** -/
def polForm (c : ZoneChart S Q univ j hj) (E : TermFamily (N := N) S)
    (B₁ B₂ : LBond (zoneT S Q univ j hj) → G.lieCSubmodule hG) : ℂ :=
  iteratedFDeriv ℂ 2 (polPhi S c E) 0 ![B₁, B₂]

end RetainedSmallField
end CoreLean

end
