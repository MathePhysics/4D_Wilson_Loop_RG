module

public import CoreLean.WilsonLoop.Core.LinkFactor

/-!
# The geometry of the boundary bonds of a link, and the data on them

`lem:chain-link` is stated for two settings, the localisation to a domain and the refinement of the example after (G2).  Its
proof uses the following facts on the boundary bonds only, which hold in both.

* The blocks of a boundary bond lie within `2a_n` of the boundary layer of `Y°`, where the cut-off is one, and in `S_∂`.
* The block of the given sequence at an end of a boundary bond lies in `S_∂`.
* The sites within `6M_c a_n` of the complement of `Y°` are a union of cells of the scale of a bond of a layer.  So the cut-off
  vanishes on the blocks of a bond with no end in `S_∂`.

On a boundary bond the data of the link are the averages of the gauged move `𝒢(𝐇; 𝐔)`.  By the covariance of the averages they are the
transform by `υ` of the averages of `e^{ia₀𝒜}W₀`.

## Main statements

* `CoreLean.WilsonLoop.LocalisedSetting.IsLinkGeometry`: the geometric facts.
* `CoreLean.WilsonLoop.LocalisedSetting.linkData_eq_of_mem_boundaryBonds`: the data on a boundary bond.

## References

* Core `lem:chain-link`, `eq:link-data`.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop.LocalisedSetting

open AverageHolo Blocks SmallFieldBlocks SequenceIndex LatticeKappa Transports

variable {N : ℕ} {S : Scales} {e e' : ℕ} {he : e ≤ S.mT} {he' : e' ≤ S.mT} {R R' : ℕ}

/-- **The geometry of the boundary bonds of a link** (Core, the proof of `lem:chain-link`), in the domain `Y°`, for the
localisation with the number `M₁` up to the scale `n`. -/
structure IsLinkGeometry (𝔖 : LocalisedSetting he R he' R') (M₁ n : ℕ) (Y₀ : Finset (Site S.size)) : Prop where
  /-- The blocks of a bond of a layer in the support lie in the support. -/
  cells_subset : ∀ i hi, ∀ b ∈ 𝔖.D'.layerBonds i hi, b ∈ S.bondsWithin i hi 𝔖.Y → S.bondCells hi b ⊆ 𝔖.Y
  /-- The blocks of a boundary bond lie near the boundary layer of `Y°`. -/
  near_boundary : ∀ i hi, ∀ b ∈ 𝔖.boundaryBonds n Y₀ i hi, b ∈ S.bondsWithin i hi 𝔖.Y →
    S.bondCells hi b ⊆ siteNbhd (Y₀ \ minimalΩ S e' M₁ Y₀ n n) (2 * S.L ^ n) ∩ siteNbhd Y₀ᶜ (6 * S.L ^ e' * S.L ^ n)
  /-- The block of the given sequence at an end of a boundary bond lies in the support and in `S_∂`. -/
  block_subset : ∀ i hi, ∀ b ∈ 𝔖.boundaryBonds n Y₀ i hi, ∀ z ∈ 𝔖.Y,
    ((S.cells i hi).centre b.2 = z ∨ (S.cells i hi).centre (b.2 + unit _ b.1) = z) →
      ∀ z', bc 𝔖.D.toDomSeq z' = bc 𝔖.D.toDomSeq z → z' ∈ 𝔖.Y ∧ z' ∈ siteNbhd Y₀ᶜ (6 * S.L ^ e' * S.L ^ n)
  /-- The sites within `6M_c a_n` of the complement of `Y°` are a union of cells of the scale of a bond of a layer. -/
  isUnion : ∀ i hi, ∀ b ∈ 𝔖.D'.layerBonds i hi, b ∈ S.bondsWithin i hi 𝔖.Y →
    (S.cells i hi).IsUnion (siteNbhd Y₀ᶜ (6 * S.L ^ e' * S.L ^ n))

variable {𝔖 : LocalisedSetting he R he' R'} {M₁ n : ℕ} {Y₀ : Finset (Site S.size)} {χ : Site S.size → ℝ}
  {J : LinkArgument N S}

/-- On the blocks of a boundary bond the configuration `e^{ia₀𝒜}W₀` is the move `e^{ia₀𝐇}𝐔`: there `χ = 1` and `𝒜° = 0`. -/
theorem IsLinkGeometry.expMul_linkMove_eq (hgeo : 𝔖.IsLinkGeometry M₁ n Y₀) (hχ : 𝔖.IsBoundaryCutoff M₁ n Y₀ χ)
    (hinner : ∀ b ∈ bondsIn 𝔖.X, (b.2 ∈ 𝔖.boundarySites n Y₀ ∨ b.2 + unit _ b.1 ∈ 𝔖.boundarySites n Y₀) →
      J.inner b.1 b.2 = 0)
    (hsmall : ∀ b ∈ bondsIn 𝔖.X, S.spacing 0 * (‖J.outer b.1 b.2‖ + ‖J.inner b.1 b.2‖ + ‖J.fluctuation b.1 b.2‖) ≤
      1 / 1024) {i : ℕ} {hi : i ≤ S.k} {b : Fin 4 × Site (S.cellNum i)} (hb : b ∈ 𝔖.boundaryBonds n Y₀ i hi)
    (hbY : b ∈ S.bondsWithin i hi 𝔖.Y) :
    EqOnBondsIn (S.bondCells hi b) (expMul (S.spacing 0 : ℂ) (linkMove χ J) J.config)
      (moveC J.before (((S.spacing 0 : ℝ) : ℂ) • J.outer)) := fun d hd ↦ by
  have hbD' : b ∈ 𝔖.D'.layerBonds i hi := (Finset.mem_sdiff.1 (Finset.mem_inter.1 hb).1).1
  have hdY : d.2 ∈ 𝔖.Y := hgeo.cells_subset i hi b hbD' hbY (mem_bondsIn.1 hd).1
  have hdX : d ∈ bondsIn 𝔖.X := bondsIn_mono ((hgeo.cells_subset i hi b hbD' hbY).trans 𝔖.Y_subset_X) hd
  have hnear := Finset.mem_inter.1 (hgeo.near_boundary i hi b hb hbY (mem_bondsIn.1 hd).1)
  have h₁ : χ d.2 = 1 := hχ.eq_one d.2 (𝔖.Y_subset_X hdY) hnear.1
  have h₂ : J.inner d.1 d.2 = 0 :=
    hinner d hdX (Or.inl (Finset.mem_inter.2 ⟨𝔖.Y_subset_plusSites hdY, hnear.2⟩))
  have h₃ := expU_linkMove (χ := χ) (J := J) (μ := d.1) (x := d.2) (by
    rw [h₁, Complex.ofReal_one, one_smul]; exact hsmall d hdX)
  rw [h₁, h₂, Complex.ofReal_one, one_smul, smul_zero, expU_zero, mul_one] at h₃
  change expU ((Complex.I * (S.spacing 0 : ℂ)) • linkMove χ J d.1 d.2) * J.config d.1 d.2 =
    expU (Complex.I • ((S.spacing 0 : ℂ) • J.outer d.1 d.2)) *
      (expU ((Complex.I * (S.spacing 0 : ℂ)) • J.fluctuation d.1 d.2) * J.config d.1 d.2)
  rw [h₃, smul_smul, mul_assoc]

/-- **The data of a link on a boundary bond** (Core, the proof of `lem:chain-link`, the form of the data): `𝖥(c)` is the transform
`υ(c_-)M^i(e^{ia₀𝒜}W₀)(c)υ(c_+)⁻¹`. -/
theorem IsLinkGeometry.linkData_eq_of_mem_boundaryBonds [NeZero R] (hgeo : 𝔖.IsLinkGeometry M₁ n Y₀)
    (hχ : 𝔖.IsBoundaryCutoff M₁ n Y₀ χ)
    (hinner : ∀ b ∈ bondsIn 𝔖.X, (b.2 ∈ 𝔖.boundarySites n Y₀ ∨ b.2 + unit _ b.1 ∈ 𝔖.boundarySites n Y₀) →
      J.inner b.1 b.2 = 0)
    (hsmall : ∀ b ∈ bondsIn 𝔖.X, S.spacing 0 * (‖J.outer b.1 b.2‖ + ‖J.inner b.1 b.2‖ + ‖J.fluctuation b.1 b.2‖) ≤
      1 / 1024) {i : ℕ} {hi : i ≤ S.k} {b : Fin 4 × Site (S.cellNum i)} (hb : b ∈ 𝔖.boundaryBonds n Y₀ i hi)
    (hbY : b ∈ S.bondsWithin i hi 𝔖.Y) :
    𝔖.linkData n Y₀ J i b.1 b.2 =
      𝔖.linkDataFactor n Y₀ J ((S.cells i hi).centre b.2) *
        S.complexAverages (expMul (S.spacing 0 : ℂ) (linkMove χ J) J.config) i b.1 b.2 *
          (𝔖.linkDataFactor n Y₀ J ((S.cells i hi).centre (b.2 + unit _ b.1)))⁻¹ := by
  rw [linkData, ComplexData.piecewise_apply_of_mem hi hb, linkDataFactor_fst hb, linkDataFactor_snd hb,
    Scales.complexAverages_of_le _ hi, Scales.complexAverages_of_le _ hi, 𝔖.D.gaugedMove_eq_gauge, Scales.complexAverage_gauge,
    Scales.complexAverage_congr (hgeo.expMul_linkMove_eq hχ hinner hsmall hb hbY)]
  rfl

end CoreLean.WilsonLoop.LocalisedSetting

end

end
