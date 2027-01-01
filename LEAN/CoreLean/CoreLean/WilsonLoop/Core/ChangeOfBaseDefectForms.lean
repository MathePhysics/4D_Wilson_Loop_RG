module

public import CoreLean.WilsonLoop.Core.AffinePairRepresentative
public import CoreLean.WilsonLoop.Core.ChangeOfBaseForms
import CoreLean.WilsonLoop.Core.ChangeOfBaseLocalComparison
import CoreLean.WilsonLoop.Core.CurrentLinearPart
import CoreLean.WilsonLoop.Core.DivergenceFormsOfGrid
import CoreLean.WilsonLoop.Core.TwistForms

/-!
# The correction forms of a local change of base on the domain of a regular family

Supplement `lem:change-of-base`(iii) gives correction forms `(K_Δ, ψ_Δ, p_Δ)` whose five numbers are
formed with the transports of the average `M(U)` of the field of its data. In
`lem:regular-real-points` the data carry the field of a regular family near the sites of `X` only,
and the numbers are needed on `X` with the average of the field of the family. The two averages
agree at the sites of `S` and next to them, so the correction forms of the data are those of the
family on `X`.

## Main statements

* `SecondEntryForms.secondEntry_congr_config`: the links which the second entry of forms reads.
* `ChangeOfBase.Data.avgU_eq_twoRunAverage`: the average of the data is `M(U)` near `S`.
* `ChangeOfBase.Data.secondEntry_avgU_eq`: the second entry of forms at the average of the data is
  the one at the average of the family, at the bonds based in `S`.
* `ChangeOfBase.Data.divergenceFormsOn_twoRunAverage`: the five bounds on `X` with the average of
  the family.
* `ChangeOfBase.Data.divergenceFormsOn_twoRunAverage_quarter`: with `ϱ = α₁/2` and `γ_𝔰 = α₀/2` the
  bound of `lem:change-of-base`(iii) is `C α₁ (a₀/a_j)^{β_Δ} α₀/4`.
* `ChangeOfBase.Data.restrictForm_secondEntry_twoRunAverage_mem_lieC`: the second entry of the
  correction forms has its values in `𝔤ᶜ` at every bond of `X`.

The last two are the hypotheses on the correction in
`IsLocalShift.IsRegularFamily.norm_sub_le_of_defect`.

## References

Supplement `lem:change-of-base`(iii), `lem:regular-real-points`(iii)–(iv), `eq:pull-back`. Core
`def:local-divergence-form`.
-/

public section

open scoped Matrix.Norms.L2Operator

namespace CoreLean.WilsonLoop

/-- The second entry `D^*_U K + D_U ψ + p` at the bond `(x, x + ae_μ)` reads the configuration at
this bond and at the backward links `(x - ae_ν, x)`, `ν ≠ μ` (Core `eq:divergence-form`). -/
theorem SecondEntryForms.secondEntry_congr_config {N n : ℕ} [NeZero n] (F : SecondEntryForms N n)
    (a : ℂ) {U V : Config N n} {μ : Fin 4} {x : Site n} (h₀ : U μ x = V μ x)
    (h : ∀ ν, ν ≠ μ → U ν (x - unit n ν) = V ν (x - unit n ν)) :
    F.secondEntry a U μ x = F.secondEntry a V μ x :=
  SecondEntryForms.secondEntry_congr_stencil h₀ h (fun _ _ ↦ ⟨rfl, rfl⟩) rfl rfl rfl

namespace ChangeOfBase.Data

open Lattices SequenceAverages MultiscaleAverages RetainedSmallField PairConcrete LatticePaths

variable {N : ℕ} {G : GaugeGroup N} {A : SeqDom} [NeZero (hS A)] [NeZero A.mT]
  {s : A.IsLocalShift} {β c : ℝ}
  {D : ChangeOfBase.Data (h := hS A) (m := A.mT) (k := A.k) G β c}
  {U : Config N (SequenceAverages.N0 s.fine)} {X : Set (Tor (ellT A.L A.mT))}
  {Δ : SecondEntryForms N (SequenceAverages.N0 A)}

/-- The average of the data is the average `M(U)` of run B at the sites of `S` and next to them, if
the field of the data is `U` on the bonds of the fine set (Supplement `lem:change-of-base`,
`lem:regular-real-points`). -/
theorem avgU_eq_twoRunAverage [NeZero N] (hU : EqOnBondsIn D.X D.U U)
    {z : Site (nn (hS A) A.mT (A.k + 1) 1)} (hz : z ∈ D.nbhd) (μ : Fin 4) :
    D.avgU μ z = s.twoRunAverage U μ z :=
  ((D.local_firstAverages_eq U D.A hU fun _ _ ↦ rfl).2 z hz).2 μ |>.1

/-- **The second entry of forms at the average of the data and at `M(U)`** (Supplement
`lem:change-of-base`(iii)) are equal at the bonds based in `S`: they read the averages at the bond
and at the backward links, which start in the neighbourhood of `S`. -/
theorem secondEntry_avgU_eq [NeZero N] (hU : EqOnBondsIn D.X D.U U) (a : ℂ)
    {y : Site (nn (hS A) A.mT (A.k + 1) 1)} (hy : y ∈ D.S) (μ : Fin 4) :
    Δ.secondEntry a D.avgU μ y = Δ.secondEntry a (s.twoRunAverage U) μ y :=
  Δ.secondEntry_congr_config a (avgU_eq_twoRunAverage hU (D.mem_nbhd hy) μ)
    fun ν _ ↦ avgU_eq_twoRunAverage hU (D.sub_mem_nbhd hy ν) ν

/-- **The correction forms on the domain of a regular family** (Supplement
`lem:regular-real-points`(iii), from `lem:change-of-base`(iii)): let the field of the data be `U` on
the bonds of the fine set and let `S` contain the sites of `X`. Forms on the whole lattice with five
numbers at most `γ`, formed with the average of the field of the data, have on `X` five numbers at
most `γ` formed with `M(U)`. -/
theorem divergenceFormsOn_twoRunAverage [NeZero N] (hG : G.LieInput) (hj : D.j ≤ A.k)
    (hU : EqOnBondsIn D.X D.U U)
    (hX : ∀ x ∈ fineSet A X, x.cast (nn_succ_succ (hS A) A.mT A.k 0).symm ∈ D.S) {a : ℂ} {γ : ℝ}
    {J : bondsIn (Finset.univ : Finset (Site (SequenceAverages.N0 A))) →
      Matrix (Fin N) (Fin N) ℂ}
    (hΔ : Δ.IsFormOf G a D.avgU Finset.univ J)
    (hs : Δ.IsOfSizeOn (S := grid (hS A) A.mT A.k) D.avgU Finset.univ Finset.univ D.j β γ) :
    DivergenceFormsOn A hG β X (s.twoRunAverage U) D.j γ
      (Δ.secondEntry (aC A) (s.twoRunAverage U)) Δ.K Δ.ψ Δ.p := by
  have hγ : 0 ≤ γ := hs.nonneg (Finset.mem_univ 0) (Finset.mem_univ _)
  exact hs.divergenceFormsOn_of_eqOnBondsIn (Y := D.S) hΔ hG hj hγ (fun _ _ ↦ Finset.mem_univ _) hX
    fun b hb ↦ avgU_eq_twoRunAverage hU (D.mem_nbhd (mem_bondsIn.1 hb).1) b.1

/-- **The bound `¼ C (a₀/a_j)^{β_Δ} α₀ α₁` of Supplement `lem:regular-real-points`(iii)**: the
correction forms of `lem:change-of-base`(iii), as `ChangeOfBase.Data.Comparison` gives them, for
data with `ϱ = α₁/2` and `γ_𝔰 = α₀/2` whose field is that of the family near the sites of `X`. The
exponent is `β_Δ = min {β, 1 - β}`. -/
theorem divergenceFormsOn_twoRunAverage_quarter [NeZero N] (hG : G.LieInput) (hj : D.j ≤ A.k)
    (hU : EqOnBondsIn D.X D.U U)
    (hX : ∀ x ∈ fineSet A X, x.cast (nn_succ_succ (hS A) A.mT A.k 0).symm ∈ D.S) {a : ℂ}
    {C α₀ α₁ : ℝ} (hρ : D.ρ = α₁ / 2) (hγ : D.γ = α₀ / 2)
    {J : bondsIn (Finset.univ : Finset (Site (SequenceAverages.N0 A))) →
      Matrix (Fin N) (Fin N) ℂ}
    (hΔ : Δ.IsFormOf G a D.avgU Finset.univ J)
    (hs : Δ.IsOfSizeOn (S := grid (hS A) A.mT A.k) D.avgU Finset.univ Finset.univ D.j β
      (C * ((grid (hS A) A.mT A.k).spacing 0 / (grid (hS A) A.mT A.k).spacing D.j) ^
        min β (1 - β) * D.ρ * D.γ)) :
    DivergenceFormsOn A hG β X (s.twoRunAverage U) D.j
      (C * α₁ * (a0 A / sp A.L A.k D.j) ^ min β (1 - β) * α₀ / 4)
      (Δ.secondEntry (aC A) (s.twoRunAverage U)) Δ.K Δ.ψ Δ.p := by
  have h₀ : (grid (hS A) A.mT A.k).spacing 0 = a0 A :=
    Complex.ofReal_injective (grid_spacing_zero_seq A)
  have e : C * α₁ * (a0 A / sp A.L A.k D.j) ^ min β (1 - β) * α₀ / 4 =
      C * ((grid (hS A) A.mT A.k).spacing 0 / (grid (hS A) A.mT A.k).spacing D.j) ^
        min β (1 - β) * D.ρ * D.γ := by
    rw [hρ, hγ, h₀, grid_spacing_seq A]
    ring
  rw [e]
  exact divergenceFormsOn_twoRunAverage hG hj hU hX hΔ hs

/-- **The second entry of the correction forms has its values in `𝔤ᶜ` at every bond of `X`**
(Supplement `lem:regular-real-points`(iii)). The values of the average of the data in `G` at the
sites of `S` and next to them are assumed here (expected from `lem:change-of-base`(i), see
`exists_averages_mem`). -/
theorem restrictForm_secondEntry_twoRunAverage_mem_lieC [NeZero N] (hG : G.LieInput)
    (hU : EqOnBondsIn D.X D.U U)
    (hX : ∀ x ∈ fineSet A X, x.cast (nn_succ_succ (hS A) A.mT A.k 0).symm ∈ D.S)
    (hmem : ∀ z ∈ D.nbhd, ∀ ν, D.avgU ν z ∈ G.carrier) {a : ℂ}
    {J : bondsIn (Finset.univ : Finset (Site (SequenceAverages.N0 A))) →
      Matrix (Fin N) (Fin N) ℂ}
    (hΔ : Δ.IsFormOf G a D.avgU Finset.univ J) (b : XBonds A X) :
    restrictForm A X (Δ.secondEntry a (s.twoRunAverage U)) b ∈ G.lieC := by
  have hb := hX _ b.property.1
  exact Set.mem_of_eq_of_mem (secondEntry_avgU_eq hU a hb b.val.1).symm
    (hΔ.secondEntry_mem_lieC hG (mem_innerBondsIn_univ b.val) (hmem _ (D.mem_nbhd hb) _)
      fun ν ↦ hmem _ (D.sub_mem_nbhd hb ν) ν)

end ChangeOfBase.Data

end CoreLean.WilsonLoop
