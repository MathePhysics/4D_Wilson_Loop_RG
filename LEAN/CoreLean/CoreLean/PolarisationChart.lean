module

public import CoreLean.PolarisationSeq
public import CoreLean.NearDerivTrivial

@[expose] public section

/-! # `def:polarisation`: the chart of `thm:background-field` at the trivial pair of `𝕋`

BALABAN_CORE.tex (`7b1bc7ee4571`), `def:polarisation`: "let `U_j(e^{iB})` be the configuration `eq:moved-minimiser` at the
trivial base, `V₀ = id` and `U₀ = id`". The configuration is given by the data of `thm:background-field`(iii) for the
minimal sequence of a union `Z` of cubes at the trivial pair (`ZoneChart`); these data exist (`zone_chart_nonempty`, as
`cube_chart_nonempty` for `□₀`): the trivial data of `Z` lie in `G`, are regular with every constant, and the trivial
configuration is minimal for them (`zone_trivial_facts`), and the sequence satisfies the conditions of the uniform
theorem of the constants (`zone_setting_facts`, `DerivedConstants.uniform`). The torus is a union of cubes of every grid
(`isCubeUnion_univ`), so a chart of `𝕋` exists (`zone_chart_univ`).
* `zone_chart_nonempty`, `isCubeUnion_univ`, `zone_chart_univ`. -/

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

/-- **A chart of a union of cubes exists.** -/
theorem zone_chart_nonempty (hG : G.LieInput) (hGc : IsClosed G.mats) (R₀ : SeqDom)
    (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good) (S : SeqDom) (Q : PairSetting hG S) (hSL : S.L = R₀.L)
    (hSame : Q.P.SameNumbers P₀) (hϱ : Q.P.ϱ ≤ Q.layer.ϱb) (hM : 2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM)
    {l : ℕ} (hl1 : 1 ≤ l) (hl : l ≤ S.k) {Z : Set (Tor (ellT S.L S.mT))}
    (hZ : IsCubeUnion S (gridSide S (S.L ^ S.mM) (l - 1)) Z) : Nonempty (ZoneChart S Q Z l hl) := by
  obtain ⟨hmem, hdata, hmin⟩ := zone_trivial_facts G hG hGc R₀ P₀ hP₀ S Q hSL hSame hϱ hM hl1 hl hZ
  obtain ⟨-, -, -, -, -, -, hMeshD, h27D, hϱD, hTorD, hWideD, -, -⟩ :=
    zone_setting_facts G hG R₀ P₀ hP₀ S Q hSL hSame hϱ hM hl1 hl hZ
  have hCd' := Q.P.C_d'_pos
  have haV1' := Q.P.aV1'_pos
  have hε : 0 ≤ cubeEps S Q := div_nonneg haV1'.le hCd'.le
  have hadm : Q.P.C_d' * cubeEps S Q ≤ Q.P.aV1' := by
    unfold cubeEps; rw [mul_div_cancel₀ _ hCd'.ne']
  obtain ⟨hΩ, D, F₀, hmove, hinner, hcont, hcov⟩ :=
    Q.P.uniform (derivedSeq S hG Q.P Q.mc l hl Q.mc_le Z) rfl Q.m₁_le hMeshD h27D hϱD hTorD Z hWideD (cubeEps S Q) hε
      hadm (zoneV0 S Q Z l hl) (zoneOne S Q Z l hl) hmem (hdata _ hε) hmin
  exact ⟨⟨hΩ, D, F₀, hmove, hinner, hcont, hcov⟩⟩

/-- **The torus is a union of cubes of every grid.** -/
theorem isCubeUnion_univ (S : SeqDom) (m i : ℕ) :
    IsCubeUnion S (gridSide S (S.L ^ m) i) (univ : Set (Tor (ellT S.L S.mT))) :=
  ⟨{c | c ∈ Lat (ellT S.L S.mT) (gridSide S (S.L ^ m) i) ∧ True}, fun _ hc => hc.1,
    (cubesOf_lattice_univ S (gridSide_pos S m i) (fun _ => True) fun _ _ => trivial).symm⟩

/-- **A chart of the torus exists.** -/
theorem zone_chart_univ (hG : G.LieInput) (hGc : IsClosed G.mats) (R₀ : SeqDom)
    (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good) (S : SeqDom) (Q : PairSetting hG S) (hSL : S.L = R₀.L)
    (hSame : Q.P.SameNumbers P₀) (hϱ : Q.P.ϱ ≤ Q.layer.ϱb) (hM : 2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM)
    {j : ℕ} (hj1 : 1 ≤ j) (hj : j ≤ S.k) : Nonempty (ZoneChart S Q univ j hj) :=
  zone_chart_nonempty hG hGc R₀ P₀ hP₀ S Q hSL hSame hϱ hM hj1 hj (isCubeUnion_univ S S.mM (j - 1))

end RetainedSmallField
end CoreLean

end
