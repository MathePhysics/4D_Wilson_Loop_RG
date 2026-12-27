module

public import CoreLean.WilsonLoop.Core.BondLogDeviation
public import CoreLean.WilsonLoop.Core.ChainMembers
public import CoreLean.WilsonLoop.Core.ChainSupports
public import CoreLean.WilsonLoop.Core.ConstraintLocality
public import CoreLean.WilsonLoop.Core.DeviationTest
public import CoreLean.WilsonLoop.Core.LabelBackgroundLocality
public import CoreLean.WilsonLoop.Core.MinimiserBoundaryParams
public import CoreLean.WilsonLoop.Core.SupportBackgroundBase
public import CoreLean.WilsonLoop.Core.SupportComparisonCritical

/-!
# The hypotheses of the identities of the chain — (H1)–(H3) and `prop:chain-identities`(iii)

The identities of the chain (Core `prop:chain-identities`, in
`Continuum Limit Drafts/BALABAN_CORE.tex`) express each member of the chain (`def:chain-members`)
through the next.  They are stated under three hypotheses on the fields: (H1) the data of the
members, and the averages `𝖵^Λ_𝒴` of `U_{n,Λ}` on the layers of the outer part of the cut
sequence, are regular with a constant `ε₁ ≤ ε_⋆`; (H2) the fields `B_Λ = (1/i) log(V_n (V^r_Λ)⁻¹)`
and `B_1 = (1/i) log(𝖵^c (𝖵^Λ_𝒴)⁻¹)` by which the data of consecutive members differ are at most
`C_d ε₁` (and their logarithms are defined); (H3) the numbers `α₀`, `α₁` satisfy the smallness
`eq:critical-expansion-smallness` of `lem:critical-expansion`, and `U_{1,2}` lies in the set
`𝔘(α₀)` of the old sequence on `W⁺`.
This file states them, proves that under them the members are the minimal configurations of their
data (the first assertion of the proposition), and proves the part of its assertion (iii) which
concerns the data: off the bonds with an end in `Λ_𝒳`, the averages `𝖵^Λ_𝒴` of `U_{n,Λ}` are the
data `𝖵^c`, so that `B_1` vanishes there (the data `𝖵^Λ` and `𝖵^n` agree there by
`Label.newData_self_eq_chainBoxData_self` and `Label.chainBoxData_of_ne`).

## Main definitions

* `CoreLean.WilsonLoop.CriticalExpansionNumbers`, `.IsSmall`: the numbers `a₅`, `c'₄`, `c₅`, `C_pf`,
  `B₂` of `thm:landau-gauge`, `thm:critical`, `lem:plaquette-fields`, and the conditions
  `eq:critical-expansion-smallness` on `α₀`, `α₁`; `.IsPos`: the signs of the numbers, for which
  these conditions can be met (`.exists_isSmall`).
* `CoreLean.WilsonLoop.Label.AreSmallOld.chainOuterAverages`: the data `𝖵^Λ_𝒴`, the averages of
  `U_{n,Λ}` on `𝒴 ∩ W⁺`, continued by the data `𝖵^c`.
* `CoreLean.WilsonLoop.Label.AreSmallOld.chainOuterField`: the field `B_1`.
* `CoreLean.WilsonLoop.Label.RChoice.ChainInvariantHyp`: the part of the hypotheses on `U_n`,
  `U_{n,Λ}` and `B_1`, which does not see the gauge of the boxes.
* `CoreLean.WilsonLoop.Label.RChoice.ChainCutHyp`: the part on `U_{1,2}`, which does.
* `CoreLean.WilsonLoop.Label.RChoice.ChainHyp`: the hypotheses (H1)–(H3), these two parts with the
  smallness of `α₀`, `α₁`.

## Main statements

* `CoreLean.WilsonLoop.Label.AreSmallOld.mem_chainOuterSeq_Ω_iff`,
  `.mem_layerBonds_chainNewSeq_of_chainOuterSeq`: off `Λ_𝒳` the outer part of the cut sequence and
  the new sequence have the same domains, hence the same bonds in their layers.
* `CoreLean.WilsonLoop.Label.RChoice.ChainHyp.isMinimal_chainCutMember`,
  `.isMinimal_chainBoxMember`, `.isMinimal_chainNewMember`: the members are defined
  (`prop:chain-identities`, first assertion).
* `CoreLean.WilsonLoop.Label.AreSmallOld.chainOuterAverages_eq_chainCutData`,
  `.chainOuterField_eq_zero`: `𝖵^Λ_𝒴 = 𝖵^c` and `B_1 = 0` on the bonds of the layers of the outer
  part with no end in `Λ_𝒳` (`prop:chain-identities`(iii)).
* `CoreLean.WilsonLoop.Label.AreSmallOld.isRegularData_chainOuterAverages_iff`: `𝖵^Λ_𝒴` is regular
  on `𝒴 ∩ W⁺` if and only if the averages of `U_{n,Λ}` are.
* `CoreLean.WilsonLoop.Label.AreSmallOld.chainOuterField_of_notMem`: `B_1 = 0` on the bonds of the
  layers of the outer part which are not bonds of `𝒴 ∩ W⁺`.
* `CoreLean.WilsonLoop.Label.RChoice.ChainHyp.bondDeviation_outer_lt_one`, `.norm_outerField_le`:
  so the bounds (H2) of `B_1` on `𝒴 ∩ W⁺` give them on all the bonds of these layers.

## Implementation notes

* **The numbers** of `thm:minimiser` (`MinimiserConstants`), of `thm:background-field`
  (`BackgroundFieldNumbers`, with `C_d ≥ 1` and `C'_d ≥ 1 + 4C_d`) and of
  `CriticalExpansionNumbers` are parameters, as the numbers of `thm:minimiser` are in
  `MinimiserExists`; the theorems which provide them instantiate them.  The numbers of the members
  are those of `thm:minimiser`, with `M_c ≥ L R₂ M₁` (`BoundaryParams.IsOfMinimiser`), and `ε_⋆` is
  the number of `lem:two-minimisers` at them (`MinimiserConstants.εStar`).
* **The logarithm of (H2)** is the series `bondLog`, which is `0` off its domain of convergence;
  (H2) therefore states, with the bounds of `B_Λ` and `B_1`, that their arguments lie in that
  domain (`lem:logarithm`(i)).  Since `C_dε₁ ≤ C'_dε₁ ≤ a^v_1 ≤ r_G` (H1 and `thm:minimiser`,
  `ChainHyp.Cd_mul_ε₁_le_r`), the arguments then lie in the ball of radius `r_G` about `1` where the
  Core reads its logarithm on `G` (`lem:logarithm`(ii), (iii); `ChainHyp.norm_box_sub_one_le`,
  `ChainHyp.norm_outer_sub_one_le`; see the docstring of `Label.RChoice.ChainHyp`).
* **The field after the operation** `V_n` equals `V''` off the boxes in `𝒵` (the paragraph before
  `eq:chain-box-field`, `Label.EqOffTreatedBoxes`); this standing property is a field of
  `Label.RChoice.ChainHyp`.
* **The identities (i), (ii)** read the function `𝓗` of `def:background-field` on a support (the
  outer part on `𝒴`, the new sequence on `W⁺ ∪ 𝒵`), at the pairs `(U_{n,Λ}, J(U_{n,Λ}))` and
  `(U_n, J(U_n))`.  Upstream has the moved minimiser on a support for its sequences `SeqDom`
  (`lem:support-moved-minimiser`, `RetainedSupportMovedMinimiserAt`); its bridge to the sequences
  `DomainSeq` and the fields `SupportField` is to be made before (i) and (ii) are stated.
* **The constraint fields.**  The last clause of (iii), that `𝔟_1 = 𝖻(𝖵^c, 𝖵^Λ_𝒴)` and
  `𝔟_Λ = 𝖻(𝖵^Λ, 𝖵^n)` vanish on the bonds with no end in `Λ_𝒳`, follows from the agreement of the
  two pairs of data on these bonds (`chainOuterAverages_eq_chainCutData`,
  `Label.newData_self_eq_chainBoxData_self`) and from `thm:background-field`(i); the constraint
  field `𝖻` is not defined for the data `CoreLean.WilsonLoop.Data` yet.
* **The norm** of the fields `B_Λ`, `B_1` is the operator norm of matrices, as for the fluctuation
  field of the boxes (`Label.boxFluctuation`).

## References

* Core, `prop:chain-identities`, `prop:chain-regular`, (H1)–(H3), `eq:critical-expansion-smallness`,
  `def:chain-members`, `eq:chain-box-field`, `thm:background-field`(i), `lem:two-minimisers`,
  `lem:logarithm`, `thm:minimiser`.
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

namespace WilsonLoop

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

-- TODO(move): next to `DomainSeq.MinimiserUniquenessHyp.isMinimal_axialMinimiser`, in
-- `Core/AxialMinimiser.lean`.
/-- **The measurable minimiser is minimal** for regular data (`thm:minimiser`(i)): it is the axial
minimiser (`measurableAxialMinimiser_eq`), which is minimal (`isMinimal_axialMinimiser`). -/
theorem DomainSeq.MinimiserUniquenessHyp.isMinimal_measurableAxialMinimiser [NeZero N]
    {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ} {hr : G.IsLogRadius r} {S : Scales}
    {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R] {D : DomainSeq S e he R}
    {W : Finset (Site S.size)} {hG : G.LieInput} {a₀v a₁v B₃ : ℝ}
    (H : D.MinimiserUniquenessHyp hr W hG a₀v a₁v B₃) (𝔱 : TransportRule G S) {V : Data G S}
    (hV : IsRegularData hr D W V a₁v) :
    IsMinimal hr D W hG a₀v V (measurableAxialMinimiser hr D W hG 𝔱 a₀v a₁v V) := by
  rw [H.measurableAxialMinimiser_eq]
  exact H.isMinimal_axialMinimiser 𝔱 hV

/-! ### The smallness of the critical expansion -/

/-- **The numbers of `lem:critical-expansion`** (Core): `a₅` of `thm:critical`, `c'₄` of
`prop:relative-average-order`, and `c₅`, `C_pf`, `B₂` of `thm:landau-gauge` and
`lem:plaquette-fields`. -/
structure CriticalExpansionNumbers where
  /-- The number `a₅` of `thm:critical`. -/
  a₅ : ℝ
  /-- The number `c'₄` of `prop:relative-average-order`. -/
  c₄' : ℝ
  /-- The number `c₅` of `thm:landau-gauge`. -/
  c₅ : ℝ
  /-- The number `C_pf` of `lem:plaquette-fields`. -/
  Cpf : ℝ
  /-- The number `B₂` of `thm:landau-gauge`. -/
  B₂ : ℝ

/-- **The smallness `eq:critical-expansion-smallness`** of `α₀`, `α₁` (Core,
`lem:critical-expansion`), for the side `L` of the blocks and the block sizes `M_c` and `M₁`:
`(M_c + 1) α₀ ≤ a₅`, `α₀ ≤ L⁻² c'₄`, `(M₁ + 1) C_pf α₀ + α₁ ≤ c₅` and
`B₂ (C_pf α₀ + α₁) ≤ a₅`. -/
def CriticalExpansionNumbers.IsSmall (K : CriticalExpansionNumbers) (L Mc M₁ : ℕ) (α₀ α₁ : ℝ) :
    Prop :=
  ((Mc : ℝ) + 1) * α₀ ≤ K.a₅ ∧ α₀ ≤ ((L : ℝ) ^ 2)⁻¹ * K.c₄' ∧
    ((M₁ : ℝ) + 1) * K.Cpf * α₀ + α₁ ≤ K.c₅ ∧ K.B₂ * (K.Cpf * α₀ + α₁) ≤ K.a₅

/-- **The signs of the numbers of `lem:critical-expansion`** (Core): `a₅`, `c'₄`, `c₅` are positive,
and also `C_pf ≥ 1` and `B₂ ≥ 0`.  They are so in `thm:critical`, `prop:relative-average-order`,
`thm:landau-gauge` and `lem:plaquette-fields`, where `C_pf` is a maximum of `1` and another number.
For `a₅ ≤ 0`, `c'₄ ≤ 0`, or `c₅ ≤ 0` with `C_pf > 0`, no `α₀ > 0`, `α₁ ≥ 0` satisfy
`eq:critical-expansion-smallness`, and the lemma says nothing. -/
structure CriticalExpansionNumbers.IsPos (K : CriticalExpansionNumbers) : Prop where
  /-- `a₅ > 0`. -/
  a₅_pos : 0 < K.a₅
  /-- `c'₄ > 0`. -/
  c₄'_pos : 0 < K.c₄'
  /-- `c₅ > 0`. -/
  c₅_pos : 0 < K.c₅
  /-- `C_pf ≥ 1`. -/
  one_le_Cpf : 1 ≤ K.Cpf
  /-- `B₂ ≥ 0`. -/
  B₂_nonneg : 0 ≤ K.B₂

/-- `C_pf ≥ 0`. -/
theorem CriticalExpansionNumbers.IsPos.Cpf_nonneg {K : CriticalExpansionNumbers} (h : K.IsPos) :
    0 ≤ K.Cpf :=
  zero_le_one.trans h.one_le_Cpf

/-- **`eq:critical-expansion-smallness` can be met** (Core): for `a₅`, `c'₄`, `c₅ > 0`, `C_pf ≥ 0`,
`B₂ ≥ 0`, a block side `L > 0` and all block sizes `M_c` and `M₁` it holds for all `α₀` and `α₁` up
to a positive number, which depends on the numbers, `L`, `M_c` and `M₁`. -/
theorem CriticalExpansionNumbers.exists_isSmall {K : CriticalExpansionNumbers} {L : ℕ}
    (ha₅ : 0 < K.a₅) (hc₄' : 0 < K.c₄') (hc₅ : 0 < K.c₅) (hCpf : 0 ≤ K.Cpf) (hB₂ : 0 ≤ K.B₂)
    (hL : 0 < L) (Mc M₁ : ℕ) :
    ∃ α > 0, ∀ α₀ α₁ : ℝ, α₀ ≤ α → α₁ ≤ α → K.IsSmall L Mc M₁ α₀ α₁ := by
  have hL' : (0 : ℝ) < L := Nat.cast_pos.2 hL
  obtain ⟨α, hα, hle⟩ : ∃ α > 0, α ≤ min (min (K.a₅ / (Mc + 1)) (((L : ℝ) ^ 2)⁻¹ * K.c₄'))
      (min (K.c₅ / ((M₁ + 1) * K.Cpf + 1)) (K.a₅ / (K.B₂ * (K.Cpf + 1) + 1))) :=
    ⟨_, by positivity, le_rfl⟩
  simp only [le_min_iff] at hle
  obtain ⟨⟨h₂, h₅⟩, h₃, h₄⟩ := hle
  rw [le_div_iff₀ (by positivity)] at h₂ h₃ h₄
  refine ⟨α, hα, fun α₀ α₁ h₀ h₁ ↦ ⟨?_, h₀.trans h₅, ?_, ?_⟩⟩
  · linarith [mul_le_mul_of_nonneg_left h₀ (by positivity : (0 : ℝ) ≤ Mc + 1)]
  · linarith [mul_le_mul_of_nonneg_left h₀ (by positivity : (0 : ℝ) ≤ (M₁ + 1) * K.Cpf)]
  · have := mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left h₀ hCpf) h₁) hB₂
    linarith

/-- `CriticalExpansionNumbers.exists_isSmall` for numbers with their signs. -/
theorem CriticalExpansionNumbers.IsPos.exists_isSmall {K : CriticalExpansionNumbers}
    (h : K.IsPos) {L : ℕ} (hL : 0 < L) (Mc M₁ : ℕ) :
    ∃ α > 0, ∀ α₀ α₁ : ℝ, α₀ ≤ α → α₁ ≤ α → K.IsSmall L Mc M₁ α₀ α₁ :=
  CriticalExpansionNumbers.exists_isSmall h.a₅_pos h.c₄'_pos h.c₅_pos h.Cpf_nonneg h.B₂_nonneg hL
    Mc M₁

namespace Label

variable {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : OperationParams}
  {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)}

/-! ### The outer part of the cut sequence and the new sequence off the boxes -/

namespace AreSmallOld

variable (h𝒳 : ℓ.AreSmallOld P 𝒳)
include h𝒳

/-- **The points of `𝒵` outside the boxes lie in the old domains `Ω''_j`, `j ≤ n`**: they lie in
`Ω''_n` (`treatedRegion_sdiff_subset_chainOldΩ`), and the old domains decrease. -/
theorem treatedRegion_sdiff_subset_chainOldΩ_of_le {j : ℕ} (hj : j ≤ n) :
    ℓ.treatedRegion 𝒳 \ ℓ.treatedBoxRegion P 𝒳 ⊆ ℓ.chainOldΩ P 𝒳 j :=
  h𝒳.treatedRegion_sdiff_subset_chainOldΩ.trans
    (antitone_nat_of_succ_le h𝒳.chainOldΩ_succ_subset hj)

variable {eMc M₁ : ℕ} (hL : 28 ≤ C.L) (hM₁ : M₁ ≤ C.L ^ eMc) (heMc : eMc + 2 ≤ C.eM)

/-- **Off the boxes the outer part of the cut sequence is the new sequence** (Core, the proof of
`prop:chain-identities`(iii)): at a point outside `Λ_𝒳`, hence outside `𝒲₃ ⊂ Λ_𝒳`, the cut
sequence is the old one (`mem_chainCutΩ_iff`), the point lies in `𝒴`, and the new sequence is the
old one, or contains the point together with the old one if it lies in `𝒵 \ Λ_𝒳`. -/
theorem mem_chainOuterSeq_Ω_iff {x : Site C.size} (hx : x ∉ ℓ.treatedBoxRegion P 𝒳) (i : ℕ) :
    x ∈ (h𝒳.chainOuterSeq hL M₁ hM₁ heMc).Ω i ↔ x ∈ (h𝒳.chainNewSeq hL).Ω i := by
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · simp only [DomainSeq.Ω_zero]
  have hx3 : x ∉ ℓ.chainNbhd P 𝒳 3 := fun h ↦
    hx (h𝒳.chainReducedRegion_subset_treatedBoxRegion
      (h𝒳.chainNbhd_three_subset_chainReducedRegion h))
  have hY : x ∈ ℓ.chainOuterRegion P 𝒳 :=
    mem_compl.2 fun h ↦ hx3 (chainNbhd_mono (by norm_num) h)
  rw [h𝒳.chainOuterSeq_Ω hL hM₁ heMc hi, chainNewSeq_Ω, chainNewΩ, mem_inter,
    h𝒳.mem_chainCutΩ_iff hL hM₁ heMc (Or.inr hx3) i]
  split_ifs with hin
  · rw [mem_union]
    refine ⟨fun h ↦ Or.inl h.1, fun h ↦ ⟨h.elim id fun hZ ↦ ?_, hY⟩⟩
    exact h𝒳.treatedRegion_sdiff_subset_chainOldΩ_of_le hin (mem_sdiff.2 ⟨hZ, hx⟩)
  · rw [chainOldΩ_of_gt (by omega)]
    simp

/-- **A bond of a layer of the outer part with no end in `Λ_𝒳` is a bond of the same layer of the
new sequence** (Core, the proof of `prop:chain-identities`(iii)). -/
theorem mem_layerBonds_chainNewSeq_of_chainOuterSeq {j : ℕ} {hj : j ≤ C.k}
    {b : Fin 4 × Site (C.cellNum j)} (hb : b ∈ (h𝒳.chainOuterSeq hL M₁ hM₁ heMc).layerBonds j hj)
    (hΛ : b ∉ C.bondsMeeting j hj (ℓ.treatedBoxRegion P 𝒳)) :
    b ∈ (h𝒳.chainNewSeq hL).layerBonds j hj := by
  refine (DomainSeq.mem_layerBonds_congr fun i x _ hx ↦ h𝒳.mem_chainOuterSeq_Ω_iff hL hM₁ heMc
    ?_ i).1 hb
  rcases hx with rfl | rfl
  · exact fun h ↦ hΛ (Scales.mem_bondsMeeting.2 (Or.inl h))
  · exact fun h ↦ hΛ (Scales.mem_bondsMeeting.2 (Or.inr h))

end AreSmallOld

/-! ### The hypotheses in two parts: what sees the gauge of the boxes, and what does not -/

namespace RChoice

variable {G : GaugeGroup N} [CompactSpace G.carrier] [NeZero N] {ρ : ℓ.RChoice}

/-- **The hypotheses of the chain on `U_n`, `U_{n,Λ}` and `B_1`** (Core, (H1), (H2), before
`prop:chain-identities`): the part of `ChainHyp` which does not depend on the gauge of the boxes
(`chainInvariantHyp_gauge_iff`, in `Core/ChainRegularGauge.lean`).  At the fields of the operation
(H1) and (H2) are conclusions of `prop:chain-regular` (its proof, "The four sets of data" and "The
fields"; `exists_chainInvariantHyp_chainOldData`), and are hypotheses here. -/
structure ChainInvariantHyp (hρ : ρ.TreatsSmallOld P) (𝔟 : BoundaryParams C G) (hL : 28 ≤ C.L)
    (K' : MinimiserConstants G 𝔟.r C.L) (Kd : BackgroundFieldNumbers) (ε₁ : ℝ)
    (V W₀ : Data G C.toScales) (VΛ Vn : GField G (C.cellNum n)) : Prop where
  /-- The field `V_n` after the operation equals `V''` on the bonds of `T^{(n)}` with an end in
  `𝒵` and none in `Λ_𝒳` (Core, the paragraph before `eq:chain-box-field`). -/
  newField_eq : ℓ.EqOffTreatedBoxes P ρ.treated V Vn
  /-- The numbers of `𝔟` are those of `thm:minimiser` at `K'`, with `M_c ≥ L R₂ M₁`. -/
  isOfMinimiser : 𝔟.IsOfMinimiser K'
  /-- (H1) `ε₁ > 0`. -/
  ε₁_pos : 0 < ε₁
  /-- (H1) `ε₁ ≤ ε_⋆ = a^v_1 R₂ M₁ / (40 M_c C'_d)`, the number of `lem:two-minimisers`. -/
  ε₁_le : ε₁ ≤ K'.εStar Kd 𝔟.eMc
  /-- (H1) `𝖵^Λ` is regular with `ε₁` for the new sequence on `W⁺ ∪ 𝒵`. -/
  isRegularData_box : IsRegularData 𝔟.hr (hρ.chainNewSeq hL) (ℓ.chainNewSupport ρ.treated)
    (ℓ.chainBoxData P ρ.treated V VΛ) ε₁
  /-- (H1) `𝖵^n` is regular with `ε₁` for the new sequence on `W⁺ ∪ 𝒵`. -/
  isRegularData_new : IsRegularData 𝔟.hr (hρ.chainNewSeq hL) (ℓ.chainNewSupport ρ.treated)
    (ρ.newData V Vn) ε₁
  /-- (H1) `𝖵^Λ_𝒴`, the averages of `U_{n,Λ}`, is regular with `ε₁` for the outer part of the cut
  sequence on `𝒴 ∩ W⁺`. -/
  isRegularData_outer : IsRegularData 𝔟.hr outerSeq[hρ, hL, 𝔟]
    (ℓ.chainOuterRegion P ρ.treated ∩ ℓ.supportPlus)
    (Data.averages 𝔟.hr (hρ.chainBoxField 𝔟 hL V VΛ)) ε₁
  /-- (H2) `B_Λ` is defined: `‖V_n(V^r_Λ)⁻¹ - 1‖ < 1` on the bonds of `T^{(n)}` with an end in
  `Λ_𝒳`, the domain of the series (`lem:logarithm`(i)). -/
  bondDeviation_box_lt_one : ∀ b ∈ C.bondsMeeting n ℓ.ord_le (ℓ.treatedBoxRegion P ρ.treated),
    bondDeviation Vn VΛ b < 1
  /-- (H2) `‖B_Λ(c)‖ ≤ C_d ε₁` on the bonds of `T^{(n)}` with an end in `Λ_𝒳`. -/
  norm_boxField_le : ∀ b ∈ C.bondsMeeting n ℓ.ord_le (ℓ.treatedBoxRegion P ρ.treated),
    ‖bondLog Vn VΛ b‖ ≤ Kd.Cd * ε₁
  /-- (H2) `B_1` is defined: `‖𝖵^c(𝖵^Λ_𝒴)⁻¹ - 1‖ < 1` on the bonds of the layers of the outer
  part with both ends in `𝒴 ∩ W⁺`, the domain of the series (`lem:logarithm`(i)).  On all the bonds
  of these layers it is `ChainHyp.bondDeviation_outer_lt_one`. -/
  bondDeviation_outer_lt_one_of_mem_bondsWithin : ∀ j (hj : j ≤ C.k),
    ∀ b ∈ outerSeq[hρ, hL, 𝔟].layerBonds j hj,
    b ∈ C.bondsWithin j hj (ℓ.chainOuterRegion P ρ.treated ∩ ℓ.supportPlus) →
      bondDeviation (ℓ.chainCutData P ρ.treated V W₀ j)
        (Data.averages 𝔟.hr (hρ.chainBoxField 𝔟 hL V VΛ) j) b < 1
  /-- (H2) `‖B_1(c)‖ ≤ C_d ε₁` on the bonds of the layers of the outer part with both ends in
  `𝒴 ∩ W⁺`.  On all the bonds of these layers it is `ChainHyp.norm_outerField_le`. -/
  norm_outerField_le_of_mem_bondsWithin : ∀ j (hj : j ≤ C.k),
    ∀ b ∈ outerSeq[hρ, hL, 𝔟].layerBonds j hj,
    b ∈ C.bondsWithin j hj (ℓ.chainOuterRegion P ρ.treated ∩ ℓ.supportPlus) →
      ‖bondLog (ℓ.chainCutData P ρ.treated V W₀ j)
        (Data.averages 𝔟.hr (hρ.chainBoxField 𝔟 hL V VΛ) j) b‖ ≤ Kd.Cd * ε₁

@[deprecated (since := "2026-12-26")]
alias ChainInvariantHyp.chainRegular_bondDeviation_outer_lt_one :=
  ChainInvariantHyp.bondDeviation_outer_lt_one_of_mem_bondsWithin

@[deprecated (since := "2026-12-26")]
alias ChainInvariantHyp.chainRegular_norm_outerField_le :=
  ChainInvariantHyp.norm_outerField_le_of_mem_bondsWithin

/-- **The hypotheses of the chain on `U_{1,2}`** (Core, (H1), (H3)): the part of `ChainHyp` which
depends on the gauge of the boxes.  In that gauge they are conclusions of `prop:chain-regular`. -/
structure ChainCutHyp (hρ : ρ.TreatsSmallOld P) (𝔟 : BoundaryParams C G) (hL : 28 ≤ C.L)
    (ε₁ α₀ : ℝ) (V W₀ : Data G C.toScales) : Prop where
  /-- (H1) `𝖵^c` is regular with `ε₁` for the cut sequence on `W⁺` (Core, the proof of
  `prop:chain-regular`, "The four sets of data"). -/
  isRegularData_cut : IsRegularData 𝔟.hr cutSeq[hρ, hL, 𝔟] ℓ.supportPlus
    (ℓ.chainCutData P ρ.treated V W₀) ε₁
  /-- (H3) `U_{1,2}` lies in the set `𝔘(α₀)` of the old sequence on `W⁺` (Core, the same proof, "The
  configuration `U_{1,2}` next to the surface" and "The hypothesis (H3)"). -/
  chainCutMember_mem : hρ.chainCutMember 𝔟 hL V W₀ ∈
    regularFields (hρ.chainOldSeq hL) ℓ.supportPlus 𝔟.hG α₀

end RChoice

/-! ### The averages `𝖵^Λ_𝒴` and the field `B_1` -/

variable {G : GaugeGroup N} [CompactSpace G.carrier] (𝔟 : BoundaryParams C G) (hL : 28 ≤ C.L)

namespace AreSmallOld

variable (h𝒳 : ℓ.AreSmallOld P 𝒳)

/-- **The data `𝖵^Λ_𝒴` on `𝒴`** (Core, (H1)): the averages of all orders of `U_{n,Λ}`, continued off
`W⁺ ∪ 𝒵` by its datum (`chainBoxField`), on the bonds with both ends in `𝒴 ∩ W⁺`, and the data `𝖵^c`
elsewhere.

(H1) calls `𝖵^Λ_𝒴` "data on `𝒴`".  The outer part of the cut sequence has no domain in `𝒲₂`, so
that every bond of `T^{(0)}` in `𝒲₂` is a bond of its layer `0`; the Core has no datum there, and
the averages of `U_{n,Λ}` need not be near `𝖵^c`.  Off `𝒴 ∩ W⁺` the definition uses the data `𝖵^c`,
so that the field `B_1` of (H2) is `0` on the bonds of the layers there
(`chainOuterField_of_notMem`).  These are bonds of `T^{(0)}`, as `𝒴 ∩ W⁺` has the collar of
`def:support` (`hasCollar_chainOuterInterPlus`), and on them `𝖵^c` does not read the data `W₀` of
the boxes (`chainCutData_zero_congr`), so that `V` stands in their place. -/
def chainOuterAverages (V : Data G C.toScales) (VΛ : GField G (C.cellNum n)) :
    Data G C.toScales :=
  Data.piecewise (fun i hi ↦ C.bondsWithin i hi (ℓ.chainOuterRegion P 𝒳 ∩ ℓ.supportPlus))
    (Data.averages 𝔟.hr (h𝒳.chainBoxField 𝔟 hL V VΛ)) (ℓ.chainCutData P 𝒳 V V)

/-- **The field `B_1 = (1/i) log(𝖵^c (𝖵^Λ_𝒴)⁻¹)`** (Core, (H2)), at a bond of the lattice
`T^{(j)}`; it is read on the bonds of the layers of the outer part of the cut sequence. -/
def chainOuterField (V W₀ : Data G C.toScales) (VΛ : GField G (C.cellNum n)) (j : ℕ)
    (b : Fin 4 × Site (C.cellNum j)) : Mat :=
  bondLog (ℓ.chainCutData P 𝒳 V W₀ j) (h𝒳.chainOuterAverages 𝔟 hL V VΛ j) b

variable {V W₀ : Data G C.toScales} {VΛ : GField G (C.cellNum n)}

/-- On the bonds with both ends in `𝒴 ∩ W⁺`, `𝖵^Λ_𝒴` is the average of `U_{n,Λ}`. -/
theorem chainOuterAverages_of_mem {j : ℕ} (hj : j ≤ C.k) {b : Fin 4 × Site (C.cellNum j)}
    (hb : b ∈ C.bondsWithin j hj (ℓ.chainOuterRegion P 𝒳 ∩ ℓ.supportPlus)) :
    h𝒳.chainOuterAverages 𝔟 hL V VΛ j b.1 b.2 =
      Data.averages 𝔟.hr (h𝒳.chainBoxField 𝔟 hL V VΛ) j b.1 b.2 :=
  Data.piecewise_apply_of_mem hj hb

/-- **On `𝒴 ∩ W⁺` the data `𝖵^Λ_𝒴` are the averages of `U_{n,Λ}`** (Core, (H1)), for every set `Y`
in it. -/
theorem averages_eqOnLayers_chainOuterAverages {Y : Finset (Site C.size)}
    (hY : Y ⊆ ℓ.chainOuterRegion P 𝒳 ∩ ℓ.supportPlus) {e R : ℕ} {he : e ≤ C.mT}
    (D : DomainSeq C.toScales e he R) :
    (Data.averages 𝔟.hr (h𝒳.chainBoxField 𝔟 hL V VΛ)).EqOnLayers D Y
      (h𝒳.chainOuterAverages 𝔟 hL V VΛ) :=
  ⟨fun _ hj _ _ h₁ h₂ ↦
    (Data.piecewise_apply_of_mem hj (Scales.mem_bondsWithin.2 ⟨hY h₁, hY h₂⟩)).symm⟩

/-- **`U_{n,Λ}` has the data `𝖵^Λ_𝒴` on `𝒴 ∩ W⁺`** (Core, (H1) and the proof of
`prop:chain-identities`(i)), and on every set in it which contains the blocks of the bonds of the
layers. -/
theorem restrict_mem_fieldsWithData_chainOuterAverages {Y : Finset (Site C.size)}
    (hY : Y ⊆ ℓ.chainOuterRegion P 𝒳 ∩ ℓ.supportPlus) {e R : ℕ} {he : e ≤ C.mT}
    {D : DomainSeq C.toScales e he R} (hD : D.ContainsLayerBlocks Y) :
    SupportField.restrict Y (h𝒳.chainBoxField 𝔟 hL V VΛ) ∈
      fieldsWithData 𝔟.hr D Y (h𝒳.chainOuterAverages 𝔟 hL V VΛ) :=
  hD.fieldsWithData_congr (h𝒳.averages_eqOnLayers_chainOuterAverages 𝔟 hL hY D) ▸
    restrict_mem_fieldsWithData_averages 𝔟.hr D Y _

omit [CompactSpace G.carrier] in
include h𝒳 in
/-- **On the bonds of `T^{(0)}`, `𝖵^c` does not read the data of the boxes** (Core,
`def:chain-members`(i)): they are read at the scale `n`, and `n ≥ 1` if there is a box. -/
theorem chainCutData_zero_congr (W₀' : Data G C.toScales) :
    ℓ.chainCutData P 𝒳 V W₀ 0 = ℓ.chainCutData P 𝒳 V W₀' 0 := by
  funext μ y
  have hb : (μ, y) ∉ ℓ.chainBoxBonds P 𝒳 0 (Nat.zero_le _) := fun h ↦ by
    obtain ⟨hn, h⟩ := mem_chainBoxBonds.1 h
    obtain ⟨x, hx⟩ : ∃ x, x ∈ ℓ.treatedBoxRegion P 𝒳 :=
      (Scales.mem_bondsMeeting.1 h).elim (⟨_, ·⟩) (⟨_, ·⟩)
    obtain ⟨X, hX, -⟩ := mem_treatedBoxRegion.1 hx
    have := (h𝒳 X hX).isActive.one_le_oldOrder
    have := P.oldOrder_le n
    omega
  rw [chainCutData, chainCutData, Data.piecewise_apply_of_notMem _ hb,
    Data.piecewise_apply_of_notMem _ hb]

/-- **`𝒴 ∩ W⁺` has the collar of `def:support` for the outer part** (Core,
`lem:chain-sequences`(iii)), at the numbers of `thm:minimiser`: `𝒴` is a support of the outer part
(`chainOuterSupport`), and `W⁺` has the collar about `Ω_1 ⊃ Ω^𝒴_1`. -/
theorem hasCollar_chainOuterInterPlus [NeZero N] {K' : MinimiserConstants G 𝔟.r C.L}
    (h𝔟 : 𝔟.IsOfMinimiser K') :
    (h𝒳.chainOuterSeq hL 𝔟.M₁ 𝔟.M₁_le 𝔟.eMc_add_two_le).HasCollar
      (ℓ.chainOuterRegion P 𝒳 ∩ ℓ.supportPlus) := fun x y hy hxy ↦
  mem_inter.2 ⟨(h𝒳.chainOuterSupport hL 𝔟.M₁_le 𝔟.eMc_add_two_le (h𝔟.M₁_eq ▸ K'.M₁_pos)
      h𝔟.eM₁_le_eM h𝔟.R₂_mul_M₁_le (heM₁ := h𝔟.eM₁_le_eM.trans
        (C.eM_le_mT.trans (Nat.le_add_right _ _)))).hasCollar K'.two_le_R₂_mul_M₁ x y hy hxy,
    ℓ.hasCollar_supportPlus x y (h𝒳.chainOuterSeq_Ω_one_subset hL 𝔟.M₁_le 𝔟.eMc_add_two_le hy) hxy⟩

/-- **`𝖵^Λ_𝒴` is regular on `𝒴 ∩ W⁺` if and only if the averages of `U_{n,Λ}` are** (Core, (H1)), at
the numbers of `thm:minimiser`: the regularity reads the data on the bonds of the layers with both
ends in the set (`Data.EqOnLayers.isRegularData_iff`), where the two agree. -/
theorem isRegularData_chainOuterAverages_iff [NeZero N] {K' : MinimiserConstants G 𝔟.r C.L}
    (h𝔟 : 𝔟.IsOfMinimiser K') {ε : ℝ} :
    IsRegularData 𝔟.hr outerSeq[h𝒳, hL, 𝔟] (ℓ.chainOuterRegion P 𝒳 ∩ ℓ.supportPlus)
        (h𝒳.chainOuterAverages 𝔟 hL V VΛ) ε ↔
      IsRegularData 𝔟.hr outerSeq[h𝒳, hL, 𝔟] (ℓ.chainOuterRegion P 𝒳 ∩ ℓ.supportPlus)
        (Data.averages 𝔟.hr (h𝒳.chainBoxField 𝔟 hL V VΛ)) ε :=
  ((h𝒳.averages_eqOnLayers_chainOuterAverages 𝔟 hL subset_rfl _).isRegularData_iff
    (K'.two_mul_L_le_of_mul_le h𝔟.R₂_mul_M₁_le) (h𝒳.hasCollar_chainOuterInterPlus 𝔟 hL h𝔟)).symm

/-- **Off `𝒴 ∩ W⁺`, `𝖵^Λ_𝒴 = 𝖵^c` on the layers of the outer part** (Core, (H1): `𝖵^Λ_𝒴` "are data
on `𝒴`"), at the numbers of `thm:minimiser`: such a bond is one of `T^{(0)}`
(`DomainSeq.HasCollar.mem_bondsWithin`). -/
theorem chainOuterAverages_of_notMem [NeZero N] {K' : MinimiserConstants G 𝔟.r C.L}
    (h𝔟 : 𝔟.IsOfMinimiser K') {j : ℕ} {hj : j ≤ C.k} {b : Fin 4 × Site (C.cellNum j)}
    (hb : b ∈ (h𝒳.chainOuterSeq hL 𝔟.M₁ 𝔟.M₁_le 𝔟.eMc_add_two_le).layerBonds j hj)
    (hbY : b ∉ C.bondsWithin j hj (ℓ.chainOuterRegion P 𝒳 ∩ ℓ.supportPlus)) :
    h𝒳.chainOuterAverages 𝔟 hL V VΛ j b.1 b.2 = ℓ.chainCutData P 𝒳 V W₀ j b.1 b.2 := by
  obtain rfl : j = 0 := by
    by_contra h0
    exact hbY ((h𝒳.hasCollar_chainOuterInterPlus 𝔟 hL h𝔟).mem_bondsWithin
      (K'.two_mul_L_le_of_mul_le h𝔟.R₂_mul_M₁_le) (Nat.one_le_iff_ne_zero.2 h0) hb)
  rw [chainOuterAverages, Data.piecewise_apply_of_notMem hj hbY,
    h𝒳.chainCutData_zero_congr (W₀ := W₀) V]

/-- **`B_1` vanishes on the layers of the outer part off `𝒴 ∩ W⁺`**
(`chainOuterAverages_of_notMem`): the Core reads (H2) on the bonds of `𝒴`. -/
theorem chainOuterField_of_notMem [NeZero N] {K' : MinimiserConstants G 𝔟.r C.L}
    (h𝔟 : 𝔟.IsOfMinimiser K') {j : ℕ} {hj : j ≤ C.k} {b : Fin 4 × Site (C.cellNum j)}
    (hb : b ∈ (h𝒳.chainOuterSeq hL 𝔟.M₁ 𝔟.M₁_le 𝔟.eMc_add_two_le).layerBonds j hj)
    (hbY : b ∉ C.bondsWithin j hj (ℓ.chainOuterRegion P 𝒳 ∩ ℓ.supportPlus)) :
    h𝒳.chainOuterField 𝔟 hL V W₀ VΛ j b = 0 := by
  unfold chainOuterField bondLog
  rw [h𝒳.chainOuterAverages_of_notMem 𝔟 hL (W₀ := W₀) h𝔟 hb hbY]
  exact bondLog_self (ℓ.chainCutData P 𝒳 V W₀ j) b

end AreSmallOld

/-! ### The hypotheses (H1)–(H3) -/

namespace RChoice

variable {ρ : ℓ.RChoice} (hρ : ρ.TreatsSmallOld P)

/-- **The hypotheses (H1)–(H3) of the identities of the chain** (Core, before
`prop:chain-identities`), for the operation `ρ` whose treated components `𝒳` are small and old,
the data `V = V''` of the term, data `W₀` (to be the reference data of the boxes), the box
background `V^r_Λ` and the field `V_n` after the operation; with the numbers `K'` of
`thm:minimiser`, the numbers `Kd` of `thm:background-field` and the numbers `K` of
`lem:critical-expansion`.  They are the hypotheses on `U_n`, `U_{n,Λ}` and `B_1`
(`ChainInvariantHyp`), those on `U_{1,2}` (`ChainCutHyp`), and the smallness of `α₀`, `α₁`.
* The field after the operation (the paragraph before `eq:chain-box-field`): `V_n = V''` on the
  bonds of `T^{(n)}` with an end in `𝒵` and none in `Λ_𝒳`.
* The numbers of `𝔟` are those of `thm:minimiser` at `K'`, with `M_c ≥ L R₂ M₁`
  (`BoundaryParams.IsOfMinimiser`).
* (H1) `0 < ε₁ ≤ ε_⋆`, with `ε_⋆ = a^v_1 R₂ M₁ / (40 M_c C'_d)` of `lem:two-minimisers`
  (`MinimiserConstants.εStar`), so that `thm:background-field` holds with `ε₁`
  (`C'_dε₁ ≤ a^v_1`, `ChainHyp.Cd'_mul_le`); the data
  `𝖵^c`, `𝖵^Λ`, `𝖵^n` are regular with `ε₁` for the cut and the new sequence on their supports `W⁺`
  and `W⁺ ∪ 𝒵`; the averages `𝖵^Λ_𝒴` of `U_{n,Λ}` are regular with `ε₁` for the outer part of the
  cut sequence on `𝒴 ∩ W⁺`.
* (H2) `B_Λ = (1/i) log(V_n(V^r_Λ)⁻¹)` and `B_1 = (1/i) log(𝖵^c(𝖵^Λ_𝒴)⁻¹)` are defined, and
  `‖B_Λ(c)‖ ≤ C_d ε₁` on the bonds of `T^{(n)}` with an end in `Λ_𝒳`, `‖B_1(c)‖ ≤ C_d ε₁` on the
  bonds of the layers of the outer part with both ends in `𝒴 ∩ W⁺`.
* (H3) `α₀`, `α₁` satisfy `eq:critical-expansion-smallness`, and `U_{1,2}` lies in the set `𝔘(α₀)`
  of the old sequence on `W⁺`.

**The logarithm of (H2).**  The logarithm `bondLog` is the series of `lem:logarithm`(i), which
converges on the ball `‖W - 1‖ < 1` and which is `0` off its domain of convergence (at `W = -1`
in `SU(2)`, say).  The Core's (H2) presupposes that its logarithm is defined: (H2) states it on the
bonds of the bounds (`bondDeviation_box_lt_one`, `bondDeviation_outer_lt_one_of_mem_bondsWithin`).
There `lem:logarithm`(iii) gives `‖W - 1‖ ≤ ‖B‖ ≤ C_dε₁`, and the Core reads the logarithm on `G`
through `lem:logarithm`(ii), on the ball of radius `r_G` (where `(1/i) log W ∈ 𝔤`, which the gauge
transformations with values in `G` of the identities need).  The smallness `C_dε₁ ≤ r_G` which this
needs follows from (H1) and `thm:minimiser`:
`C_dε₁ ≤ C'_dε₁ ≤ a^v_1 ≤ ½a^v_0 ≤ ½L⁻²c'_4 ≤ ½c₂ ≤ r_G/(16√N L²)` (`ChainHyp.Cd_mul_ε₁_le_r`,
`MinimiserConstants.a₁v_le_r` at the numbers `K'` of `𝔟`); the ball is then derived
(`ChainHyp.norm_box_sub_one_le`, `ChainHyp.norm_outer_sub_one_le`).

**The constants.**  `K'`, `Kd` and `K` are parameters here; `C_d ≥ 1` and `C'_d ≥ 1 + 4C_d` are
fields of `Kd` (`BackgroundFieldNumbers`), and `ε_⋆` is the number `K'.εStar Kd M_c` of
`lem:two-minimisers`.  The identities (i), (ii) take them from named properties of the constants of
`thm:minimiser`, `thm:background-field` and `lem:critical-expansion`, never as numbers quantified
over all values.

**The data on `𝒴`.**  (H1) calls `𝖵^Λ_𝒴` "data on `𝒴`"; `U_{n,Λ}` is formed on `W⁺ ∪ 𝒵` only, the
data are not regular in the regions of large fields outside the first domain (`def:chain-members`),
and the remark after `def:chain-members` gives the outer part the Dirichlet domain `𝒴 ∩ W`.  The
regularity and the bounds of `B_1` are asked on `𝒴 ∩ W⁺`, for the averages of `U_{n,Λ}`; for the
data `𝖵^Λ_𝒴` the regularity is `ChainHyp.isRegularData_chainOuterAverages`.  On the other bonds of
the layers of the outer part `𝖵^Λ_𝒴 = 𝖵^c` by definition (`AreSmallOld.chainOuterAverages`), and the
bounds hold on all of them (`ChainHyp.norm_outerField_le`,
`ChainHyp.bondDeviation_outer_lt_one`). -/
structure ChainHyp [NeZero N] (K' : MinimiserConstants G 𝔟.r C.L) (Kd : BackgroundFieldNumbers)
    (K : CriticalExpansionNumbers)
    (ε₁ α₀ α₁ : ℝ) (V W₀ : Data G C.toScales) (VΛ Vn : GField G (C.cellNum n)) : Prop extends
    ChainInvariantHyp hρ 𝔟 hL K' Kd ε₁ V W₀ VΛ Vn, ChainCutHyp hρ 𝔟 hL ε₁ α₀ V W₀ where
  /-- (H3) the smallness `eq:critical-expansion-smallness`. -/
  isSmall : K.IsSmall C.L (C.L ^ 𝔟.eMc) 𝔟.M₁ α₀ α₁

@[deprecated (since := "2026-12-26")] alias ChainInvariantHyp.chainHyp := ChainHyp.mk

variable {hρ 𝔟 hL} [NeZero N] {K' : MinimiserConstants G 𝔟.r C.L} {Kd : BackgroundFieldNumbers}
  {K : CriticalExpansionNumbers} {ε₁ α₀ α₁ : ℝ}
  {V W₀ : Data G C.toScales} {VΛ Vn : GField G (C.cellNum n)} {B₃ : ℝ}

namespace ChainHyp

variable (H : ρ.ChainHyp 𝔟 hL hρ K' Kd K ε₁ α₀ α₁ V W₀ VΛ Vn)
include H

/-- (H1) `C'_dε₁ ≤ a^v_1`, the condition on the constant of the data under which
`thm:background-field` holds with `ε₁`: `ε₁ ≤ ε_⋆` and `R₂ M₁ ≤ 40 M_c`
(`BoundaryParams.IsOfMinimiser.Cd'_mul_le_of_le_εStar`). -/
theorem Cd'_mul_le : Kd.Cd' * ε₁ ≤ 𝔟.a₁v :=
  H.isOfMinimiser.Cd'_mul_le_of_le_εStar H.ε₁_le

/-- The bound `a^v_1` of the numbers of `𝔟` is at most `r_G` (`MinimiserConstants.a₁v_le_r`:
`a^v_1 ≤ ½a^v_0 ≤ ½c₂ ≤ r_G/(16√N L²)`). -/
theorem a₁v_le_r : 𝔟.a₁v ≤ 𝔟.r :=
  H.isOfMinimiser.a₁v_le_r

/-- `ε₁ ≤ a^v_1`, as `ε₁ ≤ C'_dε₁ ≤ a^v_1`. -/
theorem ε₁_le_a₁v : ε₁ ≤ 𝔟.a₁v :=
  Kd.le_of_Cd'_mul_le H.ε₁_pos.le H.Cd'_mul_le

/-- The radius `C_dε₁` of the polydisc of (H2) is nonnegative. -/
theorem Cd_mul_ε₁_nonneg : 0 ≤ Kd.Cd * ε₁ :=
  mul_nonneg Kd.Cd_nonneg H.ε₁_pos.le

/-- `C_dε₁ ≤ a^v_1`, as `C_dε₁ ≤ C'_dε₁ ≤ a^v_1`. -/
theorem Cd_mul_ε₁_le_a₁v : Kd.Cd * ε₁ ≤ 𝔟.a₁v :=
  Kd.Cd_mul_le_of_Cd'_mul_le H.ε₁_pos.le H.Cd'_mul_le

/-- **The radius of (H2) is at most `r_G`**: `C_dε₁ ≤ C'_dε₁ ≤ a^v_1 ≤ r_G` (H1 and the numbers of
`thm:minimiser`, `MinimiserConstants.a₁v_le_r`), so that the arguments of the logarithms of (H2)
lie in the ball of radius `r_G` on which the Core reads them on `G` (`lem:logarithm`(ii)). -/
theorem Cd_mul_ε₁_le_r : Kd.Cd * ε₁ ≤ 𝔟.r :=
  H.Cd_mul_ε₁_le_a₁v.trans H.a₁v_le_r

/-- (H2) `‖V_n(V^r_Λ)⁻¹ - 1‖ ≤ r_G` at a bond of `T^{(n)}` with an end in `Λ_𝒳`: on the domain
of the series, `‖V_n(V^r_Λ)⁻¹ - 1‖ ≤ ‖B_Λ‖ ≤ C_dε₁ ≤ r_G` (`lem:logarithm`(iii)). -/
theorem norm_box_sub_one_le {b : Fin 4 × Site (C.cellNum n)}
    (hb : b ∈ C.bondsMeeting n ℓ.ord_le (ℓ.treatedBoxRegion P ρ.treated)) :
    ‖(((Vn b.1 b.2 * (VΛ b.1 b.2)⁻¹ : G.carrier) : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Mat) - 1‖ ≤
      𝔟.r :=
  (bondDeviation_le_ofReal_iff 𝔟.hr.pos.le).1 <| bondDeviation_le_of_norm_bondLog_le
    (H.bondDeviation_box_lt_one b hb) ((H.norm_boxField_le b hb).trans H.Cd_mul_ε₁_le_r)

/-- (H1) `𝖵^Λ_𝒴` is regular with `ε₁` for the outer part of the cut sequence on `𝒴 ∩ W⁺`: there it
is the averages of `U_{n,Λ}` (`AreSmallOld.isRegularData_chainOuterAverages_iff`). -/
theorem isRegularData_chainOuterAverages : IsRegularData 𝔟.hr outerSeq[hρ, hL, 𝔟]
    (ℓ.chainOuterRegion P ρ.treated ∩ ℓ.supportPlus) (hρ.chainOuterAverages 𝔟 hL V VΛ) ε₁ :=
  (hρ.isRegularData_chainOuterAverages_iff 𝔟 hL H.isOfMinimiser).2 H.isRegularData_outer

/-- (H2) `B_1` is defined on all the bonds of the layers of the outer part: off `𝒴 ∩ W⁺` the two
data are equal (`AreSmallOld.chainOuterAverages_of_notMem`). -/
theorem bondDeviation_outer_lt_one (j : ℕ) (hj : j ≤ C.k) (b : Fin 4 × Site (C.cellNum j))
    (hb : b ∈ (hρ.chainOuterSeq hL 𝔟.M₁ 𝔟.M₁_le 𝔟.eMc_add_two_le).layerBonds j hj) :
    bondDeviation (ℓ.chainCutData P ρ.treated V W₀ j) (hρ.chainOuterAverages 𝔟 hL V VΛ j) b <
      1 := by
  by_cases hbY : b ∈ C.bondsWithin j hj (ℓ.chainOuterRegion P ρ.treated ∩ ℓ.supportPlus)
  · rw [bondDeviation_congr rfl (hρ.chainOuterAverages_of_mem 𝔟 hL hj hbY)]
    exact H.bondDeviation_outer_lt_one_of_mem_bondsWithin j hj b hb hbY
  · simp [bondDeviation, hρ.chainOuterAverages_of_notMem 𝔟 hL (W₀ := W₀) H.isOfMinimiser hb hbY]

/-- (H2) `‖B_1(c)‖ ≤ C_d ε₁` on all the bonds of the layers of the outer part: off `𝒴 ∩ W⁺`, `B_1`
vanishes (`AreSmallOld.chainOuterField_of_notMem`). -/
theorem norm_outerField_le (j : ℕ) (hj : j ≤ C.k) (b : Fin 4 × Site (C.cellNum j))
    (hb : b ∈ (hρ.chainOuterSeq hL 𝔟.M₁ 𝔟.M₁_le 𝔟.eMc_add_two_le).layerBonds j hj) :
    ‖hρ.chainOuterField 𝔟 hL V W₀ VΛ j b‖ ≤ Kd.Cd * ε₁ := by
  by_cases hbY : b ∈ C.bondsWithin j hj (ℓ.chainOuterRegion P ρ.treated ∩ ℓ.supportPlus)
  · unfold AreSmallOld.chainOuterField
    rw [bondLog_congr rfl (hρ.chainOuterAverages_of_mem 𝔟 hL hj hbY)]
    exact H.norm_outerField_le_of_mem_bondsWithin j hj b hb hbY
  · rw [hρ.chainOuterField_of_notMem 𝔟 hL H.isOfMinimiser hb hbY, norm_zero]
    exact H.Cd_mul_ε₁_nonneg

/-- (H2) `‖𝖵^c(𝖵^Λ_𝒴)⁻¹ - 1‖ ≤ r_G` at a bond of a layer of the outer part: on the domain of the
series, `‖𝖵^c(𝖵^Λ_𝒴)⁻¹ - 1‖ ≤ ‖B_1‖ ≤ C_dε₁ ≤ r_G` (`lem:logarithm`(iii)). -/
theorem norm_outer_sub_one_le {j : ℕ} (hj : j ≤ C.k) {b : Fin 4 × Site (C.cellNum j)}
    (hb : b ∈ (hρ.chainOuterSeq hL 𝔟.M₁ 𝔟.M₁_le 𝔟.eMc_add_two_le).layerBonds j hj) :
    ‖(((ℓ.chainCutData P ρ.treated V W₀ j b.1 b.2 *
      (hρ.chainOuterAverages 𝔟 hL V VΛ j b.1 b.2)⁻¹ : G.carrier) :
        (Matrix (Fin N) (Fin N) ℂ)ˣ) : Mat) - 1‖ ≤ 𝔟.r :=
  (bondDeviation_le_ofReal_iff 𝔟.hr.pos.le).1 <| bondDeviation_le_of_norm_bondLog_le
    (H.bondDeviation_outer_lt_one j hj b hb)
    ((H.norm_outerField_le j hj b hb).trans H.Cd_mul_ε₁_le_r)

/-- **`U_{1,2}` is a minimal configuration of the cut sequence for `𝖵^c`** (Core,
`prop:chain-identities`, "the three members are defined"), by (H1) and `thm:minimiser` on `W⁺`. -/
theorem isMinimal_chainCutMember
    (HU : (hρ.chainCutSeq hL 𝔟.M₁ 𝔟.M₁_le 𝔟.eMc_add_two_le).MinimiserUniquenessHyp 𝔟.hr
      ℓ.supportPlus 𝔟.hG 𝔟.a₀v 𝔟.a₁v B₃) :
    IsMinimal 𝔟.hr (hρ.chainCutSeq hL 𝔟.M₁ 𝔟.M₁_le 𝔟.eMc_add_two_le) ℓ.supportPlus 𝔟.hG 𝔟.a₀v
      (ℓ.chainCutData P ρ.treated V W₀) (hρ.chainCutMember 𝔟 hL V W₀) :=
  HU.isMinimal_measurableAxialMinimiser _ (H.isRegularData_cut.mono H.ε₁_le_a₁v)

/-- **`U_{n,Λ}` is a minimal configuration of the new sequence for `𝖵^Λ`** (Core,
`prop:chain-identities`, "the three members are defined"), by (H1) and `thm:minimiser` on
`W⁺ ∪ 𝒵`. -/
theorem isMinimal_chainBoxMember
    (HU : (hρ.chainNewSeq hL).MinimiserUniquenessHyp 𝔟.hr (ℓ.chainNewSupport ρ.treated) 𝔟.hG
      𝔟.a₀v 𝔟.a₁v B₃) :
    IsMinimal 𝔟.hr (hρ.chainNewSeq hL) (ℓ.chainNewSupport ρ.treated) 𝔟.hG 𝔟.a₀v
      (ℓ.chainBoxData P ρ.treated V VΛ) (hρ.chainBoxMember 𝔟 hL V VΛ) :=
  HU.isMinimal_measurableAxialMinimiser _ (H.isRegularData_box.mono H.ε₁_le_a₁v)

/-- **`U_n` is a minimal configuration of the new sequence for `𝖵^n`** (Core,
`prop:chain-identities`, "the three members are defined"), by (H1) and `thm:minimiser` on
`W⁺ ∪ 𝒵`. -/
theorem isMinimal_chainNewMember
    (HU : (hρ.chainNewSeq hL).MinimiserUniquenessHyp 𝔟.hr (ℓ.chainNewSupport ρ.treated) 𝔟.hG
      𝔟.a₀v 𝔟.a₁v B₃) :
    IsMinimal 𝔟.hr (hρ.chainNewSeq hL) (ℓ.chainNewSupport ρ.treated) 𝔟.hG 𝔟.a₀v
      (ρ.newData V Vn) (ρ.chainNewMember 𝔟 hL hρ V Vn) :=
  HU.isMinimal_measurableAxialMinimiser _ (H.isRegularData_new.mono H.ε₁_le_a₁v)

end ChainHyp

end RChoice

/-! ### The data of the identities off the boxes (`prop:chain-identities`(iii)) -/

namespace AreSmallOld

variable (h𝒳 : ℓ.AreSmallOld P 𝒳) {V W₀ : Data G C.toScales} {VΛ : GField G (C.cellNum n)}

/-- **`𝖵^Λ_𝒴 = 𝖵^c` off the boxes** (Core, the proof of `prop:chain-identities`(iii)): a bond of a
layer of the outer part with no end in `Λ_𝒳` is a bond of the same layer of the new sequence
(`mem_layerBonds_chainNewSeq_of_chainOuterSeq`), at which the average of `U_{n,Λ}` is its datum
`𝖵^Λ = V''`, if `U_{n,Λ}` has the data `𝖵^Λ` and both ends of the bond lie in its support; and
`𝖵^c = V''` there. -/
theorem chainOuterAverages_eq_chainCutData
    (hU : h𝒳.chainBoxMember 𝔟 hL V VΛ ∈
      fieldsWithData 𝔟.hr (h𝒳.chainNewSeq hL) (ℓ.chainNewSupport 𝒳) (ℓ.chainBoxData P 𝒳 V VΛ))
    {j : ℕ} (hj : j ≤ C.k) {b : Fin 4 × Site (C.cellNum j)}
    (hb : b ∈ (h𝒳.chainOuterSeq hL 𝔟.M₁ 𝔟.M₁_le 𝔟.eMc_add_two_le).layerBonds j hj)
    (hΛ : b ∉ C.bondsMeeting j hj (ℓ.treatedBoxRegion P 𝒳))
    (h₁ : (C.cells j hj).centre b.2 ∈ ℓ.chainNewSupport 𝒳)
    (h₂ : (C.cells j hj).centre (b.2 + unit _ b.1) ∈ ℓ.chainNewSupport 𝒳) :
    h𝒳.chainOuterAverages 𝔟 hL V VΛ j b.1 b.2 = ℓ.chainCutData P 𝒳 V W₀ j b.1 b.2 := by
  have hnew := h𝒳.mem_layerBonds_chainNewSeq_of_chainOuterSeq hL 𝔟.M₁_le 𝔟.eMc_add_two_le hb hΛ
  rw [h𝒳.chainCutData_of_notMem hj hΛ]
  by_cases hbY : b ∈ C.bondsWithin j hj (ℓ.chainOuterRegion P 𝒳 ∩ ℓ.supportPlus)
  · rw [h𝒳.chainOuterAverages_of_mem 𝔟 hL hj hbY, Data.averages_apply_of_le _ _ hj]
    exact (hU j hj b hnew h₁ h₂).trans (chainBoxData_of_notMem hj hΛ)
  · rw [chainOuterAverages, Data.piecewise_apply_of_notMem hj hbY,
      h𝒳.chainCutData_of_notMem hj hΛ]

/-- **`B_1` vanishes off the boxes** (Core, `prop:chain-identities`(iii)): on a bond of a layer of
the outer part with no end in `Λ_𝒳` and both ends in the support of `U_{n,Λ}`, if `U_{n,Λ}` has
the data `𝖵^Λ` (`chainOuterAverages_eq_chainCutData`). -/
theorem chainOuterField_eq_zero
    (hU : h𝒳.chainBoxMember 𝔟 hL V VΛ ∈
      fieldsWithData 𝔟.hr (h𝒳.chainNewSeq hL) (ℓ.chainNewSupport 𝒳) (ℓ.chainBoxData P 𝒳 V VΛ))
    {j : ℕ} (hj : j ≤ C.k) {b : Fin 4 × Site (C.cellNum j)}
    (hb : b ∈ (h𝒳.chainOuterSeq hL 𝔟.M₁ 𝔟.M₁_le 𝔟.eMc_add_two_le).layerBonds j hj)
    (hΛ : b ∉ C.bondsMeeting j hj (ℓ.treatedBoxRegion P 𝒳))
    (h₁ : (C.cells j hj).centre b.2 ∈ ℓ.chainNewSupport 𝒳)
    (h₂ : (C.cells j hj).centre (b.2 + unit _ b.1) ∈ ℓ.chainNewSupport 𝒳) :
    h𝒳.chainOuterField 𝔟 hL V W₀ VΛ j b = 0 := by
  unfold chainOuterField bondLog
  rw [h𝒳.chainOuterAverages_eq_chainCutData 𝔟 hL hU hj hb hΛ h₁ h₂]
  exact bondLog_self (ℓ.chainCutData P 𝒳 V W₀ j) b

end AreSmallOld

end Label

end WilsonLoop

end CoreLean
