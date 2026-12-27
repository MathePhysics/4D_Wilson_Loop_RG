module

public import CoreLean.WilsonLoop.Core.BondLogDeviation
public import CoreLean.WilsonLoop.Core.ChainMembers
public import CoreLean.WilsonLoop.Core.DeviationTest
public import CoreLean.WilsonLoop.Core.MinimiserBoundaryParams
public import CoreLean.WilsonLoop.Core.SupportBackgroundBase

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
* `CoreLean.WilsonLoop.Label.AreSmallOld.chainOuterAverages`: the averages `𝖵^Λ_𝒴` of `U_{n,Λ}`.
* `CoreLean.WilsonLoop.Label.AreSmallOld.chainOuterField`: the field `B_1`.
* `CoreLean.WilsonLoop.Label.RChoice.ChainHyp`: the hypotheses (H1)–(H3).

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

* Core, `prop:chain-identities`, (H1)–(H3), `eq:critical-expansion-smallness`, `def:chain-members`,
  `eq:chain-box-field`, `thm:background-field`(i), `lem:two-minimisers`, `lem:logarithm`,
  `thm:minimiser`.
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

/-! ### The averages `𝖵^Λ_𝒴` and the field `B_1` -/

variable {G : GaugeGroup N} [CompactSpace G.carrier] (𝔟 : BoundaryParams C G) (hL : 28 ≤ C.L)

namespace AreSmallOld

variable (h𝒳 : ℓ.AreSmallOld P 𝒳)

/-- **The averages `𝖵^Λ_𝒴` of `U_{n,Λ}`** (Core, (H1)): the averages of all orders of `U_{n,Λ}`,
continued off `W⁺ ∪ 𝒵` by its datum; only their values on the bonds of the layers of the outer
part of the cut sequence are read. -/
def chainOuterAverages (V : Data G C.toScales) (VΛ : GField G (C.cellNum n)) :
    Data G C.toScales :=
  Data.averages 𝔟.hr
    ((h𝒳.chainBoxMember 𝔟 hL V VΛ).extend (ℓ.chainBoxData P 𝒳 V VΛ).background)

/-- **The field `B_1 = (1/i) log(𝖵^c (𝖵^Λ_𝒴)⁻¹)`** (Core, (H2)), at a bond of the lattice
`T^{(j)}`; it is read on the bonds of the layers of the outer part of the cut sequence. -/
def chainOuterField (V W₀ : Data G C.toScales) (VΛ : GField G (C.cellNum n)) (j : ℕ)
    (b : Fin 4 × Site (C.cellNum j)) : Mat :=
  bondLog (ℓ.chainCutData P 𝒳 V W₀ j) (h𝒳.chainOuterAverages 𝔟 hL V VΛ j) b

end AreSmallOld

/-! ### The hypotheses (H1)–(H3) -/

namespace RChoice

variable {ρ : ℓ.RChoice} (hρ : ρ.TreatsSmallOld P)

/-- **The hypotheses (H1)–(H3) of the identities of the chain** (Core, before
`prop:chain-identities`), for the operation `ρ` whose treated components `𝒳` are small and old,
the data `V = V''` of the term, data `W₀` (to be the reference data of the boxes), the box
background `V^r_Λ` and the field `V_n` after the operation; with the numbers `K'` of
`thm:minimiser`, the numbers `Kd` of `thm:background-field` and the numbers `K` of
`lem:critical-expansion`.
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
  bonds of the layers of the outer part.
* (H3) `α₀`, `α₁` satisfy `eq:critical-expansion-smallness`, and `U_{1,2}` lies in the set `𝔘(α₀)`
  of the old sequence on `W⁺`.

**The logarithm of (H2).**  The logarithm `bondLog` is the series of `lem:logarithm`(i), which
converges on the ball `‖W - 1‖ < 1` and which is `0` off its domain of convergence (at `W = -1`
in `SU(2)`, say).  The Core's (H2) presupposes that its logarithm is defined: (H2) states it on the
bonds of the bounds (`bondDeviation_box_lt_one`, `bondDeviation_outer_lt_one`).  There
`lem:logarithm`(iii) gives `‖W - 1‖ ≤ ‖B‖ ≤ C_dε₁`, and the Core reads the logarithm on `G` through
`lem:logarithm`(ii), on the ball of radius `r_G` (where `(1/i) log W ∈ 𝔤`, which the gauge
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
regularity is asked on `𝒴 ∩ W⁺`. -/
structure ChainHyp [NeZero N] (K' : MinimiserConstants G 𝔟.r C.L) (Kd : BackgroundFieldNumbers)
    (K : CriticalExpansionNumbers)
    (ε₁ α₀ α₁ : ℝ) (V W₀ : Data G C.toScales) (VΛ Vn : GField G (C.cellNum n)) : Prop where
  /-- The field `V_n` after the operation equals `V''` on the bonds of `T^{(n)}` with an end in
  `𝒵` and none in `Λ_𝒳` (Core, the paragraph before `eq:chain-box-field`). -/
  newField_eq : ℓ.EqOffTreatedBoxes P ρ.treated V Vn
  /-- The numbers of `𝔟` are those of `thm:minimiser` at `K'`, with `M_c ≥ L R₂ M₁`. -/
  isOfMinimiser : 𝔟.IsOfMinimiser K'
  /-- (H1) `ε₁ > 0`. -/
  ε₁_pos : 0 < ε₁
  /-- (H1) `ε₁ ≤ ε_⋆ = a^v_1 R₂ M₁ / (40 M_c C'_d)`, the number of `lem:two-minimisers`. -/
  ε₁_le : ε₁ ≤ K'.εStar Kd 𝔟.eMc
  /-- (H1) `𝖵^c` is regular with `ε₁` for the cut sequence on `W⁺`. -/
  isRegularData_cut : IsRegularData 𝔟.hr (hρ.chainCutSeq hL 𝔟.M₁ 𝔟.M₁_le 𝔟.eMc_add_two_le)
    ℓ.supportPlus (ℓ.chainCutData P ρ.treated V W₀) ε₁
  /-- (H1) `𝖵^Λ` is regular with `ε₁` for the new sequence on `W⁺ ∪ 𝒵`. -/
  isRegularData_box : IsRegularData 𝔟.hr (hρ.chainNewSeq hL) (ℓ.chainNewSupport ρ.treated)
    (ℓ.chainBoxData P ρ.treated V VΛ) ε₁
  /-- (H1) `𝖵^n` is regular with `ε₁` for the new sequence on `W⁺ ∪ 𝒵`. -/
  isRegularData_new : IsRegularData 𝔟.hr (hρ.chainNewSeq hL) (ℓ.chainNewSupport ρ.treated)
    (ρ.newData V Vn) ε₁
  /-- (H1) `𝖵^Λ_𝒴` is regular with `ε₁` for the outer part of the cut sequence on `𝒴 ∩ W⁺`. -/
  isRegularData_outer : IsRegularData 𝔟.hr (hρ.chainOuterSeq hL 𝔟.M₁ 𝔟.M₁_le 𝔟.eMc_add_two_le)
    (ℓ.chainOuterRegion P ρ.treated ∩ ℓ.supportPlus) (hρ.chainOuterAverages 𝔟 hL V VΛ) ε₁
  /-- (H2) `B_Λ` is defined: `‖V_n(V^r_Λ)⁻¹ - 1‖ < 1` on the bonds of `T^{(n)}` with an end in
  `Λ_𝒳`, the domain of the series (`lem:logarithm`(i)). -/
  bondDeviation_box_lt_one : ∀ b ∈ C.bondsMeeting n ℓ.ord_le (ℓ.treatedBoxRegion P ρ.treated),
    bondDeviation Vn VΛ b < 1
  /-- (H2) `‖B_Λ(c)‖ ≤ C_d ε₁` on the bonds of `T^{(n)}` with an end in `Λ_𝒳`. -/
  norm_boxField_le : ∀ b ∈ C.bondsMeeting n ℓ.ord_le (ℓ.treatedBoxRegion P ρ.treated),
    ‖bondLog Vn VΛ b‖ ≤ Kd.Cd * ε₁
  /-- (H2) `B_1` is defined: `‖𝖵^c(𝖵^Λ_𝒴)⁻¹ - 1‖ < 1` on the bonds of the layers of the outer
  part, the domain of the series (`lem:logarithm`(i)). -/
  bondDeviation_outer_lt_one : ∀ j (hj : j ≤ C.k),
    ∀ b ∈ (hρ.chainOuterSeq hL 𝔟.M₁ 𝔟.M₁_le 𝔟.eMc_add_two_le).layerBonds j hj,
      bondDeviation (ℓ.chainCutData P ρ.treated V W₀ j) (hρ.chainOuterAverages 𝔟 hL V VΛ j) b < 1
  /-- (H2) `‖B_1(c)‖ ≤ C_d ε₁` on the bonds of the layers of the outer part. -/
  norm_outerField_le : ∀ j (hj : j ≤ C.k),
    ∀ b ∈ (hρ.chainOuterSeq hL 𝔟.M₁ 𝔟.M₁_le 𝔟.eMc_add_two_le).layerBonds j hj,
      ‖hρ.chainOuterField 𝔟 hL V W₀ VΛ j b‖ ≤ Kd.Cd * ε₁
  /-- (H3) the smallness `eq:critical-expansion-smallness`. -/
  isSmall : K.IsSmall C.L (C.L ^ 𝔟.eMc) 𝔟.M₁ α₀ α₁
  /-- (H3) `U_{1,2}` lies in the set `𝔘(α₀)` of the old sequence on `W⁺`. -/
  chainCutMember_mem : hρ.chainCutMember 𝔟 hL V W₀ ∈
    regularFields (hρ.chainOldSeq hL) ℓ.supportPlus 𝔟.hG α₀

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
  rw [chainOuterAverages, Data.averages_apply_of_le _ _ hj, hU j hj b hnew h₁ h₂,
    chainBoxData_of_notMem hj hΛ, h𝒳.chainCutData_of_notMem hj hΛ]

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
