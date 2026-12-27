module

public import CoreLean.WilsonLoop.Core.ChainAtPair
public import CoreLean.WilsonLoop.Core.ChainIdentities
public import CoreLean.WilsonLoop.Core.ChainNewBase
public import CoreLean.WilsonLoop.Core.ChainOuterBase
public import CoreLean.WilsonLoop.Core.MinimalSequenceCollar
public import CoreLean.WilsonLoop.Core.SiteNeighbourhood
public import CoreLean.WilsonLoop.Core.SupportComparisonCritical
public import CoreLean.WilsonLoop.Core.SupportFieldRestrict

/-!
# The members of the chain on a domain — `prop:chain-domains`

Let `Y'` be a domain of the scale `n`, and let `𝖬` be the member `U_1` of the chain, with the outer
part of the cut sequence, or the member `U_{n,Λ}`, with the new sequence.  The Core
(`Continuum Limit Drafts/BALABAN_CORE.tex`, `prop:chain-domains`) represents `𝖬` on `Y'` through its
data inside `Y'` and through the next member of the chain near the boundary of `Y'`: for the
sequence localised to `Y'`,
* (i) the restriction of `𝖬` is a minimal configuration for the data of its own averages, if these
  are regular;
* (ii) on the *inner* bonds, those of the same layer of the given sequence, the averages are the
  data `𝖵^c` and `𝖵^Λ` of the member;
* (iii) on the other bonds, the *outer* ones, they are the averages of the configurations
  `(e^{ia₀𝓗_𝒴(𝔟_1)}U_{n,Λ})^{w_1}` and `(e^{ia₀𝓗_n(𝔟_Λ)}U_n)^{w_2}` of the identities of the chain
  (`eq:member-on-boundary`), read within `(4M_c + 2)a_n` of the complement of `Y'`.

These are the data of a link of the chain at a pair (`DomainSeq.linkData`), at real fields.

## Main definitions

* `CoreLean.WilsonLoop.DomainSeq.supportMovedGauge`: the configuration `(e^{ia₀𝓗(𝔟)}U₀)^w`.
* `CoreLean.WilsonLoop.Label.AreSmallOld.chainCutField`,
  `CoreLean.WilsonLoop.Label.AreSmallOld.chainBoxField`: the members `U_{1,2}` and `U_{n,Λ}`,
  continued to the torus by their data.

## Main statements

* `CoreLean.WilsonLoop.DomainSeq.exists_end_mem_Ω_succ_of_notMem_layerBonds`: an outer bond of a
  localised sequence has an end where the localisation has cut a domain.
* `CoreLean.WilsonLoop.DomainSeq.mem_layerBonds_of_localisedSeq`: a bond of a layer of the localised
  sequence with both ends in `Ω_n(Y)` is inner.
* `CoreLean.WilsonLoop.DomainSeq.bondsWithin_siteNbhd_of_notMem_layerBonds`,
  `CoreLean.WilsonLoop.DomainSeq.bondCells_subset_siteNbhd_of_notMem_layerBonds`: both ends of an
  outer bond lie within `(4M_c + 1)a_n` of the complement of `Y`, and its blocks within
  `(4M_c + 2)a_n`.
* `CoreLean.WilsonLoop.Label.AreSmallOld.notMem_bondsMeeting_treatedBoxRegion_of_chainOuterSeq`: on
  `𝒴`, a bond of a layer of the outer part on which `𝖵^c` is not given anew has no end in `Λ_𝒳`.
* In the namespace `CoreLean.WilsonLoop.Label.RChoice.ChainHyp`, for `U_1` and `U_{n,Λ}`:
  `isMinimal_restrict_chainCutField`, `isMinimal_restrict_chainBoxField` (i);
  `averages_chainCutField_of_mem`, `averages_chainBoxField_of_mem` (ii);
  `exists_averages_chainCutField_of_notMem`, `exists_averages_chainBoxField_of_notMem` (iii).

## Implementation notes

* **`U_1`** is the restriction to `𝒴` of `U_{1,2}`, continued off `W⁺` (`chainOuterMember`), so that
  its restrictions and averages are those of `chainCutField` on `𝒴 ∩ W⁺`.  The Core derives (i) for
  `U_1` from its criticality on `𝒴` for the outer part.  Here `prop:comparison`(i) is applied to
  `U_{1,2}` on `W⁺` and the cut sequence directly, whose domains contain those of the outer part.
* **The support.**  The Core writes `Y' ∩ 𝒴` for the support of the localised outer part; the member
  is formed on `W⁺` only, so that it is `Y' ∩ (𝒴 ∩ W⁺)`, and `Y' ∩ (W⁺ ∪ 𝒵)` for the new sequence.
  For `Y' ⊆ W⁺` these are `Y' ∩ 𝒴` and `Y'`.  The sets `Y' ∈ 𝐃_n` enter through the hypotheses of
  `thm:minimiser` on this support, the uniqueness (`DomainSeq.MinimiserUniquenessHyp`) and the
  collar (`DomainSeq.HasCollar`).  They hold at the numbers of the theorem for a union `Y'` of cubes
  of `π_n` (`Core/ChainMinimiserSetting.lean`,
  `BoundaryParams.IsOfMinimiser.minimiserHyp_outerSeqOn` and `.minimiserHyp_newSeqOn`).
* **The constant** of the averages, in the Core "a constant for which `thm:background-field` holds",
  is any `ε` with `0 ≤ ε ≤ a^v_1`: the minimality needs no more.
* **The next member** enters (iii) through a continuation to the torus, a base of the background
  field by `thm:background-field` on the supports (`HasSupportBackgroundField`): for `U_1` the
  member `U_{n,Λ}`, continued by its data (`chainBoxField`), and for `U_{n,Λ}` every continuation
  `U` of `U_n`.  The background fields have the Dirichlet domains `𝒴 ∩ W` and `W ∪ 𝒵`, as in the
  identities of the chain (`ChainHyp.exists_chainOuterMember_eq_of_hasSupportBackgroundField`,
  `ChainHyp.exists_chainBoxMember_eq_of_hasSupportBackgroundField`), which hold on the bonds of `𝒴`
  and of `W⁺ ∪ 𝒵`.
* **Distances** are in units of `a₀`: `M_c a_n = L^{eMc} L^n`, and `siteNbhd Yᶜ d` is the set of the
  sites within the distance `d` of the complement of `Y`.

## References

* Core, `prop:chain-domains` and the paragraph before it, `eq:member-on-boundary`,
  `prop:comparison`(i), `prop:chain-identities`(i), (ii), `def:chain-members` and the remark after
  it, `thm:support`, `def:localised-sequence`, `def:minimal-sequence`.
-/

@[expose] public section

open Finset

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices RetainedVariational SupportField Blocks

/-! ### The outer bonds of a localised sequence -/

section Outer

variable {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} {D : DomainSeq S e he R} {eMc M₁ : ℕ}
  {Y : Finset (Site S.size)} {heMc : eMc ≤ S.mT} {heMc_le : eMc ≤ e} {hR : 27 ≤ R} {n : ℕ}
  {hn : n ≤ S.k} {j : ℕ} {hj : j ≤ S.k} {b : Fin 4 × Site (S.cellNum j)}

/-- **The depth of `Ω_m(X)` is at most `4 M_c a_m`**, for `M₁ ≤ M_c` and `L ≥ 11`: `(L - 1) t_m` is
at most `(L + 27) M_c a_m` (`sub_one_mul_minimalDepth_le`). -/
theorem minimalDepth_le_four_mul (hL : 11 ≤ S.L) (hM₁ : M₁ ≤ S.L ^ eMc) (m : ℕ) :
    minimalDepth S eMc M₁ m ≤ 4 * S.L ^ eMc * S.L ^ m := by
  have h := sub_one_mul_minimalDepth_le (S := S) (eMc := eMc) hM₁ m
  refine Nat.le_of_mul_le_mul_left (h.trans ?_) (show 0 < S.L - 1 by omega)
  obtain ⟨l, hl⟩ : ∃ l, S.L = l + 11 := ⟨S.L - 11, by omega⟩
  rw [pow_succ, pow_add, mul_assoc 4, hl, show l + 11 - 1 = l + 10 by omega]
  generalize (l + 11) ^ eMc * (l + 11) ^ m = p
  nlinarith [Nat.zero_le (l * p)]

namespace DomainSeq

/-- **A bond of a layer of the localised sequence with both ends in `Ω_n(Y)` is inner** (Core, the
paragraph before `prop:chain-domains`): it is a bond of the same layer of the given sequence, since
on `Ω_n(Y)` the two sequences agree; the given sequence is of the order `n`, `Ω_{n+1} = ∅`. -/
theorem mem_layerBonds_of_localisedSeq (hΩ : D.Ω (n + 1) = ∅)
    (hb : b ∈ (D.localisedSeq eMc M₁ Y heMc heMc_le hR n hn).layerBonds j hj)
    (h : b ∈ S.bondsWithin j hj (minimalDomain S eMc M₁ Y n)) : b ∈ D.layerBonds j hj := by
  have hjn := le_of_mem_layerBonds (localisedSeq_Ω_of_lt n.lt_succ_self) hb
  refine (mem_layerBonds_congr fun i x hi hx ↦ ?_).1 hb
  have hxn : x ∈ minimalDomain S eMc M₁ Y n := by
    rcases hx with rfl | rfl
    exacts [(Scales.mem_bondsWithin.1 h).1, (Scales.mem_bondsWithin.1 h).2]
  rcases Nat.lt_or_ge n i with hin | hin
  · obtain rfl : i = n + 1 := by omega
    rw [localisedSeq_Ω_of_lt hin, hΩ]
  · rw [localisedSeq_Ω_of_le hin, mem_inter, and_iff_left (minimalDomain_anti hin hxn)]

/-- **An outer bond of a localised sequence has an end in `Ω_{j+1}` which is not in `Ω_{j+1}(Y)`**
(Core, the paragraph before `prop:chain-domains`), for a bond of the layer `j` of the sequence
localised to `Y` and a sequence of the order `n`; so `j < n`. -/
theorem exists_end_mem_Ω_succ_of_notMem_layerBonds (hΩ : D.Ω (n + 1) = ∅)
    (hb : b ∈ (D.localisedSeq eMc M₁ Y heMc heMc_le hR n hn).layerBonds j hj)
    (hbD : b ∉ D.layerBonds j hj) :
    j < n ∧ ∃ y, (y = b.2 ∨ y = b.2 + unit _ b.1) ∧ (S.cells j hj).centre y ∈ D.Ω (j + 1) ∧
      (S.cells j hj).centre y ∉ minimalDomain S eMc M₁ Y (j + 1) := by
  rw [mem_layerBonds] at hb hbD
  obtain ⟨y, hy, hyΩ⟩ : ∃ y, (y = b.2 ∨ y = b.2 + unit _ b.1) ∧
      (S.cells j hj).centre y ∈ D.Ω (j + 1) := by
    by_contra! h
    exact hbD ⟨hb.1.imp (localisedSeq_Ω_subset j ·) (localisedSeq_Ω_subset j ·),
      h _ (Or.inl rfl), h _ (Or.inr rfl)⟩
  have hjn : j < n := le_of_mem_Ω hΩ hyΩ
  refine ⟨hjn, y, hy, hyΩ, fun h ↦ ?_⟩
  have hy' := mem_inter.2 ⟨hyΩ, h⟩
  rw [← localisedSeq_Ω_of_le (heMc := heMc) (heMc_le := heMc_le) (hR := hR) (hp := hn) hjn] at hy'
  rcases hy with rfl | rfl
  exacts [hb.2.1 hy', hb.2.2 hy']

/-- **An end of an outer bond is close to the complement of `Y`** (Core, the paragraph before
`prop:chain-domains`): an end is not in `Ω_n(Y)`, hence within `4M_c a_n` of the complement. -/
theorem exists_end_mem_siteNbhd_of_notMem_layerBonds (hL : 11 ≤ S.L) (hM₁ : M₁ ≤ S.L ^ eMc)
    (hΩ : D.Ω (n + 1) = ∅)
    (hb : b ∈ (D.localisedSeq eMc M₁ Y heMc heMc_le hR n hn).layerBonds j hj)
    (hbD : b ∉ D.layerBonds j hj) :
    ∃ y, (y = b.2 ∨ y = b.2 + unit _ b.1) ∧
      (S.cells j hj).centre y ∉ minimalDomain S eMc M₁ Y n ∧
      (S.cells j hj).centre y ∈ siteNbhd Yᶜ (4 * S.L ^ eMc * S.L ^ n) := by
  obtain ⟨y, hy, hyn⟩ : ∃ y, (y = b.2 ∨ y = b.2 + unit _ b.1) ∧
      (S.cells j hj).centre y ∉ minimalDomain S eMc M₁ Y n := by
    by_contra! h
    exact hbD (mem_layerBonds_of_localisedSeq hΩ hb
      (Scales.mem_bondsWithin.2 ⟨h _ (Or.inl rfl), h _ (Or.inr rfl)⟩))
  obtain ⟨z, hz, hzy⟩ := exists_dinf_le_of_not_distGE fun h ↦
    hyn (mem_minimalDomain_of_distGE (by omega) h)
  rw [dinf_comm] at hzy
  exact ⟨y, hy, hyn, mem_siteNbhd.2 ⟨z, hz, hzy.trans (minimalDepth_le_four_mul hL hM₁ n)⟩⟩

/-- **Both ends of an outer bond lie within `(4M_c + 1)a_n` of the complement of `Y`** (Core, the
paragraph before `prop:chain-domains`). -/
theorem bondsWithin_siteNbhd_of_notMem_layerBonds (hL : 11 ≤ S.L) (hM₁ : M₁ ≤ S.L ^ eMc)
    (hΩ : D.Ω (n + 1) = ∅)
    (hb : b ∈ (D.localisedSeq eMc M₁ Y heMc heMc_le hR n hn).layerBonds j hj)
    (hbD : b ∉ D.layerBonds j hj) :
    b ∈ S.bondsWithin j hj (siteNbhd Yᶜ ((4 * S.L ^ eMc + 1) * S.L ^ n)) := by
  obtain ⟨y, hy, -, hyY⟩ := exists_end_mem_siteNbhd_of_notMem_layerBonds hL hM₁ hΩ hb hbD
  have hjn := le_of_mem_layerBonds (localisedSeq_Ω_of_lt n.lt_succ_self) hb
  have hd := (S.cells j hj).dinf_centre_add_unit_le b.2 b.1
  have hside : (S.cells j hj).side ≤ S.L ^ n := Nat.pow_le_pow_right S.L_pos hjn
  obtain ⟨z, hz, hyz⟩ := mem_siteNbhd.1 hyY
  have key : ∀ x, dinf x ((S.cells j hj).centre y) ≤ S.L ^ n →
      x ∈ siteNbhd Yᶜ ((4 * S.L ^ eMc + 1) * S.L ^ n) := fun x hx ↦
    mem_siteNbhd.2 ⟨z, hz, (dinf_triangle _ _ _).trans ((add_le_add hx hyz).trans_eq (by ring))⟩
  refine Scales.mem_bondsWithin.2 ⟨key _ ?_, key _ ?_⟩ <;> rcases hy with rfl | rfl
  · exact (dinf_self _).trans_le (Nat.zero_le _)
  · exact hd.trans hside
  · rw [dinf_comm]
    exact hd.trans hside
  · exact (dinf_self _).trans_le (Nat.zero_le _)

/-- **The blocks of an outer bond lie within `(4M_c + 2)a_n` of the complement of `Y`** (Core,
`prop:chain-domains`(iii)): the average on the bond reads the configuration there. -/
theorem bondCells_subset_siteNbhd_of_notMem_layerBonds (hL : 11 ≤ S.L) (hM₁ : M₁ ≤ S.L ^ eMc)
    (hΩ : D.Ω (n + 1) = ∅)
    (hb : b ∈ (D.localisedSeq eMc M₁ Y heMc heMc_le hR n hn).layerBonds j hj)
    (hbD : b ∉ D.layerBonds j hj) :
    S.bondCells hj b ⊆ siteNbhd Yᶜ ((4 * S.L ^ eMc + 2) * S.L ^ n) := fun x hx ↦ by
  obtain ⟨y, hy, -, hyY⟩ := exists_end_mem_siteNbhd_of_notMem_layerBonds hL hM₁ hΩ hb hbD
  have hjn := le_of_mem_layerBonds (localisedSeq_Ω_of_lt n.lt_succ_self) hb
  have hside : S.L ^ j ≤ S.L ^ n := Nat.pow_le_pow_right S.L_pos hjn
  obtain ⟨z, hz, hyz⟩ := mem_siteNbhd.1 hyY
  have hd := S.dinf_centre_le_of_mem_bondCells hx hy
  refine mem_siteNbhd.2 ⟨z, hz, (dinf_triangle _ _ _).trans ((add_le_add hd hyz).trans ?_)⟩
  rw [add_mul]
  omega

/-- **The averages on the outer bonds are determined near the boundary** (Core,
`prop:chain-domains`(iii)): if a gauge field `F` agrees with `U` on the bonds of `W'` which lie
within `(4M_c + 2)a_n` of the complement of `Y`, then the average of `U` on an outer bond with both
ends in `W'` is that of `F`. -/
theorem averages_eq_of_notMem_layerBonds {N : ℕ} {G : GaugeGroup N} [CompactSpace G.carrier]
    {r : ℝ} (hr : G.IsLogRadius r) (hL : 11 ≤ S.L) (hM₁ : M₁ ≤ S.L ^ eMc) (hΩ : D.Ω (n + 1) = ∅)
    {W' : Finset (Site S.size)}
    (hW' : (D.localisedSeq eMc M₁ Y heMc heMc_le hR n hn).ContainsLayerBlocks W')
    (hb : b ∈ (D.localisedSeq eMc M₁ Y heMc heMc_le hR n hn).layerBonds j hj)
    (hbW : b ∈ S.bondsWithin j hj W') (hbD : b ∉ D.layerBonds j hj) {U F : GField G S.size}
    (h : EqOnBondsIn (W' ∩ siteNbhd Yᶜ ((4 * S.L ^ eMc + 2) * S.L ^ n)) U F) :
    Data.averages hr U j b.1 b.2 = fieldAverage S hr j hj F b.1 b.2 := by
  have hbW := Scales.mem_bondsWithin.1 hbW
  have hsub := subset_inter (hW' j hj b hb hbW.1 hbW.2)
    (bondCells_subset_siteNbhd_of_notMem_layerBonds hL hM₁ hΩ hb hbD)
  rw [Data.averages_apply_of_le _ _ hj]
  exact fieldAverage_apply_congr_of_bondCells S hr hj b fun μ x hx hx' ↦
    h (μ, x) (mem_bondsIn.2 ⟨hsub hx, hsub hx'⟩)

end DomainSeq

end Outer

/-! ### The configuration of the identities of the chain -/

/-- **The configuration `(e^{ia₀𝓗(𝔟)}U₀)^w`** of `eq:member-on-boundary` (Core,
`prop:chain-domains`(iii), `prop:chain-identities`), on the lattice of the scales: the gauge
transform by `w` of the moved configuration `DomainSeq.supportMovedConfig` for the data `V` and `V₀`
at the field `U₀`. -/
def DomainSeq.supportMovedGauge {N : ℕ} [NeZero N] {G : GaugeGroup N} {S : Scales}
    {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R] (D : DomainSeq S e he R) (hG : G.LieInput)
    (W : Finset (Site S.size)) (V V₀ : Data G S) (U₀ : GField G S.size) (r B₆ : ℝ)
    (w : Site (SequenceAverages.N0 D.toSeqDom) → (Matrix (Fin N) (Fin N) ℂ)ˣ) : Config N S.size :=
  ((D.supportMovedConfig hG W V V₀ U₀ r B₆).gauge w).cast D.size_eq_N0.symm

/-! ### The members on a domain -/

namespace Label

variable {N : ℕ} {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : OperationParams}
  {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} {G : GaugeGroup N} [CompactSpace G.carrier]

namespace AreSmallOld

variable (h𝒳 : ℓ.AreSmallOld P 𝒳) (𝔟 : BoundaryParams C G) (hL : 28 ≤ C.L)

/-- **The member `U_{1,2}`, continued off `W⁺` by its datum**; its restriction to `𝒴` is the member
`U_1` (`chainOuterMember`; Core, `def:chain-members`(i)). -/
def chainCutField (V W₀ : Data G C.toScales) : GField G C.size :=
  (h𝒳.chainCutMember 𝔟 hL V W₀).extend (ℓ.chainCutData P 𝒳 V W₀).background

/-- **The member `U_{n,Λ}`, continued off `W⁺ ∪ 𝒵` by its datum** (Core,
`def:chain-members`(ii)). -/
def chainBoxField (V : Data G C.toScales) (VΛ : GField G (C.cellNum n)) : GField G C.size :=
  (h𝒳.chainBoxMember 𝔟 hL V VΛ).extend (ℓ.chainBoxData P 𝒳 V VΛ).background

variable {h𝒳 𝔟 hL} {V W₀ : Data G C.toScales} {VΛ : GField G (C.cellNum n)}

/-- The restriction of the continued `U_{1,2}` to `W⁺` is the member. -/
theorem restrict_chainCutField :
    restrict ℓ.supportPlus (h𝒳.chainCutField 𝔟 hL V W₀) = h𝒳.chainCutMember 𝔟 hL V W₀ :=
  restrict_extend _ _

/-- The restriction of the continued `U_{n,Λ}` to `W⁺ ∪ 𝒵` is the member. -/
theorem restrict_chainBoxField :
    restrict (ℓ.chainNewSupport 𝒳) (h𝒳.chainBoxField 𝔟 hL V VΛ) =
      h𝒳.chainBoxMember 𝔟 hL V VΛ :=
  restrict_extend _ _

/-- The outer part of the cut sequence is of the order `n` (Core, `def:chain-sequences`(iii)). -/
theorem chainOuterSeq_Ω_succ {eMc M₁ : ℕ} (hM₁ : M₁ ≤ C.L ^ eMc) (heMc : eMc + 2 ≤ C.eM) :
    (h𝒳.chainOuterSeq hL M₁ hM₁ heMc).Ω (n + 1) = ∅ := by
  rw [h𝒳.chainOuterSeq_Ω hL hM₁ heMc n.succ_pos,
    chainCutΩ_of_gt ((P.oldOrder_le n).trans_lt n.lt_succ_self), chainOldΩ_of_gt n.lt_succ_self,
    empty_inter]

/-- The new sequence is of the order `n` (Core, `def:chain-sequences`(i)). -/
theorem chainNewSeq_Ω_succ : (h𝒳.chainNewSeq hL).Ω (n + 1) = ∅ := by
  rw [chainNewSeq_Ω, chainNewΩ, ite_eq_right (by omega)]

/-- **A bond of a layer of the outer part with both ends in `𝒴` is a bond of the same layer of the
cut sequence** (Core, `def:chain-sequences`(iii)): on `𝒴` the two sequences agree. -/
theorem mem_layerBonds_chainCutSeq_of_chainOuterSeq {eMc M₁ : ℕ} (hM₁ : M₁ ≤ C.L ^ eMc)
    (heMc : eMc + 2 ≤ C.eM) {j : ℕ} {hj : j ≤ C.k} {b : Fin 4 × Site (C.cellNum j)}
    (hb : b ∈ (h𝒳.chainOuterSeq hL M₁ hM₁ heMc).layerBonds j hj)
    (hY : b ∈ C.bondsWithin j hj (ℓ.chainOuterRegion P 𝒳)) :
    b ∈ (h𝒳.chainCutSeq hL M₁ hM₁ heMc).layerBonds j hj := by
  refine (DomainSeq.mem_layerBonds_congr fun i x _ hx ↦
    h𝒳.mem_chainOuterSeq_Ω_iff_mem_chainCutSeq_Ω hL hM₁ heMc ?_ i).1 hb
  rcases hx with rfl | rfl
  exacts [(Scales.mem_bondsWithin.1 hY).1, (Scales.mem_bondsWithin.1 hY).2]

/-- **On `𝒴` the bonds of the layers on which `𝖵^c` is not given anew have no end in `Λ_𝒳`**
(Core, `def:chain-pair`(i)): let a bond of a layer of the outer part have both ends in `𝒴`, and let
it be neither a bond of the boxes nor one on which `𝖵^c` is trivial.  If it had an end in `Λ_𝒳`, its
layer would be below `n`; as it has no end in `𝒲₁`, it has none in `𝒵''`; so this end lies in
`Ω''_n`, but the bond is one of a layer below `n` of the old sequence.  So the two descriptions of
the bonds on which `𝖵^c` is `V''`, or the average of the pair, agree. -/
theorem notMem_bondsMeeting_treatedBoxRegion_of_chainOuterSeq {eMc M₁ : ℕ}
    (hM₁ : M₁ ≤ C.L ^ eMc) (heMc : eMc + 2 ≤ C.eM) {i : ℕ} {hi : i ≤ C.k}
    {b : Fin 4 × Site (C.cellNum i)}
    (hb : b ∈ (h𝒳.chainOuterSeq hL M₁ hM₁ heMc).layerBonds i hi)
    (hY : b ∈ C.bondsWithin i hi (ℓ.chainOuterRegion P 𝒳)) (h₁ : b ∉ ℓ.chainBoxBonds P 𝒳 i hi)
    (h₂ : b ∉ ℓ.chainCutTrivialBonds P 𝒳 i hi) :
    b ∉ C.bondsMeeting i hi (ℓ.treatedBoxRegion P 𝒳) := by
  intro hΛ
  have hold := h𝒳.mem_layerBonds_chainOldSeq_of_chainCutSeq hL hM₁ heMc hi
    (h𝒳.mem_layerBonds_chainCutSeq_of_chainOuterSeq hM₁ heMc hb hY) h₂
  have hin : i < n := lt_of_le_of_ne
    (DomainSeq.le_of_mem_layerBonds (D := h𝒳.chainOldSeq hL)
      (chainOldΩ_of_gt n.lt_succ_self) hold)
    fun h ↦ h₁ (mem_chainBoxBonds.2 ⟨h, hΛ⟩)
  have h1 : b ∉ C.bondsMeeting i hi (ℓ.chainNbhd P 𝒳 1) := by
    have hY' := Scales.mem_bondsWithin.1 hY
    rw [Scales.mem_bondsMeeting]
    rintro (h | h)
    exacts [mem_compl.1 hY'.1 (chainNbhd_mono one_le_two h),
      mem_compl.1 hY'.2 (chainNbhd_mono one_le_two h)]
  have h2 : b ∉ C.bondsMeeting i hi (ℓ.chainReducedRegion P 𝒳) := fun h ↦
    h₂ (mem_chainCutTrivialBonds.2 ⟨hin, h, h1⟩)
  rw [Scales.mem_bondsMeeting, not_or] at h2
  have key : ∀ x ∈ ℓ.treatedBoxRegion P 𝒳, x ∉ ℓ.chainReducedRegion P 𝒳 →
      x ∈ ℓ.chainOldΩ P 𝒳 (i + 1) := fun x hx hx' ↦
    antitone_nat_of_succ_le h𝒳.chainOldΩ_succ_subset hin
      (h𝒳.treatedRegion_sdiff_chainReducedRegion_subset_chainOldΩ
        (mem_sdiff.2 ⟨h𝒳.treatedBoxRegion_subset_treatedRegion hx, hx'⟩))
  have hold' := (DomainSeq.mem_layerBonds _).1 hold
  rcases Scales.mem_bondsMeeting.1 hΛ with h | h
  · exact hold'.2.1 (key _ h h2.1)
  · exact hold'.2.2 (key _ h h2.2)
end AreSmallOld

namespace RChoice.ChainHyp

open AreSmallOld

variable [NeZero N] {𝔟 : BoundaryParams C G} {hL : 28 ≤ C.L} {ρ : ℓ.RChoice}
  {hρ : ρ.TreatsSmallOld P} {Kd : BackgroundFieldNumbers} {K : CriticalExpansionNumbers}
  {ε₁ α₀ α₁ : ℝ} {V W₀ : Data G C.toScales} {VΛ Vn : GField G (C.cellNum n)} {B₃ ε : ℝ}
  {Y' : Finset (Site C.size)}

variable {K' : MinimiserConstants G 𝔟.r C.L} (H : ρ.ChainHyp 𝔟 hL hρ K' Kd K ε₁ α₀ α₁ V W₀ VΛ Vn)
include H

/-- **`U_1` on a domain is minimal for its own averages** (Core, `prop:chain-domains`(i)): if the
averages of `U_1` are regular data of the outer part of the cut sequence localised to `Y'`, on its
support `Y' ∩ 𝒴 ∩ W⁺`, with a constant `ε ≤ a^v_1`, then the restriction of `U_1` to this support
is a minimal configuration of the localised sequence for the data of its own averages.  It is
`prop:comparison`(i) with the cut sequence on `W⁺`, for which `U_{1,2}` is minimal, and whose
domains contain those of the localised sequence. -/
theorem isMinimal_restrict_chainCutField
    (HU : (hρ.chainCutSeq hL 𝔟.M₁ 𝔟.M₁_le 𝔟.eMc_add_two_le).MinimiserUniquenessHyp 𝔟.hr
      ℓ.supportPlus 𝔟.hG 𝔟.a₀v 𝔟.a₁v B₃)
    (HY : (hρ.outerSeqOn 𝔟 hL Y').MinimiserUniquenessHyp 𝔟.hr
      (Y' ∩ (ℓ.chainOuterRegion P ρ.treated ∩ ℓ.supportPlus)) 𝔟.hG 𝔟.a₀v 𝔟.a₁v B₃)
    (hcolY : (hρ.outerSeqOn 𝔟 hL Y').HasCollar
      (Y' ∩ (ℓ.chainOuterRegion P ρ.treated ∩ ℓ.supportPlus)))
    (hε₀ : 0 ≤ ε) (hε : ε ≤ 𝔟.a₁v)
    (hreg : IsRegularData 𝔟.hr (hρ.outerSeqOn 𝔟 hL Y')
      (Y' ∩ (ℓ.chainOuterRegion P ρ.treated ∩ ℓ.supportPlus))
      (Data.averages 𝔟.hr (hρ.chainCutField 𝔟 hL V W₀)) ε) :
    IsMinimal 𝔟.hr (hρ.outerSeqOn 𝔟 hL Y')
      (Y' ∩ (ℓ.chainOuterRegion P ρ.treated ∩ ℓ.supportPlus)) 𝔟.hG 𝔟.a₀v
      (Data.averages 𝔟.hr (hρ.chainCutField 𝔟 hL V W₀))
      (restrict _ (hρ.chainCutField 𝔟 hL V W₀)) := by
  exact HU.minimalOrbit.isMinimal_restrict_extend_of_Ω_subset HY.minimalOrbit.criticalOrbit
    (fun i ↦ (DomainSeq.localisedSeq_Ω_subset i).trans
      (chainOuterSeq_Ω_subset_chainCutSeq_Ω hρ hL 𝔟.M₁_le 𝔟.eMc_add_two_le i))
    HU.two_mul_L_le HY.two_mul_L_le H.hasCollar_chainCutSupportPlus hcolY
    (inter_subset_right.trans inter_subset_right) HY.containsLayerBlocks
    (hε₀.trans (le_max_left _ _)) (max_le hε H.ε₁_le_a₁v)
    (H.isRegularData_cut.mono (le_max_right _ _)) (hreg.mono (le_max_left _ _))
    (H.isMinimal_chainCutMember HU) (restrict_mem_fieldsWithData_averages _ _ _ _)

/-- **`U_{n,Λ}` on a domain is minimal for its own averages** (Core, `prop:chain-domains`(i)): as
`isMinimal_restrict_chainCutField`, for the new sequence localised to `Y'`, on its support
`Y' ∩ (W⁺ ∪ 𝒵)`; the averages are the data `𝖵^Λ_𝒴` of (H1) (`chainOuterAverages`). -/
theorem isMinimal_restrict_chainBoxField
    (HU : (hρ.chainNewSeq hL).MinimiserUniquenessHyp 𝔟.hr (ℓ.chainNewSupport ρ.treated) 𝔟.hG
      𝔟.a₀v 𝔟.a₁v B₃)
    (HY : (hρ.newSeqOn 𝔟 hL Y').MinimiserUniquenessHyp 𝔟.hr (Y' ∩ ℓ.chainNewSupport ρ.treated)
      𝔟.hG 𝔟.a₀v 𝔟.a₁v B₃)
    (hcolY : (hρ.newSeqOn 𝔟 hL Y').HasCollar (Y' ∩ ℓ.chainNewSupport ρ.treated))
    (hε₀ : 0 ≤ ε) (hε : ε ≤ 𝔟.a₁v)
    (hreg : IsRegularData 𝔟.hr (hρ.newSeqOn 𝔟 hL Y') (Y' ∩ ℓ.chainNewSupport ρ.treated)
      (Data.averages 𝔟.hr (hρ.chainBoxField 𝔟 hL V VΛ)) ε) :
    IsMinimal 𝔟.hr (hρ.newSeqOn 𝔟 hL Y') (Y' ∩ ℓ.chainNewSupport ρ.treated) 𝔟.hG 𝔟.a₀v
      (Data.averages 𝔟.hr (hρ.chainBoxField 𝔟 hL V VΛ))
      (restrict _ (hρ.chainBoxField 𝔟 hL V VΛ)) := by
  exact HU.minimalOrbit.isMinimal_restrict_extend_of_Ω_subset HY.minimalOrbit.criticalOrbit
    (fun i ↦ DomainSeq.localisedSeq_Ω_subset i) HU.two_mul_L_le HY.two_mul_L_le
    H.hasCollar_chainNewSupport hcolY inter_subset_right HY.containsLayerBlocks
    (hε₀.trans (le_max_left _ _)) (max_le hε H.ε₁_le_a₁v)
    (H.isRegularData_box.mono (le_max_right _ _)) (hreg.mono (le_max_left _ _))
    (H.isMinimal_chainBoxMember HU) (restrict_mem_fieldsWithData_averages _ _ _ _)

/-- **The averages of `U_{1,2}` on the layers of the cut sequence are its data `𝖵^c`** (Core,
`def:chain-members`(i)): on every bond of a layer with both ends in `W⁺`. -/
theorem averages_chainCutField_of_mem_chainCutSeq
    (HU : (hρ.chainCutSeq hL 𝔟.M₁ 𝔟.M₁_le 𝔟.eMc_add_two_le).MinimiserUniquenessHyp 𝔟.hr
      ℓ.supportPlus 𝔟.hG 𝔟.a₀v 𝔟.a₁v B₃)
    {j : ℕ} (hj : j ≤ C.k) {b : Fin 4 × Site (C.cellNum j)}
    (hb : b ∈ (hρ.chainCutSeq hL 𝔟.M₁ 𝔟.M₁_le 𝔟.eMc_add_two_le).layerBonds j hj)
    (hbW : b ∈ C.bondsWithin j hj ℓ.supportPlus) :
    Data.averages 𝔟.hr (hρ.chainCutField 𝔟 hL V W₀) j b.1 b.2 =
      ℓ.chainCutData P ρ.treated V W₀ j b.1 b.2 := by
  have hbW := Scales.mem_bondsWithin.1 hbW
  rw [Data.averages_apply_of_le _ _ hj]
  exact (H.isMinimal_chainCutMember HU).1.2 j hj b hb hbW.1 hbW.2

/-- **On the inner bonds the averages of `U_1` are the data `𝖵^c`** (Core,
`prop:chain-domains`(ii)): on every bond of a layer of the outer part of the cut sequence with both
ends in `𝒴 ∩ W⁺`, in particular on the inner bonds of its localisations. -/
theorem averages_chainCutField_of_mem
    (HU : (hρ.chainCutSeq hL 𝔟.M₁ 𝔟.M₁_le 𝔟.eMc_add_two_le).MinimiserUniquenessHyp 𝔟.hr
      ℓ.supportPlus 𝔟.hG 𝔟.a₀v 𝔟.a₁v B₃)
    {j : ℕ} (hj : j ≤ C.k) {b : Fin 4 × Site (C.cellNum j)}
    (hb : b ∈ (hρ.chainOuterSeq hL 𝔟.M₁ 𝔟.M₁_le 𝔟.eMc_add_two_le).layerBonds j hj)
    (hbW : b ∈ C.bondsWithin j hj (ℓ.chainOuterRegion P ρ.treated ∩ ℓ.supportPlus)) :
    Data.averages 𝔟.hr (hρ.chainCutField 𝔟 hL V W₀) j b.1 b.2 =
      ℓ.chainCutData P ρ.treated V W₀ j b.1 b.2 := by
  simp only [Scales.mem_bondsWithin, mem_inter] at hbW
  exact H.averages_chainCutField_of_mem_chainCutSeq HU hj
    (mem_layerBonds_chainCutSeq_of_chainOuterSeq _ _ hb
      (Scales.mem_bondsWithin.2 ⟨hbW.1.1, hbW.2.1⟩))
    (Scales.mem_bondsWithin.2 ⟨hbW.1.2, hbW.2.2⟩)

/-- **On the inner bonds the averages of `U_{n,Λ}` are the data `𝖵^Λ`** (Core,
`prop:chain-domains`(ii)): on every bond of a layer of the new sequence with both ends in
`W⁺ ∪ 𝒵`, in particular on the inner bonds of its localisations. -/
theorem averages_chainBoxField_of_mem
    (HU : (hρ.chainNewSeq hL).MinimiserUniquenessHyp 𝔟.hr (ℓ.chainNewSupport ρ.treated) 𝔟.hG
      𝔟.a₀v 𝔟.a₁v B₃)
    {j : ℕ} (hj : j ≤ C.k) {b : Fin 4 × Site (C.cellNum j)}
    (hb : b ∈ (hρ.chainNewSeq hL).layerBonds j hj)
    (hbW : b ∈ C.bondsWithin j hj (ℓ.chainNewSupport ρ.treated)) :
    Data.averages 𝔟.hr (hρ.chainBoxField 𝔟 hL V VΛ) j b.1 b.2 =
      ℓ.chainBoxData P ρ.treated V VΛ j b.1 b.2 := by
  have hbW := Scales.mem_bondsWithin.1 hbW
  rw [Data.averages_apply_of_le _ _ hj]
  exact (H.isMinimal_chainBoxMember HU).1.2 j hj b hb hbW.1 hbW.2

/-- **On the outer bonds the averages of `U_1` are those of `(e^{ia₀𝓗_𝒴(𝔟_1)}U_{n,Λ})^{w_1}`**
(Core, `prop:chain-domains`(iii), `eq:member-on-boundary`): there is a gauge transformation `w_1`
with values in `G`, that of `prop:chain-identities`(i), such that `U_1` is this configuration on the
bonds of `𝒴`, and for every domain `Y'` the average of `U_1` on an outer bond is determined by the
configuration on the bonds within `(4M_c + 2)a_n` of the complement of `Y'`: it is the average of
every gauge field `F` with the values of the configuration there.  `U_{n,Λ}` is continued by its
data (`chainBoxField`), and the background field, with the Dirichlet domain `𝒴 ∩ W`, exists by
`thm:background-field` on the supports (`HasSupportBackgroundField`). -/
theorem exists_averages_chainCutField_of_notMem {PN : PropagatorNumbers C.L K'.R₂}
    (hS : HasSupportBackgroundField K' 𝔟.hr 𝔟.hG PN Kd)
    (HUc : (hρ.chainCutSeq hL 𝔟.M₁ 𝔟.M₁_le 𝔟.eMc_add_two_le).MinimiserUniquenessHyp 𝔟.hr
      ℓ.supportPlus 𝔟.hG 𝔟.a₀v 𝔟.a₁v B₃)
    (HUn : (hρ.chainNewSeq hL).MinimiserUniquenessHyp 𝔟.hr (ℓ.chainNewSupport ρ.treated) 𝔟.hG
      𝔟.a₀v 𝔟.a₁v B₃)
    (HU : (hρ.chainOuterSeq hL 𝔟.M₁ 𝔟.M₁_le 𝔟.eMc_add_two_le).MinimiserUniquenessHyp 𝔟.hr
      (ℓ.chainOuterRegion P ρ.treated ∩ ℓ.support) 𝔟.hG 𝔟.a₀v 𝔟.a₁v B₃) :
    ∃ w, (∀ x, w x ∈ G.carrier) ∧
      EqOnBondsIn (ℓ.chainOuterRegion P ρ.treated) (hρ.chainCutField 𝔟 hL V W₀).toConfig
        ((hρ.chainOuterSeq hL 𝔟.M₁ 𝔟.M₁_le 𝔟.eMc_add_two_le).supportMovedGauge 𝔟.hG
          (ℓ.chainOuterRegion P ρ.treated ∩ ℓ.support) (ℓ.chainCutData P ρ.treated V W₀)
          (hρ.chainOuterAverages 𝔟 hL V VΛ) (hρ.chainBoxField 𝔟 hL V VΛ) (Kd.Cd * ε₁) Kd.B₆ w) ∧
      ∀ Y' : Finset (Site C.size),
        (hρ.outerSeqOn 𝔟 hL Y').ContainsLayerBlocks
          (Y' ∩ (ℓ.chainOuterRegion P ρ.treated ∩ ℓ.supportPlus)) →
        ∀ j (hj : j ≤ C.k), ∀ b ∈ (hρ.outerSeqOn 𝔟 hL Y').layerBonds j hj,
          b ∈ C.bondsWithin j hj (Y' ∩ (ℓ.chainOuterRegion P ρ.treated ∩ ℓ.supportPlus)) →
          b ∉ (hρ.chainOuterSeq hL 𝔟.M₁ 𝔟.M₁_le 𝔟.eMc_add_two_le).layerBonds j hj →
          ∀ F : GField G C.size,
            EqOnBondsIn (Y' ∩ (ℓ.chainOuterRegion P ρ.treated ∩ ℓ.supportPlus) ∩
                siteNbhd Y'ᶜ ((4 * C.L ^ 𝔟.eMc + 2) * C.L ^ n)) F.toConfig
              ((hρ.chainOuterSeq hL 𝔟.M₁ 𝔟.M₁_le 𝔟.eMc_add_two_le).supportMovedGauge 𝔟.hG
                (ℓ.chainOuterRegion P ρ.treated ∩ ℓ.support) (ℓ.chainCutData P ρ.treated V W₀)
                (hρ.chainOuterAverages 𝔟 hL V VΛ) (hρ.chainBoxField 𝔟 hL V VΛ) (Kd.Cd * ε₁) Kd.B₆
                w) →
            Data.averages 𝔟.hr (hρ.chainCutField 𝔟 hL V W₀) j b.1 b.2 =
              fieldAverage C.toScales 𝔟.hr j hj F b.1 b.2 := by
  obtain ⟨w, hw, -, h⟩ := H.exists_chainOuterMember_eq_of_hasSupportBackgroundField hS HUc HUn HU
  have h' := (eqOnBondsIn_toConfig_extend_restrict _ _ 1).symm.trans
    (eqOnBondsIn_of_toSupported_eq h 1)
  exact ⟨w, hw, h', fun Y' hY' j hj b hb hbW hbD F hF ↦
    DomainSeq.averages_eq_of_notMem_layerBonds 𝔟.hr (by omega) 𝔟.M₁_le (chainOuterSeq_Ω_succ _ _)
      hY' hb hbW hbD (eqOnBondsIn_toConfig_iff.1
        ((h'.mono (inter_subset_left.trans (inter_subset_right.trans inter_subset_left))).trans
          hF.symm))⟩

/-- **On the outer bonds the averages of `U_{n,Λ}` are those of `(e^{ia₀𝓗_n(𝔟_Λ)}U_n)^{w_2}`**
(Core, `prop:chain-domains`(iii), `eq:member-on-boundary`), with the gauge transformation `w_2` of
`prop:chain-identities`(ii): as `exists_averages_chainCutField_of_notMem`, for the new sequence on
`W⁺ ∪ 𝒵` and every continuation `U` of `U_n`; the background field has the Dirichlet domain
`W ∪ 𝒵`. -/
theorem exists_averages_chainBoxField_of_notMem {PN : PropagatorNumbers C.L K'.R₂}
    (hS : HasSupportBackgroundField K' 𝔟.hr 𝔟.hG PN Kd)
    (HU : (hρ.chainNewSeq hL).MinimiserUniquenessHyp 𝔟.hr
      (ℓ.support ∪ ℓ.treatedRegion ρ.treated) 𝔟.hG 𝔟.a₀v 𝔟.a₁v B₃)
    (HUn : (hρ.chainNewSeq hL).MinimiserUniquenessHyp 𝔟.hr (ℓ.chainNewSupport ρ.treated) 𝔟.hG
      𝔟.a₀v 𝔟.a₁v B₃)
    {U : GField G C.size}
    (hU : restrict (ℓ.chainNewSupport ρ.treated) U = ρ.chainNewMember 𝔟 hL hρ V Vn) :
    ∃ w, (∀ x, w x ∈ G.carrier) ∧
      EqOnBondsIn (ℓ.chainNewSupport ρ.treated) (hρ.chainBoxField 𝔟 hL V VΛ).toConfig
        ((hρ.chainNewSeq hL).supportMovedGauge 𝔟.hG (ℓ.support ∪ ℓ.treatedRegion ρ.treated)
          (ℓ.chainBoxData P ρ.treated V VΛ) (ρ.newData V Vn) U (Kd.Cd * ε₁) Kd.B₆ w) ∧
      ∀ Y' : Finset (Site C.size),
        (hρ.newSeqOn 𝔟 hL Y').ContainsLayerBlocks (Y' ∩ ℓ.chainNewSupport ρ.treated) →
        ∀ j (hj : j ≤ C.k), ∀ b ∈ (hρ.newSeqOn 𝔟 hL Y').layerBonds j hj,
          b ∈ C.bondsWithin j hj (Y' ∩ ℓ.chainNewSupport ρ.treated) →
          b ∉ (hρ.chainNewSeq hL).layerBonds j hj →
          ∀ F : GField G C.size,
            EqOnBondsIn (Y' ∩ ℓ.chainNewSupport ρ.treated ∩
                siteNbhd Y'ᶜ ((4 * C.L ^ 𝔟.eMc + 2) * C.L ^ n)) F.toConfig
              ((hρ.chainNewSeq hL).supportMovedGauge 𝔟.hG
                (ℓ.support ∪ ℓ.treatedRegion ρ.treated) (ℓ.chainBoxData P ρ.treated V VΛ)
                (ρ.newData V Vn) U (Kd.Cd * ε₁) Kd.B₆ w) →
            Data.averages 𝔟.hr (hρ.chainBoxField 𝔟 hL V VΛ) j b.1 b.2 =
              fieldAverage C.toScales 𝔟.hr j hj F b.1 b.2 := by
  obtain ⟨w, hw, -, h⟩ := H.exists_chainBoxMember_eq_of_hasSupportBackgroundField hS HU HUn hU
  have h' := eqOnBondsIn_of_toSupported_eq h (ℓ.chainBoxData P ρ.treated V VΛ).background
  exact ⟨w, hw, h', fun Y' hY' j hj b hb hbW hbD F hF ↦
    DomainSeq.averages_eq_of_notMem_layerBonds 𝔟.hr (by omega) 𝔟.M₁_le chainNewSeq_Ω_succ
      hY' hb hbW hbD (eqOnBondsIn_toConfig_iff.1
        ((h'.mono (inter_subset_left.trans inter_subset_right)).trans hF.symm))⟩

end RChoice.ChainHyp

end Label

end CoreLean.WilsonLoop
