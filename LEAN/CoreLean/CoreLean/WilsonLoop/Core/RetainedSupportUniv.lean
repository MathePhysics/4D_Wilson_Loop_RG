module

public import CoreLean.RetainedCriticalCurrentTorus
public import CoreLean.RetainedDataExtensionStatement
public import CoreLean.RetainedSupportCovariance
public import CoreLean.RetainedVariationalSupportedGeometry

@[expose] public section

/-!
# Upstream's supported problem on the support `univ` is its torus problem

Upstream states the variational problem of the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`,
`def:regular-fields`, `def:minimal`) on the torus (`CoreLean.RetainedVariational.DataFibre`,
`MinimalField`, `CriticalField`, `RetainedVariationalProblem.lean`) and on a support `W`
(`SupportedDataFibre`, `SupportedRegularField`, `supportAction`, `SupportedMinimalField`,
`SupportedCriticalField`, `RetainedSupportRestriction.lean`).  The Core says that "for
`W = 𝕋`" the statements on a support "are the statements of the preceding subsections" (the
remark after `thm:support`).  This file proves it for upstream's objects: on the support `univ`
the supported configurations are the configurations, and each supported notion is the torus
one.  All statements are about upstream's definitions only, and can be offered upstream as they
are.

## Main definitions

* `CoreLean.RetainedVariational.restrictSupportUnivEquiv`: the configurations are the supported
  configurations on `univ`.

## Main statements

* `CoreLean.RetainedVariational.supportedConfigValue_restrictSupport_univ`: on `univ`, the
  extension of the restriction is the configuration; the other composite is upstream's
  `CoreLean.RetainedVariational.support_config_restrict`, on every support.
* `CoreLean.RetainedVariational.retainedLayerBonds_range_ef`: every bond of the layers is
  retained by the fine lattice.
* `CoreLean.RetainedVariational.restrictSupport_univ_mem_supportedDataFibre_iff`,
  `supportedRegularField_restrictSupport_univ_iff`, `supportAction_restrictSupport_univ`,
  `supportedMinimalField_restrictSupport_univ_iff`,
  `supportedCriticalField_restrictSupport_univ_iff`: the supported data fibre, regular fields
  (for `ε ≥ 0`), action, minimal fields (for `ε ≥ 0`) and critical fields on `univ` are the
  torus ones.
* `CoreLean.RetainedVariational.supportedRegularData_univ_iff`: the regular supported data on
  `univ` are the regular data.

## Implementation notes

The regular supported fields bound the plaquettes `p_{μμ}` too, whose holonomy is `1`; this is
why `0 ≤ ε` is needed for the regular and minimal fields.  The current of the plaquettes of
`univ` is the current (upstream's `CoreLean.RetainedVariational.supportCurrent_univ`).

`supportedConfigValue_restrictSupport_univ` is the case `W = univ` of upstream's
`CoreLean.RetainedVariational.supportedConfigValue_restrictSupport`
(`RetainedSupportRestrictionProof.lean`), whose extension `currentSupportExtension S univ U` is
`U`.  It is not derived from it: upstream's lemma carries an unused `[NeZero N]` (a section
variable without `omit`), which ours does not need.

Upstream's `CoreLean.RetainedVariational.support_config_restrict`
(`restrictSupport S W (supportedConfigValue S W U) = U`) is made a global `simp` lemma here
(`attribute [simp]`), so that it is a `simp` lemma in every file which imports this one; the
former name `restrictSupport_supportedConfigValue` is a deprecated alias.

## References

* Core, `def:regular-fields`, `def:minimal`, `def:support`, the remark after `thm:support`.
-/

open Set

noncomputable section

namespace CoreLean

variable {N : ℕ}

local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

namespace RetainedVariational

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators LatticePaths
  BlockFormDirichlet RetainedGauge PairConcrete ConcretePairing

variable {G : GaugeGroup N} (S : SeqDom)

local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Cfg" => Config N (SequenceAverages.N0 S)

/-- Every bond is a bond of the support `univ`. -/
@[simp]
theorem mem_supportBondSet_univ (b : Fin 4 × Fine) : b ∈ supportBondSet S (univ : Set Fine) :=
  ⟨trivial, trivial⟩

/-- On `univ`, the extension of the restriction of a configuration is the configuration (the case
`W = univ` of upstream's `supportedConfigValue_restrictSupport`, see the implementation notes). -/
@[simp]
theorem supportedConfigValue_restrictSupport_univ (U : Cfg) :
    supportedConfigValue S univ (restrictSupport S univ U) = U := by
  funext μ x
  simp [supportedConfigValue, restrictSupport]

attribute [simp] support_config_restrict

@[deprecated support_config_restrict (since := "2026-12-05")]
alias restrictSupport_supportedConfigValue := support_config_restrict

/-- **The configurations are the supported configurations on `univ`**: `restrictSupport` and
`supportedConfigValue` are inverse on `univ`. -/
def restrictSupportUnivEquiv : Cfg ≃ SupportedConfig S (univ : Set Fine) N where
  toFun := restrictSupport S univ
  invFun := supportedConfigValue S univ
  left_inv := supportedConfigValue_restrictSupport_univ S
  right_inv := support_config_restrict S univ

@[simp]
theorem restrictSupportUnivEquiv_apply (U : Cfg) :
    restrictSupportUnivEquiv (N := N) S U = restrictSupport S univ U :=
  rfl

@[simp]
theorem restrictSupportUnivEquiv_symm_apply (U : SupportedConfig S (univ : Set Fine) N) :
    (restrictSupportUnivEquiv S).symm U = supportedConfigValue S univ U :=
  rfl

/-- The points of the lattices `T^{(j)}` are points of the fine lattice. -/
theorem TL_subset_range_ef (j : ℕ) : S.TL j ⊆ range S.ef := by
  rw [range_emb S.Lpos (N0_eq S)]
  exact (antitone_nat_of_succ_le fun i ↦ T_subset (L := S.L) (k := S.k) (m := S.mT) i)
    (Nat.zero_le j)

/-- **Every bond of the layers is retained by the fine lattice**: both ends of a bond of the
layers are points of the fine lattice. -/
@[simp]
theorem retainedLayerBonds_range_ef : retainedLayerBonds S (range S.ef) = univ :=
  eq_univ_of_forall fun c ↦
    ⟨TL_subset_range_ef S _ c.2.2.1, TL_subset_range_ef S _ (S.bend_mem c.2.2.1 _)⟩

/-- Every bond of the layers is retained by the support `univ`. -/
theorem retainedLayerBonds_ef_image_univ : retainedLayerBonds S (S.ef '' univ) = univ := by
  rw [image_univ, retainedLayerBonds_range_ef]

/-- **The supported data fibre on `univ` is the torus one**: the restriction of a configuration
lies in `SupportedDataFibre` on `univ` if and only if its data are `V`. -/
theorem restrictSupport_univ_mem_supportedDataFibre_iff (V : LBond S → GLN) (U : Cfg) :
    restrictSupport S univ U ∈ SupportedDataFibre S univ V ↔ layerData S U = V := by
  simp only [SupportedDataFibre, mem_ofPred_eq, image_univ, retainedLayerBonds_range_ef, mem_univ,
    forall_const, supportedConfigValue_restrictSupport_univ, funext_iff]

/-- **The supported action on `univ` is the action.** -/
theorem supportAction_restrictSupport_univ (U : Cfg) :
    supportAction S univ (restrictSupport S univ U) = (action U).re := by
  simp only [supportAction, supportedConfigValue_restrictSupport_univ, action, Complex.re_sum,
    apply_ite Complex.re, Complex.zero_re]
  refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun μ _ ↦
    Finset.sum_congr rfl fun ν _ ↦ ?_
  simp [PlaqIn]

/-- **The regular supported fields on `univ` are the torus ones**, for `ε ≥ 0`. -/
theorem supportedRegularField_restrictSupport_univ_iff (hG : G.LieInput) {ε : ℝ} (hε : 0 ≤ ε)
    (U : Cfg) :
    SupportedRegularField S hG univ (restrictSupport S univ U) ε ↔ RegularField S hG U ε := by
  rw [SupportedRegularField, supportedConfigValue_restrictSupport_univ, RegularField,
    WalkLocal.RetainedBaseFieldBounds]
  refine and_congr ⟨fun h μ x ↦ h ⟨(μ, x), mem_supportBondSet_univ S _⟩, fun h b ↦ h b.1.1 b.1.2⟩
    (forall₂_congr fun j _ ↦ and_congr ⟨fun h μ ν x _ hp ↦ h μ ν x (by rwa [univ_inter]),
      fun h μ ν x hp ↦ ?_⟩ ?_)
  · rcases eq_or_ne μ ν with rfl | hμν
    · rw [plaq_self, Units.val_one, sub_self, SupportCont.hs_zero]
      positivity
    · exact h μ ν x hμν (by rwa [univ_inter] at hp)
  · simp [SupportCont.Six, PlaqIn, S.mem_toDomSeq_Ω]

/-- **The minimal supported fields on `univ` are the torus ones**, for `ε ≥ 0`. -/
theorem supportedMinimalField_restrictSupport_univ_iff (hG : G.LieInput) {ε : ℝ} (hε : 0 ≤ ε)
    (V : LBond S → GLN) (U : Cfg) :
    SupportedMinimalField S hG univ ε V (restrictSupport S univ U) ↔ MinimalField S hG ε V U := by
  have hmem (U' : Cfg) : restrictSupport S univ U' ∈ SupportedDataFibre S univ V ∧
      SupportedRegularField S hG univ (restrictSupport S univ U') ε ↔
        U' ∈ DataFibre S G V ∧ RegularField S hG U' ε := by
    rw [restrictSupport_univ_mem_supportedDataFibre_iff,
      supportedRegularField_restrictSupport_univ_iff S hG hε]
    exact ⟨fun h ↦ ⟨⟨h.2.1, h.1⟩, h.2⟩, fun h ↦ ⟨h.1.2, h.2⟩⟩
  rw [SupportedMinimalField, MinimalField, ← and_assoc, hmem, and_assoc,
    supportAction_restrictSupport_univ]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦
    ⟨fun h U' h₁ h₂ ↦ ?_, fun h U' h₁ h₂ ↦ ?_⟩
  · have := h _ ((hmem U').2 ⟨h₁, h₂⟩).1 ((hmem U').2 ⟨h₁, h₂⟩).2
    rwa [supportAction_restrictSupport_univ] at this
  · rw [← support_config_restrict S univ U'] at h₁ h₂ ⊢
    obtain ⟨h₁, h₂⟩ := (hmem _).1 ⟨h₁, h₂⟩
    rw [supportAction_restrictSupport_univ]
    exact h _ h₁ h₂

/-- **The regular supported data are the data regular on the points of the support**:
upstream's `SupportedRegularData S W` (`RetainedSupportCovariance.lean`) is its
`RegularDataOn S (S.ef '' W)` (`RetainedDataExtensionStatement.lean`). -/
theorem supportedRegularData_iff_regularDataOn (W : Set Fine) (V : LBond S → GLN) (ε : ℝ) :
    SupportedRegularData S W V ε ↔ RegularDataOn S (S.ef '' W) V ε :=
  Iff.rfl

/-- **The regular supported data on `univ` are the regular data**: every corner of a plaquette of
the data is a point of the fine lattice. -/
theorem supportedRegularData_univ_iff (V : LBond S → GLN) (ε : ℝ) :
    SupportedRegularData S univ V ε ↔ RegularData S V ε :=
  ⟨fun h j μ ν x hp ↦ h j μ ν x hp fun _ _ ↦ by
      rw [image_univ]
      exact TL_subset_range_ef S j (levelPoint_mem_lattice S hp.1 _),
    fun h j μ ν x hp _ ↦ h j μ ν x hp⟩

variable [NeZero N]

/-- **The critical supported fields on `univ` are the torus ones.** -/
theorem supportedCriticalField_restrictSupport_univ_iff (hG : G.LieInput) (U : Cfg) :
    SupportedCriticalField S hG univ (restrictSupport S univ U) ↔ CriticalField S hG U := by
  simp only [SupportedCriticalField, CriticalField, supportedConfigValue_restrictSupport_univ,
    supportCurrent_univ, image_univ, retainedLayerBonds_range_ef, mem_univ, forall_const, bondsOf,
    mem_ofPred_eq, and_self, not_true_eq_false, IsEmpty.forall_iff, funext_iff,
    Pi.zero_apply]

end RetainedVariational

end CoreLean
