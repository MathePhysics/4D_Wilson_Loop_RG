module

public import CoreLean.WilsonLoop.Core.ArgumentPlaquettes
public import CoreLean.WilsonLoop.Core.CentreContinuation
public import CoreLean.WilsonLoop.Core.CurrentBondClose
public import CoreLean.WilsonLoop.Core.LayeredCutoff
public import CoreLean.WilsonLoop.Core.RealCentreTransition
public import CoreLean.WilsonLoop.Core.RealCentreZero

/-!
# The real centre continued beyond the reading set

Core, `lem:third-gauge-regular`, `prop:third-pair-base`.

* `OperationFamily.IsReadingCutoff`: the cut-off of the reading set in the layers of the label.
* `OperationFamily.continuedCentre`: the third configuration on the reading set, continued by the gauge field of the argument.
* `OperationFamily.IsReadingCutoff.mem_readingNbhd`, `OperationFamily.near_reading_or_far`: the sites at which the two fields are compared.
-/

@[expose] public section

open Filter Topology Metric Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks Label Cubes Lattices SeqDom PairConcrete SequenceAverages RetainedVariational ParamExp LatticePaths OperationFamily

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {B : OperationBase G} {K : OperationConstants G B} {T : ThresholdData} {f c ϖ : ℝ} {a : StepNumbers} {C : CubeSystem} {n : ℕ}

/-- **The cut-off of the reading set** in the layers of the label (Core, `lem:third-gauge-regular`): it is one on the part of the reading set in the support, and it vanishes farther than `4a_{i-1}` from the part in the layer `i`, in the layer `0` outside of it. Its differences are bounded in the units of the layers. -/
structure OperationFamily.IsReadingCutoff (S : OperationFamily G K T f c ϖ a C n) (χ : Site C.size → ℝ) : Prop where
  mem_Icc : ∀ x, χ x ∈ Set.Icc (0 : ℝ) 1
  eq_one : ∀ y ∈ S.A.readSites ∩ S.ℓ.support, χ y = 1
  support : ∀ y, χ y ≠ 0 → ∃ i ≤ n, ∃ x ∈ S.A.readSites ∩ S.ℓ.support, x ∈ S.ℓ.Ω i ∧ x ∉ S.ℓ.Ω (i + 1) ∧ dinf y x ≤ if i = 0 then 0 else 4 * C.L ^ (i - 1)
  diff_le : ∀ j ≤ n, ∀ x ∈ S.ℓ.Ω j, ∀ μ, (C.L : ℝ) ^ j * |χ (x + unit _ μ) - χ x| ≤ 42 * (C.L : ℝ) ^ 4
  second_diff_le : ∀ j ≤ n, ∀ x ∈ S.ℓ.Ω j, ∀ μ ν, ((C.L : ℝ) ^ j) ^ 2 * |(χ (x + unit _ μ + unit _ ν) - χ (x + unit _ μ)) - (χ (x + unit _ ν) - χ x)| ≤ 42 * (C.L : ℝ) ^ 4

theorem OperationFamily.exists_isReadingCutoff (S : OperationFamily G K T f c ϖ a C n) : ∃ χ : Site C.size → ℝ, S.IsReadingCutoff χ := by
  have hL : 28 ≤ C.L := S.A.hL
  have hRM : 6 ≤ 27 * C.L ^ C.eM := by
    have h : 1 ≤ C.L ^ C.eM := Nat.one_le_pow _ _ C.L_pos
    omega
  have hΩ : S.ℓ.toDomainSeq.Ω (n + 1) = ∅ := S.ℓ.Ω_of_lt (n + 1) (Nat.lt_succ_self n)
  obtain ⟨χ, h₁, h₂, h₃, h₄, h₅⟩ := exists_layeredCutoff (S := C.toScales) S.ℓ.toDomainSeq hL hRM S.ℓ.ord_le hΩ (S.A.readSites ∩ S.ℓ.support)
  exact ⟨χ, h₁, h₂, h₃, h₄, h₅⟩

open scoped Classical in
/-- The gauge transformation of the comparison on the support of the cut-off, and `1` elsewhere. -/
def OperationFamily.readingGauge (S : OperationFamily G K T f c ϖ a C n) (χ : Site C.size → ℝ) (g : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ) (x : Site C.size) : (Matrix (Fin N) (Fin N) ℂ)ˣ :=
  if χ x ≠ 0 ∧ x ∈ S.A.outerReadingSet then g x else 1

/-- The gauge field of the argument moved by the cut form of the comparison (Core, `lem:third-gauge-regular`). -/
def OperationFamily.cutCentre (S : OperationFamily G K T f c ϖ a C n) (χ : Site C.size → ℝ) (g : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ) (𝔥 : Form1 N C.size) : Config N C.size :=
  (expMul (C.spacing 0 : ℂ) (scaleForm (fun y ↦ (χ y : ℂ)) 𝔥) S.field).gauge (S.readingGauge χ g)

/-- The old region of the treated components in `Y₁` with one layer, at whose bonds of the layer `0` the data are the old field. -/
abbrev OperationFamily.oldSites (S : OperationFamily G K T f c ϖ a C n) : Finset (Site C.size) := S.ℓ.chainNbhd S.ops (S.ℓ.componentsIn S.ξ.treated S.D.Y₁) 1

open scoped Classical in
/-- **The real centre continued beyond the reading set** (Core, `lem:third-gauge-regular`, `prop:third-pair-base`): on the bonds with no end in `Ω₁` it is the datum of the layer `0`. On the other bonds it is the third configuration where the cut-off is one, and the moved gauge field of the argument elsewhere. -/
def OperationFamily.continuedCentre (S : OperationFamily G K T f c ϖ a C n) (χ : Site C.size → ℝ) (g : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ) (𝔥 : Form1 N C.size) : Config N C.size := fun μ x ↦
  if x ∉ S.ℓ.Ω 1 ∧ x + unit _ μ ∉ S.ℓ.Ω 1 then
    if x ∈ S.oldSites ∨ x + unit _ μ ∈ S.oldSites then (S.centre.oldField 0 μ (x.cast C.toScales.cellNum_zero.symm) : (Matrix (Fin N) (Fin N) ℂ)ˣ) else S.field μ x
  else if χ x = 1 ∧ χ (x + unit _ μ) = 1 then S.link.field.toConfig μ x
  else S.cutCentre χ g 𝔥 μ x

/-- **The sites next to the support of the cut-off lie in the reading neighbourhood**, if they lie in the support or in a treated component. -/
theorem OperationFamily.IsReadingCutoff.mem_readingNbhd {S : OperationFamily G K T f c ϖ a C n} {χ : Site C.size → ℝ} (h : S.IsReadingCutoff χ) {y z : Site C.size} (hy : χ y ≠ 0) (hz : dinf z y ≤ 4) (hzW : z ∈ S.ℓ.support ∪ S.ℓ.treatedRegion S.ξ.treated) :
    z ∈ S.A.readingNbhd := by
  obtain ⟨i, hi, x, hx, hxi, -, hyx⟩ := h.support y hy
  obtain ⟨hx₁, hx₂⟩ := Finset.mem_inter.1 hx
  refine TermPieceChain.mem_readingNbhd.2 ⟨⟨i, hi, x, hx₁, hx₂, hxi, ?_⟩, hzW⟩
  have h₁ : C.L ^ i + 4 ≤ S.A.readingRadius i := S.A.le_readingRadius hi
  have h₂ : (if i = 0 then 0 else 4 * C.L ^ (i - 1)) ≤ C.L ^ i := by
    split_ifs with h0
    · exact Nat.zero_le _
    · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
      have hL : 28 ≤ C.L := S.A.hL
      rw [Nat.add_sub_cancel, pow_succ, mul_comm]
      exact Nat.mul_le_mul_left _ (by omega)
  have h₃ : dinf z x ≤ dinf z y + dinf y x := dinf_triangle z y x
  omega

/-- **Near an old region** (Core, `def:term-pieces`, `lem:preparatory-geometry`): either the sites around `x` lie in a treated component which is contained in the reading set, or the cut-off vanishes at them, and they are far from the old regions in `Y₁`. -/
theorem OperationFamily.near_reading_or_far (S : OperationFamily G K T f c ϖ a C n) {χ : Site C.size → ℝ} (h : S.IsReadingCutoff χ) {x : Site C.size} (hx : x ∈ siteNbhd S.nbhd (8 * C.L ^ S.A.𝔫.toBoundaryParams.eMc * C.L ^ S.old)) :
    (∃ X ∈ S.ξ.treated, X ∈ S.ℓ.componentsIn S.ξ.treated S.D.Y₁ ∧ (C.pi n S.ℓ.ord_le).unionSites X ⊆ S.A.readSites ∧ ∀ y, dinf y x ≤ 4 * C.L ^ S.old → y ∈ (C.pi n S.ℓ.ord_le).unionSites X) ∨
      ∀ y, dinf y x ≤ 4 → χ y = 0 ∧ y ∉ S.oldSites := by
  obtain ⟨m, hm⟩ : ∃ m, m = C.L ^ S.A.𝔫.toBoundaryParams.eMc := ⟨_, rfl⟩
  have hL : 28 ≤ C.L := S.A.hL
  have hm₁ : 1 ≤ m := by rw [hm]; exact Nat.one_le_pow _ _ C.L_pos
  have hlt : S.old < n := S.lt
  have hp : 1 ≤ C.L ^ S.old := Nat.one_le_pow _ _ C.L_pos
  have hg : S.A.IsPieceGeometry := S.hv.geometry
  have hst : S.A.IsPieceStage S.D := (S.h𝒟 S.D S.hD).1
  obtain ⟨hD₁, -⟩ := hg.outerStageDomains (D := S.D) hst
  obtain ⟨u, hu, hxu⟩ := mem_siteNbhd.1 hx
  obtain ⟨X, hX, huX⟩ := Label.mem_chainNbhd.1 hu
  have hsm : S.ℓ.IsSmallOld S.ops X := S.A.h𝒳 X hX
  have hin : ∀ y, dinf y x ≤ 4 * C.L ^ S.old → y ∈ (C.pi n S.ℓ.ord_le).unionSites X := fun y hy ↦ by
    refine hsm.oldNbhd_oldOrder_three_subset_unionSites ?_
    have hd : DistGE (1 * (C.M * C.R (S.old + 1) * C.L ^ (S.old + 1))) (S.ℓ.oldNbhd X S.old 2) (S.ℓ.oldNbhd X S.old (2 + 1))ᶜ := Label.distGE_oldNbhd hlt 2 1
    by_contra hy'
    have h₁ := hd u huX y (Finset.mem_compl.2 hy')
    have h₂ : dinf u y ≤ dinf y x + dinf x u := by
      rw [dinf_comm u y]
      exact dinf_triangle y x u
    have hM : 28 * m ≤ C.M := by
      have h' : C.L ^ S.A.𝔫.toBoundaryParams.eMc * C.L ≤ C.M := by
        rw [← pow_succ]
        exact Nat.pow_le_pow_right C.L_pos ((Nat.le_succ _).trans S.A.𝔫.toBoundaryParams.eMc_add_two_le)
      rw [← hm] at h'
      calc 28 * m = m * 28 := mul_comm _ _
        _ ≤ m * C.L := Nat.mul_le_mul_left _ hL
        _ ≤ C.M := h'
    have hside : 28 * m * C.L ^ S.old ≤ C.M * C.R (S.old + 1) * C.L ^ (S.old + 1) := by
      have hR : 1 ≤ C.R (S.old + 1) := Nat.one_le_pow _ _ C.L_pos
      exact Nat.mul_le_mul (hM.trans (Nat.le_mul_of_pos_right _ hR)) (Nat.pow_le_pow_right C.L_pos (Nat.le_succ _))
    have e₁ : 28 * m * C.L ^ S.old = 28 * (m * C.L ^ S.old) := mul_assoc _ _ _
    have e₂ : 8 * m * C.L ^ S.old = 8 * (m * C.L ^ S.old) := mul_assoc _ _ _
    have h₃ : C.L ^ S.old ≤ m * C.L ^ S.old := Nat.le_mul_of_pos_left _ hm₁
    rw [← hm, e₂] at hxu
    rw [e₁] at hside
    rw [one_mul] at h₁
    omega
  by_cases hne : ((C.pi n S.ℓ.ord_le).unionSites X ∩ S.A.Y₁).Nonempty
  · have hsub : (C.pi n S.ℓ.ord_le).unionSites X ⊆ S.A.readSites := hg.pieceBase_saturated X hX hne
    refine Or.inl ⟨X, hX, ?_, hsub, hin⟩
    refine Label.mem_componentsIn.2 ⟨hX, ?_⟩
    rw [hD₁]
    exact hg.outerPieceSaturated X hX hne
  · refine Or.inr fun y hy ↦ ?_
    have hyX : y ∈ (C.pi n S.ℓ.ord_le).unionSites X := hin y (by omega)
    have hyY : y ∉ S.A.Y₁ := fun hy' ↦ hne ⟨y, Finset.mem_inter.2 ⟨hyX, hy'⟩⟩
    refine ⟨by_contra fun hχ ↦ hyY ?_, fun hyo ↦ hyY ?_⟩
    · obtain ⟨i, hi, z, hz, -, -, hyz⟩ := h.support y hχ
      refine hg.layer ((C.grid (C.eM - 1 + n) (C.eM_sub_one_add_le S.ℓ.ord_le)).siteNbhd_subset_enlargeSites 1 _ (mem_siteNbhd.2 ⟨z, (Finset.mem_inter.1 hz).1, ?_⟩))
      have hs : (C.grid (C.eM - 1 + n) (C.eM_sub_one_add_le S.ℓ.ord_le)).side = C.L ^ (C.eM - 1 + n) := rfl
      have heM : S.A.𝔫.toBoundaryParams.eMc + 2 ≤ C.eM := S.A.𝔫.toBoundaryParams.eMc_add_two_le
      rw [mul_one, hs]
      refine hyz.trans ?_
      split_ifs with h0
      · exact Nat.zero_le _
      · calc 4 * C.L ^ (i - 1) ≤ C.L * C.L ^ (i - 1) := Nat.mul_le_mul_right _ (by omega)
          _ = C.L ^ (i - 1 + 1) := (pow_succ' _ _).symm
          _ ≤ C.L ^ (C.eM - 1 + n) := Nat.pow_le_pow_right C.L_pos (by omega)
    · obtain ⟨X', hX', hyX'⟩ := Label.mem_chainNbhd.1 hyo
      obtain ⟨h₁, h₂⟩ := Label.mem_componentsIn.1 hX'
      have hsm' : S.ℓ.IsSmallOld S.ops X' := S.A.h𝒳 X' h₁
      rw [← hD₁]
      exact h₂ (hsm'.oldNbhd_oldOrder_three_subset_unionSites (Label.oldNbhd_mono (by norm_num) hyX'))

/-- **The bonds on which the two fields are compared** (Core, `lem:third-gauge-regular`): a bond with an end in `Ω₁`, at which the cut-off is neither one at both ends nor zero at both ends, lies in the outer reading set. -/
theorem OperationFamily.IsReadingCutoff.mem_bondsIn_outerReadingSet {S : OperationFamily G K T f c ϖ a C n} {χ : Site C.size → ℝ} (h : S.IsReadingCutoff χ) {μ : Fin 4} {x : Site C.size} (hΩ : ¬ (x ∉ S.ℓ.Ω 1 ∧ x + unit _ μ ∉ S.ℓ.Ω 1))
    (h₁ : ¬ (χ x = 1 ∧ χ (x + unit _ μ) = 1)) (h₀ : χ x ≠ 0 ∨ χ (x + unit _ μ) ≠ 0) : (μ, x) ∈ bondsIn S.A.outerReadingSet := by
  obtain ⟨m, hm⟩ : ∃ m, m = C.L ^ S.A.𝔫.toBoundaryParams.eMc := ⟨_, rfl⟩
  have hm₁ : 1 ≤ m := by rw [hm]; exact Nat.one_le_pow _ _ C.L_pos
  have hp : 1 ≤ C.L ^ S.old := Nat.one_le_pow _ _ C.L_pos
  have hd : dinf (x + unit _ μ) x ≤ 1 := by rw [dinf_comm]; exact dinf_self_add_unit x μ
  have hd' : dinf x (x + unit _ μ) ≤ 1 := dinf_self_add_unit x μ
  have hxx (y : Site C.size) : dinf y y = 0 := dinf_self y
  have hML : 1 ≤ C.L ^ C.eM * C.L := Nat.mul_pos (Nat.pow_pos C.L_pos) C.L_pos
  -- both ends lie in the support
  have hW : x ∈ S.ℓ.support ∧ x + unit _ μ ∈ S.ℓ.support := by
    by_cases hx : x ∈ S.ℓ.Ω 1
    · exact ⟨S.ℓ.mem_support_of_mem_Ω_one hx (by rw [hxx]; exact Nat.zero_le _), S.ℓ.mem_support_of_mem_Ω_one hx (hd.trans hML)⟩
    · have hx' : x + unit _ μ ∈ S.ℓ.Ω 1 := by_contra fun h' ↦ hΩ ⟨hx, h'⟩
      exact ⟨S.ℓ.mem_support_of_mem_Ω_one hx' (hd'.trans hML), S.ℓ.mem_support_of_mem_Ω_one hx' (by rw [hxx]; exact Nat.zero_le _)⟩
  have hread : x ∈ S.A.readingNbhd ∧ x + unit _ μ ∈ S.A.readingNbhd := by
    rcases h₀ with h₀ | h₀
    · exact ⟨h.mem_readingNbhd h₀ (by rw [hxx]; exact Nat.zero_le _) (Finset.mem_union_left _ hW.1), h.mem_readingNbhd h₀ (hd.trans (by norm_num)) (Finset.mem_union_left _ hW.2)⟩
    · exact ⟨h.mem_readingNbhd h₀ (hd'.trans (by norm_num)) (Finset.mem_union_left _ hW.1), h.mem_readingNbhd h₀ (by rw [hxx]; exact Nat.zero_le _) (Finset.mem_union_left _ hW.2)⟩
  -- neither end lies near an old region
  have hfar {z : Site C.size} (hz : dinf x z ≤ 1) (hz' : dinf (x + unit _ μ) z ≤ 1) : z ∉ siteNbhd S.nbhd ((4 * C.L ^ S.A.𝔫.toBoundaryParams.eMc + 1) * C.L ^ S.old) := fun hn ↦ by
    have hn' : z ∈ siteNbhd S.nbhd (8 * C.L ^ S.A.𝔫.toBoundaryParams.eMc * C.L ^ S.old) := siteNbhd_mono Finset.Subset.rfl (Nat.mul_le_mul_right _ (by rw [← hm]; omega)) hn
    rcases S.near_reading_or_far h hn' with ⟨X, -, -, hX, hin⟩ | hzero
    · exact h₁ ⟨h.eq_one x (Finset.mem_inter.2 ⟨hX (hin x (by omega)), hW.1⟩), h.eq_one _ (Finset.mem_inter.2 ⟨hX (hin _ (by omega)), hW.2⟩)⟩
    · rcases h₀ with h₀ | h₀
      · exact h₀ (hzero x (by omega)).1
      · exact h₀ (hzero _ (by omega)).1
  exact mem_bondsIn.2 ⟨Finset.mem_sdiff.2 ⟨hread.1, hfar (by rw [hxx]; exact Nat.zero_le _) hd⟩, Finset.mem_sdiff.2 ⟨hread.2, hfar hd' (by rw [hxx]; exact Nat.zero_le _)⟩⟩

/-- **The comparison of the third configuration with the gauge field of the argument** (Core, `prop:chain-excess`, `lem:third-gauge-regular`): on the outer reading set the third configuration is, after the gauge transformation `g`, the gauge field of the argument moved by the real form `𝔥`, which is small in the units of the layers. In the layer `0` the gauge transformation is close to one. -/
structure OperationFamily.IsReadingComparison (S : OperationFamily G K T f c ϖ a C n) (g : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ) (𝔥 : Form1 N C.size) (κ : ℝ) : Prop where
  gauge_mem : ∀ x, g x ∈ G.carrier
  form_mem : ∀ b ∈ bondsIn S.A.outerReadingSet, 𝔥 b.1 b.2 ∈ G.lie
  eqOn : EqOnBondsIn S.A.outerReadingSet (S.link.field.toConfig.gauge g⁻¹) (expMul (C.spacing 0 : ℂ) 𝔥 S.field)
  unitNorm_le : ∀ x ∈ S.A.outerReadingSet, ∀ z, d1 x z ≤ 1 → unitNorm (S := C.toScales) S.field 𝔥 (C.spacing (S.ℓ.toDomainSeq.toDomSeq.sc x)) z ≤ κ * S.siteRadius x
  gauge_le : ∀ x ∈ S.A.outerReadingSet, x ∉ S.ℓ.Ω 1 → ‖(g x : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ κ * S.siteRadius x

/-- The gauge field of the argument is the base of the chain. -/
theorem OperationFamily.field_eq_base (S : OperationFamily G K T f c ϖ a C n) : S.field = S.centre.base.toConfig := by
  rw [OperationFamily.field, S.hpU, Config.cast_cast]
  rfl

/-- The part of the reading set in the support lies in the domain of the third link. -/
theorem OperationFamily.readSites_inter_support_subset_sites (S : OperationFamily G K T f c ϖ a C n) : S.A.readSites ∩ S.ℓ.support ⊆ S.sites := by
  have hg : S.A.IsPieceGeometry := S.hv.geometry
  have hst : S.A.IsPieceStage S.D := (S.h𝒟 S.D S.hD).1
  obtain ⟨hD₁, -⟩ := hg.outerStageDomains (D := S.D) hst
  refine Finset.inter_subset_inter ?_ S.ℓ.support_subset_linkSupport
  rw [hD₁]
  exact ((C.grid (C.eM - 1 + n) (C.eM_sub_one_add_le S.ℓ.ord_le)).subset_enlargeSites 1 _).trans hg.layer

/-- **The continued field is the third configuration on the reading set** (Core, `prop:third-pair-base`), if the third configuration is the datum in the layer `0` (`forSmall_centreZero`). -/
theorem OperationFamily.IsReadingCutoff.continuedCentre_eqOn {S : OperationFamily G K T f c ϖ a C n} {χ : Site C.size → ℝ} (h : S.IsReadingCutoff χ) (g : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ) (𝔥 : Form1 N C.size)
    (hzero : ∀ b : Fin 4 × Site C.size, b ∈ bondsIn S.sites → b.2 ∉ S.ℓ.Ω 1 → b.2 + unit _ b.1 ∉ S.ℓ.Ω 1 →
      (b.2 ∉ S.oldSites → b.2 + unit _ b.1 ∉ S.oldSites → S.link.field.toConfig b.1 b.2 = S.centre.base.toConfig b.1 b.2) ∧
        (b.2 ∈ S.oldSites ∨ b.2 + unit _ b.1 ∈ S.oldSites → S.link.field.toConfig b.1 b.2 = (S.centre.oldField 0 b.1 (b.2.cast C.toScales.cellNum_zero.symm) : (Matrix (Fin N) (Fin N) ℂ)ˣ))) :
    EqOnBondsIn (S.A.readSites ∩ S.ℓ.support) (S.continuedCentre χ g 𝔥) S.link.field.toConfig := by
  rintro ⟨μ, x⟩ hb
  obtain ⟨hx, hx'⟩ := mem_bondsIn.1 hb
  have hs : (μ, x) ∈ bondsIn S.sites := mem_bondsIn.2 ⟨S.readSites_inter_support_subset_sites hx, S.readSites_inter_support_subset_sites hx'⟩
  change S.continuedCentre χ g 𝔥 μ x = S.link.field.toConfig μ x
  unfold OperationFamily.continuedCentre
  split_ifs with h₁ h₂ h₃
  · exact ((hzero (μ, x) hs h₁.1 h₁.2).2 h₂).symm
  · rw [S.field_eq_base]
    exact ((hzero (μ, x) hs h₁.1 h₁.2).1 (fun k ↦ h₂ (Or.inl k)) fun k ↦ h₂ (Or.inr k)).symm
  · rfl
  · exact (h₃ ⟨h.eq_one x hx, h.eq_one _ hx'⟩).elim

/-- **The continued field is a gauge field with values in `G`.** -/
theorem OperationFamily.IsReadingCutoff.continuedCentre_mem {S : OperationFamily G K T f c ϖ a C n} {χ : Site C.size → ℝ} (h : S.IsReadingCutoff χ) {g : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ} {𝔥 : Form1 N C.size} {κ : ℝ} (H : S.IsReadingComparison g 𝔥 κ) (μ : Fin 4) (x : Site C.size) :
    S.continuedCentre χ g 𝔥 μ x ∈ G.carrier := by
  have hP (ν : Fin 4) (y : Site C.size) : S.field ν y ∈ G.carrier := by rw [S.field_eq_base]; exact S.centre.base.isGField_toConfig ν y
  have hg (y : Site C.size) : S.readingGauge χ g y ∈ G.carrier := by
    unfold OperationFamily.readingGauge
    split_ifs
    · exact H.gauge_mem y
    · exact G.carrier.one_mem
  unfold OperationFamily.continuedCentre
  split_ifs with h₁ h₂ h₃
  · exact SetLike.coe_mem _
  · exact hP μ x
  · exact S.link.field.isGField_toConfig μ x
  · have hl : ((χ x : ℝ) : ℂ) • 𝔥 μ x ∈ G.lie := by
      by_cases hx : χ x = 0
      · rw [hx, Complex.ofReal_zero, zero_smul]
        exact GaugeGroup.zero_mem_lie (G := G)
      · have hb := H.form_mem (μ, x) (h.mem_bondsIn_outerReadingSet h₁ h₃ (Or.inl hx))
        exact GaugeGroup.smul_mem_lie (G := G) hb (χ x)
    have hE : expMul (C.spacing 0 : ℂ) (scaleForm (fun y ↦ (χ y : ℂ)) 𝔥) S.field μ x ∈ G.carrier := by
      have e : expMul (C.spacing 0 : ℂ) (scaleForm (fun y ↦ (χ y : ℂ)) 𝔥) S.field μ x = expU ((Complex.I * (C.spacing 0 : ℂ)) • (((χ x : ℝ) : ℂ) • 𝔥 μ x)) * S.field μ x := rfl
      rw [e, mul_smul]
      exact G.carrier.mul_mem (RetainedSmallField.expU_mem_of_lie (GaugeGroup.smul_mem_lie (G := G) hl (C.spacing 0))) (hP μ x)
    exact G.carrier.mul_mem (G.carrier.mul_mem (hg x) hE) (G.carrier.inv_mem (hg _))

end CoreLean.WilsonLoop

end
