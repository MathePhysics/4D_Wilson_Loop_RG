module

public import CoreLean.WilsonLoop.Core.AxialTransformUnique
public import CoreLean.WilsonLoop.Core.ChainSecondBonds

/-!
# The boundary bonds of the second link

Core (`Continuum Limit Drafts/BALABAN_CORE.tex`), the proof of `prop:second-configuration`, "The
form of the data", the outer bonds of the localisation: with `W₃ = e^{ia₀A}U` and `c₃ = W₃^{k₃}` on
`Y₂`, the gauged move `𝒢(𝐇₂; c₃)` of the old sequence is `𝒢(Ad_{k₃}⁻¹𝐇₂; W₃)^{k₃}` on the blocks of
such a bond, by `lem:gauged-covariance`.  Its hypotheses are read on the blocks of the old sequence
which meet the blocks of the bond.  They lie in `Y₂ ∖ 𝒲₂`, at the sites `S_∂` over which the
supremum `n^∂_{𝐇'₂}` of `eq:boundary-norm` is formed.

## Main statements

* `Label.AreSmallOld.mem_boundarySites_of_mem_boundaryBonds`: the sites near a boundary bond.
* `Label.AreSmallOld.exists_gaugedMove_eq_gauge_of_mem_boundaryBonds`: the gauged moves there.

## References

* Core, `prop:second-configuration` (the proof), `lem:gauged-covariance`, `eq:boundary-norm`.
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open AverageHolo Blocks CubeGrid Label RelativeAverage PairConcrete

variable {N : ℕ} {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : OperationParams}
  {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} {G : GaugeGroup N}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

namespace Label.AreSmallOld

variable {h𝒳 : ℓ.AreSmallOld P 𝒳} {𝔟 : BoundaryParams C G} {hL : 28 ≤ C.L}
  {Y : Finset (C.pi n ℓ.ord_le).Idx} {i : ℕ} {hi : i ≤ C.k} {b : Fin 4 × Site (C.cellNum i)}

/-- **The sites near a boundary bond of the second link** (Core, the proof of
`prop:second-configuration`): the sites of `Y₂ ∩ W` within `a_n` of the blocks of a boundary bond lie
in the set `S_∂`, and not in `𝒲₂`. -/
theorem mem_boundarySites_of_mem_boundaryBonds (he : 1 ≤ 𝔟.eMc) (h1 : 1 ≤ P.oldOrder n)
    (hn : P.oldOrder n < n)
    (hYc : Y.Nonempty) (hY : Cubes.IsUnionOfComponents 𝒳 Y)
    (hb : b ∈ (h𝒳.secondSetting 𝔟 hL ((C.pi n ℓ.ord_le).unionSites Y)).boundaryBonds n
      ((C.pi n ℓ.ord_le).unionSites Y) i hi)
    (hbY : b ∈ C.bondsWithin i hi ((C.pi n ℓ.ord_le).unionSites Y)) {x z : Site C.size}
    (hx : x ∈ C.bondCells hi b) (hzx : dinf z x ≤ C.L ^ n)
    (hz : z ∈ (C.pi n ℓ.ord_le).unionSites Y) (hzs : z ∈ ℓ.linkSupport) :
    z ∈ (h𝒳.secondSetting 𝔟 hL ((C.pi n ℓ.ord_le).unionSites Y)).boundarySites n
        ((C.pi n ℓ.ord_le).unionSites Y) ∧
      z ∈ (h𝒳.secondSetting 𝔟 hL ((C.pi n ℓ.ord_le).unionSites Y)).Y := by
  have H := isHoleRefinement_secondSetting (h𝒳 := h𝒳) (𝔟 := 𝔟) (hL := hL) h1 hn hYc hY
  have hbD := mem_sdiff.1 (mem_inter.1 hb).1
  have hin : i ≤ n := DomainSeq.le_of_mem_layerBonds
    (DomainSeq.localisedSeq_Ω_of_lt (heMc_le := le_rfl) (hR := le_rfl) n.lt_succ_self) hbD.1
  -- a bond near `𝒲₂` meets a box
  have hfar : b ∉ C.bondsWithin i hi (siteNbhd (ℓ.chainNbhd P 𝒳 2)
      ((4 * C.L ^ 𝔟.eMc + 1) * C.L ^ P.oldOrder n)) := fun h ↦ by
    have hbW := (Scales.mem_bondsWithin.1 h).1
    obtain ⟨w, hw, hyw⟩ := mem_siteNbhd.1 hbW
    refine notMem_bondsMeeting_treatedBoxRegion_of_mem_boundaryBonds hY hin hb hbY
      (Scales.mem_bondsMeeting.2 (.inl (h𝒳.chainReducedRegion_subset_treatedBoxRegion ?_)))
    by_contra hr
    have h₁ := h𝒳.distGE_chainNbhd_two_compl_chainReducedRegion w hw _ (mem_compl.2 hr)
    rw [dinf_comm] at h₁
    have h₂ : C.L ^ P.oldOrder n ≤ C.L ^ n := Nat.pow_le_pow_right C.L_pos hn.le
    have h₃ : 28 * C.L ^ 𝔟.eMc ≤ C.M := calc
      28 * C.L ^ 𝔟.eMc ≤ C.L * C.L ^ 𝔟.eMc := Nat.mul_le_mul_right _ hL
      _ = C.L ^ (𝔟.eMc + 1) := (pow_succ' _ _).symm
      _ ≤ C.M := Nat.pow_le_pow_right C.L_pos (by have := 𝔟.eMc_add_two_le; omega)
    have h₄ : (4 * C.L ^ 𝔟.eMc + 1) * C.L ^ P.oldOrder n ≤ (4 * C.L ^ 𝔟.eMc + 1) * C.L ^ n :=
      Nat.mul_le_mul_left _ h₂
    have h₅ : (4 * C.L ^ 𝔟.eMc + 1) * C.L ^ n < 3 * (C.M * C.L ^ n) := by
      rw [← mul_assoc]
      exact Nat.mul_lt_mul_of_pos_right (by have := pow_pos C.L_pos 𝔟.eMc; omega)
        (pow_pos C.L_pos _)
    omega
  have hS : z ∈ siteNbhd ((C.pi n ℓ.ord_le).unionSites Y)ᶜ
      (6 * C.L ^ 𝔟.eMc * C.L ^ n) := by
    obtain ⟨y, hy, -, -, hyY⟩ := (H.exists_end_or_mem_bondsWithin (by omega) 𝔟.M₁_le ℓ.ord_le hbD.1
      hbD.2).resolve_right fun ⟨_, h⟩ ↦ hfar h
    obtain ⟨w, hw, hyw⟩ := mem_siteNbhd.1 hyY
    have h₁ := C.dinf_centre_le_of_mem_bondCells hx hy
    have h₂ : C.L ^ i ≤ C.L ^ n := Nat.pow_le_pow_right C.L_pos hin
    have h₃ : 28 * C.L ^ n ≤ C.L ^ 𝔟.eMc * C.L ^ n := Nat.mul_le_mul_right _
      (hL.trans (Nat.le_self_pow (Nat.one_le_iff_ne_zero.1 he) _))
    refine mem_siteNbhd.2 ⟨w, hw, (dinf_triangle z x w).trans
      ((add_le_add hzx (dinf_triangle x ((C.cells i hi).centre y) w)).trans ?_)⟩
    rw [mul_assoc] at hyw ⊢
    omega
  -- a site close to the complement of `Y₂` is not in `𝒲₂`
  have hzW : z ∉ ℓ.chainNbhd P 𝒳 2 := fun hzW ↦ by
    obtain ⟨w, hw, hzw⟩ := mem_siteNbhd.1 hS
    have h₁ := H.lt_add_of_mem (x := z) hzW hw hz
    have h₂ := 𝔟.twelve_mul_le_pi_side hL ℓ.ord_le
    have h₃ := (C.pi n ℓ.ord_le).side_pos
    rw [dinf_self, dinf_comm w] at h₁
    simp only [mul_assoc] at *
    omega
  have hzY : z ∈ (h𝒳.secondSetting 𝔟 hL ((C.pi n ℓ.ord_le).unionSites Y)).Y :=
    mem_inter.2 ⟨mem_sdiff.2 ⟨hz, hzW⟩, hzs⟩
  exact ⟨mem_inter.2 ⟨LocalisedSetting.Y_subset_plusSites _ hzY, hS⟩, hzY⟩

/-- **The blocks of a boundary bond of the second link lie in `W'`**: an end of the bond lies in a
domain of the old sequence of an order `i + 1`. -/
theorem bondCells_subset_linkSupport_of_mem_boundaryBonds (h1 : 1 ≤ P.oldOrder n)
    (hn : P.oldOrder n < n) (hYc : Y.Nonempty) (hY : Cubes.IsUnionOfComponents 𝒳 Y)
    (hb : b ∈ (h𝒳.secondSetting 𝔟 hL ((C.pi n ℓ.ord_le).unionSites Y)).boundaryBonds n
      ((C.pi n ℓ.ord_le).unionSites Y) i hi) : C.bondCells hi b ⊆ ℓ.linkSupport := by
  have hbD := mem_sdiff.1 (mem_inter.1 hb).1
  obtain ⟨y, hy, hyΩ, -⟩ := DomainSeq.exists_end_mem_sdiff_of_notMem_layerBonds
    ((h𝒳.secondSetting 𝔟 hL ((C.pi n ℓ.ord_le).unionSites Y)).Ω_subset i) hbD.1 hbD.2
  exact (hasCollar_linkSupport_of_Ω_subset (h𝒳.chainOldSeq hL) (by norm_num)
    h𝒳.chainOldΩ_one.subset hL).bondCells_subset C.two_mul_L_le_mul_pow_eM hi (Nat.succ_pos i)
      (Nat.le_succ i) (Scales.mem_bondsMeeting.2 (by
        rcases hy with rfl | rfl
        exacts [.inl hyΩ, .inr hyΩ]))

variable [NeZero N] [CompactSpace G.carrier]

/-- **The gauged moves at the boundary bonds of the second link** (Core, the proof of
`prop:second-configuration`, "Outer bonds"; `lem:gauged-covariance`): there is `ρ > 0`, depending on
`G` and `L` only, with the following property.  Let `U` be a reference field with a constant
`t ≤ ρ`, `A` a form with values in `𝔤^c` and `a(x)‖A‖ ≤ ρ`, and `k` a transformation whose adjoint
action is at most doubling, on `Y₂ ∩ (W' ∪ 𝒵)`; let `c = W^k` and `W = e^{ia₀A}U` there; and let
`n^∂ ≤ ρ` for the form `𝐇' = Ad_k⁻¹𝐇`, at the sites of `Y₂ ∖ 𝒲₂`.  Then
`𝒢(𝐇; c) = 𝒢(𝐇'; W)^k` on the blocks of a boundary bond, for the gauged moves of the old
sequence. -/
theorem exists_gaugedMove_eq_gauge_of_mem_boundaryBonds (G : GaugeGroup N) [CompactSpace G.carrier]
    (L : ℕ) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ {C : CubeSystem}, C.L = L → ∀ {n : ℕ} {ℓ : Label C n} {P : OperationParams}
      {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} {h𝒳 : ℓ.AreSmallOld P 𝒳} {𝔟 : BoundaryParams C G}
      {hL : 28 ≤ C.L} {Y : Finset (C.pi n ℓ.ord_le).Idx}, 1 ≤ 𝔟.eMc → 1 ≤ P.oldOrder n →
      P.oldOrder n < n →
      Y.Nonempty → Cubes.IsUnionOfComponents 𝒳 Y →
      ∀ {hG : G.LieInput} {t δ : ℝ} {U : SupportField G
        (h𝒳.secondSetting 𝔟 hL ((C.pi n ℓ.ord_le).unionSites Y)).X} {A H : Form1 N C.size}
        {k : Site C.size → GLN} {c W : Config N C.size},
      IsReferenceField (h𝒳.secondSetting 𝔟 hL ((C.pi n ℓ.ord_le).unionSites Y)) hG t U → t ≤ ρ →
      (∀ b ∈ bondsIn ((C.pi n ℓ.ord_le).unionSites Y ∩ (ℓ.linkSupport ∪ ℓ.treatedRegion 𝒳)),
        A b.1 b.2 ∈ G.lieC ∧
        (h𝒳.chainOldSeq hL).spacingAt b.2 * ‖A b.1 b.2‖ ≤ ρ) →
      (∀ z ∈ (C.pi n ℓ.ord_le).unionSites Y ∩ (ℓ.linkSupport ∪ ℓ.treatedRegion 𝒳), ∀ X : Mat, ‖Ad (k z) X‖ ≤ 2 * ‖X‖) →
      EqOnBondsIn ((C.pi n ℓ.ord_le).unionSites Y ∩ (ℓ.linkSupport ∪ ℓ.treatedRegion 𝒳)) c
        (W.gauge k) →
      EqOnBondsIn ((C.pi n ℓ.ord_le).unionSites Y ∩ (ℓ.linkSupport ∪ ℓ.treatedRegion 𝒳)) W
        (expMul (C.spacing 0 : ℂ) A (U.extend 1).toConfig) →
      (∀ x ∈ (h𝒳.secondSetting 𝔟 hL ((C.pi n ℓ.ord_le).unionSites Y)).Y,
        (h𝒳.secondSetting 𝔟 hL ((C.pi n ℓ.ord_le).unionSites Y)).unitNormOn
          ((h𝒳.secondSetting 𝔟 hL ((C.pi n ℓ.ord_le).unionSites Y)).boundarySites n
            ((C.pi n ℓ.ord_le).unionSites Y)) δ (U.extend 1).toConfig
              (AdF1 (fun x ↦ (k x)⁻¹) H) x ≤ ρ) →
      ∀ {i : ℕ} {hi : i ≤ C.k}, ∀ b ∈ (h𝒳.secondSetting 𝔟 hL
          ((C.pi n ℓ.ord_le).unionSites Y)).boundaryBonds n ((C.pi n ℓ.ord_le).unionSites Y) i hi,
        b ∈ C.bondsWithin i hi ((C.pi n ℓ.ord_le).unionSites Y) →
        EqOnBondsIn (C.bondCells hi b) ((h𝒳.chainOldSeq hL).gaugedMove H c)
          (((h𝒳.chainOldSeq hL).gaugedMove (AdF1 (fun x ↦ (k x)⁻¹) H) W).gauge k) := by
  obtain ⟨ρ, hρ, h⟩ := DomainSeq.exists_gaugedMove_gauge G L
  refine ⟨ρ, hρ, ?_⟩
  intro C hCL n ℓ P 𝒳 h𝒳 𝔟 hL Y he h1 hn hYc hY hG t δ U A H k c W hU htρ hA hk hc hW hH i hi b hb
    hbY
  have hin : i ≤ n := DomainSeq.le_of_mem_layerBonds
    (DomainSeq.localisedSeq_Ω_of_lt (heMc_le := le_rfl) (hR := le_rfl) n.lt_succ_self)
      (mem_sdiff.1 (mem_inter.1 hb).1).1
  have hbY' := Scales.mem_bondsWithin.1 hbY
  have hcU {j : ℕ} (hj : j ≤ C.k) (hjn : j ≤ n) :
      (C.cells j hj).IsUnion ((C.pi n ℓ.ord_le).unionSites Y) :=
    (isUnion_unionSites Y).of_dvd (Scales.grid_side_dvd _ _ (by omega))
  have hsupp : C.bondCells hi b ⊆ ℓ.linkSupport :=
    bondCells_subset_linkSupport_of_mem_boundaryBonds h1 hn hYc hY hb
  have hsub : C.bondCells hi b ⊆
      (C.pi n ℓ.ord_le).unionSites Y ∩ (ℓ.linkSupport ∪ ℓ.treatedRegion 𝒳) :=
    subset_inter (C.bondCells_subset hi (hcU hi hin) hbY'.1 hbY'.2)
      (hsupp.trans subset_union_left)
  have hsc (x) : (h𝒳.chainOldSeq hL).toDomSeq.sc x ≤ n :=
    DomainSeq.sc_le_of_notMem fun h ↦
      absurd ((chainOldΩ_of_gt n.lt_succ_self).subset h) (notMem_empty _)
  have hΩ₁ : (h𝒳.chainOldSeq hL).Ω 1 ⊆ ℓ.linkSupport := (hasCollar_linkSupport_of_Ω_subset
    (h𝒳.chainOldSeq hL) (by norm_num) h𝒳.chainOldΩ_one.subset hL).Ω_one_subset
  have hblock : (h𝒳.chainOldSeq hL).IsBlockUnion
      ((C.pi n ℓ.ord_le).unionSites Y ∩ (ℓ.linkSupport ∪ ℓ.treatedRegion 𝒳)) :=
    (DomainSeq.isBlockUnion_of_isUnion ℓ.ord_le (hcU ℓ.ord_le le_rfl) fun x _ ↦ hsc x).inter
      (DomainSeq.isBlockUnion_of_Ω_one_subset (hΩ₁.trans subset_union_left))
  have hAd : AdF1 k (AdF1 (fun x ↦ (k x)⁻¹) H) = H := funext₂ fun μ x ↦ RetainedUnit.Ad_Ad_inv' _ _
  have key := h (S := C.toScales) hCL (h𝒳.chainOldSeq hL) (U.extend 1) A
    (AdF1 (fun x ↦ (k x)⁻¹) H) k (C.bondCells hi b) fun j hj y x hxy hxb hxj ↦ ?_
  · intro d hd
    have hW' : EqOnBondsIn ((C.pi n ℓ.ord_le).unionSites Y ∩ (ℓ.linkSupport ∪ ℓ.treatedRegion 𝒳))
        W
        (moveC (U.extend 1).toConfig (((C.spacing 0 : ℝ) : ℂ) • A)) := fun e he ↦ by
      rw [hW e he]
      simp only [expMul, moveC, Pi.smul_apply, smul_smul]
    have hc' : EqOnBondsIn ((C.pi n ℓ.ord_le).unionSites Y ∩ (ℓ.linkSupport ∪ ℓ.treatedRegion 𝒳))
        c
        ((moveC (U.extend 1).toConfig (((C.spacing 0 : ℝ) : ℂ) • A)).gauge k) := fun e he ↦ by
      rw [hc e he, Config.gauge, Config.gauge, hW' e he]
    have h₁ := key d hd
    rw [hAd] at h₁
    rw [DomainSeq.gaugedMove_congr hblock hc' (fun _ _ ↦ rfl) (bondsIn_mono hsub hd), h₁,
      Config.gauge, Config.gauge,
      DomainSeq.gaugedMove_congr hblock hW' (fun _ _ ↦ rfl) (bondsIn_mono hsub hd)]
  have hjn : j ≤ n := hxj ▸ hsc x
  have hyY : (C.cells j hj).sites y ⊆
      (C.pi n ℓ.ord_le).unionSites Y ∩ (ℓ.linkSupport ∪ ℓ.treatedRegion 𝒳) := fun z hz ↦ by
    subst hxj
    exact hblock x (hsub hxb) (CubeGrid.mem_sites.1 hxy ▸ hz)
  have hys : (C.cells j hj).sites y ⊆ ℓ.linkSupport := fun z hz ↦ by
    subst hxj
    exact DomainSeq.isBlockUnion_of_Ω_one_subset hΩ₁ x (hsupp hxb)
      (CubeGrid.mem_sites.1 hxy ▸ hz)
  have hzj {z} (hz : z ∈ (C.cells j hj).sites y) : (h𝒳.chainOldSeq hL).toDomSeq.sc z = j := by
    have hz' : (C.cells j hj).cubeOf z = (C.cells j hj).cubeOf x :=
      (CubeGrid.mem_sites.1 hz).trans (CubeGrid.mem_sites.1 hxy).symm
    have hle : j ≤ (h𝒳.chainOldSeq hL).toDomSeq.sc z :=
      ((h𝒳.chainOldSeq hL).toDomSeq.mem_iff z _).1 ((h𝒳.chainOldSeq hL).mem_toDomSeq_Ω.2
        ((h𝒳.chainOldSeq hL).isUnion_cells hj x ((h𝒳.chainOldSeq hL).mem_toDomSeq_Ω.1
          (hxj ▸ (h𝒳.chainOldSeq hL).toDomSeq.mem_sc x)) (CubeGrid.mem_sites.2 hz')))
    rw [← (h𝒳.chainOldSeq hL).sc_centre_cubeOf hle, hz',
      (h𝒳.chainOldSeq hL).sc_centre_cubeOf hxj.ge, hxj]
  have hS {z} (hz : z ∈ (C.cells j hj).sites y) :=
    mem_boundarySites_of_mem_boundaryBonds he h1 hn hYc
    hY hb hbY hxb (z := z) (((C.cells j hj).dinf_le_side_sub_one
      ((CubeGrid.mem_sites.1 hz).trans (CubeGrid.mem_sites.1 hxy).symm)).trans
        ((Nat.sub_le _ _).trans (Nat.pow_le_pow_right C.L_pos hjn))) (mem_inter.1 (hyY hz)).1
        (hys hz)
  refine ⟨fun q hq ↦ ?_, fun d hd ↦ ?_, fun d hd ↦ ?_, fun z hz ↦ hk z (hyY hz)⟩
  · refine (hU.mem_regularFields.1 j hj q (plaquettesIn_mono (fun z hz ↦ ?_) hq)).trans
      (mul_le_mul_of_nonneg_right htρ (sq_nonneg _))
    exact mem_inter.2 ⟨LocalisedSetting.Y_subset_X _ (hS hz).2, (h𝒳.chainOldSeq hL).mem_toDomSeq_Ω.1
      (hzj hz ▸ (h𝒳.chainOldSeq hL).toDomSeq.mem_sc z)⟩
  · have hd' := mem_bondsIn.1 hd
    have h₁ := hA d (bondsIn_mono hyY hd)
    rwa [DomainSeq.spacingAt, hzj hd'.1] at h₁
  · have hd' := mem_bondsIn.1 hd
    have h₁ := (LocalisedSetting.unitNormOn_le_iff hρ.le).1 (hH d.2 (hS hd'.1).2) d.2 (hS hd'.1).1
    rw [DomainSeq.siteDist_self, mul_zero, Real.exp_zero, one_mul] at h₁
    have h₂ := (mul_norm_le_unitNorm (DomainSeq.spacingAt_pos _ _).le d.1).trans h₁
    rwa [secondSetting_D, DomainSeq.spacingAt, hzj hd'.1] at h₂

end Label.AreSmallOld

end CoreLean.WilsonLoop
