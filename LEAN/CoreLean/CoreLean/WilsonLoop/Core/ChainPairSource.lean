module

public import CoreLean.WilsonLoop.Core.BondLiftLocality
public import CoreLean.WilsonLoop.Core.ChainFieldParameters
public import CoreLean.WilsonLoop.Core.ChainLiftSource
public import CoreLean.WilsonLoop.Core.ExplicitConditionsBridge
public import CoreLean.WilsonLoop.Core.StepWordExpansion

/-!
# The pair of the third field of the chain, and its source

Core `def:chain-fields` forms the third field of the chain at a pair which consists of the
configuration `c₂` on the bonds of `𝒴` and `U₂` on the other bonds, and of the second entry
`𝐉 = θJ_𝖢 + (1 - θ)𝕁₂`, where `J_𝖢` is the current of this configuration.  Its source is
`𝔧 = θ𝐉 + (1 - θ)Q_c^*θ₁μ` (`eq:cut-source`), where `μ(c) = I_c^*J_𝖢` on the bonds of the layer `h`
between the distances `9/2 M_c a_h` and `17/2 M_c a_h` of `𝒲₂`, and `0` elsewhere.  This file
defines the pair and the source, and proves that the source lives near `𝒲₂` and what it reads.

## Main definitions

* `Label.cutPairConfig`, `Label.cutPairEntry`: the pair of the third field.
* `Label.AreSmallOld.pairSource`: the source at a configuration and a second entry.

## Main statements

* `Label.cutPairEntry_apply_eq_current`: the second entry is the current `J_𝖢`.
* `Label.AreSmallOld.cast_pairSource_chainCutField`: at `U_{1,2}` and its current the source is that
  of `lem:cut-source`.
* `Label.AreSmallOld.pairSource_apply_eq_zero`: the source vanishes beyond `9M_c a_h` of `𝒲₂`;
  `Label.AreSmallOld.pairSource_apply_eq_zero_of_notMem`: so it lives on the cubes with a point in
  common with a set `X^{∼-2}`, the centre of the third field.
* `Label.AreSmallOld.pairSource_apply_congr`: at a bond the source reads the configuration within
  `M_c a_h` and the second entry at the bond; `Label.AreSmallOld.pairSource_congr`: on a domain it
  reads the pair in the domain.

## Implementation notes

* **The arguments.**  The source is a function of the configuration and the second entry of the
  pair, which are given on the whole lattice.  The pair of the chain is given on `Y₂`; the
  locality shows that its continuation does not matter for the source on the cubes of the field.
* **The two currents.**  `μ` is formed with the current `J_𝖢` of the configuration, as in the Core,
  and `θ𝐉` with the second entry.  They agree by `cutPairEntry_apply_eq_current`.
* **The numbers** `9/2` and `17/2` are those of `Label.liftBonds`, which rounds them down to
  distances of sites.

## References

* Core `def:chain-fields`, `eq:cut-source`, `lem:cut-source`, `def:chain-entries`(iii).
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SeqDom SequenceIndex SequenceAverages SequenceOperators PairConcrete

variable {N : ℕ}

namespace Label

variable {C : CubeSystem} {n : ℕ} (ℓ : Label C n) (P : OperationParams)
  (𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)) {G : GaugeGroup N}

/-! ### The pair of the third field -/

/-- **The configuration of the pair of the third field** (Core `def:chain-fields`): `c₂` on the
bonds of `𝒴`, and `U₂` on the other bonds. -/
def cutPairConfig (c₂ U₂ : Config N C.size) : Config N C.size := fun μ x ↦
  if (μ, x) ∈ bondsIn (ℓ.chainOuterRegion P 𝒳) then c₂ μ x else U₂ μ x

/-- **The second entry of the pair of the third field** (Core `def:chain-fields`):
`𝐉 = θJ_𝖢 + (1 - θ)𝕁₂`, for the current `J_𝖢` of the configuration of the pair. -/
def cutPairEntry (hG : G.LieInput) (θ : Site C.size → ℝ) (c₂ U₂ : Config N C.size)
    (J₂ : Form1 N C.size) : Form1 N C.size := fun μ x ↦
  (θ x : ℂ) • current (C.spacing 0 : ℂ) hG (ℓ.cutPairConfig P 𝒳 c₂ U₂) μ x +
    (1 - θ x : ℂ) • J₂ μ x

variable {ℓ P 𝒳} {c₂ U₂ : Config N C.size}

theorem eqOnBondsIn_cutPairConfig :
    EqOnBondsIn (ℓ.chainOuterRegion P 𝒳) (ℓ.cutPairConfig P 𝒳 c₂ U₂) c₂ :=
  fun _ hb ↦ ite_eq_left hb

/-- **The second entry of the pair of the third field is its current** (Core `def:chain-fields`:
"this second entry is the current `J_𝖢`"), at a bond at which `𝕁₂` is the current of `c₂`
(`def:chain-entries`(iii)), if the bond is an interior bond of `𝒴`: the plaquettes of a bond with
`θ ≠ 1` lie in `𝒴`. -/
theorem cutPairEntry_apply_eq_current {hG : G.LieInput} {eMc : ℕ} {θ θ₁ : Site C.size → ℝ}
    (hθ : ℓ.IsChainCut P 𝒳 eMc θ θ₁) {J₂ : Form1 N C.size} {μ : Fin 4} {x : Site C.size}
    (hJ : (μ, x) ∈ innerBondsIn (ℓ.chainOuterRegion P 𝒳) →
      J₂ μ x = current (C.spacing 0 : ℂ) hG c₂ μ x) :
    ℓ.cutPairEntry P 𝒳 hG θ c₂ U₂ J₂ μ x =
      current (C.spacing 0 : ℂ) hG (ℓ.cutPairConfig P 𝒳 c₂ U₂) μ x := by
  by_cases hx : θ x = 1
  · simp [cutPairEntry, hx]
  have hb : (μ, x) ∈ innerBondsIn (ℓ.chainOuterRegion P 𝒳) := by
    refine innerBondsIn_mono (fun z hz ↦ mem_compl.2 fun hzW ↦ hx (hθ.eq_one x ?_))
      (mk_mem_innerBondsIn_siteNbhd (mem_singleton_self x) μ)
    obtain ⟨y, hy, hzy⟩ := mem_siteNbhd.1 hz
    obtain rfl := mem_singleton.1 hy
    refine mem_siteNbhd.2 ⟨z, hzW, (Blocks.dinf_comm _ _).trans_le (hzy.trans ?_)⟩
    have : 0 < C.L ^ eMc * C.L ^ P.oldOrder n := by have := C.L_pos; positivity
    omega
  have h := current_congr_of_eqOnBondsIn (C.spacing 0 : ℂ) hG
    (eqOnBondsIn_cutPairConfig (c₂ := c₂) (U₂ := U₂)) hb
  rw [cutPairEntry, hJ hb, ← h, ← add_smul, add_sub_cancel, one_smul]

/-! ### The source -/

variable [NeZero N]

/-- **The data `μ(c) = I_c^*J(𝐔)`** on the contributing bonds, and `0` on the other bonds of the
layers of the outer part of the cut sequence (Core `def:chain-fields`), with the lifts `I_c` at the
averages of the configuration `𝐔`. -/
def AreSmallOld.pairLiftData (h𝒳 : ℓ.AreSmallOld P 𝒳) (𝔟 : BoundaryParams C G) (hL : 28 ≤ C.L)
    (U : Config N C.size) : LBond outerSeq[h𝒳, hL, 𝔟].toSeqDom → Matrix (Fin N) (Fin N) ℂ :=
  let D := outerSeq[h𝒳, hL, 𝔟]
  (ℓ.liftBonds P 𝒳 𝔟.eMc D).indicator (bondLiftAdjoint 𝔟.hG (U.cast D.size_eq_N0)
    (Form1.cast D.size_eq_N0 (current (C.spacing 0 : ℂ) 𝔟.hG U)))

/-- **The source `𝔧 = θ𝐉 + (1 - θ)Q_c^*θ₁μ` at a pair `(𝐔, 𝐉)`** (Core `eq:cut-source`), with the
averages `Q_c` of the outer part of the cut sequence at `𝐔`, and the data `μ` of `pairLiftData`. -/
def AreSmallOld.pairSource (h𝒳 : ℓ.AreSmallOld P 𝒳) (𝔟 : BoundaryParams C G) (hL : 28 ≤ C.L)
    (θ θ₁ : Site C.size → ℝ) (U : Config N C.size) (J : Form1 N C.size) : Form1 N C.size :=
  let D := outerSeq[h𝒳, hL, 𝔟]
  Form1.cast D.size_eq_N0.symm (cutSource D.toSeqDom (U.cast D.size_eq_N0)
    (fun _ x ↦ θ (x.cast D.size_eq_N0.symm)) (fun c ↦ θ₁ (D.lbondCentre c))
    (Form1.cast D.size_eq_N0 J) (h𝒳.pairLiftData 𝔟 hL U))

namespace AreSmallOld

variable {h𝒳 : ℓ.AreSmallOld P 𝒳} {𝔟 : BoundaryParams C G} {hL : 28 ≤ C.L}
  {θ θ₁ : Site C.size → ℝ} {U U' : Config N C.size} {J J' : Form1 N C.size}

/-- **At `U_{1,2}` and its current the source is that of `lem:cut-source`**
(`Label.AreSmallOld.chainLiftSource`). -/
theorem cast_pairSource_chainCutField [CompactSpace G.carrier] {V W₀ : Data G C.toScales} :
    Form1.cast outerSeq[h𝒳, hL, 𝔟].size_eq_N0
        (h𝒳.pairSource 𝔟 hL θ θ₁ (h𝒳.chainCutField 𝔟 hL V W₀).toConfig
          (current (C.spacing 0 : ℂ) 𝔟.hG (h𝒳.chainCutField 𝔟 hL V W₀).toConfig)) =
      h𝒳.chainLiftSource 𝔟 hL V W₀ θ θ₁ := by
  have h (U : Config N C.size) :
      Form1.cast outerSeq[h𝒳, hL, 𝔟].size_eq_N0 (current (C.spacing 0 : ℂ) 𝔟.hG U) =
        current (aC outerSeq[h𝒳, hL, 𝔟].toSeqDom) 𝔟.hG
          (U.cast outerSeq[h𝒳, hL, 𝔟].size_eq_N0) := by
    rw [aC, DomainSeq.a0_toSeqDom, Form1.cast_current]
  simp only [chainLiftSource, liftSource, ← h]
  exact (Form1.castₗ outerSeq[h𝒳, hL, 𝔟].size_eq_N0).apply_symm_apply _

omit [NeZero N] in
/-- The sites in the blocks of a contributing bond are within `M_c a_h` of each other, with the
plaquettes of their bonds. -/
theorem dinf_add_one_le_of_mem_liftBonds (he : 1 ≤ 𝔟.eMc)
    {c : LBond outerSeq[h𝒳, hL, 𝔟].toSeqDom}
    (hc : c ∈ ℓ.liftBonds P 𝒳 𝔟.eMc outerSeq[h𝒳, hL, 𝔟]) {x z : Site C.size}
    (hx : x ∈ C.bondCells c.2.1 (c.1.2.2, DomainSeq.lbondSite _ c))
    (hz : z ∈ C.bondCells c.2.1 (c.1.2.2, DomainSeq.lbondSite _ c)) :
    Blocks.dinf z x + 1 ≤ C.L ^ 𝔟.eMc * C.L ^ P.oldOrder n := by
  have h₁ := C.dinf_centre_le_of_mem_bondCells hx (Or.inl rfl)
  have h₂ := C.dinf_centre_le_of_mem_bondCells hz (Or.inl rfl)
  have h₃ : 4 * C.L ^ P.oldOrder n ≤ C.L ^ 𝔟.eMc * C.L ^ P.oldOrder n :=
    Nat.mul_le_mul_right _ ((by omega : 4 ≤ C.L).trans (Nat.le_self_pow (by omega) C.L))
  have h₄ : 0 < C.L ^ P.oldOrder n := pow_pos C.L_pos _
  rw [Blocks.dinf_comm] at h₁
  have h₅ := (Blocks.dinf_triangle _ _ _).trans (add_le_add h₂ h₁)
  have h₆ : C.L ^ c.1.1 = C.L ^ P.oldOrder n := congrArg _ hc.1
  rw [h₆] at h₅
  omega

/-- The bonds of the lattice of a sequence in and between the blocks of a bond of its layers. -/
theorem mem_bondCells_of_mem_Bc {e R : ℕ} {he : e ≤ C.mT} [NeZero R]
    {D : DomainSeq C.toScales e he R} {c : LBond D.toSeqDom} {i : Fin 4}
    {x : Site (SequenceAverages.N0 D.toSeqDom)}
    (hx : (D.toSeqDom.ef x, i) ∈ D.toSeqDom.Bc c.1.1 c.1.2.1 c.1.2.2) :
    x.cast D.size_eq_N0.symm ∈ C.bondCells c.2.1 (c.1.2.2, D.lbondSite c) ∧
      x.cast D.size_eq_N0.symm + unit _ i ∈ C.bondCells c.2.1 (c.1.2.2, D.lbondSite c) := by
  refine ⟨DomainSeq.mem_bondCells_of_mem_blocks hx.1, ?_⟩
  rw [← Site.cast_add_unit]
  exact DomainSeq.mem_bondCells_of_mem_blocks (by
    rw [SFBounds.ef_add_unit]
    exact hx.2)

omit [NeZero N] in
/-- The configuration on the bonds in and between the blocks of a contributing bond. -/
theorem cast_apply_congr_of_mem_Bc (he : 1 ≤ 𝔟.eMc) {c : LBond outerSeq[h𝒳, hL, 𝔟].toSeqDom}
    (hc : c ∈ ℓ.liftBonds P 𝒳 𝔟.eMc outerSeq[h𝒳, hL, 𝔟]) {x : Site C.size}
    (hx : x ∈ C.bondCells c.2.1 (c.1.2.2, DomainSeq.lbondSite _ c))
    (hU : EqOnBondsIn (siteNbhd {x} (C.L ^ 𝔟.eMc * C.L ^ P.oldOrder n)) U U') {i : Fin 4}
    {z : Site (SequenceAverages.N0 outerSeq[h𝒳, hL, 𝔟].toSeqDom)}
    (hz : (SeqDom.ef _ z, i) ∈ SeqDom.Bc _ c.1.1 c.1.2.1 c.1.2.2) :
    U.cast outerSeq[h𝒳, hL, 𝔟].size_eq_N0 i z = U'.cast outerSeq[h𝒳, hL, 𝔟].size_eq_N0 i z := by
  obtain ⟨h₁, h₂⟩ := mem_bondCells_of_mem_Bc hz
  rw [Config.cast_apply_eq, Config.cast_apply_eq]
  have key {y} (hy : y ∈ C.bondCells c.2.1 (c.1.2.2, DomainSeq.lbondSite _ c)) :=
    (Nat.le_succ _).trans (dinf_add_one_le_of_mem_liftBonds he hc hx hy)
  exact hU (i, _) (mem_bondsIn.2 ⟨mem_siteNbhd.2 ⟨x, mem_singleton_self x, key h₁⟩,
    mem_siteNbhd.2 ⟨x, mem_singleton_self x, key h₂⟩⟩)

/-- **The data `μ` at a bond reads the configuration near its blocks** (Core, after
`def:chain-fields`: "The lifts in `eq:cut-source` read only the two blocks at the face and their
incident plaquettes"). -/
theorem pairLiftData_congr (he : 1 ≤ 𝔟.eMc) {c : LBond outerSeq[h𝒳, hL, 𝔟].toSeqDom}
    {x : Site C.size} (hx : x ∈ C.bondCells c.2.1 (c.1.2.2, DomainSeq.lbondSite _ c))
    (hU : EqOnBondsIn (siteNbhd {x} (C.L ^ 𝔟.eMc * C.L ^ P.oldOrder n)) U U') :
    h𝒳.pairLiftData 𝔟 hL U c = h𝒳.pairLiftData 𝔟 hL U' c := by
  classical
  by_cases hc : c ∈ ℓ.liftBonds P 𝒳 𝔟.eMc outerSeq[h𝒳, hL, 𝔟]
  · rw [pairLiftData, pairLiftData, Set.indicator_of_mem hc, Set.indicator_of_mem hc]
    refine bondLiftAdjoint_congr _ (fun i z hz ↦ cast_apply_congr_of_mem_Bc he hc hx hU hz)
      fun i z hz ↦ ?_
    rw [Form1.cast_apply_eq, Form1.cast_apply_eq]
    refine current_congr_of_eqOnBondsIn _ _ hU (b := (i, _)) (innerBondsIn_mono (fun y hy ↦ ?_)
      (mk_mem_innerBondsIn_siteNbhd (mem_singleton_self _) i))
    obtain ⟨w, hw, hyw⟩ := mem_siteNbhd.1 hy
    obtain rfl := mem_singleton.1 hw
    have := dinf_add_one_le_of_mem_liftBonds he hc hx (mem_bondCells_of_mem_Bc hz).1
    exact mem_siteNbhd.2 ⟨x, mem_singleton_self x, (Blocks.dinf_triangle _ _ _).trans
      ((add_le_add hyw le_rfl).trans ((Nat.add_comm _ _).trans_le this))⟩
  · rw [pairLiftData, pairLiftData, Set.indicator_of_notMem hc, Set.indicator_of_notMem hc]

/-- **The source vanishes beyond `9M_c a_h` of `𝒲₂`** (Core, after `def:chain-fields`: it "is
supported within the distance `10M_c a_h` of `𝒲₂`, hence in the boxes"). -/
theorem pairSource_apply_eq_zero (hθ : ℓ.IsChainCut P 𝒳 𝔟.eMc θ θ₁) (he : 1 ≤ 𝔟.eMc)
    {x : Site C.size} (hx : x ∉ siteNbhd (ℓ.chainNbhd P 𝒳 2)
      (9 * (C.L ^ 𝔟.eMc * C.L ^ P.oldOrder n))) (μ : Fin 4) :
    h𝒳.pairSource 𝔟 hL θ θ₁ U J μ x = 0 := by
  have hx₀ : θ x = 0 := hθ.eq_zero x fun h ↦ hx (siteNbhd_mono subset_rfl (by omega) h)
  rw [pairSource, Form1.cast_apply_eq, cutSource, QseqStar_apply_eq_zero fun c hc hxc ↦ ?_]
  · simp [hx₀]
  have hc' : c ∈ ℓ.liftBonds P 𝒳 𝔟.eMc outerSeq[h𝒳, hL, 𝔟] := by
    by_contra h
    exact hc (by rw [pairLiftData, Set.indicator_of_notMem h, smul_zero])
  have := (h𝒳.mem_and_notMem_siteNbhd_of_mem_liftBonds hL 𝔟.M₁_le 𝔟.eMc_add_two_le he hc'
    (mem_bondCells_of_mem_Bc hxc).1).1
  exact hx (by simpa using this)

/-- **The source at a bond reads the configuration within `M_c a_h` of the bond, and the second
entry at the bond** (Core, after `def:chain-fields`), for any functions `θ`, `θ₁`. -/
theorem pairSource_apply_congr (he : 1 ≤ 𝔟.eMc) {x : Site C.size} {μ : Fin 4}
    (hU : EqOnBondsIn (siteNbhd {x} (C.L ^ 𝔟.eMc * C.L ^ P.oldOrder n)) U U')
    (hJ : J μ x = J' μ x) :
    h𝒳.pairSource 𝔟 hL θ θ₁ U J μ x = h𝒳.pairSource 𝔟 hL θ θ₁ U' J' μ x := by
  have hcells {c : LBond outerSeq[h𝒳, hL, 𝔟].toSeqDom}
      (hc : (SeqDom.ef _ (x.cast (DomainSeq.size_eq_N0 _)), μ) ∈
        SeqDom.Bc _ c.1.1 c.1.2.1 c.1.2.2) :
      x ∈ C.bondCells c.2.1 (c.1.2.2, DomainSeq.lbondSite _ c) := by
    simpa using (mem_bondCells_of_mem_Bc hc).1
  have hQ := (QseqStar_apply_congr_config (S := outerSeq[h𝒳, hL, 𝔟].toSeqDom)
      (μ := fun c ↦ (θ₁ (DomainSeq.lbondCentre _ c) : ℂ) • h𝒳.pairLiftData 𝔟 hL U c)
      (i := μ) (x := x.cast (DomainSeq.size_eq_N0 _)) fun c hc hxc i z hz ↦ by
    refine cast_apply_congr_of_mem_Bc he (by_contra fun h ↦ hc ?_) (hcells hxc) hU hz
    rw [pairLiftData, Set.indicator_of_notMem h, smul_zero]).trans
    (QseqStar_apply_congr_data fun c hxc ↦ congrArg _ (pairLiftData_congr he (hcells hxc) hU))
  rw [pairSource, pairSource, Form1.cast_apply_eq, Form1.cast_apply_eq, cutSource, cutSource,
    Form1.cast_apply_cast, Form1.cast_apply_cast, hJ]
  exact congrArg (_ + _ • ·) hQ

omit [NeZero N] in
/-- **A component of `𝒳` near a site at which the source is formed** (Core, after
`def:chain-fields`): a site within `9M_c a_h` of `𝒲₂` lies in a set `X^{∼-2}`, and the sites within
`M_c a_h` of it lie in `X`. -/
theorem exists_siteNbhd_subset_unionSites (h𝒳 : ℓ.AreSmallOld P 𝒳) (𝔟 : BoundaryParams C G)
    (hL : 28 ≤ C.L) {x : Site C.size} (hx : x ∈ siteNbhd (ℓ.chainNbhd P 𝒳 2)
      (9 * (C.L ^ 𝔟.eMc * C.L ^ P.oldOrder n))) :
    ∃ X ∈ 𝒳, x ∈ ℓ.componentInterior X 2 ∧
      siteNbhd {x} (C.L ^ 𝔟.eMc * C.L ^ P.oldOrder n) ⊆ (C.pi n ℓ.ord_le).unionSites X := by
  obtain ⟨X, hX, hxX⟩ := h𝒳.exists_mem_componentInterior_two
    (h𝒳.siteNbhd_chainNbhd_subset_chainNbhd hL 𝔟.eMc_add_two_le hx)
  refine ⟨X, hX, hxX, fun z hz ↦ by_contra fun hzX ↦ ?_⟩
  obtain ⟨y, hy, hzy⟩ := mem_siteNbhd.1 hz
  rw [mem_singleton.1 hy, Blocks.dinf_comm] at hzy
  have h₁ := distGE_componentInterior X 2 x hxX z (mem_compl.2 hzX)
  have h₂ : C.L ^ 𝔟.eMc * C.L ^ P.oldOrder n ≤ C.M * C.R n * C.L ^ n :=
    Nat.mul_le_mul ((Nat.pow_le_pow_right C.L_pos (by have := 𝔟.eMc_add_two_le; omega)).trans
      (Nat.le_mul_of_pos_right _ (pow_pos C.L_pos _)))
      (Nat.pow_le_pow_right C.L_pos (h𝒳 X hX).oldOrder_lt.le)
  have h₃ : 0 < C.L ^ 𝔟.eMc * C.L ^ P.oldOrder n :=
    Nat.mul_pos (pow_pos C.L_pos _) (pow_pos C.L_pos _)
  omega

variable {Y : Finset (C.pi n ℓ.ord_le).Idx}

/-- **The source lives on the cubes of the centre of the third field** (Core `def:chain-fields`), at
the sites of a domain `Y`: these are the cubes of `Y` with a point in common with a set `X^{∼-2}`.
-/
theorem pairSource_apply_eq_zero_of_notMem (hθ : ℓ.IsChainCut P 𝒳 𝔟.eMc θ θ₁) (he : 1 ≤ 𝔟.eMc)
    {x : Site C.size} (hxY : (C.pi n ℓ.ord_le).cubeOf x ∈ Y)
    (hx : (C.pi n ℓ.ord_le).cubeOf x ∉ ℓ.labelFieldCentre 𝒳 Y) (μ : Fin 4) :
    h𝒳.pairSource 𝔟 hL θ θ₁ U J μ x = 0 :=
  pairSource_apply_eq_zero hθ he (fun h ↦ by
    obtain ⟨X, hX, hxX, -⟩ := h𝒳.exists_siteNbhd_subset_unionSites 𝔟 hL h
    exact hx (mem_inter.2 ⟨hxY, mem_biUnion.2 ⟨X, hX,
      CubeGrid.mem_meeting_iff_exists_cubeOf_eq.2 ⟨x, subset_siteNbhd _ _ hxX, rfl⟩⟩⟩)) μ

/-- **The source on a domain `Y` depends on the pair in `Y` only** (Core, after
`def:chain-fields`), if `Y` contains every component of `𝒳` with which it shares a cube
(`def:chain-pair`). -/
theorem pairSource_congr (hθ : ℓ.IsChainCut P 𝒳 𝔟.eMc θ θ₁) (he : 1 ≤ 𝔟.eMc)
    (hY : ∀ X ∈ 𝒳, (X ∩ Y).Nonempty → X ⊆ Y)
    (hU : EqOnBondsIn ((C.pi n ℓ.ord_le).unionSites Y) U U')
    (hJ : ∀ b ∈ innerBondsIn ((C.pi n ℓ.ord_le).unionSites Y), J b.1 b.2 = J' b.1 b.2)
    {x : Site C.size} (hx : x ∈ (C.pi n ℓ.ord_le).unionSites Y) (μ : Fin 4) :
    h𝒳.pairSource 𝔟 hL θ θ₁ U J μ x = h𝒳.pairSource 𝔟 hL θ θ₁ U' J' μ x := by
  by_cases h : x ∈ siteNbhd (ℓ.chainNbhd P 𝒳 2) (9 * (C.L ^ 𝔟.eMc * C.L ^ P.oldOrder n))
  · obtain ⟨X, hX, hxX, hsub⟩ := h𝒳.exists_siteNbhd_subset_unionSites 𝔟 hL h
    have hXY := hY X hX ⟨_, mem_inter.2 ⟨CubeGrid.mem_unionSites.1
      (componentInterior_subset X hxX), CubeGrid.mem_unionSites.1 hx⟩⟩
    replace hsub := hsub.trans (CubeGrid.unionSites_mono hXY)
    refine pairSource_apply_congr he (hU.mono hsub) (hJ (μ, x) (innerBondsIn_mono ?_
      (mk_mem_innerBondsIn_siteNbhd (mem_singleton_self x) μ)))
    exact (siteNbhd_mono Subset.rfl (Nat.mul_pos (pow_pos C.L_pos _) (pow_pos C.L_pos _))).trans
      hsub
  · rw [pairSource_apply_eq_zero hθ he h, pairSource_apply_eq_zero hθ he h]

end AreSmallOld

end Label

end CoreLean.WilsonLoop
