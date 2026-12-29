module

public import CoreLean.WilsonLoop.Core.ChainDomains
public import CoreLean.WilsonLoop.Core.ChainMinimiserSetting
public import CoreLean.WilsonLoop.Core.CutSource
public import CoreLean.WilsonLoop.Core.LieValuedAverages
public import CoreLean.WilsonLoop.Core.PairData
public import CoreLean.WilsonLoop.Core.RegularDataPerturbation
public import CoreLean.WilsonLoop.Core.SupportPlusNeighbourhood

/-!
# The source at the cut in the chain — `lem:cut-source`

The third field of the chain is formed with the operators of the sequence of the label at `U_{1,2}`.
Its source is the current `J(U_{1,2})`, which is not bounded near the cut `∂𝒲₂`, where `U_{1,2}` is
a localised minimiser.  The Core (`Continuum Limit Drafts/BALABAN_CORE.tex`, `lem:cut-source`)
replaces it by `θJ + (1 - θ)Q_c^*θ₁H_c^*J₁`, which the operator `G̃` of the label does not
distinguish from `J`.  Here `Q_c`, `H_c` are operators of the outer part of the cut sequence, and
`J₁` is the current of `U_1` on the support `𝒴`.

`Core/CutSource.lean` has the identity for two sequences of domains and functions `θ`, `θ₁` with two
properties.  This file proves it for the sequences of the chain, with the values of `θ` and `θ₁`
of `def:chain-fields`.

## Main definitions

* `Label.IsChainCut`: the values of the functions `θ`, `θ₁` of `def:chain-fields`.
* `DomainSeq.lbondCentre`: the first end of a bond of a layer, as a site of `T^{(0)}`.
* `Label.AreSmallOld.chainCutSource`: the source `eq:cut-source` in the chain.

## Main statements

* `Label.exists_isChainCut`: such functions exist.
* `Label.AreSmallOld.mem_chainOuterSeq_Ω_iff_of_notMem_siteNbhd`: beyond `4M_c a_h` of `𝒲₂` the
  outer part of the cut sequence has the domains of the old sequence.
* `Label.AreSmallOld.chainCutSource_eq`: the source depends on the gauge field at which `Q_c` is
  formed only through its restriction `U_1` to `𝒴`.
* `CriticalField.pairForm1_supportCurrent_eq_zero`: the current of a critical field on a support
  annihilates the kernel of the averages on the forms with values in `𝔤ᶜ`.
* `Label.RChoice.ChainHyp.retainedSecondProjectedGreen_chainCutSource`: `lem:cut-source`,
  `eq:cut-source-identity`.

## Implementation notes

* **The functions.**  The Core samples two functions of the sites at the first ends of the bonds,
  and so do we.  It takes the smoothed indicators of neighbourhoods of `𝒲₂`; the identity uses
  their values only (`Label.IsChainCut`), and the smoothing belongs to the estimates of the source.
* **The current `J₁`** is that of `U_1` "on the support `𝒴`": upstream's `supportCurrent`, made of
  the plaquettes in `𝒴`.  It is read at the continuation `chainCutField` of `U_{1,2}`, which is
  `U_1` on `𝒴 ∩ W⁺`; the identity reads it on the bonds of `W`, whose plaquettes lie in `W⁺`.
* **The supports** are those of the identities of the chain (the remark after `def:chain-members`):
  `W` for the sequence of the label and `𝒴 ∩ W` for the outer part.
* **`Q_c` and `H_c`.**  The Core forms them at `(U_1, J_1)` and `G̃` at `U_{1,2}`.  Here `Q_c` is
  formed at any continuation of `U_1` to the torus.  The proof is at one configuration `U_{1,2}`; it
  gives the Core's identity because the two operators `Q_c` agree where `θ ≠ 1`
  (`Label.AreSmallOld.chainCutSource_eq`).  `H_c` is formed at `U_{1,2}`.  That this is the `H_c`
  of the Core, at `U_1`, is not stated: the proof uses only `H_c^*Q_c^* = I` at one configuration.
* **The operators exist** by `HasPairData`, at the numbers of the chain and a constant `c ≥ α₀`, the
  constant of (H3).  `U_{1,2}` is not critical for the sequence of the label.
* **`J₁` annihilates the kernel of `Q_c`** because `U_1` is critical on `𝒴 ∩ W` for the forms with
  values in `𝔤`.  The operators act on forms with values in `𝔤ᶜ`; the real and imaginary parts of
  the kernel lie in it since `Q_c` preserves the forms with values in `𝔤`, which upstream proves
  for small plaquettes only (`HasLieValuedAverages`, `exists_hasLieValuedAverages`).
* The source of the Core has the data `I_c^*J` with the lift `I_c` of `def:chain-fields` in the
  place of `H_c^*J₁`; the two agree at `U_{1,2}` (`Core/ChainLiftSource.lean`).
* The last sentence of `lem:cut-source`, on the third field of `eq:chain-fields`, is not stated
  here.

## References

* Core, `lem:cut-source`, `eq:cut-source`, `def:chain-fields`, `def:chain-members` and the remark
  after it, `lem:chain-sequences`, `eq:second-operators`.
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

open Lattices SeqDom SequenceIndex SequenceAverages SequenceOperators RetainedVariational WalkLocal
  SupportCont LatticePaths ConcretePairing PairConcrete BlockFormDirichlet

variable {N : ℕ}

/-! ### The current of a critical field on a support -/

/-- The plaquettes of the bond `(x, μ)` lie in a set which contains the sites within the distance
`2` of `x` (upstream's `current_stencil_in_ball`). -/
theorem six_plaqIn_of_forall_dinf_le {S : SeqDom} {Z : Set (Site (SequenceAverages.N0 S))}
    {x : Site (SequenceAverages.N0 S)} (hZ : ∀ z, Blocks.dinf z x ≤ 2 → z ∈ Z) (μ : Fin 4) :
    Six (PlaqIn Z) μ x := fun ν _ ↦ by
  have hball : {z | dist (S.ef z) (S.ef x) ≤ 2 * a0 S} ⊆ Z := fun z hz ↦ hZ z (by
    rw [Set.mem_ofPred_eq, WalkFamilies.dist_ef_eq] at hz
    exact_mod_cast le_of_mul_le_mul_right hz (a0_pos S))
  have hmem {y} (hy : y ∈ ({x, x - unit _ ν} : Finset _)) : PlaqIn Z ν μ y :=
    RetainedSmallField.plaqIn_mono S hball (RetainedGauge.current_stencil_in_ball x μ ν hy)
  exact ⟨hmem (by simp), hmem (by simp)⟩

namespace RetainedVariational

variable [NeZero N] {S : SeqDom} {G : GaugeGroup N} {hG : G.LieInput}
  {W : Set (Site (SequenceAverages.N0 S))} {U : Config N (SequenceAverages.N0 S)}

/-- **The current of a critical field on a support annihilates the kernel of the averages** (Core,
the proof of `lem:cut-source`): for a set `W` with upstream's collar, `⟨J_W(U), A⟩ = 0` for the
forms `A` with values in `𝔤ᶜ` and `Q(U)A = 0`. -/
theorem CriticalField.pairForm1_supportCurrent_eq_zero (hU : CriticalField S hG U)
    (hW : SupportCollar S W)
    (hQ : ∀ A : Form1 N (SequenceAverages.N0 S), (∀ i x, A i x ∈ G.lie) → ∀ c,
      Qseq S (fun _ ↦ True) (fun V : (Matrix (Fin N) (Fin N) ℂ)ˣ ↦
        LogM (V : Matrix (Fin N) (Fin N) ℂ)) U A c ∈ G.lie)
    {A : Form1 N (SequenceAverages.N0 S)} (hA : ∀ i x, A i x ∈ G.lieC)
    (hQA : Qseq S (fun _ ↦ True) (fun V : (Matrix (Fin N) (Fin N) ℂ)ˣ ↦
      LogM (V : Matrix (Fin N) (Fin N) ℂ)) U A = 0) :
    pairForm1 (aC S) (supportCurrent S hG W U) A = 0 := by
  rw [pairForm1_symm]
  refine retained_critical_complex_kernel U _ hQ (fun B hB hQB ↦ ?_) A hA hQA
  refine Eq.trans ?_ (hU B hB hQB)
  rw [pairForm1_apply', pairForm1_apply']
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [wpair_apply]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  by_cases h : (i, x) ∈ supportInteriorBonds S
  · rw [supportCurrent_eq_at_star S hG W U i x (support_active_current_inside S hW i x h)]
  · rw [← support_Qseq_exterior S U B i x h, hQB]
    simp [ntr]

end RetainedVariational

namespace WilsonLoop

/-- `HasPairData` on a set `Z` of sites which is that of a support. -/
theorem HasPairData.of_sites_eq {G : GaugeGroup N} [NeZero N] {hG : G.LieInput}
    {L eM₁ R₂ R₁ : ℕ} {c : ℝ} (hP : HasPairData hG L eM₁ R₂ R₁ c) {S : Scales} {e : ℕ}
    {he : e ≤ S.mT} {R : ℕ} [NeZero R] {D : DomainSeq S e he R} (hD : D.FitsBlock L eM₁ R₂)
    {heM₁ : eM₁ ≤ S.mT + S.k} (W : D.Support eM₁ heM₁ R₂) {Z : Finset (Site S.size)}
    (hZ : W.sites = Z) {U : GField G S.size} {𝒩 : Set (Site (SequenceAverages.N0 D.toSeqDom))}
    {α₀ : ℝ} (hα₀ : 0 ≤ α₀) (hα₀c : α₀ ≤ c)
    (h𝒩 : RetainedBaseNeighbourhood D.toSeqDom eM₁ R₁ (S.toTorus Z) 𝒩)
    (hU : RetainedBaseFieldBounds (S := D.toSeqDom) hG 𝒩 (U.toConfig.cast D.size_eq_N0) α₀) :
    RetainedNestedDirichletPairData (S := D.toSeqDom) hG (S.toTorus Z)
      (U.toConfig.cast D.size_eq_N0)
      (current (aC D.toSeqDom) hG (U.toConfig.cast D.size_eq_N0)) := by
  subst hZ
  exact hP D hD heM₁ W U 𝒩 α₀ hα₀ hα₀c h𝒩 hU

/-! ### The bonds of the layers as bonds between sites -/

/-- `M_c ≥ L`: the numbers of the minimal sequences have `L R₂ M₁ ≤ M_c` (Core, `def:constants`). -/
theorem BoundaryParams.IsOfMinimiser.one_le_eMc [NeZero N] {G : GaugeGroup N}
    [CompactSpace G.carrier] {C : CubeSystem} {𝔟 : BoundaryParams C G}
    {K : MinimiserConstants G 𝔟.r C.L} (h : 𝔟.IsOfMinimiser K) (hL : 28 ≤ C.L) (hR₂ : 5 < K.R₂) :
    1 ≤ 𝔟.eMc := by
  have hMc := h.L_mul_R₂_mul_M₁_le
  by_contra! h0
  rw [Nat.lt_one_iff.1 h0, pow_zero] at hMc
  have := Nat.mul_le_mul (Nat.mul_le_mul hL hR₂.le) K.M₁_pos
  omega

namespace DomainSeq

variable {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R] (D : DomainSeq S e he R)

/-- The first end `c₋` of a bond of the layers of `D.toSeqDom`, as a site of `T^{(0)}`. -/
def lbondCentre (c : LBond D.toSeqDom) : Site S.size :=
  (S.cells c.scale c.2.1).centre (D.lbondSite c)

/-- The second end `c₊` of a bond of the layers, as a point of the torus. -/
theorem emb_centre_lbondSite_add_unit (c : LBond D.toSeqDom) :
    S.emb ((S.cells c.scale c.2.1).centre (D.lbondSite c + unit _ c.1.2.2)) =
      D.toSeqDom.bend c.scale c.1.2.1 c.1.2.2 :=
  (Scales.emb_centre_add_unit c.2.1 _ _).trans (congrArg (· + _) (D.emb_centre_lbondSite c))

variable {D}

/-- The sites in the blocks of the ends of a bond of a layer, as sites of `T^{(0)}`. -/
theorem mem_bondCells_of_mem_blocks {c : LBond D.toSeqDom}
    {x : Site (SequenceAverages.N0 D.toSeqDom)}
    (hx : D.toSeqDom.ef x ∈ D.toSeqDom.blocks c.1.1 c.1.2.1 c.1.2.2) :
    x.cast D.size_eq_N0.symm ∈ S.bondCells c.2.1 (c.1.2.2, D.lbondSite c) := by
  have key {y : Site (S.cellNum c.scale)}
      (h : D.toSeqDom.ef x ∈ D.toSeqDom.Δy (c.scale, S.emb ((S.cells c.scale c.2.1).centre y))) :
      (S.cells c.scale c.2.1).cubeOf (x.cast D.size_eq_N0.symm) = y := by
    have h := (D.toSeqDom.mem_Δy.1 h).1
    rw [D.ef_eq_emb] at h
    exact CubeGrid.mem_sites.1 ((Scales.emb_mem_cell_centre_iff _).1 h)
  refine Scales.mem_bondCells.2 (hx.imp (fun h ↦ key ?_) fun h ↦ key ?_)
  · rwa [D.emb_centre_lbondSite c]
  · exact (D.emb_centre_lbondSite_add_unit c).symm ▸ h

/-- A bond of a layer has no end in the next domain of another sequence `D₀`, if its ends lie there
in the next domain of its own sequence only. -/
theorem hasNoEndAbove_of_forall {e₀ : ℕ} {he₀ : e₀ ≤ S.mT} {R₀ : ℕ} [NeZero R₀]
    {D₀ : DomainSeq S e₀ he₀ R₀} {c : LBond D.toSeqDom}
    (h : ∀ y, y = D.lbondSite c ∨ y = D.lbondSite c + unit _ c.1.2.2 →
      (S.cells c.scale c.2.1).centre y ∈ D₀.Ω (c.scale + 1) →
        (S.cells c.scale c.2.1).centre y ∈ D.Ω (c.scale + 1)) :
    HasNoEndAbove D₀.toSeqDom c.1 := by
  have hb := (D.mem_layerBonds).1 (D.mem_layerBonds_lbondSite c)
  refine ⟨fun h₀ ↦ hb.2.1 (h _ (Or.inl rfl) (D₀.emb_mem_toSeqDom_Ω.1 ?_)),
    fun h₀ ↦ hb.2.2 (h _ (Or.inr rfl) (D₀.emb_mem_toSeqDom_Ω.1 ?_))⟩
  · rw [D.emb_centre_lbondSite c]
    exact h₀
  · rw [show S.emb _ = _ from D.emb_centre_lbondSite_add_unit c]
    refine cast (congrArg (· ∈ D₀.toSeqDom.Ω (c.scale + 1)) ?_) h₀
    refine congrArg (c.1.2.1 + ·) (funext fun ν ↦ ?_)
    exact (Pi.single_apply _ _ _).symm

end DomainSeq

namespace Label

variable {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : OperationParams}
  {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)}

/-! ### The functions `θ` and `θ₁` -/

variable (ℓ P 𝒳) in
/-- **The values of the functions `θ`, `θ₁` of the chain** (Core, `def:chain-fields`), as functions
of the sites: with `h` the order of the old sequence, `θ = 1` within `5M_c a_h` of `𝒲₂` and `θ = 0`
beyond `6M_c a_h`; `θ₁ = 1` within `7M_c a_h` and `θ₁ = 0` beyond `8M_c a_h`. -/
structure IsChainCut (eMc : ℕ) (θ θ₁ : Site C.size → ℝ) : Prop where
  /-- `θ = 1` within `5M_c a_h` of `𝒲₂`. -/
  eq_one : ∀ x ∈ siteNbhd (ℓ.chainNbhd P 𝒳 2) (5 * (C.L ^ eMc * C.L ^ P.oldOrder n)), θ x = 1
  /-- `θ = 0` beyond `6M_c a_h` of `𝒲₂`. -/
  eq_zero : ∀ x ∉ siteNbhd (ℓ.chainNbhd P 𝒳 2) (6 * (C.L ^ eMc * C.L ^ P.oldOrder n)), θ x = 0
  /-- `θ₁ = 1` within `7M_c a_h` of `𝒲₂`. -/
  eq_one' : ∀ x ∈ siteNbhd (ℓ.chainNbhd P 𝒳 2) (7 * (C.L ^ eMc * C.L ^ P.oldOrder n)), θ₁ x = 1
  /-- `θ₁ = 0` beyond `8M_c a_h` of `𝒲₂`. -/
  eq_zero' : ∀ x ∉ siteNbhd (ℓ.chainNbhd P 𝒳 2) (8 * (C.L ^ eMc * C.L ^ P.oldOrder n)), θ₁ x = 0

variable (ℓ P 𝒳) in
/-- **The functions of `def:chain-fields` exist** (Core, the proof of `lem:cut-source`): the
indicators of the neighbourhoods. -/
theorem exists_isChainCut (eMc : ℕ) : ∃ θ θ₁, ℓ.IsChainCut P 𝒳 eMc θ θ₁ := by
  classical
  set A := ℓ.chainNbhd P 𝒳 2
  set ρ := C.L ^ eMc * C.L ^ P.oldOrder n
  exact ⟨fun x ↦ if x ∈ siteNbhd A (5 * ρ) then 1 else 0,
    fun x ↦ if x ∈ siteNbhd A (7 * ρ) then 1 else 0,
    { eq_one := fun x hx ↦ ite_eq_left hx
      eq_zero := fun x hx ↦ ite_eq_right fun h ↦ hx (siteNbhd_mono subset_rfl (by omega) h)
      eq_one' := fun x hx ↦ ite_eq_left hx
      eq_zero' := fun x hx ↦ ite_eq_right fun h ↦ hx (siteNbhd_mono subset_rfl (by omega) h) }⟩

namespace AreSmallOld

variable (h𝒳 : ℓ.AreSmallOld P 𝒳) {eMc M₁ : ℕ} (hL : 28 ≤ C.L) (hM₁ : M₁ ≤ C.L ^ eMc)
  (heMc : eMc + 2 ≤ C.eM)
include h𝒳 hL

/-! ### The outer part away from the cut -/

/-- **Beyond `4M_c a_h` of `𝒲₂` the outer part of the cut sequence has the domains of the old
sequence** (Core, the proof of `lem:cut-source`, by `eq:cut-sequence` and the remark after
`def:minimal-sequence`). -/
theorem mem_chainOuterSeq_Ω_iff_of_notMem_siteNbhd {x : Site C.size}
    (hx : x ∉ siteNbhd (ℓ.chainNbhd P 𝒳 2) (4 * (C.L ^ eMc * C.L ^ P.oldOrder n))) (j : ℕ) :
    x ∈ (h𝒳.chainOuterSeq hL M₁ hM₁ heMc).Ω j ↔ x ∈ ℓ.chainOldΩ P 𝒳 j := by
  rw [h𝒳.mem_chainOuterSeq_Ω_iff_mem_chainCutSeq_Ω hL hM₁ heMc
    (mem_compl.2 fun h ↦ hx (subset_siteNbhd _ _ h)), chainCutSeq_Ω]
  refine ⟨fun h ↦ chainCutΩ_subset_chainOldΩ j h, fun h ↦ ?_⟩
  rcases le_or_gt j (P.oldOrder n) with hj | hj
  swap
  · rwa [chainCutΩ_of_gt hj]
  refine mem_chainCutΩ_of_distGE hM₁ (by omega) hj h (Or.inl fun w hw z hz ↦ ?_)
  obtain ⟨X, hX, -⟩ := mem_chainNbhd.1 hw
  obtain ⟨m, hm⟩ : ∃ m, P.oldOrder n = m + 1 :=
    ⟨_, (Nat.sub_add_cancel (h𝒳 X hX).isActive.one_le_oldOrder).symm⟩
  have hd : 4 * (C.L ^ eMc * C.L ^ P.oldOrder n) < Blocks.dinf x w := by
    by_contra! hd
    exact hx (mem_siteNbhd.2 ⟨w, hw, hd⟩)
  rw [mem_singleton.1 hz, Blocks.dinf_comm]
  refine le_trans ?_ (Nat.le_sub_one_of_lt hd)
  rw [Scales.minimalDepthBound, hm, Nat.add_sub_cancel, pow_succ]
  calc 2 * (27 + C.L) * C.L ^ eMc * C.L ^ m ≤ 4 * C.L * C.L ^ eMc * C.L ^ m :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
    _ = _ := by ring

/-- **Above the order `h` the old sequence is far from `𝒲₂`** (Core, `eq:separation`): its domain
of the order `j > h` is at a distance greater than `M a_{j-1}`. -/
theorem distGE_chainNbhd_chainOldΩ_of_lt {j : ℕ} (hj : P.oldOrder n < j) :
    DistGE (C.M * C.L ^ (j - 1)) (ℓ.chainNbhd P 𝒳 2) (ℓ.chainOldΩ P 𝒳 j) := by
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  rcases (Nat.lt_succ_iff.1 hj).eq_or_lt with rfl | hi
  · refine h𝒳.distGE_chainNbhd_chainOldΩ.mono ?_ subset_rfl subset_rfl
    exact Nat.mul_le_mul (Nat.le_mul_of_pos_right _ (pow_pos C.L_pos _))
      (Nat.pow_le_pow_right C.L_pos (Nat.le_succ _))
  rcases lt_or_ge i C.k with hik | hik
  · refine (h𝒳.distGE_chainOldΩ hL (by omega) hik).mono ?_
      (fun w hw ↦ mem_compl.2 fun h ↦ ?_) subset_rfl
    · rw [mul_assoc]
      exact (Nat.le_mul_of_pos_left _ (by norm_num)).trans (Nat.le_succ _)
    · exact mem_compl.1 (h𝒳.chainOldΩ_subset_chainOuterRegion hL hi h) hw
  · rw [chainOldΩ_of_gt (by have := ℓ.ord_le; omega)]
    exact distGE_empty_right _ _

/-- **The bonds of the layers above the order `h` are far from `𝒲₂`** (Core, `eq:separation`): the
blocks of a bond of a layer `j > h` of the outer part lie beyond `9M_c a_h` of `𝒲₂`. -/
theorem notMem_siteNbhd_of_mem_bondCells_of_oldOrder_lt {j : ℕ} {hj : j ≤ C.k}
    {b : Fin 4 × Site (C.cellNum j)}
    (hb : b ∈ (h𝒳.chainOuterSeq hL M₁ hM₁ heMc).layerBonds j hj) (hjh : P.oldOrder n < j)
    {x : Site C.size} (hx : x ∈ C.bondCells hj b) :
    x ∉ siteNbhd (ℓ.chainNbhd P 𝒳 2) (9 * (C.L ^ eMc * C.L ^ P.oldOrder n)) := by
  intro hx'
  obtain ⟨w, hw, hxw⟩ := mem_siteNbhd.1 hx'
  have hL₀ := C.L_pos
  obtain ⟨y, hy, hyΩ⟩ : ∃ y, (y = b.2 ∨ y = b.2 + unit _ b.1) ∧
      (C.cells j hj).centre y ∈ ℓ.chainOldΩ P 𝒳 j := by
    have hsub := (h𝒳.chainOuterSeq_Ω_subset_chainCutSeq_Ω hL hM₁ heMc j).trans
      (chainCutΩ_subset_chainOldΩ j)
    exact ((DomainSeq.mem_layerBonds _).1 hb).1.elim (fun h ↦ ⟨_, Or.inl rfl, hsub h⟩)
      fun h ↦ ⟨_, Or.inr rfl, hsub h⟩
  have h₁ := h𝒳.distGE_chainNbhd_chainOldΩ_of_lt hL hjh w hw _ hyΩ
  have h₂ := Blocks.dinf_triangle w x ((C.cells j hj).centre y)
  rw [Blocks.dinf_comm w x] at h₂
  have h₃ := (C.dinf_centre_le_of_mem_bondCells hx hy).trans (by omega : _ ≤ 2 * C.L ^ j)
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  rw [Nat.add_sub_cancel] at h₁
  have h₄ : C.L ^ P.oldOrder n ≤ C.L ^ i := Nat.pow_le_pow_right hL₀ (by omega)
  have h₅ : C.L ^ eMc * C.L ^ 2 ≤ C.M := by
    rw [← pow_add]
    exact Nat.pow_le_pow_right hL₀ heMc
  have h₆ : C.L ^ eMc * C.L ^ 2 * C.L ^ i ≤ C.M * C.L ^ i := Nat.mul_le_mul_right _ h₅
  have h₇ : 0 < C.L ^ eMc * C.L ^ i := by positivity
  have h₈ : C.L ^ eMc * C.L ^ P.oldOrder n ≤ C.L ^ eMc * C.L ^ i := Nat.mul_le_mul_left _ h₄
  have h₉ : C.L ^ (i + 1) ≤ C.L * (C.L ^ eMc * C.L ^ i) := by
    rw [pow_succ, mul_comm]
    exact Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (by positivity))
  have h₁₀ : 28 * (C.L * (C.L ^ eMc * C.L ^ i)) ≤ C.L ^ eMc * C.L ^ 2 * C.L ^ i := by
    calc 28 * (C.L * (C.L ^ eMc * C.L ^ i)) ≤ C.L * (C.L * (C.L ^ eMc * C.L ^ i)) :=
          Nat.mul_le_mul_right _ hL
      _ = _ := by ring
  have h₁₁ : C.L ^ eMc * C.L ^ i ≤ C.L * (C.L ^ eMc * C.L ^ i) := Nat.le_mul_of_pos_left _ hL₀
  omega

/-- **The blocks of a bond with a point beyond `(m + 1)M_c a_h` of `𝒲₂` are beyond `m M_c a_h`**,
`m ≤ 6`, for a bond of a layer of the outer part (Core, `def:chain-fields`, for `m = 6` and the
first end of the bond). -/
theorem notMem_siteNbhd_of_mem_bondCells (he : 1 ≤ eMc) {j : ℕ} {hj : j ≤ C.k}
    {b : Fin 4 × Site (C.cellNum j)}
    (hb : b ∈ (h𝒳.chainOuterSeq hL M₁ hM₁ heMc).layerBonds j hj) {m : ℕ} (hm : m ≤ 6)
    {x y : Site C.size} (hy : y ∈ C.bondCells hj b)
    (h : y ∉ siteNbhd (ℓ.chainNbhd P 𝒳 2) ((m + 1) * (C.L ^ eMc * C.L ^ P.oldOrder n)))
    (hx : x ∈ C.bondCells hj b) :
    x ∉ siteNbhd (ℓ.chainNbhd P 𝒳 2) (m * (C.L ^ eMc * C.L ^ P.oldOrder n)) := by
  intro hx'
  obtain ⟨w, hw, hxw⟩ := mem_siteNbhd.1 hx'
  have hL₀ := C.L_pos
  have hMc : 4 ≤ C.L ^ eMc := (by omega : 4 ≤ C.L).trans (Nat.le_self_pow (by omega) _)
  have hblock {x : Site C.size} (hx : x ∈ C.bondCells hj b) {y : Site (C.cellNum j)}
      (hy : y = b.2 ∨ y = b.2 + unit _ b.1) :
      Blocks.dinf x ((C.cells j hj).centre y) ≤ 2 * C.L ^ j :=
    (C.dinf_centre_le_of_mem_bondCells hx hy).trans (by omega)
  rcases le_or_gt j (P.oldOrder n) with hjh | hjh
  · -- the blocks of a layer up to the order `h` are small
    refine h (mem_siteNbhd.2 ⟨w, hw, (Blocks.dinf_triangle _ x _).trans ?_⟩)
    have h₀ := hblock hx (Or.inl rfl)
    rw [Blocks.dinf_comm] at h₀
    have h₁ := (Blocks.dinf_triangle y ((C.cells j hj).centre b.2) x).trans
      (add_le_add (hblock hy (Or.inl rfl)) h₀)
    have h₂ : C.L ^ j ≤ C.L ^ P.oldOrder n := Nat.pow_le_pow_right hL₀ hjh
    have h₃ := Nat.mul_le_mul_right (C.L ^ P.oldOrder n) hMc
    rw [add_mul, one_mul]
    omega
  · -- the layers above `h` are far from `𝒲₂`
    exact h𝒳.notMem_siteNbhd_of_mem_bondCells_of_oldOrder_lt hL hM₁ heMc hb hjh hx
      (siteNbhd_mono subset_rfl (Nat.mul_le_mul_right _ (by omega)) hx')

end AreSmallOld

/-! ### The source at the cut of the chain -/

variable {G : GaugeGroup N} [CompactSpace G.carrier] [NeZero N] {𝔟 : BoundaryParams C G}
  {hL : 28 ≤ C.L}

/-- **The source at the cut of the chain** `θJ + (1 - θ)Q_c^*θ₁H_c^*J₁` (Core, `eq:cut-source`,
`eq:cut-source-identity`): `J` is the current of `U_{1,2}`, `Q_c` are the averages of the outer part
of the cut sequence at a gauge field `U₁`, `H_c` is its lift `H₀` with the Dirichlet domain `𝒴 ∩ W`,
and `J₁` is the current of `U_1` on the support `𝒴`.  The functions `θ`, `θ₁` of the sites are read
at the first ends of the bonds.

The Core forms `Q_c` and `H_c` at the pair `(U_1, J_1)`.  The argument `U₁` is a continuation of
`U_1` to the torus; the source depends on `U_1` only (`chainCutSource_eq`).  The lift `H_c` is
formed at `U_{1,2}`, which is immaterial: it enters only as a left inverse, `H_c^*Q_c^* = I`.  `J₁`
is read at `U_{1,2}` too, on the plaquettes in `𝒴`, where `U_{1,2}` is `U_1`. -/
def AreSmallOld.chainCutSource (h𝒳 : ℓ.AreSmallOld P 𝒳) (𝔟 : BoundaryParams C G) (hL : 28 ≤ C.L)
    (V W₀ : Data G C.toScales) (U₁ : GField G C.size) (θ θ₁ : Site C.size → ℝ) :
    Form1 N (SequenceAverages.N0
      outerSeq[h𝒳, hL, 𝔟].toSeqDom) :=
  let D := outerSeq[h𝒳, hL, 𝔟]
  let U := (h𝒳.chainCutField 𝔟 hL V W₀).toConfig.cast D.size_eq_N0
  cutSource D.toSeqDom (U₁.toConfig.cast D.size_eq_N0) (fun _ x ↦ θ (x.cast D.size_eq_N0.symm))
    (fun c ↦ θ₁ (D.lbondCentre c))
    (current (aC D.toSeqDom) 𝔟.hG U)
    (retainedNestedLayerTranspose
      (dirichletH0 (S := D.toSeqDom) 𝔟.hG (C.toTorus (ℓ.chainOuterRegion P 𝒳 ∩ ℓ.support)) U)
      (supportCurrent D.toSeqDom 𝔟.hG
        (Site.cast D.size_eq_N0 '' (ℓ.chainOuterRegion P 𝒳 : Set (Site C.size))) U))

/-- **The averages `Q_c` at `U_1` and at `U_{1,2}` agree where they matter** (Core, the proof of
`lem:cut-source`: "it is formed with the configuration on them, which is the same for `U_1` and
`U_{1,2}`"): the source at the cut is the same for every gauge field `U₁` which is `U_1` on the
bonds of `𝒴`, `U_{1,2}` among them.  A bond with `θ ≠ 1` is beyond `5M_c a_h` of `𝒲₂`, so the bonds
of the layers whose blocks contain it have their blocks beyond `4M_c a_h`, in `𝒴`. -/
theorem AreSmallOld.chainCutSource_eq (h𝒳 : ℓ.AreSmallOld P 𝒳) (he : 1 ≤ 𝔟.eMc)
    {V W₀ : Data G C.toScales} {θ θ₁ : Site C.size → ℝ} (hθ : ℓ.IsChainCut P 𝒳 𝔟.eMc θ θ₁)
    {U₁ : GField G C.size}
    (hU₁ : SupportField.restrict (ℓ.chainOuterRegion P 𝒳) U₁ = h𝒳.chainOuterMember 𝔟 hL V W₀) :
    h𝒳.chainCutSource 𝔟 hL V W₀ U₁ θ θ₁ =
      h𝒳.chainCutSource 𝔟 hL V W₀ (h𝒳.chainCutField 𝔟 hL V W₀) θ θ₁ := by
  refine cutSource_congr_config (fun i x hx c _ hxc j z hz ↦ ?_) _ _
  have hY {y : Site C.size} (hy : y ∈ C.bondCells c.2.1 (c.1.2.2, DomainSeq.lbondSite _ c)) :
      y ∈ ℓ.chainOuterRegion P 𝒳 := mem_compl.2 fun h ↦
    h𝒳.notMem_siteNbhd_of_mem_bondCells hL 𝔟.M₁_le 𝔟.eMc_add_two_le he
      (DomainSeq.mem_layerBonds_lbondSite _ c) (m := 4) (by norm_num)
      (DomainSeq.mem_bondCells_of_mem_blocks hxc.1) (fun h ↦ hx (hθ.eq_one _ h)) hy
      (subset_siteNbhd _ _ h)
  have hz₀ := hY (DomainSeq.mem_bondCells_of_mem_blocks hz.1)
  have hz₁ := hY (DomainSeq.mem_bondCells_of_mem_blocks (x := z + unit _ j)
    (by rw [SFBounds.ef_add_unit]; exact hz.2))
  rw [Site.cast_add_unit] at hz₁
  rw [Config.cast_apply_eq, Config.cast_apply_eq]
  exact congrArg Subtype.val (congrFun hU₁ ⟨(j, z.cast _), mem_bondsIn.2 ⟨hz₀, hz₁⟩⟩)

namespace RChoice.ChainHyp

variable {ρ : ℓ.RChoice} {hρ : ρ.TreatsSmallOld P} {K' : MinimiserConstants G 𝔟.r C.L}
  {Kd : BackgroundFieldNumbers} {K : CriticalExpansionNumbers} {ε₁ α₀ α₁ : ℝ}
  {V W₀ : Data G C.toScales} {VΛ Vn : GField G (C.cellNum n)} {B₃ : ℝ}
  (H : ρ.ChainHyp 𝔟 hL hρ K' Kd K ε₁ α₀ α₁ V W₀ VΛ Vn)
include H

/-- `U_{1,2}` lies in the set `𝔘(α₀)` of (H3) of every sequence whose domains lie in those of the
old sequence: it has the bounds `eq:base-setting` on `W⁺`. -/
theorem retainedBaseFieldBounds_chainCutField (hα₀ : 0 ≤ α₀) {e : ℕ} {he : e ≤ C.mT} {R : ℕ}
    [NeZero R] (D : DomainSeq C.toScales e he R)
    (hD : ∀ j, D.Ω j ⊆ ℓ.chainOldΩ P ρ.treated j) :
    RetainedBaseFieldBounds 𝔟.hG
      (Site.cast D.size_eq_N0 '' (ℓ.supportPlus : Set (Site C.size)))
      ((hρ.chainCutField 𝔟 hL V W₀).toConfig.cast D.size_eq_N0) α₀ := by
  refine (retainedBaseFieldBounds_iff_restrict_mem_regularFields hα₀ _).2 ?_
  rw [AreSmallOld.restrict_chainCutField]
  exact regularFields_subset_of_Ω_subset (D := hρ.chainOldSeq hL) hD H.chainCutMember_mem

/-- **The operators of the sequence of the label at the pair `(U_{1,2}, J(U_{1,2}))` exist** on the
Dirichlet domain `W` (Core, `thm:landau-operators`(i), `eq:second-operators`). -/
theorem retainedNestedDirichletPairData_label {PN : PropagatorNumbers C.L K'.R₂} {c : ℝ}
    (hP : HasPairData 𝔟.hG C.L K'.eM₁ K'.R₂ PN.R₁ c) (hα₀ : 0 ≤ α₀) (hα₀c : α₀ ≤ c) :
    RetainedNestedDirichletPairData (S := ℓ.toDomainSeq.toSeqDom) 𝔟.hG (C.toTorus ℓ.support)
      ((hρ.chainCutField 𝔟 hL V W₀).toConfig.cast ℓ.toDomainSeq.size_eq_N0)
      (current (aC ℓ.toDomainSeq.toSeqDom) 𝔟.hG
        ((hρ.chainCutField 𝔟 hL V W₀).toConfig.cast ℓ.toDomainSeq.size_eq_N0)) := by
  have h𝔟 := H.isOfMinimiser
  obtain ⟨W, hW⟩ := h𝔟.exists_support_toDomainSeq_eq_support ℓ
  exact hP.of_sites_eq (K'.fits_of_le rfl 𝔟.heMc h𝔟.R₂_mul_M₁_le (by norm_num) 𝔟.eMc_le_eM _)
    W hW hα₀ hα₀c (ℓ.retainedBaseNeighbourhood_supportPlus le_rfl ℓ.toDomainSeq
      (fun _ ↦ subset_rfl) PN
      (h𝔟.L_mul_R₂_mul_M₁_le.trans (Nat.pow_le_pow_right C.L_pos 𝔟.eMc_le_eM)) subset_rfl)
    (H.retainedBaseFieldBounds_chainCutField hα₀ _ hρ.Ω_subset_chainOldΩ)

/-- **The operators of the outer part of the cut sequence at the pair `(U_1, J_1)` exist** on the
Dirichlet domain `𝒴 ∩ W` (Core, the remark after `def:chain-members`). -/
theorem retainedNestedDirichletPairData_chainOuterSeq {PN : PropagatorNumbers C.L K'.R₂} {c : ℝ}
    (hP : HasPairData 𝔟.hG C.L K'.eM₁ K'.R₂ PN.R₁ c) (hα₀ : 0 ≤ α₀) (hα₀c : α₀ ≤ c) :
    RetainedNestedDirichletPairData
      (S := outerSeq[hρ, hL, 𝔟].toSeqDom) 𝔟.hG
      (C.toTorus (ℓ.chainOuterRegion P ρ.treated ∩ ℓ.support))
      ((hρ.chainCutField 𝔟 hL V W₀).toConfig.cast
        outerSeq[hρ, hL, 𝔟].size_eq_N0)
      (current (aC outerSeq[hρ, hL, 𝔟].toSeqDom) 𝔟.hG
        ((hρ.chainCutField 𝔟 hL V W₀).toConfig.cast
          outerSeq[hρ, hL, 𝔟].size_eq_N0)) := by
  have h𝔟 := H.isOfMinimiser
  have hRM := h𝔟.R₂_mul_M₁_le
  obtain ⟨W, hW⟩ := h𝔟.exists_support_toDomainSeq_eq_support ℓ
  exact hP.of_sites_eq (K'.fits_of_le rfl 𝔟.heMc hRM (by norm_num) le_rfl _)
    (hρ.chainOuterInterSupport hL 𝔟.M₁_le 𝔟.eMc_add_two_le (h𝔟.M₁_eq ▸ K'.M₁_pos) h𝔟.eM₁_le_eM
      hRM W) (congrArg (ℓ.chainOuterRegion P ρ.treated ∩ ·) hW) hα₀ hα₀c
    (hρ.retainedBaseNeighbourhood_chainOuterSeq_supportPlus hL _ _ PN h𝔟.L_mul_R₂_mul_M₁_le)
    (H.retainedBaseFieldBounds_chainCutField hα₀ _ fun j ↦
      (hρ.chainOuterSeq_Ω_subset_chainCutSeq_Ω hL _ _ j).trans (chainCutΩ_subset_chainOldΩ j))

/-- **`U_1` is critical for the outer part of the cut sequence on the support `𝒴`** (Core, the proof
of `lem:cut-source`, by that of `prop:chain-identities`(i)): its current `J_1` annihilates the forms
with values in `𝔤ᶜ` and `Q_cA = 0`.  The reality of `Q_c` is `HasLieValuedAverages`. -/
theorem pairForm1_supportCurrent_chainOuterRegion {c : ℝ}
    (hQ : HasLieValuedAverages 𝔟.hG C.L c) (hR₂ : 5 < K'.R₂) (hα₀ : 0 ≤ α₀) (hα₀c : α₀ ≤ c)
    (HUc : cutSeq[hρ, hL, 𝔟].MinimiserUniquenessHyp 𝔟.hr
      ℓ.supportPlus 𝔟.hG 𝔟.a₀v 𝔟.a₁v B₃)
    (HU : outerSeq[hρ, hL, 𝔟].MinimiserUniquenessHyp 𝔟.hr
      (ℓ.chainOuterRegion P ρ.treated ∩ ℓ.support) 𝔟.hG 𝔟.a₀v 𝔟.a₁v B₃)
    {A : Form1 N (SequenceAverages.N0
      outerSeq[hρ, hL, 𝔟].toSeqDom)} (hA : ∀ i x, A i x ∈ G.lieC)
    (hQA : Qseq outerSeq[hρ, hL, 𝔟].toSeqDom (fun _ ↦ True)
      (fun V : (Matrix (Fin N) (Fin N) ℂ)ˣ ↦ LogM (V : Matrix (Fin N) (Fin N) ℂ))
      ((hρ.chainCutField 𝔟 hL V W₀).toConfig.cast
        outerSeq[hρ, hL, 𝔟].size_eq_N0) A = 0) :
    pairForm1 (aC outerSeq[hρ, hL, 𝔟].toSeqDom)
      (supportCurrent outerSeq[hρ, hL, 𝔟].toSeqDom 𝔟.hG
        (Site.cast outerSeq[hρ, hL, 𝔟].size_eq_N0 ''
          (ℓ.chainOuterRegion P ρ.treated : Set (Site C.size)))
        ((hρ.chainCutField 𝔟 hL V W₀).toConfig.cast
          outerSeq[hρ, hL, 𝔟].size_eq_N0)) A = 0 := by
  have h𝔟 := H.isOfMinimiser
  have hRM := h𝔟.R₂_mul_M₁_le
  have hcol := H.hasCollar_chainOuterInter
  have hcrit := (HU.minimalOrbit.isCritical_of_isMinimal H.ε₁_pos.le H.ε₁_le_a₁v
    H.isRegularData_chainCutData_chainOuter (H.isMinimal_restrict_chainCutMember HUc HU)).2
  rw [SupportField.toSupported_restrict] at hcrit
  refine CriticalField.pairForm1_supportCurrent_eq_zero
    ((retained_support_critical_iff _ 𝔟.hG _ (DomainSeq.supportCollar_iff.2 hcol) HU.two_mul_L_le
      _).2 hcrit) (DomainSeq.supportCollar_iff.2 (hcol.mono inter_subset_left)) ?_ hA hQA
  obtain ⟨W, hW⟩ := h𝔟.exists_support_toDomainSeq_eq_support ℓ
  set Y := hρ.chainOuterInterSupport hL 𝔟.M₁_le 𝔟.eMc_add_two_le (h𝔟.M₁_eq ▸ K'.M₁_pos)
    h𝔟.eM₁_le_eM hRM W
  have hb := H.retainedBaseFieldBounds_chainCutField hα₀
    outerSeq[hρ, hL, 𝔟] fun j ↦
      (hρ.chainOuterSeq_Ω_subset_chainCutSeq_Ω hL _ _ j).trans (chainCutΩ_subset_chainOldΩ j)
  refine hQ _ rfl (K'.fits_of_le rfl 𝔟.heMc hRM (by norm_num) le_rfl
    outerSeq[hρ, hL, 𝔟]).four_mul_L_le _ (Y.isWide hR₂) _
    (fun i x ↦ ?_) α₀ hα₀ hα₀c ?_
  · rw [← GField.toConfig_cast]
    exact ((hρ.chainCutField 𝔟 hL V W₀).cast _ i x).2
  · rw [DomainSeq.ef_preimage_toTorus]
    refine RetainedSmallField.retainedBaseFieldBounds_subset (Set.image_mono (f := Site.cast _)
      fun x hx ↦ ?_) hb
    exact ℓ.support_subset_supportPlus (hW ▸ (Finset.mem_inter.1 hx).2)

/-- **The support `𝒴 ∩ W` of the outer part is wide** (upstream's condition on a Dirichlet domain):
it is a support of the outer part of the cut sequence, for the numbers of `thm:minimiser`. -/
theorem isWide_chainOuterInter (hR₂ : 5 < K'.R₂) :
    SeqDom.IsWide outerSeq[hρ, hL, 𝔟].toSeqDom
      (C.toTorus (ℓ.chainOuterRegion P ρ.treated ∩ ℓ.support)) := by
  have h𝔟 := H.isOfMinimiser
  obtain ⟨W, hW⟩ := h𝔟.exists_support_toDomainSeq_eq_support ℓ
  rw [← hW]
  exact (hρ.chainOuterInterSupport hL 𝔟.M₁_le 𝔟.eMc_add_two_le (h𝔟.M₁_eq ▸ K'.M₁_pos)
    h𝔟.eM₁_le_eM h𝔟.R₂_mul_M₁_le W).isWide hR₂

/-- **`lem:cut-source`, `eq:cut-source-identity`** (Core): under the hypotheses of the chain, the
operator `G̃` of `eq:second-operators` of the sequence of the label at the pair
`(U_{1,2}, J(U_{1,2}))` satisfies `G̃J(U_{1,2}) = G̃(θJ(U_{1,2}) + (1 - θ)Q_c^*θ₁H_c^*J₁)`, for
functions `θ`, `θ₁` with the values of `def:chain-fields`, and `Q_c` formed at any continuation `U₁`
of `U_1` to the torus (`chainCutSource`).  The operators exist at the constant `α₀`
of (H3) if `α₀ ≤ c` (`HasPairData`, `exists_hasPairData`), and `thm:minimiser` holds for the members
of the chain (`BoundaryParams.IsOfMinimiser.minimiserHyp_chainCutSeq`, `…_chainOuterSeq`).

The source of the Core, with the lift `I_c`, is this one at `U_{1,2}`
(`RChoice.ChainHyp.retainedSecondProjectedGreen_chainLiftSource`). -/
theorem retainedSecondProjectedGreen_chainCutSource {PN : PropagatorNumbers C.L K'.R₂} {c : ℝ}
    (hP : HasPairData 𝔟.hG C.L K'.eM₁ K'.R₂ PN.R₁ c) (hQ : HasLieValuedAverages 𝔟.hG C.L c)
    (hα₀ : 0 ≤ α₀) (hα₀c : α₀ ≤ c)
    (HUc : cutSeq[hρ, hL, 𝔟].MinimiserUniquenessHyp 𝔟.hr
      ℓ.supportPlus 𝔟.hG 𝔟.a₀v 𝔟.a₁v B₃)
    (HU : outerSeq[hρ, hL, 𝔟].MinimiserUniquenessHyp 𝔟.hr
      (ℓ.chainOuterRegion P ρ.treated ∩ ℓ.support) 𝔟.hG 𝔟.a₀v 𝔟.a₁v B₃)
    {θ θ₁ : Site C.size → ℝ} (hθ : ℓ.IsChainCut P ρ.treated 𝔟.eMc θ θ₁) {U₁ : GField G C.size}
    (hU₁ : SupportField.restrict (ℓ.chainOuterRegion P ρ.treated) U₁ =
      hρ.chainOuterMember 𝔟 hL V W₀) :
    retainedSecondProjectedGreen (S := ℓ.toDomainSeq.toSeqDom) 𝔟.hG (C.toTorus ℓ.support)
        ((hρ.chainCutField 𝔟 hL V W₀).toConfig.cast ℓ.toDomainSeq.size_eq_N0)
        (current (aC ℓ.toDomainSeq.toSeqDom) 𝔟.hG
          ((hρ.chainCutField 𝔟 hL V W₀).toConfig.cast ℓ.toDomainSeq.size_eq_N0))
        (current (aC ℓ.toDomainSeq.toSeqDom) 𝔟.hG
          ((hρ.chainCutField 𝔟 hL V W₀).toConfig.cast ℓ.toDomainSeq.size_eq_N0)) =
      retainedSecondProjectedGreen (S := ℓ.toDomainSeq.toSeqDom) 𝔟.hG (C.toTorus ℓ.support)
        ((hρ.chainCutField 𝔟 hL V W₀).toConfig.cast ℓ.toDomainSeq.size_eq_N0)
        (current (aC ℓ.toDomainSeq.toSeqDom) 𝔟.hG
          ((hρ.chainCutField 𝔟 hL V W₀).toConfig.cast ℓ.toDomainSeq.size_eq_N0))
        (hρ.chainCutSource 𝔟 hL V W₀ U₁ θ θ₁) := by
  have h𝔟 := H.isOfMinimiser
  have hR₂ : 5 < K'.R₂ := by have := PN.collar_add_six_le_R₂; omega
  have he := h𝔟.one_le_eMc hL hR₂
  rw [hρ.chainCutSource_eq he hθ hU₁]
  obtain ⟨W, hW⟩ := h𝔟.exists_support_toDomainSeq_eq_support ℓ
  have hfit := K'.fits_of_le rfl 𝔟.heMc h𝔟.R₂_mul_M₁_le (by norm_num) 𝔟.eMc_le_eM ℓ.toDomainSeq
  refine DomainSeq.retainedSecondProjectedGreen_cutSource (D := ℓ.toDomainSeq)
    (D' := outerSeq[hρ, hL, 𝔟])
    (H.retainedNestedDirichletPairData_label hP hα₀ hα₀c) (hW ▸ W.isWide hR₂)
    (by have := hfit.four_mul_L_le; omega)
    (H.retainedNestedDirichletPairData_chainOuterSeq hP hα₀ hα₀c) (H.isWide_chainOuterInter hR₂)
    HU.two_mul_L_le (fun A hA hQA ↦ H.pairForm1_supportCurrent_chainOuterRegion hQ hR₂ hα₀ hα₀c
      HUc HU (fun i x ↦ hA ▸ QLieC.piF1_mem _ _ _ _ _) hQA) (fun i x hx hx1 ↦ ?_)
    fun c hc ↦ ?_
  · -- `θ ≠ 1` only beyond `5M_c a_h` of `𝒲₂`, where the two currents agree
    have hfar := fun h ↦ hx1 (hθ.eq_one _ h)
    have hY (z : Site (SequenceAverages.N0 ℓ.toDomainSeq.toSeqDom)) (hz : Blocks.dinf z x ≤ 2) :
        z.cast ℓ.toDomainSeq.size_eq_N0.symm ∈ ℓ.chainOuterRegion P ρ.treated := by
      refine mem_compl.2 fun h ↦ hfar (mem_siteNbhd.2 ⟨_, h, ?_⟩)
      have hpos : 0 < C.L ^ 𝔟.eMc * C.L ^ P.oldOrder n := by have := C.L_pos; positivity
      refine (Blocks.dinf_cast _ x z).trans_le ?_
      rw [Blocks.dinf_comm]
      omega
    have hsupp : x ∈ bondsOf (Site.cast ℓ.toDomainSeq.size_eq_N0 ''
        (ℓ.support : Set (Site C.size))) i := by
      rwa [← DomainSeq.ef_preimage_toTorus]
    refine ⟨?_, (supportCurrent_eq_at_star _ 𝔟.hG _ _ i x
      (six_plaqIn_of_forall_dinf_le (fun z hz ↦ Site.mem_image_cast.2 (hY z hz)) i)).symm⟩
    rw [DomainSeq.ef_preimage_toTorus]
    refine ⟨Site.mem_image_cast.2 (Finset.mem_coe.2 (Finset.mem_inter.2 ⟨hY x ?_,
      Site.mem_image_cast.1 hsupp.1⟩)), Site.mem_image_cast.2 (Finset.mem_coe.2
        (Finset.mem_inter.2 ⟨hY _ ?_, Site.mem_image_cast.1 hsupp.2⟩))⟩
    · rw [RetainedUnit.dinf_self_zero]
      omega
    · exact (dinf_add_unit x i).trans (by norm_num)
  · -- `θ₁ ≠ 1` only beyond `7M_c a_h` of `𝒲₂`
    have hfar {y : Site C.size}
        (hy : y ∈ C.bondCells c.2.1 (c.1.2.2, DomainSeq.lbondSite _ c)) :=
      hρ.notMem_siteNbhd_of_mem_bondCells hL 𝔟.M₁_le 𝔟.eMc_add_two_le he
        (DomainSeq.mem_layerBonds_lbondSite _ c) le_rfl (C.centre_mem_bondCells_left _ _)
        (fun h ↦ hc (hθ.eq_one' _ h)) hy
    refine ⟨DomainSeq.hasNoEndAbove_of_forall fun y hy hyΩ ↦ ?_, fun i x hx ↦
      hθ.eq_zero _ (hfar (DomainSeq.mem_bondCells_of_mem_blocks hx.1))⟩
    refine (hρ.mem_chainOuterSeq_Ω_iff_of_notMem_siteNbhd hL _ _ (fun h ↦ hfar (y := _) ?_
      (siteNbhd_mono subset_rfl (by omega) h)) _).2 (hρ.Ω_subset_chainOldΩ _ hyΩ)
    exact hy.elim (fun h ↦ h ▸ C.centre_mem_bondCells_left _ _)
      fun h ↦ h ▸ C.centre_mem_bondCells_right _ _

end RChoice.ChainHyp

end Label

end WilsonLoop

end CoreLean
