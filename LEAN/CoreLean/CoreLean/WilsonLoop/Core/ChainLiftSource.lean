module

public import CoreLean.WilsonLoop.Core.BondLiftAdjoint
public import CoreLean.WilsonLoop.Core.ChainCutSource
public import CoreLean.WilsonLoop.Core.ChainSupports

/-!
# The source of the third field of the chain, with the lift `I_c`

The source of the third field of the chain (Core, `eq:cut-source`) is `θJ + (1 - θ)Q_c^*θ₁μ`, where
`μ(c) = I_c^*J` on the bonds `c` of the layer `h` near the distances of `def:chain-fields` from
`𝒲₂`, and `μ = 0` elsewhere.  `Core/ChainCutSource.lean` proves `lem:cut-source` for the data
`μ = H_c^*J₁`.  This file proves that the two sources are the same at `U_{1,2}`, and so
`eq:cut-source-identity` for the source as the Core defines it.

## Main definitions

* `CoreLean.SequenceOperators.liftSource`: `θJ + (1 - θ)Q^*θ₁μ` with `μ(c) = I_c^*J` on a set of
  bonds.
* `CoreLean.WilsonLoop.Label.liftBonds`: the contributing bonds.
* `CoreLean.WilsonLoop.Label.AreSmallOld.chainLiftSource`: the source `eq:cut-source` in the chain.

## Main statements

In the namespace `CoreLean.WilsonLoop.Label`:
* `AreSmallOld.siteNbhd_chainNbhd_subset_chainNbhd`, `.siteNbhd_chainNbhd_subset_treatedRegion`:
  the sites within `9M_c a_h` of `𝒲₂` lie in `𝒲₃`, and in the treated components.
* `AreSmallOld.eq_oldOrder_of_mem_layerBonds`: between the distances `4M_c a_h` and `9M_c a_h` of
  `𝒲₂` the bonds of the layers of the outer part belong to the layer `h`.
* `AreSmallOld.mem_and_notMem_siteNbhd_of_mem_liftBonds`, `.bondCells_subset_of_mem_liftBonds`:
  the blocks of the contributing bonds lie between these distances, and in `𝒴 ∩ W`.
* `AreSmallOld.notMem_blocks_of_mem_liftBonds`: no bond of a coarser layer has a contributing bond
  in or between its blocks, which is the condition of `SequenceOperators.HasBondLift`.
* `AreSmallOld.mem_liftBonds_of_ne`: the other bonds of the layers do not contribute.
* `RChoice.ChainHyp.bondLiftAdjoint_eq`: **`I_c^*J = (H_c^*J₁)(c)`** on the contributing bonds.
* `RChoice.ChainHyp.retainedSecondProjectedGreen_chainLiftSource`: **`eq:cut-source-identity` for
  the source `eq:cut-source`**.

## Implementation notes

* **The pair.**  The Core forms the source at a pair, with a second entry `𝐉` and the current `J_𝖢`
  of its configuration.  Here both are the current of `U_{1,2}`, as at the new background and at the
  parameters one.
* **The adjoint** `I_c^*` is the one for the functions with values in `𝔤ᶜ`
  (`SequenceOperators.bondLiftAdjoint`).
* **The distances** of the contributing bonds are `9/2 M_c a_h` and `17/2 M_c a_h`, those of the
  Core, rounded down to integers.
* The conclusion for the fixed point, the last sentence of `lem:cut-source`, is not stated here.

## References

* Core, `def:chain-fields`, `eq:cut-source`, `lem:cut-source`, `def:treated-components`(iii),
  `eq:separation`.
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

open Lattices SeqDom SequenceIndex SequenceAverages SequenceOperators RetainedVariational WalkLocal
  SupportCont LatticePaths ConcretePairing PairConcrete BlockFormDirichlet

variable {N : ℕ}

namespace WilsonLoop

/-- The sites in the blocks of a bond of a layer `j ≤ h` are within `M_c a_h / 2` of its first
end. -/
theorem Scales.dinf_centre_le_half_of_mem_bondCells {S : Scales} (hL : 4 ≤ S.L) {eMc : ℕ}
    (he : 1 ≤ eMc) {j h : ℕ} (hjh : j ≤ h) {hj : j ≤ S.k} {b : Fin 4 × Site (S.cellNum j)}
    {x : Site S.size} (hx : x ∈ S.bondCells hj b) :
    Blocks.dinf x ((S.cells j hj).centre b.2) ≤ S.L ^ eMc * S.L ^ h / 2 := by
  have h₁ := S.dinf_centre_le_of_mem_bondCells hx (Or.inl rfl)
  have h₂ : S.L ^ j ≤ S.L ^ h := Nat.pow_le_pow_right S.L_pos hjh
  have h₃ : 4 * S.L ^ h ≤ S.L ^ eMc * S.L ^ h :=
    Nat.mul_le_mul_right _ (hL.trans (Nat.le_self_pow (by omega) S.L))
  omega

namespace Label

variable {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : OperationParams}
  {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)}
namespace AreSmallOld

variable (h𝒳 : ℓ.AreSmallOld P 𝒳) {eMc M₁ : ℕ} (hL : 28 ≤ C.L) (hM₁ : M₁ ≤ C.L ^ eMc)
  (heMc : eMc + 2 ≤ C.eM)
include h𝒳

include hL heMc in
/-- **The sites within `9M_c a_h` of `𝒲₂` lie in `𝒲₃`** (Core, `def:chain-fields`): `𝒲₃` contains
the cubes of `𝗋_{h+1}` which touch `𝒲₂`. -/
theorem siteNbhd_chainNbhd_subset_chainNbhd :
    siteNbhd (ℓ.chainNbhd P 𝒳 2) (9 * (C.L ^ eMc * C.L ^ P.oldOrder n)) ⊆ ℓ.chainNbhd P 𝒳 3 :=
  fun x hx ↦ by
    obtain ⟨w, hw, hxw⟩ := mem_siteNbhd.1 hx
    obtain ⟨X, hX, hwX⟩ := mem_chainNbhd.1 hw
    have hhn := (h𝒳 X hX).oldOrder_lt
    refine mem_chainNbhd.2 ⟨X, hX, by_contra fun h ↦ ?_⟩
    have hd := distGE_oldNbhd (ℓ := ℓ) (X := X) hhn 2 1 w hwX x (mem_compl.2 h)
    rw [Blocks.dinf_comm] at hxw
    have hL₀ := C.L_pos
    have h₁ : C.L ^ eMc * C.L ^ 2 ≤ C.M := by
      rw [← pow_add]
      exact Nat.pow_le_pow_right hL₀ heMc
    have h₂ : C.M * C.L ^ P.oldOrder n ≤
        C.M * C.R (P.oldOrder n + 1) * C.L ^ (P.oldOrder n + 1) :=
      Nat.mul_le_mul (Nat.le_mul_of_pos_right _ (Nat.one_le_pow _ _ hL₀))
        (Nat.pow_le_pow_right hL₀ (Nat.le_succ _))
    have h₃ := Nat.mul_le_mul_right (C.L ^ P.oldOrder n) h₁
    have h₄ : 28 * 28 * (C.L ^ eMc * C.L ^ P.oldOrder n) ≤
        C.L ^ eMc * C.L ^ 2 * C.L ^ P.oldOrder n := by
      calc _ ≤ C.L * C.L * (C.L ^ eMc * C.L ^ P.oldOrder n) :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul hL hL)
        _ = _ := by ring
    have h₅ : 0 < C.L ^ eMc * C.L ^ P.oldOrder n := by positivity
    omega

include hL heMc in
/-- **The sites within `9M_c a_h` of `𝒲₂` lie in the treated components** (Core, `def:chain-fields`:
the source `eq:cut-source` is supported in the boxes): `𝒲₂ = W_h^{∼2}`, and `W_h^{∼3}` lies in the
components (`def:treated-components`(iii)). -/
theorem siteNbhd_chainNbhd_subset_treatedRegion :
    siteNbhd (ℓ.chainNbhd P 𝒳 2) (9 * (C.L ^ eMc * C.L ^ P.oldOrder n)) ⊆ ℓ.treatedRegion 𝒳 :=
  fun x hx ↦ by
    obtain ⟨X, hX, hxX⟩ :=
      mem_chainNbhd.1 (h𝒳.siteNbhd_chainNbhd_subset_chainNbhd hL heMc hx)
    exact mem_treatedRegion.2 ⟨X, hX, (h𝒳 X hX).oldNbhd_subset_unionSites le_rfl
      (h𝒳 X hX).oldOrder_lt (by norm_num) hxX⟩

include hL in
/-- **The bonds of the layers near `𝒲₂` belong to the layer `h`** (Core, `def:chain-fields`: "only
bonds `c` of layer `h` … can contribute"): a bond of a layer of the outer part with its first end
between the distances `4M_c a_h` and `9M_c a_h` of `𝒲₂`.  The first end lies in a treated component
outside `𝒲₂`, hence in `Ω_h`, which excludes the finer layers. -/
theorem eq_oldOrder_of_mem_layerBonds {j : ℕ} {hj : j ≤ C.k} {b : Fin 4 × Site (C.cellNum j)}
    (hb : b ∈ (h𝒳.chainOuterSeq hL M₁ hM₁ heMc).layerBonds j hj)
    (h4 : (C.cells j hj).centre b.2 ∉
      siteNbhd (ℓ.chainNbhd P 𝒳 2) (4 * (C.L ^ eMc * C.L ^ P.oldOrder n)))
    (h9 : (C.cells j hj).centre b.2 ∈
      siteNbhd (ℓ.chainNbhd P 𝒳 2) (9 * (C.L ^ eMc * C.L ^ P.oldOrder n))) :
    j = P.oldOrder n := by
  refine le_antisymm (not_lt.1 fun h ↦ ?_) (not_lt.1 fun h ↦ ?_)
  · exact h𝒳.notMem_siteNbhd_of_mem_bondCells_of_oldOrder_lt hL hM₁ heMc hb h
      (C.centre_mem_bondCells_left _ _) h9
  · refine ((DomainSeq.mem_layerBonds _).1 hb).2.1
      ((h𝒳.mem_chainOuterSeq_Ω_iff_of_notMem_siteNbhd hL hM₁ heMc h4 _).2
        (h𝒳.Ω_subset_chainOldΩ _ (ℓ.toDomainSeq.Ω_anti h ?_)))
    exact h𝒳.treatedRegion_inter_chainOuterRegion_subset_Ω_oldOrder (mem_inter.2
      ⟨h𝒳.siteNbhd_chainNbhd_subset_treatedRegion hL heMc h9,
        mem_compl.2 fun h ↦ h4 (subset_siteNbhd _ _ h)⟩)

end AreSmallOld

end Label

end WilsonLoop

namespace SequenceOperators

/-- **The source `eq:cut-source`** (Core, `def:chain-fields`): `θJ + (1 - θ)Q^*θ₁μ` with the data
`μ(c) = I_c^*J` at the bonds `c` of a set `𝒞`, and `μ = 0` elsewhere. -/
def liftSource [NeZero N] {S : SeqDom} {G : GaugeGroup N} (hG : G.LieInput)
    (U : Config N (SequenceAverages.N0 S))
    (θ : Fin 4 → Site (SequenceAverages.N0 S) → ℝ) (θ₁ : LBond S → ℝ) (𝒞 : Set (LBond S))
    (J : Form1 N (SequenceAverages.N0 S)) : Form1 N (SequenceAverages.N0 S) :=
  cutSource S U θ θ₁ J (𝒞.indicator (bondLiftAdjoint hG U J))

end SequenceOperators

namespace WilsonLoop

namespace Label

variable {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : OperationParams}

/-- **The contributing bonds** (Core, `def:chain-fields`): the bonds of the layer `h`, the order of
the old sequence, whose first end is between the distances `9/2 M_c a_h` and `17/2 M_c a_h` of
`𝒲₂`. -/
def liftBonds (ℓ : Label C n) (P : OperationParams) (𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx))
    (eMc : ℕ) {e : ℕ} {he : e ≤ C.toScales.mT} {R : ℕ} [NeZero R]
    (D : DomainSeq C.toScales e he R) : Set (LBond D.toSeqDom) :=
  {c | c.scale = P.oldOrder n ∧
    D.lbondCentre c ∉ siteNbhd (ℓ.chainNbhd P 𝒳 2) (9 * (C.L ^ eMc * C.L ^ P.oldOrder n) / 2) ∧
    D.lbondCentre c ∈ siteNbhd (ℓ.chainNbhd P 𝒳 2) (17 * (C.L ^ eMc * C.L ^ P.oldOrder n) / 2)}

section Strip

variable {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} (h𝒳 : ℓ.AreSmallOld P 𝒳) {eMc M₁ : ℕ}
  (hL : 28 ≤ C.L) (hM₁ : M₁ ≤ C.L ^ eMc) (heMc : eMc + 2 ≤ C.eM) (he : 1 ≤ eMc)
include he

/-- **The blocks of a contributing bond lie between the distances `4M_c a_h` and `9M_c a_h` of
`𝒲₂`** (Core, `def:chain-fields`). -/
theorem AreSmallOld.mem_and_notMem_siteNbhd_of_mem_liftBonds
    {c : LBond (h𝒳.chainOuterSeq hL M₁ hM₁ heMc).toSeqDom}
    (hc : c ∈ ℓ.liftBonds P 𝒳 eMc (h𝒳.chainOuterSeq hL M₁ hM₁ heMc)) {x : Site C.size}
    (hx : x ∈ C.bondCells c.2.1 (c.1.2.2, DomainSeq.lbondSite _ c)) :
    x ∈ siteNbhd (ℓ.chainNbhd P 𝒳 2) (9 * (C.L ^ eMc * C.L ^ P.oldOrder n)) ∧
      x ∉ siteNbhd (ℓ.chainNbhd P 𝒳 2) (4 * (C.L ^ eMc * C.L ^ P.oldOrder n)) := by
  obtain ⟨hch, hc1, hc2⟩ := hc
  have hd := Scales.dinf_centre_le_half_of_mem_bondCells (S := C.toScales) (by omega) he hch.le hx
  constructor
  · obtain ⟨w, hw, hcw⟩ := mem_siteNbhd.1 hc2
    refine mem_siteNbhd.2 ⟨w, hw, (Blocks.dinf_triangle _ _ _).trans
      ((add_le_add hd hcw).trans ?_)⟩
    omega
  · intro h
    obtain ⟨w, hw, hxw⟩ := mem_siteNbhd.1 h
    rw [Blocks.dinf_comm] at hd
    exact hc1 (mem_siteNbhd.2 ⟨w, hw, (Blocks.dinf_triangle _ _ _).trans
      ((add_le_add hd hxw).trans (by omega))⟩)

/-- **The blocks of a contributing bond lie in the support `𝒴 ∩ W`** (Core, `def:chain-fields`). -/
theorem AreSmallOld.bondCells_subset_of_mem_liftBonds
    {c : LBond (h𝒳.chainOuterSeq hL M₁ hM₁ heMc).toSeqDom}
    (hc : c ∈ ℓ.liftBonds P 𝒳 eMc (h𝒳.chainOuterSeq hL M₁ hM₁ heMc)) :
    C.bondCells c.2.1 (c.1.2.2, DomainSeq.lbondSite _ c) ⊆
      ℓ.chainOuterRegion P 𝒳 ∩ ℓ.support := fun x hx ↦ by
  obtain ⟨h9, h4⟩ := h𝒳.mem_and_notMem_siteNbhd_of_mem_liftBonds hL hM₁ heMc he hc hx
  have hY : x ∈ ℓ.chainOuterRegion P 𝒳 := mem_compl.2 fun h ↦ h4 (subset_siteNbhd _ _ h)
  have hZ := h𝒳.siteNbhd_chainNbhd_subset_treatedRegion hL heMc h9
  obtain ⟨X, hX, -⟩ := mem_treatedRegion.1 hZ
  have h1 := (h𝒳 X hX).isActive.one_le_oldOrder
  have h2 := (h𝒳 X hX).oldOrder_lt
  exact mem_inter.2 ⟨hY, ℓ.Ω_one_subset_support (by omega)
    (h𝒳.treatedRegion_inter_chainOuterRegion_subset (mem_inter.2 ⟨hZ, hY⟩))⟩

/-- **No bond of a coarser layer has a contributing bond in or between its blocks**: the condition
of `HasBondLift`. -/
theorem AreSmallOld.notMem_blocks_of_mem_liftBonds
    {c c' : LBond (h𝒳.chainOuterSeq hL M₁ hM₁ heMc).toSeqDom}
    (hc : c ∈ ℓ.liftBonds P 𝒳 eMc (h𝒳.chainOuterSeq hL M₁ hM₁ heMc)) (hcc' : c.1.1 < c'.1.1) :
    c.1.2.1 ∉ (h𝒳.chainOuterSeq hL M₁ hM₁ heMc).toSeqDom.blocks c'.1.1 c'.1.2.1 c'.1.2.2 := by
  intro h
  have hx : SeqDom.ef _ ((DomainSeq.lbondCentre _ c).cast (DomainSeq.size_eq_N0 _)) = c.1.2.1 :=
    (DomainSeq.ef_cast_eq_emb _ _).trans (DomainSeq.emb_centre_lbondSite _ c)
  have h' := DomainSeq.mem_bondCells_of_mem_blocks (hx.symm ▸ h)
  rw [Site.cast_cast, Site.cast_rfl] at h'
  exact h𝒳.notMem_siteNbhd_of_mem_bondCells_of_oldOrder_lt hL hM₁ heMc
    (DomainSeq.mem_layerBonds_lbondSite _ c') (hc.1.symm.trans_lt hcc') h'
    (h𝒳.mem_and_notMem_siteNbhd_of_mem_liftBonds hL hM₁ heMc he hc
      (C.centre_mem_bondCells_left _ _)).1

/-- **Only the contributing bonds contribute** (Core, `def:chain-fields`): a bond of the layers with
`θ₁ ≠ 0` which has a bond with `θ ≠ 1` in or between its blocks. -/
theorem AreSmallOld.mem_liftBonds_of_ne {θ θ₁ : Site C.size → ℝ} (hθ : ℓ.IsChainCut P 𝒳 eMc θ θ₁)
    {c : LBond (h𝒳.chainOuterSeq hL M₁ hM₁ heMc).toSeqDom}
    (hc : θ₁ (DomainSeq.lbondCentre _ c) ≠ 0) {x : Site C.size} (hx1 : θ x ≠ 1)
    (hx : x ∈ C.bondCells c.2.1 (c.1.2.2, DomainSeq.lbondSite _ c)) :
    c ∈ ℓ.liftBonds P 𝒳 eMc (h𝒳.chainOuterSeq hL M₁ hM₁ heMc) := by
  have h8 := not_not.1 fun h ↦ hc (hθ.eq_zero' _ h)
  have h5 := fun h ↦ hx1 (hθ.eq_one _ h)
  have hb := DomainSeq.mem_layerBonds_lbondSite _ c
  have hle : c.1.1 ≤ P.oldOrder n := not_lt.1 fun h ↦
    h𝒳.notMem_siteNbhd_of_mem_bondCells_of_oldOrder_lt hL hM₁ heMc hb h
      (C.centre_mem_bondCells_left _ _) (siteNbhd_mono subset_rfl (by omega) h8)
  have h9 : DomainSeq.lbondCentre _ c ∉
      siteNbhd (ℓ.chainNbhd P 𝒳 2) (9 * (C.L ^ eMc * C.L ^ P.oldOrder n) / 2) := fun h ↦ by
    obtain ⟨w, hw, hcw⟩ := mem_siteNbhd.1 h
    refine h5 (mem_siteNbhd.2 ⟨w, hw, (Blocks.dinf_triangle _ _ _).trans
      ((add_le_add (Scales.dinf_centre_le_half_of_mem_bondCells (by omega) he hle hx)
        hcw).trans ?_)⟩)
    omega
  exact ⟨h𝒳.eq_oldOrder_of_mem_layerBonds hL hM₁ heMc hb
    (fun h ↦ h9 (siteNbhd_mono subset_rfl (by omega) h))
    (siteNbhd_mono subset_rfl (by omega) h8), h9, siteNbhd_mono subset_rfl (by omega) h8⟩

end Strip

variable [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {𝔟 : BoundaryParams C G}
  {hL : 28 ≤ C.L}

/-- **The source `eq:cut-source` of the third field** (Core, `def:chain-fields`), at the pair
`(U_{1,2}, J(U_{1,2}))`: `θJ + (1 - θ)Q_c^*θ₁μ`, `μ(c) = I_c^*J` on the contributing bonds. -/
def AreSmallOld.chainLiftSource {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)}
    (h𝒳 : ℓ.AreSmallOld P 𝒳) (𝔟 : BoundaryParams C G) (hL : 28 ≤ C.L)
    (V W₀ : Data G C.toScales) (θ θ₁ : Site C.size → ℝ) :
    Form1 N (SequenceAverages.N0
      outerSeq[h𝒳, hL, 𝔟].toSeqDom) :=
  let D := outerSeq[h𝒳, hL, 𝔟]
  let U := (h𝒳.chainCutField 𝔟 hL V W₀).toConfig.cast D.size_eq_N0
  liftSource (S := D.toSeqDom) 𝔟.hG U (fun _ x ↦ θ (x.cast D.size_eq_N0.symm))
    (fun c ↦ θ₁ (D.lbondCentre c)) (ℓ.liftBonds P 𝒳 𝔟.eMc D) (current (aC D.toSeqDom) 𝔟.hG U)

variable {ρ : ℓ.RChoice} {hρ : ρ.TreatsSmallOld P} {K' : MinimiserConstants G 𝔟.r C.L}
  {Kd : BackgroundFieldNumbers} {K : CriticalExpansionNumbers} {ε₁ α₀ α₁ : ℝ}
  {V W₀ : Data G C.toScales} {VΛ Vn : GField G (C.cellNum n)}

/-- **`I_c^*J = (H_c^*J₁)(c)` on the bonds of `def:chain-fields`** (Core, the proof of
`lem:cut-source`). -/
theorem RChoice.ChainHyp.bondLiftAdjoint_eq
    (H : ρ.ChainHyp 𝔟 hL hρ K' Kd K ε₁ α₀ α₁ V W₀ VΛ Vn)
    {PN : PropagatorNumbers C.L K'.R₂} {c₀ : ℝ}
    (hP : HasPairData 𝔟.hG C.L K'.eM₁ K'.R₂ PN.R₁ c₀) (hQ : HasLieValuedAverages 𝔟.hG C.L c₀)
    (hI : HasBondLift G C.L c₀) (hI' : HasLieValuedBondLift G C.L c₀)
    (hα₀ : 0 ≤ α₀) (hα₀c : α₀ ≤ c₀)
    (hKo : K'.IsMinimalOrbit 𝔟.hr 𝔟.hG)
    {c : LBond outerSeq[hρ, hL, 𝔟].toSeqDom}
    (hc : c ∈ ℓ.liftBonds P ρ.treated 𝔟.eMc
      outerSeq[hρ, hL, 𝔟]) :
    bondLiftAdjoint (S := outerSeq[hρ, hL, 𝔟].toSeqDom) 𝔟.hG
        ((hρ.chainCutField 𝔟 hL V W₀).toConfig.cast
          outerSeq[hρ, hL, 𝔟].size_eq_N0)
        (current (aC outerSeq[hρ, hL, 𝔟].toSeqDom) 𝔟.hG
          ((hρ.chainCutField 𝔟 hL V W₀).toConfig.cast
            outerSeq[hρ, hL, 𝔟].size_eq_N0)) c =
      retainedNestedLayerTranspose
        (dirichletH0 (S := outerSeq[hρ, hL, 𝔟].toSeqDom) 𝔟.hG
          (C.toTorus (ℓ.chainOuterRegion P ρ.treated ∩ ℓ.support))
          ((hρ.chainCutField 𝔟 hL V W₀).toConfig.cast
            outerSeq[hρ, hL, 𝔟].size_eq_N0))
        (supportCurrent outerSeq[hρ, hL, 𝔟].toSeqDom 𝔟.hG
          (Site.cast outerSeq[hρ, hL, 𝔟].size_eq_N0 ''
            (ℓ.chainOuterRegion P ρ.treated : Set (Site C.size)))
          ((hρ.chainCutField 𝔟 hL V W₀).toConfig.cast
            outerSeq[hρ, hL, 𝔟].size_eq_N0)) c := by
  have h𝔟 := H.isOfMinimiser
  have HUc := (h𝔟.minimiserHyp_chainCutSeq hKo hρ hL).toMinimiserUniquenessHyp
  have HU := (h𝔟.minimiserHyp_chainOuterSeq hKo hρ hL).toMinimiserUniquenessHyp
  have hR₂ : 5 < K'.R₂ := by have := PN.collar_add_six_le_R₂; omega
  have he : 1 ≤ 𝔟.eMc := h𝔟.one_le_eMc hL hR₂
  obtain ⟨w, hw, -⟩ := mem_siteNbhd.1 hc.2.2
  obtain ⟨X, hX, -⟩ := mem_chainNbhd.1 hw
  have hpos : 0 < c.scale := by
    rw [hc.1]
    exact (hρ X hX).isActive.one_le_oldOrder
  have hfit := (K'.fits_of_le rfl 𝔟.heMc h𝔟.R₂_mul_M₁_le (by norm_num) le_rfl
    outerSeq[hρ, hL, 𝔟]).four_mul_L_le
  have hc₀ : 0 ≤ c₀ := hα₀.trans hα₀c
  have hU : ∀ i x, (hρ.chainCutField 𝔟 hL V W₀).toConfig.cast
      outerSeq[hρ, hL, 𝔟].size_eq_N0 i x ∈ G.carrier :=
    fun i x ↦ by
      rw [← GField.toConfig_cast]
      exact ((hρ.chainCutField 𝔟 hL V W₀).cast _ i x).2
  have hb := H.retainedBaseFieldBounds_chainCutField hα₀
    outerSeq[hρ, hL, 𝔟] fun j ↦
      (hρ.chainOuterSeq_Ω_subset_chainCutSeq_Ω hL _ _ j).trans (chainCutΩ_subset_chainOldΩ j)
  have hblocks {x : Site (SequenceAverages.N0
      outerSeq[hρ, hL, 𝔟].toSeqDom)}
      (hx : SeqDom.ef _ x ∈ SeqDom.blocks _ c.1.1 c.1.2.1 c.1.2.2) :=
    hρ.bondCells_subset_of_mem_liftBonds hL 𝔟.M₁_le 𝔟.eMc_add_two_le he hc
      (DomainSeq.mem_bondCells_of_mem_blocks hx)
  have hc𝒩 : SeqDom.ef _ ⁻¹' SeqDom.blocks _ c.1.1 c.1.2.1 c.1.2.2 ⊆
      Site.cast outerSeq[hρ, hL, 𝔟].size_eq_N0 ''
        (ℓ.supportPlus : Set (Site C.size)) := fun x hx ↦
    Site.mem_image_cast.2 (ℓ.support_subset_supportPlus (Finset.mem_inter.1 (hblocks hx)).2)
  have hWide : SeqDom.IsWide outerSeq[hρ, hL, 𝔟].toSeqDom
      (C.toTorus (ℓ.chainOuterRegion P ρ.treated ∩ ℓ.support)) := H.isWide_chainOuterInter hR₂
  have hset : IsBondLiftSetting G c₀ ((hρ.chainCutField 𝔟 hL V W₀).toConfig.cast
      outerSeq[hρ, hL, 𝔟].size_eq_N0) 0 c :=
    .of_retainedBaseFieldBounds hfit hU hα₀c hb hc𝒩 fun _ _ _ _ ↦ by simpa using hc₀
  have hI₀ := hI _ rfl _ _ _ hset
  have hI₀' := hI' _ rfl _ _ _ hset
    fun _ _ _ _ ↦ (GaugeGroup.mem_lieCSubmodule 𝔟.hG).1 (Submodule.zero_mem _)
  rw [RelativeAverage.moveC_zero] at hI₀ hI₀'
  refine bondLiftAdjoint_eq_transpose_dirichletH0 𝔟.hG
    (H.retainedNestedDirichletPairData_chainOuterSeq hP hα₀ hα₀c) hWide HU.two_mul_L_le
    (E := Site.cast outerSeq[hρ, hL, 𝔟].size_eq_N0 ''
      (ℓ.chainOuterRegion P ρ.treated : Set (Site C.size)))
    (by
      rw [DomainSeq.ef_preimage_toTorus]
      exact Set.image_mono fun x hx ↦ (Finset.mem_inter.1 hx).1)
    (fun A hA hQA ↦ H.pairForm1_supportCurrent_chainOuterRegion hQ hR₂ hα₀ hα₀c HUc HU
      (fun i x ↦ hA ▸ QLieC.piF1_mem _ _ _ _ _) hQA)
    (fun x hx ↦ Site.mem_image_cast.2 (Finset.mem_inter.1 (hblocks hx)).1)
    (retained_of_scale_pos _ _ HU.two_mul_L_le (retained_landau_wide_domain_conditions _ hWide).2 c
      hpos)
    (fun Z ↦ ⟨(hI₀ Z).1, fun c' hc' ↦ (hI₀ Z).2 c' hc' fun hcc' h ↦
      hρ.notMem_blocks_of_mem_liftBonds hL 𝔟.M₁_le 𝔟.eMc_add_two_le he hc hcc' h.1⟩) hI₀'
    fun i x hx ↦ ?_
  -- the plaquettes of the bonds in the blocks lie in `𝒴`
  refine (supportCurrent_eq_at_star _ 𝔟.hG _ _ i x
    (six_plaqIn_of_forall_dinf_le (fun z hz ↦ Site.mem_image_cast.2 ?_) i)).symm
  refine mem_coe.2 (mem_compl.2 fun h ↦
    (hρ.mem_and_notMem_siteNbhd_of_mem_liftBonds hL 𝔟.M₁_le 𝔟.eMc_add_two_le he hc
      (DomainSeq.mem_bondCells_of_mem_blocks hx.1)).2 (mem_siteNbhd.2 ⟨_, h, ?_⟩))
  have hpos : 0 < C.L ^ 𝔟.eMc * C.L ^ P.oldOrder n := by have := C.L_pos; positivity
  refine (Blocks.dinf_cast _ x z).trans_le ?_
  rw [Blocks.dinf_comm]
  omega

/-- **`lem:cut-source`, `eq:cut-source-identity`** (Core), for the source `eq:cut-source` as it is
defined, with the lift `I_c`: `G̃J(U_{1,2}) = G̃𝔧`. -/
theorem RChoice.ChainHyp.retainedSecondProjectedGreen_chainLiftSource
    (H : ρ.ChainHyp 𝔟 hL hρ K' Kd K ε₁ α₀ α₁ V W₀ VΛ Vn)
    {PN : PropagatorNumbers C.L K'.R₂} {c₀ : ℝ}
    (hP : HasPairData 𝔟.hG C.L K'.eM₁ K'.R₂ PN.R₁ c₀) (hQ : HasLieValuedAverages 𝔟.hG C.L c₀)
    (hI : HasBondLift G C.L c₀) (hI' : HasLieValuedBondLift G C.L c₀)
    (hα₀ : 0 ≤ α₀) (hα₀c : α₀ ≤ c₀)
    (hKo : K'.IsMinimalOrbit 𝔟.hr 𝔟.hG)
    {θ θ₁ : Site C.size → ℝ} (hθ : ℓ.IsChainCut P ρ.treated 𝔟.eMc θ θ₁) :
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
        (hρ.chainLiftSource 𝔟 hL V W₀ θ θ₁) := by
  have h𝔟 := H.isOfMinimiser
  have hR₂ : 5 < K'.R₂ := by have := PN.collar_add_six_le_R₂; omega
  refine (H.retainedSecondProjectedGreen_chainCutSource hP hQ hα₀ hα₀c
    (h𝔟.minimiserHyp_chainCutSeq hKo hρ hL).toMinimiserUniquenessHyp
    (h𝔟.minimiserHyp_chainOuterSeq hKo hρ hL).toMinimiserUniquenessHyp hθ rfl).trans
      (congrArg _ (Eq.symm ?_))
  refine cutSource_congr_data (fun i x hx c hc hxc ↦ ?_) _
  have hmem := hρ.mem_liftBonds_of_ne hL 𝔟.M₁_le 𝔟.eMc_add_two_le
    (h𝔟.one_le_eMc hL hR₂) hθ hc hx (DomainSeq.mem_bondCells_of_mem_blocks hxc.1)
  exact (Set.indicator_of_mem hmem _).trans
    (H.bondLiftAdjoint_eq hP hQ hI hI' hα₀ hα₀c hKo hmem)

end Label

end WilsonLoop

end CoreLean
