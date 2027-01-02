module

public import CoreLean.WilsonLoop.Core.ChainOuterDomain
public import CoreLean.WilsonLoop.Core.ReblockedFamilies
public import CoreLean.WilsonLoop.Core.WilsonPartLocality

/-!
# The conditions on the fields of the chain can be met

The fields of the chain (Core `def:chain-fields`) are formed with families of walk terms, with
frames, and at small data.  This file shows that each of the conditions on them can be met: the
families exist, the pairs have frames, and at the trivial pair a field is defined with small data.
That the conditions on the fields and on the frames of one body hold together, at one centre and
with one choice of the frames, is `Label.AreSmallOld.exists_isBodyDefined_areBodyFrames` in
`Core/ChainFieldsTrivial.lean`.

## Main definitions

* `PairFrame.ofPair`: the frame `(𝐔, 0, 0, 𝐉)` with `k = 1` of a pair `(𝐔, 𝐉)`.
* `Label.ChainFamilies.IsSupplied`: the families of the chain are those of the walks.

## Main statements

* `Label.exists_chainFamilies`: the families of the three sequences of the chain exist, for block
  sizes as in the Core.  By `Label.exists_chainFamilies_readsCurrent` those of the label can be
  taken so that the source term of the third field reads the current of a source only.
* `Label.AreSmallOld.exists_areBodyFrames`: the pairs of the second and the third field have frames.
* `DomainSeq.isCubeFieldDefined_one`, `DomainSeq.isSmallCubeData_zero`,
  `DomainSeq.isSmallCubeSource_zero`: the conditions on one field hold at the trivial pair and the
  data `0`.  The conditions on the three fields of a body hold together there
  (`Label.AreSmallOld.isBodyDefined_one` in `Core/ChainFieldsTrivial.lean`).
* `Label.AreSmallOld.AgreeOnBody.refl`.

## Implementation notes

* **The order of the numbers** in `Label.exists_chainFamilies` is that of the Core: the block size
  `M_w = L^w` of the walks, above a cutoff which depends on `L` and `G` only; then `M_c`; then `κ`
  and `M`; then the size `γ` of the second entries in the local domains, which is the caller's.
* **The frames** of `Label.AreSmallOld.exists_areBodyFrames` are not those of the Core.  Their
  second entry is all in `p`, and need not be small as `lem:frame-admissible` and
  `lem:glued-admissible` ask, which is a condition of `Label.AreSmallOld.IsBodyDefined`.  At the
  trivial pair it is `0`, and there both conditions hold
  (`Label.AreSmallOld.exists_isBodyDefined_areBodyFrames` in `Core/ChainFieldsTrivial.lean`).

## References

* Core `def:chain-fields`, `def:chain-entries`(i), `def:parameter-operators`(i),
  `prop:parameter-field`, `eq:layer-condition`, `def:block-size`.
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

/-! ### The trivial quadruple -/

namespace WalkFamilies

open Lattices WalkBridge

variable {N : ℕ} {T : SeqDom} {hM : 12 ≤ T.L ^ T.mM} {hR : 12 * T.L ≤ T.R} (G : GaugeGroup N)

/-- **The trivial quadruple lies in the local domains `𝔔_X`**, for positive radii. -/
theorem trivial_mem_QXT (hG : G.LieInput) {ccube cE γ β : ℝ} (hc : 0 < ccube) (hE : 0 < cE)
    (hγ : 0 < γ) (RX : ℕ) (q : Cube T hM hR) (r : ℕ) :
    (⟨1, 0, 0, 0⟩ : Quad T N) ∈ QXT (hM := hM) (hR := hR) G ccube cE RX γ β q r := by
  have hs {c : ℝ} (hc : 0 < c) (m : ℕ) : (⟨1, 0, 0, 0⟩ : Quad T N) ∈ QSmall G c m q := by
    refine ⟨0, 0 + 0, le_rfl, by simp, by simpa using hc, 1, 0, fun μ x _ _ ↦ by simp, ?_⟩
    exact smallWith_one G (fun _ _ ↦ (G.lieCSubmodule hG).zero_mem) le_rfl le_rfl (by simp)
      (by simp)
  have hsup {ι : Type} (P : ι → Site (SequenceAverages.N0 T) → Prop) :
      supIn (fun _ _ ↦ (0 : Matrix (Fin N) (Fin N) ℂ)) P ≤ 0 :=
    Real.sSup_nonpos (by rintro _ ⟨a, -, rfl⟩; simp)
  have hhold {ι : Type} (P : ι → Site (SequenceAverages.N0 T) → Prop)
      (X : Set (Site (SequenceAverages.N0 T))) :
      holdIn q.1 (1 : Config N (SequenceAverages.N0 T)) β
        (fun _ _ ↦ (0 : Matrix (Fin N) (Fin N) ℂ)) P X ≤ 0 :=
    Real.sSup_nonpos (by rintro _ ⟨a, -, rfl⟩; simp [holdTerm, Ad])
  have hv : vxSize q β (⟨1, 0, 0, 0⟩ : Quad T N) ≤ 0 := by
    have ha : 0 ≤ sp T.L T.k q.1 := (sp_pos T.Lpos _).le
    exact add_nonpos (add_nonpos
      (mul_nonpos_of_nonneg_of_nonpos (pow_nonneg ha 2) (add_nonpos (hsup _) (hhold _ _)))
      (mul_nonpos_of_nonneg_of_nonpos (pow_nonneg ha 2) (add_nonpos (hsup _) (hhold _ _))))
      (mul_nonpos_of_nonneg_of_nonpos (pow_nonneg ha 3) (hsup _))
  refine ⟨?_, ?_⟩
  · unfold QY
    split_ifs
    exacts [⟨hs hc 9, hs hE 9⟩, hs hE _, Set.mem_univ _]
  · unfold QvT
    split_ifs
    exacts [⟨hs hc 9, hv.trans_lt hγ⟩, Set.mem_univ _]

end WalkFamilies

namespace WilsonLoop

variable {N : ℕ}

/-! ### The frame of a pair -/

namespace PairFrame

variable {m : ℕ} (U : Config N m) (J : Form1 N m)

/-- **The frame of a pair with `k = 1`** (Core `def:chain-entries`(i)): the pair `(𝐔, 𝐉)` itself,
with the second entry in divergence form with `K = 0`, `ψ = 0` and `p = 𝐉`. -/
def ofPair : PairFrame N m := ⟨U, 0, 0, J, 1⟩

@[simp]
theorem pairConfig_ofPair : (ofPair U J).pairConfig = U := by
  funext μ x
  simp [pairConfig, ofPair, Config.gauge]

@[simp]
theorem pairEntry_ofPair [NeZero m] (a : ℂ) : (ofPair U J).pairEntry a = J := by
  funext μ x
  simp [pairEntry, ofPair, SecondEntryForms.secondEntry, AdF1, Ds2, D0, Dfw, Dbw, Ad]

end PairFrame

/-! ### One field at the trivial pair -/

namespace DomainSeq

variable [NeZero N] {G : GaugeGroup N} {hG : G.LieInput} {C : CubeSystem} {e R n : ℕ}
  {he : e ≤ C.mT} [NeZero R] {D : DomainSeq C.toScales e he R} {hn : n ≤ C.k} {κ : ℝ}
  {E : ParameterFamilies D.toSeqDom hG C.eM n κ} (A₀ B : Finset (C.pi n hn).Idx)
  (F : PairFrame N C.size)

/-- **The conditions on the parameters and the frame hold at the trivial pair** (Core
`prop:parameter-field`), for all parameters which live on the cubes of `B`, such as `0`, and for
families with positive radii. -/
theorem isCubeFieldDefined_one {s : (C.pi n hn).Idx → ℂ}
    (hs : CubeSystem.IsCubeParameters κ A₀ B s) (hc : 0 < E.ccube) (hE : 0 < E.cE)
    (hγ : 0 < E.γ) : D.IsCubeFieldDefined E A₀ s (.ofPair 1 0) B where
  parameters := hs
  K_mem _ _ _ := (G.lieCSubmodule hG).zero_mem
  ψ_mem _ := (G.lieCSubmodule hG).zero_mem
  p_mem _ _ := (G.lieCSubmodule hG).zero_mem
  skew _ _ _ := neg_zero.symm
  adm q r _ _ _ := by
    have h : (PairFrame.ofPair (1 : Config N C.size) 0).toQuad D = ⟨1, 0, 0, 0⟩ := by
      simp only [PairFrame.toQuad, PairFrame.ofPair, Config.cast_one]
      exact congrArg (WalkFamilies.Quad.mk _ _ _) (map_zero (Form1.castₗ D.size_eq_N0))
    rw [h]
    exact WalkFamilies.trivial_mem_QXT G hG hc hE hγ E.RX q r

section Zero

open Lattices SeqDom SequenceAverages SequenceIndex WalkBridge WalkLocal WalkFamilies

omit [NeZero N] in
private theorem gaugeRow_zero (u : Site (SequenceAverages.N0 D.toSeqDom) →
    (Matrix (Fin N) (Fin N) ℂ)ˣ) : ParameterFamilies.gaugeRow u
      (0 : LBond D.toSeqDom → Matrix (Fin N) (Fin N) ℂ) = 0 := by
  funext c
  simp [ParameterFamilies.gaugeRow, Ad]

omit [NeZero N] in
private theorem layerNorm_zero_le (Z : Set (Tor (ellT D.toSeqDom.L D.toSeqDom.mT))) :
    retainedTripleSetLayerNorm Z (fun _ ↦ 1)
      (rowsOf Z (0 : LBond D.toSeqDom → Matrix (Fin N) (Fin N) ℂ)) ≤ 0 :=
  Real.sSup_nonpos (by rintro _ ⟨c, rfl⟩; simp [rowsOf])

variable {a : ℝ} (s : (C.pi n hn).Idx → ℂ)

/-- **The data `0` are small** (Core `prop:parameter-field`(iii)), in every frame. -/
theorem isSmallCubeData_zero (ha : 0 ≤ a) (hc : 0 ≤ E.c₁₂) :
    D.IsSmallCubeData E A₀ s F a 0 := by
  unfold IsSmallCubeData
  rw [gaugeRow_zero]
  exact ⟨fun _ _ ↦ (G.lieCSubmodule hG).zero_mem,
    (mul_nonpos_of_nonneg_of_nonpos (by positivity) (layerNorm_zero_le _)).trans hc⟩

/-- **The field of the data `0` vanishes** (Core `prop:parameter-field`), in every frame and for all
parameters: the value at the data `0` is subtracted. -/
theorem paramCubeField_zero : D.paramCubeField E A₀ s F 0 = 0 := by
  rw [paramCubeField, ParameterFamilies.framedField, gaugeRow_zero, ParameterFamilies.field,
    sub_self]
  refine (congrArg _ ?_).trans (map_zero (Form1.castₗ D.size_eq_N0.symm))
  funext μ x
  simp [AdF1, Ad]

/-- **The data `0` and the source `0` are small** (Core `prop:parameter-field`(vii)), in every
frame. -/
theorem isSmallCubeSource_zero (ha : 0 ≤ a) (hc : 0 ≤ E.c₁₂) :
    D.IsSmallCubeSource E A₀ s F a 0 0 := by
  unfold IsSmallCubeSource
  have hJ : AdF1 (F.toGauge D)⁻¹ (Form1.cast D.size_eq_N0 (0 : Form1 N C.size)) = 0 := by
    rw [show Form1.cast D.size_eq_N0 (0 : Form1 N C.size) = 0 from
      map_zero (Form1.castₗ D.size_eq_N0)]
    funext μ x
    simp [AdF1, Ad]
  rw [gaugeRow_zero, hJ]
  refine ⟨fun _ _ ↦ (G.lieCSubmodule hG).zero_mem,
    (mul_nonpos_of_nonneg_of_nonpos (by positivity) (add_nonpos (layerNorm_zero_le _) ?_)).trans
      hc⟩
  have h := landauFieldNorm_smul_le (F.toQuad D).U (fun _ ↦ 1) (0 : ℂ)
    (0 : Form1 N (SequenceAverages.N0 D.toSeqDom))
  rw [zero_smul, norm_zero, zero_mul] at h
  rw [ParameterFamilies.force, map_zero, map_zero]
  exact h

end Zero

end DomainSeq

/-! ### The chain -/

namespace Label

variable {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {G : GaugeGroup N} [CompactSpace G.carrier]
  [NeZero N]

/-- **The families of the chain are those of the walks** with the numbers `W` (Core
`def:chain-fields`, `def:parameter-operators`(i)), with one size `γ` of the second entries in the
local domains of the three sequences. -/
structure ChainFamilies.IsSupplied {P : OperationParams}
    {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} {h𝒳 : ℓ.AreSmallOld P 𝒳} {hL : 28 ≤ C.L}
    {𝔟 : BoundaryParams C G} {κ : ℝ} (E : ChainFamilies h𝒳 hL 𝔟 κ) {L : ℕ}
    (W : LocalisationWalkConstants L) (γ : ℝ) : Prop where
  /-- The block size of the walks is `M_w = L^w`. -/
  eW_eq : E.eW = W.w
  /-- The families of the new sequence. -/
  new : W.IsSupplied γ E.new
  /-- The families of the outer part of the cut sequence. -/
  outer : W.IsSupplied γ E.outer
  /-- The families of the sequence of the label. -/
  label : W.IsSupplied γ E.label
  /-- The Dirichlet domain of the new sequence. -/
  new_domain : E.new.ΩD = (h𝒳.chainNewSeq hL).toSeqDom.collarDomain
  /-- The Dirichlet domain of the outer part of the cut sequence is `𝒴 ∩ D` (Core,
  `def:chain-fields`).  The bonds of the layer zero next to `∂𝒲₂` on which the constraint field of
  `𝐇₂` lives are bonds of it; they are not bonds of the collar of the first domain. -/
  outer_domain : E.outer.ΩD = AreSmallOld.outerDomain ℓ P 𝒳
  /-- The Dirichlet domain of the sequence of the label is `D` (Core, `def:chain-fields`): the
  walks around it stay in the support `W`. -/
  label_domain : E.label.ΩD = ℓ.supportDomain

/-- **The terms of the families of the chain read the second entries of the pairs, and not their
forms** (Core `lem:second-entry`(i)). -/
structure ChainFamilies.IsPairFunction {P : OperationParams}
    {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} {h𝒳 : ℓ.AreSmallOld P 𝒳} {hL : 28 ≤ C.L}
    {𝔟 : BoundaryParams C G} {κ : ℝ} (E : ChainFamilies h𝒳 hL 𝔟 κ) : Prop where
  /-- The families of the new sequence. -/
  new : E.new.IsPairFunction
  /-- The families of the outer part of the cut sequence. -/
  outer : E.outer.IsPairFunction
  /-- The families of the sequence of the label. -/
  label : E.label.IsPairFunction

/-- **The families of the three sequences of the chain exist** (Core `def:chain-fields`,
`def:parameter-operators`(i), `prop:parameter-field`), for an odd scale factor `L ≥ 28`.  The block
size `M_w = L^w` of the walks is any one above a cutoff which depends on `L` and `G` only.  For it
there are numbers `W` such that, if `M_c` is a block size of `def:block-size` for them (at
`κ = 1`; Core `eq:layer-condition`) and `M` is one at `κ`, every label with components to be
treated has families for the new sequence, the outer part of the cut sequence and its own, with
these numbers, and with any size `γ > 0` of the second entries such that `γ ≤ γ₀` and
`γe^{112κ} ≤ c₁₂`, the condition of the lemmas on the fields near the boundary of their domains
(`lem:boundary-field-first`).  Their terms read the second entries of the pairs only
(`lem:second-entry`(i)), and the terms for the sources, which only the third field has, read a
source in divergence form through its current only (`prop:parameter-field`(i)). -/
theorem exists_chainFamilies_readsCurrent [ConnectedSpace G.carrier] (hG : G.LieInput) {L : ℕ}
    (hodd : Odd L) (hL₀ : 28 ≤ L) :
    ∃ w₀ : ℕ, ∀ w, w₀ ≤ w → ∃ W : LocalisationWalkConstants L, W.w = w ∧
      ∀ {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : OperationParams}
        {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} (h𝒳 : ℓ.AreSmallOld P 𝒳) (hL : 28 ≤ C.L)
        (𝔟 : BoundaryParams C G) {κ : ℝ}, C.L = L → 0 < 𝔟.M₁ → 1 ≤ κ →
        (W.data 0).IsBlockSize 1 (L ^ 𝔟.eMc) →
        (W.data 𝔟.eMc).IsBlockSize κ (L ^ C.eM) →
        ∀ {γ : ℝ}, 0 < γ → γ ≤ W.γ₀ → γ * Real.exp (112 * κ) ≤ W.c₁₂ →
        ∃ E : ChainFamilies h𝒳 hL 𝔟 κ, E.IsSupplied W γ ∧ E.IsPairFunction ∧
          E.label.ReadsCurrent := by
  obtain ⟨w₀, h⟩ := exists_localisationWalkConstants_suppliesFamiliesWith_readsCurrent hG
    (.torus L hodd (by omega)) hL₀
  refine ⟨w₀, fun w hw ↦ ?_⟩
  obtain ⟨W, rfl, hW⟩ := h w hw
  refine ⟨W, rfl, fun {C n ℓ P 𝒳} h𝒳 hL 𝔟 {κ} hCL hM₁ hκ hMc hM {γ} hγ hγ₀ hγκ ↦ ?_⟩
  have hwc : W.w ≤ 𝔟.eMc :=
    (W.w_le_sub_one_of_walkBlock_mul_le (W.walkBlock_mul_le hMc)).trans (Nat.sub_le _ 1)
  have hwe := hwc.trans 𝔟.eMc_le_eM
  have hmn : C.eM + n ≤ C.mT + C.k := CubeSystem.le_of_le_k ℓ.ord_le le_rfl
  obtain ⟨E₃, ⟨hE₃, hD₃⟩, hS₃⟩ := LocalisationWalkConstants.SuppliesFamiliesWith.exists_reblock hW
    (h𝒳.chainNewSeq hL) hCL hwe AreSmallOld.chainNewSeq_Ω_succ hκ hM le_rfl hκ hM hmn hγ hγ₀ hγκ
  have h6 : 6 ≤ C.L ^ 𝔟.eMc := by
    rw [hCL]
    exact ((by norm_num : 6 ≤ 12).trans W.twelve_le).trans
      (Nat.pow_le_pow_right (show 0 < L by omega) hwc)
  have h6' : 6 * C.L ≤ C.L ^ C.eM :=
    calc 6 * C.L ≤ C.L ^ 𝔟.eMc * C.L := Nat.mul_le_mul_right _ h6
      _ = C.L ^ (𝔟.eMc + 1) := (pow_succ _ _).symm
      _ ≤ C.L ^ C.eM := Nat.pow_le_pow_right C.L_pos (by have := 𝔟.eMc_add_two_le; omega)
  obtain ⟨E₂, ⟨hE₂, hD₂⟩, hS₂⟩ :=
    LocalisationWalkConstants.SuppliesFamiliesWith.exists_reblock_of_isWide hW
      outerSeq[h𝒳, hL, 𝔟] hCL hwc (AreSmallOld.chainOuterSeq_Ω_succ 𝔟.M₁_le 𝔟.eMc_add_two_le)
      le_rfl hMc 𝔟.eMc_le_eM hκ hM hmn hγ hγ₀ hγκ (h𝒳.outerDomain_cells 𝔟.eMc_le_eM)
      (h𝒳.isWide_outerDomain hL 𝔟.M₁_le 𝔟.eMc_add_two_le hM₁ h6)
  obtain ⟨E₁, ⟨hE₁, hD₁⟩, hS₁⟩ :=
    LocalisationWalkConstants.SuppliesFamiliesWith.exists_reblock_of_isWide hW
      ℓ.toDomainSeq hCL hwe (ℓ.Ω_of_lt (n + 1) n.lt_succ_self) hκ hM le_rfl hκ hM hmn hγ hγ₀ hγκ
      ℓ.supportDomain_cells
      (ℓ.isWide_supportDomain h6')
  exact ⟨⟨W.w, hwc, E₃, E₂, E₁⟩, ⟨rfl, hE₃, hE₂, hE₁, hD₃, hD₂, hD₁⟩, ⟨hS₃.1, hS₂.1, hS₁.1⟩, hS₁.2⟩

/-- **The families of the three sequences of the chain exist** (Core `def:chain-fields`,
`def:parameter-operators`(i), `prop:parameter-field`): `Label.exists_chainFamilies_readsCurrent`
without the statement on the sources. -/
theorem exists_chainFamilies [ConnectedSpace G.carrier] (hG : G.LieInput) {L : ℕ} (hodd : Odd L)
    (hL₀ : 28 ≤ L) :
    ∃ w₀ : ℕ, ∀ w, w₀ ≤ w → ∃ W : LocalisationWalkConstants L, W.w = w ∧
      ∀ {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : OperationParams}
        {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} (h𝒳 : ℓ.AreSmallOld P 𝒳) (hL : 28 ≤ C.L)
        (𝔟 : BoundaryParams C G) {κ : ℝ}, C.L = L → 0 < 𝔟.M₁ → 1 ≤ κ →
        (W.data 0).IsBlockSize 1 (L ^ 𝔟.eMc) →
        (W.data 𝔟.eMc).IsBlockSize κ (L ^ C.eM) →
        ∀ {γ : ℝ}, 0 < γ → γ ≤ W.γ₀ → γ * Real.exp (112 * κ) ≤ W.c₁₂ →
        ∃ E : ChainFamilies h𝒳 hL 𝔟 κ, E.IsSupplied W γ ∧ E.IsPairFunction := by
  obtain ⟨w₀, h⟩ := exists_chainFamilies_readsCurrent hG hodd hL₀
  refine ⟨w₀, fun w hw ↦ ?_⟩
  obtain ⟨W, hW, H⟩ := h w hw
  refine ⟨W, hW, fun {_ _ _ _ _} h𝒳 hL 𝔟 {_} hCL hM₁ hκ hMc hM {_} hγ hγ₀ hγκ ↦ ?_⟩
  obtain ⟨E, hE, hS, -⟩ := H h𝒳 hL 𝔟 hCL hM₁ hκ hMc hM hγ hγ₀ hγκ
  exact ⟨E, hE, hS⟩

namespace AreSmallOld

variable {P : ROperationParams} {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)}
  {h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳} {hL : 28 ≤ C.L} {𝔫 : StageNumbers C G}
  {R : Finset (C.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)} {s : ℝ}
  {X : Finset (C.pi n ℓ.ord_le).Idx}
  {𝒵 : ℓ.BodyCentre P.toOperationParams G 𝔫.cubeTest.hG} {κ : ℝ}
  {E : ChainFamilies h𝒳 hL 𝔫.toBoundaryParams κ} {F : PairFrame N C.size}
  {f : Finset (C.pi n ℓ.ord_le).Idx → ComponentFields C n P.toOperationParams G}
  {t : ℓ.ChainParameters} {𝔣 : ChainFrames N C.size}

variable (h𝒳 hL 𝔫 R s X 𝒵 E F f t) in
/-- **The pairs of the second and the third field have frames** (Core `def:chain-entries`(i),
(iii)), for every pair, all fields of the term with any configuration `U₂`, and all parameters: the
pairs themselves (`PairFrame.ofPair`).  That there are frames at which the fields are defined is
`lem:chain-link` with `lem:frame-admissible`, and `lem:glued-admissible`. -/
theorem exists_areBodyFrames (U₂ : Config N C.size) :
    ∃ 𝔣 : ChainFrames N C.size, 𝔣.inner = U₂ ∧ h𝒳.AreBodyFrames hL 𝔫 R s X 𝒵 E F f t 𝔣 := by
  let c₃ := h𝒳.bodyFirstConfig hL 𝔫 R s X 𝒵 E F f t
  let F₁ := PairFrame.ofPair c₃ (current (C.spacing 0 : ℂ) 𝔫.cubeTest.hG c₃)
  let c₂ := h𝒳.bodySecondConfig hL 𝔫 R s X 𝒵 E F f t ⟨F₁, F₁, U₂⟩
  let F₂ := PairFrame.ofPair (ℓ.cutPairConfig P.toOperationParams 𝒳 c₂ U₂)
    (ℓ.cutPairEntry P.toOperationParams 𝒳 𝔫.cubeTest.hG
      (ℓ.chainCutoff P.toOperationParams 𝒳 𝔫.cubeTest.eMc (11 / 2)) c₂ U₂
        (current (C.spacing 0 : ℂ) 𝔫.cubeTest.hG c₂))
  refine ⟨⟨F₁, F₂, U₂⟩, rfl, ?_, fun _ _ ↦ ?_, ?_, fun _ _ ↦ ?_⟩
  · exact (PairFrame.pairConfig_ofPair _ _).symm ▸ EqOnBondsIn.refl _ _
  · exact congrFun₂ (PairFrame.pairEntry_ofPair _ _ _) _ _
  · exact (PairFrame.pairConfig_ofPair _ _).symm ▸ EqOnBondsIn.refl _ _
  · exact congrFun₂ (PairFrame.pairEntry_ofPair _ _ _) _ _

variable (h𝒳 hL F f 𝔣) in
omit [CompactSpace G.carrier] [NeZero N] in
/-- A pair agrees with itself on the body. -/
theorem AgreeOnBody.refl (hX : X ∈ 𝒳) : AgreeOnBody h𝒳 hL F F f f 𝔣 𝔣 hX where
  pair := .refl F
  fields := ⟨fun _ _ _ _ _ ↦ rfl, fun _ _ _ _ ↦ rfl, fun _ _ _ _ ↦ rfl⟩
  inner _ _ _ := rfl
  first := (PairFrame.AgreeOn.refl 𝔣.first).toFormsAgreeOn
  second := (PairFrame.AgreeOn.refl 𝔣.second).toFormsAgreeOn

end AreSmallOld

end Label

end WilsonLoop

end CoreLean
