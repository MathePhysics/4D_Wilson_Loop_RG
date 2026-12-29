module

public import CoreLean.GridQLayer
public import CoreLean.WilsonLoop.Core.BlockOffsetDecomposition
public import CoreLean.WilsonLoop.Core.BondStencilCovariance
public import CoreLean.WilsonLoop.Core.ExpFieldChart
public import CoreLean.WilsonLoop.Core.FieldComplexification
public import CoreLean.WilsonLoop.Core.FullSeqLayers
public import CoreLean.WilsonLoop.Core.LandauCriticalityMap
public import CoreLean.WilsonLoop.Core.ReferenceBondStencil
public import CoreLean.WilsonLoop.Core.StencilBlochVertices
public import CoreLean.WilsonLoop.Core.TowerAverageSymbol
public import CoreLean.WilsonLoop.Core.TowerTranslationFine

/-!
# One stencil for the linearised average of the chain

Core `def:operators`(i), `eq:composite-linear-part`: the linearised average `Q(e^{iX})` of the
torus sequence of the step `n + 1` (`chainAverageAt`) is the composite average `Q_{n+1}(e^{iX})`
of upstream (`MultiscaleAverages.Qcomp`), read on the bonds of `T^{(n+1)}`.  A row of a composite
average reads the configuration and the form on a box about the centre of its cell
(`GridMaps.Qcomp_agree`).  So on all the large tori of the chain `X ↦ Q(e^{iX})` is one decimated
bond-local stencil, with the coefficients of a reference torus which contains the box
(`isDecimatedBondLocalStencil_of_reference`), as Supplement `S-sec:symbols` ("Symbols") uses for
the symbols of its vertices.

## Main statements

* `DomainSeq.Qseq_toLBond`: the average of a sequence at a bond of a layer.
* `ZeroCouplingSetting.isDecimatedBondLocalStencil_of_ofLp_eq_Qcomp`: **the stencil of any
  operator with the rows of a composite average** `Q_j(e^{iz})`, `j ≤ n + 1`.
* `ZeroCouplingSetting.exists_isDecimatedBondLocalStencil_chainAverageAtL`: that of the linearised
  average of the chain.

## Implementation notes

The average of the old sequence of a level (`isDecimatedBondLocalStencil_bareLevelLayerAverage`,
`Core/LevelLayerAverageSymbols.lean`) is the case `j ≤ n` of
`isDecimatedBondLocalStencil_of_ofLp_eq_Qcomp`, with the rows `levelLayerAverageAt_apply`.

## References

* Core `def:operators`(i), `eq:composite-linear-part`, `prop:relative-average-order`(i).
* Supplement (`BALABAN_SUPPLEMENT.tex`) `S-sec:symbols` ("Symbols").
-/

@[expose] public section

open Filter Representation
open scoped Matrix.Norms.L2Operator LinearMap.ModuleTopology

noncomputable section

namespace CoreLean.WilsonLoop

open SequenceAverages MultiscaleAverages in
/-- **The average of a sequence at a bond of a layer is the composite average of its level** (Core
`def:operators`(i), `eq:composite-linear-part`): `(Q A)(c) = (Q_j(U) A)(μ, y)` at the bond
`c = (μ, y)` of `Γ_j ⊆ T^{(j)}` (`DomainSeq.toLBond`, `DomainSeq.crd_emb_centre`). -/
theorem DomainSeq.Qseq_toLBond {N : ℕ} {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R]
    (D : DomainSeq S e he R) (inN : (Matrix (Fin N) (Fin N) ℂ)ˣ → Prop)
    (log : (Matrix (Fin N) (Fin N) ℂ)ˣ → Matrix (Fin N) (Fin N) ℂ)
    (U : Config N (SequenceAverages.N0 D.toSeqDom))
    (A : Form1 N (SequenceAverages.N0 D.toSeqDom)) {j : ℕ} (hj : j ≤ S.k)
    (b : Fin 4 × Site (S.cellNum j)) (hb : b ∈ D.layerBonds j hj) :
    Qseq D.toSeqDom inN log U A (D.toLBond hj b hb) =
      Qcomp S.blockRadius S.mT S.k inN log U j A b.1 (b.2.cast (Scales.cellNum_eq_nn hj)) :=
  congrArg (Qcomp S.blockRadius S.mT S.k inN log U j A b.1) (D.crd_emb_centre hj b.2)

namespace ZeroCouplingSetting

open GaugeGroup GridMaps LatticePaths MultiscaleAverages SequenceAverages
open scoped TowerAction

attribute [local instance] AddAction.prodSnd

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {L : ℕ}
  (P : ZeroCouplingSetting G L) {n m m' j : ℕ}

local notation "h𝔤" => G.lieInput_of_compactSpace
local notation "𝔤ᵣ" => LieSpace.realForm h𝔤
local notation "𝔤ᶜ" => G.lieCSubmodule h𝔤
local notation "cellForm " D => RealForm.piLp (fun _ : D ↦ 𝔤ᵣ) 2

/-- **One reference stencil for the composite averages** (Core `def:operators`(i),
`eq:composite-linear-part`, `prop:relative-average-order`(i); Supplement `S-sec:symbols`,
"Symbols").  Let the operators `A(z)`, `A'(z)` of the fine field `z` on the tori `𝕋_m`, `𝕋_{m'}` of
the chain have, in charts `c`, `c'` of the translations of `T^{(n+1)}` on the target, the rows of
the composite average `Q_j(e^{iz})`, `j ≤ n + 1`: the row at `(a, d)` is that at the bond at the
offset `d` from the centre of the cell `a`.  Then `A` is a decimated bond-local stencil in `z` with
the coefficients of `A'`.  The composite average reads the configuration and the form on one box
about the cell (`GridMaps.Qcomp_agree`), which the reference torus `𝕋_{m'}` has to contain without
overlap; the bound on both tori makes the boxes of the single steps fit. -/
theorem isDecimatedBondLocalStencil_of_ofLp_eq_Qcomp (hj : j ≤ n + 1)
    (hm : 2 * (7 * ((L - 1) / 2) + 2) < (P.chainScales n m).cellNum (n + 1))
    (hm' : 2 * (7 * ((L - 1) / 2) + 2) < (P.chainScales n m').cellNum (n + 1))
    (hc : 2 * (radL ((L - 1) / 2) j (L ^ (n + 1 - j)) + L ^ (n + 1)) <
      (P.chainScales n m').cellNum (n + 1))
    (inN : (Matrix (Fin N) (Fin N) ℂ)ˣ → Prop)
    (log : (Matrix (Fin N) (Fin N) ℂ)ˣ → Matrix (Fin N) (Fin N) ℂ) {Y Y' : Type*}
    [AddAction (Site ((P.chainScales n m).cellNum (n + 1))) Y]
    [AddAction (Site ((P.chainScales n m').cellNum (n + 1))) Y']
    {c : AddAction.FundamentalChart (Site ((P.chainScales n m).cellNum (n + 1)))
      (Fin 4 × (Fin 4 → Fin (L ^ (n + 1 - j)))) Y}
    {c' : AddAction.FundamentalChart (Site ((P.chainScales n m').cellNum (n + 1)))
      (Fin 4 × (Fin 4 → Fin (L ^ (n + 1 - j)))) Y'}
    {A : (Fin 4 × Site (P.levelSize n m 0) → LieSpace h𝔤) →
      LieSpace.L2 h𝔤 (Fin 4 × Site (P.levelSize n m 0)) →L[ℝ] PiLp 2 fun _ : Y ↦ LieSpace h𝔤}
    {A' : (Fin 4 × Site (P.levelSize n m' 0) → LieSpace h𝔤) →
      LieSpace.L2 h𝔤 (Fin 4 × Site (P.levelSize n m' 0)) →L[ℝ] PiLp 2 fun _ : Y' ↦ LieSpace h𝔤}
    (hA : ∀ b f a d, (A b f).ofLp (c.equiv (a, d)) = LieSpace.proj h𝔤
      (Qcomp (P.chainScales n m).blockRadius (P.chainScales n m).mT (P.chainScales n m).k inN log
        (expField h𝔤 1 b).toConfig j (LieSpace.valForm1L2 h𝔤 _ f) d.1
          (ofs (P.towerTranslationHom n m j a) fun i ↦ blockOffset _ (d.2 i))))
    (hA' : ∀ b f a d, (A' b f).ofLp (c'.equiv (a, d)) = LieSpace.proj h𝔤
      (Qcomp (P.chainScales n m').blockRadius (P.chainScales n m').mT (P.chainScales n m').k inN
        log (expField h𝔤 1 b).toConfig j (LieSpace.valForm1L2 h𝔤 _ f) d.1
          (ofs (P.towerTranslationHom n m' j a) fun i ↦ blockOffset _ (d.2 i)))) :
    IsDecimatedBondLocalStencil (P.towerBondChart n m 0 (Nat.zero_le _)) c id
      (P.towerTranslationHom n m 0) ZMod.piValMinAbs Prod.fst (fun x ↦ ZMod.piValMinAbs x.2)
      (referenceStencilCoeff (P.towerBondChart n m' 0 (Nat.zero_le _)) c' A') A := by
  have hs (l : ℕ) (hl : 2 * (7 * ((L - 1) / 2) + 2) < (P.chainScales n l).cellNum (n + 1))
      (i : ℕ) (hi : i < j) :
      2 * ((7 * ((L - 1) / 2) + 2 : ℕ) : ℤ) < (P.levelSize n l i : ℤ) := by
    rw [← P.pow_mul_cellNum_eq_levelSize n l i (by omega)]
    exact_mod_cast hl.trans_le (Nat.le_mul_of_pos_left _ (pow_pos P.odd_L.pos _))
  apply isDecimatedBondLocalStencil_of_reference
  intro b f a d g hg
  -- the field on the reference torus, read at the signed representatives
  let b' := fun x : Fin 4 × Site (P.levelSize n m' 0) ↦
    b (x.1, ofs (P.towerTranslationHom n m 0 a) (ZMod.piValMinAbs x.2))
  have hf : 2 * radL ((L - 1) / 2) j (L ^ (n + 1 - j)) < P.levelSize n m' 0 := by
    rw [← P.pow_mul_cellNum_eq_levelSize n m' 0 (Nat.zero_le _)]
    exact lt_of_lt_of_le (by omega : _ < (P.chainScales n m').cellNum (n + 1))
      (Nat.le_mul_of_pos_left _ (pow_pos P.odd_L.pos _))
  have he (v : Fin 4 → ℤ) (hv : ∀ i, |v i| ≤
      (radL ((L - 1) / 2) j (L ^ (n + 1 - j)) : ℤ)) :
      ZMod.piValMinAbs (fun i ↦ (v i : ZMod (P.levelSize n m' 0))) = v :=
    ZMod.piValMinAbs_intCast_of_two_mul_abs_lt fun i ↦ by have := hv i; omega
  have hQ := Qcomp_agree (P.chainScales n m).blockRadius inN log
    (expField h𝔤 1 b).toConfig (expField h𝔤 1 b').toConfig
    (LieSpace.valForm1L2 h𝔤 _ f) (LieSpace.valForm1L2 h𝔤 _ g) j (hs m hm) (hs m' hm') j
    (P.le_chainScales_k m hj) (P.le_chainScales_k m' hj) le_rfl
    (P.towerTranslationHom n m j a) (P.towerTranslationHom n m' j 0) (L ^ (n + 1 - j))
  rw [P.upN_towerTranslationHom hj] at hQ
  erw [P.upN_towerTranslationHom (m := m') hj] at hQ
  rw [hA, hA']
  refine congrArg (LieSpace.proj _) (hQ ?_ ?_ _ ?_ _).symm
  · intro v hv μ
    change (expField h𝔤 1 b').toConfig μ (ofs (P.towerTranslationHom n m' 0 0) v) =
      (expField h𝔤 1 b).toConfig μ (ofs (P.towerTranslationHom n m 0 a) v)
    simp only [GField.toConfig_apply, expField_apply, b', ofs, map_zero, zero_add, he v hv]
    rfl
  · intro v hv μ
    obtain ⟨p, t, hp, hp'⟩ :=
      exists_piValMinAbs_mul_add_blockOffset (pow_pos P.odd_L.pos _) hc v hv
    have hchart (l : ℕ) (x : Site ((P.chainScales n l).cellNum (n + 1))) :
        (P.towerBondChart n l 0 (Nat.zero_le _)).equiv (ofs x p, (μ, t)) =
          (μ, ofs (P.towerTranslationHom n l 0 x) v) := by
      simp only [towerBondChart, AddAction.FundamentalChart.prodSnd_equiv_apply,
        towerChart_equiv_apply, Site.cast_intCast, ofs, map_add,
        P.towerTranslationHom_intCast (Nat.zero_le _), add_assoc]
      refine Prod.ext rfl (congrArg (_ + ·) ?_)
      funext i
      simp only [Pi.add_apply, hp, Int.cast_add, Nat.cast_pow, Nat.sub_zero]
    have hx := hg (fun i ↦ (p i : ZMod ((P.chainScales n m').cellNum (n + 1)))) (μ, t)
    rw [hp'] at hx
    change LieSpace.val (g.ofLp (μ, ofs (P.towerTranslationHom n m' 0 0) v)) =
      LieSpace.val (f.ofLp (μ, ofs (P.towerTranslationHom n m 0 a) v))
    rw [← hchart m' 0, ← hchart m a]
    simpa only [ofs, zero_add, id] using congrArg LieSpace.val hx
  · intro i
    rw [Int.abs_eq_natAbs]
    have := natAbs_blockOffset_le P.odd_L.pow (d.2 i)
    omega

/-- **A row of the linearised average** (Core `def:operators`(i), `eq:composite-linear-part`): the
row at `(a, d)` is that of the composite average `Q_{n+1}(e^{iX})` at the bond of `T^{(n+1)}` at
the offset `d` from the cell `a` (`DomainSeq.Qseq_toLBond`). -/
theorem chainAverageAtL_apply_towerBondChart
    (X : Fin 4 × Site (P.levelSize n m 0) → LieSpace h𝔤)
    (f : LieSpace.L2 h𝔤 (Fin 4 × Site (P.levelSize n m 0)))
    (a : Site ((P.chainScales n m).cellNum (n + 1)))
    (d : Fin 4 × (Fin 4 → Fin (L ^ (n + 1 - (n + 1))))) :
    (P.chainAverageAtL n m X f).ofLp ((P.towerBondChart n m (n + 1) le_rfl).equiv (a, d)) =
      LieSpace.proj h𝔤
        (Qcomp (P.chainScales n m).blockRadius (P.chainScales n m).mT (P.chainScales n m).k
          (fun _ ↦ True) (fun W ↦ LogM (W : Matrix (Fin N) (Fin N) ℂ)) (expField h𝔤 1 X).toConfig
          (n + 1) (LieSpace.valForm1L2 h𝔤 _ f) d.1
            (ofs (P.towerTranslationHom n m (n + 1) a) fun i ↦ blockOffset _ (d.2 i))) := by
  rw [chainAverageAtL_apply, chainAverageAt_apply, chainTopRows_apply, DomainSeq.Qseq_toLBond]
  refine congrArg (LieSpace.proj h𝔤) (congrArg (Qcomp _ _ _ _ _ _ _ _ _) ?_)
  rw [Site.cast_cast, Site.cast_rfl]
  simp only [towerBondChart, AddAction.FundamentalChart.prodSnd_equiv_apply,
    towerChart_equiv_apply, Site.cast_intCast]
  rfl

/-- **One stencil for the linearised average of the chain** (Core `def:operators`(i); Supplement
`S-sec:symbols`, "Symbols"): there is a torus `𝕋_{m'}` of the chain such that on all the large tori
`X ↦ Q(e^{iX})` is a decimated bond-local stencil with the coefficients of `𝕋_{m'}`
(`isDecimatedBondLocalStencil_of_ofLp_eq_Qcomp`, `chainAverageAtL_apply_towerBondChart`). -/
theorem exists_isDecimatedBondLocalStencil_chainAverageAtL (n : ℕ) :
    ∃ m', ∀ᶠ m in atTop, IsDecimatedBondLocalStencil (P.towerBondChart n m 0 (Nat.zero_le _))
      (P.towerBondChart n m (n + 1) le_rfl) id (P.towerTranslationHom n m 0) ZMod.piValMinAbs
      Prod.fst (fun x ↦ ZMod.piValMinAbs x.2)
      (referenceStencilCoeff (P.towerBondChart n m' 0 (Nat.zero_le _))
        (P.towerBondChart n m' (n + 1) le_rfl) (P.chainAverageAtL n m'))
      (P.chainAverageAtL n m) := by
  have hK := P.tendsto_chainScales_cellNum n (n + 1)
  have hlarge := hK.eventually_gt_atTop (2 * (7 * ((L - 1) / 2) + 2))
  obtain ⟨m', hm', hc⟩ := (hlarge.and (hK.eventually_gt_atTop
    (2 * (radL ((L - 1) / 2) (n + 1) (L ^ (n + 1 - (n + 1))) + L ^ (n + 1))))).exists
  exact ⟨m', hlarge.mono fun m hm ↦ P.isDecimatedBondLocalStencil_of_ofLp_eq_Qcomp le_rfl hm hm' hc
    _ _ P.chainAverageAtL_apply_towerBondChart P.chainAverageAtL_apply_towerBondChart⟩

end ZeroCouplingSetting

end CoreLean.WilsonLoop
