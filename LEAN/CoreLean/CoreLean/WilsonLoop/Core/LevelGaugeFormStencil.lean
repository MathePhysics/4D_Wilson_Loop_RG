module

public import CoreLean.WilsonLoop.Core.ChainReferenceStencil
public import CoreLean.WilsonLoop.Core.LevelConfigAgreement
public import CoreLean.WilsonLoop.Core.LevelFormOperatorsAnalytic
public import CoreLean.WilsonLoop.Core.StepFormTermsAnalytic
public import CoreLean.WilsonLoop.Core.TorusUnitDataLatticeSymm
public import CoreLean.WilsonLoop.Core.UnitGaugeFormTransfer
public import CoreLean.WilsonLoop.ForMathlib.Analysis.InnerProductSpace.PiLpSingle

/-!
# The gauge-fixing term of the form of a level as a stencil on one reference torus

Core `def:unit-form`(i), `eq:unit-gauge-fixing`, `thm:unit-lattice`(iii), (iv); Supplement
`S-sec:symbols` ("Symbols"), `S-eq:vertex-symbols`.  The operator `M_gauge(e^{iz})` of the real part
of the gauge-fixing term `𝐆^{(2)}` of the form of the level `j` (`levelReFormOperatorAt` at
`unitFormGauge`), as a function of the fine field `z`, is a decimated bond-local stencil, with the
coefficients of the same operator on one reference torus of the chain
(`isDecimatedBondLocalStencil_levelReFormOperatorAt_unitFormGauge`); so its vertices at the Bloch
waves have symbols along the chain (`exists_hasBlochVertexSymbolsAlong_unitFormGauge`).

A row of `M_gauge` at a bond `b` is read through its matrix elements, the real parts of
`𝐆^{(2)}(f, δ_b X)` (`ofLp_reFormL2Operator_eq_of_re_eq`).  The form `δ_b X` is carried by `b`, so
`𝐆^{(2)}(f, δ_b X)` is one function of the configuration and of `f` on a box about `b`
(`unitGaugeForm_univ_eq_of_agree`): on the torus of the chain about the cell of `b`, and on the
reference torus about its origin, the averaged configurations agree on the box
(`levelUnitDataAt_config_agree`, `agreeOn_expField_reference`), and so do the forms
(`levelBondChart_reference_agree`); the form `δ_b X` is read about the cell of `b` by
`valForm1L2_single_levelBondChart_ofs`.

## Main statements

* `ofLp_reFormL2Operator_eq_of_re_eq`: the values of the operators of two forms at two bonds agree
  if their matrix elements with the forms carried by these bonds do.
* `ZeroCouplingSetting.isDecimatedBondLocalStencil_levelReFormOperatorAt_unitFormGauge`: the
  operator of the gauge-fixing term is a decimated bond-local stencil with the coefficients of a
  reference torus.
* `ZeroCouplingSetting.exists_hasBlochVertexSymbolsAlong_unitFormGauge`: the symbols of its
  vertices at the Bloch waves.

## References

* Core (`BALABAN_CORE.tex`) `def:unit-form`(i), `eq:unit-gauge-fixing`, `thm:unit-lattice`(iii),
  (iv), `prop:relative-average`(viii).
* Supplement (`BALABAN_SUPPLEMENT.tex`) `S-sec:symbols` ("Symbols"), `S-eq:vertex-symbols`.
-/

@[expose] public section

open Filter
open scoped RealInnerProductSpace LinearMap.ModuleTopology

noncomputable section

namespace CoreLean.WilsonLoop

open GaugeGroup

/-! ### The values of the operator of a form at a bond -/

section Rows

variable {N : ℕ} {G : GaugeGroup N} (hG : G.LieInput) {n n' : ℕ} [NeZero n] [NeZero n']

/-- **The values of the operators of two forms at two bonds agree if their matrix elements with the
forms carried by these bonds do**: `(M_β f)(b) = (M_{β'} f')(b')` if
`Re β(f, δ_b X) = Re β'(f', δ_{b'} X)` for all `X ∈ 𝔤`, since `⟪(M_β f)(b), X⟫ = ⟪M_β f, δ_b X⟫`
(`PiLp.inner_single_right`, `inner_reFormL2Operator_apply`). -/
theorem ofLp_reFormL2Operator_eq_of_re_eq {β : LinearMap.BilinForm ℂ (Form1 N n)}
    {β' : LinearMap.BilinForm ℂ (Form1 N n')} {f : LieSpace.L2 hG (Fin 4 × Site n)}
    {f' : LieSpace.L2 hG (Fin 4 × Site n')} {b : Fin 4 × Site n} {b' : Fin 4 × Site n'}
    (h : ∀ X : LieSpace hG,
      (β (LieSpace.valForm1L2 hG n f) (LieSpace.valForm1L2 hG n (PiLp.single 2 b X))).re =
        (β' (LieSpace.valForm1L2 hG n' f') (LieSpace.valForm1L2 hG n' (PiLp.single 2 b' X))).re) :
    (reFormL2Operator hG β f).ofLp b = (reFormL2Operator hG β' f').ofLp b' :=
  ext_inner_right ℝ fun X ↦ by
    rw [← PiLp.inner_single_right, ← PiLp.inner_single_right, inner_reFormL2Operator_apply,
      inner_reFormL2Operator_apply, h]

end Rows

namespace ZeroCouplingSetting

open GridMaps LatticePaths
open scoped TowerAction LevelAction

attribute [local instance] AddAction.prodSnd

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {L : ℕ}
  (P : ZeroCouplingSetting G L) {n m m' j : ℕ}

local notation "h𝔤" => G.lieInput_of_compactSpace

local notation "cellForm" D => RealForm.piLp (fun _ : D ↦ LieSpace.realForm h𝔤) 2

/-- **The operator of the gauge-fixing term is a decimated bond-local stencil** (Core
`def:unit-form`(i), `eq:unit-gauge-fixing`, `prop:relative-average`(viii); Supplement
`S-sec:symbols`, "Symbols", `S-eq:vertex-symbols`): on a torus `𝕋_m` of the chain, the family
`z ↦ M_gauge(e^{iz})` of the operators of the real part of `𝐆^{(2)}` of the level `j`
(`levelReFormOperatorAt` at `unitFormGauge`) is a decimated bond-local stencil in the fine field
`z`, with the coefficients of the same family on a reference torus `𝕋_{m'}`
(`referenceStencilCoeff`).  The row at a bond `b` of a cell `a` is read through the matrix elements
`Re 𝐆^{(2)}(f, δ_b X)` (`ofLp_reFormL2Operator_eq_of_re_eq`), which are one function of the data on
the box of radius `R = L^{n+1-j} + 4L` about `L ψ a` (`unitGaugeForm_univ_eq_of_agree`, with
`ρ = L^{n-j} + 2` sites of `T^{(j+1)}` about `ψ a`); the averaged configurations
(`levelUnitDataAt_config_agree`) and the forms (`levelBondChart_reference_agree`) agree on it.  Both
tori must hold the box without overlap, and the reference torus also the fine box below it. -/
theorem isDecimatedBondLocalStencil_levelReFormOperatorAt_unitFormGauge (hj : j ≤ n)
    (hm : 2 * (L ^ (n + 1 - j) + 4 * L) < P.levelFineSize n m j)
    (hmρ : 2 * (L ^ (n - j) + 2) < (P.chainScales n m).cellNum (j + 1))
    (hm' : 2 * (L ^ (n + 1 - j) + 4 * L) < P.levelFineSize n m' j)
    (hm'ρ : 2 * (L ^ (n - j) + 2) < (P.chainScales n m').cellNum (j + 1))
    (hc : 2 * (L ^ (n + 1 - j) + 4 * L + L ^ (n + 1 - j)) < (P.chainScales n m').cellNum (n + 1))
    (hf : 2 * radL ((L - 1) / 2) j (L ^ (n + 1 - j) + 4 * L) < P.levelSize n m' 0) :
    IsDecimatedBondLocalStencil (P.levelBondChart n m j hj) (P.levelBondChart n m j hj) id
      (P.towerTranslationHom n m 0) ZMod.piValMinAbs Prod.fst (fun x ↦ ZMod.piValMinAbs x.2)
      (referenceStencilCoeff (P.levelBondChart n m' j hj) (P.levelBondChart n m' j hj)
        (bareMapFamily h𝔤 (P.levelReFormOperatorAt unitFormGauge n m' j hj)))
      (bareMapFamily h𝔤 (P.levelReFormOperatorAt unitFormGauge n m j hj)) := by
  have hL := P.odd_L
  have hL1 : 1 ≤ L := hL.pos
  have hpow : L * (L ^ (n - j) + 2) = L ^ (n + 1 - j) + 2 * L := by
    rw [mul_add, ← pow_succ', show n - j + 1 = n + 1 - j by omega]
    ring
  have hρ : (L ^ (n + 1 - j) - 1) / 2 + 3 * (L / 2) + 1 ≤ L * (L ^ (n - j) + 2) := by
    rw [hpow]
    omega
  have hR : L * (L ^ (n - j) + 2) + 3 * (L / 2) + 1 ≤ L ^ (n + 1 - j) + 4 * L := by
    rw [hpow]
    omega
  set R := L ^ (n + 1 - j) + 4 * L
  -- the offsets bounded by `R` are smaller than half the side
  have hbound (l : ℕ) (h2R : 2 * R < P.levelFineSize n l j) {v : Fin 4 → ℤ}
      (hv : ∀ i, |v i| ≤ R) (i : Fin 4) : 2 * |v i| < P.levelFineSize n l j := by
    generalize P.levelFineSize n l j = F at h2R ⊢
    have h2R' : 2 * (R : ℤ) < F := by exact_mod_cast h2R
    linarith [hv i]
  apply isDecimatedBondLocalStencil_of_reference
  intro b f a d g hg
  have hV := P.levelUnitDataAt_config_agree hj (P.agreeOn_expField_reference hf b a)
  simp only [bareMapFamily, LinearMap.coe_toContinuousLinearMap', levelReFormOperatorAt_def]
  refine ofLp_reFormL2Operator_eq_of_re_eq h𝔤 fun X ↦ congrArg Complex.re ?_
  have hs (l : ℕ) (U : Config N (P.levelSize n l 0)) :
      (P.levelUnitDataAt n l j hj U).gaugeSites = Finset.univ :=
    gaugeSites_torusUnitData ..
  dsimp only [unitFormGauge]
  rw [hs, hs, unitGaugeForm_comm, unitGaugeForm_comm (LieSpace.valForm1L2 h𝔤 _ g)]
  have : NeZero (L * (P.chainScales n m).cellNum (j + 1)) :=
    ⟨Nat.mul_ne_zero hL.pos.ne' (NeZero.ne _)⟩
  have : NeZero (L * (P.chainScales n m').cellNum (j + 1)) :=
    ⟨Nat.mul_ne_zero hL.pos.ne' (NeZero.ne _)⟩
  refine (unitGaugeForm_univ_eq_of_agree hL (s := P.levelTranslationHom n m j a)
    (s' := P.levelTranslationHom n m' j 0) hρ hR hmρ hm'ρ hV ?_ ?_
    (fun _ _ hz ↦ P.exists_ofs_of_valForm1L2_single_levelBondChart_ne_zero hj a d X hz)
    (fun _ _ hz ↦ P.exists_ofs_of_valForm1L2_single_levelBondChart_ne_zero hj 0 d X hz)).symm
  · exact fun v hv ν ↦
      (P.valForm1L2_single_levelBondChart_ofs hj 0 d X (hbound m' hm' hv) ν).trans
        (P.valForm1L2_single_levelBondChart_ofs hj a d X (hbound m hm hv) ν).symm
  · exact fun v hv ν ↦ congrArg LieSpace.val
      (P.levelBondChart_reference_agree hj hc (f := f.ofLp) (g := g.ofLp) hg hv ν)

/-- **The symbols of the vertices of the gauge-fixing term** (Supplement `S-sec:symbols`,
"Symbols", `S-eq:vertex-symbols`; Core `def:unit-form`(i), `thm:unit-lattice`(iii), (iv)): along
the chain, the operators `M_gauge(e^{iz})` of the real part of `𝐆^{(2)}` of the level `j` have
vertices at the Bloch waves with symbols.  The stencil is that of
`isDecimatedBondLocalStencil_levelReFormOperatorAt_unitFormGauge` on one reference torus large
enough, where the operator is analytic at the trivial configuration
(`analyticAt_bareMapFamily_of_analyticAt_levelUnitData`). -/
theorem exists_hasBlochVertexSymbolsAlong_unitFormGauge (hj : j ≤ n) :
    ∃ g₁ g₁' g₁₀ g₂, HasBlochVertexSymbolsAlong atTop
      (fun m ↦ P.levelBondChart n m j hj) (fun m ↦ P.levelBondChart n m j hj)
      (fun m ↦ P.towerBondChart n m 0 (Nat.zero_le _))
      (fun m ↦ cellForm (Fin 4 × Site (P.levelFineSize n m j)))
      (fun m ↦ cellForm (Fin 4 × Site (P.levelFineSize n m j)))
      (fun m ↦ RealForm.pi fun _ : Fin 4 × Site (P.levelSize n m 0) ↦ LieSpace.realForm h𝔤)
      (fun m _ ↦ bareMapFamily h𝔤 (P.levelReFormOperatorAt unitFormGauge n m j hj))
      g₁ g₁' g₁₀ g₂ := by
  have hJ := P.tendsto_chainScales_cellNum n (j + 1)
  have hF := P.tendsto_levelFineSize n j
  have hK := P.tendsto_chainScales_cellNum n (n + 1)
  have hN := P.tendsto_levelSize n (Nat.zero_le (n + 1))
  have hmF := hF.eventually_gt_atTop (2 * (L ^ (n + 1 - j) + 4 * L))
  have hmJ := hJ.eventually_gt_atTop (2 * (L ^ (n - j) + 2))
  obtain ⟨m', hm', hm'ρ, hc, hf⟩ := (hmF.and <| hmJ.and <|
    (hK.eventually_gt_atTop (2 * (L ^ (n + 1 - j) + 4 * L + L ^ (n + 1 - j)))).and
    (hN.eventually_gt_atTop (2 * GridMaps.radL ((L - 1) / 2) j (L ^ (n + 1 - j) + 4 * L)))).exists
  exact ⟨_, _, _, _, (P.hasStencilBlochVertexSymbolsAlong_of_reference (Nat.zero_le _)
    (LieSpace.realForm h𝔤)
    (fun m ↦ bareMapFamily h𝔤 (P.levelReFormOperatorAt unitFormGauge n m j hj))
    ((hmF.and hmJ).mono fun m hm ↦
      P.isDecimatedBondLocalStencil_levelReFormOperatorAt_unitFormGauge hj hm.1 hm.2 hm' hm'ρ hc hf)
    (contDiffAt_referenceStencilCoeff _ _
      (P.analyticAt_bareMapFamily_of_analyticAt_levelUnitData n m' j hj (β := unitFormGauge)
        fun hU h1 ↦ analyticAt_unitGaugeForm_levelUnitData hj hU h1).contDiffAt)
      _ _).hasBlochVertexSymbolsAlong⟩

end ZeroCouplingSetting

end CoreLean.WilsonLoop
