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
(`levelBondChart_reference_agree`).

## Main statements

* `ofLp_reFormL2Operator_eq_of_re_eq`: the values of the operators of two forms at two bonds agree
  if their matrix elements with the forms carried by these bonds do.
* `ZeroCouplingSetting.levelBondChart_reference_agree`: functions on the bonds of a level related in
  the charts of the cells agree on a box.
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

omit [NeZero n] in
/-- The form carried by a bond: `δ_b X` has the value `X` at `b` and `0` elsewhere. -/
theorem valForm1L2_single_apply (b : Fin 4 × Site n) (X : LieSpace hG) (ν : Fin 4) (z : Site n) :
    LieSpace.valForm1L2 hG n (PiLp.single 2 b X) ν z =
      if (ν, z) = b then LieSpace.val X else 0 := by
  rw [LieSpace.valForm1L2_apply, PiLp.ofLp_single, Pi.single_apply]
  split <;> simp

end Rows

namespace ZeroCouplingSetting

open GridMaps LatticePaths
open scoped TowerAction LevelAction

attribute [local instance] AddAction.prodSnd

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {L : ℕ}
  (P : ZeroCouplingSetting G L) {n m m' j : ℕ}

local notation "h𝔤" => G.lieInput_of_compactSpace

local notation "cellForm" D => RealForm.piLp (fun _ : D ↦ LieSpace.realForm h𝔤) 2

/-- **The chart of the bonds of a level in offsets**: the bond `(μ, t)` of the cell `a` is the bond
in the direction `μ` at the offset `o(t)` from `L ψ a` (`levelBondChart_equiv_apply`). -/
theorem levelBondChart_equiv_apply_eq_ofs (hj : j ≤ n)
    (a : Site ((P.chainScales n m).cellNum (n + 1)))
    (d : Fin 4 × (Fin 4 → Fin (L ^ (n + 1 - j)))) :
    (P.levelBondChart n m j hj).equiv (a, d) =
      (d.1, ofs (P.levelFineSiteHom n m j a) fun i ↦ blockOffset _ (d.2 i)) := by
  rw [levelBondChart_equiv_apply]
  rfl

/-- **Functions on the bonds of a level related in the charts of the cells agree on a box**
(Supplement `S-sec:symbols`, "Cosets", "Symbols"): if `g` on the bonds of the level `j` of the
reference torus `𝕋_{m'}` has on the cell `p` the values of `f` on the cell of `𝕋_m` at the signed
representative of `p` from `a`, then `g` about `L ψ 0` and `f` about `L ψ a` have the same values
at the offsets bounded by `R` (`towerBondChart_reference_agree`, through
`levelBondChart_eq_map_towerBondChart`). -/
theorem levelBondChart_reference_agree (hj : j ≤ n) {R : ℕ}
    (hR : 2 * (R + L ^ (n + 1 - j)) < (P.chainScales n m').cellNum (n + 1)) {E : Type*}
    {a : Site ((P.chainScales n m).cellNum (n + 1))}
    {f : Fin 4 × Site (P.levelFineSize n m j) → E} {g : Fin 4 × Site (P.levelFineSize n m' j) → E}
    (hg : ∀ p d, g ((P.levelBondChart n m' j hj).equiv (p, d)) =
      f ((P.levelBondChart n m j hj).equiv (ofs a (ZMod.piValMinAbs p), d)))
    {z : Fin 4 → ℤ} (hz : ∀ i, |z i| ≤ R) (μ : Fin 4) :
    g (μ, ofs (P.levelFineSiteHom n m' j 0) z) = f (μ, ofs (P.levelFineSiteHom n m j a) z) := by
  have hcast (l : ℕ) (x : Site ((P.chainScales n l).cellNum (n + 1))) :
      (ofs (P.towerTranslationHom n l j x) z).cast (P.levelSize_eq_L_mul_cellNum n l j hj) =
        ofs (P.levelFineSiteHom n l j x) z := by
    unfold ofs
    rw [Site.cast_add, P.cast_towerTranslationHom hj, Site.cast_intCast]
  have h := P.towerBondChart_reference_agree (hj.trans n.le_succ) hR (a := a)
    (f := fun b ↦ f (b.1, b.2.cast (P.levelSize_eq_L_mul_cellNum n m j hj)))
    (g := fun b ↦ g (b.1, b.2.cast (P.levelSize_eq_L_mul_cellNum n m' j hj))) (fun p d ↦ ?_) hz μ
  · simpa only [hcast] using h
  · have e := hg p d
    rw [levelBondChart_eq_map_towerBondChart, levelBondChart_eq_map_towerBondChart] at e
    exact e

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
  set R := L ^ (n + 1 - j) + 4 * L with hRdef
  have hL := P.odd_L
  have hL1 : 1 ≤ L := hL.pos
  have hpow : L * (L ^ (n - j) + 2) = L ^ (n + 1 - j) + 2 * L := by
    rw [mul_add, ← pow_succ', show n - j + 1 = n + 1 - j by omega]
    ring
  have hρ : L ^ (n + 1 - j) + 3 * (L / 2) + 1 ≤ L * (L ^ (n - j) + 2) := by
    rw [hpow]
    omega
  have hR : L * (L ^ (n - j) + 2) + 3 * (L / 2) + 1 ≤ R := by
    rw [hpow]
    omega
  apply isDecimatedBondLocalStencil_of_reference
  intro b f a d g hg
  have hV := P.levelUnitDataAt_config_agree hj (P.agreeOn_expField_reference hf b a)
  simp only [bareMapFamily, LinearMap.coe_toContinuousLinearMap', levelReFormOperatorAt_def]
  refine ofLp_reFormL2Operator_eq_of_re_eq h𝔤 fun X ↦ congrArg Complex.re ?_
  -- the offset of the bond `b` from `L ψ a`, within the box
  set o : Fin 4 → ℤ := fun i ↦ blockOffset _ (d.2 i) with ho_def
  have ho (i : Fin 4) : |o i| ≤ L ^ (n + 1 - j) := by
    have h := natAbs_blockOffset_le hL.pow (d.2 i)
    rw [Int.abs_eq_natAbs]
    exact_mod_cast h.trans (Nat.div_le_self _ _ |>.trans (Nat.sub_le _ _))
  have hbound (l : ℕ) (h2R : 2 * R < P.levelFineSize n l j) {v : Fin 4 → ℤ}
      (hv : ∀ i, |v i| ≤ L ^ (n + 1 - j) + 4 * L) (i : Fin 4) :
      2 * |v i| < (P.levelFineSize n l j : ℤ) := by
    obtain ⟨F, hF⟩ : ∃ F, F = P.levelFineSize n l j := ⟨_, rfl⟩
    rw [← hF] at h2R ⊢
    have := hv i
    have h2R' : (2 * (L ^ (n + 1 - j) + 4 * L) : ℤ) < F := by exact_mod_cast h2R
    linarith
  have ho' (i : Fin 4) : |o i| ≤ ((L ^ (n + 1 - j) + 4 * L : ℕ) : ℤ) := by
    have := ho i
    push_cast
    linarith [(by positivity : (0 : ℤ) ≤ 4 * L)]
  -- the form carried by the bond, read about `L ψ p`, on any torus of the chain
  have hsingle (l : ℕ) (p : Site ((P.chainScales n l).cellNum (n + 1)))
      (h2R : 2 * R < P.levelFineSize n l j) (v : Fin 4 → ℤ)
      (hv : ∀ i, |v i| ≤ L ^ (n + 1 - j) + 4 * L) (ν : Fin 4) :
      LieSpace.valForm1L2 h𝔤 _ (PiLp.single 2 ((P.levelBondChart n l j hj).equiv (p, d)) X) ν
        (ofs (P.levelFineSiteHom n l j p) v) = if (ν, v) = (d.1, o) then LieSpace.val X else 0 := by
    rw [valForm1L2_single_apply, levelBondChart_equiv_apply_eq_ofs]
    refine if_congr ?_ rfl rfl
    simp only [Prod.mk.injEq]
    refine and_congr_right fun _ ↦ ⟨fun h ↦ funext fun i ↦ ?_, fun h ↦ h ▸ rfl⟩
    rw [← vma_ofs_sub _ v (hbound l h2R hv) i,
      ← vma_ofs_sub _ o (hbound l h2R fun i ↦ by exact_mod_cast ho' i) i, h]
  have hsupp (l : ℕ) (p : Site ((P.chainScales n l).cellNum (n + 1))) (ν : Fin 4)
      (z : Site (P.levelFineSize n l j))
      (hz : LieSpace.valForm1L2 h𝔤 _
        (PiLp.single 2 ((P.levelBondChart n l j hj).equiv (p, d)) X) ν z ≠ 0) :
      ∃ w : Fin 4 → ℤ, (∀ i, |w i| ≤ L ^ (n + 1 - j)) ∧ z = ofs (P.levelFineSiteHom n l j p) w := by
    rw [valForm1L2_single_apply, levelBondChart_equiv_apply_eq_ofs] at hz
    split_ifs at hz with h
    · exact ⟨o, ho, (Prod.mk.inj h).2⟩
    · exact absurd rfl hz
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
    (s' := P.levelTranslationHom n m' j 0) hρ hR hmρ hm'ρ hV ?_ ?_ (hsupp m a) (hsupp m' 0)).symm
  · exact fun v hv ν ↦ (hsingle m' 0 hm' v hv ν).trans (hsingle m a hm v hv ν).symm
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
  have hF : Tendsto (fun m ↦ P.levelFineSize n m j) atTop atTop :=
    hJ.const_mul_atTop' P.odd_L.pos
  have hK := P.tendsto_chainScales_cellNum n (n + 1)
  have hN : Tendsto (fun m ↦ P.levelSize n m 0) atTop atTop := by
    simpa only [Scales.cellNum_eq_nn (Nat.zero_le _)] using P.tendsto_chainScales_cellNum n 0
  have hmF := hF.eventually_gt_atTop (2 * (L ^ (n + 1 - j) + 4 * L))
  have hmJ := hJ.eventually_gt_atTop (2 * (L ^ (n - j) + 2))
  obtain ⟨m', hm', hm'ρ, hc, hf⟩ := (hmF.and <| hmJ.and <|
    (hK.eventually_gt_atTop (2 * (L ^ (n + 1 - j) + 4 * L + L ^ (n + 1 - j)))).and
    (hN.eventually_gt_atTop (2 * GridMaps.radL ((L - 1) / 2) j (L ^ (n + 1 - j) + 4 * L)))).exists
  exact ⟨_, _, _, _, P.hasStencilBlochVertexSymbolsAlong_of_reference
    (fun m ↦ bareMapFamily h𝔤 (P.levelReFormOperatorAt unitFormGauge n m j hj))
    ((hmF.and hmJ).mono fun m hm ↦
      P.isDecimatedBondLocalStencil_levelReFormOperatorAt_unitFormGauge hj hm.1 hm.2 hm' hm'ρ hc hf)
    (P.analyticAt_bareMapFamily_of_analyticAt_levelUnitData n m' j hj (β := unitFormGauge)
      fun hU h1 ↦ analyticAt_unitGaugeForm_levelUnitData hj hU h1).contDiffAt _ _⟩

end ZeroCouplingSetting

end CoreLean.WilsonLoop
