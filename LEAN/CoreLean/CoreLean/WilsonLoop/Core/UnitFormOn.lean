module

public import CoreLean.WilsonLoop.Core.StepUnitFormBridge
public import CoreLean.WilsonLoop.Core.UnitCovariance

@[expose] public section

/-!
# The Form of the Unit Lattice on a Dirichlet Domain

For a step on a support (Core, `def:step-setting`) the operators `(QG_1Q^*)^{-1}` and `H_1` of `eq:unit-form` are those of the Dirichlet domain `Ω_D`
of the step (`def:dirichlet-domain`): `G_1` is compressed to the forms on `Ω_D`, and the inverse of `QG_1Q^*` to the retained bonds. The functions on the
layers, the maps `h` and `C̃^{(2)}`, the gauge-fixing form, and the projection `C` read the average `V^{(n)} = M^n(𝐔)` only and are those of the data
(`UnitFormData`).

* `UnitFormData.formsOn`: the form of the unit lattice of the data on `Ω_D`, with `𝖺 = 1`, and its projection `C`.
* `UnitFormData.formOn_cast_eq_unitBil`, `DomainSeq.formOn_stepData_eq_unitBil`: on the functions on `𝖻(𝒪)` it is the symmetrisation of the form
  `unitBil` of `eq:unit-form`, on every domain.

## References

* Core, `def:dirichlet-domain`, `def:unit-form`, `def:step-setting`.
-/

open Matrix

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

variable {N : ℕ}

open Lattices SequenceIndex SequenceAverages MultiscaleAverages BlockPaths AverageHolo ConcretePairing PairConcrete RetainedGauge

namespace WilsonLoop

open RetainedUnit

namespace UnitFormData

section Def

variable [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) {L m : ℕ} [NeZero (L * m)] (d : UnitFormData N L m) (ΩD : Set (Tor (Lattices.ellT d.S.L d.S.mT)))

/-- The first term `⟨B, ((QG_1Q^*)^{-1} - 𝖺)B'⟩` of `eq:unit-form` with the operators on `Ω_D` and `𝖺 = 1`. -/
def blockOn : LinearMap.BilinForm ℂ (Form1 N (L * m)) :=
  (pairLB d.S N).compl₁₂ d.embed ((WalkLocal.retainedLayerInverseL (S := d.S) hG ΩD d.U (WalkLocal.dirichletG1 (S := d.S) hG ΩD d.U d.J) -
    mulW (fun c : LBond d.S => (((c.ac : ℝ) : ℂ) ^ 2)⁻¹)) ∘ₗ d.embed)

/-- The second term `⟨H_1hC̃^{(2)}(B, B'), 𝐉⟩` of `eq:unit-form` with the operator `H_1` on `Ω_D`. -/
def currentOn : LinearMap.BilinForm ℂ (Form1 N (L * m)) :=
  (unitC2Bilin d.r L d.config).compr₂ ((pairForm1 (aC d.S)).flip d.J ∘ₗ WalkLocal.dirichletH1 (S := d.S) hG ΩD d.U d.J ∘ₗ d.embed ∘ₗ
    (unitH d.r L d.config d.sets.coarse).toLinearMap)

/-- The bilinear form whose diagonal is the right side of `eq:unit-form` on `Ω_D`. -/
def sumOn : LinearMap.BilinForm ℂ (Form1 N (L * m)) :=
  d.blockOn hG ΩD - (2 : ℂ) • d.currentOn hG ΩD + unitGaugeForm L d.config d.gaugeSites

/-- **The form of the unit lattice on the Dirichlet domain `Ω_D`** (Core, `def:unit-form`, `def:step-setting`), with its projection `C`: the symmetric
bilinear form whose diagonal is the right side of `eq:unit-form`. -/
def formsOn : StepForms hG (L * m) where
  form := (2 : ℂ)⁻¹ • (d.sumOn hG ΩD + (d.sumOn hG ΩD).flip)
  proj := d.proj
  isSymm := ⟨fun B B' => by simp [LinearMap.BilinForm.flip_apply, add_comm]⟩

variable {hG d ΩD}

theorem formsOn_apply (B B' : Form1 N (L * m)) :
    (d.formsOn hG ΩD).form B B' = (2 : ℂ)⁻¹ * (d.sumOn hG ΩD B B' + d.sumOn hG ΩD B' B) := by
  simp [formsOn, LinearMap.BilinForm.flip_apply, mul_add]

/-- The form depends on the data and the domain only. -/
theorem formsOn_congr {d' : UnitFormData N L m} (h : d' = d) {ΩD' : Set (Tor (Lattices.ellT d'.S.L d'.S.mT))} (hΩ : HEq ΩD' ΩD) (B B' : Form1 N (L * m)) :
    (d'.formsOn hG ΩD').form B B' = (d.formsOn hG ΩD).form B B' := by
  subst h
  rw [eq_of_heq hΩ]

/-- **The form on `Ω_D` is invariant under the transport of the block lattice.** -/
theorem formsOn_cast {L' m' : ℕ} [NeZero (L' * m')] (eL : L = L') (e : m = m') (h : L * m = L' * m') (B B' : Form1 N (L * m)) :
    ((d.cast eL e).formsOn hG ΩD).form (Form1.cast h B) (Form1.cast h B') = (d.formsOn hG ΩD).form B B' := by
  subst eL e
  exact formsOn_congr (cast_rfl d) HEq.rfl B B'

end Def

variable [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) {S : SeqDom} {n : ℕ} {hn : n < S.k}
  {r : ℝ} {U : Config N (SequenceAverages.N0 (oldSeq S n))} {J : Form1 N (SequenceAverages.N0 (oldSeq S n))}
  {sets : CoordinateSets S.L (nn (hS S) S.mT S.k (n + 1))} {rM : ℝ} {σ : CoordSetting G (r0 (hS S) rM) (hS S) S.mT S.k n}
  {B B' : Form1 N (nn (hS S) S.mT S.k n)}

/-- **The unsymmetrised form on `Ω_D` is `unitBil`** (Core, `eq:unit-form`) on the forms on `𝖻(𝒪)`, if `σ` is a coordinate setting of the data. -/
theorem sumOn_ofSeqDom (ΩD : Set (Tor (Lattices.ellT S.L S.mT))) (hσ : σ.IsUnitFormSetting hn r U sets) (hB : ∀ b ∉ bO S n, B b.1 b.2 = 0)
    (hB' : ∀ b ∉ bO S n, B' b.1 b.2 = 0) :
    (ofSeqDom S n hn r U J sets).sumOn hG ΩD (Form1.cast (S.nn_eq_L_mul hn) B) (Form1.cast (S.nn_eq_L_mul hn) B') = unitBil hG S n ΩD U J σ B B' := by
  have hm := two_le_nn (hS S) S.mT S.k (n + 1)
  have hsupp : ∀ b ∉ bO S n, (σ.hmap fun c ↦ Ct2bil σ.Vref B B' (cm (hS S) S.mT S.k n c) c.1 (hS S)) b.1 b.2 = 0 := by
    refine fun b hb ↦ hmap_apply_not_central σ _ ?_
    rintro ⟨c, hc, he⟩
    rw [Prod.mk.eta] at he
    exact hb (he ▸ hσ.central_mem c hc)
  have hagree := fun c hc ↦ cast_apply_eq_of_inBc_cm (S.nn_eq_L_mul hn) hn (hσ.Vref_eqOn_coarse c hc)
  have e1 : (ofSeqDom S n hn r U J sets).blockOn hG ΩD (Form1.cast (S.nn_eq_L_mul hn) B) (Form1.cast (S.nn_eq_L_mul hn) B') =
      SequenceIndex.pairLB (oldSeq S n) N (embB S n B) (firstOp hG S n ΩD U J (embB S n B')) := by
    rw [embB_eq_layerEmbed (S.nn_eq_L_mul hn) hB, embB_eq_layerEmbed (S.nn_eq_L_mul hn) hB']
    rfl
  have e2 : (ofSeqDom S n hn r U J sets).currentOn hG ΩD (Form1.cast (S.nn_eq_L_mul hn) B) (Form1.cast (S.nn_eq_L_mul hn) B') =
      pairForm1 (aC (oldSeq S n)) (WalkLocal.dirichletH1 (S := oldSeq S n) hG ΩD U J
        (embB S n (σ.hmap fun c ↦ Ct2bil σ.Vref B B' (cm (hS S) S.mT S.k n c) c.1 (hS S)))) J := by
    rw [embB_eq_layerEmbed (S.nn_eq_L_mul hn) hsupp, cast_hmap_Ct2bil_eq_unitH_unitC2Bilin _ hn σ hσ.loops, unitH_congr_config S.L_odd hm hagree,
      unitH_congr fun c hc ↦ unitC2Bilin_apply_congr_config S.L_odd hm (hagree c hc) _ _, hσ.cset_eq]
    rfl
  simp only [sumOn, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply]
  rw [e1, e2, unitGaugeForm_ofSeqDom hσ.Vref_eqOn_layer, unitBil, smul_eq_mul]

end UnitFormData

namespace DomainSeq

variable {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} {D : DomainSeq S e he R} [NeZero R] {r : ℝ} {n : ℕ} {hn : n + 1 ≤ S.k} {U : Config N S.size}
  {J : Form1 N S.size} [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) {rM : ℝ}
  {σ : CoordSetting G (r0 (hS D.toSeqDom) rM) (hS D.toSeqDom) D.toSeqDom.mT D.toSeqDom.k n} {X X' : Form1 N (nn (hS D.toSeqDom) D.toSeqDom.mT D.toSeqDom.k n)}

/-- **The form of a step on `Ω_D` is the symmetrisation of `unitBil`** (Core, `eq:unit-form`) on the forms on `𝖻(𝒪)`, at a coordinate setting of the
data. -/
theorem formOn_stepData_eq_unitBil (ΩD : Set (Tor (Lattices.ellT D.toSeqDom.L D.toSeqDom.mT)))
    (hσ : σ.IsUnitFormSetting (hn) r (U.cast (D.size_eq_N0_oldSeq n)) ((D.stepCoordinateSets n hn).cast D.toSeqDom_L.symm (D.cellNum_eq_nn hn)))
    (hX : ∀ b ∉ bO D.toSeqDom n, X b.1 b.2 = 0) (hX' : ∀ b ∉ bO D.toSeqDom n, X' b.1 b.2 = 0) :
    ((D.stepData r n hn U J).formsOn hG ΩD).form (Form1.cast (D.nn_toSeqDom_eq_L_mul_cellNum hn) X) (Form1.cast (D.nn_toSeqDom_eq_L_mul_cellNum hn) X') =
      (2 : ℂ)⁻¹ * (unitBil hG D.toSeqDom n ΩD (U.cast (D.size_eq_N0_oldSeq n)) (Form1.cast (D.size_eq_N0_oldSeq n) J) σ X X' +
        unitBil hG D.toSeqDom n ΩD (U.cast (D.size_eq_N0_oldSeq n)) (Form1.cast (D.size_eq_N0_oldSeq n) J) σ X' X) := by
  refine (UnitFormData.formsOn_cast (hG := hG) (d := D.stepData r n hn U J) (ΩD := ΩD) D.toSeqDom_L.symm (D.cellNum_eq_nn hn)
    (congrArg₂ (· * ·) D.toSeqDom_L.symm (D.cellNum_eq_nn hn)) _ _).symm.trans ?_
  rw [Form1.cast_cast, Form1.cast_cast]
  have hΩ : HEq (α := Set (Tor (Lattices.ellT D.toSeqDom.L D.toSeqDom.mT))) ΩD ΩD := HEq.rfl
  refine (UnitFormData.formsOn_congr (hG := hG) (d' := (D.stepData r n hn U J).cast D.toSeqDom_L.symm (D.cellNum_eq_nn hn)) (ΩD' := ΩD)
    (d := UnitFormData.ofSeqDom D.toSeqDom n hn r (U.cast (D.size_eq_N0_oldSeq n)) (Form1.cast (D.size_eq_N0_oldSeq n) J)
      ((D.stepCoordinateSets n hn).cast D.toSeqDom_L.symm (D.cellNum_eq_nn hn))) (ΩD := ΩD) (D.stepData_cast r hn U J) hΩ _ _).trans ?_
  refine (UnitFormData.formsOn_apply (hG := hG) (d := UnitFormData.ofSeqDom D.toSeqDom n hn r (U.cast (D.size_eq_N0_oldSeq n))
    (Form1.cast (D.size_eq_N0_oldSeq n) J) ((D.stepCoordinateSets n hn).cast D.toSeqDom_L.symm (D.cellNum_eq_nn hn))) (ΩD := ΩD) _ _).trans ?_
  exact congrArg₂ (fun a b => (2 : ℂ)⁻¹ * (a + b)) (UnitFormData.sumOn_ofSeqDom hG ΩD hσ hX hX') (UnitFormData.sumOn_ofSeqDom hG ΩD hσ hX' hX)

end DomainSeq

end WilsonLoop

end CoreLean

end
