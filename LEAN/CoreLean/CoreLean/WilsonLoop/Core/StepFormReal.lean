module

public import CoreLean.WilsonLoop.Core.InnerLink
public import CoreLean.WilsonLoop.Core.CoordSettingStepAt
public import CoreLean.WilsonLoop.Core.UnitCovarianceBridge

@[expose] public section

/-!
# The quadratic form of a step is real at real fields

Core, `def:unit-form`, `prop:localised-action`: at a real background the form `⟨C(X), Δ C(X)⟩` of the unit lattice is real for a field `X` with values in `𝔤`. The clauses `ActStep.Bg` of the walks at the
background give this for the bonds of `𝖻^*(𝒪)`; the form reads a coordinate setting only through its reference configuration and its coarse bonds.

* `CoordSetting.Cmap_congr`: the map `C` of two settings with the same reference configuration and coarse bonds, at fields carried by the bonds of both.
* `ActStep.im_unitForm_formOf`: the form is real.
-/

open Set MeasureTheory

open scoped Classical Matrix Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkBridge WalkLocal PartitionUnity MultiscaleAverages
  RetainedGauge RetainedUnit RetainedVariational RetainedSmallField PairConcrete

open CoreLean.WilsonLoop (StepForms unitRealForm unitInnerMean lieForm extendFluct piOrthonormalCoords)

variable {N : ℕ} [NeZero N]

/-- **The map `C` of a coordinate setting reads the reference configuration and the coarse bonds**, at a form carried by the bonds `𝖻'^*` of both settings. -/
theorem _root_.CoreLean.RetainedUnit.CoordSetting.Cmap_congr {G : GaugeGroup N} {r₀ r₀' : ℝ} {h m k j : ℕ} {σ : CoordSetting G r₀ h m k j} {σ' : CoordSetting G r₀' h m k j}
    (hc : σ.cset = σ'.cset) (hV : σ.Vref = σ'.Vref) {X : Form1 N (nn h m k j)} (h1 : ∀ b ∉ σ.bStar, X b.1 b.2 = 0) (h2 : ∀ b ∉ σ'.bStar, X b.1 b.2 = 0) : σ.Cmap X = σ'.Cmap X := by
  unfold CoordSetting.Cmap
  rw [CoordSetting.restrictStar_eq_self σ h1, CoordSetting.restrictStar_eq_self σ' h2, CoordSetting.hmap_congr hc hV, CoordSetting.Qt_congr hV]

variable {G : GaugeGroup N} {hG : G.LieInput} {rM : ℝ} {F : ActNums} {S : SeqDom} {n : ℕ} {hj : n + 1 ≤ S.k}
  {mw : ℕ} {hmw : mw ≤ (oldSeq S n).mM} {hC : RetainedBaseCells (oldSeq S n) mw} {γ CD : ℝ}
  {L m : ℕ} [NeZero (L * m)] (e : nn (hS S) S.mT S.k n = L * m) {ΩD : Set (Tor (ellT S.L S.mT))} [Fact (S.IsWide ΩD)]
  (A : ActStep hG rM F hj hmw hC ΩD γ CD) {T : Finset (Fin 4 × Site (L * m))} {Φ : Quad (walkSeq S n mw hmw hC) N}
  {σ : CoordSetting G (r0 (hS S) rM) (hS S) S.mT S.k n}

/-- **The form of the unit lattice is real at a real field on the bonds of the step**, for every coordinate setting with the reference configuration and the coarse bonds of the background. -/
theorem ActStep.im_unitForm_formOf (hSb : bondsOf (S := S) e T ⊆ bStarO S n) (h : A.Bg (bondsOf e T) Φ σ) {rM' : ℝ} {τ : CoordSetting G (r0 (hS S) rM') (hS S) S.mT S.k n}
    (hV : τ.Vref = σ.Vref) (hc : ∀ c, c ∈ τ.cset ↔ c ∈ cO S n) (hb : ∀ b ∈ bO S n, b ∈ τ.bset) (B : T → GaugeGroup.LieSpace hG) :
    (unitForm hG S n ΩD Φ.U Φ.J τ (τ.Cmap (ActStep.formOf (S := S) e T B))).im = 0 := by
  have hO : bondsOf (S := S) e T ⊆ bO S n := fun b hb => (hSb hb).1
  have hz : ∀ b ∉ bStarO S n, ActStep.formOf (S := S) e T B b.1 b.2 = 0 := fun b hb => ActStep.formOf_of_notMem e B fun hb' => hb (hSb hb')
  obtain ⟨-, hσc, hσb⟩ := h.st
  have hcs : τ.cset = σ.cset := Finset.ext fun c => (hc c).trans (hσc c).symm
  have hst : ∀ {r : ℝ} (ρ : CoordSetting G r (hS S) S.mT S.k n), (∀ c, c ∈ ρ.cset ↔ c ∈ cO S n) → (∀ b ∈ bO S n, b ∈ ρ.bset) → ∀ b ∉ ρ.bStar, ActStep.formOf (S := S) e T B b.1 b.2 = 0 :=
    fun ρ hρ hρ' b hb => hz b fun hb' => hb ⟨hρ' b hb'.1, by
      rintro ⟨c, hc, he⟩
      exact hb'.2 ⟨c, (hρ c).1 hc, he⟩⟩
  rw [unitForm_congr hG S n ΩD Φ.U Φ.J hcs hV, CoordSetting.Cmap_congr hcs hV (hst τ hc hb) (hst σ hσc fun b hb => (hσb b).2 (Or.inl hb))]
  have hp : unitBil hG S n ΩD Φ.U Φ.J σ (σ.Cmap (ActStep.formOf e T B)) (σ.Cmap (ActStep.formOf e T B)) =
      (formB (A.dataOf e T B) (GB hG ΩD Φ σ (bondsOf e T) (A.dataOf e T B)) : ℂ) := by
    rw [← sum_ntr_eq_formB ((mem_realOn hG).1 (A.dataOf_mem e B)).2 (h.real _ (A.dataOf_mem e B)), ← A.formOfDataL_dataOf e hO B]
    exact (gammaS_pair hG (Nat.lt_of_succ_le hj) ΩD Φ.U Φ.J σ hO ((mem_realOn hG).1 (A.dataOf_mem e B)).2 _).symm
  change (unitBil hG S n ΩD Φ.U Φ.J σ (σ.Cmap (ActStep.formOf e T B)) (σ.Cmap (ActStep.formOf e T B))).im = 0
  rw [hp, Complex.ofReal_im]

end WalkFamilies

end CoreLean

end
