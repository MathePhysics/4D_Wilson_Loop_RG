module

public import CoreLean.RetainedFluctuationPropagatorRegionalPlaquettes
public import CoreLean.WilsonLoop.Core.FlowStep
public import CoreLean.WilsonLoop.Core.ResponseOperator
public import CoreLean.WilsonLoop.Core.SupportedConfigBridge

/-!
# The form of a step of the collar flow as a lift

Core, `lem:collar-flow`, `eq:flow-equation`, `eq:response-identity`.  On the bonds of `Y'` the form
`δ = 𝓡𝒜 + H₁𝔏(E + R)` is the lift `H₁𝔡` of the datum `𝔡 = Q𝒜 + 𝔏(E + R)`; on the other bonds it is
`𝒜`.

## Main statements

* `CoreLean.WilsonLoop.LocalisedSetting.restrictOn_flowForm`: the form on the bonds of `Y'`.
* `CoreLean.WilsonLoop.LocalisedSetting.flowForm_apply_of_notMem`: the form on the other bonds.

## References

* Core `lem:collar-flow`, `eq:response-operator`, `eq:response-identity`.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators PairConcrete WalkLocal
  RetainedVariational RetainedGauge Blocks SmallFieldBlocks SFBounds

variable {N : ℕ} [NeZero N]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

section Torus

variable {G : GaugeGroup N} {S : SeqDom} {hG : G.LieInput} {Ω : Set (Tor (ellT S.L S.mT))}
  {V : Config N (SequenceAverages.N0 S)} {J : Form1 N (SequenceAverages.N0 S)}

/-- The lift vanishes on the bonds which are not bonds of the domain. -/
theorem dirichletH1_apply_of_notMem (d : LBond S → Mat) {μ : Fin 4}
    {x : Site (SequenceAverages.N0 S)} (hx : x ∉ bondsOf (S.ef ⁻¹' Ω) μ) :
    dirichletH1 hG Ω V J d μ x = 0 := by
  have hp : piF1 hG (S.ef ⁻¹' Ω) (dirichletH1 hG Ω V J d) = dirichletH1 hG Ω V J d :=
    piF1_dirichletG1 (J := J) (ΩD := Ω) (V := V) (hG := hG) _
  exact eq_zero_of_piF1_eq_of_not_bondOf hp hx

/-- On the bonds of the domain the continued response and a lift are the lift of the sum of the data
(Core, `eq:response-identity`). -/
theorem continuedResponseOperator_add_dirichletH1_apply (hRM : 2 * S.L ≤ S.R * S.L ^ S.mM)
    (hW : WideDom S (S.ef ⁻¹' Ω)) (c : Form1 N (SequenceAverages.N0 S)) (d : LBond S → Mat) {μ : Fin 4}
    {x : Site (SequenceAverages.N0 S)} (hx : x ∈ bondsOf (S.ef ⁻¹' Ω) μ) :
    continuedResponseOperator hG Ω V J c μ x + dirichletH1 hG Ω V J d μ x =
      dirichletH1 hG Ω V J
        (fun b ↦ Qseq S (fun _ ↦ True) (fun W ↦ LogM (W : Mat)) V c b + d b) μ x := by
  rw [continuedResponseOperator_apply_eq_responseOperator hRM hW c hx]
  have h : (fun b ↦ Qseq S (fun _ ↦ True) (fun W ↦ LogM (W : Mat)) V c b + d b) =
      Qseq S (fun _ ↦ True) (fun W ↦ LogM (W : Mat)) V c + d := rfl
  rw [h, map_add]
  rfl

end Torus

namespace LocalisedSetting

variable {G : GaugeGroup N} {S : Scales} {e e' : ℕ} {he : e ≤ S.mT} {he' : e' ≤ S.mT} {R R' : ℕ}
  [NeZero R'] {𝔖 : LocalisedSetting he R he' R'} {hG : G.LieInput} {e₁ : ℕ} {he₁ : e₁ ≤ e'}

/-- The bonds of `Y'` on the lattice of the operators. -/
theorem cast_mem_bondsOf_toTorus_iff {μ : Fin 4} {x : Site S.size} :
    x.cast (𝔖.D'.reblock e₁ he₁).size_eq_N0 ∈
        bondsOf ((𝔖.D'.reblock e₁ he₁).toSeqDom.ef ⁻¹' S.toTorus 𝔖.Y) μ ↔ (μ, x) ∈ bondsIn 𝔖.Y := by
  rw [DomainSeq.ef_preimage_toTorus]
  exact cast_mem_supportBondSet (𝔖.D'.reblock e₁ he₁).toSeqDom
    (𝔖.D'.reblock e₁ he₁).size_eq_N0 𝔖.Y (μ := μ) (x := x)

/-- The lift vanishes on the bonds which are not bonds of `Y'`. -/
theorem lift_apply_of_notMem {U W : Config N S.size} {A : Form1 N S.size}
    (d : LBond (𝔖.D'.reblock e₁ he₁).toSeqDom → Mat) {μ : Fin 4} {x : Site S.size}
    (hx : (μ, x) ∉ bondsIn 𝔖.Y) : 𝔖.lift hG he₁ U A W d μ x = 0 := by
  have hx' : x.cast (𝔖.D'.reblock e₁ he₁).size_eq_N0 ∉
      bondsOf ((𝔖.D'.reblock e₁ he₁).toSeqDom.ef ⁻¹' S.toTorus 𝔖.Y) μ :=
    fun h ↦ hx (cast_mem_bondsOf_toTorus_iff.1 h)
  rw [lift, Form1.cast_apply_eq]
  exact dirichletH1_apply_of_notMem d hx'

/-- **The form of a step on the bonds outside `Y'`** (Core, `eq:response-operator`) is `𝒜`. -/
theorem flowForm_apply_of_notMem {U W : Config N S.size} {A A₂ H : Form1 N S.size}
    {V : LBond (𝔖.D'.reblock e₁ he₁).toSeqDom → (Mat)ˣ} {θ : Site S.size → (Mat)ˣ}
    {E : LBond (𝔖.D'.reblock e₁ he₁).toSeqDom → Mat} {s : ℂ} {μ : Fin 4} {x : Site S.size}
    (hx : (μ, x) ∉ bondsIn 𝔖.Y) : 𝔖.flowForm hG he₁ U A A₂ W H V θ E s μ x = H μ x := by
  have hx' : x.cast (𝔖.D'.reblock e₁ he₁).size_eq_N0 ∉
      bondsOf ((𝔖.D'.reblock e₁ he₁).toSeqDom.ef ⁻¹' S.toTorus 𝔖.Y) μ :=
    fun h ↦ hx (cast_mem_bondsOf_toTorus_iff.1 h)
  rw [flowForm, Pi.add_apply, Pi.add_apply, lift_apply_of_notMem _ hx, add_zero, response,
    Form1.cast_apply_eq]
  refine (continuedResponseOperator_apply_of_notMem _ hx').trans ?_
  exact Form1.cast_apply_cast (𝔖.D'.reblock e₁ he₁).size_eq_N0 H μ x

/-- **The form of a step on the bonds of `Y'`** (Core, `eq:flow-equation`, `eq:response-identity`) is the
lift of the datum `Q𝒜 + 𝔏(E + R)`. -/
theorem restrictOn_flowForm
    (hRM : 2 * S.L ≤ (𝔖.D'.reblock e₁ he₁).toSeqDom.R * S.L ^ (𝔖.D'.reblock e₁ he₁).toSeqDom.mM)
    (hW : WideDom (𝔖.D'.reblock e₁ he₁).toSeqDom
      ((𝔖.D'.reblock e₁ he₁).toSeqDom.ef ⁻¹' S.toTorus 𝔖.Y))
    {U W : Config N S.size} {A A₂ H : Form1 N S.size}
    {V : LBond (𝔖.D'.reblock e₁ he₁).toSeqDom → (Mat)ˣ} {θ : Site S.size → (Mat)ˣ}
    {E : LBond (𝔖.D'.reblock e₁ he₁).toSeqDom → Mat} {s : ℂ} :
    Form1.restrictOn (· ∈ 𝔖.Y) (𝔖.flowForm hG he₁ U A A₂ W H V θ E s) =
      𝔖.lift hG he₁ U A W fun c ↦
        Qseq (𝔖.D'.reblock e₁ he₁).toSeqDom (fun _ ↦ True) (fun W ↦ LogM (W : Mat))
            (AverageHolo.moveC (U.cast (𝔖.D'.reblock e₁ he₁).size_eq_N0)
              ((𝔖.cutForm A).cast (𝔖.D'.reblock e₁ he₁).size_eq_N0))
            (H.cast (𝔖.D'.reblock e₁ he₁).size_eq_N0) c +
          dataDeriv V (fun b ↦ E b + flowRemainder (𝔖.D'.reblock e₁ he₁).toSeqDom
            ((𝔖.cutConfig U A₂).cast (𝔖.D'.reblock e₁ he₁).size_eq_N0)
            ((𝔖.cutConfig U A).cast (𝔖.D'.reblock e₁ he₁).size_eq_N0)
            (fun z ↦ θ (z.cast (𝔖.D'.reblock e₁ he₁).size_eq_N0.symm))
            (H.cast (𝔖.D'.reblock e₁ he₁).size_eq_N0) (H.cast (𝔖.D'.reblock e₁ he₁).size_eq_N0)
            E s b) 0 c := by
  funext μ x
  by_cases hx : (μ, x) ∈ bondsIn 𝔖.Y
  · have hx₁ : (μ, x) ∈ Form1.bondsIn (· ∈ 𝔖.Y) := Form1.mem_bondsIn.2 (mem_bondsIn.1 hx)
    rw [Form1.restrictOn_apply_of_mem _ hx₁, flowForm, Pi.add_apply, Pi.add_apply, response, lift, lift,
      Form1.cast_apply_eq, Form1.cast_apply_eq, Form1.cast_apply_eq]
    exact continuedResponseOperator_add_dirichletH1_apply hRM hW _ _
      (cast_mem_bondsOf_toTorus_iff.2 hx)
  · have hx₁ : (μ, x) ∉ Form1.bondsIn (· ∈ 𝔖.Y) := fun h ↦ hx (mem_bondsIn.2 (Form1.mem_bondsIn.1 h))
    rw [Form1.restrictOn_apply_of_notMem _ hx₁, lift_apply_of_notMem _ hx]

end LocalisedSetting

end CoreLean.WilsonLoop
