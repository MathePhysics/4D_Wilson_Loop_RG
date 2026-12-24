module

public import CoreLean.LAPairGeom
public import CoreLean.LocalUnitsProof
public import CoreLean.LARepFamily

@[expose] public section

/-! # The restrictions of a holomorphic family of pairs to the domains of the terms

BALABAN_CORE.tex, proof of `prop:localised-action`, "(ii): holomorphy", the constituents of the first kind: the
restriction `q(t)|_X` of a holomorphic family of pairs on `Z` to the domain `X ⊂ Y` of a term, `Y^∼ ⊂ Z`, has
holomorphic coordinates.
* For a union `Y` of cubes of a side `s > a₀` with `Y^∼ ⊂ Z`, the bonds with both ends in `Y` are interior bonds of `Z`:
  the corners of their six plaquettes are within the distance `a₀ < s` of an end, so in `Y^∼` (`mem_tilde_of_near`,
  `bond_interior_of_tilde`).
* The first entry of `q(t)|_X` is that of `q(t) = e^{ia₀A'(t)}U` on the bonds of `X` (`pairConfig_family_analyticAt`);
  the second is `𝐉(t) = D*_U K(t) + D_U ψ(t) + p(t)` there, the bonds of `X` being interior bonds of `Z`
  (`DivergenceFormsOn.eq`; `Ds2_family_analyticAt`, `D0_family_analyticAt`): `restrictPair_coords_analyticAt`.
* The bounds of `lem:step-field`(iii) with a strict inequality on a set of sites are an open condition on the form
  (`isOpen_formBounds`).
* `bond_interior_of_tilde`, `restrictPair_coords_analyticAt`, `isOpen_formBounds`. -/

open Set
open scoped Classical Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages RetainedVariational

variable (S : SeqDom)

/-- **The bonds of a union of cubes of side `s > a₀` with `Y^∼ ⊂ Z` are interior bonds of `Z`** (see the module
documentation). -/
theorem bond_interior_of_tilde {s : ℝ} {M : ℕ} (hs : 0 < s) (hM : 0 < M) (hp : ellT S.L S.mT = M * s)
    (ha : SequenceAverages.a0 S < s) {Y Z : Set (Tor (ellT S.L S.mT))} (hY : IsCubeUnion S s Y)
    (hYZ : tilde S s Y ⊆ Z) {μ : Fin 4} {x : Site (SequenceAverages.N0 S)}
    (hx : x ∈ SequenceOperators.bondsOf (fineSet S Y) μ) : IsInteriorBond S (fineSet S Z) μ x := by
  -- a site within `a₀` of a site of `Y` is a site of `Z`
  have hnear : ∀ y w : Site (SequenceAverages.N0 S), w ∈ fineSet S Y → dist (S.ef y) (S.ef w) ≤ SequenceAverages.a0 S →
      y ∈ fineSet S Z := fun y w hw hd =>
    hYZ (mem_tilde_of_near S hs hM hp hY hw (lt_of_le_of_lt hd ha))
  have hin : ∀ w : Site (SequenceAverages.N0 S), w ∈ fineSet S Y → w ∈ fineSet S Z := fun w hw =>
    hYZ (Or.inl hw)
  have hstep : ∀ (w : Site (SequenceAverages.N0 S)) (ν : Fin 4), w ∈ fineSet S Y →
      w + unit _ ν ∈ fineSet S Z := fun w ν hw => hnear _ w hw (WalkFamilies.dist_ef_add_unit w ν)
  have hback : ∀ (w : Site (SequenceAverages.N0 S)) (ν : Fin 4), w ∈ fineSet S Y →
      w - unit _ ν ∈ fineSet S Z := fun w ν hw => by
    refine hnear _ w hw ?_
    have h1 := WalkFamilies.dist_ef_add_unit (w - unit _ ν) ν
    rw [sub_add_cancel, dist_comm] at h1
    exact h1
  obtain ⟨hx0, hx1⟩ := hx
  refine ⟨⟨hin x hx0, hin _ hx1⟩, fun ν _ => ⟨⟨hin x hx0, hin _ hx1, hstep x ν hx0, hstep _ ν hx1⟩, ?_⟩⟩
  have e1 : x - unit _ ν + unit _ μ = x + unit _ μ - unit _ ν := by abel
  have e2 : x - unit _ ν + unit _ ν = x := sub_add_cancel _ _
  have e3 : x - unit _ ν + unit _ μ + unit _ ν = x + unit _ μ := by abel
  refine ⟨hback x ν hx0, ?_, ?_, ?_⟩
  · rw [e1]; exact hback _ ν hx1
  · rw [e2]; exact hin x hx0
  · rw [e3]; exact hin _ hx1

end RetainedSmallField

namespace RetainedUnit

open Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge RetainedVariational MultiscaleAverages
  LatticePaths RelativeAverage AxialReference WalkLocal BlockFormDirichlet PairConcrete RemainderLocal BlockPaths
  AverageHolo ParamExp WalkFamilies WalkBridge

variable {N : ℕ} [NeZero N]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-- **The coordinates of the restrictions of a holomorphic family of pairs are holomorphic** (see the module
documentation). -/
theorem restrictPair_coords_analyticAt (S : SeqDom) {Z X : Set (Tor (ellT S.L S.mT))} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] (qf : E → RetainedSmallField.PairOn (N := N) S Z)
    (U : SupportedConfig S (RetainedSmallField.fineSet S Z) N) (A'f : E → RetainedSmallField.XBonds S Z → Mat)
    (Kf : E → Form2 N (SequenceAverages.N0 S)) (ψf : E → Form0 N (SequenceAverages.N0 S))
    (pf : E → Form1 N (SequenceAverages.N0 S)) (Ub : Config N (SequenceAverages.N0 S)) {V : Set E} (hV : IsOpen V)
    (hrep : ∀ t ∈ V, ∀ b, (qf t).1 b = expU ((Complex.I * aC S) • A'f t b) * U b)
    (hJ : ∀ t ∈ V, ∀ μ x, RetainedSmallField.IsInteriorBond S (RetainedSmallField.fineSet S Z) μ x →
      RetainedSmallField.formValue S Z (qf t).2 μ x = Ds2 (aC S) Ub (Kf t) μ x + D0 (aC S) Ub (ψf t) μ x + pf t μ x)
    (hint : ∀ μ x, x ∈ SequenceOperators.bondsOf (RetainedSmallField.fineSet S X) μ →
      RetainedSmallField.IsInteriorBond S (RetainedSmallField.fineSet S Z) μ x)
    {t₀ : E} (ht₀ : t₀ ∈ V) (hA : AnalyticAt ℂ A'f t₀) (hK : AnalyticAt ℂ Kf t₀) (hψ : AnalyticAt ℂ ψf t₀)
    (hp : AnalyticAt ℂ pf t₀) :
    AnalyticAt ℂ (fun t => RetainedSmallField.pairCoords S (RetainedSmallField.restrictPairTo S Z X (qf t))) t₀ := by
  have hrepE : ∀ᶠ t in nhds t₀, ∀ b, (qf t).1 b = expU ((Complex.I * aC S) • A'f t b) * U b :=
    Filter.eventually_of_mem (hV.mem_nhds ht₀) hrep
  obtain ⟨hV1, -⟩ := pairConfig_family_analyticAt S qf U A'f hrepE hA
  have hK' : ∀ μ ν x, AnalyticAt ℂ (fun t => Kf t μ ν x) t₀ := fun μ ν x => by
    have := (analyticAt_pi_iff.1 hK) μ
    have := (analyticAt_pi_iff.1 this) ν
    exact (analyticAt_pi_iff.1 this) x
  have hψ' : ∀ x, AnalyticAt ℂ (fun t => ψf t x) t₀ := fun x => (analyticAt_pi_iff.1 hψ) x
  have hp' : ∀ μ x, AnalyticAt ℂ (fun t => pf t μ x) t₀ := fun μ x => by
    have := (analyticAt_pi_iff.1 hp) μ
    exact (analyticAt_pi_iff.1 this) x
  have hU0 : ∀ μ x, AnalyticAt ℂ (fun _ : E => ((Ub μ x : GLN) : Mat)) t₀ := fun _ _ => analyticAt_const
  have hU0i : ∀ μ x, AnalyticAt ℂ (fun _ : E => (((Ub μ x)⁻¹ : GLN) : Mat)) t₀ := fun _ _ => analyticAt_const
  refine AnalyticAt.prod (AnalyticAt.pi fun b => hV1 b.val.1 b.val.2) (AnalyticAt.pi fun b => ?_)
  have hb := hint b.val.1 b.val.2 b.prop
  refine (((Ds2_family_analyticAt (aC S) (fun _ => Ub) hU0 hU0i Kf hK' b.val.1 b.val.2).add
    (D0_family_analyticAt (aC S) (fun _ => Ub) hU0 hU0i ψf hψ' b.val.1 b.val.2)).add (hp' b.val.1 b.val.2)).congr
    (Filter.eventually_of_mem (hV.mem_nhds ht₀) fun t ht => ?_)
  show _ = RetainedSmallField.formValue S Z (qf t).2 b.val.1 b.val.2
  rw [hJ t ht _ _ hb]
  rfl

/-- **The bounds of `lem:step-field`(iii) with strict inequalities are an open condition** (see the module
documentation). -/
theorem isOpen_formBounds {n : ℕ} [NeZero n] {P : Type*} [TopologicalSpace P] (F : P → Form1 N n) (hF : Continuous F)
    (a : ℂ) (U : Config N n) (W : Set (Site n)) (s c : ℝ) :
    IsOpen {p | (∀ μ y, y ∈ W ∧ y + unit _ μ ∈ W → s * ‖F p μ y‖ < c) ∧
      ∀ μ κ y, (y ∈ W ∧ y + unit _ κ ∈ W ∧ y + unit _ μ ∈ W ∧ y + unit _ κ + unit _ μ ∈ W) →
        s ^ 2 * ‖Dfw a U κ (F p μ) y‖ < c} := by
  have key : ∀ (Pr : Prop) (f : P → ℝ), Continuous f → IsOpen (⋂ (_ : Pr), {p | f p < c}) := fun Pr f hf =>
    isOpen_iInter_of_finite fun _ => isOpen_lt hf continuous_const
  have hc1 : ∀ μ y, Continuous fun p => s * ‖F p μ y‖ := fun μ y =>
    continuous_const.mul (((continuous_apply y).comp ((continuous_apply μ).comp hF)).norm)
  have hc2 : ∀ μ κ y, Continuous fun p => s ^ 2 * ‖Dfw a U κ (F p μ) y‖ := fun μ κ y => by
    have hl : Continuous fun p => F p μ := (continuous_apply μ).comp hF
    have hD : Continuous fun p => Dfw a U κ (F p μ) y := by
      unfold Dfw Ad
      exact (continuous_const (y := a⁻¹)).smul ((continuous_const.mul ((continuous_apply _).comp hl)).mul continuous_const |>.sub
        ((continuous_apply _).comp hl))
    exact continuous_const.mul hD.norm
  rw [Set.setOf_and]
  refine IsOpen.inter ?_ ?_
  · simp only [Set.setOf_forall]
    exact isOpen_iInter_of_finite fun μ => isOpen_iInter_of_finite fun y => key _ _ (hc1 μ y)
  · simp only [Set.setOf_forall]
    exact isOpen_iInter_of_finite fun μ => isOpen_iInter_of_finite fun κ => isOpen_iInter_of_finite fun y =>
      key _ _ (hc2 μ κ y)

end RetainedUnit
end CoreLean
