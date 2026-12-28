module

public import CoreLean.ParamFinalE
public import CoreLean.ParamMonoA

@[expose] public section

/-!
# The function with parameters does not depend on the set with which it is formed, B: the linearising step

For two sets `Z' ⊆ Z` and triples `op` on `Z`, `op'` on `Z'` with `H ν = H'(ν|_{Z'})` (`mono_ops`):
* the remainder and the quadratic average of the constraint are formed row by row (`rowRes_remainder`,
  `rowRes_quadratic`), the lifts agree (`lift_rowRes`), and so do the Hessian corrections of the quadratic average
  (`quadOp_mono`);
* the linearising step at a form supported in `Z'` restricts to the rows of `Z'` (`Dcan_mono`): the solution `ν` on `Z`
  restricted to `Z'` solves the problem on `Z'` with the same bound, and is its solution by uniqueness. -/

open scoped Classical Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkBridge WalkLocal PartitionUnity SequenceOperators Transports
  Filter Topology

variable {N : ℕ} [NeZero N] {S : SeqDom} {G : GaugeGroup N} {hG : G.LieInput}

local notation "Torus" => Tor (ellT S.L S.mT)
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Cfg" => Config N (SequenceAverages.N0 S)
local notation "Space[" hG "," Z "]" => retainedTripleFineSpace hG Z
local notation "Rows[" Z "]" => (retainedTripleSetRows (S := S) Z → Mat)
local notation "u[" A "]" => landauValueNorm (fun _ => 1) (-1) A

omit [NeZero N] in
theorem rowRes_remainder {Z Z' : Set Torus} (hZ : Z' ⊆ Z) (V : Cfg) (X : Forms) :
    rowRes hZ (retainedTripleSetRemainder Z V X) = retainedTripleSetRemainder Z' V X := rfl

omit [NeZero N] in
theorem rowRes_quadratic {Z Z' : Set Torus} (hZ : Z' ⊆ Z) (V : Cfg) (X Y : Forms) :
    rowRes hZ (retainedTripleSetQuadratic Z V X Y) = retainedTripleSetQuadratic Z' V X Y := rfl

omit [NeZero N] in
theorem layerNorm_rowRes_le {Z Z' : Set Torus} (hZ : Z' ⊆ Z) (ν : Rows[Z]) :
    retainedTripleSetLayerNorm Z' (fun _ => 1) (rowRes hZ ν) ≤ retainedTripleSetLayerNorm Z (fun _ => 1) ν := by
  have hbdd : BddAbove {t | ∃ c : retainedTripleSetRows (S := S) Z,
      t = retainedAverageLayerWeight S (fun _ => 1) (-1) c.val * ‖ν c‖} := by
    refine (Set.Finite.bddAbove ?_)
    exact (Set.finite_range fun c : retainedTripleSetRows (S := S) Z =>
      retainedAverageLayerWeight S (fun _ => 1) (-1) c.val * ‖ν c‖).subset fun t ⟨c, hc⟩ => ⟨c, hc.symm⟩
  unfold retainedTripleSetLayerNorm
  apply Real.sSup_le
  · rintro _ ⟨c, rfl⟩
    exact le_csSup hbdd ⟨⟨c.val, hZ c.prop⟩, rfl⟩
  · exact layerNorm_nonneg' Z ν

variable {Z Z' : Set (Tor (ellT S.L S.mT))} (hZ : Z' ⊆ Z) {op : RetainedTripleSetOperators (S := S) hG Z}
  {op' : RetainedTripleSetOperators (S := S) hG Z'} (hH : ∀ ν, (op.H ν).val = (op'.H (rowRes hZ ν)).val)
include hH

omit [NeZero N] in
theorem lift_rowRes (ν : Rows[Z]) :
    retainedTripleSetLift hG Z op ν = retainedTripleSetLift hG Z' op' (rowRes hZ ν) := by
  simp only [retainedTripleSetLift, LinearMap.coe_comp, Function.comp_apply, Submodule.coe_subtype]
  rw [hH]
  rfl

theorem quadOp_mono (V : Cfg) (J : Forms) :
    retainedTripleSetQuadraticOperator hG Z V J op = retainedTripleSetQuadraticOperator hG Z' V J op' := by
  have hR : (retainedTripleSetLift hG Z op).comp ((LinearMap.pi fun c : retainedTripleSetRows (S := S) Z =>
      LinearMap.proj c.val) : (LBond S → Mat) →ₗ[ℂ] Rows[Z]) = (retainedTripleSetLift hG Z' op').comp
      ((LinearMap.pi fun c : retainedTripleSetRows (S := S) Z' => LinearMap.proj c.val) :
        (LBond S → Mat) →ₗ[ℂ] Rows[Z']) := by
    apply LinearMap.ext
    intro f
    simp only [LinearMap.coe_comp, Function.comp_apply]
    rw [lift_rowRes hZ hH]
    rfl
  unfold retainedTripleSetQuadraticOperator
  simp only [LinearMap.comp_assoc] at hR ⊢
  rw [hR]

/-- **The linearising step restricts to the rows of `Z'`** at a form supported in `Z'`. -/
theorem Dcan_mono {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {q₀ : E} {V : E → Cfg}
    {s s' : E → Form2 N (SequenceAverages.N0 S) × Form0 N (SequenceAverages.N0 S) × Forms}
    {opf : E → RetainedTripleSetOperators (S := S) hG Z} {opf' : E → RetainedTripleSetOperators (S := S) hG Z'}
    {β B θ γ c₄ κ κ' a₅ C₇ : ℝ} {D : E × Space[hG,Z] → Rows[Z]} {D' : E × Space[hG,Z'] → Rows[Z']}
    (hFP : RetainedTripleSetFixedPointsAtD hG Z q₀ V s opf β B θ γ c₄ κ κ' a₅ C₇ D)
    (hFP' : RetainedTripleSetFixedPointsAtD hG Z' q₀ V s' opf' β B θ γ c₄ κ κ' a₅ C₇ D')
    (hq : opf q₀ = op) (hq' : opf' q₀ = op') {A : Space[hG,Z]} {A' : Space[hG,Z']} (hAA : A.val = A'.val)
    (hA : u[A.val] ≤ retainedLinearisingRadius S.L c₄ κ κ' B) :
    rowRes hZ (tripleDcan hG Z (V q₀) op (retainedLinearisingRadius S.L c₄ κ κ' B) A) =
      tripleDcan hG Z' (V q₀) op' (retainedLinearisingRadius S.L c₄ κ κ' B) A' := by
  set a₃ := retainedLinearisingRadius S.L c₄ κ κ' B
  have hFP0 := hFP
  unfold RetainedTripleSetFixedPointsAtD RetainedTripleFixedPointsForAtD at hFP0
  obtain ⟨hcl, -⟩ := hFP0
  obtain ⟨-, hEq, hLie, hb, -⟩ := hcl A hA
  have hbase := tripleDcan_eq_base hFP hA
  rw [hq] at hbase
  set ν := tripleDcan hG Z (V q₀) op a₃ A
  have hνe : ν = retainedTripleSetRemainder Z (V q₀) (A - op.H ν).val := by
    have h := hEq.self_of_nhds
    simp only [hq] at h
    rw [← hbase] at h
    exact h
  rw [← hbase] at hLie hb
  rw [← hq']
  refine (tripleDcan_eq_of hFP' (A := A') (by rw [← hAA]; exact hA) (fun c => hLie _)
    ((layerNorm_rowRes_le hZ ν).trans hb) ?_).symm
  rw [hq']
  have hval : (A' - op'.H (rowRes hZ ν)).val = (A - op.H ν).val := by
    rw [Submodule.coe_sub, Submodule.coe_sub, ← hAA, ← hH]
  show rowRes hZ ν = retainedTripleSetRemainder Z' (V q₀) (A' - op'.H (rowRes hZ ν)).val
  rw [hval, ← rowRes_remainder hZ, ← hνe]

end WalkFamilies
end CoreLean
