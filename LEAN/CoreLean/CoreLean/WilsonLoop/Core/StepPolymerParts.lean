module

public import CoreLean.StepTorus
public import CoreLean.WilsonLoop.Core.JacobianPolymer
public import CoreLean.WilsonLoop.Core.LogNormalisation
public import CoreLean.WilsonLoop.Core.StepTermExponent

@[expose] public section

/-!
# The Gaussian integral, the central factors, and the Jacobian terms of a step as sums over polymers

Core, the proof of `thm:step-density`, "The terms at scale `n + 1`": three of the terms of `eq:new-boundary-term`.

* `ActStep.integral_exp_unitRealForm`: the Gaussian integral of the inner fields is that of `lem:determinant-polymers` (`gaussInt`).
* `centralPolymer`, `log_centralFactor_eq_sum_polymer`: `𝖹(X)`, the sum of the numbers `𝗓_c` over the bonds `c` of a set with `X_c = X`
  (`eq:jacobian-polymer`), and the logarithm of the factor `z^{(n)}` as the sum of a constant and of these terms.
* `CubeGrid.cubePolymer`, `CubeGrid.sum_cubePolymer`: a sum over bonds, collected on the single cubes which contain their first ends, the terms `𝖩(X)`.
-/

open Set MeasureTheory
open scoped Classical Matrix Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkBridge WalkLocal PartitionUnity MultiscaleAverages
  RetainedGauge RetainedUnit SequenceOperators CompressedInverse ConcretePairing RetainedSmallField GaugeGroup ComplexGauss
open CoreLean.WilsonLoop (StepForms unitRealForm)

namespace ActStep

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {hG : G.LieInput} {rM : ℝ} {F : ActNums} {S : SeqDom} {n : ℕ} {hj : n + 1 ≤ S.k}
  {mw : ℕ} {hmw : mw ≤ (oldSeq S n).mM} {hC : RetainedBaseCells (oldSeq S n) mw} {γ CD : ℝ}
  {L m : ℕ} [NeZero (L * m)] (e : nn (hS S) S.mT S.k n = L * m) {d : StepForms hG (L * m)} {Φ : Quad (walkSeq S n mw hmw hC) N}
  {σ : CoordSetting G (r0 (hS S) rM) (hS S) S.mT S.k n}
  {ΩD : Set (Tor (ellT S.L S.mT))} [Fact (S.IsWide ΩD)] (A : ActStep hG rM F hj hmw hC ΩD γ CD) {T : Finset (Fin 4 × Site (L * m))}

/-- **The Gaussian integral over the functions on `T`** (Core, `lem:determinant-polymers`(iii)) is the integral of the operator `Γ_S` in the coordinates of the
data. -/
theorem integral_exp_unitRealForm (hL : IsFormLink hG e ΩD d Φ.U Φ.J σ) (hSb : bondsOf (S := S) e T ⊆ bStarO S n) (h : A.Bg (bondsOf e T) Φ σ) :
    ∫ X : T → LieSpace hG, Real.exp (-unitRealForm hG d T X / 2) =
      gaussInt hG (ulpS S mw hmw hC (bondsOf e T)) (GB hG ΩD Φ σ (bondsOf e T)) := by
  refine (integral_congr_ae (Filter.Eventually.of_forall fun X => ?_)).trans
    (A.integral_dataOf e (fun b hb => (hSb hb).1) fun μ => Real.exp (-(formB μ (GB hG ΩD Φ σ (bondsOf e T) μ)) / 2))
  beta_reduce
  rw [← A.associated_unitRealForm e hL hSb h X X, QuadraticMap.associated_eq_self_apply ℝ _ X]

end ActStep

end WalkFamilies

namespace WilsonLoop

open Finset Lattices Cubes GaugeGroup

/-! ### The central factors -/

section Central

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] (hG : G.LieInput) (r : ℝ) (L : ℕ) {m : ℕ} [NeZero m] [NeZero (L * m)]
  (g : CubeGrid (L * m)) (M : ℕ)

/-- **`𝖹(X)`** (Core, `eq:jacobian-polymer`): the sum of the numbers `𝗓_c` over the bonds `c ∈ s` with `X_c = X`, at a real configuration `V`. -/
def centralPolymer (V : Config N (L * m)) (s : Finset (Fin 4 × Site m)) (X : Finset g.Idx) : ℝ :=
  ∑ c ∈ s with g.jacobianCubes L M c = X, realJacobianTerm hG r L V c

variable {hG r L g M} {V : Config N (L * m)} {s : Finset (Fin 4 × Site m)}

/-- `Σ_X 𝖹(X) = Σ_{c ∈ s} 𝗓_c`. -/
theorem sum_centralPolymer : ∑ X ∈ domains g.num, centralPolymer hG r L g M V s X = ∑ c ∈ s, realJacobianTerm hG r L V c :=
  sum_fiberwise_of_maps_to (fun c _ => mem_domains.2 (CubeGrid.isConn_jacobianCubes c)) _

/-- **The logarithm of the factor `z^{(n)}`** (Core, `lem:jacobian-factor`(iv)): `3d log L` for every bond, and the terms `𝖹(X)`. -/
theorem log_centralFactor_eq_sum_polymer (hV : IsRealUnitAverage G r L V s) (hL : L ≠ 0) :
    Real.log (centralFactor hG r L V s) =
      3 * Module.finrank ℝ (LieSpace hG) * #s * Real.log L + ∑ X ∈ domains g.num, centralPolymer hG r L g M V s X := by
  rw [hV.log_centralFactor_eq hG hL, sum_centralPolymer]

end Central

/-! ### Sums over bonds on single cubes -/

section Single

variable {n : ℕ} [NeZero n] (g : CubeGrid n) {β E : Type*} [Fintype β] [AddCommMonoid E]

/-- **The terms on single cubes** (Core, the proof of `thm:step-density`, the terms `𝖩(X)`): the sum of the numbers `v(b)` over the `b` whose point `p(b)` lies
in `X` if `X` is a single cube, and `0` otherwise. -/
def CubeGrid.cubePolymer (p : β → Site n) (v : β → E) (X : Finset g.Idx) : E :=
  ∑ b with {g.cubeOf (p b)} = X, v b

/-- `Σ_X 𝖩(X) = Σ_b v(b)`. -/
theorem CubeGrid.sum_cubePolymer (p : β → Site n) (v : β → E) : ∑ X ∈ domains g.num, g.cubePolymer p v X = ∑ b, v b :=
  sum_fiberwise_of_maps_to (fun _ _ => mem_domains.2 (isConn_singleton _)) _

/-- `𝖩(X)` vanishes if the numbers of the points of `X` do. -/
theorem CubeGrid.cubePolymer_eq_zero {p : β → Site n} {v : β → E} {X : Finset g.Idx} (h : ∀ b, g.cubeOf (p b) ∈ X → v b = 0) :
    g.cubePolymer p v X = 0 :=
  sum_eq_zero fun b hb => h b ((mem_filter.1 hb).2 ▸ mem_singleton_self _)

end Single

end WilsonLoop

end CoreLean

end
