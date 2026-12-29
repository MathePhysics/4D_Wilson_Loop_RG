module

public import CoreLean.WilsonLoop.Core.FieldAverageLinear
public import CoreLean.WilsonLoop.Core.MinimiserLatticeSymm
public import CoreLean.WilsonLoop.Core.ZeroCoupling

/-!
# The minimiser of the torus under the gauge transformations constant on the cells

A gauge transformation `g` of the lattice `T^{(p)}` lifts to the fine lattice as the gauge
transformation `ĝ(x) = g(B^{(p)}(x))`, constant on the cells of the scale `p`.  Its transform of the
data of the layer `p` by the values at the centres of the cells is the transform by `g`; it
preserves the axial gauge of every sequence of domains empty after the order `p`, since it takes
the same value at all the points of the chain of a fine site up to the order `p`.  So the moved
minimiser `U_{p}(e^{iB})` of the torus sequence of the order `p` at the data `(e^{iB})^g` of the
layer `p` is the transform by `ĝ` of `U_p(e^{iB})` (Core `lem:problem-covariance` with the
uniqueness of `thm:minimiser`(ii), `lem:axial-representative`; Supplement `S-prop:current-total`,
"The lift"), at regular data.

## Main statements

* `CoreLean.WilsonLoop.DomainSeq.IsAxialGauge.gauge_cubeOf`: `ĝ` preserves the axial gauge of a
  sequence of domains with `Ω_{p+1} = ∅`.
* `CoreLean.WilsonLoop.DomainSeq.stepBackgroundField_congr`: the background of a step reads the
  data only where the problem does.
* `CoreLean.WilsonLoop.Data.isRegularData_expLayer_of_gauge`: the transformed data are regular.
* `CoreLean.WilsonLoop.torusMovedMinimiser_gauge_cubeOf`: `U_{n+1}(e^{iB'}) = U_{n+1}(e^{iB})^ĝ`
  for `e^{iB'} = (e^{iB})^g` and regular data.

## References

* Core `lem:problem-covariance`, `lem:axial-representative`, `thm:minimiser`(ii),
  `def:polarisation`.
* Supplement `S-prop:current-total` ("The lift").
-/

@[expose] public section

open Finset

noncomputable section

namespace CoreLean.WilsonLoop

open _root_.CoreLean.GaugeGroup

variable {N : ℕ}

/-- **The cell of the centre of a cell is that cell**, for any two proofs that the scale is at
most `k` (`CubeGrid.cubeOf_centre`). -/
@[simp]
theorem Scales.cubeOf_cells_centre (S : Scales) {p : ℕ} (hp hp' : p ≤ S.k)
    (y : Site (S.cellNum p)) : (S.cells p hp).cubeOf ((S.cells p hp').centre y) = y :=
  CubeGrid.cubeOf_centre (g := S.cells p hp) y

namespace DomainSeq

variable {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ} {hr : G.IsLogRadius r} {S : Scales}
  {e : ℕ} {he : e ≤ S.mT} {R : ℕ} {D : DomainSeq S e he R} {𝔱 : TransportRule G S}

/-- **A gauge transformation constant on the cells of the scale `p` preserves the axial gauge of a
sequence of domains empty after the order `p`** (Core, the proof of `lem:boundary-covariance`(i):
a transformation constant on the blocks of the points of the determining set preserves the axial
gauge): if `Ω_{p+1} = ∅`, every fine site `x` has the order `j(x) ≤ p`, and the points of its chain
up to that order lie in the cell of the scale `p` of `x` (`Scales.cubeOf_centre_cubeOf`), where
`x ↦ g(B^{(p)}(x))` takes one value (`IsAxialGauge.gauge`). -/
theorem IsAxialGauge.gauge_cubeOf {F : GField G S.size} (hF : D.IsAxialGauge 𝔱 hr F) {p : ℕ}
    (hp : p ≤ S.k) (hΩ : D.Ω (p + 1) = ∅) (g : Site (S.cellNum p) → G.carrier) :
    D.IsAxialGauge 𝔱 hr (F.gauge fun x ↦ g ((S.cells p hp).cubeOf x)) := by
  refine hF.gauge fun x m hm ↦ congrArg g ?_
  have hm1 : x ∈ D.Ω (m + 1) := (D.mem_toDomSeq_Ω).1 ((D.toDomSeq.mem_iff x (m + 1)).2 hm)
  have hmp : m + 1 ≤ p := by
    by_contra h
    have h' := D.Ω_anti (show p + 1 ≤ m + 1 by omega) hm1
    rw [hΩ] at h'
    exact Finset.notMem_empty _ h'
  exact (Scales.cubeOf_centre_cubeOf _ _ hmp x).trans
    (Scales.cubeOf_centre_cubeOf _ _ (by omega) x).symm

variable {W : Finset (Site S.size)} {hG : G.LieInput} {a₀v a₁v : ℝ}

/-- **The background of a step reads the data only where the problem does** (Core,
`def:regular-fields`(ii), `def:support`(ii); `axialMinimiser_congr`): data which are regular on `W`
with the constant `a^v_1` together and agree where the problem on `W` reads them have the same
background, the datum `V₀` by which it is continued off `W` agreeing off the bonds of `W`. -/
theorem stepBackgroundField_congr {V V' : Data G S}
    (hreg : IsRegularData hr D W V a₁v ↔ IsRegularData hr D W V' a₁v)
    (h : V.EqOnProblem D W V') :
    stepBackgroundField hr D W hG 𝔱 a₀v a₁v V = stepBackgroundField hr D W hG 𝔱 a₀v a₁v V' := by
  rw [stepBackgroundField, stepBackgroundField, axialMinimiser_congr hreg h]
  exact SupportField.extend_congr_background h.background _

end DomainSeq

section Moved

variable {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ} {hr : G.IsLogRadius r}
  {hG : G.LieInput} {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R] {a₀v a₁v B₃ : ℝ}
  {n : ℕ} {hn : n + 1 ≤ S.k}

omit [CompactSpace G.carrier] [NeZero R] in
/-- **The transform of the data `e^{iB}` of the layer `n + 1` by the lift of a gauge
transformation `g` of `T^{(n+1)}` agrees with the data `e^{iB'}`, `e^{iB'} = (e^{iB})^g`, where the
problem of the torus reads them** (Core `lem:average`(iii), `def:polarisation`): the problem of
the torus sequence of the order `n + 1` reads the data on its single layer `Γ_{n+1} = T^{(n+1)}`
only (`DomainSeq.mem_torus_layerBonds`), where the lift `ĝ(x) = g(B^{(n+1)}(x))` transforms by its
values `g(y)` at the centres of the cells (`CubeGrid.cubeOf_centre`); the datum `V₀` is not read
on the torus. -/
theorem Data.expLayer_gauge_cubeOf_eqOnProblem
    {B B' : Fin 4 × Site (S.cellNum (n + 1)) → LieSpace hG}
    (g : Site (S.cellNum (n + 1)) → G.carrier) (h : expField hG 1 B' = (expField hG 1 B).gauge g) :
    ((Data.expLayer hG (n + 1) B).gauge fun x ↦ g ((S.cells (n + 1) hn).cubeOf x)).EqOnProblem
      (DomainSeq.torus S e he R (n + 1) hn) univ (Data.expLayer hG (n + 1) B') := by
  refine ⟨⟨fun i hi b hb _ _ ↦ ?_⟩, fun b hb ↦ absurd (by simp [bondsIn_univ]) hb⟩
  obtain rfl := DomainSeq.mem_torus_layerBonds.1 hb
  have hb' := congrFun (congrFun h b.1) b.2
  simp only [expField_apply, mul_one, Pi.one_apply] at hb'
  rw [Data.gauge_apply_of_le _ _ hi, Data.expLayer_eq_ofLayer, Data.expLayer_eq_ofLayer,
    Data.ofLayer_same, Data.ofLayer_same, hb']
  simp only [GField.gauge, Scales.cubeOf_cells_centre, expField_apply, Pi.one_apply, mul_one]

omit [NeZero R] in
/-- **The data `e^{iB'}`, `e^{iB'} = (e^{iB})^g`, are regular where the data `e^{iB}` are**, for a
gauge transformation `g` of `T^{(n+1)}` (Core `def:regular-fields`, invariant under the gauge
transformations): the problem of the torus reads the data on the layer `n + 1` only, where
`e^{iB'}` is the transform of `e^{iB}` by the lift of `g` to the fine lattice
(`Data.expLayer_gauge_cubeOf_eqOnProblem`, `isRegularData_gauge_iff`). -/
theorem Data.isRegularData_expLayer_of_gauge
    {B B' : Fin 4 × Site (S.cellNum (n + 1)) → LieSpace hG}
    (hB : IsRegularData hr (DomainSeq.torus S e he R (n + 1) hn) univ
      (Data.expLayer hG (n + 1) B) a₁v)
    (g : Site (S.cellNum (n + 1)) → G.carrier) (h : expField hG 1 B' = (expField hG 1 B).gauge g) :
    IsRegularData hr (DomainSeq.torus S e he R (n + 1) hn) univ
      (Data.expLayer hG (n + 1) B') a₁v := by
  have hE := Data.expLayer_gauge_cubeOf_eqOnProblem (e := e) (he := he) (R := R) (hn := hn) g h
  have h' := (isRegularData_gauge_iff hr (DomainSeq.torus S e he R (n + 1) hn) univ _
    (fun x ↦ g ((S.cells (n + 1) hn).cubeOf x)) a₁v).2 hB
  rw [DomainSeq.torus_isRegularData_univ_iff] at h' ⊢
  have hl : ((Data.expLayer hG (n + 1) B).gauge fun x ↦ g ((S.cells (n + 1) hn).cubeOf x)) (n + 1)
      = Data.expLayer hG (n + 1) B' (n + 1) := funext fun μ ↦ funext fun y ↦
    hE.layer (n + 1) hn (μ, y) (DomainSeq.mem_torus_layerBonds.2 rfl) (mem_univ _) (mem_univ _)
  rwa [← hl]

/-- **`U_{n+1}(e^{iB'}) = U_{n+1}(e^{iB})^ĝ` for `e^{iB'} = (e^{iB})^g`** (Core
`lem:problem-covariance` with the uniqueness of `thm:minimiser`(ii), `lem:axial-representative`;
Supplement `S-prop:current-total`, "The lift"): for a gauge transformation `g` of `T^{(n+1)}` and
its lift `ĝ(x) = g(B^{(n+1)}(x))` to the fine lattice, at data `e^{iB}` regular with the
constant `a^v_1` (then so are `e^{iB'}`: `Data.isRegularData_expLayer_of_gauge`), under the
hypotheses of `thm:minimiser` on the torus.  The data `e^{iB'}` agree
with the transform of `e^{iB}` by `ĝ` where the problem reads them
(`Data.expLayer_gauge_cubeOf_eqOnProblem`), and `ĝ` preserves the axial gauge of the torus
sequence (`DomainSeq.IsAxialGauge.gauge_cubeOf`), so `DomainSeq.stepBackgroundField_gauge`
applies. -/
theorem torusMovedMinimiser_gauge_cubeOf (hRM : 2 * S.L ≤ R * S.L ^ e)
    (H : MinimalOrbit hr (DomainSeq.torus S e he R (n + 1) hn) univ hG a₀v a₁v B₃)
    (ha₁ : 0 ≤ a₁v) {B B' : Fin 4 × Site (S.cellNum (n + 1)) → LieSpace hG}
    (hB : IsRegularData hr (DomainSeq.torus S e he R (n + 1) hn) univ
      (Data.expLayer hG (n + 1) B) a₁v)
    (g : Site (S.cellNum (n + 1)) → G.carrier) (h : expField hG 1 B' = (expField hG 1 B).gauge g) :
    torusMovedMinimiser hr hG S e he R a₀v a₁v n hn B' =
      (torusMovedMinimiser hr hG S e he R a₀v a₁v n hn B).gauge
        fun x ↦ (g ((S.cells (n + 1) hn).cubeOf x) : (Matrix (Fin N) (Fin N) ℂ)ˣ) := by
  set D := DomainSeq.torus S e he R (n + 1) hn
  have hreg : IsRegularData hr D univ ((Data.expLayer hG (n + 1) B).gauge
      fun x ↦ g ((S.cells (n + 1) hn).cubeOf x)) a₁v ↔
      IsRegularData hr D univ (Data.expLayer hG (n + 1) B') a₁v :=
    (isRegularData_gauge_iff hr D univ _ _ a₁v).trans
      (iff_of_true hB (Data.isRegularData_expLayer_of_gauge hB g h))
  rw [torusMovedMinimiser_eq, torusMovedMinimiser_eq, DomainSeq.stepBackground,
    DomainSeq.stepBackground, ← DomainSeq.stepBackgroundField_congr hreg
      (Data.expLayer_gauge_cubeOf_eqOnProblem g h),
    DomainSeq.stepBackgroundField_gauge hRM D.containsLayerBlocks_univ D.containsΩOneBonds_univ H
      ha₁ hB _ fun _ hF ↦ hF.gauge_cubeOf hn (DomainSeq.torus_Ω_of_lt (Nat.lt_succ_self _)) g]
  rfl

end Moved

end CoreLean.WilsonLoop
