module

public import CoreLean.WilsonLoop.Core.AveragesRegularData
public import CoreLean.WilsonLoop.Core.StraightAverages

/-!
# The regular data form a closed set, and the data which are averages of a field

The regularity of data on `W` with a constant `ε₁` (Core, `Continuum Limit Drafts/BALABAN_CORE.tex`,
`def:regular-data`, `def:support`(ii); `CoreLean.WilsonLoop.IsRegularData`) is a finite conjunction
of bounds `|V(∂p') - 1| ≤ ε₁` on the plaquettes `p'` of the layers.  On the bonds of `p'` with no
end in `Ω_j` it reads the average `M(V_{j-1})`, which is not known to be continuous at every field,
so the regular data are not known to form a closed set of data.  They do along a family of data on
whose layers the data of the plaquettes are continuous.  This is so for the data `V_i = M^i(U)` of
the averages of one fine field `U`: there `M(V_{j-1}) = V_j` (`M^j = M ∘ M^{j-1}`), so the data of
the plaquettes are the averages themselves.  In particular the data `M^i(Q^{s*}_j V_j)` of a cube
(`def:cube-minimiser`(ii)), and of the minimiser with free data (`sec:free-data`), are continuous in
`V_j` on the layers `i ≤ j`, with no smallness of `V_j`, and the fields `V_j` with regular data form
a closed set, for every constant.  For the same reason, data near regular data along such a family
are regular with every larger constant, and the fields `V_j` near a field with regular data of a
cube have regular data of the cube.

## Main statements

* `CoreLean.WilsonLoop.dataPlaqField_cubeData`: the data on the plaquettes of the data of a cube are
  these data (`dataPlaqField_averages` for the straight extension).
* `CoreLean.WilsonLoop.isClosed_setOf_isRegularData`: the parameters at which data are regular form
  a closed set, if the data on the plaquettes of the nonempty layers are continuous.
* `CoreLean.WilsonLoop.isClosed_setOf_isRegularData_cubeData`: the fields `V_j` for which the data
  of a cube are regular form a closed set, for every sequence of domains with `Ω_{j+1} = ∅`.
* `CoreLean.WilsonLoop.IsRegularData.eventually_nhds_of_continuousAt`,
  `CoreLean.WilsonLoop.IsRegularData.eventually_nhds_cubeData`: the open counterparts, near a
  parameter or a field at which the data are regular with a smaller constant.

## References

* Core, `def:regular-data`, `def:support`(ii), `def:average`, `def:cube-minimiser` and the remark
  after it, `sec:free-data`.
-/

@[expose] public section

open Filter Topology

noncomputable section

namespace CoreLean

namespace WilsonLoop

variable {N : ℕ} {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ}

section Data

variable {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} (hr : G.IsLogRadius r)
  (D : DomainSeq S e he R) (W : Finset (Site S.size))

/-- **The parameters at which data are regular form a closed set** (Core, `def:regular-data`,
`def:support`(ii)), for data `d x` whose values on the plaquettes of the layers `j` with `Ω_j ≠ ∅`
are continuous in the parameter `x`; the other layers have no plaquettes.  The measurable
counterpart, which needs the measurability of the data only, is `measurableSet_isRegularData`. -/
theorem isClosed_setOf_isRegularData {X : Type*} [TopologicalSpace X] {d : X → Data G S}
    (hd : ∀ j (hj : j ≤ S.k), (D.Ω j).Nonempty →
      Continuous fun x ↦ dataPlaqField hr D (d x) j hj) (ε₁ : ℝ) :
    IsClosed {x | IsRegularData hr D W (d x) ε₁} := by
  simp only [IsRegularData, Set.ofPred_forall]
  refine isClosed_iInter fun j ↦ isClosed_iInter fun hj ↦ isClosed_iInter fun p ↦
    isClosed_iInter fun hp ↦ isClosed_iInter fun _ ↦ ?_
  obtain ⟨x, -, hx⟩ := (D.mem_layerPlaquettes.1 hp).2.1
  exact isClosed_le (NNReal.continuous_coe.comp
    ((continuous_plaqDev p).comp (hd j hj ⟨x, hx⟩))) continuous_const

variable {hr D W} in
/-- **Data near regular data are regular with a larger constant, along a family** (Core,
`def:regular-data`, `def:support`(ii)): if the data `d x₀` are regular on `W` with the constant
`ε₀ < ε`, and the data on the plaquettes of the layers `j` with `Ω_j ≠ ∅` are continuous in the
parameter at `x₀`, then the data `d x` are regular with the constant `ε` for `x` near `x₀`: the
condition is a finite conjunction of strict inequalities `|V(∂p') - 1| < ε` between functions
continuous at `x₀`, and the other layers have no plaquettes.  The closed counterpart is
`isClosed_setOf_isRegularData`; with the data themselves as the parameter, continuous on every
layer, it is `IsRegularData.eventually_nhds`. -/
theorem IsRegularData.eventually_nhds_of_continuousAt {X : Type*} [TopologicalSpace X]
    {d : X → Data G S} {x₀ : X} {ε₀ ε : ℝ} (h₀ : IsRegularData hr D W (d x₀) ε₀) (hε : ε₀ < ε)
    (hd : ∀ j (hj : j ≤ S.k), (D.Ω j).Nonempty →
      ContinuousAt (fun x ↦ dataPlaqField hr D (d x) j hj) x₀) :
    ∀ᶠ x in 𝓝 x₀, IsRegularData hr D W (d x) ε := by
  have h : ∀ j ∈ Finset.range (S.k + 1), ∀ᶠ x in 𝓝 x₀, ∀ hj : j ≤ S.k,
      ∀ p ∈ D.layerPlaquettes j hj, DomainSeq.plaqCornerSites j hj p ⊆ W →
        (plaqDev (dataPlaqField hr D (d x) j hj) p : ℝ) ≤ ε := by
    intro j hj'
    have hj : j ≤ S.k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj')
    have hp : ∀ p ∈ D.layerPlaquettes j hj, ∀ᶠ x in 𝓝 x₀, DomainSeq.plaqCornerSites j hj p ⊆ W →
        (plaqDev (dataPlaqField hr D (d x) j hj) p : ℝ) ≤ ε := fun p hp ↦ by
      obtain ⟨y, -, hy⟩ := (D.mem_layerPlaquettes.1 hp).2.1
      by_cases hpW : DomainSeq.plaqCornerSites j hj p ⊆ W
      · have hc : ContinuousAt (fun x ↦ (plaqDev (dataPlaqField hr D (d x) j hj) p : ℝ)) x₀ :=
          (NNReal.continuous_coe.comp (continuous_plaqDev p)).continuousAt.comp (hd j hj ⟨y, hy⟩)
        exact (hc.eventually_lt continuousAt_const ((h₀ j hj p hp hpW).trans_lt hε)).mono
          fun _ h _ ↦ h.le
      · exact .of_forall fun _ h ↦ absurd h hpW
    exact ((Filter.eventually_all_finset _).2 hp).mono fun _ h _ ↦ h
  exact ((Filter.eventually_all_finset _).2 h).mono fun _ hx j hj ↦
    hx j (Finset.mem_range.2 (Nat.lt_succ_of_le hj)) hj

end Data

section Cube

variable (C : CubeSystem) (hr : G.IsLogRadius r) {e : ℕ} {he : e ≤ C.mT} {R : ℕ}
  (D : DomainSeq C.toScales e he R) (W : Finset (Site C.size)) {n : ℕ} (hn : n ≤ C.k)

/-- **The data on the plaquettes of the data of a cube are these data**
(`dataPlaqField_averages` for the straight extension `Q^{s*}_n V_n`; Core, `def:cube-minimiser`(ii),
`def:regular-data`). -/
theorem dataPlaqField_cubeData (V : GField G (C.cellNum n)) {j : ℕ} (hj : j ≤ C.k) :
    dataPlaqField hr D (cubeData C hr n hn V) j hj = cubeData C hr n hn V j := by
  rw [cubeData_eq_averages, dataPlaqField_averages, Data.averages_apply_of_le]

/-- **The fields `V_n` with regular data `M^i(Q^{s*}_n V_n)` form a closed set** (Core,
`def:regular-data` with `def:cube-minimiser`(ii), `sec:free-data`), for every constant `ε₁`, every
set `W` and every sequence of domains of the order `n` (`Ω_{n+1} = ∅`): the data of the orders
`j ≤ n` are straight extensions of `V_n`, continuous in it everywhere (`continuous_cubeData_of_le`),
and there are no others.  No smallness of `V_n` is needed. -/
theorem isClosed_setOf_isRegularData_cubeData (hΩ : D.Ω (n + 1) = ∅) (ε₁ : ℝ) :
    IsClosed {V : GField G (C.cellNum n) | IsRegularData hr D W (cubeData C hr n hn V) ε₁} := by
  refine isClosed_setOf_isRegularData hr D W (fun j hj ⟨x, hx⟩ ↦ ?_) ε₁
  have hjn : j ≤ n := not_lt.1 fun h ↦ Finset.notMem_empty x (hΩ ▸ D.Ω_anti h hx)
  simp only [dataPlaqField_cubeData C hr D hn _ hj]
  exact continuous_cubeData_of_le C hr hn hjn

variable {C hr D W hn} in
/-- **The fields near a field with regular data of a cube have regular data with a larger
constant** (Core, `def:regular-data` with `def:cube-minimiser`(ii), `sec:free-data`), for every set
`W` and every sequence of domains of the order `n` (`Ω_{n+1} = ∅`): the data of the orders `j ≤ n`
are continuous in `V_n` (`continuous_cubeData_of_le`), and there are no others
(`IsRegularData.eventually_nhds_of_continuousAt`). -/
theorem IsRegularData.eventually_nhds_cubeData (hΩ : D.Ω (n + 1) = ∅)
    {V₀ : GField G (C.cellNum n)} {ε₀ ε : ℝ}
    (h₀ : IsRegularData hr D W (cubeData C hr n hn V₀) ε₀) (hε : ε₀ < ε) :
    ∀ᶠ V in 𝓝 V₀, IsRegularData hr D W (cubeData C hr n hn V) ε := by
  refine h₀.eventually_nhds_of_continuousAt hε fun j hj ⟨x, hx⟩ ↦ ?_
  have hjn : j ≤ n := not_lt.1 fun h ↦ Finset.notMem_empty x (hΩ ▸ D.Ω_anti h hx)
  simp only [dataPlaqField_cubeData C hr D hn _ hj]
  exact (continuous_cubeData_of_le C hr hn hjn).continuousAt

end Cube

end WilsonLoop

end CoreLean
