module

public import CoreLean.WilsonLoop.Core.History
public import CoreLean.WilsonLoop.Core.ScalesDilation

/-!
# The layers of the sequence of a step

The sequence of domains of a step `n → n + 1` to a region `Ω_{n+1}` (`Label.stepSeq`, Core
`Continuum Limit Drafts/BALABAN_CORE.tex`, `def:step-setting`) has the domains of the label up to
the order `n`, the new domain `Ω_{n+1}`, and no domain above.  Its layers of plaquettes of the data
(`def:regular-data`) split accordingly:

* the layers up to `n` have plaquettes of the label, read on the same domains, and those of the
  layer `n` have no corner in `Ω_{n+1}`;
* the layer `n + 1` is new;
* there are no plaquettes above `n + 1`.

The data after the step (`Data.afterStep`) are the data of the label with `V_n` on the layers up to
`n`, and their field on the plaquettes of the layer `n + 1` is the average `M(V_n)`, whatever the
sequence.  These lemmas are the three-way split of the regularity of the data of a step
(`HistoryTests.isRegularData_stepNewData_iff`, `Label.isRegularData_stepSeq_afterStep`).

## Main statements

* `CoreLean.WilsonLoop.Label.layerPlaquettes_stepSeq_subset`: the plaquettes of the layers up to
  `n` of the sequence of a step are plaquettes of the label.
* `CoreLean.WilsonLoop.Label.notMem_unionSites_of_mem_layerPlaquettes_stepSeq`: those of the layer
  `n` have no corner in `Ω_{n+1}`.
* `CoreLean.WilsonLoop.Label.layerPlaquettes_stepSeq_eq_empty`: there are none above `n + 1`;
  `CoreLean.WilsonLoop.Label.layerPlaquettes_toDomainSeq_eq_empty`: nor above the order of a label.
* `CoreLean.WilsonLoop.Label.dataPlaqField_stepSeq_of_le`: up to the order `n`, the data on the
  plaquettes of a layer are read on the domains of the label.
* `CoreLean.WilsonLoop.Data.dataPlaqField_afterStep_of_le`,
  `CoreLean.WilsonLoop.Data.dataPlaqField_afterStep_succ`: the data after the step on the
  plaquettes of the layers up to `n` and of the layer `n + 1`.

## References

* Core, `def:step-setting`, `def:regular-data`, `def:history`(ii)(a); the proofs of
  `thm:step-identity` and of `lem:old-tests`(ii), "The data".
-/

@[expose] public section

open Finset

noncomputable section

namespace CoreLean

namespace WilsonLoop

open Blocks Cubes

variable {N : ℕ}

/-! ### The plaquettes of the layers -/

namespace Label

variable {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {hk : n < C.k}
  {hLR : 27 < 8 * C.L * C.R (n + 1)} (Ω : ℓ.newRegions hk)

/-- Up to the order `n`, the domains of the sequence of a step are those of the label. -/
theorem stepSeq_Ω_of_le {j : ℕ} (hjn : j ≤ n) : (ℓ.stepSeq hLR Ω).Ω j = ℓ.Ω j :=
  stepSeq_Ω_of_ne Ω (by omega)

/-- **The plaquettes of the layers up to `n` of the sequence of a step are plaquettes of the
label**: the layers `j < n` are read on the same domains `Ω_j`, `Ω_{j+1}`, and the layer `n` of the
label has no domain `Ω_{n+1}` to avoid. -/
theorem layerPlaquettes_stepSeq_subset {j : ℕ} (hjn : j ≤ n) (hj : j ≤ C.k) :
    (ℓ.stepSeq hLR Ω).layerPlaquettes j hj ⊆ ℓ.toDomainSeq.layerPlaquettes j hj := by
  intro p hp
  obtain ⟨hlt, hcorner, hnot⟩ := (ℓ.stepSeq hLR Ω).mem_layerPlaquettes.1 hp
  refine ℓ.toDomainSeq.mem_layerPlaquettes.2 ⟨hlt, ?_, fun x hx ↦ ?_⟩
  · rwa [stepSeq_Ω_of_le Ω hjn] at hcorner
  · rcases hjn.lt_or_eq with hjn | rfl
    · change x ∉ ℓ.Ω (j + 1)
      rw [← stepSeq_Ω_of_le Ω hjn]
      exact hnot x hx
    · change x ∉ ℓ.Ω (j + 1)
      rw [ℓ.Ω_of_lt _ (Nat.lt_succ_self j)]
      exact notMem_empty x

/-- **The plaquettes of the layer `n` of the sequence of a step have no corner in `Ω_{n+1}`**: they
are the plaquettes of the layer `n` of the label which avoid the new domain. -/
theorem notMem_unionSites_of_mem_layerPlaquettes_stepSeq {p : Site (C.cellNum n) × Fin 4 × Fin 4}
    (hp : p ∈ (ℓ.stepSeq hLR Ω).layerPlaquettes n hk.le) {x : Site C.size}
    (hx : x ∈ DomainSeq.plaqCornerSites n hk.le p) : x ∉ (C.r (n + 1) hk).unionSites Ω := by
  rw [← stepSeq_Ω_succ Ω (hLR := hLR)]
  exact ((ℓ.stepSeq hLR Ω).mem_layerPlaquettes.1 hp).2.2 x hx

/-- **The sequence of a label of the order `n` has no plaquettes of the data above the layer `n`**:
its domains above `n` are empty (`DomainSeq.layerPlaquettes_eq_empty_of_Ω_eq_empty`). -/
theorem layerPlaquettes_toDomainSeq_eq_empty (ℓ : Label C n) {j : ℕ} (hjn : n < j) (hj : j ≤ C.k) :
    ℓ.toDomainSeq.layerPlaquettes j hj = ∅ :=
  DomainSeq.layerPlaquettes_eq_empty_of_Ω_eq_empty _ hj (ℓ.Ω_of_lt j hjn)

/-- **The sequence of a step has no plaquettes of the data above the layer `n + 1`**: its domains
above `n + 1` are empty (`DomainSeq.layerPlaquettes_eq_empty_of_Ω_eq_empty`). -/
theorem layerPlaquettes_stepSeq_eq_empty {j : ℕ} (hjn : n + 1 < j) (hj : j ≤ C.k) :
    (ℓ.stepSeq hLR Ω).layerPlaquettes j hj = ∅ :=
  DomainSeq.layerPlaquettes_eq_empty_of_Ω_eq_empty _ hj
    (by rw [stepSeq_Ω_of_ne Ω hjn.ne', ℓ.Ω_of_lt j (by omega)])

variable {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ} (hr : G.IsLogRadius r)

/-- **Up to the order `n`, the data on the plaquettes of a layer of the sequence of a step are read
on the domains of the label**: `dataPlaqField` of the layer `j` reads the domain `Ω_j` only. -/
theorem dataPlaqField_stepSeq_of_le (V : Data G C.toScales) {j : ℕ} (hjn : j ≤ n)
    (hj : j ≤ C.k) :
    dataPlaqField hr (ℓ.stepSeq hLR Ω) V j hj = dataPlaqField hr ℓ.toDomainSeq V j hj := by
  cases j with
  | zero => rfl
  | succ i => simp only [dataPlaqField, stepSeq_Ω_of_le Ω hjn]; rfl

end Label

/-! ### The data after a step on the plaquettes of the layers -/

namespace Data

variable {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ} {S : Scales} {e : ℕ}
  {he : e ≤ S.mT} {R : ℕ} (hr : G.IsLogRadius r) (D : DomainSeq S e he R) {n : ℕ}
  {hn : n + 1 ≤ S.k} {V : Data G S} {Vn : GField G (S.cellNum n)}

/-- Up to the order `n`, the data after the step are the data with `V_n` on the layer `n`. -/
theorem afterStep_of_le {j : ℕ} (hjn : j ≤ n) :
    afterStep hr n hn V Vn j = Function.update V n Vn j :=
  afterStep_of_ne_succ (by omega)

/-- **Up to the order `n`, the data after the step on the plaquettes of a layer are those of the
data with `V_n` on the layer `n`**: `dataPlaqField` of the layer `j` reads the layers `j` and
`j - 1` only. -/
theorem dataPlaqField_afterStep_of_le {j : ℕ} (hjn : j ≤ n) (hj : j ≤ S.k) :
    dataPlaqField hr D (afterStep hr n hn V Vn) j hj =
      dataPlaqField hr D (Function.update V n Vn) j hj := by
  cases j with
  | zero => exact afterStep_of_le hr hjn
  | succ i =>
    simp only [dataPlaqField, afterStep_of_le hr hjn, afterStep_of_le hr (Nat.le_of_succ_le hjn)]

/-- **The data after the step on the plaquettes of the layer `n + 1` are the average `M(V_n)`**,
on every sequence: they read `V_{n+1} = M(V_n)` on the bonds with an end in `Ω_{n+1}`, and the
average of `V_n` on the others. -/
theorem dataPlaqField_afterStep_succ :
    dataPlaqField hr D (afterStep hr n hn V Vn) (n + 1) hn = stepAverage S hr n hn Vn := by
  funext μ y
  simp only [dataPlaqField, afterStep_succ, afterStep_self]
  split_ifs <;> rfl

end Data

end WilsonLoop

end CoreLean
