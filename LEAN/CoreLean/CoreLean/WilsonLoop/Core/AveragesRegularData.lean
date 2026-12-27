module

public import CoreLean.WilsonLoop.Core.AveragePlaquettes

/-!
# The averages of a field with small plaquettes are regular data — `lem:two-minimisers`(i)

Core `lem:two-minimisers`(i) (`Continuum Limit Drafts/BALABAN_CORE.tex`): let `{Ω_j}` be a
sequence of domains with a support `W`, and `U` a gauge field whose plaquettes in `W ∩ Ω_j` are at
most `α (a₀/a_j)²` for all `j`, with `L² α ≤ c₂`.  Then the averages of `U` on the layers of
`{Ω_j}`, the data `V_j = M^j(U)`, are regular on `W` with the constant `2 L² α`
(`def:regular-data`, `def:support`(ii)).

The datum which `def:regular-data` reads at a bond of a plaquette of the data of the layer `Γ_j` is
`M^j(U)` at the bond, whether the bond has an end in `Ω_j` or not, because `M(M^{j-1}(U)) = M^j(U)`
(`dataPlaqField_averages`).  One corner `q` of the plaquette lies in `Ω_j`, and the blocks `B^j` of
its corners lie in the cells of `T^{(j)}` which touch the cell of `q`.  These cells lie in
`Ω_{j-1}` by `eq:separation` (`DomainSeq.mem_Ω_of_touch`) and in `W` by the remark after
`def:support` (`DomainSeq.HasCollar.mem_of_touch`), so the plaquettes of `U` in them are at
most `α (a₀/a_{j-1})² = L² α (a₀/a_j)²`, and `prop:regular-averages`(ii)
(`plaqDev_fieldAverage_le_two_mul_of_cells`) gives the bound `2 L² α`.

## Main statements

* `CoreLean.WilsonLoop.dataPlaqField_averages`: the data on the plaquettes of the layer `Γ_j` of
  the averages of a field `U` are `M^j(U)`.
* `CoreLean.WilsonLoop.DomainSeq.exists_centre_eq_of_mem_plaqCornerSites`: a corner of a plaquette
  of `T^{(j)}`, read on the fine lattice, is the centre of a corner of the plaquette.
* `CoreLean.WilsonLoop.DomainSeq.HasCollar.mem_of_touch`: a set which contains the
  `2 a₁`-neighbourhood of `Ω₁` contains the cells of `T^{(i+1)}` which touch a cell of `Ω_{i+1}`.
* `CoreLean.WilsonLoop.isRegularData_averages`: **`lem:two-minimisers`(i)**, for a field of the
  torus and one sequence of domains.
* `CoreLean.WilsonLoop.isRegularData_averages_extend_of_mem_regularFields`: the form of the Core,
  for a field of `𝔘_Ŵ(α)` of a second sequence with larger domains and a larger support.

## Implementation notes

* **One sequence.**  The Core states (i) for a field `U` on a support `Ŵ ⊇ W` of a second sequence
  `{Ω̂_j}` with `Ω_j ⊆ Ω̂_j`, whose plaquettes in `Ŵ ∩ Ω̂_j` are small.  The second sequence enters
  only through this bound, which gives the bound on `W ∩ Ω_j`; `isRegularData_averages` asks for
  the latter and involves one sequence.  The form of the Core is
  `isRegularData_averages_extend_of_mem_regularFields`.
* **The set `W`.**  `isRegularData_averages` takes any set `W` with the collar of the width `2 a₁`
  about `Ω₁` (`DomainSeq.HasCollar`), as `DomainSeq.HasCollar.containsLayerBlocks` does; a support
  of `def:support` with `R₂ M₁ ≥ 2` has it (`DomainSeq.Support.hasCollar`), and so has the torus.
* The case of a torus sequence, where `Ω_j = 𝕋` and the constant is `2α`, is
  `CoreLean.WilsonLoop.DomainSeq.isRegularData_torus_ofLayer_fieldAverage`
  (`Core/TorusComparison.lean`).
* **Upstream's counterpart** is `CoreLean.RetainedVariational.supported_regular_data_of_plaq`
  (`CoreLean/P3B8.lean`), for its `SeqDom`, the sets with a collar `SupportCollar` and the
  holomorphic averages `Mpow`, with a threshold which is not named.  `isRegularData_averages` is
  not derived from it: it holds for every set which contains the `2 a₁`-neighbourhood of `Ω₁`, with
  the threshold `c₂` of `prop:regular-averages`, and its proof from `prop:regular-averages`(ii) is
  shorter than the bridge.
* **The place of the lemmas.**  `dataPlaqField_averages` belongs next to `dataPlaqField`
  (`Core/Variational.lean`), and `DomainSeq.exists_centre_eq_of_mem_plaqCornerSites` and
  `DomainSeq.HasCollar.mem_of_touch` next to `DomainSeq.plaqCornerSites` and
  `DomainSeq.mem_Ω_of_touch` (`Core/MinimalSequence.lean`); they are here to spare the many
  dependents of those files a rebuild.

## References

* Core `lem:two-minimisers`(i), `def:regular-data`, `def:support`, `def:regular-fields`(i),
  `prop:regular-averages`(ii), `eq:separation`.
-/

@[expose] public section

open Finset

noncomputable section

namespace CoreLean.WilsonLoop

variable {N : ℕ} {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ} {S : Scales} {e : ℕ}
  {he : e ≤ S.mT} {R : ℕ}

/-- **The data on the plaquettes of a layer of the averages of a field are its averages** (Core,
the end of the proof of `lem:two-minimisers`(i)): for the data `V_i = M^i(U)` of the averages of
all orders of a field `U`, the datum which `def:regular-data` reads at a bond of `T^{(j)}` is
`M^j(U)`: on a bond with an end in `Ω_j` by the definition, and on the others because
`M(M^{j-1}(U)) = M^j(U)` (`fieldAverage_succ`).  It does not depend on the sequence of domains. -/
@[simp]
theorem dataPlaqField_averages (hr : G.IsLogRadius r) (D : DomainSeq S e he R)
    (U : GField G S.size) {j : ℕ} (hj : j ≤ S.k) :
    dataPlaqField hr D (Data.averages hr U) j hj = fieldAverage S hr j hj U := by
  cases j with
  | zero => exact Data.averages_apply_of_le hr U hj
  | succ i =>
    funext μ y
    simp only [dataPlaqField]
    rw [Data.averages_apply_of_le hr U hj, Data.averages_apply_of_le hr U (by omega : i ≤ S.k),
      ← fieldAverage_succ S hr hj U, ite_self]

namespace DomainSeq

/-- **A corner of a plaquette of `T^{(j)}`, read on the fine lattice, is the centre of a corner of
the plaquette**: a point of `plaqCornerSites j hj (y, μ, ν)` is the centre of the cell of a point
of `plaqCorners y μ ν`.  The converse is `DomainSeq.centre_mem_plaqCornerSites_of_mem`. -/
theorem exists_centre_eq_of_mem_plaqCornerSites {j : ℕ} {hj : j ≤ S.k} {y : Site (S.cellNum j)}
    {μ ν : Fin 4} {z : Site S.size} (hz : z ∈ plaqCornerSites j hj (y, μ, ν)) :
    ∃ q ∈ plaqCorners y μ ν, (S.cells j hj).centre q = z := by
  simp only [plaqCornerSites, mem_insert, mem_singleton] at hz
  rcases hz with rfl | rfl | rfl | rfl
  exacts [⟨y, mem_plaqCorners_self y μ ν, rfl⟩,
    ⟨y + unit _ μ, mem_insert_of_mem (mem_insert_self _ _), rfl⟩,
    ⟨y + unit _ ν, mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _)), rfl⟩,
    ⟨y + unit _ μ + unit _ ν,
      mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))), rfl⟩]

variable (D : DomainSeq S e he R)

open Blocks in
/-- **A site next to a cell of `Ω_{i+1}` lies in every set which contains the
`2 a₁`-neighbourhood of `Ω₁`** (Core, the remark after `def:support`, for a sequence of domains
with `RM ≥ 2L`): if the cell of `T^{(i+1)}` of a fine site `x` touches a cell `q` whose centre lies
in `Ω_{i+1}`, then `x ∈ W`.  For `i = 0` the site lies within `(L - 1)/2 + L ≤ 2L` of the centre of
`q`, a site of `Ω₁`; for `i ≥ 1` it lies in `Ω_i ⊆ Ω₁` (`mem_Ω_of_touch`).  The companion of
`HasCollar.bondCells_subset` for the cells around a corner of a plaquette of the data. -/
theorem HasCollar.mem_of_touch {D : DomainSeq S e he R} {W : Finset (Site S.size)}
    (hW : D.HasCollar W) (hRM : 2 * S.L ≤ R * S.L ^ e) {i : ℕ} (hi : i + 1 ≤ S.k)
    {q : Site (S.cellNum (i + 1))} (hq : (S.cells (i + 1) hi).centre q ∈ D.Ω (i + 1))
    {x : Site S.size} (hx : Cubes.Touch ((S.cells (i + 1) hi).cubeOf x) q) : x ∈ W := by
  rcases Nat.eq_zero_or_pos i with rfl | hi0
  · have hdist : dinf x ((S.cells (0 + 1) hi).centre q) ≤ (S.L ^ (0 + 1) - 1) / 2 + S.L ^ (0 + 1) :=
      (CubeGrid.dinf_centre_le (r := 1) (Cubes.near_iff.1 hx)).trans_eq (by rw [mul_one]; rfl)
    refine hW x _ hq (hdist.trans ?_)
    have := S.L_pos
    rw [zero_add, pow_one]
    omega
  · exact hW x x (D.Ω_anti hi0 (D.mem_Ω_of_touch hRM hi hq hx))
      (by rw [dinf_self]; exact Nat.zero_le _)

@[deprecated "Use `DomainSeq.HasCollar.mem_of_touch`." (since := "2026-12-23")]
theorem mem_of_touch_of_mem_of_dinf_le (hRM : 2 * S.L ≤ R * S.L ^ e) {W : Finset (Site S.size)}
    (hW : D.HasCollar W) {i : ℕ} (hi : i + 1 ≤ S.k)
    {q : Site (S.cellNum (i + 1))} (hq : (S.cells (i + 1) hi).centre q ∈ D.Ω (i + 1))
    {x : Site S.size} (hx : Cubes.Touch ((S.cells (i + 1) hi).cubeOf x) q) : x ∈ W :=
  hW.mem_of_touch hRM hi hq hx

end DomainSeq

variable [NeZero N]

/-- **The averages of a field with small plaquettes are regular data** (Core,
`lem:two-minimisers`(i), for one sequence of domains; see the implementation notes): let `D` be a
sequence of domains with `2L ≤ RM`, `W` a set with the collar of the width `2 a₁` about `Ω₁` (a
support of `def:support` with `R₂ M₁ ≥ 2`), and `U` a gauge field of the torus
with `|U(∂p) - 1| ≤ α (a₀/a_j)²` for the plaquettes `p` with corners in `W ∩ Ω_j`, for all `j ≤ k`,
where `0 ≤ α` and `L² α ≤ c₂` (`regAvgSmallConst`).  Then the data `V_j = M^j(U)` of the averages
of `U` are regular on `W` with the constant `2 L² α`. -/
theorem isRegularData_averages (hr : G.IsLogRadius r) (D : DomainSeq S e he R)
    (hRM : 2 * S.L ≤ R * S.L ^ e) {W : Finset (Site S.size)}
    (hW : D.HasCollar W) {U : GField G S.size} {α : ℝ}
    (hα : 0 ≤ α) (hc : (S.L : ℝ) ^ 2 * α ≤ regAvgSmallConst G r S.L)
    (hU : ∀ j ≤ S.k, ∀ x ν ρ, plaqCorners x ν ρ ⊆ W ∩ D.Ω j →
      (plaqDev U (x, ν, ρ) : ℝ) ≤ α * (S.spacing 0 / S.spacing j) ^ 2) :
    IsRegularData hr D W (Data.averages hr U) (2 * ((S.L : ℝ) ^ 2 * α)) := by
  have hL1 : (1 : ℝ) ≤ (S.L : ℝ) ^ 2 := one_le_pow₀ (by exact_mod_cast S.L_pos)
  intro j hj p hp hpW
  rw [dataPlaqField_averages]
  cases j with
  | zero =>
    refine (plaqDev_fieldAverage_zero_le S hr (W := W) (α := α) (fun x ν ρ hx ↦ ?_) p hpW).trans
      (by nlinarith)
    simpa [div_self (S.spacing_pos 0).ne'] using
      hU 0 hj x ν ρ (subset_inter hx (by rw [D.Ω_zero]; exact subset_univ _))
  | succ i =>
    obtain ⟨hlt, ⟨z, hz, hzΩ⟩, -⟩ := D.mem_layerPlaquettes.1 hp
    obtain ⟨y, μ, ν⟩ := p
    -- the corner `q` of the plaquette in `Ω_{i+1}`
    obtain ⟨q, -, rfl⟩ := DomainSeq.exists_centre_eq_of_mem_plaqCornerSites hz
    -- the cells of `T^{(i+1)}` which touch the cell of `q`
    set X : Finset (Site S.size) :=
      univ.filter fun x ↦ Cubes.Touch ((S.cells (i + 1) hj).cubeOf x) q with hX
    have hXU : (S.cells (i + 1) hj).IsUnion X := fun x hx x' hx' ↦ by
      rw [hX, mem_filter] at hx ⊢
      exact ⟨mem_univ _, (CubeGrid.mem_sites.1 hx') ▸ hx.2⟩
    have hpX : DomainSeq.plaqCornerSites (i + 1) hj (y, μ, ν) ⊆ X := fun x hx ↦ by
      obtain ⟨u, -, rfl⟩ := DomainSeq.exists_centre_eq_of_mem_plaqCornerSites hx
      rw [hX, mem_filter]
      exact ⟨mem_univ _, (CubeGrid.cubeOf_centre (g := S.cells (i + 1) hj) u).symm ▸
        DomainSeq.touch_of_mem_plaqCornerSites hlt.ne hx hz⟩
    have hXW : X ⊆ W ∩ D.Ω i := fun x hx ↦ by
      rw [hX, mem_filter] at hx
      exact mem_inter.2 ⟨hW.mem_of_touch hRM hj hzΩ hx.2,
        D.mem_Ω_of_touch hRM hj hzΩ hx.2⟩
    refine plaqDev_fieldAverage_le_two_mul_of_cells S hr hj hXU le_rfl (by positivity) hc
      (fun x ν' ρ hx ↦ ?_) _ hpX
    refine (hU i (by omega) x ν' ρ (hx.trans hXW)).trans_eq ?_
    rw [← S.spacing_zero_div_succ_sq_mul i]
    ring

/-- **The averages of a regular field of a larger support are regular data** (Core,
`lem:two-minimisers`(i)): let `D'` be a sequence of domains with `2L ≤ R'M'` and `W'` a set which
contains the fine sites within the distance `2 a₁` of `Ω'₁`; let `D` be a second sequence with
`Ω'_j ⊆ Ω_j` for all `j`, and `W ⊇ W'`.  If `U ∈ 𝔘_W(α)` for the sequence `D`
(`def:regular-fields`(i)), `0 ≤ α`, `L² α ≤ c₂`, then the averages `M^j(U)` of `U`, continued off
`W` by any background, are data regular on `W'` for the sequence `D'` with the constant
`2 L² α`. -/
theorem isRegularData_averages_extend_of_mem_regularFields (hr : G.IsLogRadius r)
    {e' : ℕ} {he' : e' ≤ S.mT} {R' : ℕ} (D' : DomainSeq S e' he' R')
    (hRM : 2 * S.L ≤ R' * S.L ^ e') {W' : Finset (Site S.size)}
    (hW' : D'.HasCollar W') (D : DomainSeq S e he R)
    (hΩ : ∀ j, D'.Ω j ⊆ D.Ω j) {W : Finset (Site S.size)} (hWW' : W' ⊆ W) (hG : G.LieInput)
    {α : ℝ} (hα : 0 ≤ α) (hc : (S.L : ℝ) ^ 2 * α ≤ regAvgSmallConst G r S.L)
    {U : SupportField G W} (hU : U ∈ regularFields D W hG α) (B : GField G S.size) :
    IsRegularData hr D' W' (Data.averages hr (U.extend B)) (2 * ((S.L : ℝ) ^ 2 * α)) :=
  isRegularData_averages hr D' hRM hW' hα hc fun _ hj _ _ _ hx ↦
    plaqDev_extend_le_of_mem_regularFields D hG hα hU B hj
      (hx.trans (inter_subset_inter hWW' (hΩ _)))

end CoreLean.WilsonLoop
