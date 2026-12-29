module

public import CoreLean.WilsonLoop.Core.CubeTest
public import CoreLean.WilsonLoop.Core.LayerDeviation
public import CoreLean.WilsonLoop.Core.ScalesDilation
public import CoreLean.WilsonLoop.Core.StraightAverages

@[expose] public section

/-!
# The data of a cube are regular if the plaquettes of the field are small

Core, the remark after `def:cube-minimiser`: the data of a cube are the averages of a straight extension, whose plaquettes are trivial or plaquettes of the field.

* `plaqDev_gridExt_le`: a plaquette of the straight extension of a field is trivial or a plaquette of the field.
* `isRegularData_cubeData`: if the plaquettes of `V_j` with corners in `W` are at most `a`, then the data of the cube are regular on `W` with the constant `a`.
-/

open Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

namespace WilsonLoop

open CubeGrid

variable {N : ℕ} {G : GaugeGroup N}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-- **A plaquette of the straight extension of a field is trivial or a plaquette of the field.** -/
theorem plaqDev_gridExt_le {n : ℕ} [NeZero n] (g : CubeGrid n) (V : GField G g.num) {a : ℝ} (ha : 0 ≤ a) {x : Site n} {μ ν : Fin 4} (hμν : μ ≠ ν)
    (hV : g.cubeOf (x + unit n μ) = g.cubeOf x + unit _ μ → g.cubeOf (x + unit n ν) = g.cubeOf x + unit _ ν →
      g.cubeOf (x + unit n μ + unit n ν) = g.cubeOf x + unit _ μ + unit _ ν → (plaqDev V (g.cubeOf x, μ, ν) : ℝ) ≤ a) :
    (plaqDev (gridExt g V) (x, μ, ν) : ℝ) ≤ a := by
  -- a step in the direction `μ` changes the cube at `x + e_ν` as at `x`
  have key : ∀ {μ ν : Fin 4}, μ ≠ ν → g.cubeOf (x + unit n ν + unit n μ) = g.cubeOf (x + unit n ν) + (g.cubeOf (x + unit n μ) - g.cubeOf x) := fun {μ ν} h => by
    funext σ
    by_cases hσ : σ = μ
    · subst hσ
      simp [CubeGrid.cubeOf, unit, Pi.single_eq_of_ne h]
    · simp [CubeGrid.cubeOf, unit, Pi.single_eq_of_ne hσ]
  have h1 := key hμν
  have h2 := key hμν.symm
  have hz : hs ((((1 : G.carrier) : GLN) : Mat) - 1) ≤ a := by
    rw [Subgroup.coe_one, Units.val_one, sub_self]; simpa [hs, hs2, ntr] using ha
  have hP : (plaqDev (gridExt g V) (x, μ, ν) : ℝ) = hs (((gridExt g V μ x * gridExt g V ν (x + unit n μ) * (gridExt g V μ (x + unit n ν))⁻¹ * (gridExt g V ν x)⁻¹ : G.carrier) : GLN).val - 1) := by
    rw [coe_plaqDev, plaq_eq]; rfl
  have hQ : (plaqDev V (g.cubeOf x, μ, ν) : ℝ) = hs (((V μ (g.cubeOf x) * V ν (g.cubeOf x + unit _ μ) * (V μ (g.cubeOf x + unit _ ν))⁻¹ * (V ν (g.cubeOf x))⁻¹ : G.carrier) : GLN).val - 1) := by
    rw [coe_plaqDev, plaq_eq]; rfl
  rw [hP]
  rw [hQ] at hV
  have hne : ∀ {σ : Fin 4} {y : Site n}, g.cubeOf (y + unit n σ) = g.cubeOf y → gridExt g V σ y = 1 := fun h => ite_eq_left h.symm
  have hne' : ∀ {σ : Fin 4} {y : Site n}, g.cubeOf (y + unit n σ) ≠ g.cubeOf y → gridExt g V σ y = V σ (g.cubeOf y) := fun h => ite_eq_right (Ne.symm h)
  by_cases hμ : g.cubeOf (x + unit n μ) = g.cubeOf x
  · have h3 : g.cubeOf (x + unit n ν + unit n μ) = g.cubeOf (x + unit n ν) := by rw [h1, hμ, sub_self, add_zero]
    have h4 : gridExt g V ν (x + unit n μ) = gridExt g V ν x := by
      by_cases hν : g.cubeOf (x + unit n ν) = g.cubeOf x
      · rw [hne hν, hne (by rw [h2, hν, sub_self, add_zero])]
      · rw [hne' hν, hne' (by rw [h2]; exact fun h => hν (sub_eq_zero.1 (add_eq_left.1 h))), hμ]
    rw [hne hμ, hne h3, h4, one_mul, inv_one, mul_one, mul_inv_cancel]
    exact hz
  · have hμ' := (g.cubeOf_add_unit x μ).resolve_left hμ
    have h3 : g.cubeOf (x + unit n ν + unit n μ) ≠ g.cubeOf (x + unit n ν) := by
      rw [h1]; exact fun h => hμ (sub_eq_zero.1 (add_eq_left.1 h))
    by_cases hν : g.cubeOf (x + unit n ν) = g.cubeOf x
    · have h4 : g.cubeOf (x + unit n μ + unit n ν) = g.cubeOf (x + unit n μ) := by rw [h2, hν, sub_self, add_zero]
      rw [hne hν, hne h4, hne' hμ, hne' h3, hν, mul_one, inv_one, mul_one, mul_inv_cancel]
      exact hz
    · have hν' := (g.cubeOf_add_unit x ν).resolve_left hν
      have h4 : g.cubeOf (x + unit n μ + unit n ν) ≠ g.cubeOf (x + unit n μ) := by
        rw [h2]; exact fun h => hν (sub_eq_zero.1 (add_eq_left.1 h))
      rw [hne' hμ, hne' h3, hne' hν, hne' h4, hμ', hν']
      exact hV hμ' hν' (by rw [h2, hμ', hν', add_sub_cancel_left])

variable [CompactSpace G.carrier] {r : ℝ} {C : CubeSystem}

/-- **The data of a cube are regular if the plaquettes of the field are small** (Core, the remark after `def:cube-minimiser`), for every sequence without domains of an order above `j`. -/
theorem isRegularData_cubeData (hr : G.IsLogRadius r) {j : ℕ} (hj : j ≤ C.k) {e : ℕ} {he : e ≤ C.mT} {R : ℕ} (D : DomainSeq C.toScales e he R)
    (hD : ∀ i, j < i → D.Ω i = ∅) {W : Finset (Site C.size)} (hW : (C.cells j hj).IsUnion W) {V : GField G (C.cellNum j)} {a : ℝ} (ha : 0 ≤ a)
    (hV : ∀ p : Site (C.cellNum j) × Fin 4 × Fin 4, p.2.1 ≠ p.2.2 → DomainSeq.plaqCornerSites j hj p ⊆ W → (plaqDev V p : ℝ) ≤ a) :
    IsRegularData hr D W (cubeData C hr j hj V) a := by
  intro i hi p hp hpW
  rcases lt_or_ge j i with hij | hij
  · rw [D.layerPlaquettes_eq_empty_of_Ω_eq_empty hi (hD i hij)] at hp
    exact absurd hp (Finset.notMem_empty _)
  have h1 : dataPlaqField hr D (cubeData C hr j hj V) i hi = cubeData C hr j hj V i := by
    cases i with
    | zero => rfl
    | succ i =>
      funext μ y
      simp only [dataPlaqField]
      split_ifs with h
      · rfl
      · simp only [cubeData, hi, (Nat.le_of_succ_le hi), ↓reduceDIte]
        rw [fieldAverage_succ]
  rw [h1, cubeData_eq_gridExt C hr hj V hij]
  obtain ⟨y, μ, ν⟩ := p
  have hμν : μ ≠ ν := (D.mem_layerPlaquettes.1 hp).1.ne
  simp only [DomainSeq.plaqCornerSites, Finset.insert_subset_iff, Finset.singleton_subset_iff] at hpW
  obtain ⟨c1, c2, c3, c4⟩ := hpW
  have hcell : ∀ {z : Site (C.cellNum i)}, (C.cells i hi).centre z ∈ W → (C.cells j hj).centre ((C.cellsOn hij hj).cubeOf z) ∈ W := fun {z} hz => by
    rw [C.cubeOf_cellsOn_eq_parent hij hj z, ← cubeOf_centre_eq_parent (g := C.cells i hi) (G :=
        C.cells j hj) (Scales.grid_side_dvd _ _ hij) z]
    exact (hW.mem_iff_centre _).1 hz
  refine plaqDev_gridExt_le (C.cellsOn hij hj) V ha hμν fun e1 e2 e3 => hV (_, μ, ν) hμν ?_
  simp only [DomainSeq.plaqCornerSites, Finset.insert_subset_iff, Finset.singleton_subset_iff]
  exact ⟨hcell c1, e1 ▸ hcell c2, e2 ▸ hcell c3, e3 ▸ hcell c4⟩

end WilsonLoop

end CoreLean

end
