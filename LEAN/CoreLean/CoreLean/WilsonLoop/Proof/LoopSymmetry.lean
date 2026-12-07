import CoreLean.WilsonLoop.Proof.LatticeInvariance
import CoreLean.WilsonLoop.Sanity.Gauge
import CoreLean.WilsonLoop.Geometry

/-!
# The image of a loop under a symmetry of the lattice

A symmetry `h` of the lattice with `n` sites per side maps a loop `C` to a loop `hC`, with the
image orientation ([WL], before `cor:symmetries`), and it is also a symmetry of every finer lattice.
The Wilson loops satisfy `W_χ(C) ∘ h = W_χ(hC)` ([WL], before `lem:lattice-invariance`), so that the
expectations of the observables of an ensemble and of its image agree at every cutoff.

## Main definitions

* `CoreLean.WilsonLoop.LatticeSymm.scale`: a symmetry of the lattice with `n` sites per side as
  a symmetry of the lattice with `r * n` sites per side.
* `CoreLean.WilsonLoop.Loop.map`, `CoreLean.WilsonLoop.Ensemble.map`: the images `hC` and `h𝒞`.

## Main results

* `CoreLean.WilsonLoop.LatticeSymm.map_bond_refinePath`: reading a path on a finer lattice
  commutes with the symmetry.
* `CoreLean.WilsonLoop.Ensemble.observable_map`: `W_{h𝒞}(U) = W_𝒞(hU)`.
* `CoreLean.WilsonLoop.Ensemble.expect_observable_map`: `𝔼[W_{h𝒞}] = 𝔼[W_𝒞]`.
-/

noncomputable section

namespace CoreLean

namespace WilsonLoop

variable {N n : ℕ} [NeZero n]

namespace LatticeSymm

variable (h : LatticeSymm n) (r : ℕ)

/-- A symmetry of the lattice with `n` sites per side as a symmetry of the lattice with `r * n`
sites per side, in which the first lattice is included by `scaleSite r`. -/
def scale : LatticeSymm (r * n) := ⟨h.perm, h.sign, scaleSite r h.shift⟩

omit [NeZero n] in
/-- `h(x + k e_μ) = h(x) + k ε_μ e_{σ μ}`. -/
theorem site_add_zsmul_unit (x : Site n) (k : ℤ) (μ : Fin 4) :
    h.site (x + k • unit n μ) = h.site x + k • h.eps μ • unit n (h.perm μ) := by
  funext ν
  obtain ⟨ρ, rfl⟩ := h.perm.surjective ν
  by_cases hρ : ρ = μ
  · subst hρ; simp [unit]; ring
  · have : h.perm ρ ≠ h.perm μ := fun e ↦ hρ (h.perm.injective e)
    simp [unit, Pi.single_eq_of_ne hρ, Pi.single_eq_of_ne this]

/-- The inclusion of the coarse lattice in the fine one commutes with the symmetry. -/
theorem scale_site_scaleSite (x : Site n) :
    (h.scale r).site (scaleSite r x) = scaleSite r (h.site x) := by
  have hsite : h.site x = (fun ν ↦ h.eps (h.perm.symm ν) * x (h.perm.symm ν)) + h.shift := rfl
  rw [hsite, scaleSite_add]
  funext ν
  simp only [site, scale, Pi.add_apply, add_left_inj, eps]
  by_cases hs : h.sign (h.perm.symm ν)
  · simp [hs, scaleSite]
  · have := congrFun (scaleSite_neg r fun ν ↦ x (h.perm.symm ν)) ν
    simpa [scaleSite, hs] using this.symm

/-- Reading a bond on a finer lattice commutes with the symmetry. -/
theorem map_bond_refineBond (b : Bond n) :
    (refineBond r b).map (h.scale r).bond = refineBond r (h.bond b) := by
  obtain ⟨x, μ, s⟩ := b
  simp only [refineBond, List.map_map]
  refine List.map_congr_left fun j _ ↦ ?_
  simp only [Function.comp_apply, bond, Bond.mk.injEq]
  refine ⟨?_, rfl, rfl⟩
  rw [site_add_zsmul_unit, scale_site_scaleSite]
  cases s <;> by_cases hs : h.sign μ = true <;> simp [scale, eps, hs]

/-- Reading a path on a finer lattice commutes with the symmetry. -/
theorem map_bond_refinePath (γ : List (Bond n)) :
    (refinePath r γ).map (h.scale r).bond = refinePath r (γ.map h.bond) := by
  simp only [refinePath, List.map_flatMap, List.flatMap_map, map_bond_refineBond]

end LatticeSymm

/-- The image `hC` of a loop under a symmetry of the lattice, with the image orientation
([WL], before `cor:symmetries`). -/
def Loop.map (C : Loop n) (h : LatticeSymm n) : Loop n where
  bonds := C.bonds.map h.bond
  three_le := by simpa using C.three_le
  closed := by
    intro p hp
    rw [← List.map_rotate, List.zip_map, List.mem_map] at hp
    obtain ⟨q, hq, rfl⟩ := hp
    simp only [Prod.map_fst, Prod.map_snd, h.bond_plus, LatticeSymm.bond_site, C.closed q hq]
  nodup := by
    have : (C.bonds.map h.bond).map Bond.site = (C.bonds.map Bond.site).map h.site := by
      simp [List.map_map, Function.comp_def]
    rw [this]
    exact C.nodup.map h.site_injective

omit [NeZero n] in
@[simp] theorem Loop.map_bonds (C : Loop n) (h : LatticeSymm n) :
    (C.map h).bonds = C.bonds.map h.bond := rfl

omit [NeZero n] in
@[simp] theorem Loop.perimeter_map (C : Loop n) (h : LatticeSymm n) :
    (C.map h).perimeter = C.perimeter := by
  simp [Loop.perimeter]

variable {G : GaugeGroup N}

/-- `U(hC) = (hU)(C)`: the holonomy of the image of a loop ([WL], before `lem:lattice-invariance`).
-/
theorem Loop.hol_map (C : Loop n) (h : LatticeSymm n) (r : ℕ) [NeZero (r * n)]
    (V : GField G (r * n)) : (C.map h).hol r V = C.hol r ((h.scale r).pullback V) := by
  unfold Loop.hol
  rw [LatticeSymm.hol_pullback, LatticeSymm.map_bond_refinePath, Loop.map_bonds]

/-- The image `h𝒞` of an ensemble, with the same characters ([WL], before `cor:symmetries`). -/
def Ensemble.map (E : Ensemble n G) (h : LatticeSymm n) : Ensemble n G where
  loops := E.loops.map fun p ↦ (p.1.map h, p.2)
  ne_nil := by simpa using E.ne_nil
  disjoint := by
    refine (List.pairwise_map).2 (E.disjoint.imp fun {a b} hab x hx hx' ↦ ?_)
    simp only [Loop.sites, Loop.map_bonds, List.map_map, List.mem_map, Function.comp_apply,
      LatticeSymm.bond_site] at hx hx'
    obtain ⟨c, hc, rfl⟩ := hx
    obtain ⟨c', hc', hcc⟩ := hx'
    exact hab c.site (List.mem_map_of_mem hc)
      (h.site_injective hcc ▸ List.mem_map_of_mem hc')

/-- `W_{h𝒞}(U) = W_𝒞(hU)` ([WL], before `lem:lattice-invariance`). -/
theorem Ensemble.observable_map (E : Ensemble n G) (h : LatticeSymm n) (r : ℕ)
    [NeZero (r * n)] (V : GField G (r * n)) :
    (E.map h).observable r V = E.observable r ((h.scale r).pullback V) := by
  simp only [Ensemble.observable, Ensemble.map, List.map_map, Function.comp_def, Loop.hol_map]

/-- The expectations of the observables of an ensemble and of its image under a symmetry of the
lattice agree at every cutoff and every coupling ([WL] `lem:lattice-invariance`). -/
theorem Ensemble.expect_observable_map [CompactSpace G.carrier] (E : Ensemble n G)
    (h : LatticeSymm n) (r : ℕ) [NeZero (r * n)] (β : ℝ) :
    expect G (r * n) β ((E.map h).observable r) = expect G (r * n) β (E.observable r) := by
  rw [← (h.scale r).expect_comp_pullback β (E.observable r)]
  exact congrArg _ (funext fun V ↦ E.observable_map h r V)

end WilsonLoop

end CoreLean
