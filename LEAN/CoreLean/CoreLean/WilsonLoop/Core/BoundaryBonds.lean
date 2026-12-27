module

public import CoreLean.WilsonLoop.Core.FinerGeometry
public import CoreLean.WilsonLoop.Core.LayerCongr
public import CoreLean.WilsonLoop.Core.MinimalSequenceDepth
public import CoreLean.WilsonLoop.Core.SiteNeighbourhood

/-!
# The boundary bonds of a sequence of domains made minimal along a surface

When the domains of a sequence are intersected, up to an order `p`, with the domains of the minimal
sequence of a set `A`, its layers change near the complement of `A` only, and there by bonds of the
scales `i < p`.  The Core (`Continuum Limit Drafts/BALABAN_CORE.tex`) calls them the *boundary
bonds* in `lem:last-tests-supports`(ii): the ends of such a bond lie in the blocks `B^p` of two
neighbouring points of `T^{(p)}` close to the complement of `A`.  This file proves that part of the
lemma for two sequences which agree on `Ω_p(A)` and above the order `p`.  These boundary bonds
are distinct from the sets `boundaryBonds` of `BoundaryGeometry` and `LabelBoundaryField` and
`boundaryBondsIn` of `EffectiveTerms`.

## Main definitions

* `CoreLean.WilsonLoop.Scales.IsBoundaryBond`: a bond of `T^{(i)}`, `i < p`, with both ends in the
  blocks `B^p(c)` of a bond `c` of `T^{(p)}` which lie in a given set.

## Main statements

* `CoreLean.WilsonLoop.CubeGrid.cubeOf_centre_add_unit_or`: a cube of a grid has a neighbour in a
  given direction in the same cube of a grid of at least three times the side.
* `CoreLean.WilsonLoop.Scales.exists_bondCells_of_mem_bondsWithin`: a bond of `T^{(i)}`, `i ≤ p`,
  with both ends in a union `W` of such cubes lies in the blocks `B^p(c) ⊂ W` of a bond `c`.
* `CoreLean.WilsonLoop.DomainSeq.mem_layerBonds_or_isBoundaryBond`: the dichotomy.

## References

* Core, `lem:last-tests-supports`(ii), `def:minimal-sequence`, `def:localised-sequence`.
-/

@[expose] public section

open Finset

namespace CoreLean.WilsonLoop

open Blocks

namespace Cubes

/-- **Two cubes which differ by at most one in one direction are equal or neighbours.** -/
theorem eq_or_eq_add_unit_of_cd_le_one {m : ℕ} {c c' : Fin 4 → ZMod m} {μ : Fin 4}
    (hoff : ∀ ν ≠ μ, c' ν = c ν) (h : cd (c' μ - c μ) ≤ 1) :
    c' = c ∨ c' = c + unit m μ ∨ c = c' + unit m μ := by
  have hval : ((c' μ - c μ).valMinAbs : ZMod m) = c' μ - c μ := ZMod.coe_valMinAbs _
  have h : (c' μ - c μ).valMinAbs = 0 ∨ (c' μ - c μ).valMinAbs = 1 ∨
      (c' μ - c μ).valMinAbs = -1 := by
    have : (c' μ - c μ).valMinAbs.natAbs ≤ 1 := h
    omega
  refine h.imp (fun h ↦ ?_) (Or.imp (fun h ↦ ?_) fun h ↦ ?_) <;> rw [h] at hval <;>
    funext ν <;> rcases eq_or_ne ν μ with rfl | hν
  · exact sub_eq_zero.1 (hval.symm.trans Int.cast_zero)
  · exact hoff ν hν
  · simpa [unit] using sub_eq_iff_eq_add'.1 (hval.symm.trans Int.cast_one)
  · simp [unit, hoff ν hν, hν]
  · have : c ν - c' ν = 1 := by rw [← neg_sub, ← hval]; simp
    simpa [unit] using sub_eq_iff_eq_add'.1 this
  · simp [unit, hoff ν hν, hν]

end Cubes

namespace CubeGrid

variable {n : ℕ} [NeZero n] {g G : CubeGrid n}

/-- **A cube has a neighbour in the same cube of a coarser grid** (Core, the proof of
`lem:last-tests-supports`(ii): "we replace one of them by a neighbour"): in every direction `μ` the
cube `c + e_μ` or the cube `c - e_μ` lies in the cube of the coarser grid which contains `c`, if the
side of the latter is at least three times that of `g`. -/
theorem cubeOf_centre_add_unit_or (h : 3 * g.side ≤ G.side) (c : g.Idx) (μ : Fin 4) :
    G.cubeOf (g.centre (c + unit _ μ)) = G.cubeOf (g.centre c) ∨
      G.cubeOf (g.centre (c - unit _ μ)) = G.cubeOf (g.centre c) := by
  obtain ⟨k, hk, hkc⟩ := exists_pt (g := G) (g.centre c)
  have hs := g.side_pos
  have hadd (c' : g.Idx) : g.centre (c' + unit _ μ) =
      g.centre c' + fun ν ↦ (((Pi.single μ (g.side : ℤ) : Fin 4 → ℤ) ν : ℤ) : ZMod n) :=
    centre_add_unit c' μ
  have key (t : ℤ) (ht : ((k μ + t).natAbs) ≤ (G.side - 1) / 2) :
      G.cubeOf (g.centre c + fun ν ↦ (((Pi.single μ t : Fin 4 → ℤ) ν : ℤ) : ZMod n)) =
        G.cubeOf (g.centre c) := by
    conv_lhs => rw [← hkc]
    rw [show (pt G (G.cubeOf (g.centre c)) k +
      fun ν ↦ (((Pi.single μ t : Fin 4 → ℤ) ν : ℤ) : ZMod n)) = _ from (pt_add _ _ _).symm]
    refine cubeOf_pt _ fun ν ↦ ?_
    by_cases hν : ν = μ
    · subst hν
      simpa using ht
    · simpa [Pi.single_eq_of_ne hν] using hk ν
  have hkμ := hk μ
  rcases le_or_gt (k μ) 0 with h₀ | h₀
  · left
    rw [hadd]
    exact key _ (by omega)
  · right
    have e : g.centre (c - unit _ μ) =
        g.centre c + fun ν ↦ (((Pi.single μ (-(g.side : ℤ)) : Fin 4 → ℤ) ν : ℤ) : ZMod n) := by
      have h' := hadd (c - unit _ μ)
      rw [sub_add_cancel] at h'
      rw [h', add_assoc, left_eq_add]
      funext ν
      by_cases hν : ν = μ
      · subst hν
        simp
      · simp [Pi.single_eq_of_ne hν]
    rw [e]
    exact key _ (by omega)

end CubeGrid

namespace Scales

variable {S : Scales}

/-- **The points of the blocks of a bond are within `2 a_p` of each other.** -/
theorem dinf_le_two_mul_of_mem_bondCells {p : ℕ} {hp : p ≤ S.k} {c : Fin 4 × Site (S.cellNum p)}
    {x x' : Site S.size} (hx : x ∈ S.bondCells hp c) (hx' : x' ∈ S.bondCells hp c) :
    dinf x x' ≤ 2 * S.L ^ p := by
  have h₁ := S.dinf_centre_le_of_mem_bondCells hx (mem_bondCells.1 hx')
  have h₂ : dinf x' ((S.cells p hp).centre ((S.cells p hp).cubeOf x')) ≤ (S.L ^ p - 1) / 2 :=
    mem_siteBox.1 (CubeGrid.sites_subset_siteBox _ (CubeGrid.mem_sites_cubeOf x'))
  have h₃ := dinf_triangle x ((S.cells p hp).centre ((S.cells p hp).cubeOf x')) x'
  rw [dinf_comm] at h₂
  omega

/-- **The boundary bonds in a set `A`** (Core, `lem:last-tests-supports`(ii)): the bonds `b` of
`T^{(i)}` with `i < p` which have both ends in the blocks `B^p(c)` of the ends of a bond `c` of
`T^{(p)}`, where these two blocks lie in `A`. -/
def IsBoundaryBond {p : ℕ} (hp : p ≤ S.k) (A : Finset (Site S.size)) {i : ℕ} (hi : i ≤ S.k)
    (b : Fin 4 × Site (S.cellNum i)) : Prop :=
  i < p ∧ ∃ c : Fin 4 × Site (S.cellNum p),
    S.bondCells hp c ⊆ A ∧ b ∈ S.bondsWithin i hi (S.bondCells hp c)

namespace IsBoundaryBond

variable {p : ℕ} {hp : p ≤ S.k} {A A' : Finset (Site S.size)} {i : ℕ} {hi : i ≤ S.k}
  {b : Fin 4 × Site (S.cellNum i)}

/-- The boundary bonds in a set are boundary bonds in a larger set. -/
theorem mono (h : S.IsBoundaryBond hp A hi b) (hA : A ⊆ A') : S.IsBoundaryBond hp A' hi b :=
  ⟨h.1, h.2.imp fun _ hc ↦ ⟨hc.1.trans hA, hc.2⟩⟩

/-- The ends of a boundary bond in a set lie in the set. -/
theorem mem_bondsWithin (h : S.IsBoundaryBond hp A hi b) : b ∈ S.bondsWithin i hi A :=
  let ⟨_, _, hc, hb⟩ := h
  bondsWithin_mono hc hb

end IsBoundaryBond

/-- **A bond with both ends in a union of cubes lies in two neighbouring blocks in the union**
(Core, the proof of `lem:last-tests-supports`(ii)): let `W` be a union of cubes of a grid whose side
is a multiple of `L^p` and at least `3 L^p`.  The ends of a bond of `T^{(i)}`, `i ≤ p`, with both
ends in `W` lie in the blocks `B^p` of two points of `T^{(p)}` which are equal or neighbours; if
they are equal, one of them is replaced by a neighbour in the same cube. -/
theorem exists_bondCells_of_mem_bondsWithin {p : ℕ} (hp : p ≤ S.k) {G : CubeGrid S.size}
    (hdvd : (S.cells p hp).side ∣ G.side) (hside : 3 * S.L ^ p ≤ G.side)
    {W : Finset (Site S.size)} (hW : G.IsUnion W) {i : ℕ} {hi : i ≤ S.k} (hip : i ≤ p)
    {b : Fin 4 × Site (S.cellNum i)} (hb : b ∈ S.bondsWithin i hi W) :
    ∃ c : Fin 4 × Site (S.cellNum p),
      S.bondCells hp c ⊆ W ∧ b ∈ S.bondsWithin i hi (S.bondCells hp c) := by
  have hWc : (S.cells p hp).IsUnion W := hW.of_dvd hdvd
  obtain ⟨hb₁, hb₂⟩ := Scales.mem_bondsWithin.1 hb
  set x := (S.cells i hi).centre b.2 with hx
  set y := (S.cells i hi).centre (b.2 + unit _ b.1) with hy
  have hx' := (hWc.mem_iff_centre x).1 hb₁
  have hy' := (hWc.mem_iff_centre y).1 hb₂
  set q := (S.cells p hp).cubeOf x with hq
  set q' := (S.cells p hp).cubeOf y with hq'
  -- the blocks of a bond of `T^{(p)}` with both ends in `W`
  have key (c : Fin 4 × Site (S.cellNum p)) (h₁ : (S.cells p hp).centre c.2 ∈ W)
      (h₂ : (S.cells p hp).centre (c.2 + unit _ c.1) ∈ W) (hqc : q = c.2 ∨ q = c.2 + unit _ c.1)
      (hqc' : q' = c.2 ∨ q' = c.2 + unit _ c.1) : ∃ c : Fin 4 × Site (S.cellNum p),
        S.bondCells hp c ⊆ W ∧ b ∈ S.bondsWithin i hi (S.bondCells hp c) :=
    ⟨c, S.bondCells_subset hp hWc h₁ h₂,
      Scales.mem_bondsWithin.2 ⟨mem_bondCells.2 hqc, mem_bondCells.2 hqc'⟩⟩
  have hoff : ∀ ν ≠ b.1, q' ν = q ν := fun ν hν ↦ by
    have : y ν = x ν := by
      refine (congrFun (centre_add_unit (g := S.cells i hi) b.2 b.1) ν).trans ?_
      simp [pt, Pi.single_eq_of_ne hν, hx]
    simp only [hq, hq', CubeGrid.cubeOf, this]
  have hnear : cd (q' b.1 - q b.1) ≤ 1 := by
    have h : dinf x y ≤ (S.cells p hp).side :=
      ((S.cells i hi).dinf_centre_add_unit_le b.2 b.1).trans (Nat.pow_le_pow_right S.L_pos hip)
    have h' : dinf y ((S.cells p hp).centre q') ≤ ((S.cells p hp).side - 1) / 2 :=
      mem_siteBox.1 (CubeGrid.sites_subset_siteBox _ (CubeGrid.mem_sites_cubeOf y))
    have h'' := dinf_triangle x y ((S.cells p hp).centre q')
    exact Cubes.near_iff'.1 (CubeGrid.near_cubeOf_iff_dinf_centre_le (r := 1).2 (by omega)) b.1
  have hcase : q' = q ∨ q' = q + unit _ b.1 ∨ q = q' + unit _ b.1 :=
    Cubes.eq_or_eq_add_unit_of_cd_le_one hoff hnear
  rcases hcase with h | h | h
  · rcases CubeGrid.cubeOf_centre_add_unit_or (g := S.cells p hp) (G := G) hside q b.1 with h' | h'
    · exact key (b.1, q) hx' (hW _ hx' (CubeGrid.mem_sites.2 h')) (Or.inl rfl) (Or.inl h)
    · have e : q - unit _ b.1 + unit _ b.1 = q := sub_add_cancel q (unit _ b.1)
      exact key (b.1, q - unit _ b.1) (hW _ hx' (CubeGrid.mem_sites.2 h'))
        (show (S.cells p hp).centre (q - unit _ b.1 + unit _ b.1) ∈ W from e.symm ▸ hx')
        (Or.inr e.symm) (Or.inr (h.trans e.symm))
  · exact key (b.1, q) hx' (h ▸ hy') (Or.inl rfl) (Or.inr h)
  · exact key (b.1, q') hy' (h ▸ hx') (Or.inr h) (Or.inl rfl)

end Scales

namespace DomainSeq

variable {S : Scales} {e e' : ℕ} {he : e ≤ S.mT} {he' : e' ≤ S.mT} {R R' : ℕ}
  {D : DomainSeq S e he R} {D' : DomainSeq S e' he' R'} {eMc M₁ : ℕ}

/-- **The layers of a sequence made minimal along a surface** (Core,
`lem:last-tests-supports`(ii)).  Let `W` and `A` be sets, and `W` a union of cubes of a grid whose
side is a multiple of `L^p` and at least `3 L^p` (in the Core `W ⊆ A`).  Let the domains of `D'` and
`D` agree in `W` above the order `p`, and on `Ω_p(A)`, the domain of the minimal sequence of `A`, up
to the order `p`, and let the domain of `D'` of the order `p` lie in that of `D` in `W`. Then a
bond of a layer of `D'` with both ends in `W` is a bond of the same layer of `D` or a boundary
bond in the part of `W` within the distance `t_p + 2 a_p` of the complement of `A`, `t_p` being
the depth of `Ω_p(A)`. -/
theorem mem_layerBonds_or_isBoundaryBond {p : ℕ} (hp : p ≤ S.k) (hfit : eMc ≤ S.mT)
    {G : CubeGrid S.size} (hdvd : (S.cells p hp).side ∣ G.side) (hside : 3 * S.L ^ p ≤ G.side)
    {W A : Finset (Site S.size)} (hW : G.IsUnion W)
    (hgt : ∀ i, p < i → ∀ x ∈ W, (x ∈ D'.Ω i ↔ x ∈ D.Ω i))
    (hself : ∀ x ∈ W, x ∈ D'.Ω p → x ∈ D.Ω p)
    (hle : ∀ i ≤ p, ∀ x ∈ minimalDomain S eMc M₁ A p, (x ∈ D'.Ω i ↔ x ∈ D.Ω i))
    {i : ℕ} {hi : i ≤ S.k} {b : Fin 4 × Site (S.cellNum i)} (hb : b ∈ D'.layerBonds i hi)
    (hbW : b ∈ S.bondsWithin i hi W) :
    b ∈ D.layerBonds i hi ∨ S.IsBoundaryBond hp
      (W ∩ siteNbhd Aᶜ (minimalDepth S eMc M₁ p + 2 * S.L ^ p)) hi b := by
  obtain ⟨hb₁, hb₂⟩ := Scales.mem_bondsWithin.1 hbW
  rcases lt_trichotomy i p with hip | rfl | hip
  · by_cases h : ∀ z, (z = b.2 ∨ z = b.2 + unit _ b.1) →
        (S.cells i hi).centre z ∈ minimalDomain S eMc M₁ A p
    · refine Or.inl ((mem_layerBonds_congr fun j x hj hx ↦ hle j (by omega) x ?_).1 hb)
      rcases hx with rfl | rfl
      exacts [h _ (Or.inl rfl), h _ (Or.inr rfl)]
    · push Not at h
      obtain ⟨z, hz, hzA⟩ := h
      obtain ⟨w, hw, hwz⟩ := exists_dinf_le_of_not_distGE fun h ↦
        hzA (mem_minimalDomain_of_distGE (by omega) h)
      obtain ⟨c, hcW, hbc⟩ := Scales.exists_bondCells_of_mem_bondsWithin hp hdvd hside hW hip.le hbW
      obtain ⟨hc₁, hc₂⟩ := Scales.mem_bondsWithin.1 hbc
      have hzc : (S.cells i hi).centre z ∈ S.bondCells hp c := by
        rcases hz with rfl | rfl
        exacts [hc₁, hc₂]
      refine Or.inr ⟨hip, c, subset_inter hcW fun x hx ↦ mem_siteNbhd.2 ⟨w, hw, ?_⟩, hbc⟩
      rw [dinf_comm] at hwz
      exact (dinf_triangle _ _ _).trans ((add_le_add
        (Scales.dinf_le_two_mul_of_mem_bondCells hx hzc) hwz).trans_eq (add_comm _ _))
  · obtain ⟨h, h₁, h₂⟩ := (mem_layerBonds _).1 hb
    exact Or.inl ((mem_layerBonds _).2 ⟨h.imp (hself _ hb₁) (hself _ hb₂),
      mt (hgt _ (Nat.lt_succ_self _) _ hb₁).2 h₁, mt (hgt _ (Nat.lt_succ_self _) _ hb₂).2 h₂⟩)
  · refine Or.inl ((mem_layerBonds_congr fun j x hj hx ↦ hgt j (by omega) x ?_).1 hb)
    rcases hx with rfl | rfl
    exacts [hb₁, hb₂]

end DomainSeq

end CoreLean.WilsonLoop
