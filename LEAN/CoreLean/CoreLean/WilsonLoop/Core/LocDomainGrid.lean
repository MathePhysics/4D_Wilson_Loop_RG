import CoreLean.DomainSum
import CoreLean.WilsonLoop.Core.CubeCountDilation
import CoreLean.WilsonLoop.Core.GridCentresTorus
import CoreLean.WilsonLoop.Core.LinearSize

/-!
# The domains of `𝐃_j` as connected sets of cubes of a grid

The localisation domains `X ∈ 𝐃_j` of Core `def:localisation`(i), (iv)
(`Continuum Limit Drafts/BALABAN_CORE.tex`) are the unions of cubes of the grid `π_j` of side
`M a_j` any two of which are joined by a chain of cubes of the union in which consecutive cubes
share a wall.  Upstream states them on the continuum torus (`RetainedSmallField.IsLocDomain`, on a
`SeqDom`), with their linear size `d_j(X)` (`RetainedSmallField.linearSize`); we describe a union
of cubes by the `Finset` of the indices of its cubes in the grid `S.grid (e + j)` of side
`L^{e + j} = M L^j` on the fine lattice (`CubeGrid.unionSites`), with the connectedness
`Cubes.IsConn` and the linear size `CubeGrid.linSize`.  This file identifies the two descriptions
for a sequence of domains `D` with the block size `M = L^e` (`DomainSeq.toSeqDom`).

## Main statements

* `CoreLean.WilsonLoop.Scales.gdom_iff`, `CoreLean.WilsonLoop.Scales.cubesIn_toTorus_unionSites`,
  `CoreLean.WilsonLoop.Scales.size_cubesIn_toTorus_unionSites`: the identification on the torus of
  a `Scales`, for the grid of side `a_e` and any identification `s N = ℓ_𝕋` of upstream's grid.
* `CoreLean.WilsonLoop.DomainSeq.isLocDomain_iff`: `X ∈ 𝐃_j` if and only if `X` is the closed
  union of the cells of the sites of a union `F` of cubes of the grid which is empty or
  connected.
* `CoreLean.WilsonLoop.DomainSeq.isLocDomain_toTorus_unionSites_iff`: the same for a given `F`.
* `CoreLean.WilsonLoop.DomainSeq.cubesIn_toTorus_unionSites`: upstream's indices of the cubes of
  the union of the cubes of `F` are `F`.
* `CoreLean.WilsonLoop.DomainSeq.linearSize_toTorus_unionSites`: `d_j(X)` is the linear size of
  `F` (`CubeGrid.linSize`).

## Implementation notes

The statements read `D` only through its numbers `L`, `k`, `m_𝕋` and `e`, as upstream's domains
do.  The empty set is a domain for upstream (no cubes, no chains); it is the union of the cubes of
`F = ∅`, which is not connected in the sense of `Cubes.IsConn`.

## References

* Core, `def:grids`, `def:localisation`(i), (iii), (iv), `eq:contracted-size`, `lem:cube-count`.
-/

open Set

noncomputable section

namespace CoreLean

namespace WilsonLoop

open Lattices RetainedSmallField

/-! ### Upstream's cubes of a union of cells -/

section Cast

variable {s p : ℝ} {N : ℕ} [NeZero N]

/-- The cubes of the grid of side `s` read on the torus of the side `p = sN`: the centre of the
cube `k` is the point `s k`. -/
private theorem cast_centre (h : s * N = p) (k : Fin 4 → ZMod N) (ν : Fin 4) :
    (cast (congrArg (fun q ↦ Fin 4 → AddCircle q) h) (centre s N k) : Tor p) ν =
      ((s * ((k ν).val : ℝ) : ℝ) : AddCircle p) := by
  subst h
  rfl

/-- **The cubes contained in a union of cubes of the grid are its cubes**: for a union `X` of the
cubes of side `s` centred at the points of a set `C` of lattice points, the cube `k` of upstream's
grid lies in `X` if and only if its centre lies in `C`. -/
private theorem mem_cubesIn_iff (h : s * N = p) (hs : 0 < s) {C : Set (Tor p)} (hC : C ⊆ Lat p s)
    (k : Fin 4 → ZMod N) :
    k ∈ DomainGrid.cubesIn h (⋃ c ∈ C, cell s c) ↔
      cast (congrArg (fun q ↦ Fin 4 → AddCircle q) h) (centre s N k) ∈ C := by
  subst h
  rw [cast_eq, DomainGrid.mem_cubesIn]
  exact ⟨DomainGrid.centre_mem_of_cube_subset hs hC,
    fun hk _ hz ↦ mem_iUnion₂.2 ⟨_, hk, hz⟩⟩

end Cast

namespace Scales

variable {S : Scales} {e : ℕ} (he : e ≤ S.mT + S.k)

/-- **The domains of the grid of side `a_e` are the connected unions of its cubes** (upstream's
`DomainGrid.GDom`, the form of `IsLocDomainSide` on the torus of `S`): a set `X` of the torus is a
union of closed cubes of side `a_e` centred at points of `T^{(e)}`, any two of which are joined by
a chain of its cubes sharing walls, if and only if it is the closed union of the cells of the
sites of a union `F` of cubes of the grid `S.grid e` which is empty or connected. -/
theorem gdom_iff {X : Set (Tor (ellT S.L S.mT))} :
    DomainGrid.GDom (ellT S.L S.mT) (sp S.L S.k e) X ↔
      ∃ F : Finset (S.grid e he).Idx, (F = ∅ ∨ Cubes.IsConn F) ∧
        X = S.toTorus ((S.grid e he).unionSites F) := by
  classical
  let P : (S.grid e he).Idx → Tor (ellT S.L S.mT) := fun i ↦ S.emb ((S.grid e he).centre i)
  have hinj : Function.Injective P := S.emb_injective.comp CubeGrid.centre_injective
  have hlat : ∀ c, c ∈ Lat (ellT S.L S.mT) (sp S.L S.k e) ↔ ∃ i, P i = c :=
    fun c ↦ mem_lat_iff_exists_centre S he
  -- two cubes share a wall if and only if their centres do
  have hwall : ∀ i i' : (S.grid e he).Idx, (∃ μ : Fin 4,
      P i' = P i + Pi.single μ ((sp S.L S.k e : ℝ) : AddCircle (ellT S.L S.mT)) ∨
        P i = P i' + Pi.single μ ((sp S.L S.k e : ℝ) : AddCircle (ellT S.L S.mT))) ↔
      ∃ μ : Fin 4, i' = i + Pi.single μ 1 ∨ i = i' + Pi.single μ 1 := fun i i' ↦
    exists_congr fun μ ↦ by
      change S.emb _ = S.emb _ + _ ∨ S.emb _ = S.emb _ + _ ↔ _
      rw [← emb_grid_centre_add_single, ← emb_grid_centre_add_single]
      exact or_congr hinj.eq_iff hinj.eq_iff
  constructor
  · rintro ⟨C, hC, rfl, hch⟩
    refine ⟨Finset.univ.filter fun i ↦ P i ∈ C, ?_, ?_⟩
    · by_cases hF : (Finset.univ.filter fun i ↦ P i ∈ C) = ∅
      · exact Or.inl hF
      refine Or.inr ((Cubes.isConn_iff_conn).2 (Contracted.Grid.conn_iff.2
        ⟨Finset.nonempty_iff_ne_empty.2 hF, fun i hi i' hi' ↦ ?_⟩))
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi hi'
      -- a chain of centres from `P i` gives a chain of cubes from `i`
      have key : ∀ c', Relation.ReflTransGen (fun a b ↦ a ∈ C ∧ b ∈ C ∧ ∃ μ : Fin 4,
          b = a + Pi.single μ ((sp S.L S.k e : ℝ) : AddCircle (ellT S.L S.mT)) ∨
            a = b + Pi.single μ ((sp S.L S.k e : ℝ) : AddCircle (ellT S.L S.mT))) (P i) c' →
          ∀ i', P i' = c' → Cubes.Linked (Finset.univ.filter fun i ↦ P i ∈ C) i i' := by
        intro c' hc'
        induction hc' with
        | refl => exact fun i' h ↦ hinj h ▸ Relation.ReflTransGen.refl
        | @tail b c₂ _ hbc ih =>
          intro i₂ hi₂
          obtain ⟨i₁, rfl⟩ := (hlat b).1 (hC hbc.1)
          have h₁ := ih i₁ rfl
          subst hi₂
          obtain ⟨μ, hμ⟩ := (hwall i₁ i₂).1 hbc.2.2
          by_cases he' : i₁ = i₂
          · exact he' ▸ h₁
          refine h₁.tail ⟨⟨he', ?_⟩, by simpa using hbc.1, by simpa using hbc.2.1⟩
          rcases hμ with h | h
          · exact ⟨(μ, true), by simp [wallNbr, h]⟩
          · exact ⟨(μ, false), by simp [wallNbr, h]⟩
      exact key _ (hch _ hi _ hi') i' rfl
    · rw [toTorus_unionSites_of_mem_iff he (Q := (· ∈ C)) fun i ↦ by simp [P]]
      ext z
      simp only [mem_iUnion, exists_prop, mem_ofPred_eq]
      exact ⟨fun ⟨c, hc, hz⟩ ↦ ⟨c, ⟨hC hc, hc⟩, hz⟩, fun ⟨c, ⟨_, hc⟩, hz⟩ ↦ ⟨c, hc, hz⟩⟩
  · rintro ⟨F, hF, rfl⟩
    refine ⟨P '' F, ?_, ?_, ?_⟩
    · rintro _ ⟨i, -, rfl⟩
      exact (hlat _).2 ⟨i, rfl⟩
    · rw [toTorus_unionSites, biUnion_image]
      rfl
    · rintro _ ⟨i, hi, rfl⟩ _ ⟨i', hi', rfl⟩
      rcases hF with rfl | hF
      · simp at hi
      have hl := (Contracted.Grid.conn_iff.1 ((Cubes.isConn_iff_conn).1 hF)).2 i hi i' hi'
      refine Relation.ReflTransGen.lift P (fun u v ⟨⟨_, p, hp⟩, hu, hv⟩ ↦
        ⟨⟨u, hu, rfl⟩, ⟨v, hv, rfl⟩, (hwall u v).2 ?_⟩) i i' hl
      obtain ⟨μ, _ | _⟩ := p
      · exact ⟨μ, Or.inr (by simp [hp, wallNbr])⟩
      · exact ⟨μ, Or.inl (by simp [hp, wallNbr])⟩

/-- **Upstream's indices of the cubes of a union of cubes of the grid are its indices**: for any
identification `s N = ℓ_𝕋` of upstream's grid of side `s = a_e` with `N` cubes per direction, the
cubes of upstream's grid contained in the closed union of the cells of the sites of the cubes of
`F` are those of `F` (`DomainGrid.cubesIn`). -/
theorem cubesIn_toTorus_unionSites {s : ℝ} (h : s * (S.grid e he).num = ellT S.L S.mT)
    (hs : s = sp S.L S.k e) (F : Finset (S.grid e he).Idx) :
    DomainGrid.cubesIn h (S.toTorus ((S.grid e he).unionSites F)) = F := by
  subst hs
  let P : (S.grid e he).Idx → Tor (ellT S.L S.mT) := fun i ↦ S.emb ((S.grid e he).centre i)
  have hinj : Function.Injective P := S.emb_injective.comp CubeGrid.centre_injective
  have hC : P '' F ⊆ Lat (ellT S.L S.mT) (sp S.L S.k e) := by
    rintro _ ⟨i, -, rfl⟩
    exact (mem_lat_iff_exists_centre S he).2 ⟨i, rfl⟩
  have hP : ∀ k, cast (congrArg (fun q ↦ Fin 4 → AddCircle q) h)
      (centre (sp S.L S.k e) (S.grid e he).num k) = P k := fun k ↦ by
    funext ν
    rw [cast_centre h]
    change _ = S.emb ((S.grid e he).centre k) ν
    rw [emb_grid_centre_apply he k ν (t := ((k ν).val : ℤ)) (by simp)]
    push_cast
    ring_nf
  have hX : S.toTorus ((S.grid e he).unionSites F) = ⋃ c ∈ P '' F, cell (sp S.L S.k e) c := by
    rw [toTorus_unionSites, biUnion_image]
    rfl
  ext k
  rw [hX, mem_cubesIn_iff h (sp_pos S.L_pos e) hC, hP, hinj.mem_set_image, Finset.mem_coe]

/-- **The linear size of a connected union of cubes is upstream's**: `CubeGrid.linSize F` is the
linear size `size s N` of upstream's indices of the cubes of the closed union of the cells of its
sites, for any identification `s N = ℓ_𝕋` with `s = a_e`. -/
theorem size_cubesIn_toTorus_unionSites {s : ℝ} (h : s * (S.grid e he).num = ellT S.L S.mT)
    (hs : s = sp S.L S.k e) {F : Finset (S.grid e he).Idx} (hF : Cubes.IsConn F) :
    CoreLean.size s (S.grid e he).num
        (DomainGrid.cubesIn h (S.toTorus ((S.grid e he).unionSites F))) =
      (S.grid e he).linSize F := by
  rw [cubesIn_toTorus_unionSites he h hs, CubeGrid.linSize_eq_size _ hF]
  exact size_eq_size (hs ▸ sp_pos S.L_pos e) (by exact_mod_cast CubeGrid.side_pos _) F

end Scales

namespace DomainSeq

variable {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R] (D : DomainSeq S e he R)
  {j : ℕ} (hj : j ≤ S.k)

/-- The side `M a_j` of the cubes of `π_j` of `D.toSeqDom` is `a_{e + j}`. -/
theorem gridSide_toSeqDom (j : ℕ) :
    gridSide D.toSeqDom (D.toSeqDom.L ^ D.toSeqDom.mM) j = sp S.L S.k (e + j) :=
  natCast_pow_mul_sp S.L S.k e j

variable {D}

/-- **The domains of `𝐃_j` are the connected unions of cubes of the grid** (Core,
`def:localisation`(i), (iv)): a set `X` of the torus is a domain of `𝐃_j` of `D.toSeqDom` if and
only if it is the closed union of the cells of the sites of a union `F` of cubes of the grid
`π_j` of side `M L^j` which is empty or connected (`Cubes.IsConn`: chains of cubes sharing
walls). -/
theorem isLocDomain_iff {X : Set (Tor (ellT S.L S.mT))} :
    IsLocDomain D.toSeqDom j X ↔
      ∃ F : Finset (S.grid (e + j) (Nat.add_le_add he hj)).Idx, (F = ∅ ∨ Cubes.IsConn F) ∧
        X = S.toTorus ((S.grid (e + j) (Nat.add_le_add he hj)).unionSites F) := by
  refine (isLocDomain_iff_gdom _ _ _).trans ?_
  change DomainGrid.GDom (ellT S.L S.mT) (gridSide D.toSeqDom (D.toSeqDom.L ^ D.toSeqDom.mM) j)
    X ↔ _
  rw [gridSide_toSeqDom]
  exact Scales.gdom_iff _

/-- **A union of cubes of the grid is a domain of `𝐃_j` if and only if it is empty or
connected.** -/
theorem isLocDomain_toTorus_unionSites_iff
    {F : Finset (S.grid (e + j) (Nat.add_le_add he hj)).Idx} :
    IsLocDomain D.toSeqDom j (S.toTorus ((S.grid (e + j) (Nat.add_le_add he hj)).unionSites F)) ↔
      F = ∅ ∨ Cubes.IsConn F := by
  refine (isLocDomain_iff hj).trans ⟨fun ⟨F', hF', e'⟩ ↦ ?_, fun hF ↦ ⟨F, hF, rfl⟩⟩
  rwa [CubeGrid.unionSites_injective (S.toTorus_injective e')]

/-- **Upstream's indices of the cubes of a union of cubes of the grid are its indices**: the cubes
of `π_j` of `D.toSeqDom` contained in the closed union of the cells of the sites of the cubes of
`F` are those of `F` (`DomainGrid.cubesIn`). -/
theorem cubesIn_toTorus_unionSites (F : Finset (S.grid (e + j) (Nat.add_le_add he hj)).Idx) :
    DomainGrid.cubesIn (scale_period D.toSeqDom hj)
        (S.toTorus ((S.grid (e + j) (Nat.add_le_add he hj)).unionSites F)) = F :=
  Scales.cubesIn_toTorus_unionSites _ (scale_period D.toSeqDom hj) (gridSide_toSeqDom D j) F

/-- **The linear size of a domain is the linear size of its cubes** (Core, `def:localisation`(iii),
`eq:contracted-size`): for a connected union `F` of cubes of the grid `π_j`, upstream's `d_j` of
the closed union of the cells of its sites is `CubeGrid.linSize F`. -/
theorem linearSize_toTorus_unionSites {F : Finset (S.grid (e + j) (Nat.add_le_add he hj)).Idx}
    (hF : Cubes.IsConn F) :
    linearSize D.toSeqDom j (S.toTorus ((S.grid (e + j) (Nat.add_le_add he hj)).unionSites F)) =
      (S.grid (e + j) (Nat.add_le_add he hj)).linSize F :=
  (linearSize_eq_size D.toSeqDom hj _).trans
    (Scales.size_cubesIn_toTorus_unionSites _ (scale_period D.toSeqDom hj)
      (gridSide_toSeqDom D j) hF)

end DomainSeq

end WilsonLoop

end CoreLean
