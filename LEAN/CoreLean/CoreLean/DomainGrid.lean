module

public import CoreLean.ContractedGeometry
public import CoreLean.LatticesTorus

@[expose] public section

/-! # The domains of `𝐃_j` as connected sets of cubes of the grid

BALABAN_CORE.tex (`7b1bc7ee4571`), `def:localisation`(i), (iv): a domain of `𝐃_j` is a union of cubes of the grid `π_j`
any two of which are joined by a chain of its cubes in which consecutive cubes share a wall; `lem:cube-count` and
`eq:domain-sum` are stated for the connected sets of cubes of the grid `(sℤ/sNℤ)⁴` (`CubeCountTorus.lean`, the cubes
indexed by `(ZMod N)⁴`).

The torus of the domains is `Tor p` with `p = sN`; the identification is the cast along `sN = p`. For a domain `X` (in the
form `GDom p s X` of `IsLocDomainSide`) the set `cubesIn h X` of the indices of the cubes contained in `X` satisfies:
* `X` is the union of these cubes (`gdom_eq_cubes`): a cube contained in `X` has its centre, a lattice point, in a cube
  `cell s c`, `c ∈ C`, of the domain, and two distinct lattice points are not both within `s/2` of a point, so the centre is
  `c` (`cells_inter`); conversely every `cell s c`, `c ∈ C`, is the cube of the index of `c` (`exists_centre_eq`);
* if `X` is not empty, the cubes form a connected set of the graph of the walls (`gdom_connected`): two cubes of `C`
  which share a wall have indices which are equal or neighbours (`centre_wallNbr`, `centre_injective`).
* `centre_mem_lat`, `exists_centre_eq`, `centre_injective`, `centre_wallNbr`, `GDom`, `cubesIn`, `mem_cubesIn`,
  `gdom_eq_cubes`, `gdom_connected`. -/

open Set

noncomputable section

namespace CoreLean
namespace DomainGrid

open Lattices

variable {s : ℝ} {N : ℕ} [NeZero N]

/-- `x ≡ z (mod N)` gives `sx ≡ sz` on the circle of the period `sN`. -/
lemma coe_val_eq (x : ZMod N) (z : ℤ) (h : (z : ZMod N) = x) :
    ((s * (x.val : ℝ) : ℝ) : AddCircle (s * N)) = ((s * (z : ℝ) : ℝ) : AddCircle (s * N)) := by
  have hv : (x.val : ℤ) = z % (N : ℤ) := by rw [← h, ZMod.val_intCast]
  have hz : z = (N : ℤ) * (z / N) + z % N := by rw [Int.emod_def]; ring
  have e : s * (z : ℝ) = s * (x.val : ℝ) + ((z / (N : ℤ) : ℤ) : ℝ) * (s * N) := by
    have : (z : ℝ) = (N : ℝ) * ((z / (N : ℤ) : ℤ) : ℝ) + ((x.val : ℤ) : ℝ) := by
      rw [hv]; exact_mod_cast hz
    rw [this]; push_cast; ring
  rw [e, AddCircle.coe_add, coe_int_mul_period, add_zero]

/-- The centres of the cubes are lattice points. -/
lemma centre_mem_lat (k : Fin 4 → ZMod N) : centre s N k ∈ Lat (s * N) s := fun ν =>
  ⟨((k ν).val : ℤ), by simp only [centre, proj, lift]; push_cast; congr 1; ring⟩

/-- **Every lattice point is the centre of a cube.** -/
lemma exists_centre_eq {c : Tor (s * N)} (hc : c ∈ Lat (s * N) s) : ∃ k, centre s N k = c := by
  choose r hr using hc
  refine ⟨fun ν => (r ν : ZMod N), funext fun ν => ?_⟩
  show ((s * (((r ν : ZMod N)).val : ℝ) : ℝ) : AddCircle (s * N)) = c ν
  rw [coe_val_eq _ (r ν) rfl, hr ν]
  congr 1; ring

/-- **The centres of distinct cubes are distinct.** -/
lemma centre_injective (hs : 0 < s) {k k' : Fin 4 → ZMod N} (h : centre s N k = centre s N k') : k = k' := by
  have hp : 0 < s * N := mul_pos hs (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N))
  have : Fact (0 < s * N) := ⟨hp⟩
  funext ν
  have hν := congrFun h ν
  simp only [centre, proj, lift] at hν
  have hmem : ∀ x : ZMod N, s * (x.val : ℝ) ∈ Ico (0 : ℝ) (0 + s * N) := fun x => by
    refine ⟨by positivity, ?_⟩
    rw [zero_add]
    exact mul_lt_mul_of_pos_left (by exact_mod_cast ZMod.val_lt x) hs
  have e := (AddCircle.coe_eq_coe_iff_of_mem_Ico (hmem (k ν)) (hmem (k' ν))).1 hν
  have e' : ((k ν).val : ℝ) = (k' ν).val := mul_left_cancel₀ hs.ne' e
  exact ZMod.val_injective N (by exact_mod_cast e')

/-- **The centre of the neighbour across a wall.** -/
lemma centre_wallNbr (k : Fin 4 → ZMod N) (μ : Fin 4) :
    centre s N (wallNbr (ZMod N) k (μ, true)) = centre s N k + Pi.single μ ((s : ℝ) : AddCircle (s * N)) := by
  funext ν
  simp only [wallNbr, ite_true, centre, proj, lift, Pi.add_apply]
  by_cases hν : ν = μ
  · subst hν
    simp only [Pi.single_eq_same]
    rw [coe_val_eq _ (((k ν).val : ℤ) + 1) (by push_cast; rw [ZMod.natCast_zmod_val])]
    push_cast
    rw [mul_add, mul_one, AddCircle.coe_add]
  · simp only [Pi.single_eq_of_ne hν, add_zero]

/-- **A domain of the grid of side `s`** of `Tor p` (the form of `IsLocDomainSide`). -/
def GDom (p s : ℝ) (X : Set (Tor p)) : Prop :=
  ∃ C ⊆ Lat p s, X = ⋃ c ∈ C, cell s c ∧
    ∀ c ∈ C, ∀ c' ∈ C, Relation.ReflTransGen (fun a b => a ∈ C ∧ b ∈ C ∧
      ∃ μ : Fin 4, b = a + Pi.single μ ((s : ℝ) : AddCircle p) ∨ a = b + Pi.single μ ((s : ℝ) : AddCircle p)) c c'

open Classical in
/-- The indices of the cubes contained in `X`, through the identification `sN = p`. -/
def cubesIn {p : ℝ} (h : s * N = p) (X : Set (Tor p)) : Finset (Fin 4 → ZMod N) :=
  Finset.univ.filter fun k => ∀ z ∈ cube s N k, cast (congrArg (fun q => Fin 4 → AddCircle q) h) z ∈ X

lemma mem_cubesIn (X : Set (Tor (s * N))) (k : Fin 4 → ZMod N) :
    k ∈ cubesIn (rfl : s * N = s * N) X ↔ cube s N k ⊆ X := by
  simp only [cubesIn, Finset.mem_filter, Finset.mem_univ, true_and, cast_eq]
  rfl

/-- The cube of a lattice point is its cell. -/
lemma cube_eq_cell (k : Fin 4 → ZMod N) : cube s N k = cell s (centre s N k) := rfl

/-- **A cube contained in a domain is one of its cubes.** -/
lemma centre_mem_of_cube_subset (hs : 0 < s) {C : Set (Tor (s * N))} (hC : C ⊆ Lat (s * N) s)
    {k : Fin 4 → ZMod N} (hk : cube s N k ⊆ ⋃ c ∈ C, cell s c) : centre s N k ∈ C := by
  have hmem : centre s N k ∈ cube s N k := Metric.mem_closedBall_self (by linarith)
  obtain ⟨c, hcC, hc⟩ := mem_iUnion₂.1 (hk hmem)
  by_contra hne
  have hN : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  have h := cells_inter hs hN (by ring) (centre_mem_lat k) (hC hcC) (fun e => hne (e ▸ hcC)) hmem hc
  rw [sub_self, norm_zero] at h
  linarith [h.1]

/-- **A domain is the union of the cubes it contains.** -/
theorem gdom_eq_cubes {X : Set (Tor (s * N))} (hX : GDom (s * N) s X) :
    X = cubes s N (cubesIn (rfl : s * N = s * N) X) := by
  obtain ⟨C, hC, rfl, -⟩ := hX
  refine Subset.antisymm (fun z hz => ?_) fun z hz => ?_
  · obtain ⟨c, hcC, hzc⟩ := mem_iUnion₂.1 hz
    obtain ⟨k, rfl⟩ := exists_centre_eq (hC hcC)
    refine mem_iUnion₂.2 ⟨k, (mem_cubesIn _ k).2 fun w hw => mem_iUnion₂.2 ⟨_, hcC, hw⟩, hzc⟩
  · obtain ⟨k, hk, hzk⟩ := mem_iUnion₂.1 hz
    exact (mem_cubesIn _ k).1 hk hzk

/-- **The cubes of a domain which is not empty form a connected set of the graph of the walls.** -/
theorem gdom_connected (hs : 0 < s) {X : Set (Tor (s * N))} (hX : GDom (s * N) s X) (hne : X.Nonempty) :
    ((wallGraph (ZMod N)).induce (cubesIn (rfl : s * N = s * N) X : Set (Fin 4 → ZMod N))).Connected := by
  have hXc := gdom_eq_cubes hX
  obtain ⟨C, hC, hXC, hch⟩ := hX
  have hmemC : ∀ k, k ∈ cubesIn (rfl : s * N = s * N) X ↔ centre s N k ∈ C := fun k => by
    rw [mem_cubesIn]
    constructor
    · intro hk; exact centre_mem_of_cube_subset hs hC (hXC ▸ hk)
    · intro hk; rw [hXC]; exact fun w hw => mem_iUnion₂.2 ⟨_, hk, hw⟩
  -- the chain of the centres gives a walk of the indices
  have hreach : ∀ c c' : Tor (s * N), Relation.ReflTransGen (fun a b => a ∈ C ∧ b ∈ C ∧
      ∃ μ : Fin 4, b = a + Pi.single μ ((s : ℝ) : AddCircle (s * N)) ∨
        a = b + Pi.single μ ((s : ℝ) : AddCircle (s * N))) c c' →
      c ∈ C → ∀ k k' : Fin 4 → ZMod N, centre s N k = c → centre s N k' = c' →
      ∀ (hk : k ∈ (cubesIn (rfl : s * N = s * N) X : Set (Fin 4 → ZMod N)))
        (hk' : k' ∈ (cubesIn (rfl : s * N = s * N) X : Set (Fin 4 → ZMod N))),
      ((wallGraph (ZMod N)).induce (cubesIn (rfl : s * N = s * N) X : Set (Fin 4 → ZMod N))).Reachable
        ⟨k, hk⟩ ⟨k', hk'⟩ := by
    intro c c' hcc' hc
    induction hcc' with
    | refl =>
      intro k k' hk hk' hkm hkm'
      have : k = k' := centre_injective hs (hk.trans hk'.symm)
      subst this; rfl
    | tail hab hbc ih =>
      rename_i b c₂
      intro k k' hk hk' hkm hkm'
      obtain ⟨hbC, -, μ, hμ⟩ := hbc
      obtain ⟨kb, hkb⟩ := exists_centre_eq (hC hbC)
      have hkbm : kb ∈ (cubesIn (rfl : s * N = s * N) X : Set (Fin 4 → ZMod N)) := (hmemC kb).2 (hkb ▸ hbC)
      refine (ih k kb hk hkb hkm hkbm).trans ?_
      by_cases he : kb = k'
      · subst he; rfl
      · refine SimpleGraph.Adj.reachable ?_
        show (wallGraph (ZMod N)).Adj kb k'
        rcases hμ with h | h
        · have : k' = wallNbr (ZMod N) kb (μ, true) :=
            centre_injective hs (by rw [hk', centre_wallNbr, hkb, h])
          exact ⟨he, (μ, true), this⟩
        · have : kb = wallNbr (ZMod N) k' (μ, true) :=
            centre_injective hs (by rw [hkb, centre_wallNbr, hk', h])
          exact SimpleGraph.Adj.symm (G := wallGraph (ZMod N)) ⟨Ne.symm he, (μ, true), this⟩
  obtain ⟨z, hz⟩ := hne
  rw [hXc] at hz
  obtain ⟨k₀, hk₀, -⟩ := mem_iUnion₂.1 hz
  have : Nonempty (cubesIn (rfl : s * N = s * N) X : Set (Fin 4 → ZMod N)) := ⟨⟨k₀, hk₀⟩⟩
  refine SimpleGraph.Connected.mk fun u v => ?_
  have hu := (hmemC u.1).1 u.2
  have hv := (hmemC v.1).1 v.2
  exact hreach _ _ (hch _ hu _ hv) hu u.1 v.1 rfl rfl u.2 v.2

end DomainGrid
end CoreLean

end
