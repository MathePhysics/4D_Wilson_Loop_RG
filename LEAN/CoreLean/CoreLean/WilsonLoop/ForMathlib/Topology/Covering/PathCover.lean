module

public import Mathlib.Topology.Algebra.Group.Neighborhood
public import Mathlib.Topology.Algebra.Group.Quotient
public import Mathlib.Topology.ContinuousMap.Algebra
public import Mathlib.Topology.Homotopy.Lifting
public import Mathlib.Topology.Homotopy.LocallyContractible

/-!
# The universal covering group by based paths

We construct the universal cover of a connected, locally path connected,
semilocally simply connected topological group. See Hatcher, *Algebraic Topology*, §1.3.

## Main definitions

* `PathCover G` is the group of paths from the identity modulo homotopy fixing both ends.
* `PathCover.ofPath` takes a path from the identity to its class.
* `PathCover.proj` sends a class to its endpoint.

## Main statements

* `PathCover.isCoveringMap_proj`: the endpoint homomorphism is a covering map.
* `PathCover.simplyConnectedSpace`: if it is a covering map, its domain is simply connected.

## Implementation notes

Use pointwise multiplication and the quotient of the compact-open topology. Local path
connectedness makes evaluation open. Small loops being null-homotopic makes the kernel
discrete. The lift of a path starting at the identity is given by its initial segments.
-/

@[expose] public section

noncomputable section

open Filter Set Topology unitInterval

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- Relative homotopy respects pointwise multiplication. -/
theorem ContinuousMap.HomotopicRel.mul {X : Type*} [TopologicalSpace X]
    {M : Type*} [Mul M] [TopologicalSpace M] [ContinuousMul M]
    {f g f' g' : C(X, M)} {s : Set X} (hf : f.HomotopicRel f' s)
    (hg : g.HomotopicRel g' s) : (f * g).HomotopicRel (f' * g') s := by
  obtain ⟨F⟩ := hf
  obtain ⟨H⟩ := hg
  refine ⟨{ toContinuousMap := F.toContinuousMap * H.toContinuousMap
            map_zero_left := fun x ↦ congrArg₂ (· * ·) (F.apply_zero x) (H.apply_zero x)
            map_one_left := fun x ↦ congrArg₂ (· * ·) (F.apply_one x) (H.apply_one x)
            prop' := fun t x hx ↦ congrArg₂ (· * ·) (F.prop t x hx) (H.prop t x hx) }⟩

namespace PathCover

variable (G)

/-- Paths starting at the identity, with pointwise multiplication. -/
def paths : Subgroup C(I, G) :=
  ((Pi.evalMonoidHom _ 0).comp ContinuousMap.coeFnMonoidHom).ker

@[simp] theorem mem_paths (p : C(I, G)) : p ∈ paths G ↔ p 0 = 1 := Iff.rfl

/-- Loops null-homotopic relative to both endpoints. -/
def nullLoops : Subgroup (paths G) where
  carrier := {p | p.val.HomotopicRel 1 {0, 1}}
  one_mem' := .refl _
  mul_mem' := by
    intro p q hp hq
    change p.val.HomotopicRel 1 {0, 1} at hp
    change q.val.HomotopicRel 1 {0, 1} at hq
    simpa only [one_mul] using! hp.mul hq
  inv_mem' := by
    intro p hp
    change p.val.HomotopicRel 1 {0, 1} at hp
    have h : p.val⁻¹.HomotopicRel (1 : C(I, G))⁻¹ {0, 1} :=
      hp.comp_continuousMap ⟨Inv.inv, continuous_inv⟩
    simpa only [inv_one] using! h

@[simp] theorem mem_nullLoops (p : paths G) :
    p ∈ nullLoops G ↔ p.val.HomotopicRel 1 {0, 1} := Iff.rfl

instance : (nullLoops G).Normal where
  conj_mem p hp q := by
    rw [mem_nullLoops] at hp ⊢
    have h := (ContinuousMap.HomotopicRel.refl q.val).mul hp
    simpa only [Subgroup.coe_mul, Subgroup.coe_inv, mul_one, mul_inv_cancel] using
      h.mul (.refl q.val⁻¹)

/-- The compact-open topology makes based paths a topological group. -/
instance : IsTopologicalGroup (paths G) := by
  let : IsTopologicalGroup C(I, G) :=
    { continuous_inv := ContinuousMap.continuous_postcomp ⟨Inv.inv, continuous_inv⟩ }
  infer_instance

end PathCover

/-- The path covering group of `G`, with the quotient topology. -/
abbrev PathCover (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] :=
  PathCover.paths G ⧸ PathCover.nullLoops G

namespace PathCover

variable (G)

/-- The quotient identifies precisely those paths homotopic relative to both endpoints. -/
theorem mk_eq_mk_iff (p q : paths G) :
    (p : PathCover G) = q ↔ p.val.HomotopicRel q.val {0, 1} := by
  rw [QuotientGroup.eq, mem_nullLoops, Subgroup.coe_mul, Subgroup.coe_inv]
  constructor
  · intro h
    simpa only [mul_inv_cancel_left, mul_one] using
      ((ContinuousMap.HomotopicRel.refl p.val).mul h).symm
  · intro h
    simpa only [inv_mul_cancel] using (ContinuousMap.HomotopicRel.refl p.val⁻¹).mul h.symm

variable {G} in
/-- The class of a path with specified endpoint in the covering group (Hatcher, §1.3). -/
def ofPath {x : G} (p : Path (1 : G) x) : PathCover G :=
  ↑(⟨p.toContinuousMap, p.source⟩ : paths G)

/-- Two paths to the same endpoint give the same class precisely when homotopic
relative to the endpoints (Hatcher, §1.3). -/
theorem ofPath_eq_ofPath_iff {x : G} (p q : Path (1 : G) x) :
    ofPath p = ofPath q ↔ p.Homotopic q :=
  mk_eq_mk_iff G ⟨p.toContinuousMap, p.source⟩ ⟨q.toContinuousMap, q.source⟩

/-- The endpoint homomorphism on classes of based paths. -/
def proj : PathCover G →* G :=
  QuotientGroup.lift (nullLoops G)
    { toFun := fun p ↦ p.val 1, map_one' := rfl, map_mul' := fun _ _ ↦ rfl }
    (fun p hp ↦ ((mem_nullLoops G p).mp hp).fst_eq_snd (.inr rfl))

@[simp] theorem proj_mk (p : paths G) : proj G p = p.val 1 := rfl

@[simp] theorem proj_ofPath {x : G} (p : Path (1 : G) x) : proj G (ofPath p) = x := p.target

@[fun_prop]
theorem continuous_proj : Continuous (proj G) := by
  apply (QuotientGroup.isQuotientMap_mk (nullLoops G)).continuous_iff.mpr
  exact (continuous_eval_const (1 : I)).comp continuous_subtype_val

/-- Every point of a path connected group is an endpoint. -/
theorem surjective_proj [PathConnectedSpace G] : Function.Surjective (proj G) := by
  intro x
  obtain ⟨p⟩ := PathConnectedSpace.joined (1 : G) x
  exact ⟨ofPath p, proj_ofPath G p⟩

/-- In a locally path connected group the endpoint homomorphism is open. Small
neighbourhoods of the constant path contain all paths in a path connected neighbourhood. -/
theorem isOpenMap_proj [LocallyPathConnectedSpace G] : IsOpenMap (proj G) := by
  rw [IsTopologicalGroup.isOpenMap_iff_nhds_one]
  intro s hs
  have h : {p : paths G | proj G p ∈ s} ∈ 𝓝 (1 : paths G) :=
    (QuotientGroup.continuous_mk (N := nullLoops G)).continuousAt.preimage_mem_nhds hs
  obtain ⟨V, hV, hsub⟩ := (mem_nhds_subtype _ _ _).mp h
  obtain ⟨⟨K, U⟩, ⟨-, hU, hpc⟩, hmaps⟩ :=
    (path_connected_basis (1 : G)).nhds_continuousMapConst.mem_iff.mp hV
  refine mem_of_superset hU fun x hx ↦ ?_
  obtain ⟨p, hp⟩ := hpc.joinedIn 1 (mem_of_mem_nhds hU) x hx
  have hm : (⟨p.toContinuousMap, p.source⟩ : paths G) ∈ {p : paths G | proj G p ∈ s} :=
    hsub (hmaps (fun t _ ↦ hp t))
  exact p.target ▸ (show p 1 ∈ s from hm)

variable {G}

/-- Small loops being null-homotopic is enough to isolate the identity in the kernel.
The other points of the kernel are then isolated by translation. -/
theorem isDiscrete_ker {U : Set G} (hU : U ∈ 𝓝 1)
    (hloop : ∀ p : Path (1 : G) 1, (∀ t, p t ∈ U) → p.Homotopic (.refl 1)) :
    IsDiscrete ((proj G).ker : Set (PathCover G)) := by
  apply isDiscrete_iff_discreteTopology.mpr
  change DiscreteTopology (proj G).ker
  apply discreteTopology_of_isOpen_singleton_one
  obtain ⟨V, hVU, hV, h1⟩ := mem_nhds_iff.mp hU
  let S := {p : paths G | MapsTo p.val univ V}
  have hS : IsOpen S :=
    (ContinuousMap.isOpen_setOfPred_mapsTo isCompact_univ hV).preimage continuous_subtype_val
  have he : ({1} : Set (proj G).ker) =
      Subtype.val ⁻¹' (QuotientGroup.mk (s := nullLoops G) '' S) := by
    ext x
    constructor
    · rintro rfl
      exact ⟨1, fun _ _ ↦ h1, rfl⟩
    · rintro ⟨p, hp, he⟩
      have htarget : p.val 1 = 1 := (congrArg (proj G) he).trans x.property
      apply Subtype.ext
      rw [← he]
      let γ : Path (1 : G) 1 := ⟨p.val, p.property, htarget⟩
      exact (ofPath_eq_ofPath_iff G γ (.refl 1)).mpr
        (hloop γ fun t ↦ hVU (hp (mem_univ t)))
  rw [he]
  exact (QuotientGroup.isOpenMap_coe _ hS).preimage continuous_subtype_val

/-- The endpoint is a covering map for a connected, locally path connected group
semilocally simply connected at the identity. -/
theorem isCoveringMap_proj [ConnectedSpace G] [LocallyPathConnectedSpace G]
    {U : Set G} (hU : U ∈ 𝓝 1)
    (hloop : ∀ p : Path (1 : G) 1, (∀ t, p t ∈ U) → p.Homotopic (.refl 1)) :
    IsCoveringMap (proj G) := by
  have : PathConnectedSpace G := pathConnectedSpace_iff_connectedSpace.mpr inferInstance
  have hq := (isOpenMap_proj G).isQuotientMap (continuous_proj G) (surjective_proj G)
  exact (hq.isQuotientCoveringMap_of_isDiscrete_ker_monoidHom
    (isDiscrete_ker hU hloop)).isCoveringMap

/-- In particular the endpoint covers every connected group with a basis of contractible
neighbourhoods. -/
theorem isCoveringMap_proj_of_stronglyLocallyContractibleSpace (G : Type*) [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [ConnectedSpace G]
    [StronglyLocallyContractibleSpace G] : IsCoveringMap (proj G) := by
  obtain ⟨U, ⟨hU, hc⟩, -⟩ := (contractible_basis (1 : G)).mem_iff.mp univ_mem
  have hs : IsSimplyConnected U := inferInstanceAs (SimplyConnectedSpace U)
  apply isCoveringMap_proj hU
  intro p hp
  obtain ⟨F, -⟩ := (isSimplyConnected_iff_exists_homotopy_refl_forall_mem.mp hs).2 1 p hp
  exact ⟨F⟩

/-- The path of initial segments `s ↦ [t ↦ p(s t)]`. -/
def lift (p : paths G) : Path (1 : PathCover G) p := by
  let F : C(I × I, G) := ⟨fun z ↦ p.val (z.1 * z.2), by
    apply p.val.continuous.comp (f := fun z : I × I ↦ z.1 * z.2)
    exact ((continuous_subtype_val.comp continuous_fst).mul
      (continuous_subtype_val.comp continuous_snd)).subtype_mk _⟩
  have h (s : I) : F.curry s ∈ paths G := by
    change p.val (s * 0) = 1
    rw [mul_zero]
    exact p.property
  refine ⟨⟨fun s ↦ QuotientGroup.mk (⟨F.curry s, h s⟩ : paths G),
    QuotientGroup.continuous_mk.comp (F.curry.continuous.subtype_mk h)⟩, ?_, ?_⟩
  · rw [← QuotientGroup.mk_one (nullLoops G)]
    apply congrArg QuotientGroup.mk
    ext t
    change p.val (0 * t) = 1
    rw [zero_mul]
    exact p.property
  · apply congrArg QuotientGroup.mk
    ext t
    change p.val (1 * t) = p.val t
    rw [one_mul]

@[simp] theorem proj_lift (p : paths G) (s : I) : proj G (lift p s) = p.val s := by
  change p.val (s * 1) = _
  rw [mul_one]

instance (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] :
    PathConnectedSpace (PathCover G) where
  nonempty := ⟨1⟩
  joined x y := by
    obtain ⟨p, rfl⟩ := QuotientGroup.mk_surjective x
    obtain ⟨q, rfl⟩ := QuotientGroup.mk_surjective y
    exact ⟨(lift p).symm.trans (lift q)⟩

/-- A loop upstairs projects to the trivial class. Indeed the path of initial segments
of its projection is the original loop by uniqueness of lifts. -/
private theorem nullhomotopic (hf : IsCoveringMap (proj G)) (γ : C(I, PathCover G))
    (h₀ : γ 0 = 1) (h₁ : γ 1 = 1) : γ.HomotopicRel 1 {0, 1} := by
  let f : C(PathCover G, G) := ⟨proj G, hf.continuous⟩
  let p : paths G := ⟨f.comp γ, (congrArg (proj G) h₀).trans (map_one _)⟩
  have he : ⇑(lift p) = γ := hf.eq_of_comp_eq (lift p).continuous γ.continuous
    (funext fun s ↦ proj_lift p s) 0 ((lift p).source.trans h₀.symm)
  have hp : (p : PathCover G) = 1 := (lift p).target.symm.trans ((congrFun he 1).trans h₁)
  have hnull : (f.comp γ).HomotopicRel 1 {0, 1} := (mk_eq_mk_iff G p 1).mp hp
  apply (hf.homotopicRel_iff_comp (S := {0, 1}) (f₁ := 1) ⟨0, .inl rfl, h₀⟩).mpr
  have hconst : f.comp (1 : C(I, PathCover G)) = 1 := ContinuousMap.ext fun _ ↦ map_one (proj G)
  change (f.comp γ).HomotopicRel (f.comp 1) _
  rw [hconst]
  exact hnull

/-- The covering group by paths is simply connected. -/
theorem simplyConnectedSpace (hf : IsCoveringMap (proj G)) :
    SimplyConnectedSpace (PathCover G) := by
  refine simply_connected_iff_loops_nullhomotopic.mpr ⟨inferInstance, fun x γ ↦ ?_⟩
  let c := ContinuousMap.const I x
  have h := nullhomotopic hf (γ.toContinuousMap * c⁻¹)
    (by simp [c]) (by simp [c])
  have h' : γ.toContinuousMap.HomotopicRel c {0, 1} := by
    simpa only [inv_mul_cancel_right, one_mul] using h.mul (.refl c)
  exact h'

end PathCover
