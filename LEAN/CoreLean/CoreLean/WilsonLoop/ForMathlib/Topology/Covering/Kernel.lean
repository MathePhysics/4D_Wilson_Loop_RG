module

public import CoreLean.WilsonLoop.ForMathlib.Topology.Covering.Group
public import Mathlib.GroupTheory.FiniteAbelian.Basic
public import Mathlib.Topology.Algebra.Group.Pointwise
public import Mathlib.Topology.PartitionOfUnity
public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Real characters of the kernel of a covering homomorphism

## Main statements

* `IsLocalHomeomorph.exists_isCompact_subset_image_interior` covers a compact set by the image
  of the interior of a compact set.
* `Subgroup.fg_of_isCompact_mul` gives finite generation of a closed discrete subgroup whose
  translates of the interior of a compact set cover a connected group.
* `IsCoveringMap.fg_ker` gives finite generation for a connected cover of a compact group.
* `IsCoveringMap.exists_extension_real` extends real characters of a central kernel.
* `CommGroup.finite_of_forall_hom_real_eq_one` proves finiteness of a finitely generated
  abelian group with no nontrivial real character.
* `IsCoveringMap.finite_ker_of_forall_hom_real_eq_one` deduces finiteness of the kernel
  from the absence of nontrivial continuous real characters upstairs.

## Implementation notes

Weyl's theorem on the fundamental group needs finite generation and extension of characters
before compactness upstairs is known. To obtain generators, intersect the kernel with the
difference set of a compact lift of the base. To extend a character, glue local equivariant
functions using a partition of unity, then average their increments over the base.

## References

* A. W. Knapp, *Lie Groups Beyond an Introduction*, Ch. IV, for Weyl's finiteness theorem.
-/

@[expose] public section

open Set Topology Filter MeasureTheory
open scoped Pointwise

variable {E G : Type*} [TopologicalSpace E] [TopologicalSpace G]

/-- A compact set in the image of a local homeomorphism has a compact lift whose interior
still maps onto the given set. -/
theorem IsLocalHomeomorph.exists_isCompact_subset_image_interior [LocallyCompactSpace G]
    {p : E → G} (hp : IsLocalHomeomorph p) {s : Set G} (hs : IsCompact s)
    (hr : s ⊆ range p) : ∃ K : Set E, IsCompact K ∧ s ⊆ p '' interior K := by
  have h : ∀ x : E, ∃ K : Set E, IsCompact K ∧ x ∈ interior K := by
    intro x
    obtain ⟨e, hx, -⟩ := hp x
    obtain ⟨L, hL, hmem, hsub⟩ := exists_compact_subset e.open_target (e.map_source hx)
    refine ⟨e.symm '' L, hL.image_of_continuousOn (e.continuousOn_symm.mono hsub), ?_⟩
    rw [mem_interior_iff_mem_nhds, ← e.symm_map_nhds_eq hx]
    exact image_mem_map (mem_interior_iff_mem_nhds.mp hmem)
  choose K hK hx using h
  obtain ⟨t, ht⟩ := hs.elim_finite_subcover (fun x ↦ p '' interior (K x))
    (fun _ ↦ hp.isOpenMap _ isOpen_interior) fun y hy ↦ by
      obtain ⟨x, rfl⟩ := hr hy
      exact mem_iUnion.mpr ⟨x, mem_image_of_mem _ (hx x)⟩
  refine ⟨⋃ x ∈ t, K x, t.isCompact_biUnion fun x _ ↦ hK x, ht.trans ?_⟩
  exact iUnion₂_subset fun x hxt ↦ image_mono (interior_mono (subset_biUnion_of_mem hxt))

variable [Group E] [IsTopologicalGroup E]

/-- A closed discrete subgroup whose translates of a compact neighbourhood cover a
connected group is finitely generated. No normality is needed. -/
theorem Subgroup.fg_of_isCompact_mul [PreconnectedSpace E] (H : Subgroup E)
    (hc : IsClosed (H : Set E)) (hd : IsDiscrete (H : Set E)) {K : Set E}
    (hK : IsCompact K) (h : interior K * (H : Set E) = univ) : H.FG := by
  let S := (K⁻¹ * K) ∩ (H : Set E)
  let D := Subgroup.closure S
  have hD : D ≤ H := (Subgroup.closure_le H).mpr inter_subset_right
  refine H.fg_iff.mpr ⟨S, le_antisymm hD ?_, ((hK.inv.mul hK).inter_right hc).finite
    (hd.mono inter_subset_right)⟩
  intro g hg
  by_contra hne
  obtain ⟨x, hx, -, -, -⟩ := show (1 : E) ∈ interior K * (H : Set E) by rw [h]; trivial
  have hcover : univ ⊆ interior K * (D : Set E) ∪ interior K * ((H : Set E) \ D) := by
    rw [← Set.mul_union, union_sdiff_cancel (show (D : Set E) ⊆ H from hD), h]
  obtain ⟨_, -, ⟨a, ha, d, hd', rfl⟩, b, hb, k, hk, he⟩ :=
    isPreconnected_univ _ _ isOpen_interior.mul_right isOpen_interior.mul_right hcover
      ⟨x * 1, trivial, x, hx, 1, D.one_mem, rfl⟩
      ⟨x * g, trivial, x, hx, g, ⟨hg, hne⟩, rfl⟩
  change b * k = a * d at he
  have hkd : k * d⁻¹ ∈ D := by
    refine Subgroup.subset_closure ⟨?_, H.mul_mem hk.1 (H.inv_mem (hD hd'))⟩
    exact ⟨b⁻¹, by simpa using interior_subset hb, a, interior_subset ha, by
      rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, he, mul_inv_cancel_right]⟩
  exact hk.2 (by simpa using D.mul_mem hkd hd')

variable [Group G] {p : E →* G}

/-- The kernel of a connected covering group of a compact Hausdorff group is finitely
generated. -/
theorem IsCoveringMap.fg_ker [PreconnectedSpace E] [CompactSpace G] [T2Space G]
    (hp : IsCoveringMap p) (hs : Function.Surjective p) : Group.FG p.ker := by
  obtain ⟨K, hK, hk⟩ := hp.isLocalHomeomorph.exists_isCompact_subset_image_interior
    isCompact_univ hs.range_eq.ge
  have hc : IsClosed (p.ker : Set E) := isClosed_singleton.preimage hp.continuous
  refine (Group.fg_iff_subgroup_fg _).mpr (p.ker.fg_of_isCompact_mul hc hp.isDiscrete_ker hK
    (eq_univ_of_forall fun x ↦ ?_))
  obtain ⟨y, hy, he⟩ := hk (mem_univ (p x))
  exact ⟨y, hy, y⁻¹ * x, by simp [he], mul_inv_cancel_left _ _⟩

open Multiplicative

/-- On a compact base, a character of the kernel gives an equivariant real function on
the total space. Glue the local functions from covering charts. -/
theorem IsCoveringMap.exists_continuous_mul_ker [CompactSpace G] [T2Space G]
    (hp : IsCoveringMap p) (hs : Function.Surjective p) (φ : p.ker →* Multiplicative ℝ) :
    ∃ f : E → ℝ, Continuous f ∧ ∀ (x : E) (k : p.ker), f (x * k) = f x + (φ k).toAdd := by
  classical
  have := hp.discreteTopology_ker
  choose e he heq using hp.isLocalHomeomorph
  have hc : univ ⊆ ⋃ x, (e x).target := by
    intro y _
    obtain ⟨x, rfl⟩ := hs y
    exact mem_iUnion.mpr ⟨x, heq x ▸ (e x).map_source (he x)⟩
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover _ (fun x ↦ (e x).open_target) hc
  obtain ⟨ρ, hρ⟩ := PartitionOfUnity.exists_isSubordinate isClosed_univ
    (fun i : t ↦ (e i).target) (fun i ↦ (e i).open_target) (by
      rw [iUnion_subtype]
      exact ht)
  choose r hr using hs
  let s (i : t) (y : G) := if y ∈ (e i).target then (e i).symm y else r y
  have hps (i : t) (y : G) : p (s i y) = y := by
    unfold s
    split
    · rw [heq i]
      exact (e i).right_inv ‹_›
    · exact hr _
  let d (i : t) (x : E) : p.ker := ⟨(s i (p x))⁻¹ * x, by simp [hps]⟩
  refine ⟨fun x ↦ ∑ i : t, ρ i (p x) * (φ (d i x)).toAdd, ?_, ?_⟩
  · apply continuous_finsetSum
    intro i _
    refine continuous_of_tsupport fun x hx ↦ ?_
    have hy := hρ i (tsupport_comp_subset_preimage (ρ i) hp.continuous
      (tsupport_mul_subset_left hx))
    have hsi : ContinuousAt (s i) (p x) :=
      ((e i).symm.continuousAt hy).congr_of_eventuallyEq
        (by filter_upwards [(e i).open_target.mem_nhds hy] with y hy' using ite_eq_left hy')
    have hd : ContinuousAt (d i) x := by
      apply Topology.IsInducing.subtypeVal.continuousAt_iff.mpr
      exact (hsi.comp hp.continuous.continuousAt).inv.mul continuousAt_id
    exact ((ρ i).continuous.comp hp.continuous).continuousAt.mul
      (continuous_of_discreteTopology (f := toAdd ∘ φ) |>.continuousAt |>.comp hd)
  · intro x k
    have hd (i : t) : d i (x * k) = d i x * k := by
      apply Subtype.ext
      simp [d, mul_assoc, MonoidHom.mem_ker.mp k.property]
    have hone : ∑ i : t, ρ i (p x) = 1 := by
      simpa only [finsum_eq_sum_of_fintype] using ρ.sum_eq_one (mem_univ (p x))
    simp only [hd, map_mul, MonoidHom.mem_ker.mp k.property, mul_one, toAdd_mul,
      mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hone, one_mul]

/-- Real characters of the central kernel of a covering homomorphism onto a compact group
extend continuously. Average the increment of an equivariant function over the base. The
increment descends even though the function need not. -/
theorem IsCoveringMap.exists_extension_real [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    (hp : IsCoveringMap p) (hs : Function.Surjective p) (hc : p.ker ≤ Subgroup.center E)
    (φ : p.ker →* Multiplicative ℝ) :
    ∃ F : E →* Multiplicative ℝ, Continuous F ∧ ∀ k : p.ker, F k = φ k := by
  obtain ⟨f, hf, he⟩ := hp.exists_continuous_mul_ker hs φ
  obtain ⟨s, hs'⟩ := hs.hasRightInverse
  let c (x : E) (g : G) := f (x * s g) - f (s g)
  have hcp (x z : E) : c x (p z) = f (x * z) - f z := by
    let k : p.ker := ⟨z⁻¹ * s (p z), by simp [hs' (p z)]⟩
    have hk : s (p z) = z * k := (mul_inv_cancel_left _ _).symm
    unfold c
    rw [hk, ← mul_assoc, he, he, add_sub_add_right_eq_sub]
  have hcont : Continuous (Function.uncurry c) := by
    have hq := ((IsOpenMap.id (X := E)).prodMap hp.isOpenMap).isQuotientMap
      (continuous_id.prodMap hp.continuous) (Function.surjective_id.prodMap hs)
    rw [hq.continuous_iff]
    simp only [Function.comp_def, Prod.map, Function.uncurry_apply_pair, id_eq, hcp]
    fun_prop
  have hmul (x y : E) (g : G) : c (x * y) g = c x (p y * g) + c y g := by
    obtain ⟨z, rfl⟩ := hs g
    rw [← map_mul, hcp, hcp, hcp, mul_assoc, sub_add_sub_cancel]
  borelize G
  let μ := Measure.haarMeasure (⊤ : TopologicalSpace.PositiveCompacts G)
  have : IsProbabilityMeasure μ := ⟨Measure.haarMeasure_self⟩
  let F (x : E) := ∫ g, c x g ∂μ
  have hadd (x y : E) : F (x * y) = F x + F y := by
    have hci (x : E) : Continuous (c x) := hcont.comp (continuous_const.prodMk continuous_id)
    unfold F
    simp_rw [hmul]
    rw [integral_add, integral_mul_left_eq_self]
    · exact ((hci x).comp (continuous_const.mul continuous_id)).integrable_of_hasCompactSupport
        (.of_compactSpace _)
    · exact (hci y).integrable_of_hasCompactSupport (.of_compactSpace _)
  refine ⟨MonoidHom.mk' (fun x ↦ ofAdd (F x)) (fun x y ↦ congrArg ofAdd (hadd x y)), ?_, ?_⟩
  · change Continuous F
    exact continuousOn_univ.mp (continuousOn_integral_of_compact_support
      isCompact_univ hcont.continuousOn (fun _ x _ hx ↦ (hx (mem_univ x)).elim))
  · intro k
    have hk (g : G) : c k g = (φ k).toAdd := by
      unfold c
      rw [← Subgroup.mem_center_iff.mp (hc k.2), he, add_sub_cancel_left]
    change ofAdd (∫ g, c k g ∂μ) = φ k
    simp [hk]

/-- A finitely generated abelian group admitting no nonzero real character is finite.
This is the structure theorem step in Weyl finiteness. -/
theorem CommGroup.finite_of_forall_hom_real_eq_one {A : Type*} [CommGroup A] [Group.FG A]
    (h : ∀ φ : A →* Multiplicative ℝ, φ = 1) : Finite A := by
  obtain ⟨ι, j, _, _, p, hp, e, ⟨u⟩⟩ := CommGroup.equiv_free_prod_prod_multiplicative_zmod A
  have : IsEmpty j := by
    refine ⟨fun i ↦ ?_⟩
    let φ : A →* Multiplicative ℝ :=
      MonoidHom.mk' (fun a ↦ ofAdd ((u a).1 i).toAdd.cast) (by
        intro a b
        simp)
    obtain ⟨a, ha⟩ := u.surjective (fun _ ↦ ofAdd 1, 1)
    have := DFunLike.congr_fun (h φ) a
    change ofAdd (((u a).1 i).toAdd : ℝ) = 1 at this
    simp [ha] at this
  have (i : ι) : NeZero (p i ^ e i) := ⟨pow_ne_zero _ (hp i).ne_zero⟩
  exact Finite.of_equiv _ u.symm.toEquiv

open scoped IsMulCommutative in
/-- A connected cover of a compact group with no nontrivial continuous real character
upstairs has finite kernel. -/
theorem IsCoveringMap.finite_ker_of_forall_hom_real_eq_one [IsTopologicalGroup G]
    [PreconnectedSpace E] [CompactSpace G] [T2Space G] (hp : IsCoveringMap p)
    (hs : Function.Surjective p) (h : ∀ F : E →* Multiplicative ℝ, Continuous F → F = 1) :
    Finite p.ker := by
  have : IsMulCommutative p.ker :=
    IsMulCommutative.of_setLike_mul_comm fun a _ _ hb ↦
      Subgroup.mem_center_iff.mp (hp.ker_le_center hb) a
  have := hp.fg_ker hs
  apply CommGroup.finite_of_forall_hom_real_eq_one
  intro φ
  obtain ⟨F, hF, he⟩ := hp.exists_extension_real hs hp.ker_le_center φ
  ext k
  rw [← he, h F hF]
  rfl
