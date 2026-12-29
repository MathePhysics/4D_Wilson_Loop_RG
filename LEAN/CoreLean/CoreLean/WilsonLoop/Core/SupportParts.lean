module

public import CoreLean.WilsonLoop.Core.LinkRestriction
public import CoreLean.WilsonLoop.Core.LocalisedSequence
public import CoreLean.WilsonLoop.Core.MinimiserSetting
public import CoreLean.WilsonLoop.Core.SiteGraph

/-!
# A support with several parts

Core (`BALABAN_CORE.tex`), `lem:support-parts`: the local minimisers of a step are formed on a set which has a part in every component of the region of large fields, and the parts do not see each other.
Let `W = A ∪ B` be a support of a sequence of domains, `A` and `B` at a positive distance.

* `exists_notMem_dinf_le_of_union`: the remark of the Core's proof. For `S ⊆ A ∪ B` the distance from a point of `A` to the complement of `S ∩ A` is its distance to the complement of `S`.
* `DomainSeq.partSeq`, `DomainSeq.Support.part`: (i) the sequence `{Ω_j ∩ A}` with the block size and the separation of the given one, and the support `A` of it.
* `DomainSeq.MinimiserHyp.restrict_eq_axialMinimiser_partSeq`, `MinimiserConstants.IsMinimalOrbit.restrict_eq_axialMinimiser_partSeq`: (ii) the minimiser in the axial gauge on `W` is on `A` the minimiser of `{Ω_j ∩ A}` for the same data.
* `minimalDomain_union_inter`, `DomainSeq.partSeq_localisedSeq`: (iii) `Ω_j(A ∪ B) ∩ A = Ω_j(A)` for `j ≥ 1`; so the part in `A` of the sequence localised to `A ∪ B` is the sequence localised to `A`.

The Core asks for a distance greater than `2a_{j₀}`, where the domains above `j₀` are empty, and in (iii) for unions of cubes of the scale `j₀`. A positive distance, `DistGE 1 A B`, suffices, and in (iii) the sets are arbitrary.
The Core's proof of (ii) joins the minimisers on `A` and on `B`. Here the restriction to `A` of the minimiser on `W` is critical for the smaller sequence (`prop:comparison`(i)), hence minimal, and it is in the axial gauge.
The domain of the index `0` is the torus for every sequence, so that (iii) begins with `j = 1`.
-/

@[expose] public section

open Finset

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks

section Remark

variable {n : ℕ} [NeZero n] {A B X : Finset (Site n)}

/-- **The remark of the proof of `lem:support-parts`**: the path from a point `x` of `A` to a point outside `X ∩ A`, `X ⊆ A ∪ B`, meets the complement of `X`, no farther from `x`. -/
theorem exists_notMem_dinf_le_of_union (hAB : DistGE 1 A B) (hX : X ⊆ A ∪ B) {x z : Site n} (hx : x ∈ A) (hz : z ∉ X ∩ A) : ∃ z' ∉ X, dinf z' x ≤ dinf z x := by
  by_cases hzX : z ∈ X
  · obtain ⟨u, v, hu, hv, huv, -, hvx⟩ := exists_boundary_pair_dinf_le A hx fun hzA ↦ hz (mem_inter.2 ⟨hzX, hzA⟩)
    refine ⟨v, fun hvX ↦ ?_, hvx⟩
    have h1 := hAB u hu v ((mem_union.1 (hX hvX)).resolve_left hv)
    omega
  · exact ⟨z, hzX, le_rfl⟩

/-- **The distance from the complement** of `X ∩ A` at the points of `A`. -/
theorem DistGE.compl_inter_of_union (hAB : DistGE 1 A B) (hX : X ⊆ A ∪ B) {d : ℕ} {Y : Finset (Site n)} (h : DistGE d Xᶜ Y) (hY : Y ⊆ A) : DistGE d (X ∩ A)ᶜ Y := fun x hx y hy ↦ by
  obtain ⟨x', hx', hle⟩ := exists_notMem_dinf_le_of_union hAB hX (hY hy) (mem_compl.1 hx)
  exact (h x' (mem_compl.2 hx') y hy).trans (Nat.sub_le_sub_right hle 1)

/-- **A cube in `A ∪ B` lies in one of the two sets.** -/
theorem CubeGrid.sites_subset_of_union (g : CubeGrid n) (hAB : DistGE 1 A B) {c : g.Idx} (hc : g.sites c ⊆ A ∪ B) {x : Site n} (hx : x ∈ g.sites c) (hxA : x ∈ A) : g.sites c ⊆ A := by
  intro y hy
  by_contra hyA
  obtain ⟨u, -, v, hv, huA, hvA, huv⟩ := (g.isDinfPreconnected_sites c).exists_boundary_pair A hx hy hxA hyA
  have h1 := hAB u huA v ((mem_union.1 (hc hv)).resolve_left hvA)
  omega

/-- **The part in `A` of a union of cubes** in `A ∪ B` is a union of cubes. -/
theorem CubeGrid.IsUnion.inter_of_union {g : CubeGrid n} (h : g.IsUnion X) (hAB : DistGE 1 A B) (hX : X ⊆ A ∪ B) : g.IsUnion (X ∩ A) := fun x hx ↦
  subset_inter (h x (mem_inter.1 hx).1) (g.sites_subset_of_union hAB ((h x (mem_inter.1 hx).1).trans hX) (CubeGrid.mem_sites.2 rfl) (mem_inter.1 hx).2)

/-- **The deep cubes of a part**: the cubes in `X ∩ A` at the distance `d` from the complement of this set are the cubes in `A` among those of `X`. -/
theorem CubeGrid.deep_inter_of_union (g : CubeGrid n) (hAB : DistGE 1 A B) (hX : X ⊆ A ∪ B) (d : ℕ) : g.deep X d ∩ A = g.deep (X ∩ A) d := by
  ext x
  rw [mem_inter, CubeGrid.deep, CubeGrid.deep, CubeGrid.mem_unionSites, CubeGrid.mem_unionSites, CubeGrid.mem_deepCubes, CubeGrid.mem_deepCubes]
  constructor
  · rintro ⟨⟨h1, h2⟩, hxA⟩
    have h3 := g.sites_subset_of_union hAB (h1.trans hX) (CubeGrid.mem_sites.2 rfl) hxA
    exact ⟨subset_inter h1 h3, hAB.compl_inter_of_union hX h2 h3⟩
  · rintro ⟨h1, h2⟩
    exact ⟨⟨h1.trans inter_subset_left, h2.mono le_rfl (compl_subset_compl.2 inter_subset_left) subset_rfl⟩, (mem_inter.1 (h1 (CubeGrid.mem_sites.2 rfl))).2⟩

end Remark

variable {S : Scales} {A B : Finset (Site S.size)}

/-- **The domains of the minimal sequence of a set with two parts** (Core, `lem:support-parts`(iii)): `Ω_j(A ∪ B) ∩ A = Ω_j(A)` for `j ≥ 1`. -/
theorem minimalDomain_union_inter (hAB : DistGE 1 A B) (eMc M₁ : ℕ) : ∀ {j : ℕ}, 1 ≤ j → minimalDomain S eMc M₁ (A ∪ B) j ∩ A = minimalDomain S eMc M₁ A j
  | 1, _ => by
    simp only [minimalDomain]
    split_ifs
    · rw [CubeGrid.deep_inter_of_union _ hAB subset_rfl, union_inter_cancel_left]
    · exact empty_inter _
  | m + 2, _ => by
    have ih := minimalDomain_union_inter hAB eMc M₁ (j := m + 1) (Nat.succ_pos m)
    have hsub : ∀ i, minimalDomain S eMc M₁ (A ∪ B) (i + 1) ⊆ A ∪ B := fun i ↦ by
      induction i with
      | zero =>
        simp only [minimalDomain]
        split_ifs
        · exact CubeGrid.deep_subset _ _
        · exact empty_subset _
      | succ i hi => exact (minimalDomain_succ_subset (i + 1)).trans hi
    rw [minimalDomain, minimalDomain]
    split_ifs
    · rw [CubeGrid.deep_inter_of_union _ hAB (hsub m), ih]
    · exact empty_inter _

namespace DomainSeq

variable {e : ℕ} {he : e ≤ S.mT} {R : ℕ}

/-- **The part in `A` of a sequence of domains** with `Ω₁ ⊆ A ∪ B` (Core, `lem:support-parts`(i)): `𝕋 ⊃ Ω₁ ∩ A ⊃ Ω₂ ∩ A ⊃ ⋯`, with the block size and the separation of the given sequence. -/
def partSeq (D : DomainSeq S e he R) (hAB : DistGE 1 A B) (hΩ : D.Ω 1 ⊆ A ∪ B) : DomainSeq S e he R where
  Ω j := if j = 0 then univ else D.Ω j ∩ A
  Ω_zero := ite_eq_left rfl
  Ω_succ_subset j := by
    rw [ite_eq_right j.succ_ne_zero]
    split_ifs
    · exact subset_univ _
    · exact inter_subset_inter_right (D.Ω_succ_subset j)
  Ω_eq_empty j hj := by rw [ite_eq_right (by omega), D.Ω_eq_empty j hj, empty_inter]
  isUnion j hj := by
    split_ifs with h0
    · exact CubeGrid.isUnion_univ
    · exact (D.isUnion j hj).inter_of_union hAB ((D.Ω_anti (Nat.one_le_iff_ne_zero.2 h0)).trans hΩ)
  sep j h1 hj := by
    rw [ite_eq_right (by omega), ite_eq_right j.succ_ne_zero]
    exact hAB.compl_inter_of_union ((D.Ω_anti h1).trans hΩ) ((D.sep j h1 hj).mono le_rfl subset_rfl inter_subset_left) inter_subset_right

variable {D : DomainSeq S e he R} {hAB : DistGE 1 A B} {hΩ : D.Ω 1 ⊆ A ∪ B}

theorem partSeq_Ω {j : ℕ} (hj : 1 ≤ j) : (D.partSeq hAB hΩ).Ω j = D.Ω j ∩ A := ite_eq_right (by omega)

theorem partSeq_Ω_subset (j : ℕ) : (D.partSeq hAB hΩ).Ω j ⊆ D.Ω j := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · rw [D.Ω_zero]; exact subset_univ _
  · rw [partSeq_Ω hj]; exact inter_subset_left

/-- On `A` the domains of the part are those of the sequence. -/
theorem mem_partSeq_Ω_iff (j : ℕ) {x : Site S.size} (hx : x ∈ A) : x ∈ (D.partSeq hAB hΩ).Ω j ↔ x ∈ D.Ω j := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · rw [D.Ω_zero, DomainSeq.Ω_zero]
  · rw [partSeq_Ω hj, mem_inter, and_iff_left hx]

/-- **The set `A` is a support of the part in `A`** (Core, `lem:support-parts`(i)). -/
def Support.part {eM₁ : ℕ} {heM₁ : eM₁ ≤ S.mT + S.k} {R₂ : ℕ} (W : D.Support eM₁ heM₁ R₂) (hAB : DistGE 1 A B) (hW : W.sites = A ∪ B) (hΩ : D.Ω 1 ⊆ A ∪ B) :
    (D.partSeq hAB hΩ).Support eM₁ heM₁ R₂ where
  sites := A
  isUnion := by
    have h1 := W.isUnion.inter_of_union hAB hW.subset
    rwa [hW, union_inter_cancel_left] at h1
  mem_of_dinf_le x y hy hxy := by
    rw [partSeq_Ω le_rfl, mem_inter] at hy
    by_contra hx
    obtain ⟨z, hz, hzy⟩ := exists_notMem_dinf_le_of_union hAB hW.subset hy.2 fun h ↦ hx (mem_inter.1 h).2
    exact hz (W.mem_of_dinf_le z y hy.1 (hzy.trans hxy))

/-- **The part in `A` of the sequence localised to `A ∪ B` is the sequence localised to `A`** (Core, `lem:support-parts`(iii)). -/
theorem partSeq_localisedSeq {eMc M₁ : ℕ} {heMc : eMc ≤ S.mT} {heMc_le : eMc ≤ e} {hR : 27 ≤ R} {p : ℕ} {hp : p ≤ S.k} (hAB : DistGE 1 A B) :
    (D.localisedSeq eMc M₁ (A ∪ B) heMc heMc_le hR p hp).partSeq hAB localisedSeq_Ω_one_subset = D.localisedSeq eMc M₁ A heMc heMc_le hR p hp := by
  refine DomainSeq.ext (funext fun j ↦ ?_)
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · rw [DomainSeq.Ω_zero, DomainSeq.Ω_zero]
  · rw [partSeq_Ω hj]
    rcases le_or_gt j p with h | h
    · rw [localisedSeq_Ω_of_le h, localisedSeq_Ω_of_le h, inter_assoc, minimalDomain_union_inter hAB _ _ hj]
    · rw [localisedSeq_Ω_of_lt h, localisedSeq_Ω_of_lt h, empty_inter]

section Minimiser

open SupportField

variable {N : ℕ} {G : GaugeGroup N} [CompactSpace G.carrier] [NeZero N] [NeZero R] {r : ℝ} {hr : G.IsLogRadius r} {hG : G.LieInput} {𝔱 : TransportRule G S}
  {V : Data G S} {U : GField G S.size} {W : Finset (Site S.size)} {a₀v a₁v B₃ : ℝ}

/-- **The minimiser on a support with several parts** (Core, `lem:support-parts`(ii)), for the hypotheses of `thm:minimiser` on both supports: a gauge field which is on `W = A ∪ B` the minimiser in the axial gauge for regular data `V`
is on `A` the minimiser in the axial gauge of the part in `A`, for the same data. -/
theorem MinimiserHyp.restrict_eq_axialMinimiser_partSeq (H : D.MinimiserHyp hr W hG a₀v a₁v B₃) (H' : (D.partSeq hAB hΩ).MinimiserHyp hr A hG a₀v a₁v B₃) (hW : W = A ∪ B)
    (hV : IsRegularData hr D W V a₁v) (hU : restrict W U = axialMinimiser hr D W hG 𝔱 a₀v a₁v V) :
    IsRegularData hr (D.partSeq hAB hΩ) A V a₁v ∧ restrict A U = axialMinimiser hr (D.partSeq hAB hΩ) A hG 𝔱 a₀v a₁v V := by
  have hAW : A ⊆ W := hW ▸ subset_union_left
  have hV' : IsRegularData hr (D.partSeq hAB hΩ) A V a₁v := hV.of_forall_mem_Ω_iff (fun j x hx ↦ mem_partSeq_Ω_iff j hx) hAW
  have hmin := H.isMinimal_axialMinimiser 𝔱 hV
  have hdata := H'.containsLayerBlocks.restrict_extend_mem_fieldsWithData_of_forall_mem_Ω_iff hr hAW (fun j x hx ↦ mem_partSeq_Ω_iff j hx) hmin.1.2
  have h1 := H.minimalOrbit.isMinimal_restrict_extend_of_Ω_subset H'.minimalOrbit.criticalOrbit partSeq_Ω_subset H.two_mul_L_le H'.two_mul_L_le H.hasCollar H'.hasCollar hAW H'.containsLayerBlocks
    H.a₁v_nonneg le_rfl hV hV' hmin hdata
  refine ⟨hV', H.restrict_eq_axialMinimiser_of_restrict_eq H'.toMinimiserUniquenessHyp partSeq_Ω_subset hV hU hV' ?_⟩
  rwa [restrict_congr_of_subset hAW (V' := (restrict W U).extend V.background) (restrict_extend _ _).symm, hU]

/-- **The minimiser on a support with several parts** (Core, `lem:support-parts`(ii)), at the numbers `K` of `thm:minimiser` and `thm:support`: if the support `W` is the union of `A` and `B`, at a positive distance, the minimiser in the axial
gauge on `W` for regular data `V` is on `A` the minimiser in the axial gauge of the sequence `{Ω_j ∩ A}`, on the support `A`, for the restriction of `V`, which is regular. -/
theorem _root_.CoreLean.WilsonLoop.MinimiserConstants.IsMinimalOrbit.restrict_eq_axialMinimiser_partSeq {L : ℕ} {K : MinimiserConstants G r L} (hK : K.IsMinimalOrbit hr hG) (hD : K.Fits D)
    {heM₁ : K.eM₁ ≤ S.mT + S.k} (W : D.Support K.eM₁ heM₁ K.R₂) (hAB : DistGE 1 A B) (hW : W.sites = A ∪ B) (hΩ : D.Ω 1 ⊆ A ∪ B) (hV : IsRegularData hr D W.sites V K.a₁v)
    (hU : restrict W.sites U = axialMinimiser hr D W.sites hG 𝔱 K.a₀v K.a₁v V) :
    IsRegularData hr (D.partSeq hAB hΩ) A V K.a₁v ∧ restrict A U = axialMinimiser hr (D.partSeq hAB hΩ) A hG 𝔱 K.a₀v K.a₁v V :=
  (hK.minimiserHyp hD W).restrict_eq_axialMinimiser_partSeq (hK.minimiserHyp (D := D.partSeq hAB hΩ) { hD with } (W.part hAB hW hΩ)) hW hV hU

/-- **The minimiser of a localised sequence on one part** (Core, `lem:support-parts`(ii) and (iii), as in the proof of `prop:preparatory-tests`(v)): the minimiser in the axial gauge of the sequence localised to `A ∪ B` is on `A` that of the
sequence localised to `A`, for the same data. -/
theorem _root_.CoreLean.WilsonLoop.MinimiserConstants.IsMinimalOrbit.restrict_eq_axialMinimiser_localisedSeq {L : ℕ} {K : MinimiserConstants G r L} (hK : K.IsMinimalOrbit hr hG) {eMc M₁ : ℕ} {heMc : eMc ≤ S.mT}
    {heMc_le : eMc ≤ e} {hR : 27 ≤ R} {p : ℕ} {hp : p ≤ S.k} (hD : K.Fits (D.localisedSeq eMc M₁ (A ∪ B) heMc heMc_le hR p hp)) {heM₁ : K.eM₁ ≤ S.mT + S.k}
    (W : (D.localisedSeq eMc M₁ (A ∪ B) heMc heMc_le hR p hp).Support K.eM₁ heM₁ K.R₂) (hAB : DistGE 1 A B) (hW : W.sites = A ∪ B)
    (hV : IsRegularData hr (D.localisedSeq eMc M₁ (A ∪ B) heMc heMc_le hR p hp) W.sites V K.a₁v)
    (hU : restrict W.sites U = axialMinimiser hr (D.localisedSeq eMc M₁ (A ∪ B) heMc heMc_le hR p hp) W.sites hG 𝔱 K.a₀v K.a₁v V) :
    IsRegularData hr (D.localisedSeq eMc M₁ A heMc heMc_le hR p hp) A V K.a₁v ∧ restrict A U = axialMinimiser hr (D.localisedSeq eMc M₁ A heMc heMc_le hR p hp) A hG 𝔱 K.a₀v K.a₁v V := by
  rw [← partSeq_localisedSeq hAB]
  exact hK.restrict_eq_axialMinimiser_partSeq hD W hAB hW localisedSeq_Ω_one_subset hV hU

end Minimiser

end DomainSeq

end CoreLean.WilsonLoop

end
