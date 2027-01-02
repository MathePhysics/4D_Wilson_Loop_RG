module

public import CoreLean.WilsonLoop.Core.BaseNeighbourhoodSites
public import CoreLean.WilsonLoop.Core.CellCentreDistance
public import CoreLean.WilsonLoop.Core.ChainSupports
public import CoreLean.WilsonLoop.Core.ComponentSupport
public import CoreLean.WilsonLoop.Core.DensityMargin
public import CoreLean.WilsonLoop.Core.EnlargeSitesDistance
public import CoreLean.WilsonLoop.Core.StepSupportSets

/-!
# The Dirichlet Domains of the Label and of the Outer Part of the Cut Sequence

A pair of the chain is given on the support `W` of the label, and the value of a term depends on its
pair there only.  The operators with parameters are therefore formed with a Dirichlet domain around
which the walks stay in `W`: the set `D`, which is `Ω₁` with one layer of cubes of the side `M a₀`
(`Label.walkDomain`), for the sequence of the label, and `𝒴 ∩ D` for the outer part of the cut
sequence (Core, `def:chain-fields`, where the layer consists of cubes of the side `M_c a₀`).  The bonds
of the layer zero next to `∂𝒲₂` which carry the constraint field of `𝐇₂` lie in `𝒴 ∩ D`, since
`∂𝒲₂` lies in `Ω₁`; they do not lie in the collar of the first domain of the outer part.  Both sets
are wide and unions of cubes of the side of their sequence.  Across `∂𝒲₂` the walks leave `𝒴`.

## Main statements

* `Scales.exists_dinf_le_of_mem_toTorus`: a point of a set of sites near a site, by the distance of
  sites.
* `DomainSeq.isWide_toTorus`, `Scales.toTorus_cells`, `Label.isWalkSupport_toTorus_of`,
  `Label.isWalkSupport_toTorus`, `Label.isWalkSupport_toTorus_support`: the three
  properties for a set of sites which contains the neighbourhood of the first domain, is a union of
  cubes, and lies in the support of the label.
* `Label.walkDomain`: the set `D`, with `Ω₁ ⊆ D ⊆ W`.
* `Label.isWide_supportDomain`, `Label.supportDomain_cells`, `Label.isWalkSupport_supportDomain`: the
  domain `D` of the sequence of the label.
* `Label.AreSmallOld.isWide_outerDomain`, `Label.AreSmallOld.outerDomain_cells`,
  `Label.AreSmallOld.isWalkSupport_outerDomain`: the domain `𝒴 ∩ D` of the outer part.

## References

* Core `def:support`, `def:chain-sequences`(iii), `lem:chain-sequences`(ii), (iii),
  `def:chain-members`, `def:chain-fields`, `eq:layer-condition-walks`.
-/

@[expose] public section

open Finset

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SeqDom Blocks WalkFamilies

/-! ### A set of sites as a Dirichlet domain -/

/-- **A point of a set `A` of sites near a site `x`** (Core, `def:lattices`(iii)): if a point of the
union of the cells of `A` lies within `r a₀` of `x`, then a site of `A` lies within the
`ℓ^∞`-distance `r` of `x`. -/
theorem Scales.exists_dinf_le_of_mem_toTorus {S : Scales} {A : Finset (Site S.size)}
    {x : Site S.size} {v : Tor (ellT S.L S.mT)} (hv : v ∈ S.toTorus A) {r : ℕ}
    (h : dist (S.emb x) v ≤ r * sp S.L S.k 0) : ∃ y ∈ A, dinf x y ≤ r := by
  obtain ⟨y, hy, hvy⟩ := Scales.mem_toTorus.1 hv
  refine ⟨y, hy, ?_⟩
  have h1 := Scales.dist_emb_le_of_mem_Δ_zero hvy
  have h2 := dist_triangle_right (S.emb x) (S.emb y) v
  rw [Scales.dist_emb] at h2
  rw [Scales.sp_eq_spacing] at h
  rw [Scales.eta_eq_spacing_zero] at h1
  have h0 := S.spacing_pos 0
  have h3 : ((dinf x y : ℕ) : ℝ) < ((r + 1 : ℕ) : ℝ) := by
    refine lt_of_mul_lt_mul_right ?_ h0.le
    push_cast
    linarith only [h, h1, h2, h0]
  exact Nat.lt_succ_iff.1 (by exact_mod_cast h3)

/-- **A set of sites which contains the sites within `6 a₁` of the first domain is wide** (Core,
`def:support`). -/
theorem DomainSeq.isWide_toTorus {S : Scales} {e R : ℕ} {he : e ≤ S.mT} [NeZero R]
    (D : DomainSeq S e he R) {A : Finset (Site S.size)}
    (hA : ∀ x y, y ∈ D.Ω 1 → dinf x y ≤ 6 * S.L → x ∈ A) : D.toSeqDom.IsWide (S.toTorus A) := by
  refine Or.inr fun (z : Tor (ellT S.L S.mT)) ⟨(v : Tor (ellT S.L S.mT)), hv, h⟩ ↦ ?_
  replace hv : v ∈ S.toTorus (D.Ω 1) := hv
  replace h : dist z v ≤ 5 * sp S.L S.k 1 := h
  obtain ⟨y, hy, hzy⟩ := Δ_cover (k := S.k) (m := S.mT) S.L_pos 0 z
  obtain ⟨x, rfl⟩ : y ∈ Set.range S.emb := by rwa [S.range_emb]
  refine Scales.mem_toTorus.2 ⟨x, ?_, hzy⟩
  have h1 : dist z (S.emb x) ≤ sp S.L S.k 0 / 2 := Metric.mem_closedBall.1 hzy
  have h0 := Lattices.sp_pos (k := S.k) S.L_pos 0
  have hL1 : (1 : ℝ) ≤ S.L := by exact_mod_cast S.L_pos
  obtain ⟨w, hw, hxw⟩ := Scales.exists_dinf_le_of_mem_toTorus hv (x := x) (r := 6 * S.L) (by
    have h2 : dist (S.emb x) v ≤ dist z (S.emb x) + dist z v := dist_triangle_left _ _ _
    rw [sp_succ] at h
    have h3 : sp S.L S.k 0 ≤ S.L * sp S.L S.k 0 := le_mul_of_one_le_left h0.le hL1
    push_cast
    linarith only [h, h1, h2, h3, h0])
  exact hA x w hw hxw

/-- **A union of cubes of the side `L^e a₀` is a union of cells of this side** (Core,
`def:parameter-operators`(i)). -/
theorem Scales.toTorus_cells {S : Scales} {e : ℕ} (he : e ≤ S.mT + S.k)
    {A : Finset (Site S.size)} (hA : (S.grid e he).IsUnion A) :
    S.toTorus A = Set.univ ∨ ∃ K : Set (Tor (ellT S.L S.mT)),
      K ⊆ Lat (ellT S.L S.mT) (((S.L ^ e : ℕ) : ℝ) * sp S.L S.k 0) ∧
        S.toTorus A = ⋃ c ∈ K, cell (((S.L ^ e : ℕ) : ℝ) * sp S.L S.k 0) c := by
  have hs : ((S.L ^ e : ℕ) : ℝ) * sp S.L S.k 0 = sp S.L S.k e := by
    simp only [sp, pow_zero, one_mul, Nat.cast_pow]
  have hF (i : (S.grid e he).Idx) :
      i ∈ (S.grid e he).inner A ↔ S.emb ((S.grid e he).centre i) ∈ S.toTorus A := by
    rw [Scales.emb_mem_toTorus, hA.centre_mem_iff, CubeGrid.mem_inner]
  refine Or.inr ⟨{c | c ∈ Lat (ellT S.L S.mT) (sp S.L S.k e) ∧ c ∈ S.toTorus A},
    fun c hc ↦ hs ▸ hc.1, ?_⟩
  rw [hs]
  conv_lhs => rw [← hA.unionSites_inner]
  exact Scales.toTorus_unionSites_of_mem_iff he hF

namespace Label

variable {C : CubeSystem} {n : ℕ} {ℓ : Label C n}

/-- **The walks around a set `A` read their pair on `T`** (Core, `eq:layer-condition-walks`,
`eq:block-size`), if `T` contains the sites within `M' a₀` of `A` and of the first domain, for a
sequence whose block size `M'` is at least `(24 + 2R_W) L M_w`. -/
theorem isWalkSupport_toTorus_of {e : ℕ} {he : e ≤ C.mT} (D : DomainSeq C.toScales e he 27)
    {A T : Finset (Site C.size)} (hA : ∀ x y : Site C.size, y ∈ A → dinf x y ≤ C.L ^ e → x ∈ T)
    (hT : ∀ x y : Site C.size, y ∈ D.Ω 1 → dinf x y ≤ C.L ^ e → x ∈ T)
    (hn : n ≤ C.k) {mw RW : ℕ} (hM : (24 + 2 * RW) * C.L ^ mw * C.L ≤ C.L ^ e) :
    IsWalkSupport D.toSeqDom n mw RW (C.toTorus A) (D.toSeqDom.ef ⁻¹' C.toTorus T) := by
  have hsites (x : Site (SequenceAverages.N0 D.toSeqDom)) :
      x ∈ D.toSeqDom.ef ⁻¹' C.toTorus T ↔ x.cast D.size_eq_N0.symm ∈ T :=
    (iff_of_eq (congrArg (· ∈ C.toTorus T) (D.ef_eq_emb x))).trans Scales.emb_mem_toTorus
  have hr (j : ℕ) : 2 * ((RW : ℝ) + 12) * (((C.L ^ mw : ℕ) : ℝ) * sp C.L C.k j) =
      (((24 + 2 * RW) * C.L ^ mw : ℕ) : ℝ) * sp C.L C.k j := by
    push_cast
    ring
  refine ⟨fun x v hv h ↦ (hsites x).2 ?_, fun j hj hjn x v hv h ↦ (hsites x).2 ?_⟩
  · rw [D.ef_eq_emb] at h
    obtain ⟨y, hy, hxy⟩ := Scales.exists_dinf_le_of_mem_toTorus hv (h.trans (hr 0).le)
    exact hA _ y hy (hxy.trans ((Nat.le_mul_of_pos_right _ C.L_pos).trans hM))
  · rcases Nat.eq_or_lt_of_le hj with rfl | hj2
    · rw [D.ef_eq_emb] at h
      obtain ⟨y, hy, hxy⟩ := Scales.exists_dinf_le_of_mem_toTorus
        (r := (24 + 2 * RW) * C.L ^ mw * C.L) hv (h.trans ((hr 1).trans (by
          rw [sp_succ]
          push_cast
          ring)).le)
      exact hT _ y hy (hxy.trans hM)
    · obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
      have h2 : D.toSeqDom.ef x ∈ D.toSeqDom.Ω 1 := by
        refine mem_Ω_one_of_dist (by omega) (hjn.trans hn) hv (h.trans ?_)
        change _ ≤ ((27 * C.L ^ e : ℕ) : ℝ) * sp C.L C.k i
        refine (hr (i + 1)).le.trans ?_
        rw [sp_succ, ← mul_assoc]
        refine mul_le_mul_of_nonneg_right ?_ (Lattices.sp_pos C.L_pos i).le
        exact_mod_cast hM.trans (Nat.le_mul_of_pos_left _ (by norm_num))
      replace h2 : x.cast D.size_eq_N0.symm ∈ D.Ω 1 := Scales.emb_mem_toTorus.1
        ((iff_of_eq (congrArg (· ∈ C.toTorus (D.Ω 1)) (D.ef_eq_emb x))).1 h2)
      exact hT _ _ h2 (by rw [dinf_self]; exact Nat.zero_le _)

/-- **The walks around a set in the support `W` read their pair on `W⁺`** (Core, the remark after
`def:chain-members`: "`W⁺` is a set `𝒩` as in `lem:base-setting` for the Dirichlet domain `W`"), for
a sequence whose first domain lies in that of the label and whose block size `M' ≤ M` is at least
`(24 + 2R_W) L M_w` (`eq:layer-condition-walks`, `eq:block-size`). -/
theorem isWalkSupport_toTorus {e : ℕ} {he : e ≤ C.mT} (D : DomainSeq C.toScales e he 27)
    (hD1 : D.Ω 1 ⊆ ℓ.Ω 1) (heM : e ≤ C.eM) {A : Finset (Site C.size)} (hA : A ⊆ ℓ.support)
    {mw RW : ℕ} (hM : (24 + 2 * RW) * C.L ^ mw * C.L ≤ C.L ^ e) :
    IsWalkSupport D.toSeqDom n mw RW (C.toTorus A)
      (D.toSeqDom.ef ⁻¹' C.toTorus ℓ.supportPlus) := by
  have hMe : C.L ^ e ≤ C.M := Nat.pow_le_pow_right C.L_pos heM
  refine isWalkSupport_toTorus_of D (fun x y hy hxy ↦ ?_) (fun x y hy hxy ↦ ?_) ℓ.ord_le hM
  · exact ℓ.mem_supportPlus_of_mem_support (hA hy)
      ((hxy.trans hMe).trans (Nat.le_mul_of_pos_right _ C.L_pos))
  · exact ℓ.mem_supportPlus_of_dinf_le (hD1 hy) ((hxy.trans hMe).trans
      ((Nat.le_mul_of_pos_right _ C.L_pos).trans (Nat.le_mul_of_pos_left _ two_pos)))

/-! ### The domain of the sequence of the label -/

variable (ℓ) in
/-- **The set `D`** (Core, `def:chain-fields`): the first domain `Ω₁` with one layer of cubes of the
side `M a₀` about it, and the torus at the order zero. -/
def walkDomain : Finset (Site C.size) :=
  if 1 ≤ n then (C.grid C.eM (C.eM_le_mT.trans (Nat.le_add_right _ _))).enlargeSites 1 (ℓ.Ω 1) else univ

theorem walkDomain_of_one_le (hn : 1 ≤ n) : ℓ.walkDomain =
    (C.grid C.eM (C.eM_le_mT.trans (Nat.le_add_right _ _))).enlargeSites 1 (ℓ.Ω 1) :=
  ite_eq_left hn

theorem walkDomain_of_ord_eq_zero (hn : n = 0) : ℓ.walkDomain = univ :=
  ite_eq_right (by omega)

/-- `D` is a union of cubes of every side at most `M a₀`. -/
theorem isUnion_walkDomain {e : ℕ} (he : e ≤ C.eM) :
    (C.grid e (he.trans (C.eM_le_mT.trans (Nat.le_add_right _ _)))).IsUnion ℓ.walkDomain := by
  rcases Nat.eq_zero_or_pos n with h0 | hn
  · rw [ℓ.walkDomain_of_ord_eq_zero h0]
    exact CubeGrid.isUnion_univ
  · rw [ℓ.walkDomain_of_one_le hn]
    exact (CubeGrid.isUnion_enlargeSites _ 1 _).of_dvd (Scales.grid_side_dvd _ _ he)

/-- The sites within `M a₀` of the first domain of the label lie in `D`. -/
theorem mem_walkDomain_of_dinf_le {x y : Site C.size} (hy : y ∈ ℓ.Ω 1) (hxy : dinf x y ≤ C.M) :
    x ∈ ℓ.walkDomain := by
  rcases Nat.eq_zero_or_pos n with h0 | hn
  · rw [ℓ.walkDomain_of_ord_eq_zero h0]
    exact mem_univ x
  · rw [ℓ.walkDomain_of_one_le hn]
    exact CubeGrid.siteNbhd_subset_enlargeSites _ 1 _
      (mem_siteNbhd.2 ⟨y, hy, hxy.trans_eq (mul_one _).symm⟩)

/-- The first domain of the label lies in `D`. -/
theorem Ω_one_subset_walkDomain : ℓ.Ω 1 ⊆ ℓ.walkDomain := fun x hx ↦
  ℓ.mem_walkDomain_of_dinf_le hx (by rw [dinf_self]; exact Nat.zero_le _)

/-- `D` lies within `2 M a₀` of the first domain. -/
theorem exists_dinf_le_of_mem_walkDomain (hn : 1 ≤ n) {x : Site C.size} (hx : x ∈ ℓ.walkDomain) :
    ∃ y ∈ ℓ.Ω 1, dinf x y ≤ 2 * C.M := by
  rw [ℓ.walkDomain_of_one_le hn] at hx
  obtain ⟨y, hy, hxy⟩ := mem_siteNbhd.1 (CubeGrid.enlargeSites_subset_siteNbhd _ 1 _ hx)
  have hs : (C.grid C.eM (C.eM_le_mT.trans (Nat.le_add_right _ _))).side = C.M := rfl
  rw [hs] at hxy
  exact ⟨y, hy, by omega⟩

/-- **The sites within `M a₁ - 2 M a₀` of `D` lie in `W`.** -/
theorem mem_support_of_mem_walkDomain_of_dinf_le {x y : Site C.size} (hy : y ∈ ℓ.walkDomain)
    (hxy : dinf x y + 2 * C.M ≤ C.M * C.L) : x ∈ ℓ.support := by
  rcases Nat.eq_zero_or_pos n with h0 | hn
  · rw [ℓ.support_of_ord_eq_zero h0]
    exact mem_univ x
  · obtain ⟨z, hz, hyz⟩ := ℓ.exists_dinf_le_of_mem_walkDomain hn hy
    refine ℓ.mem_support_of_dinf_le hn hz ((dinf_triangle x y z).trans ?_)
    change dinf x y + dinf y z ≤ C.M * C.L
    omega

/-- `D ⊆ W`. -/
theorem walkDomain_subset_support : ℓ.walkDomain ⊆ ℓ.support := fun x hx ↦
  ℓ.mem_support_of_mem_walkDomain_of_dinf_le hx (by
    rw [dinf_self, zero_add, mul_comm]
    exact Nat.mul_le_mul_left _ (by have := C.three_le_L; omega))

/-- **The walks around a set in `D` read their pair on `W`** (Core, `def:chain-fields`: "the walks
stay inside the original supports"), for a sequence whose first domain lies in that of the label and
whose block size is at most `M`. -/
theorem isWalkSupport_toTorus_support {e : ℕ} {he : e ≤ C.mT} (D : DomainSeq C.toScales e he 27)
    (hD1 : D.Ω 1 ⊆ ℓ.Ω 1) (heM : e ≤ C.eM) {A : Finset (Site C.size)} (hA : A ⊆ ℓ.walkDomain)
    {mw RW : ℕ} (hM : (24 + 2 * RW) * C.L ^ mw * C.L ≤ C.L ^ e) :
    IsWalkSupport D.toSeqDom n mw RW (C.toTorus A) (D.toSeqDom.ef ⁻¹' C.toTorus ℓ.support) := by
  have h3 : C.M * 3 ≤ C.M * C.L := Nat.mul_le_mul_left _ C.three_le_L
  have hMe : C.L ^ e ≤ C.M := Nat.pow_le_pow_right C.L_pos heM
  exact isWalkSupport_toTorus_of D
    (fun x y hy hxy ↦ ℓ.mem_support_of_mem_walkDomain_of_dinf_le (hA hy) (by omega))
    (fun x y hy hxy ↦ ℓ.mem_support_of_mem_walkDomain_of_dinf_le
      (ℓ.Ω_one_subset_walkDomain (hD1 hy)) (by omega)) ℓ.ord_le hM

variable (ℓ) in
/-- **The Dirichlet domain `D` of the sequence of the label** (Core, `def:chain-fields`), as a set of
the torus. -/
def supportDomain : Set (Tor (ellT C.L C.mT)) :=
  C.toTorus ℓ.walkDomain

/-- `W` is a union of cubes of every side at most `M a₀`. -/
theorem isUnion_support {e : ℕ} (he : e ≤ C.eM) :
    (C.grid e (he.trans (C.eM_le_mT.trans (Nat.le_add_right _ _)))).IsUnion ℓ.support := by
  rcases Nat.eq_zero_or_pos n with h0 | hn
  · rw [ℓ.support_of_ord_eq_zero h0]
    exact CubeGrid.isUnion_univ
  · rw [ℓ.support_of_one_le hn]
    exact (CubeGrid.isUnion_unionSites _).of_dvd (Scales.grid_side_dvd _ _ (by omega))

/-- The sites within `M a₁` of the first domain of the label lie in `W`. -/
theorem mem_support_of_mem_Ω_one {x y : Site C.size} (hy : y ∈ ℓ.Ω 1)
    (hxy : dinf x y ≤ C.L ^ C.eM * C.L) : x ∈ ℓ.support := by
  rcases Nat.eq_zero_or_pos n with h0 | hn
  · rw [ℓ.support_of_ord_eq_zero h0]
    exact mem_univ x
  · exact ℓ.mem_support_of_dinf_le hn hy hxy

/-- **The domain `D` is wide for the sequence of the label** (Core, `def:chain-fields`), if `6L ≤ M`. -/
theorem isWide_supportDomain (h6 : 6 * C.L ≤ C.L ^ C.eM) :
    ℓ.toDomainSeq.toSeqDom.IsWide ℓ.supportDomain :=
  ℓ.toDomainSeq.isWide_toTorus fun _ _ hy hxy ↦ ℓ.mem_walkDomain_of_dinf_le hy (hxy.trans h6)

/-- **The domain `D` is a union of cells of the side `M a₀`** (Core,
`def:parameter-operators`(i)). -/
theorem supportDomain_cells :
    ℓ.supportDomain = Set.univ ∨ ∃ K : Set (Tor (ellT C.L C.mT)),
      K ⊆ Lat (ellT C.L C.mT) (((C.L ^ C.eM : ℕ) : ℝ) * sp C.L C.k 0) ∧
        ℓ.supportDomain = ⋃ c ∈ K, cell (((C.L ^ C.eM : ℕ) : ℝ) * sp C.L C.k 0) c :=
  Scales.toTorus_cells _ (isUnion_walkDomain le_rfl)

/-- **The walks around `D` read their pair on `W`** (`Label.isWalkSupport_toTorus_support`). -/
theorem isWalkSupport_supportDomain {mw RW : ℕ}
    (hM : (24 + 2 * RW) * C.L ^ mw * C.L ≤ C.L ^ C.eM) :
    IsWalkSupport ℓ.toDomainSeq.toSeqDom n mw RW ℓ.supportDomain
      (ℓ.toDomainSeq.toSeqDom.ef ⁻¹' C.toTorus ℓ.support) :=
  isWalkSupport_toTorus_support ℓ.toDomainSeq subset_rfl le_rfl subset_rfl hM

/-! ### The domain of the outer part -/

namespace AreSmallOld

variable {P : OperationParams} {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)}
  (h𝒳 : ℓ.AreSmallOld P 𝒳) {eMc M₁ : ℕ}

variable (ℓ P 𝒳) in
/-- **The Dirichlet domain `𝒴 ∩ D` of the outer part of the cut sequence** (Core,
`def:chain-fields`), as a set of the torus. -/
def outerDomain : Set (Tor (ellT C.L C.mT)) :=
  C.toTorus (ℓ.chainOuterRegion P 𝒳 ∩ ℓ.walkDomain)

/-- **The domain `𝒴 ∩ D` is wide for the outer part** (Core, `def:support`,
`lem:chain-sequences`(ii), (iii)): the sites within `6 a₁` of its first domain lie in `𝒴 ∩ D`. -/
theorem isWide_outerDomain (hL : 28 ≤ C.L) (hM₁ : M₁ ≤ C.L ^ eMc) (heMc : eMc + 2 ≤ C.eM)
    (hM₁pos : 0 < M₁) (h6 : 6 ≤ C.L ^ eMc) :
    (h𝒳.chainOuterSeq hL M₁ hM₁ heMc).toSeqDom.IsWide (outerDomain ℓ P 𝒳) := by
  refine (h𝒳.chainOuterSeq hL M₁ hM₁ heMc).isWide_toTorus fun x y hy hxy ↦ mem_inter.2 ⟨?_, ?_⟩
  · exact (h𝒳.chainOuterSupport hL hM₁ heMc hM₁pos (Nat.zero_le _) (R₂ := C.L ^ eMc)
      (heM₁ := Nat.zero_le _) (by rw [pow_zero, mul_one])).mem_of_dinf_le x y hy
      (by rw [pow_zero, mul_one]; exact hxy.trans (Nat.mul_le_mul_right _ h6))
  · refine ℓ.mem_walkDomain_of_dinf_le (h𝒳.chainOuterSeq_Ω_one_subset hL hM₁ heMc hy) (hxy.trans ?_)
    calc 6 * C.L ≤ C.L ^ eMc * C.L := Nat.mul_le_mul_right _ h6
      _ = C.L ^ (eMc + 1) := (pow_succ _ _).symm
      _ ≤ C.M := Nat.pow_le_pow_right C.L_pos (by omega)

include h𝒳 in
/-- **The domain `𝒴 ∩ D` is a union of cells of the side `M_c a₀`** (Core,
`def:parameter-operators`(i), `lem:chain-sequences`(iii)). -/
theorem outerDomain_cells (heMc : eMc ≤ C.eM) :
    outerDomain ℓ P 𝒳 = Set.univ ∨ ∃ K : Set (Tor (ellT C.L C.mT)),
      K ⊆ Lat (ellT C.L C.mT) (((C.L ^ eMc : ℕ) : ℝ) * sp C.L C.k 0) ∧
        outerDomain ℓ P 𝒳 = ⋃ c ∈ K, cell (((C.L ^ eMc : ℕ) : ℝ) * sp C.L C.k 0) c :=
  Scales.toTorus_cells _ (((h𝒳.isUnion_chainNbhd heMc 2).compl).inter (isUnion_walkDomain heMc))

/-- **The walks around `𝒴 ∩ D` read their pair on `W`** (`Label.isWalkSupport_toTorus_support`). -/
theorem isWalkSupport_outerDomain (hL : 28 ≤ C.L) (hM₁ : M₁ ≤ C.L ^ eMc) (heMc : eMc + 2 ≤ C.eM)
    {mw RW : ℕ} (hM : (24 + 2 * RW) * C.L ^ mw * C.L ≤ C.L ^ eMc) :
    IsWalkSupport (h𝒳.chainOuterSeq hL M₁ hM₁ heMc).toSeqDom n mw RW (outerDomain ℓ P 𝒳)
      ((h𝒳.chainOuterSeq hL M₁ hM₁ heMc).toSeqDom.ef ⁻¹' C.toTorus ℓ.support) :=
  isWalkSupport_toTorus_support _ (h𝒳.chainOuterSeq_Ω_one_subset hL hM₁ heMc) (by omega)
    inter_subset_right hM

end AreSmallOld

end Label

end CoreLean.WilsonLoop

end
