module

public import CoreLean.WilsonLoop.Core.WalkSupports
public import CoreLean.WilsonLoop.Core.CutWalks
public import CoreLean.WilsonLoop.Core.StepInnerBackground
public import CoreLean.WilsonLoop.Core.LinearSize
public import CoreLean.WilsonLoop.Core.ComponentSites

/-!
# The components of the closure of the complement of `Λ_{n+1}`

Core, `def:component-weight`(ii): the connected components `𝒳` of the complement of `Λ`, a union of cubes of `𝗋_{n+1}`; the component of an outer bond; and
the neighbourhoods `𝒳_Ω^{[m]}` of `𝒳 ∩ Ω_{n+1}` by cubes of `π_{n+1}`.  The two distances of the proof of `lem:component-cut`(iii): the outer bonds of two
components have a weighted distance of more than `M R_{n+1} L - 2`, and an outer bond of `𝒳` has a weighted distance of more than `m M L - 1` from the
complement of `𝒳_Ω^{[m]}`.  The supports `Y(ι)^∼` of the walks which stay in `𝒳_Ω^{[m]}` lie in `Ω_n` for `(m + 2) ≤ R_{n+1}`.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

namespace WilsonLoop

open Lattices Blocks SeqDom SequenceAverages SequenceIndex MultiscaleAverages RetainedGauge RetainedUnit RetainedSmallField WalkBridge WalkLocal PartitionUnity WalkFamilies CubeGrid

namespace HistoryTests.BoundaryChangeStep

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {C : CubeSystem} {H : HistoryTests C G}
  {eM₁ R₂ : ℕ} {n : ℕ} {ℓ : Label C n} {hk : n < C.k} {σ : ℓ.StepChoice hk} (S : H.BoundaryChangeStep eM₁ R₂ σ)
  (Λ : Finset (C.r (n + 1) hk).Idx)

/-- The components of the complement of `Λ`, as sets of cubes of `𝗋_{n+1}`. -/
abbrev Comp (_ : H.BoundaryChangeStep eM₁ R₂ σ) : Type := Finset (C.r (n + 1) hk).Idx

/-- The component of the complement of `Λ` which contains a site. -/
def compOf (x : Site C.size) : S.Comp := Cubes.touchComponent Λᶜ ((C.r (n + 1) hk).cubeOf x)

variable {mw : ℕ} {hmw : mw ≤ (oldSeq S.seqDom n).mM} {hC : RetainedBaseCells (oldSeq S.seqDom n) mw}

open Classical in
/-- An end in `Ω_{n+1} \ Λ` of a bond of the scale `n`, the first one if both lie there. -/
def outerEnd (c : LBond (walkSeq S.seqDom n mw hmw hC)) : Site C.size :=
  let y := (C.cells n hk.le).cubeOf ((cm c).cast (ℓ.step σ S.hLR).toDomainSeq.size_eq_N0.symm)
  if (C.cells n hk.le).centre y ∈ (C.r (n + 1) hk).unionSites (σ.region : Finset _) \ (C.r (n + 1) hk).unionSites Λ then (C.cells n hk.le).centre y
  else (C.cells n hk.le).centre (y + unit _ c.1.2.2)

/-- **The component of an outer bond.** -/
def bondComp (c : LBond (walkSeq S.seqDom n mw hmw hC)) : S.Comp := S.compOf Λ (S.outerEnd Λ c)

open Classical in
/-- The cubes of `π_{n+1}` in `𝒳 ∩ Ω_{n+1}`. -/
def compCubes (X : S.Comp) : Finset (C.pi (n + 1) hk).Idx :=
  univ.filter fun c => ∃ x ∈ (C.r (n + 1) hk).unionSites (σ.region : Finset _), (C.r (n + 1) hk).cubeOf x ∈ X ∧ (C.pi (n + 1) hk).cubeOf x = c

/-- **The neighbourhood `𝒳_Ω^{[m]}`**, as a set of sites of the fine lattice. -/
def compRegion (m : ℕ) (X : S.Comp) : Set (Site (SequenceAverages.N0 (walkSeq S.seqDom n mw hmw hC))) :=
  Site.cast (ℓ.step σ S.hLR).toDomainSeq.size_eq_N0 '' ((C.pi (n + 1) hk).unionSites (Cubes.enlargeIter m (S.compCubes X)) : Set (Site C.size))

variable {Λ}

/-- **The chosen end of an outer bond** lies in `Ω_{n+1} \ Λ` and within `a_n` of the first end, if no cube of `Λ` touches a cube outside `Ω_{n+1}`. -/
theorem outerEnd_spec (hΛ : Λ ⊆ Cubes.shrink 1 (σ.region : Finset _)) {c : LBond (walkSeq S.seqDom n mw hmw hC)}
    (hc : c ∈ ulpS S.seqDom mw hmw hC (bStarO S.seqDom n \ S.innerSet Λ)) :
    S.outerEnd Λ c ∈ (C.r (n + 1) hk).unionSites (σ.region : Finset _) ∧ S.outerEnd Λ c ∉ (C.r (n + 1) hk).unionSites Λ ∧
      dinf ((cm c).cast (ℓ.step σ S.hLR).toDomainSeq.size_eq_N0.symm) (S.outerEnd Λ c) ≤ C.L ^ n := by
  classical
  set D := (ℓ.step σ S.hLR).toDomainSeq with hD
  have hΩ : D.Ω (n + 1) = (C.r (n + 1) hk).unionSites (σ.region : Finset _) := ℓ.step_Ω_succ σ S.hLR
  obtain ⟨⟨μ, y'⟩, ⟨hb, hb'⟩, he⟩ := hc
  obtain ⟨y, rfl⟩ := Site.cast_surjective (D.cellNum_eq_nn hk.le) y'
  have hμ : c.1.2.2 = μ := (congrArg (fun p => p.2.2) he).symm
  -- the first end is the centre of the cell of `y`
  have hx : (cm c).cast D.size_eq_N0.symm = (C.cells n hk.le).centre y := by
    refine Scales.emb_injective ?_
    refine (D.ef_eq_emb _).symm.trans (Eq.trans ?_ (D.levelPoint_cast hk.le y))
    exact (BlockFormDirichlet.LayerBump.ef_initialFine _ c).trans (congrArg (fun p => p.2.1) he).symm
  have hy : (C.cells n hk.le).cubeOf ((cm c).cast D.size_eq_N0.symm) = y := by rw [hx]; exact cubeOf_centre (g := C.cells n hk.le) y
  have h1 : (C.cells n hk.le).centre y ∈ D.Ω (n + 1) ∨ (C.cells n hk.le).centre (y + unit _ μ) ∈ D.Ω (n + 1) := by
    refine hb.1.imp (fun h => (D.levelPoint_cast_mem_Ω_iff hk.le y).1 h) fun h => ?_
    dsimp only at h
    rw [← Site.cast_add_unit] at h
    exact (D.levelPoint_cast_mem_Ω_iff hk.le _).1 h
  have h2 : ¬((C.cells n hk.le).centre y ∈ (C.r (n + 1) hk).unionSites Λ ∧ (C.cells n hk.le).centre (y + unit _ μ) ∈ (C.r (n + 1) hk).unionSites Λ) := by
    rintro ⟨h3, h4⟩
    refine hb' ?_
    have h5 := D.bondsOf_unitStarBondsIn hk ((C.r (n + 1) hk).unionSites Λ)
    rw [hΩ] at h5
    refine h5.symm.subset ⟨hb, ?_, ?_⟩
    · rw [D.levelPoint_cast hk.le]; exact ⟨_, h3, rfl⟩
    · dsimp only; rw [← Site.cast_add_unit, D.levelPoint_cast hk.le]; exact ⟨_, h4, rfl⟩
  have hside : (C.cells n hk.le).side = C.L ^ n := rfl
  have h6 : dinf ((C.cells n hk.le).centre y) ((C.cells n hk.le).centre (y + unit _ μ)) ≤ C.L ^ n := (dinf_centre_add_unit_le (g := C.cells n hk.le) y μ).trans_eq hside
  -- a cube of `Λ` does not touch the complement of `Ω_{n+1}`
  have h7 : ∀ {a b : Site C.size}, a ∈ (C.r (n + 1) hk).unionSites Λ → dinf a b ≤ C.L ^ n → b ∈ D.Ω (n + 1) := fun {a b} ha hab => by
    rw [hΩ]
    refine mem_unionSites.2 (Cubes.mem_shrink.1 (hΛ (mem_unionSites.1 ha)) _ (near_of_dinf_le_mul_side (hab.trans ?_)))
    rw [one_mul, C.r_side]
    exact (Nat.pow_le_pow_right C.L_pos (Nat.le_succ n)).trans (Nat.le_mul_of_pos_left _ (Nat.mul_pos (pow_pos C.L_pos _) (pow_pos C.L_pos _)))
  unfold outerEnd
  dsimp only
  rw [hy, hx, hμ]
  rw [hΩ] at h1 h7
  split_ifs with h
  · exact ⟨(Finset.mem_sdiff.1 h).1, (Finset.mem_sdiff.1 h).2, by rw [dinf_self]; exact Nat.zero_le _⟩
  · by_cases h8 : (C.cells n hk.le).centre y ∈ (C.r (n + 1) hk).unionSites (σ.region : Finset _)
    · have h9 : (C.cells n hk.le).centre y ∈ (C.r (n + 1) hk).unionSites Λ := by_contra fun h9 => h (Finset.mem_sdiff.2 ⟨h8, h9⟩)
      exact ⟨h7 h9 h6, fun h10 => h2 ⟨h9, h10⟩, h6⟩
    · exact ⟨h1.resolve_left h8, fun h10 => h8 (h7 h10 (by rw [dinf_comm]; exact h6)), h6⟩

/-- The weighted distance of the old sequence is at least the `ℓ^∞`-distance in units of `a_n`. -/
theorem lt_dF_of_lt_dinf {x x' : Site (SequenceAverages.N0 (walkSeq S.seqDom n mw hmw hC))} {t : ℕ}
    (h : t * C.L ^ n < dinf (x.cast (ℓ.step σ S.hLR).toDomainSeq.size_eq_N0.symm) (x'.cast (ℓ.step σ S.hLR).toDomainSeq.size_eq_N0.symm)) :
    (t : ℝ) < (walkSeq S.seqDom n mw hmw hC).dF x x' := by
  have h1 := SeqDom.dF_ge_dinf (S := walkSeq S.seqDom n mw hmw hC) (m := n) (by rw [walkSeq_Ω, oldSeq_Ω_gt S.seqDom (Nat.lt_succ_self n)]; rfl) x x'
  refine lt_of_lt_of_le ((lt_div_iff₀ (pow_pos (Nat.cast_pos.2 C.L_pos) n)).2 ?_) h1
  exact_mod_cast h.trans_eq (dinf_cast (ℓ.step σ S.hLR).toDomainSeq.size_eq_N0.symm x x')

/-- **The outer bonds of two components** (the proof of `lem:component-cut`(iii)): their weighted distance is more than `M R_{n+1} L - 2`. -/
theorem lt_dF_of_bondComp_ne (hΛ : Λ ⊆ Cubes.shrink 1 (σ.region : Finset _)) {c c' : LBond (walkSeq S.seqDom n mw hmw hC)}
    (hc : c ∈ ulpS S.seqDom mw hmw hC (bStarO S.seqDom n \ S.innerSet Λ)) (hc' : c' ∈ ulpS S.seqDom mw hmw hC (bStarO S.seqDom n \ S.innerSet Λ))
    (h : S.bondComp Λ c' ≠ S.bondComp Λ c) {t : ℕ} (ht : t + 2 ≤ C.M * C.R (n + 1) * C.L) : (t : ℝ) < (walkSeq S.seqDom n mw hmw hC).dF (cm c) (cm c') := by
  obtain ⟨-, h2, h3⟩ := S.outerEnd_spec hΛ hc
  obtain ⟨-, h2', h3'⟩ := S.outerEnd_spec hΛ hc'
  refine S.lt_dF_of_lt_dinf (lt_of_not_ge fun h4 => h ?_)
  have h5 : (t + 2) * C.L ^ n ≤ 1 * (C.r (n + 1) hk).side := by
    rw [one_mul, C.r_side, pow_succ', ← mul_assoc (C.M * C.R (n + 1))]
    exact Nat.mul_le_mul_right _ ht
  have h6 := dinf_triangle (S.outerEnd Λ c) ((cm c).cast (ℓ.step σ S.hLR).toDomainSeq.size_eq_N0.symm) (S.outerEnd Λ c')
  have h7 := dinf_triangle ((cm c).cast (ℓ.step σ S.hLR).toDomainSeq.size_eq_N0.symm) ((cm c').cast (ℓ.step σ S.hLR).toDomainSeq.size_eq_N0.symm) (S.outerEnd Λ c')
  have h3c := (dinf_comm _ _).trans_le h3
  rw [add_mul] at h5
  refine Cubes.touchComponent_eq (Finset.mem_compl.2 fun h8 => h2 (mem_unionSites.2 h8)) (Finset.mem_compl.2 fun h8 => h2' (mem_unionSites.2 h8))
    (near_of_dinf_le_mul_side ?_)
  omega

/-- **An outer bond of a component and the complement of its neighbourhood** (the proof of `lem:component-cut`(iii)): the weighted distance is more than
`m M L - 1`. -/
theorem lt_dF_of_notMem_compRegion (hΛ : Λ ⊆ Cubes.shrink 1 (σ.region : Finset _)) {c : LBond (walkSeq S.seqDom n mw hmw hC)}
    (hc : c ∈ ulpS S.seqDom mw hmw hC (bStarO S.seqDom n \ S.innerSet Λ)) {m : ℕ} {x : Site (SequenceAverages.N0 (walkSeq S.seqDom n mw hmw hC))}
    (hx : x ∉ S.compRegion (hmw := hmw) (hC := hC) m (S.bondComp Λ c)) {t : ℕ} (ht : t + 1 ≤ m * (C.M * C.L)) :
    (t : ℝ) < (walkSeq S.seqDom n mw hmw hC).dF (cm c) x := by
  classical
  obtain ⟨h1, h2, h3⟩ := S.outerEnd_spec hΛ hc
  obtain ⟨x, rfl⟩ := Site.cast_surjective (ℓ.step σ S.hLR).toDomainSeq.size_eq_N0 x
  refine S.lt_dF_of_lt_dinf (lt_of_not_ge fun h4 => hx ⟨x, mem_unionSites.2 (Cubes.mem_enlargeIter.2 ⟨(C.pi (n + 1) hk).cubeOf (S.outerEnd Λ c),
    Finset.mem_filter.2 ⟨Finset.mem_univ _, S.outerEnd Λ c, h1, Cubes.self_mem_touchComponent (Finset.mem_compl.2 fun h8 => h2 (mem_unionSites.2 h8)), rfl⟩,
    near_of_dinf_le_mul_side ?_⟩), rfl⟩)
  have h5 : (t + 1) * C.L ^ n ≤ m * (C.pi (n + 1) hk).side := by
    rw [C.pi_side, pow_succ', ← mul_assoc C.M, ← mul_assoc]
    exact Nat.mul_le_mul_right _ ht
  have h6 := dinf_triangle (S.outerEnd Λ c) ((cm c).cast (ℓ.step σ S.hLR).toDomainSeq.size_eq_N0.symm) x
  have h3c := (dinf_comm _ _).trans_le h3
  rw [Site.cast_cast_symm] at h4
  rw [add_mul] at h5
  omega

/-- **The supports of the walks which stay in the neighbourhood of a component lie in `Ω_n`** (`def:component-weight`(iii)). -/
theorem walkSupport_subset {m : ℕ} (hm : m + 2 ≤ C.R (n + 1)) {X : S.Comp} {Xw : Set (Site (SequenceAverages.N0 (walkSeq S.seqDom n mw hmw hC)))}
    (hX : Xw ⊆ S.compRegion m X) (hg : C.eM + n ≤ C.mT + C.k) :
    (ℓ.step σ S.hLR).toDomainSeq.walkSupport hg Xw ⊆ (ℓ.step σ S.hLR).toDomainSeq.Ω n := by
  classical
  intro z hz
  obtain ⟨c, hc, hcz⟩ := Cubes.mem_enlarge.1 (mem_unionSites.1 hz)
  obtain ⟨-, y, hy, rfl⟩ := Finset.mem_filter.1 hc
  obtain ⟨y', hy', he⟩ := hX hy
  obtain rfl := Site.cast_injective _ he
  obtain ⟨c, hc, hcy⟩ := Cubes.mem_enlargeIter.1 (mem_unionSites.1 hy')
  obtain ⟨-, w, hw, -, rfl⟩ := Finset.mem_filter.1 hc
  have h1 := dinf_lt_of_near hcz
  have h2 := dinf_lt_of_near hcy
  have h3 := dinf_triangle w y' z
  have h4 : ((C.toScales.grid (C.eM + n) hg).side : ℕ) = C.M * C.L ^ n := by rw [Scales.grid_side, pow_add]; rfl
  have h5 : 3 * (C.M * C.L ^ n) ≤ C.M * C.L ^ (n + 1) :=
    (Nat.mul_le_mul_right _ C.three_le_L).trans_eq (by ring)
  have h6 : (m + 2) * (C.M * C.L ^ (n + 1)) ≤ 1 * (C.r (n + 1) hk).side :=
    (Nat.mul_le_mul_right _ hm).trans_eq (by rw [C.r_side]; ring)
  rw [h4] at h1
  rw [C.pi_side] at h2
  have h7 : (m + 2) * (C.M * C.L ^ (n + 1)) = (m + 1) * (C.M * C.L ^ (n + 1)) + C.M * C.L ^ (n + 1) := Nat.succ_mul _ _
  have h8 : z ∈ (C.r (n + 1) hk).unionSites (Cubes.enlarge (σ.region : Finset _)) :=
    mem_unionSites.2 (Cubes.mem_enlarge.2 ⟨_, mem_unionSites.1 hw, near_of_dinf_le_mul_side (by omega)⟩)
  obtain ⟨P, -, Q, -, h9⟩ := Label.mem_newRegions.1 σ.region.2
  rw [← h9] at h8
  rw [show (ℓ.step σ S.hLR).toDomainSeq.Ω n = ℓ.Ω n from ℓ.step_Ω_of_ne σ S.hLR (by omega)]
  exact ℓ.Λ_subset_Ω n (ℓ.unionSites_enlarge_newΩ_subset_Λ hk h8)

end HistoryTests.BoundaryChangeStep

end WilsonLoop

end CoreLean

end
