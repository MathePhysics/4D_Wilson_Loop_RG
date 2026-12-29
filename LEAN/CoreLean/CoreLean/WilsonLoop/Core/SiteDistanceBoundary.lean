module

public import CoreLean.WilsonLoop.Core.ChainCutSource
public import CoreLean.WilsonLoop.Core.ComplexComparison
public import CoreLean.WilsonLoop.Core.SequenceSiteDistanceLayers
public import CoreLean.WilsonLoop.Core.SequenceSpacingDistance

/-!
# The weighted distance across the boundary of a set of sites

A path which leaves a set `A` of fine sites crosses its boundary, so that the weighted distance from
a site of `A` to a site `x` outside is, up to `2`, at least the one to some site next to `A`
(Core, `def:distance`).  With `eq:summation` this gives the sum `∑_c e^{-δ d(c)}` over the bonds of
the layers far from a set, where `d(c)` bounds the distances of `c` from all sites of the set: it is
at most the number of the blocks at the boundary times `e^{-δϱ/2}`.  No count of the sites in the
set enters, which would not be bounded when the set has many layers.

## Main statements

* `CoreLean.WilsonLoop.DomainSeq.exists_siteDist_le_of_mem_of_notMem`: a site next to the set on a
  path out of it.
* `CoreLean.WilsonLoop.DomainSeq.exists_distance_sum_exp_le`: the numbers `d(c)` and the sum.

## References

* Core, `def:distance`, `eq:summation`, `prop:wilson-local-complex` (Step A).
-/

@[expose] public section

open Set MeasureTheory
open scoped Finset

noncomputable section

namespace CoreLean.WilsonLoop.DomainSeq

open Lattices SequenceIndex SmallFieldBlocks RetainedVariational WalkFamilies
  WalkLocal BlockFormDirichlet.LayerBump

variable {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R] (D : DomainSeq S e he R)

/-- **The weighted distance to the boundary of a set**: for a site `y` of a set `A` and a site `x`
outside, there is a site `v` outside `A` next to a site of `A` with `d(y, v) ≤ d(y, x) + 2`. -/
theorem exists_siteDist_le_of_mem_of_notMem {A : Finset (Site S.size)} {x y : Site S.size}
    (hy : y ∈ A) (hx : x ∉ A) :
    ∃ v ∉ A, (∃ u ∈ A, Blocks.dinf u v ≤ 1) ∧ D.siteDist y v ≤ D.siteDist y x + 2 := by
  classical
  have he₀ : 0 < eta S.L S.k := eta_pos S.L_pos
  let T : Summation.ContSeq (ellT S.L S.mT) := D.toSeqDom.toContSeq
  have ha : T.D.a 0 = eta S.L S.k := by
    rw [show T.D.a 0 = sp S.L S.k 0 from D.toSeqDom.D_a 0, sp_eq_natCast_mul_eta]
    simp
  have hd (v : Site S.size) :
      ENNReal.ofReal (D.siteDist y v) = wdist T.D (S.emb y) (S.emb v) := by
    rw [siteDist_eq_toReal_wdist]
    exact ENNReal.ofReal_toReal (wdist_ne_top _ _ _)
  -- the sites next to `A`, and one of them for each path
  set F : Finset (Site S.size) := {v | v ∉ A ∧ ∃ u ∈ A, Blocks.dinf u v ≤ 1} with hF
  have hpath (P : TPath (ellT S.L S.mT) (S.emb y) (S.emb x)) :
      ∃ v ∈ F, ENNReal.ofReal (D.siteDist y v) ≤ wlen T.D P.γ 0 P.T + ENNReal.ofReal 2 := by
    obtain ⟨t, ht, u, hu, v, hv, huv, hvt⟩ := Scales.exists_mem_Δ_of_path hy hx P
    refine ⟨v, Finset.mem_filter.2 ⟨Finset.mem_univ _, hv, u, hu, huv⟩, ?_⟩
    rw [hd]
    refine (wdist_triangle _ _ (projT _ (P.γ t)) _).trans (add_le_add ?_ ?_)
    · exact (iInf_le _ (P.restr t ht.1)).trans
        (lintegral_mono_set (Icc_subset_Icc_right ht.2))
    · refine (wdist_le _ _ _).trans (ENNReal.ofReal_le_ofReal ?_)
      rw [ha, inv_mul_le_iff₀ he₀]
      rw [Δ, mem_cell, sp_eq_natCast_mul_eta, pow_zero, Nat.cast_one, one_mul] at hvt
      refine (Finset.sum_le_sum fun ν _ ↦ (norm_le_pi_norm
        (projT (ellT S.L S.mT) (P.γ t) - S.emb v) ν).trans hvt).trans_eq ?_
      simp
      ring
  obtain ⟨P₀⟩ : Nonempty (TPath (ellT S.L S.mT) (S.emb y) (S.emb x)) := by
    by_contra h
    rw [not_nonempty_iff] at h
    exact wdist_ne_top T.D (S.emb y) (S.emb x) (iInf_of_empty _)
  obtain ⟨v₀, hv₀, -⟩ := hpath P₀
  obtain ⟨v, hv, hmin⟩ := F.exists_min_image (D.siteDist y) ⟨v₀, hv₀⟩
  refine ⟨v, (Finset.mem_filter.1 hv).2.1, (Finset.mem_filter.1 hv).2.2, ?_⟩
  have h : ENNReal.ofReal (D.siteDist y v) ≤ ENNReal.ofReal (D.siteDist y x) +
      ENNReal.ofReal 2 := by
    rw [hd x, wdist, ENNReal.iInf_add]
    refine le_iInf fun P ↦ ?_
    obtain ⟨v', hv', h'⟩ := hpath P
    exact (ENNReal.ofReal_le_ofReal (hmin v' hv')).trans h'
  rw [← ENNReal.ofReal_add (D.siteDist_nonneg _ _) zero_le_two] at h
  exact (ENNReal.ofReal_le_ofReal_iff (add_nonneg (D.siteDist_nonneg _ _) zero_le_two)).1 h

/-- A site has a distance of at most `2` from the centre of its block. -/
theorem siteDist_bc_le (x : Site S.size) : D.siteDist x (bc D.toDomSeq x) ≤ 2 := by
  have h := SFBounds.dF_bc_le D.toSeqDom (x.cast D.size_eq_N0)
  rwa [D.bc_toSeqDom_cast] at h

/-- **The sum of `e^{-δ d(y, c₋)}` over bonds of the layers far from `y ∈ 𝐁`** (Core,
`eq:summation`, for the bonds). -/
theorem sum_exp_siteDist_lbondCentre_le {δ ρ : ℝ} (hδ : 0 < δ) (hRM : S.L ≤ R * S.L ^ e)
    (hr : summationR1 S.L (1 / 2) δ ≤ ((R * S.L ^ e : ℕ) : ℝ)) {y : Site S.size}
    (hy : y ∈ detB D.toDomSeq) {s : Finset (LBond D.toSeqDom)}
    (hs : ∀ c ∈ s, ρ ≤ D.siteDist y (D.lbondCentre c)) :
    ∑ c ∈ s, Real.exp (-(δ * D.siteDist y (D.lbondCentre c))) ≤
      8 * summationC1 S.L (1 / 2) δ * Real.exp (-(δ * ρ / 2)) := by
  set y' : Bp D.toSeqDom := ⟨y.cast D.size_eq_N0, cast_mem_detB_iff.2 hy⟩ with hy'
  have hc (c : LBond D.toSeqDom) : D.toSeqDom.dF y'.val (initialFine D.toSeqDom c) =
      D.siteDist y (D.lbondCentre c) := by
    rw [D.initialFine_eq_cast_levelEmbedding]
    rfl
  have h := retained_background_bond_summation D.toSeqDom hδ hRM hr s y'
  simp only [hc] at h
  obtain rfl | hne := s.eq_empty_or_nonempty
  · have := summationC1_nonneg S.L (1 / 2) δ
    rw [Finset.sum_empty]
    positivity
  have hdist : ρ ≤ retainedDirectionDistance D.toSeqDom s y'.val :=
    le_csInf (hne.to_set.image _) (by
      rintro _ ⟨c, hc', rfl⟩
      exact (hs c hc').trans_eq (hc c).symm)
  refine ((Finset.sum_congr rfl fun c _ ↦ by rw [neg_mul]).trans_le h).trans ?_
  have := summationC1_nonneg S.L (1 / 2) δ
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_)
    (mul_nonneg (by norm_num) this)
  nlinarith

/-- **A lower bound for the distances from a set, with its sum over the bonds of the layers** (Core,
the use of `eq:summation` in `prop:wilson-local-complex`, Step A).  Let `A` be a set of sites which
is not all of the torus, and `Z` a set of points of `𝐁` with the centres of the blocks of all sites
next to `A`.  There are numbers `d(c) ≥ 0` such that every bond `c` of the layers with `c₋ ∈ A` has
the distance of at least `d(c)` from every site outside `A`, and such that
`∑_{c ∈ s} e^{-δ d(c)} ≤ 8 c₁(½, δ) e^{4δ} |Z| e^{-δϱ/2}`
for every set `s` of such bonds with a distance of at least `ϱ` from the points of `Z`. -/
theorem exists_distance_sum_exp_le {A Z : Finset (Site S.size)} (hA : (Aᶜ : Finset _).Nonempty)
    (hZ : Z ⊆ detB D.toDomSeq)
    (hAZ : ∀ v ∉ A, (∃ u ∈ A, Blocks.dinf u v ≤ 1) → bc D.toDomSeq v ∈ Z) :
    ∃ d : LBond D.toSeqDom → ℝ, (∀ c, 0 ≤ d c) ∧
      (∀ x ∉ A, ∀ c, D.lbondCentre c ∈ A → d c ≤ D.siteDist x (D.lbondCentre c)) ∧
      ∀ {δ ρ : ℝ}, 0 < δ → S.L ≤ R * S.L ^ e →
        summationR1 S.L (1 / 2) δ ≤ ((R * S.L ^ e : ℕ) : ℝ) → ∀ s : Finset (LBond D.toSeqDom),
        (∀ c ∈ s, D.lbondCentre c ∈ A) →
        (∀ c ∈ s, ∀ z ∈ Z, ρ ≤ D.siteDist z (D.lbondCentre c)) →
        ∑ c ∈ s, Real.exp (-(δ * d c)) ≤
          8 * summationC1 S.L (1 / 2) δ * Real.exp (4 * δ) * #Z * Real.exp (-(δ * ρ / 2)) := by
  obtain ⟨x₀, hx₀⟩ := hA
  rw [Finset.mem_compl] at hx₀
  have hne (c : LBond D.toSeqDom) (hc : D.lbondCentre c ∈ A) {x : Site S.size} (hx : x ∉ A) :
      ∃ z ∈ Z, D.siteDist z (D.lbondCentre c) ≤ D.siteDist x (D.lbondCentre c) + 4 := by
    obtain ⟨v, hv, hu, h⟩ := D.exists_siteDist_le_of_mem_of_notMem hc hx
    refine ⟨_, hAZ v hv hu, ?_⟩
    have h₁ := D.siteDist_triangle (bc D.toDomSeq v) v (D.lbondCentre c)
    have h₂ := D.siteDist_bc_le v
    rw [D.siteDist_comm] at h₂
    rw [D.siteDist_comm _ v, D.siteDist_comm _ x] at h
    linarith
  have hmin (c : LBond D.toSeqDom) : ∃ d : ℝ, 0 ≤ d ∧
      (∀ x ∉ A, D.lbondCentre c ∈ A → d ≤ D.siteDist x (D.lbondCentre c)) ∧
      (D.lbondCentre c ∈ A → ∃ z ∈ Z, D.siteDist z (D.lbondCentre c) ≤ d + 4) := by
    by_cases hc : D.lbondCentre c ∈ A
    swap
    · exact ⟨0, le_rfl, fun _ _ h ↦ (hc h).elim, fun h ↦ (hc h).elim⟩
    obtain ⟨x, hx, hxm⟩ := (Aᶜ : Finset _).exists_min_image
      (fun x ↦ D.siteDist x (D.lbondCentre c)) ⟨x₀, Finset.mem_compl.2 hx₀⟩
    exact ⟨_, D.siteDist_nonneg _ _, fun x' hx' _ ↦ hxm x' (Finset.mem_compl.2 hx'),
      fun _ ↦ hne c hc (Finset.mem_compl.1 hx)⟩
  choose d hd₀ hd hdz using hmin
  refine ⟨d, hd₀, fun x hx c hc ↦ hd c x hx hc, fun {δ ρ} hδ hRM hr s hs hsρ ↦ ?_⟩
  calc ∑ c ∈ s, Real.exp (-(δ * d c)) ≤ ∑ c ∈ s, ∑ z ∈ Z,
        Real.exp (4 * δ) * Real.exp (-(δ * D.siteDist z (D.lbondCentre c))) := by
        refine Finset.sum_le_sum fun c hc ↦ ?_
        obtain ⟨z, hz, hzc⟩ := hdz c (hs c hc)
        refine le_trans ?_ (Finset.single_le_sum (f := fun z ↦ Real.exp (4 * δ) *
          Real.exp (-(δ * D.siteDist z (D.lbondCentre c)))) (fun _ _ ↦ by positivity) hz)
        rw [← Real.exp_add]
        exact Real.exp_le_exp.2 (by nlinarith)
    _ = ∑ z ∈ Z, Real.exp (4 * δ) *
        ∑ c ∈ s, Real.exp (-(δ * D.siteDist z (D.lbondCentre c))) := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun z _ ↦ (Finset.mul_sum ..).symm
    _ ≤ ∑ z ∈ Z, Real.exp (4 * δ) *
        (8 * summationC1 S.L (1 / 2) δ * Real.exp (-(δ * ρ / 2))) :=
        Finset.sum_le_sum fun z hz ↦ mul_le_mul_of_nonneg_left
          (D.sum_exp_siteDist_lbondCentre_le hδ hRM hr (hZ hz) fun c hc ↦ hsρ c hc z hz)
          (Real.exp_nonneg _)
    _ = _ := by
        rw [Finset.sum_const, nsmul_eq_mul]
        ring

end CoreLean.WilsonLoop.DomainSeq
