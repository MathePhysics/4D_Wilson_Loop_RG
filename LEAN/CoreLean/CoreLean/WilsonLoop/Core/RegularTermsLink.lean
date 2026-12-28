module

public import CoreLean.InteriorLocal
public import CoreLean.StepGridCov
public import CoreLean.StepPermCov
public import CoreLean.WilsonLoop.Core.RegularSumCovariant
public import CoreLean.WilsonLoop.Core.OldTermsLink
public import CoreLean.WilsonLoop.Core.PairSpaceEquality
public import CoreLean.WilsonLoop.Core.RangedTransport

@[expose] public section

/-!
# The regular terms of a density as upstream's regular terms

A family of regular terms of `def:regular-terms` of the Core on our spaces of pairs (`RegularFamily.IsRegular`) gives a family of upstream's
`RetainedSmallField.RegularTerms` on the sets of the torus of a sequence of domains. This file has the transports of the pairs, of the domains, and of the
points of the lattices.

## Main statements

* `CoreLean.WilsonLoop.exists_regularTerms`: the regular terms of a density are upstream's regular terms.
* `CoreLean.WilsonLoop.localRegularTerms`, `sumCovariant_regularTermFamily`: the clauses one domain at a time, and the covariance of the sums.
* `CoreLean.WilsonLoop.pairOnEquiv_symm_translatePair`, `pairOnEquiv_symm_permutePair`: upstream's transports of a pair are ours.
* `CoreLean.WilsonLoop.DomainSeq.image_add_toTorus`, `image_applyT_toTorus`: the images of a closed union of cells.
* `CoreLean.WilsonLoop.DomainSeq.fitsHalfTorus_of_smallLift`: the smallness of a set in the covering space.

## References

* Core `def:regular-terms`, `def:grid-maps`.
-/

open Finset

open scoped Matrix.Norms.L2Operator Pointwise

noncomputable section

namespace CoreLean

namespace WilsonLoop

open Lattices SeqDom SequenceAverages RetainedSmallField SupportCont RetainedVariational

variable {N : ℕ} [NeZero N]

/-! ### The transports of the pairs -/

section Pairs

variable {n : ℕ} [NeZero n] {S' : SeqDom} {h : n = SequenceAverages.N0 S'} {X Y : Finset (Site n)} {X' : Set (Tor (ellT S'.L S'.mT))}

/-- **Upstream's translate of a pair is ours** (Core, `def:regular-terms`(v)). -/
theorem pairOnEquiv_symm_translatePair (hX : fineSet S' X' = Site.cast h '' (X : Set (Site n))) (t : Site n)
    (hY : fineSet S' ((fun z ↦ z + S'.ef (t.cast h)) '' X') = Site.cast h '' (Y : Set (Site n))) (hYX : Y = t +ᵥ X)
    (q : RetainedSmallField.PairOn (N := N) S' X') :
    (pairOnEquiv hY).symm (translatePair S' (t.cast h) q) = ((pairOnEquiv hX).symm q).translate t hYX := by
  have key : ∀ b : bondsIn Y, ∃ (hb : (b.1.1, -t + b.1.2) ∈ bondsIn X)
      (hb' : (b.1.1, (-t + b.1.2).cast h + t.cast h) ∈ supportBondSet S' (fineSet S' ((fun z ↦ z + S'.ef (t.cast h)) '' X'))),
      bondsInEquivOfEq hY b = ⟨(b.1.1, (-t + b.1.2).cast h + t.cast h), hb'⟩ := by
    intro b
    have e : (-t + b.1.2).cast h + t.cast h = b.1.2.cast h := by
      rw [← Site.cast_add, neg_add_eq_sub, sub_add_cancel]
    refine ⟨mem_bondsIn_vadd.1 (hYX ▸ b.2), ?_, ?_⟩
    · rw [e]; exact (bondsInEquivOfEq hY b).2
    · exact Subtype.ext (Prod.ext rfl e.symm)
  refine PairOn.ext (funext fun b ↦ ?_) (funext fun b ↦ ?_)
  · obtain ⟨hb, hb', e⟩ := key b
    rw [pairOnEquiv_symm_U, e, PairOn.translate_U, pairOnEquiv_symm_U]
    exact (WalkFamilies.translatePair_apply (t.cast h) q (bondsInEquivOfEq hX ⟨_, hb⟩).2 hb').1
  · obtain ⟨hb, hb', e⟩ := key b
    rw [pairOnEquiv_symm_J, e, PairOn.translate_J, pairOnEquiv_symm_J]
    exact (WalkFamilies.translatePair_apply (t.cast h) q (bondsInEquivOfEq hX ⟨_, hb⟩).2 hb').2

/-- The transport of a pair whose configuration is the restriction of `V` has the restriction of the transport of `V`. -/
theorem PairOn.transport_U_eq {l : LatticeSymm n} (hY : Y = X.image l.site) {q : PairOn N X} {V : Config N n} (hV : ∀ b, q.U b = V b.1.1 b.1.2) (b : bondsIn Y) :
    (q.transport l hY).U b = l.moveConfig V b.1.1 b.1.2 := by
  rw [PairOn.transport_U, hV]
  rfl

/-- The translate of a pair whose configuration is the restriction of `V` has the restriction of the translate of `V`. -/
theorem PairOn.translate_U_eq {t : Site n} (hY : Y = t +ᵥ X) {q : PairOn N X} {V : Config N n} (hV : ∀ b, q.U b = V b.1.1 b.1.2) (b : bondsIn Y) :
    (q.translate t hY).U b = (LatticeSymm.translation t).moveConfig V b.1.1 b.1.2 := by
  rw [← PairOn.transport_translation]
  exact PairOn.transport_U_eq _ hV b

/-- A permutation of the coordinates of upstream on the transported sites. -/
theorem cast_coordPerm_site (P : SignedPerm) (hP : ∀ μ, P.neg μ = false) (x : Site n) :
    ((LatticeSymm.coordPerm P.σ).site x).cast h = P.apply (x.cast h) := by
  subst h
  funext ν
  rw [WalkFamilies.apply_pos P hP]
  simp [LatticeSymm.site, LatticeSymm.signedPerm, LatticeSymm.eps]

/-- **Upstream's transport of a pair along a permutation of the coordinates is ours** (Core, `def:regular-terms`(vi), `def:grid-maps`(iii)). -/
theorem pairOnEquiv_symm_permutePair (hX : fineSet S' X' = Site.cast h '' (X : Set (Site n))) (P : SignedPerm) (hP : ∀ μ, P.neg μ = false)
    (hY : fineSet S' (P.applyT '' X') = Site.cast h '' (Y : Set (Site n))) (hYX : Y = X.image (LatticeSymm.coordPerm P.σ).site)
    (q : RetainedSmallField.PairOn (N := N) S' X') :
    (pairOnEquiv hY).symm (permutePair S' P q) = ((pairOnEquiv hX).symm q).transport (.coordPerm P.σ) hYX := by
  have key : ∀ b : bondsIn Y, ∃ hb' : (P.σ (PairOn.preBondIn (.coordPerm P.σ) hYX b).1.1, P.apply ((PairOn.preBondIn (.coordPerm P.σ) hYX b).1.2.cast h)) ∈
        supportBondSet S' (fineSet S' (P.applyT '' X')),
      bondsInEquivOfEq hY b = ⟨(P.σ (PairOn.preBondIn (.coordPerm P.σ) hYX b).1.1, P.apply ((PairOn.preBondIn (.coordPerm P.σ) hYX b).1.2.cast h)), hb'⟩ := by
    intro b
    have e1 : P.σ (PairOn.preBondIn (.coordPerm P.σ) hYX b).1.1 = b.1.1 := P.σ.apply_symm_apply _
    have e2 : P.apply ((PairOn.preBondIn (.coordPerm P.σ) hYX b).1.2.cast h) = b.1.2.cast h := by
      rw [← cast_coordPerm_site P hP]
      exact congrArg (Site.cast h) ((LatticeSymm.coordPerm P.σ).site_invSite b.1.2)
    refine ⟨?_, ?_⟩
    · rw [e1, e2]; exact (bondsInEquivOfEq hY b).2
    · exact Subtype.ext (Prod.ext e1.symm e2.symm)
  refine PairOn.ext (funext fun b ↦ ?_) (funext fun b ↦ ?_)
  · obtain ⟨hb', e⟩ := key b
    rw [pairOnEquiv_symm_U, e]
    exact (WalkFamilies.permutePair_apply S' P hP q (bondsInEquivOfEq hX (PairOn.preBondIn (.coordPerm P.σ) hYX b)).2 hb').1
  · obtain ⟨hb', e⟩ := key b
    rw [pairOnEquiv_symm_J, e]
    exact (WalkFamilies.permutePair_apply S' P hP q (bondsInEquivOfEq hX (PairOn.preBondIn (.coordPerm P.σ) hYX b)).2 hb').2

end Pairs

/-! ### The images of the domains -/

/-- A symmetry of the lattice maps the neighbours of a point to the neighbours of its image. -/
theorem LatticeSymm.site_wallNbr {n : ℕ} (h : LatticeSymm n) (a : Site n) (μ : Fin 4) (s : Bool) :
    h.site (wallNbr (ZMod n) a (μ, s)) = wallNbr (ZMod n) (h.site a) (h.perm μ, if h.sign μ then s else !s) := by
  have hsingle : ∀ (ν : Fin 4), h.eps ν * (Pi.single μ (1 : ZMod n) : Site n) ν = (Pi.single (h.perm μ) (h.eps μ) : Site n) (h.perm ν) := by
    intro ν
    by_cases hν : ν = μ
    · subst hν; simp
    · rw [Pi.single_eq_of_ne hν, Pi.single_eq_of_ne (h.perm.injective.ne hν), mul_zero]
  have hneg : ∀ (ν : Fin 4) (z : ZMod n), (Pi.single ν (-z) : Site n) = -Pi.single ν z := fun ν z ↦ Pi.single_neg (f := fun _ : Fin 4 ↦ ZMod n) ν z
  funext ν
  obtain ⟨ν, rfl⟩ := h.perm.surjective ν
  cases hs : h.sign μ
  · have he : h.eps μ = -1 := by simp [LatticeSymm.eps, hs]
    cases s <;> simp only [wallNbr, LatticeSymm.site_apply_perm, Pi.add_apply, Pi.sub_apply, mul_add, mul_sub, hsingle, he, Bool.not_true, Bool.not_false,
      if_true, if_false, Bool.false_eq_true, hneg, Pi.neg_apply] <;> ring
  · have he : h.eps μ = 1 := by simp [LatticeSymm.eps, hs]
    cases s <;> simp only [wallNbr, LatticeSymm.site_apply_perm, Pi.add_apply, Pi.sub_apply, mul_add, mul_sub, hsingle, he,
      if_true, if_false, Bool.false_eq_true] <;> ring

/-- **A symmetry of the lattice of the cubes is a map of the cubes** (`CubeMap`): it is injective and preserves the walls. -/
theorem LatticeSymm.cubeMap {n : ℕ} [NeZero n] (h : LatticeSymm n) : CubeMap h.site univ where
  inj := h.site_injective.injOn
  adj a _ b _ := by
    have key : ∀ a b : Site n, (wallGraph (ZMod n)).Adj a b → (wallGraph (ZMod n)).Adj (h.site a) (h.site b) := by
      rintro a _ ⟨hab, ⟨μ, s⟩, rfl⟩
      exact ⟨h.site_injective.ne hab, _, h.site_wallNbr a μ s⟩
    refine ⟨?_, key a b⟩
    rintro ⟨hab, ⟨ν, s⟩, hb⟩
    obtain ⟨μ, rfl⟩ := h.perm.surjective ν
    refine ⟨fun e ↦ hab (e ▸ rfl), (μ, if h.sign μ then s else !s), h.site_injective ?_⟩
    rw [hb, h.site_wallNbr]
    cases h.sign μ <;> simp

namespace DomainSeq

variable {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R] (D : DomainSeq S e he R)

include D in
/-- The embedding of the fine sites is additive. -/
theorem emb_add (x y : Site S.size) : S.emb (x + y) = S.emb x + S.emb y := by
  have h := SFBounds.ef_add D.toSeqDom (x.cast D.size_eq_N0) (y.cast D.size_eq_N0)
  rw [← Site.cast_add, D.ef_eq_emb, D.ef_eq_emb, D.ef_eq_emb, Site.cast_symm_cast, Site.cast_symm_cast, Site.cast_symm_cast] at h
  exact h

include D in
/-- **The translate of a closed union of cells.** -/
theorem image_add_toTorus (t : Site S.size) (X : Finset (Site S.size)) :
    (fun z ↦ z + S.emb t) '' S.toTorus X = S.toTorus (t +ᵥ X) := by
  ext w
  simp only [Set.mem_image, Scales.mem_toTorus, Finset.mem_vadd_finset]
  constructor
  · rintro ⟨z, ⟨x, hx, hz⟩, rfl⟩
    refine ⟨t + x, ⟨x, hx, rfl⟩, ?_⟩
    rw [Δ, mem_cell] at hz ⊢
    rwa [D.emb_add, add_comm (S.emb t), add_sub_add_right_eq_sub]
  · rintro ⟨_, ⟨x, hx, rfl⟩, hw⟩
    refine ⟨w - S.emb t, ⟨x, hx, ?_⟩, sub_add_cancel _ _⟩
    rw [Δ, mem_cell] at hw ⊢
    rwa [vadd_eq_add, D.emb_add, add_comm (S.emb t), ← sub_sub, sub_right_comm] at hw

include D in
/-- A permutation of the coordinates of the torus at the fine sites. -/
theorem applyT_emb (P : SignedPerm) (hP : ∀ μ, P.neg μ = false) (x : Site S.size) :
    P.applyT (S.emb x) = S.emb ((LatticeSymm.coordPerm P.σ).site x) := by
  have h := WalkFamilies.ef_perm D.toSeqDom P (x.cast D.size_eq_N0)
  rw [← cast_coordPerm_site P hP, D.ef_eq_emb, D.ef_eq_emb, Site.cast_symm_cast, Site.cast_symm_cast] at h
  exact h.symm

include D in
/-- **The image of a closed union of cells under a permutation of the coordinates.** -/
theorem image_applyT_toTorus (P : SignedPerm) (hP : ∀ μ, P.neg μ = false) (X : Finset (Site S.size)) :
    P.applyT '' S.toTorus X = S.toTorus (X.image (LatticeSymm.coordPerm P.σ).site) := by
  have hemb := D.applyT_emb P hP
  have hsurj : Function.Surjective (P.applyT (p := ellT S.L S.mT)) := fun w ↦
    ⟨fun μ ↦ w (P.σ μ), funext fun ν ↦ by rw [WalkFamilies.applyT_pos P hP, Equiv.apply_symm_apply]⟩
  ext w
  simp only [Set.mem_image, Scales.mem_toTorus, Finset.mem_image]
  constructor
  · rintro ⟨z, ⟨x, hx, hz⟩, rfl⟩
    refine ⟨_, ⟨x, hx, rfl⟩, ?_⟩
    rw [Δ, mem_cell, ← dist_eq_norm] at hz ⊢
    rwa [← hemb, WalkFamilies.dist_applyT P hP]
  · rintro ⟨_, ⟨x, hx, rfl⟩, hw⟩
    obtain ⟨z, rfl⟩ := hsurj w
    refine ⟨z, ⟨x, hx, ?_⟩, rfl⟩
    rw [Δ, mem_cell, ← dist_eq_norm] at hw ⊢
    rwa [← hemb, WalkFamilies.dist_applyT P hP] at hw

/-- **A closed union of cubes which has a lift in a cube of a side of less than half the period fits in half the torus** (Core,
`def:regular-terms`(v)). -/
theorem fitsHalfTorus_of_smallLift {j : ℕ} {X : Finset (Site S.size)} (hX : X.Nonempty)
    (hU : IsCubeUnion D.toSeqDom (gridSide D.toSeqDom (D.toSeqDom.L ^ D.toSeqDom.mM) j) (S.toTorus X))
    (h : SmallLift D.toSeqDom (S.toTorus X)) : FitsHalfTorus X := by
  obtain ⟨c, s, hs, hsub⟩ := h
  have ha : 0 < eta S.L S.k := eta_pos S.L_pos
  have hell : ellT S.L S.mT = (S.size : ℝ) * eta S.L S.k := ellT_eq_N S.L_pos rfl
  have hs' : s < (S.size : ℝ) * eta S.L S.k / 2 := by rw [← hell]; exact hs
  have hcast : ∀ (n' : ℕ) (h : S.size = n') (y : Site S.size) (μ : Fin 4) (m : ℤ), (m : ZMod n') = y.cast h μ → (m : ZMod S.size) = y μ := by
    rintro _ rfl y μ m h; exact h
  -- the lifts of the sites, with a margin of half the spacing
  have key : ∀ y ∈ X, ∀ μ, ∃ m : ℤ, (m : ZMod S.size) = y μ ∧ c μ + eta S.L S.k / 2 ≤ m * eta S.L S.k ∧ m * eta S.L S.k + eta S.L S.k / 2 ≤ c μ + s :=
    fun y hy μ ↦ by
      obtain ⟨m, h1, h2, h3⟩ := WalkFamilies.exists_lift_margin D.toSeqDom hU hs hsub (x := y.cast D.size_eq_N0)
        (by rw [D.ef_eq_emb, Site.cast_symm_cast]; exact Scales.emb_mem_toTorus.2 hy) μ
      exact ⟨m, hcast _ _ y μ m h1, h2, h3⟩
  have hs1 : 1 ≤ s / eta S.L S.k := by
    obtain ⟨y, hy⟩ := hX
    obtain ⟨m, -, h2, h3⟩ := key y hy 0
    rw [le_div_iff₀ ha]
    linarith only [h2, h3]
  refine ⟨fun μ ↦ ((⌈c μ / eta S.L S.k + 1 / 2⌉ : ℤ) : ZMod S.size), ⌊s / eta S.L S.k - 1⌋₊, ?_, fun y hy μ ↦ ?_⟩
  · have h1 : (⌊s / eta S.L S.k - 1⌋₊ : ℝ) ≤ s / eta S.L S.k - 1 := Nat.floor_le (sub_nonneg.2 hs1)
    have h2 : s / eta S.L S.k < (S.size : ℝ) / 2 := by
      rw [div_lt_iff₀ ha]; linarith only [hs']
    have h3 : (2 : ℝ) * ((⌊s / eta S.L S.k - 1⌋₊ : ℝ) + 1) < S.size := by linarith only [h1, h2]
    exact_mod_cast h3
  · obtain ⟨m, hm, h2, h3⟩ := key y hy μ
    have h1 : c μ / eta S.L S.k + 1 / 2 ≤ m := by
      rw [div_add' _ _ _ ha.ne', div_le_iff₀ ha]; linarith only [h2]
    have h4 : (m : ℝ) ≤ c μ / eta S.L S.k + s / eta S.L S.k - 1 / 2 := by
      rw [← add_div, div_sub' ha.ne', le_div_iff₀ ha]; linarith only [h3]
    have h5 : 0 ≤ m - ⌈c μ / eta S.L S.k + 1 / 2⌉ := sub_nonneg.2 (Int.ceil_le.2 h1)
    have h6 : ((y - fun μ ↦ ((⌈c μ / eta S.L S.k + 1 / 2⌉ : ℤ) : ZMod S.size)) μ) = ((m - ⌈c μ / eta S.L S.k + 1 / 2⌉ : ℤ) : ZMod S.size) := by
      rw [Pi.sub_apply, ← hm, Int.cast_sub]
    obtain ⟨q, hq⟩ := Int.eq_ofNat_of_zero_le h5
    have h7 : ((q : ℤ) : ℝ) = (m : ℝ) - (⌈c μ / eta S.L S.k + 1 / 2⌉ : ℝ) := by rw [← Int.cast_sub, hq]
    rw [h6, hq, Int.cast_natCast, ZMod.val_natCast]
    refine (Nat.mod_le _ _).trans (Nat.le_floor ?_)
    have h8 := Int.le_ceil (c μ / eta S.L S.k + 1 / 2)
    rw [Int.cast_natCast] at h7
    linarith only [h7, h8, h4]

end DomainSeq

/-! ### Holomorphy -/

omit [NeZero N] in
/-- **Holomorphy near a set of our pairs is upstream's holomorphy on the pairs** (Core, `def:regular-terms`(i)): the ambient coordinates are the same up to
the bijection of the bonds. -/
theorem PairOn.HolomorphicNear.holomorphicOnPairs {G : GaugeGroup N} {n : ℕ} [NeZero n] {S' : SeqDom} {h : n = SequenceAverages.N0 S'} {X : Finset (Site n)}
    {X' : Set (Tor (ellT S'.L S'.mT))} (hX : fineSet S' X' = Site.cast h '' (X : Set (Site n))) {𝔘 : Set (PairOn N X)} {f : PairOn N X → ℂ}
    (hf : PairOn.HolomorphicNear G 𝔘 f) {𝔇 : Set (RetainedSmallField.PairOn (N := N) S' X')} (hD : ∀ q ∈ 𝔇, (pairOnEquiv hX).symm q ∈ 𝔘)
    (hM : 𝔇 ⊆ PairManifold S' G X') : HolomorphicOnPairs S' G (fun q ↦ f ((pairOnEquiv hX).symm q)) 𝔇 := by
  obtain ⟨O, hO, hDO, hloc⟩ := hf
  set Φ : PairCoords (N := N) S' X' → PairOn.Ambient N X := fun y ↦ (fun b ↦ y.1 (bondsInEquivOfEq hX b), fun b ↦ y.2 (bondsInEquivOfEq hX b)) with hΦ
  have hΦd : Differentiable ℂ Φ :=
    (differentiable_pi.2 fun b ↦ differentiable_pi.1 differentiable_fst (bondsInEquivOfEq hX b)).prodMk
      (differentiable_pi.2 fun b ↦ differentiable_pi.1 differentiable_snd (bondsInEquivOfEq hX b))
  have hΦe : ∀ q : RetainedSmallField.PairOn (N := N) S' X', Φ (pairCoords S' q) = ((pairOnEquiv hX).symm q).toAmbient := fun _ ↦ rfl
  have hman : ∀ q ∈ PairManifold S' G X', ((pairOnEquiv hX).symm q).MemComplexified G := fun q hq b ↦ hq (bondsInEquivOfEq hX b)
  refine holomorphicOnPairs_of_forall_exists_differentiableOn fun q hq ↦ ?_
  have hqO : ((pairOnEquiv hX).symm q).toAmbient ∈ O := hDO ⟨_, hD q hq, rfl⟩
  obtain ⟨V, hV, H, hH, hfH⟩ := hloc _ (hman q (hM hq)) hqO
  refine ⟨Φ ⁻¹' (V ∩ O), hΦd.continuous.continuousAt.preimage_mem_nhds (Filter.inter_mem hV (hO.mem_nhds hqO)), H ∘ Φ,
    (hH.mono Set.inter_subset_left).comp hΦd.differentiableOn (Set.mapsTo_preimage _ _), fun q' hq' hq'V ↦ ?_⟩
  exact hfH _ (hman q' hq') hq'V.1 hq'V.2

/-! ### The family of a density -/

section Family

open CubeGrid

variable {C : CubeSystem} {he : C.eM ≤ C.mT} {R : ℕ} [NeZero R] (D : DomainSeq C.toScales C.eM he R) {j : ℕ} (hj : j + 1 ≤ C.k)
  (E : (j : ℕ) → (hj : j ≤ C.k) → RegularFamily N (C.pi j hj) (C.cells j hj))

variable {D} in
omit [NeZero N] in
/-- A domain of `𝐃_{j+1}` with a point of `T^{(j+1)}` in it is the closed union of the cells of a connected union of cubes, and the point is the centre of a
cell in it. -/
theorem exists_domain_point {X' : Set (Tor (ellT C.L C.mT))} (h : IsLocDomain D.toSeqDom (j + 1) X') {z : Tor (ellT C.L C.mT)}
    (hz : z ∈ D.toSeqDom.TL (j + 1) ∩ X') :
    ∃ F : Finset (C.pi (j + 1) hj).Idx, Cubes.IsConn F ∧ X' = C.toTorus ((C.pi (j + 1) hj).unionSites F) ∧
      ∃ c ∈ (C.cells (j + 1) hj).pointsIn ((C.pi (j + 1) hj).unionSites F), z = C.emb ((C.cells (j + 1) hj).centre c) := by
  obtain ⟨F, hF, rfl⟩ := (D.isLocDomain_iff hj).1 h
  obtain ⟨c, rfl⟩ := (Scales.mem_lat_iff_exists_centre C.toScales (hj.trans (Nat.le_add_left _ _))).1 hz.1
  have hzF := Scales.emb_mem_toTorus.1 hz.2
  have hF0 : F ≠ ∅ := by
    rintro rfl
    rw [unionSites_empty] at hzF
    exact absurd hzF (notMem_empty _)
  exact ⟨F, hF.resolve_left hF0, rfl, c, mem_pointsIn.2 hzF, rfl⟩

omit [NeZero N] in
/-- The value of the family on the torus at a domain and the centre of a cell. -/
theorem regularTermFamily_apply {X' : Set (Tor (ellT C.L C.mT))} {F : Finset (C.pi (j + 1) hj).Idx} (hF : Cubes.IsConn F)
    (hX' : X' = C.toTorus ((C.pi (j + 1) hj).unionSites F))
    (h : fineSet D.toSeqDom X' = Site.cast D.size_eq_N0 '' ((C.pi (j + 1) hj).unionSites F : Set (Site C.size)))
    (q : RetainedSmallField.PairOn (N := N) D.toSeqDom X') (c : (C.cells (j + 1) hj).Idx) {z : Tor (ellT C.L C.mT)}
    (hz : z = C.emb ((C.cells (j + 1) hj).centre c)) :
    regularTermFamily D E (j + 1) X' q z = E (j + 1) hj F ((pairOnEquiv h).symm q) c := by
  subst hX' hz
  have h1 : regularTermFamily D E (j + 1) = C.domainTerm D hj fun F q z ↦
      Function.extend (fun c ↦ C.emb ((C.cells (j + 1) hj).centre c)) (E (j + 1) hj F q) 0 z := dite_eq_left hj
  have hinj : Function.Injective fun c ↦ C.emb ((C.cells (j + 1) hj).centre c) := Scales.emb_injective.comp centre_injective
  rw [h1, CubeSystem.domainTerm_toTorus_unionSites (Or.inr hF), hinj.extend_apply]

variable {G : GaugeGroup N} {hG : G.LieInput} {Q : PairSetting hG D.toSeqDom} {α₀ α₁ E₀ κ : ℝ} {𝔘 : PairSets N (C.pi (j + 1) hj)}

/-- **The covariance of the family on the torus under a translation**, at one pair, if the family of the density is covariant at the pair (Core, `def:regular-terms`(v),
`def:derived-terms`(v)). -/
theorem regularTermFamily_translate {t : Site (SequenceAverages.N0 D.toSeqDom)}
    (ht : Blocks.InLat D.toSeqDom.L (D.toSeqDom.mM + (j + 1)) t) {F : Finset (C.pi (j + 1) hj).Idx} (hF : Cubes.IsConn F)
    (hs : SmallLift D.toSeqDom (C.toTorus ((C.pi (j + 1) hj).unionSites F))) {c : (C.cells (j + 1) hj).Idx}
    (hc : c ∈ (C.cells (j + 1) hj).pointsIn ((C.pi (j + 1) hj).unionSites F))
    {z : Tor (ellT D.toSeqDom.L D.toSeqDom.mT)} (hzc : z = C.emb ((C.cells (j + 1) hj).centre c)) (hz : z ∈ D.toSeqDom.TL (j + 1))
    {q : RetainedSmallField.PairOn (N := N) D.toSeqDom (C.toTorus ((C.pi (j + 1) hj).unionSites F))}
    (H : FitsHalfTorus ((C.pi (j + 1) hj).unionSites F) → ∀ (u : (C.pi (j + 1) hj).Idx) (c' : (C.cells (j + 1) hj).Idx), ((C.pi (j + 1) hj).centre u).cast D.size_eq_N0 = t →
      (C.cells (j + 1) hj).centre c' = (C.pi (j + 1) hj).centre u + (C.cells (j + 1) hj).centre c →
      (fun z ↦ z + D.toSeqDom.ef t) '' C.toTorus ((C.pi (j + 1) hj).unionSites F) = C.toTorus ((C.pi (j + 1) hj).unionSites (u +ᵥ F)) →
      ∀ h : fineSet D.toSeqDom ((fun z ↦ z + D.toSeqDom.ef t) '' C.toTorus ((C.pi (j + 1) hj).unionSites F)) =
        Site.cast D.size_eq_N0 '' ((C.pi (j + 1) hj).unionSites (u +ᵥ F) : Set (Site C.size)),
        (pairOnEquiv h).symm (translatePair D.toSeqDom t q) =
          ((pairOnEquiv (D.ef_preimage_toTorus _)).symm q).translate ((C.pi (j + 1) hj).centre u) ((C.pi (j + 1) hj).unionSites_vadd u F) →
        E (j + 1) hj (u +ᵥ F) (((pairOnEquiv (D.ef_preimage_toTorus _)).symm q).translate ((C.pi (j + 1) hj).centre u) ((C.pi (j + 1) hj).unionSites_vadd u F)) c' =
          E (j + 1) hj F ((pairOnEquiv (D.ef_preimage_toTorus _)).symm q) c) :
    regularTermFamily D E (j + 1) _ (translatePair D.toSeqDom t q) (z + D.toSeqDom.ef t) = regularTermFamily D E (j + 1) _ q z := by
  subst hzc
  obtain ⟨u, rfl⟩ : ∃ u : (C.pi (j + 1) hj).Idx, ((C.pi (j + 1) hj).centre u).cast D.size_eq_N0 = t := by
    have h1 : D.toSeqDom.ef t ∈ T D.toSeqDom.L D.toSeqDom.k D.toSeqDom.mT (D.toSeqDom.mM + (j + 1)) :=
      SeqDom.ef_mem_TL_of D.toSeqDom ht
    have h2 : C.emb (t.cast D.size_eq_N0.symm) ∈ T C.L C.k C.mT (C.eM + (j + 1)) := Set.mem_of_eq_of_mem (D.ef_eq_emb t).symm h1
    have h3 : Blocks.InLat C.L (C.eM + (j + 1)) (t.cast D.size_eq_N0.symm) := Scales.emb_mem_T_iff.1 h2
    refine ⟨(C.pi (j + 1) hj).cubeOf (t.cast D.size_eq_N0.symm), ?_⟩
    rw [(centre_cubeOf_eq_self_iff (g := C.pi (j + 1) hj)).2 h3, Site.cast_cast_symm]
  have ht' : D.toSeqDom.ef (((C.pi (j + 1) hj).centre u).cast D.size_eq_N0) = C.emb ((C.pi (j + 1) hj).centre u) := by
    rw [D.ef_eq_emb, Site.cast_symm_cast]
  have hset : ∀ w : Tor (ellT C.L C.mT), w = C.emb ((C.pi (j + 1) hj).centre u) →
      (fun z ↦ z + w) '' C.toTorus ((C.pi (j + 1) hj).unionSites F) = C.toTorus ((C.pi (j + 1) hj).unionSites (u +ᵥ F)) := by
    rintro _ rfl
    rw [D.image_add_toTorus, unionSites_vadd]
  have hset := hset _ ht'
  have hfs := (congrArg (fineSet D.toSeqDom) hset).trans (D.ef_preimage_toTorus _)
  have hconn : Cubes.IsConn (u +ᵥ F) := by
    rw [← LatticeSymm.image_translation_site]
    exact ((LatticeSymm.translation u).cubeMap.isConn_image (subset_univ F)).2 hF
  -- the translate of the point
  have hTL : C.emb ((C.pi (j + 1) hj).centre u + (C.cells (j + 1) hj).centre c) ∈ T C.L C.k C.mT (j + 1) := by
    have h1 : C.emb ((C.pi (j + 1) hj).centre u) ∈ T C.L C.k C.mT (j + 1) := by
      refine Scales.emb_mem_T_iff.2 fun μ ↦ ?_
      obtain ⟨r, hr⟩ := isMul_centre (g := C.pi (j + 1) hj) u μ
      refine ⟨C.L ^ C.eM * r, hr.trans ?_⟩
      rw [show (C.pi (j + 1) hj).side = C.L ^ (C.eM + (j + 1)) from rfl, pow_add]
      push_cast
      ring
    rw [D.emb_add]
    exact add_mem_TL D.toSeqDom h1 hz
  have hc' := (centre_cubeOf_eq_self_iff (g := C.cells (j + 1) hj)).2 (Scales.emb_mem_T_iff.1 hTL)
  have hz' : ∀ w : Tor (ellT C.L C.mT), w = C.emb ((C.pi (j + 1) hj).centre u) → C.emb ((C.cells (j + 1) hj).centre c) + w =
      C.emb ((C.cells (j + 1) hj).centre ((C.cells (j + 1) hj).cubeOf ((C.pi (j + 1) hj).centre u + (C.cells (j + 1) hj).centre c))) := by
    rintro _ rfl
    rw [hc', D.emb_add, add_comm]
  have e := pairOnEquiv_symm_translatePair (D.ef_preimage_toTorus _) ((C.pi (j + 1) hj).centre u) hfs ((C.pi (j + 1) hj).unionSites_vadd u F) q
  refine (regularTermFamily_apply D hj E hconn hset hfs _ _ (hz' _ ht')).trans
    (Eq.trans ?_ (regularTermFamily_apply D hj E hF rfl (D.ef_preimage_toTorus _) q c rfl).symm)
  refine (congrArg (fun q ↦ E (j + 1) hj (u +ᵥ F) q _) e).trans ?_
  exact H (D.fitsHalfTorus_of_smallLift ⟨_, CubeGrid.mem_pointsIn.1 hc⟩
    ((D.isLocDomain_iff hj).2 ⟨F, .inr hF, rfl⟩).isCubeUnion hs) u _ rfl hc' hset hfs e

/-- **The covariance of the family on the torus under a permutation of the coordinates**, at one pair, if the family of the density is covariant at the pair
(Core, `def:regular-terms`(vi), `def:derived-terms`(vi)). -/
theorem regularTermFamily_permute (P : SignedPerm) (hP : ∀ μ, P.neg μ = false)
    {F : Finset (C.pi (j + 1) hj).Idx} (hF : Cubes.IsConn F) {c : (C.cells (j + 1) hj).Idx}
    {z : Tor (ellT D.toSeqDom.L D.toSeqDom.mT)} (hzc : z = C.emb ((C.cells (j + 1) hj).centre c)) (hz : z ∈ D.toSeqDom.TL (j + 1))
    {q : RetainedSmallField.PairOn (N := N) D.toSeqDom (C.toTorus ((C.pi (j + 1) hj).unionSites F))}
    (H : ∀ c' : (C.cells (j + 1) hj).Idx, (C.cells (j + 1) hj).centre c' = (LatticeSymm.coordPerm P.σ).site ((C.cells (j + 1) hj).centre c) →
      P.applyT '' C.toTorus ((C.pi (j + 1) hj).unionSites F) = C.toTorus ((C.pi (j + 1) hj).unionSites (F.image (LatticeSymm.coordPerm P.σ).site)) →
      ∀ h : fineSet D.toSeqDom (P.applyT '' C.toTorus ((C.pi (j + 1) hj).unionSites F)) =
        Site.cast D.size_eq_N0 '' ((C.pi (j + 1) hj).unionSites (F.image (LatticeSymm.coordPerm P.σ).site) : Set (Site C.size)),
        (∀ p : RetainedSmallField.PairOn (N := N) D.toSeqDom (C.toTorus ((C.pi (j + 1) hj).unionSites F)), (pairOnEquiv h).symm (permutePair D.toSeqDom P p) =
          ((pairOnEquiv (D.ef_preimage_toTorus _)).symm p).transport ((C.pi (j + 1) hj).liftSymm (.coordPerm P.σ)) ((C.pi (j + 1) hj).unionSites_image_site _ F)) →
        E (j + 1) hj (F.image (LatticeSymm.coordPerm P.σ).site)
            (((pairOnEquiv (D.ef_preimage_toTorus _)).symm q).transport ((C.pi (j + 1) hj).liftSymm (.coordPerm P.σ)) ((C.pi (j + 1) hj).unionSites_image_site _ F)) c' =
          E (j + 1) hj F ((pairOnEquiv (D.ef_preimage_toTorus _)).symm q) c) :
    regularTermFamily D E (j + 1) _ (permutePair D.toSeqDom P q) (P.applyT z) = regularTermFamily D E (j + 1) _ q z := by
  subst hzc
  have hlift : (C.pi (j + 1) hj).liftSymm (.coordPerm P.σ) = .coordPerm P.σ := liftSymm_signedPerm _ _
  have hsites : (C.pi (j + 1) hj).unionSites (F.image (LatticeSymm.coordPerm P.σ).site) =
      ((C.pi (j + 1) hj).unionSites F).image (LatticeSymm.coordPerm P.σ).site :=
    (unionSites_image_site _ F).trans (by rw [hlift])
  have hset : P.applyT '' C.toTorus ((C.pi (j + 1) hj).unionSites F) =
      C.toTorus ((C.pi (j + 1) hj).unionSites (F.image (LatticeSymm.coordPerm P.σ).site)) := by
    rw [D.image_applyT_toTorus P hP, hsites]
  have hfs := (congrArg (fineSet D.toSeqDom) hset).trans (D.ef_preimage_toTorus _)
  have hconn : Cubes.IsConn (F.image (LatticeSymm.coordPerm P.σ).site) :=
    ((LatticeSymm.coordPerm P.σ).cubeMap.isConn_image (subset_univ F)).2 hF
  have hTL : C.emb ((LatticeSymm.coordPerm P.σ).site ((C.cells (j + 1) hj).centre c)) ∈ T C.L C.k C.mT (j + 1) := by
    rw [← D.applyT_emb P hP]
    exact applyT_mem_TL D.toSeqDom P hz
  have hc' := (centre_cubeOf_eq_self_iff (g := C.cells (j + 1) hj)).2 (Scales.emb_mem_T_iff.1 hTL)
  have hz' : P.applyT (C.emb ((C.cells (j + 1) hj).centre c)) =
      C.emb ((C.cells (j + 1) hj).centre ((C.cells (j + 1) hj).cubeOf ((LatticeSymm.coordPerm P.σ).site ((C.cells (j + 1) hj).centre c)))) := by
    rw [hc', D.applyT_emb P hP]
  have htr : ∀ (h' : LatticeSymm C.size) (e : h' = .coordPerm P.σ)
      (hY : (C.pi (j + 1) hj).unionSites (F.image (LatticeSymm.coordPerm P.σ).site) = ((C.pi (j + 1) hj).unionSites F).image h'.site)
      (p : PairOn N ((C.pi (j + 1) hj).unionSites F)), p.transport (.coordPerm P.σ) hsites = p.transport h' hY := by
    rintro _ rfl _ _
    rfl
  have e := fun q => (pairOnEquiv_symm_permutePair (D.ef_preimage_toTorus ((C.pi (j + 1) hj).unionSites F)) P hP hfs hsites q).trans
    (htr _ hlift (unionSites_image_site _ F) _)
  refine (regularTermFamily_apply D hj E hconn hset hfs _ _ hz').trans
    (Eq.trans ?_ (regularTermFamily_apply D hj E hF rfl (D.ef_preimage_toTorus _) q c rfl).symm)
  refine (congrArg (fun q ↦ E (j + 1) hj (F.image (LatticeSymm.coordPerm P.σ).site) q _) (e q)).trans ?_
  exact H _ hc' hset hfs e

/-- **The clauses of upstream's regular terms, one domain at a time, for the family of a density** (Core, `def:regular-terms`(i)–(iii), (v), (vi)): if
upstream's pairs of the domains are pairs of the sets `𝔘` (`exists_mem_pairSpace_of_upstream` for our spaces), a family of regular terms on `𝔘` is one of
upstream. The clause (vii) follows from (i) and (iii) by Liouville's theorem (`interior_local_of_holo`). -/
def localRegularTerms (hle : G.carrier ≤ G.complexified) (hE : (E (j + 1) hj).IsRegular G 𝔘 E₀ κ)
    (h𝔘 : ∀ F, ∀ q ∈ pairSpace₂ Q (j + 1) (C.toTorus ((C.pi (j + 1) hj).unionSites F)) α₀ α₁,
      (pairOnEquiv (D.ef_preimage_toTorus ((C.pi (j + 1) hj).unionSites F))).symm q ∈ 𝔘 F) :
    LocalRegularTerms Q (j + 1) α₀ α₁ E₀ κ :=
  have h𝔘' : ∀ {X' : Set (Tor (ellT C.L C.mT))} {F : Finset (C.pi (j + 1) hj).Idx}, X' = C.toTorus ((C.pi (j + 1) hj).unionSites F) →
      ∀ (h : fineSet D.toSeqDom X' = Site.cast D.size_eq_N0 '' ((C.pi (j + 1) hj).unionSites F : Set (Site C.size))),
      ∀ q ∈ pairSpace₂ Q (j + 1) X' α₀ α₁, (pairOnEquiv h).symm q ∈ 𝔘 F := by
    rintro _ F rfl h q hq
    exact h𝔘 F q hq
  have holo : ∀ X, IsLocDomain D.toSeqDom (j + 1) X → ∀ z ∈ D.toSeqDom.TL (j + 1) ∩ X,
      HolomorphicOnPairs D.toSeqDom G (fun q ↦ regularTermFamily D E (j + 1) X q z) (pairSpace₂ Q (j + 1) X α₀ α₁) := by
    intro X hX z hz
    obtain ⟨F, hF, rfl, c, hc, rfl⟩ := exists_domain_point hj hX hz
    have h1 := (hE.holomorphicNear F (Cubes.mem_domains.2 hF) c hc).holomorphicOnPairs (D.ef_preimage_toTorus _) (h𝔘 F)
      fun q hq ↦ pairSpace₂_manifold hle hq
    exact (funext fun q ↦ regularTermFamily_apply D hj E hF rfl (D.ef_preimage_toTorus _) q c rfl) ▸ h1
  have bound : ∀ X, IsLocDomain D.toSeqDom (j + 1) X → ∀ z ∈ D.toSeqDom.TL (j + 1) ∩ X, ∀ q ∈ pairSpace₂ Q (j + 1) X α₀ α₁,
      ‖regularTermFamily D E (j + 1) X q z‖ ≤ E₀ * Real.exp (-κ * linearSize D.toSeqDom (j + 1) X) := by
    intro X hX z hz q hq
    obtain ⟨F, hF, rfl, c, hc, rfl⟩ := exists_domain_point hj hX hz
    have h1 : linearSize D.toSeqDom (j + 1) (C.toTorus ((C.pi (j + 1) hj).unionSites F)) = (C.pi (j + 1) hj).linSize F :=
      D.linearSize_toTorus_unionSites hj (Or.inr hF)
    rw [regularTermFamily_apply D hj E hF rfl (D.ef_preimage_toTorus _) q c rfl, h1]
    exact hE.norm_le F (Cubes.mem_domains.2 hF) c hc _ (h𝔘 F q hq)
  { E := regularTermFamily D E (j + 1)
    holo := holo
    gauge_inv := by
      intro X hX z hz q hq w hw
      obtain ⟨F, hF, rfl, c, hc, rfl⟩ := exists_domain_point hj hX hz
      rw [regularTermFamily_apply D hj E hF rfl (D.ef_preimage_toTorus _) _ c rfl, regularTermFamily_apply D hj E hF rfl (D.ef_preimage_toTorus _) q c rfl]
      exact (congrArg (fun q ↦ E (j + 1) hj F q c) (pairOnEquiv_symm_gaugePair (D.ef_preimage_toTorus _) w q)).trans
        (hE.gauge_invariant F (Cubes.mem_domains.2 hF) c hc _ (h𝔘 F q hq) _ fun x ↦ hw _)
    bound := bound
    grid_covariant := by
      intro t ht X hX hs z hz q hq hq'
      obtain ⟨F, hF, rfl, c, hc, rfl⟩ := exists_domain_point hj hX hz
      exact regularTermFamily_translate D hj E ht hF hs hc rfl hz.1 fun hf u c' _ hc' hX' h e ↦
        hE.translationCovariant F (Cubes.mem_domains.2 hF) hf u c hc c' hc' _ (h𝔘 F q hq) (e ▸ h𝔘' hX' h _ hq')
    perm_covariant := by
      intro P hP X hX z hz q hq hqU hqJ hq'
      obtain ⟨F, hF, rfl, c, hc, rfl⟩ := exists_domain_point hj hX hz
      exact regularTermFamily_permute D hj E P hP hF rfl hz.1 fun c' hc' hX' h e ↦
        hE.permutationCovariant P.σ F (Cubes.mem_domains.2 hF) c hc c' hc' _ (h𝔘 F q hq) (fun b ↦ ⟨hqU _, hqJ _⟩) (e q ▸ h𝔘' hX' h _ hq')
    interior_local := by
      intro X hX z hz q hq q' hq' h₁ h₂
      exact interior_local_of_holo (holo X hX z hz) (fun q hq ↦ pairSpace₂_manifold hle hq) (bound X hX z hz) hq hq' h₁ h₂ }

/-- **The sum of the family over the torus**: at a configuration read on the fine lattice of the sequence of domains, upstream's sum over the points of
`T^{(j+1)}` is the sum over the centres of the cells. -/
theorem finsum_regularSumAt_regularTermFamily (hG : G.LieInput) (V : Config N C.size) :
    ∑ᶠ (z : Tor (ellT D.toSeqDom.L D.toSeqDom.mT)) (_ : z ∈ D.toSeqDom.TL (j + 1)),
        regularSumAt (S := D.toSeqDom) hG (j + 1) (regularTermFamily D E (j + 1)) (V.cast D.size_eq_N0) z =
      ∑ c, (E (j + 1) hj).sumIn (C.spacing 0) hG univ V c := by
  have hinj : Function.Injective fun c ↦ C.emb ((C.cells (j + 1) hj).centre c) := Scales.emb_injective.comp centre_injective
  have hset : (D.toSeqDom.TL (j + 1) : Set (Tor (ellT C.L C.mT))) = Set.range fun c ↦ C.emb ((C.cells (j + 1) hj).centre c) := by
    ext z
    exact Scales.mem_lat_iff_exists_centre C.toScales (hj.trans (Nat.le_add_left _ _))
  have hval : ∀ c, regularSumAt (S := D.toSeqDom) hG (j + 1) (regularTermFamily D E (j + 1)) (V.cast D.size_eq_N0) (C.emb ((C.cells (j + 1) hj).centre c)) =
      (E (j + 1) hj).sumIn (C.spacing 0) hG univ V c := by
    intro c
    have h1 := regularSum_regularTermFamily D hG E hj univ V c
    rw [show PairConcrete.aC D.toSeqDom = ((C.spacing 0 : ℝ) : ℂ) from congrArg _ D.a0_toSeqDom] at h1
    refine Eq.trans (finsum_congr fun X ↦ finsum_congr_Prop (propext ⟨fun h ↦ ⟨h.1, h.2, ?_⟩, fun h ↦ ⟨h.1, h.2.1⟩⟩) fun _ ↦ rfl) h1
    obtain ⟨F, -, rfl⟩ := (D.isLocDomain_iff hj).1 h.1
    exact Scales.toTorus_mono (subset_univ _)
  have h2 : ∀ A : Set (Tor (ellT C.L C.mT)), A = Set.range (fun c ↦ C.emb ((C.cells (j + 1) hj).centre c)) →
      ∀ f : Tor (ellT C.L C.mT) → ℂ, ∑ᶠ (z : Tor (ellT C.L C.mT)) (_ : z ∈ A), f z = ∑ c, f (C.emb ((C.cells (j + 1) hj).centre c)) := by
    rintro _ rfl f
    rw [finsum_mem_range hinj, finsum_eq_sum_of_fintype]
  exact (h2 _ hset _).trans (sum_congr rfl fun c _ ↦ hval c)

/-- **The covariance of the sums on classes of pairs** (Core, `def:regular-terms`(iv), `def:derived-terms`(iv)): that of the family of a density on the sets
`𝔘` gives that of the family on the torus, at the configurations whose pairs lie in classes `𝔇` which are read as pairs of `𝔘`. -/
theorem sum_regularTermFamily_isometry {a : ℝ} (hE : (E (j + 1) hj).SumCovariant hG hj a 𝔘)
    {𝔇 : ∀ X : Set (Tor (ellT C.L C.mT)), Set (RetainedSmallField.PairOn (N := N) D.toSeqDom X)}
    (h𝔘 : ∀ F, ∀ q ∈ 𝔇 (C.toTorus ((C.pi (j + 1) hj).unionSites F)),
      (pairOnEquiv (D.ef_preimage_toTorus ((C.pi (j + 1) hj).unionSites F))).symm q ∈ 𝔘 F) (hj' : j + 1 ≤ D.toSeqDom.k) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (r : TorusIsometry D.toSeqDom (j + 1)) (B : SequenceIndex.LBond (fullSeq D.toSeqDom (j + 1) hj') → Matrix (Fin N) (Fin N) ℂ),
      (∀ c, B c ∈ G.lie) → (∀ c, ‖B c‖ ≤ ε) → ∀ U : Config N (SequenceAverages.N0 D.toSeqDom),
        MinimalField (fullSeq D.toSeqDom (j + 1) hj') hG a (fun c ↦ expU (Complex.I • B c)) U →
        (∀ X, IsLocDomain D.toSeqDom (j + 1) X → currentPair D.toSeqDom hG X U ∈ 𝔇 X) →
        (∀ X, IsLocDomain D.toSeqDom (j + 1) X → currentPair D.toSeqDom hG X (isometryConfig D.toSeqDom r U) ∈ 𝔇 X) →
        ∑ᶠ (z : Tor (ellT C.L C.mT)) (_ : z ∈ D.toSeqDom.TL (j + 1)),
            regularSumAt (S := D.toSeqDom) hG (j + 1) (regularTermFamily D E (j + 1)) (isometryConfig D.toSeqDom r U) z =
          ∑ᶠ (z : Tor (ellT C.L C.mT)) (_ : z ∈ D.toSeqDom.TL (j + 1)),
            regularSumAt (S := D.toSeqDom) hG (j + 1) (regularTermFamily D E (j + 1)) U z := by
  obtain ⟨ε, hε, h⟩ := hE
  refine ⟨ε, hε, ?_⟩
  intro r B hB hBε U hU h1 h2
  have hcast : ∀ V : Config N (SequenceAverages.N0 D.toSeqDom), (V.cast D.size_eq_N0.symm).cast D.size_eq_N0 = V := by
    have key : ∀ (m : ℕ) (e : C.size = m) (V : Config N m), (V.cast e.symm).cast e = V := by
      rintro _ rfl _
      rfl
    exact key _ D.size_eq_N0
  have hmem : ∀ V : Config N C.size, (∀ X, IsLocDomain D.toSeqDom (j + 1) X → currentPair D.toSeqDom hG X (V.cast D.size_eq_N0) ∈ 𝔇 X) →
      ∀ F ∈ Cubes.domains (C.pi (j + 1) hj).num, PairOn.ofCurrent (C.spacing 0) hG ((C.pi (j + 1) hj).unionSites F) V ∈ 𝔘 F := by
    intro V hV F hF
    have h3 := h𝔘 F _ (hV _ ((D.isLocDomain_iff hj).2 ⟨F, Or.inr (Cubes.mem_domains.1 hF), rfl⟩))
    rwa [pairOnEquiv_symm_currentPair, show PairConcrete.aC D.toSeqDom = ((C.spacing 0 : ℝ) : ℂ) from congrArg _ D.a0_toSeqDom] at h3
  have hU₀ := hcast U
  have hU₁ := hcast (isometryConfig D.toSeqDom r U)
  have h3 := h ⟨r.P, r.t, r.t_mem⟩ (U.cast D.size_eq_N0.symm) ((isometryConfig D.toSeqDom r U).cast D.size_eq_N0.symm)
    ⟨B, hB, hBε, (congrArg (MinimalField (fullSeq C.seqDom (j + 1) hj) hG a fun c ↦ expU (Complex.I • B c)) hU₀).mpr hU⟩ (hU₁.trans (congrArg (isometryConfig D.toSeqDom r) hU₀.symm)) (hmem _ (by rw [hU₀]; exact h1)) (hmem _ (by rw [hU₁]; exact h2))
  rw [← finsum_regularSumAt_regularTermFamily D hj E hG, ← finsum_regularSumAt_regularTermFamily D hj E hG, hU₀, hU₁] at h3
  exact h3

/-- **The covariance of the sums** (Core, `def:regular-terms`(iv)): that of the family of a density gives upstream's. -/
theorem sumCovariant_regularTermFamily (hE : (E (j + 1) hj).SumCovariant hG hj Q.P.aV0 𝔘)
    (h𝔘 : ∀ F, ∀ q ∈ pairSpace₂ Q (j + 1) (C.toTorus ((C.pi (j + 1) hj).unionSites F)) α₀ α₁,
      (pairOnEquiv (D.ef_preimage_toTorus ((C.pi (j + 1) hj).unionSites F))).symm q ∈ 𝔘 F) :
    SumCovariant Q (j + 1) α₀ α₁ (regularTermFamily D E (j + 1)) := fun hj' ↦
  sum_regularTermFamily_isometry D hj E (𝔇 := fun X ↦ pairSpace₂ Q (j + 1) X α₀ α₁) hE h𝔘 hj'

end Family

/-- **The regular terms of a density are upstream's regular terms** (Core, `def:regular-terms`): for the spaces `𝔘^c_{j+1}(X; α₀, α₁)` of
`def:pair-space`, in the range of the constants of the derived configurations (`PairGridGood`) and for small radii, a family of regular terms with the constants `E₀`, `κ`
whose sums are covariant is a family of upstream's regular terms with the same constants on every sequence of domains with the scales and the block size
of the cube system. -/
theorem exists_regularTerms (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (R₀ : SeqDom) (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good)
    {h : ℕ} (hLh : R₀.L = 2 * h + 1) (hh : 1 ≤ h) (hpg : PairGridGood G hG hGc hconn h hh P₀) :
    ∃ cα : ℝ, 0 < cα ∧ ∀ {C' : CubeSystem} (P : PairSpaceParams N C' G) {he : C'.eM ≤ C'.mT} {R : ℕ} [NeZero R]
      (D : DomainSeq C'.toScales C'.eM he R), C'.L = R₀.L → P.setting.pair.P.SameNumbers P₀ →
      2 * (27 + C'.L) * C'.L ^ P.setting.pair.mc ≤ C'.L ^ C'.eM →
      ∀ {α₀ α₁ rG : ℝ}, 0 ≤ α₀ → 0 < α₁ → (C'.L : ℝ) ^ 2 * α₀ ≤ cα → (C'.L : ℝ) * α₁ ≤ cα → G.IsLogRadius rG →
        Real.exp (20 * C'.L * C'.M * P.Br * α₀) - 1 ≤ rG →
      ∀ (E : (j : ℕ) → (hj : j ≤ C'.k) → RegularFamily N (C'.pi j hj) (C'.cells j hj)) {j : ℕ} (hj : j + 1 ≤ C'.k) {E₀ κ : ℝ},
        (E (j + 1) hj).IsRegular G (fun F ↦ pairSpace P (j + 1) ((C'.pi (j + 1) hj).unionSites F) α₀ α₁ α₀) E₀ κ →
        (E (j + 1) hj).SumCovariant hG hj P.setting.pair.P.aV0 (fun F ↦ pairSpace P (j + 1) ((C'.pi (j + 1) hj).unionSites F) α₀ α₁ α₀) →
        ∃ T : RegularTerms (P.setting.pair.transport D.toSeqDom rfl rfl P.setting.pair.mc_le) (j + 1) α₀ α₁ E₀ κ,
          T.E = regularTermFamily D E (j + 1) := by
  obtain ⟨cα, hcα, hmain⟩ := exists_mem_pairSpace_of_upstream G hG hGc hconn R₀ P₀ hP₀ hLh hh hpg
  refine ⟨cα, hcα, ?_⟩
  intro C' P he R _ D hL hsame hM α₀ α₁ rG hα₀ hα₁ hs₀ hs₁ hrG hexp E j hj E₀ κ hE hS
  have h𝔘 := fun F ↦ hmain P D hL hsame hM (j := j + 1) (X := (C'.pi (j + 1) hj).unionSites F) (γ₀ := α₀) hα₀ hα₁ hs₀ hs₁ hrG hexp
  exact ⟨(localRegularTerms D hj E (AverageHolo.carrier_le_complexified G hGc hconn) hE h𝔘).toRegularTerms (sumCovariant_regularTermFamily D hj E hS h𝔘), rfl⟩

end WilsonLoop

end CoreLean
