module

public import CoreLean.WilsonLoop.Core.StepClass

@[expose] public section

/-!
# The Collected Terms on the Open Classes

The `𝐑`-terms which a step collects are defined at the pairs of the open class of the new scale, by the definition of the class. So the collected families are regular along the class, and their
values at the real pairs are real.

## Main Statements

* `RTermFamily.mem_domain_of_castGrid`: a pair at which the terms on the lattice of the reference sequence are defined.
* `StepFrame.overPairs_subset_fullPairs`: **the pairs of the class lie in the domains of the collected terms.**
* `RegularFamily.IsRegularAlong.congr`, `RegularFamily.SumCovariant.congr`: families with the same values at the pairs of the class.
-/

open Set Filter

open scoped Classical Matrix Matrix.Norms.L2Operator Topology Pointwise

noncomputable section

namespace CoreLean.WilsonLoop

open RetainedUnit Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge RetainedVariational MultiscaleAverages
  LatticePaths RelativeAverage WalkLocal PairConcrete WalkFamilies WalkBridge RetainedSmallField
open Cubes CubeGrid Blocks

variable {N : ℕ} [NeZero N] {C : CubeSystem} {G : GaugeGroup N}

section Cast

variable {Rr : ℕ} [NeZero Rr]

/-- **A pair at which the terms on the lattice of the reference sequence are defined**: the restriction of the pair on the lattice of the density lies in the domain. -/
theorem RTermFamily.mem_domain_of_castGrid (D : DomainSeq C.toScales C.eM C.eM_le_mT Rr) {j : ℕ} (hj : j ≤ C.k) {R : RTermFamily N (C.pi j hj)}
    {X : Finset (C.pi j hj).Idx} {Y : Finset (Site C.size)} (hs : R.sites X ⊆ Y) {q : PairOn N Y}
    (h : (pairConfig D.toSeqDom (pairOnEquiv (D.ef_preimage_toTorus Y) q), formValue D.toSeqDom (C.toTorus Y) (pairOnEquiv (D.ef_preimage_toTorus Y) q).2) ∈
      (R.castGrid D.size_eq_N0 (stepGrid D.toSeqDom hj) rfl).pairSet X) : q.restrict hs ∈ R.domain X := by
  set V := pairConfig D.toSeqDom (pairOnEquiv (D.ef_preimage_toTorus Y) q)
  set J := formValue D.toSeqDom (C.toTorus Y) (pairOnEquiv (D.ef_preimage_toTorus Y) q).2
  have h2 := ((RTermFamily.castGrid_spec R D.size_eq_N0 (stepGrid D.toSeqDom hj) rfl (X := X) (X' := X) fun x =>
    iff_of_eq (congrArg (· ∈ X) (cubeOf_stepGrid D hj x))).1 (fun μ x => V μ (x.cast D.size_eq_N0)) (fun μ x => J μ (x.cast D.size_eq_N0))).1
  have e1 : Config.cast D.size_eq_N0 (fun μ x => V μ (x.cast D.size_eq_N0)) = V := funext fun μ => funext fun x => by
    have hx := Site.cast_cast_symm D.size_eq_N0 x
    exact (congrArg (Config.cast D.size_eq_N0 (fun μ x => V μ (x.cast D.size_eq_N0)) μ) hx.symm).trans
      ((Config.cast_apply_cast D.size_eq_N0 (fun μ x => V μ (x.cast D.size_eq_N0)) μ (x.cast D.size_eq_N0.symm)).trans (congrArg (V μ) hx))
  have e2 : Form1.cast D.size_eq_N0 (fun μ x => J μ (x.cast D.size_eq_N0)) = J := funext fun μ => funext fun x => by
    have hx := Site.cast_cast_symm D.size_eq_N0 x
    exact (congrArg (Form1.cast D.size_eq_N0 (fun μ x => J μ (x.cast D.size_eq_N0)) μ) hx.symm).trans
      ((Form1.cast_apply_cast D.size_eq_N0 (fun μ x => J μ (x.cast D.size_eq_N0)) μ (x.cast D.size_eq_N0.symm)).trans (congrArg (J μ) hx))
  rw [e1, e2] at h2
  refine Set.mem_of_eq_of_mem ?_ (h2.1 h)
  ext b : 2
  · let b' := bondsInEquivOfEq (D.ef_preimage_toTorus Y) ⟨b.1, bondsIn_mono hs b.2⟩
    refine Eq.trans ?_ (configValue_on D.toSeqDom (pairOnEquiv (D.ef_preimage_toTorus Y) q).1 b'.2).symm
    exact (congrArg q.U ((bondsInEquivOfEq (D.ef_preimage_toTorus Y)).symm_apply_apply ⟨b.1, bondsIn_mono hs b.2⟩)).symm
  · let b' := bondsInEquivOfEq (D.ef_preimage_toTorus Y) ⟨b.1, bondsIn_mono hs b.2⟩
    refine Eq.trans ?_ (formValue_on D.toSeqDom (pairOnEquiv (D.ef_preimage_toTorus Y) q).2 b'.2).symm
    exact (congrArg q.J ((bondsInEquivOfEq (D.ef_preimage_toTorus Y)).symm_apply_apply ⟨b.1, bondsIn_mono hs b.2⟩)).symm

end Cast

/-- **The pairs of the open class of the scale `m` lie in the domains of the terms which are collected at this scale.** -/
theorem StepFrame.overPairs_subset_fullPairs [CompactSpace G.carrier] {Φ : StepFrame C G} {Rf : ∀ j (hj : j ≤ C.k), RTermFamily N (C.pi j hj)} {j m : ℕ} (hj : j ≤ C.k) (hm : m ≤ C.k) (h1 : 1 ≤ j)
    (h : j + Φ.c.collection.depth C j = m) (F : Finset (C.pi m hm).Idx) :
    overPairs (torusOver Φ.D₀ hm (Φ.openOver Rf m)) F ⊆ (Rf j hj).fullPairs ((C.pi m hm).unionSites F) := by
  rintro q ⟨U, hU⟩ X hX hs
  have h2 := (mem_pairClass.1 hU.1).1 j hj ⟨h1, h⟩ X hX (by
    rw [show (Φ.rCast Rf j hj).width = (Rf j hj).width from (Rf j hj).castGrid_width _ _ _]
    exact (gset_eq_toTorus Φ.D₀ hj (Cubes.enlargeIter (Rf j hj).width X)).trans_subset (Scales.toTorus_mono hs))
  exact RTermFamily.mem_domain_of_castGrid Φ.D₀ hj hs h2.mem

/-- The domains of the real part of a family are closed under the conjugation. -/
theorem RTermFamily.conj_mem_realPart {n : ℕ} [NeZero n] {π : CubeGrid n} (R : RTermFamily N π) (X : Finset π.Idx) (q : PairOn N (R.sites X)) (hq : q ∈ R.realPart.domain X) :
    q.conj ∈ R.realPart.domain X := by
  refine ⟨hq.2, ?_⟩
  show q.conj.conj ∈ R.domain X
  rw [PairOn.conj_conj]
  exact hq.1

section Congr

variable {n : ℕ} [NeZero n] {π c : CubeGrid n} {E E' : RegularFamily N π c}

omit [NeZero N] in
/-- The properties on a smaller class. -/
theorem RegularFamily.IsRegularAlong.mono {𝔒 𝔒' : PairSetsOver N π} {E₀ κ : ℝ} (h : E.IsRegularAlong G 𝔒 E₀ κ) (hs : ∀ X, 𝔒' X ⊆ 𝔒 X) : E.IsRegularAlong G 𝔒' E₀ κ := by
  have ho : ∀ X, ∀ q ∈ overPairs 𝔒' X, q ∈ overPairs 𝔒 X := fun X _ ⟨U, hU⟩ => ⟨U, hs X hU⟩
  exact {
    holomorphicAlong := fun X hX z hz U φ h1 h2 h3 => h.holomorphicAlong X hX z hz U φ h1 h2 fun v hv => ⟨hs X (h3 hv).1, (h3 hv).2⟩
    interior_local := fun X hX z hz q hq q' hq' => h.interior_local X hX z hz q (ho X q hq) q' (ho X q' hq')
    gauge_invariant := fun X hX z hz q hq hr w hw hq' => h.gauge_invariant X hX z hz q (ho X q hq) hr w hw (ho X _ hq')
    norm_le := fun X hX z hz q hq => h.norm_le X hX z hz q (ho X q hq)
    translationCovariant := fun X hX hf u z hz z' hz' q U hq hq' => h.translationCovariant X hX hf u z hz z' hz' q U (hs X hq) (hs _ hq')
    permutationCovariant := fun σ X hX z hz z' hz' q U hq hr hq' => h.permutationCovariant σ X hX z hz z' hz' q U (hs X hq) hr (hs _ hq') }

omit [NeZero N] in
/-- The sum of two families. -/
theorem RegularFamily.IsRegularAlong.add {𝔒 : PairSetsOver N π} {E₀ E₀' κ : ℝ} (h : E.IsRegularAlong G 𝔒 E₀ κ) (h' : E'.IsRegularAlong G 𝔒 E₀' κ) :
    (E + E').IsRegularAlong G 𝔒 (E₀ + E₀') κ where
  holomorphicAlong X hX z hz U φ h1 h2 h3 := (h.holomorphicAlong X hX z hz U φ h1 h2 h3).add (h'.holomorphicAlong X hX z hz U φ h1 h2 h3)
  interior_local X hX z hz q hq q' hq' he := congrArg₂ (· + ·) (h.interior_local X hX z hz q hq q' hq' he) (h'.interior_local X hX z hz q hq q' hq' he)
  gauge_invariant X hX z hz q hq hr w hw hq' := congrArg₂ (· + ·) (h.gauge_invariant X hX z hz q hq hr w hw hq') (h'.gauge_invariant X hX z hz q hq hr w hw hq')
  norm_le X hX z hz q hq := (norm_add_le _ _).trans ((add_le_add (h.norm_le X hX z hz q hq) (h'.norm_le X hX z hz q hq)).trans_eq (add_mul _ _ _).symm)
  translationCovariant X hX hf u z hz z' hz' q U hq hq' :=
    congrArg₂ (· + ·) (h.translationCovariant X hX hf u z hz z' hz' q U hq hq') (h'.translationCovariant X hX hf u z hz z' hz' q U hq hq')
  permutationCovariant σ X hX z hz z' hz' q U hq hr hq' :=
    congrArg₂ (· + ·) (h.permutationCovariant σ X hX z hz z' hz' q U hq hr hq') (h'.permutationCovariant σ X hX z hz z' hz' q U hq hr hq')

omit [NeZero N] in
/-- The vanishing family. -/
theorem RegularFamily.isRegularAlong_zero (𝔒 : PairSetsOver N π) (κ : ℝ) : (⟨fun _ _ _ => 0⟩ : RegularFamily N π c).IsRegularAlong G 𝔒 0 κ where
  holomorphicAlong _ _ _ _ _ _ _ _ _ := differentiableOn_const 0
  interior_local _ _ _ _ _ _ _ _ _ := rfl
  gauge_invariant _ _ _ _ _ _ _ _ _ _ := rfl
  norm_le _ _ _ _ _ _ := by rw [zero_mul]; exact norm_zero.le
  translationCovariant _ _ _ _ _ _ _ _ _ _ _ _ := rfl
  permutationCovariant _ _ _ _ _ _ _ _ _ _ _ _ := rfl

/-- **The real part of a family is read at the interior bonds**, if the family is, on spaces which contain the conjugates of their pairs. -/
theorem RegularFamily.ReadsInner.realPart {𝔘 : PairSets N π} (h : E.ReadsInner G 𝔘) (h𝔘 : ∀ X, ∀ q ∈ 𝔘 X, q.conj ∈ 𝔘 X) : E.realPart.ReadsInner G 𝔘 :=
  fun X hX z hz q hq w hw q' hq' he => by
    have h1 := he.conj
    rw [PairOn.conj_gauge hw] at h1
    rw [RegularFamily.realPart_apply, RegularFamily.realPart_apply, h X hX z hz q hq w hw q' hq' he, h X hX z hz _ (h𝔘 X q hq) w hw _ (h𝔘 X q' hq') h1]

/-- **Two families with the same values at the pairs of the class** are regular along it with the same numbers. -/
theorem RegularFamily.IsRegularAlong.congr {𝔒 : PairSetsOver N π} {E₀ κ : ℝ} (h : E.IsRegularAlong G 𝔒 E₀ κ)
    (e : ∀ X ∈ Cubes.domains π.num, ∀ q ∈ overPairs 𝔒 X, ∀ z, E' X q z = E X q z) : E'.IsRegularAlong G 𝔒 E₀ κ where
  holomorphicAlong X hX z hz U φ h1 h2 h3 := (h.holomorphicAlong X hX z hz U φ h1 h2 h3).congr fun v hv => e X hX _ ⟨U, (h3 hv).1⟩ z
  interior_local X hX z hz q hq q' hq' he := by rw [e X hX q hq, e X hX q' hq', h.interior_local X hX z hz q hq q' hq' he]
  gauge_invariant X hX z hz q hq hr w hw hq' := by rw [e X hX q hq, e X hX _ hq', h.gauge_invariant X hX z hz q hq hr w hw hq']
  norm_le X hX z hz q hq := by rw [e X hX q hq]; exact h.norm_le X hX z hz q hq
  translationCovariant X hX hs u z hz z' hz' q U hq hq' := by
    have h0 : X.image (LatticeSymm.translation u).site = u +ᵥ X := LatticeSymm.image_translation_site u X
    have h1 : (u +ᵥ X : Finset π.Idx) ∈ Cubes.domains π.num :=
      Cubes.mem_domains.2 (h0 ▸ ((LatticeSymm.translation u).cubeMap.isConn_image (Finset.subset_univ X)).2 (Cubes.mem_domains.1 hX))
    rw [e X hX q ⟨U, hq⟩, e _ h1 _ ⟨_, hq'⟩, h.translationCovariant X hX hs u z hz z' hz' q U hq hq']
  permutationCovariant σ X hX z hz z' hz' q U hq hr hq' := by
    have h1 : X.image (LatticeSymm.coordPerm σ).site ∈ Cubes.domains π.num :=
      Cubes.mem_domains.2 (((LatticeSymm.coordPerm σ).cubeMap.isConn_image (Finset.subset_univ X)).2 (Cubes.mem_domains.1 hX))
    rw [e X hX q ⟨U, hq⟩, e _ h1 _ ⟨_, hq'⟩, h.permutationCovariant σ X hX z hz z' hz' q U hq hr hq']

omit [NeZero N] in
/-- The sums of two families with the same values at the pairs of the spaces are covariant together. -/
theorem RegularFamily.SumCovariant.congr {hG : G.LieInput} {j : ℕ} {hj : j ≤ C.k} {a : ℝ} {𝔘 : PairSets N (C.pi j hj)} {E E' : RegularFamily N (C.pi j hj) (C.cells j hj)}
    (h : E.SumCovariant hG hj a 𝔘) (e : ∀ X ∈ Cubes.domains (C.pi j hj).num, ∀ q ∈ 𝔘 X, ∀ z, E' X q z = E X q z) : E'.SumCovariant hG hj a 𝔘 := by
  obtain ⟨ε, hε, H⟩ := h
  refine ⟨ε, hε, fun r U U' hU hU' h1 h2 => ?_⟩
  have h3 : ∀ V : Config N C.size, (∀ X ∈ Cubes.domains (C.pi j hj).num, PairOn.ofCurrent (C.spacing 0) hG ((C.pi j hj).unionSites X) V ∈ 𝔘 X) →
      ∑ z, E'.sumIn (C.spacing 0) hG Finset.univ V z = ∑ z, E.sumIn (C.spacing 0) hG Finset.univ V z := fun V hV =>
    Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun X hX => e X (Finset.mem_filter.1 hX).1 _ (hV X (Finset.mem_filter.1 hX).1) z
  rw [h3 U' h2, h3 U h1]
  exact H r U U' hU hU' h1 h2

omit [NeZero N] in
/-- The sums of the sum of two families. -/
theorem RegularFamily.SumCovariant.add {hG : G.LieInput} {j : ℕ} {hj : j ≤ C.k} {a : ℝ} {𝔘 : PairSets N (C.pi j hj)} {E E' : RegularFamily N (C.pi j hj) (C.cells j hj)}
    (h : E.SumCovariant hG hj a 𝔘) (h' : E'.SumCovariant hG hj a 𝔘) :
        (E + E').SumCovariant hG hj a 𝔘 := by
  obtain ⟨ε, hε, H⟩ := h
  obtain ⟨ε', hε', H'⟩ := h'
  refine ⟨min ε ε', lt_min hε hε', fun r U U' hU hU' h1 h2 => ?_⟩
  have h3 := H r U U' (hU.mono (min_le_left _ _)) hU' h1 h2
  have h4 := H' r U U' (hU.mono (min_le_right _ _)) hU' h1 h2
  simp only [RegularFamily.sumIn_add, Finset.sum_add_distrib]
  rw [h3, h4]

end Congr

/-! ### The classes on the lattice of the density -/

section Class

variable [CompactSpace G.carrier] {Φ : StepFrame C G} {Rf : ∀ j (hj : j ≤ C.k), RTermFamily N (C.pi j hj)} {m : ℕ}

/-- The pairs of the class on the lattice of the density are closed under the gauge transformations. -/
theorem StepFrame.HasClass.overPairs_gauge (h : Φ.HasClass) (hm : m ≤ C.k) (hRf : ∀ j (hj : j ≤ C.k), 1 ≤ j → j < m → Φ.IsRFamily hj (Rf j hj)) (F : Finset (C.pi m hm).Idx)
    {q : PairOn N ((C.pi m hm).unionSites F)} (hq : q ∈ overPairs (torusOver Φ.D₀ hm (Φ.openOver Rf m)) F) {w : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ}
    (hw : ∀ x, w x ∈ G.carrier) : q.gauge w ∈ overPairs (torusOver Φ.D₀ hm (Φ.openOver Rf m)) F := by
  obtain ⟨U, hU⟩ := hq
  have h1 := h.openOver_gauge hm hRf hU (w := fun x => w (x.cast Φ.D₀.size_eq_N0.symm)) fun x => hw _
  have e1 := pairOnEquiv_gauge (Φ.D₀.ef_preimage_toTorus ((C.pi m hm).unionSites F)) w q
  set V := supportGauge (torusConfig Φ.D₀ hm F U) fun x => w (x.cast Φ.D₀.size_eq_N0.symm)
  let V' : Config N C.size := fun μ x =>
    if hb : (μ, x) ∈ bondsIn ((C.pi m hm).unionSites F) then V (bondsInEquivOfEq (Φ.D₀.ef_preimage_toTorus ((C.pi m hm).unionSites F)) ⟨(μ, x), hb⟩) else 1
  have e2 : torusConfig Φ.D₀ hm F V' = V := funext fun b => by
    obtain ⟨b, rfl⟩ := (bondsInEquivOfEq (Φ.D₀.ef_preimage_toTorus ((C.pi m hm).unionSites F))).surjective b
    rw [torusConfig_apply]
    exact dite_eq_left b.2
  have h2 : (pairOnEquiv (Φ.D₀.ef_preimage_toTorus ((C.pi m hm).unionSites F)) (q.gauge w), torusConfig Φ.D₀ hm F V') ∈ Φ.openOver Rf m (C.toTorus ((C.pi m hm).unionSites F)) :=
    Set.mem_of_eq_of_mem (congrArg₂ Prod.mk e1 e2) h1
  exact ⟨V', h2⟩

/-- **The pairs of the class on the lattice of the density are closed under the conjugation.** -/
theorem StepFrame.HasClass.torusOver_conj (h : Φ.HasClass) (hm : m ≤ C.k) (hRf : ∀ j (hj : j ≤ C.k), 1 ≤ j → j < m → Φ.IsRFamily hj (Rf j hj)) (F : Finset (C.pi m hm).Idx) :
    ∀ p ∈ torusOver Φ.D₀ hm (Φ.openOver Rf m) F, (p.1.conj, p.2) ∈ torusOver Φ.D₀ hm (Φ.openOver Rf m) F := fun p hp =>
  WilsonLoop.torusOver_conj (fun _ _ hp => h.openOver_conj hm hRf hp) F p hp

/-- Two pairs on the set of the empty domain are equal. -/
theorem pairOn_empty_eq (Φ : StepFrame C G) (hm : m ≤ C.k) (q q' : RetainedSmallField.PairOn (N := N) Φ.D₀.toSeqDom (C.toTorus ((C.pi m hm).unionSites ∅))) : q = q' := by
  have h0 : ∀ b : XBonds Φ.D₀.toSeqDom (C.toTorus ((C.pi m hm).unionSites ∅)), False := fun b => by
    obtain ⟨b, -⟩ := (bondsInEquivOfEq (Φ.D₀.ef_preimage_toTorus ((C.pi m hm).unionSites ∅))).surjective b
    exact Finset.notMem_empty _ (mem_unionSites.1 (mem_bondsIn.1 b.2).1)
  exact Prod.ext (funext fun b => (h0 b).elim) (funext fun b => (h0 b).elim)

/-- Every pair on the set of the empty domain is a pair of the class. -/
theorem StepFrame.HasClass.empty_mem (h : Φ.HasClass) (hm : m ≤ C.k) (hRf : ∀ j (hj : j ≤ C.k), 1 ≤ j → j < m → Φ.IsRFamily hj (Rf j hj))
    (q : RetainedSmallField.PairOn (N := N) Φ.D₀.toSeqDom (C.toTorus ((C.pi m hm).unionSites ∅))) :
    q ∈ pairsOver (Φ.openOver Rf m) (C.toTorus ((C.pi m hm).unionSites ∅)) :=
  have h1 := h.orbitOver_subset hm hRf _ (h.trivial_over m hm (C.toTorus ((C.pi m hm).unionSites ∅)))
  ⟨_, Set.mem_of_eq_of_mem (congrArg (·, _) (pairOn_empty_eq Φ hm q _)) h1⟩

/-- The set of the torus of a domain is not empty. -/
theorem toTorus_nonempty (hm : m ≤ C.k) {F : Finset (C.pi m hm).Idx} (hF : F ∈ Cubes.domains (C.pi m hm).num) : (C.toTorus ((C.pi m hm).unionSites F)).Nonempty := by
  obtain ⟨x, hx⟩ := (Cubes.mem_domains.1 hF).nonempty
  exact ⟨C.emb ((C.pi m hm).centre x), Scales.emb_mem_toTorus.2 (mem_unionSites.2 (by rwa [cubeOf_centre]))⟩

end Class

end CoreLean.WilsonLoop

end
