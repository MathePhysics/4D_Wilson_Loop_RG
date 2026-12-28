module

public import CoreLean.OldTermsAdd
public import CoreLean.WilsonLoop.Core.DerivedTerms
public import CoreLean.WilsonLoop.Core.RegularTermsLink
public import CoreLean.WilsonLoop.Core.VanishingTerms

/-!
# The terms of a density on the pairs of the constructions, on the sets of the torus

A family of regular terms on the pairs of the constructions of a density (`RegularFamily.IsRegularAlong`, Core `def:derived-terms`) gives a family of terms
on the sets of the torus of a sequence of domains (`TermsOn`), and families of terms on one class of pairs can be added.

* `TermsOn.weaken`: the same terms with a larger constant and a smaller rate.
* `TermsOn.add`: the sum of two families on one class of pairs.
* `termsOnOfRegularAlong`: **the family on the torus of a family of a density.**

## References

* Core, `def:derived-terms`, `eq:collected-step`.
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator Pointwise

noncomputable section

namespace CoreLean

namespace WilsonLoop

open Lattices SeqDom SequenceAverages RetainedSmallField SupportCont RetainedVariational

variable {N : ℕ} [NeZero N]

/-! ### Sums and weaker bounds -/

section Sums

variable {S : SeqDom} {G : GaugeGroup N} {hG : G.LieInput} {Q : PairSetting hG S} {m : ℕ} {E₀ E₁ κ κ' : ℝ}
  {𝔒 : ∀ X : Set (Tor (ellT S.L S.mT)), Set (RetainedSmallField.PairOn (N := N) S X × SupportedConfig S (fineSet S X) N)}

/-- The same terms with a larger constant and a smaller rate. -/
def TermsOn.weaken (T : TermsOn Q m 𝔒 E₀ κ) (hE₀ : 0 ≤ E₀) (hE : E₀ ≤ E₁) (hκ : κ' ≤ κ) : TermsOn Q m 𝔒 E₁ κ' :=
  { T with bound := fun X hX z hz q hq => (T.bound X hX z hz q hq).trans (mul_le_mul hE
      (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (neg_le_neg hκ) (linearSize_nonneg' S m X))) (Real.exp_pos _).le (hE₀.trans hE)) }

/-- **The sum of two families of terms** on one class of pairs. -/
def TermsOn.add (T : TermsOn Q m 𝔒 E₀ κ) (T' : TermsOn Q m 𝔒 E₁ κ) : TermsOn Q m 𝔒 (E₀ + E₁) κ where
  E X q z := T.E X q z + T'.E X q z
  holo X hX z hz U φ hφ hol hm := (T.holo X hX z hz U φ hφ hol hm).add (T'.holo X hX z hz U φ hφ hol hm)
  gauge_inv X hX z hz q hq h1 h2 w hw hq' := congrArg₂ (· + ·) (T.gauge_inv X hX z hz q hq h1 h2 w hw hq') (T'.gauge_inv X hX z hz q hq h1 h2 w hw hq')
  bound X hX z hz q hq := (norm_add_le _ _).trans ((add_le_add (T.bound X hX z hz q hq) (T'.bound X hX z hz q hq)).trans (le_of_eq (add_mul _ _ _).symm))
  sum_covariant hm := by
    obtain ⟨ε, hε, h⟩ := T.sum_covariant hm
    obtain ⟨ε', hε', h'⟩ := T'.sum_covariant hm
    refine ⟨min ε ε', lt_min hε hε', fun r B hB hBn U hU hX hrX => ?_⟩
    have e : ∀ V : Config N (SequenceAverages.N0 S), ∑ᶠ (z : Tor (ellT S.L S.mT)) (_ : z ∈ S.TL m),
        regularSumAt hG m (fun X q z => T.E X q z + T'.E X q z) V z =
          ∑ᶠ (z : Tor (ellT S.L S.mT)) (_ : z ∈ S.TL m), regularSumAt hG m T.E V z +
            ∑ᶠ (z : Tor (ellT S.L S.mT)) (_ : z ∈ S.TL m), regularSumAt hG m T'.E V z := fun V =>
      (finsum_congr fun z => finsum_congr fun _ => CoreLean.RetainedUnit.regularSumAt_add hm _ _ _ _).trans (finsum_mem_add_distrib (s := S.TL m) (S.finite_TL hm))
    rw [e, e, h r B hB (fun c => (hBn c).trans (min_le_left _ _)) U hU hX hrX, h' r B hB (fun c => (hBn c).trans (min_le_right _ _)) U hU hX hrX]
  grid_covariant t ht X hX hsm z hz q U hq htq := congrArg₂ (· + ·) (T.grid_covariant t ht X hX hsm z hz q U hq htq)
    (T'.grid_covariant t ht X hX hsm z hz q U hq htq)
  perm_covariant P hP X hX z hz q U hq h1 h2 hPq := congrArg₂ (· + ·) (T.perm_covariant P hP X hX z hz q U hq h1 h2 hPq)
    (T'.perm_covariant P hP X hX z hz q U hq h1 h2 hPq)
  interior_local X hX z hz q hq q' hq' h1 h2 := congrArg₂ (· + ·) (T.interior_local X hX z hz q hq q' hq' h1 h2)
    (T'.interior_local X hX z hz q hq q' hq' h1 h2)

end Sums

/-! ### The family of a density -/

section Family

open CubeGrid

variable {C : CubeSystem} {he : C.eM ≤ C.mT} {R : ℕ} [NeZero R] (D : DomainSeq C.toScales C.eM he R) {j : ℕ} (hj : j + 1 ≤ C.k)
  (E : (j : ℕ) → (hj : j ≤ C.k) → RegularFamily N (C.pi j hj) (C.cells j hj))
  {G : GaugeGroup N} {hG : G.LieInput} {Q : PairSetting hG D.toSeqDom} {E₀ κ : ℝ}
  {𝔒 : ∀ X : Set (Tor (ellT D.toSeqDom.L D.toSeqDom.mT)), Set (RetainedSmallField.PairOn (N := N) D.toSeqDom X × SupportedConfig D.toSeqDom (fineSet D.toSeqDom X) N)}

omit [NeZero N] in
/-- Holomorphy along the families of our pairs is holomorphy along the families of upstream's pairs. -/
theorem PairOn.HolomorphicAlong.holomorphicAlongFamilies {n : ℕ} [NeZero n] {S' : SeqDom} {h : n = SequenceAverages.N0 S'} {X : Finset (Site n)}
    {X' : Set (Tor (ellT S'.L S'.mT))} (hX : fineSet S' X' = Site.cast h '' (X : Set (Site n))) {𝔓 : Set (PairOn N X)} {f : PairOn N X → ℂ}
    (hf : PairOn.HolomorphicAlong G Set.univ 𝔓 f) {𝔇 : Set (RetainedSmallField.PairOn (N := N) S' X')} (hD : ∀ q ∈ 𝔇, (pairOnEquiv hX).symm q ∈ 𝔓) :
    HolomorphicAlongFamilies (pairCoords S') Set.univ (𝔇 ∩ PairManifold S' G X') fun q => f ((pairOnEquiv hX).symm q) := by
  intro φ _ hφ hm
  have h1 : (φ.map (pairOnEquiv hX).symm).IsHolomorphic PairOn.toAmbient := by
    set Φ : PairCoords (N := N) S' X' → PairOn.Ambient N X := fun y ↦ (fun b ↦ y.1 (bondsInEquivOfEq hX b), fun b ↦ y.2 (bondsInEquivOfEq hX b)) with hΦ
    have hΦd : Differentiable ℂ Φ :=
      (differentiable_pi.2 fun b ↦ differentiable_pi.1 differentiable_fst (bondsInEquivOfEq hX b)).prodMk
        (differentiable_pi.2 fun b ↦ differentiable_pi.1 differentiable_snd (bondsInEquivOfEq hX b))
    have h2 : DifferentiableOn ℂ (Φ ∘ (pairCoords S' ∘ φ.toFun)) φ.domain := hΦd.comp_differentiableOn hφ
    exact h2
  exact hf (φ.map (pairOnEquiv hX).symm) (Set.mem_univ _) h1 fun w hw => ⟨hD _ (hm hw).1, fun b => (hm hw).2 (bondsInEquivOfEq hX b)⟩

omit [NeZero N] in
/-- Every configuration of a set of the torus is the restriction of a configuration of the fine lattice of the density. -/
theorem exists_config_of_supported {n : ℕ} [NeZero n] {S' : SeqDom} {h : n = SequenceAverages.N0 S'} {X : Finset (Site n)} {X' : Set (Tor (ellT S'.L S'.mT))}
    (hX : fineSet S' X' = Site.cast h '' (X : Set (Site n))) (U : SupportedConfig S' (fineSet S' X') N) :
    ∃ V : Config N n, ∀ b, U (bondsInEquivOfEq hX b) = V b.1.1 b.1.2 :=
  ⟨fun μ x => supportedConfigValue S' (fineSet S' X') U μ (x.cast h), fun b => by
    have hb : (b.1.1, b.1.2.cast h) ∈ supportBondSet S' (fineSet S' X') := (bondsInEquivOfEq hX b).2
    show _ = supportedConfigValue S' (fineSet S' X') U b.1.1 (b.1.2.cast h)
    rw [supportedConfigValue, dite_eq_left hb]
    rfl⟩

/-- **The family on the torus of a family of regular terms of a density on the pairs of the constructions** (Core, `def:derived-terms`): the pairs of
the class `𝔒` on the domains, with their gauge fields, are read as pairs of the sets `𝔒'` with the gauge fields on the lattice of the density. -/
def termsOnOfRegularAlong {𝔒' : PairSetsOver N (C.pi (j + 1) hj)} (hE : (E (j + 1) hj).IsRegularAlong G 𝔒' E₀ κ)
    (hS : (E (j + 1) hj).SumCovariant hG hj Q.P.aV0 (overPairs 𝔒'))
    (h𝔒 : ∀ F q U V, (q, U) ∈ 𝔒 (C.toTorus ((C.pi (j + 1) hj).unionSites F)) →
      (∀ b, U (bondsInEquivOfEq (D.ef_preimage_toTorus ((C.pi (j + 1) hj).unionSites F)) b) = V b.1.1 b.1.2) →
        ((pairOnEquiv (D.ef_preimage_toTorus ((C.pi (j + 1) hj).unionSites F))).symm q, V) ∈ 𝔒' F) :
    TermsOn Q (j + 1) 𝔒 E₀ κ :=
  have h𝔒' : ∀ {X' : Set (Tor (ellT C.L C.mT))} {F : Finset (C.pi (j + 1) hj).Idx}, X' = C.toTorus ((C.pi (j + 1) hj).unionSites F) →
      ∀ (h : fineSet D.toSeqDom X' = Site.cast D.size_eq_N0 '' ((C.pi (j + 1) hj).unionSites F : Set (Site C.size))),
      ∀ q U V, (q, U) ∈ 𝔒 X' → (∀ b, U (bondsInEquivOfEq h b) = V b.1.1 b.1.2) → ((pairOnEquiv h).symm q, V) ∈ 𝔒' F := by
    rintro _ F rfl h q U V hq hV
    exact h𝔒 F q U V hq hV
  have h𝔓 : ∀ F, ∀ q ∈ pairsOver (S := D.toSeqDom) 𝔒 (C.toTorus ((C.pi (j + 1) hj).unionSites F)),
      (pairOnEquiv (D.ef_preimage_toTorus ((C.pi (j + 1) hj).unionSites F))).symm q ∈ overPairs 𝔒' F := fun F q ⟨U, hU⟩ =>
    let ⟨V, hV⟩ := exists_config_of_supported (D.ef_preimage_toTorus _) U
    ⟨V, h𝔒 F q U V hU hV⟩
  { E := regularTermFamily D E (j + 1)
    holo := by
      intro X hX z hz U
      obtain ⟨F, hF, rfl, c, hc, rfl⟩ := exists_domain_point hj hX hz
      obtain ⟨V, hV⟩ := exists_config_of_supported (D.ef_preimage_toTorus _) U
      have h1 := (hE.holomorphicAlong F (Cubes.mem_domains.2 hF) c hc V).holomorphicAlongFamilies (D.ef_preimage_toTorus _)
        (𝔇 := {q | (q, U) ∈ 𝔒 (C.toTorus ((C.pi (j + 1) hj).unionSites F))}) fun q hq => h𝔒 F q U V hq hV
      exact (funext fun q => regularTermFamily_apply D hj E hF rfl (D.ef_preimage_toTorus _) q c rfl) ▸ h1
    gauge_inv := by
      intro X hX z hz q hq h1 h2 w hw hq'
      obtain ⟨F, hF, rfl, c, hc, rfl⟩ := exists_domain_point hj hX hz
      rw [regularTermFamily_apply D hj E hF rfl (D.ef_preimage_toTorus _) _ c rfl, regularTermFamily_apply D hj E hF rfl (D.ef_preimage_toTorus _) q c rfl]
      have e := pairOnEquiv_symm_gaugePair (D.ef_preimage_toTorus ((C.pi (j + 1) hj).unionSites F)) w q
      exact (congrArg (fun q => E (j + 1) hj F q c) e).trans (hE.gauge_invariant F (Cubes.mem_domains.2 hF) c hc _ (h𝔓 F q hq)
        (fun b => ⟨h1 _, h2 _⟩) _ (fun x => hw _) (e ▸ h𝔓 F _ hq'))
    bound := by
      intro X hX z hz q hq
      obtain ⟨F, hF, rfl, c, hc, rfl⟩ := exists_domain_point hj hX hz
      have h1 : linearSize D.toSeqDom (j + 1) (C.toTorus ((C.pi (j + 1) hj).unionSites F)) = (C.pi (j + 1) hj).linSize F :=
        D.linearSize_toTorus_unionSites hj (Or.inr hF)
      rw [regularTermFamily_apply D hj E hF rfl (D.ef_preimage_toTorus _) q c rfl, h1]
      exact hE.norm_le F (Cubes.mem_domains.2 hF) c hc _ (h𝔓 F q hq)
    sum_covariant := sum_regularTermFamily_isometry D hj E (𝔇 := pairsOver (S := D.toSeqDom) 𝔒) hS h𝔓
    grid_covariant := by
      intro t ht X hX hs z hz q U hq hq'
      obtain ⟨F, hF, rfl, c, hc, rfl⟩ := exists_domain_point hj hX hz
      obtain ⟨V, hV⟩ := exists_config_of_supported (D.ef_preimage_toTorus _) U
      refine regularTermFamily_translate D hj E ht hF hs hc rfl hz.1 fun hf u c' hu hc' hX' h e => ?_
      subst hu
      refine hE.translationCovariant F (Cubes.mem_domains.2 hF) hf u c hc c' hc' _ V (h𝔒 F q U V hq hV) (e ▸ h𝔒' hX' h _ _ _ hq' fun b => ?_)
      -- the gauge field of the translate
      have e1 := congrArg (fun p => PairOn.U p b) (pairOnEquiv_symm_translatePair (D.ef_preimage_toTorus _) ((C.pi (j + 1) hj).centre u) h
        ((C.pi (j + 1) hj).unionSites_vadd u F) (U, 0))
      exact e1.trans (PairOn.translate_U_eq _ hV b)
    perm_covariant := by
      intro P hP X hX z hz q U hq hqU hqJ hq'
      obtain ⟨F, hF, rfl, c, hc, rfl⟩ := exists_domain_point hj hX hz
      obtain ⟨V, hV⟩ := exists_config_of_supported (D.ef_preimage_toTorus _) U
      refine regularTermFamily_permute D hj E P hP hF rfl hz.1 fun c' hc' hX' h e => ?_
      refine hE.permutationCovariant P.σ F (Cubes.mem_domains.2 hF) c hc c' hc' _ V (h𝔒 F q U V hq hV) (fun b => ⟨hqU _, hqJ _⟩)
        (e q ▸ h𝔒' hX' h _ _ _ hq' fun b => ?_)
      exact (congrArg (fun p => PairOn.U p b) (e (U, 0))).trans (PairOn.transport_U_eq _ hV b)
    interior_local := by
      intro X hX z hz q hq q' hq' h₁ h₂
      obtain ⟨F, hF, rfl, c, hc, rfl⟩ := exists_domain_point hj hX hz
      rw [regularTermFamily_apply D hj E hF rfl (D.ef_preimage_toTorus _) _ c rfl, regularTermFamily_apply D hj E hF rfl (D.ef_preimage_toTorus _) q' c rfl]
      refine hE.interior_local F (Cubes.mem_domains.2 hF) c hc _ (h𝔓 F q hq) _ (h𝔓 F q' hq') ⟨funext fun b => congrFun h₁ _, fun b hb => h₂ _ ?_⟩
      exact isInteriorBond_fineSet_cast (D.ef_preimage_toTorus _) hb }

end Family

end WilsonLoop

end CoreLean
