module

public import CoreLean.WilsonLoop.Core.ClassSymmetry
public import CoreLean.WilsonLoop.Core.JoinedStepFamily
public import CoreLean.WilsonLoop.Core.OpenDomains
public import CoreLean.WilsonLoop.Core.OpenStepClass

@[expose] public section

/-!
# The Pairs at Which the Collected Terms Are Defined

The class of the second family at the scale `m` is formed from the set `𝒟_m` of the pairs at which the `𝐑`-terms collected at the scale `m` are defined
(`pairClass`). The transports of a pair under the symmetries of the grid are required to lie in the domains as well, so that the set is carried by them.

## Main Statements

* `orbitPairs`: the pairs at which the terms of one family are defined with their transports.
* `isPairClass_orbitPairs`: **they form an open class**.
* `carriedOn_orbitPairs`: they are carried by the symmetries of the grid of the cubes of a larger scale.
* `deep_mem_orbitPairs`: they contain the pairs of the constructions whose scale is larger by the depth of the collection.
* `collectedPairs`: the pairs for all the families which are collected at a scale, with the same properties.
-/

open Set Filter Topology
open scoped Classical Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SeqDom SequenceAverages SequenceOperators RetainedGauge RetainedUnit RetainedVariational PairConcrete LatticePaths
  SpaceStability MovedPlaquette RetainedSmallField SequenceIndex WalkFamilies WalkLocal GridMaps

variable {N : ℕ} [NeZero N] {S : SeqDom} {G : GaugeGroup N}

local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Torus" => Tor (ellT S.L S.mT)
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-- **The pairs at which the terms of a family are defined with their transports**, on the domains `X'` with `X'^{∼w} ⊆ X`. -/
def orbitPairs {i : ℕ} {hi : i ≤ S.k} (R : RTermFamily N (stepGrid S hi)) (r : CubeGrid (SequenceAverages.N0 S)) : RealPairSets S N := fun X =>
  {p | ∀ X', Cubes.IsConn X' → gset S i (Cubes.enlargeIter R.width X') ⊆ X → R.OrbitMem r X' (pairConfig S p.1, formValue S X p.1.2)}

variable {i : ℕ} {hi : i ≤ S.k} {R : RTermFamily N (stepGrid S hi)} {r r' : CubeGrid (SequenceAverages.N0 S)}
  {𝔘 : (X : Finset (stepGrid S hi).Idx) → Set (PairOn N (R.sites X))} {ϱ κ : ℝ}

omit [NeZero N] in
/-- The sites of the support of a term lie in the set. -/
theorem sites_subset_fineSet {X : Set Torus} {X' : Finset (stepGrid S hi).Idx} (h : gset S i (Cubes.enlargeIter R.width X') ⊆ X) :
    (R.sites X' : Set Fine) ⊆ fineSet S X := fun _ hx => h ((ef_mem_gset_iff hi).2 (CubeGrid.mem_unionSites.1 hx))

/-- The restriction of a transform is the transform of the restriction. -/
theorem pairRestrict_gaugePair {X : Set Torus} {Y : Finset Fine} (hY : (Y : Set Fine) ⊆ fineSet S X) (q : RetainedSmallField.PairOn (N := N) S X) (w : Fine → GLN) :
    pairRestrict Y (pairConfig S (gaugePair S w q), formValue S X (gaugePair S w q).2) = (pairRestrict Y (pairConfig S q, formValue S X q.2)).gauge w := by
  have hb : ∀ b : bondsIn Y, (b.1.1, b.1.2) ∈ supportBondSet S (fineSet S X) := fun b => ⟨hY (mem_bondsIn.1 b.2).1, hY (mem_bondsIn.1 b.2).2⟩
  ext b : 2
  · exact configValue_on S _ (hb b)
  · exact formValue_on S _ (hb b)

/-- **The pairs at which the terms are defined with their transports form an open class.** -/
theorem isPairClass_orbitPairs (hG : G.LieInput) (hR : R.IsBounded G 𝔘 r' ϱ κ) (ho : R.HasOpenDomains G) : IsPairClass G (orbitPairs R r) where
  nhds := fun X q U hq hqm => by
    have hf : ∀ X' : Finset (stepGrid S hi).Idx, ∀ h : LatticeSymm (stepGrid S hi).num, ∀ᶠ q' in 𝓝 q, q' ∈ PairManifold S G X → Cubes.IsConn X' →
        gset S i (Cubes.enlargeIter R.width X') ⊆ X → h ∈ (stepGrid S hi).gridSymms r → h.shift = 0 ∨ FitsHalfTorus (R.sites X') →
        ∀ (Y : Finset (stepGrid S hi).Idx) (_ : Y = X'.image h.site) (e : R.sites Y = (R.sites X').image ((stepGrid S hi).liftSymm h).site),
          (pairRestrict (R.sites X') (pairConfig S q', formValue S X q'.2)).transport ((stepGrid S hi).liftSymm h) e ∈ R.domain Y := by
      intro X' h
      by_cases hc : Cubes.IsConn X' ∧ gset S i (Cubes.enlargeIter R.width X') ⊆ X ∧ h ∈ (stepGrid S hi).gridSymms r ∧ (h.shift = 0 ∨ FitsHalfTorus (R.sites X'))
      swap
      · exact .of_forall fun q' _ h1 h2 h3 h4 => absurd ⟨h1, h2, h3, h4⟩ hc
      obtain ⟨h1, h2, h3, h4⟩ := hc
      have hs := (CubeGrid.mem_gridSymms.1 h3).1
      have e := R.sites_image h X'
      have hYd : X'.image h.site ∈ Cubes.domains (stepGrid S hi).num :=
        Cubes.mem_domains.2 ((h.cubeMap.isConn_image (Finset.subset_univ X')).2 h1)
      have hm : ∀ q' ∈ PairManifold S G X, ((pairRestrict (R.sites X') (pairConfig S q', formValue S X q'.2)).transport ((stepGrid S hi).liftSymm h) e).MemComplexified G :=
        fun q' hq' => PairOn.MemComplexified.transport hG fun b => ⟨pairConfig_mem S (fun b => (hq' b).1) _ _, PairTerms.formValue_mem (fun b => (hq' b).2) _ _⟩
      have hcU : ∀ μ x, Continuous fun q' : RetainedSmallField.PairOn (N := N) S X => pairConfig S q' μ x := fun μ x =>
        (continuous_apply x).comp ((continuous_apply μ).comp ((supportedConfigValue_continuous (S := S) (fineSet S X)).comp continuous_fst))
      have hcJ : ∀ μ x, Continuous fun q' : RetainedSmallField.PairOn (N := N) S X => formValue S X q'.2 μ x := fun μ x => by
        unfold formValue
        split_ifs with hb
        · exact (continuous_apply _).comp continuous_snd
        · exact continuous_const
      have hct : Continuous fun q' : RetainedSmallField.PairOn (N := N) S X =>
          ((pairRestrict (R.sites X') (pairConfig S q', formValue S X q'.2)).transport ((stepGrid S hi).liftSymm h) e).toAmbient := by
        refine Continuous.prodMk (continuous_pi fun b => ?_) (continuous_pi fun b => ?_)
        · refine Continuous.congr (Units.continuous_val.comp (hcU (PairOn.preBondIn _ e b).1.1 (PairOn.preBondIn _ e b).1.2)) fun q' => ?_
          exact (congrArg Units.val ((PairOn.transport_U _ b).trans (ite_eq_left (hs _)))).symm
        · refine Continuous.congr (hcJ (PairOn.preBondIn _ e b).1.1 (PairOn.preBondIn _ e b).1.2) fun q' => ?_
          exact ((PairOn.transport_J _ b).trans (ite_eq_left (hs _))).symm
      have h5 := hct.continuousAt.eventually (ho _ hYd _ (hq X' h1 h2 h h3 h4 _ rfl e) (hm q hqm))
      refine h5.mono fun q' h6 hq' _ _ _ _ Y hY e' => ?_
      subst hY
      exact h6 _ rfl (hm q' hq')
    have hall := (eventually_all (l := 𝓝 q)).2 fun X' => (eventually_all (l := 𝓝 q)).2 (hf X')
    exact hall.mono fun q' h1 hq' X' h2 h3 h h4 h5 => h1 X' h hq' h2 h3 h4 h5
  gauge := fun X q U hq w hw X' h1 h2 h h3 h4 Y hY e => by
    have hYd : Y ∈ Cubes.domains (stepGrid S hi).num := Cubes.mem_domains.2 (hY ▸ (h.cubeMap.isConn_image (Finset.subset_univ X')).2 h1)
    show (pairRestrict (R.sites X') (pairConfig S (gaugePair S w q), formValue S X (gaugePair S w q).2)).transport _ e ∈ _
    rw [pairRestrict_gaugePair (sites_subset_fineSet h2) q w, PairOn.transport_gauge]
    exact hR.gauge_mem Y hYd _ (hq X' h1 h2 h h3 h4 Y hY e) _ fun x => hw _
  interior := fun X q U hq q' h1 h2 X' h3 h4 => by
    refine (hq X' h3 h4).congr hR (Cubes.mem_domains.2 h3) (sites_subset_fineSet h4) (fun μ x _ => ?_) fun μ x hx => ?_
    · exact congrArg (fun V => supportedConfigValue S (fineSet S X) V μ x) h1
    · have hb : (μ, x) ∈ supportBondSet S (fineSet S X) := hx.1
      exact (formValue_on S _ hb).trans ((h2 ⟨(μ, x), hb⟩ hx).trans (formValue_on S _ hb).symm)

/-- **The set of these pairs is carried by the symmetries of the cubes of a larger scale**: without a translation, or on the domains in a set which fits in half
the torus. -/
theorem carriedOn_orbitPairs (hR : R.IsBounded G 𝔘 r' ϱ κ) {n : ℕ} (hn : n ≤ S.k) (hin : i ≤ n) {ρ' : CubeGrid (SequenceAverages.N0 S)} (hr : r.side ∣ ρ'.side)
    {h : LatticeSymm (stepGrid S hn).num} (hh : h ∈ (stepGrid S hn).gridSymms ρ') {W : Finset (scaleGrid S n).Idx}
    (hc : h.shift = 0 ∨ FitsHalfTorus ((stepGrid S hn).unionSites W)) (m : ℕ) : CarriedOn (gridLatSym hn h) (gset S n W) m (orbitPairs (N := N) R r) := by
  have hd : (stepGrid S hi).side ∣ (stepGrid S hn).side := pow_dvd_pow _ (Nat.add_le_add_left hin _)
  obtain ⟨k, hk⟩ : ∃ k, k = CubeGrid.refineSymm (stepGrid S hi) (stepGrid S hn) h := ⟨_, rfl⟩
  have hkl : (stepGrid S hi).liftSymm k = (stepGrid S hn).liftSymm h := hk ▸ CubeGrid.liftSymm_refineSymm h hd
  have hkm : k ∈ (stepGrid S hi).gridSymms r := hk ▸ CubeGrid.refineSymm_mem hh hd hr
  have hs := (CubeGrid.mem_gridSymms.1 hh).1
  have hks := (CubeGrid.mem_gridSymms.1 hkm).1
  have hg : gridLatSym hi k = gridLatSym hn h := by
    have e1 : k.perm = h.perm := congrArg LatticeSymm.perm hkl
    have e2 : (stepGrid S hi).centre k.shift = (stepGrid S hn).centre h.shift := congrArg LatticeSymm.shift hkl
    unfold gridLatSym
    simp only [e1, e2]
  intro X hX _ q U hq X' hX' hs'
  obtain ⟨X₁, rfl⟩ : ∃ X₁ : Finset (stepGrid S hi).Idx, X₁.image k.site = X' := ⟨Finset.image (α := (stepGrid S hi).Idx) k.invSite X',
    (Finset.image_image (α := (stepGrid S hi).Idx)).trans ((Finset.image_congr fun x _ => k.site_invSite x).trans Finset.image_id)⟩
  have h1 : Cubes.IsConn X₁ := (k.cubeMap.isConn_image (Finset.subset_univ X₁)).1 hX'
  have h2 : gset S i (Cubes.enlargeIter R.width X₁) ⊆ X := by
    have e1 : (gridLatSym hi k).E '' gset S i (Cubes.enlargeIter R.width X₁) = gset S i (Cubes.enlargeIter R.width (X₁.image k.site)) :=
      (image_gset hi hks _).trans (congrArg (gset S i) (Cubes.enlargeIter_image_site k R.width X₁).symm)
    have e2 := e1.subset.trans hs'
    rw [hg] at e2
    exact (image_subset_image_iff (gridLatSym hn h).E_inj).1 e2
  have hc' : k.shift = 0 ∨ FitsHalfTorus (R.sites X₁) := hc.imp (fun h0 => hk ▸ CubeGrid.refineSymm_shift_eq_zero h0) fun hf => hf.mono fun x hx =>
    CubeGrid.mem_unionSites.2 ((ef_mem_gset_iff hn).1 (hX (sites_subset_fineSet h2 hx)))
  refine (hq X₁ h1 h2).transport hR (Cubes.mem_domains.2 h1) hkm hc' rfl (W := univ) (subset_univ _) (σ := k.perm) rfl
    (f := fun x => (gridLatSym hn h).e x) (fun x => (gridLatSym_e hn hs x).trans (congrArg (fun l => l.site x) hkl).symm) (fun μ x _ => ?_) fun μ x _ => ?_
  · rw [show k.perm = (gridLatSym hn h).σ from congrArg LatticeSymm.perm hkl]
    exact (gridLatSym hn h).value_pair q μ x
  · rw [show k.perm = (gridLatSym hn h).σ from congrArg LatticeSymm.perm hkl]
    exact (gridLatSym hn h).value_second q μ x

/-- **The set contains the pairs of the constructions** whose scale is larger by the depth of the collection. -/
theorem deep_mem_orbitPairs {hG : G.LieInput} {Q : PairSetting hG S} {ρ : StepRadii} {r₀ r₁ c : ℝ} {𝓡 𝓡₀ 𝓒 : Set (Root S N)} {Dj m : ℕ}
    (hComplex : G.carrier ≤ G.complexified) (hL : 28 ≤ S.L) (hρ : ρ.IsValid N S.L) (hR : R.IsBounded G 𝔘 r' ϱ κ) (hD : IsDeepRadii S ρ r₀ r₁ c Dj i)
    (h𝓡 : IsRootClass Q ρ 𝓡 𝓒) (h𝓡₀ : AreDeepRoots 𝓡 𝓡₀ Dj i) (hm : i + Dj ≤ m) (hdef : R.IsDefinedOnJoined r Q ρ 𝓡) {X : Set Torus}
    {p : PairData S N × BaseForms N S} (h : JoinedToReal G {p | IsDeepPair Q ρ r₀ r₁ c 𝓡 𝓡₀ m X p} p) :
    (restrictPair S X p.1.Ub p.1.J, restrictSupport S (fineSet S X) p.1.U) ∈ orbitPairs R r X := by
  intro X' hX' hs
  have hsm := h.mem
  have h1 := hdef X' hX' (p.1.restrict i p.1.Ω (gset S i (Cubes.enlargeIter R.width X'))) p.2
    (h.restrict_formedSet hComplex hL hρ hD h𝓡 h𝓡₀ hs le_rfl hm)
    (hsm.interior.restrict hsm.separated.anti (by rw [hsm.scale]; omega) (by rw [hsm.set]; exact hs))
    ⟨hsm.separated.zero, fun l (hl : l < i) => hsm.separated.sep l (by rw [hsm.scale]; omega)⟩ rfl rfl
  refine h1.congr hR (Cubes.mem_domains.2 hX') (sites_subset_fineSet hs) (fun μ x hx => ?_) fun μ x hx => ?_
  · exact configValue_on S _ (show (μ, x) ∈ supportBondSet S (fineSet S X) from hx)
  · exact formValue_on S _ (show (μ, x) ∈ supportBondSet S (fineSet S X) from hx.1)

/-! ### All the collected families -/

/-- **The pairs `𝒟_m` at which the terms collected at the scale `m` are defined**, for a system of families and of grids. -/
def collectedPairs (R : ∀ i (hi : i ≤ S.k), RTermFamily N (stepGrid S hi)) (r : ∀ i, i ≤ S.k → CubeGrid (SequenceAverages.N0 S)) (I : ℕ → ℕ → Prop) (m : ℕ) : RealPairSets S N :=
  fun X => {p | ∀ i (hi : i ≤ S.k), I m i → p ∈ orbitPairs (R i hi) (r i hi) X}

theorem isPairClass_collectedPairs (hG : G.LieInput) {R : ∀ i (hi : i ≤ S.k), RTermFamily N (stepGrid S hi)} {r : ∀ i, i ≤ S.k → CubeGrid (SequenceAverages.N0 S)}
    {I : ℕ → ℕ → Prop} {m : ℕ} (hR : ∀ i (hi : i ≤ S.k), I m i → IsPairClass G (orbitPairs (R i hi) (r i hi))) : IsPairClass G (collectedPairs R r I m) where
  nhds := fun X q U hq hqm => by
    have h1 : ∀ i : Fin (S.k + 1), ∀ᶠ q' in 𝓝 q, q' ∈ PairManifold S G X → I m i → (q', U) ∈ orbitPairs (R i (Nat.lt_succ_iff.1 i.2)) (r i (Nat.lt_succ_iff.1 i.2)) X := fun i => by
      by_cases hI : I m i
      · exact ((hR i _ hI).nhds X q U (hq i _ hI) hqm).mono fun q' h hm _ => h hm
      · exact .of_forall fun q' _ h => absurd h hI
    exact ((eventually_all (l := 𝓝 q)).2 h1).mono fun q' h hm i hi hI => h ⟨i, Nat.lt_succ_of_le hi⟩ hm hI
  gauge := fun X q U hq w hw i hi hI => (hR i hi hI).gauge X q U (hq i hi hI) w hw
  interior := fun X q U hq q' h1 h2 i hi hI => (hR i hi hI).interior X q U (hq i hi hI) q' h1 h2

theorem carriedOn_collectedPairs {R : ∀ i (hi : i ≤ S.k), RTermFamily N (stepGrid S hi)} {r : ∀ i, i ≤ S.k → CubeGrid (SequenceAverages.N0 S)} {I : ℕ → ℕ → Prop}
    {g : LatSym S} {X₀ : Set Torus} {m : ℕ} (h : ∀ i (hi : i ≤ S.k), I m i → CarriedOn g X₀ m (orbitPairs (N := N) (R i hi) (r i hi))) :
    CarriedOn g X₀ m (collectedPairs R r I m) := fun X hX hd q U hq i hi hI => h i hi hI X hX hd q U (hq i hi hI)

end CoreLean.WilsonLoop

end
