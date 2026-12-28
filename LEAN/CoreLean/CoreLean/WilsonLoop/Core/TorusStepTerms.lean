module

public import CoreLean.WilsonLoop.Core.StepDensityGaps
public import CoreLean.WilsonLoop.Core.TorusNewTerms

@[expose] public section

/-!
# The New Regular Terms and the Gain on Two Tori

Two steps of one construction on tori of different sizes, whose old families agree on the small domains, have the same new regular terms `𝐄^{(n+1)}` and the same gain at pairs which correspond
under a small shift (`thm:small-field-step`(ii), `thm:collected-step`(ii)).

## Main Definitions

* `SameSystem`: two systems of cubes which differ only in the size of the torus.

## Main Statements

* `carriedBy_collected`, `carriedBy_class`: the classes of the pairs of the two densities are carried by a shift.
* `TorusStep.newE_shift`: **the terms of the first family on two tori**.
* `TorusStep.gain_shift`: **the gain on two tori**.
-/

open Set Filter
open scoped Classical Matrix Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean.WilsonLoop

open RetainedUnit Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge RetainedVariational MultiscaleAverages
  LatticePaths RelativeAverage WalkLocal PairConcrete WalkFamilies WalkBridge RetainedSmallField SequenceOperators GridMaps

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]

/-! ### Two systems -/

/-- **Two systems of cubes which differ only in the size of the torus.** -/
structure SameSystem (C₁ C₂ : CubeSystem) : Prop where
  k : C₂.k = C₁.k
  L : C₂.L = C₁.L
  eM : C₂.eM = C₁.eM
  eR : C₂.eR = C₁.eR

namespace SameSystem

variable {C₁ C₂ : CubeSystem} (h : SameSystem C₁ C₂)
include h

/-- The grids `𝗋_j` have the same sides. -/
theorem r_side {j : ℕ} (hj₁ : j ≤ C₁.k) (hj₂ : j ≤ C₂.k) : (C₂.r j hj₂).side = (C₁.r j hj₁).side := by
  rw [CubeSystem.r_side, CubeSystem.r_side, CubeSystem.M, CubeSystem.M, CubeSystem.R, CubeSystem.R, h.L, h.eM, h.eR]

end SameSystem

omit [NeZero N] [CompactSpace G.carrier] in
/-- The side of the grid `𝗋_{n+1}` is a multiple of the side of the cubes of the scale `n + 1`. -/
theorem pow_dvd_r_side {C : CubeSystem} {n : ℕ} (hk : n + 1 ≤ C.k) : C.L ^ (C.eM + n + 1) ∣ (C.r (n + 1) hk).side := by
  have h := C.pi_side_dvd_r hk
  rwa [CubeSystem.pi_side, CubeSystem.M, ← pow_add] at h

omit [NeZero N] in
/-- Families of `𝐑`-terms which agree do so on lattices of the same sizes. -/
theorem RTermFamily.Agrees.castGrid {n n' m m' : ℕ} [NeZero n] [NeZero n'] [NeZero m] [NeZero m'] {π : CubeGrid n} {π' : CubeGrid n'} {R : RTermFamily N π} {R' : RTermFamily N π'} {d : ℕ}
    (h : R.Agrees R' d) (e : n = m) (e' : n' = m') (ρ : CubeGrid m) (hρ : ρ.side = π.side) (ρ' : CubeGrid m') (hρ' : ρ'.side = π'.side) :
    (R.castGrid e ρ hρ).Agrees (R'.castGrid e' ρ' hρ') d := by
  subst e e'
  obtain rfl := CubeGrid.eq_of_side hρ
  obtain rfl := CubeGrid.eq_of_side hρ'
  exact h

section TwoTori

variable {C₁ C₂ : CubeSystem} {Φ : StepFrame C₁ G} {Φ' : StepFrame C₂ G}

/-- A pair with a representative is a pair of the regular terms of the density. -/
theorem StepFrame.HasClass.mem_regularPairs {C : CubeSystem} {Φ : StepFrame C G} (h : Φ.HasClass) {j : ℕ} {hj : j ≤ C.k} {Y : Set (Tor (ellT C.L C.mT))} (hY : IsLocDomain Φ.D₀.toSeqDom j Y)
    {F : Finset (C.pi j hj).Idx} (hF : fineSet Φ.D₀.toSeqDom Y = Site.cast Φ.D₀.size_eq_N0 '' ((C.pi j hj).unionSites F : Set (Site C.size))) {q : RetainedSmallField.PairOn (N := N) Φ.D₀.toSeqDom Y}
    (hq : q ∈ pairSpace₂ Φ.Q₀ j Y Φ.c.ᾱ₀ Φ.c.ᾱ₁) : (pairOnEquiv hF).symm q ∈ Φ.Sp.regularPairs Φ.c j hj F ∧ Y = C.toTorus ((C.pi j hj).unionSites F) := by
  obtain ⟨F₀, -, rfl⟩ := (Φ.D₀.isLocDomain_iff hj).1 hY
  have h1 : (C.pi j hj).unionSites F₀ = (C.pi j hj).unionSites F := by
    have hi : Function.Injective (Site.cast Φ.D₀.size_eq_N0) := fun x y h => (Site.cast_inj _).1 h
    refine Finset.coe_injective (Set.image_injective.2 hi ?_)
    exact (Φ.D₀.ef_preimage_toTorus ((C.pi j hj).unionSites F₀)).symm.trans hF
  obtain rfl := CubeGrid.unionSites_injective h1
  refine ⟨h.regular_of_mem j hj _ _ ?_, rfl⟩
  exact (Equiv.apply_symm_apply (pairOnEquiv hF) q).symm ▸ hq

variable {𝒲 : StepWorld Φ} {𝒲' : StepWorld Φ'} {n : ℕ} {hk₁ : n < C₁.k} {hk₂ : n < C₂.k}

/-- The sequences of the two steps have the same scales. -/
theorem SameSystem.sameScales (hS : SameSystem C₁ C₂) (𝒲 : StepWorld Φ) (𝒲' : StepWorld Φ') (hk₁ : n < C₁.k) (hk₂ : n < C₂.k) : SameScales Φ.D₀.toSeqDom Φ'.D₀.toSeqDom n where
  k_eq := hS.k
  L_eq := hS.L
  mM_eq := hS.eM
  lt_k := hk₁
  wide := 𝒲.wide
  wide' := 𝒲'.wide
  large := (𝒲.classes.numbers n hk₁.le).torus
  large' := by
    have h1 : 4 * (C₂.L ^ n + 2) < SequenceAverages.N0 Φ'.D₀.toSeqDom := (𝒲'.classes.numbers n hk₂.le).torus
    rw [hS.L] at h1
    exact h1

variable {Rf : ∀ j (hj : j ≤ C₁.k), RTermFamily N (C₁.pi j hj)} {Rf' : ∀ j (hj : j ≤ C₂.k), RTermFamily N (C₂.pi j hj)} {d : ℕ} {Y : Set (Site C₁.size)} (τ : LocalShift C₁.size C₂.size d Y)
  {hd : C₁.L ^ (C₁.eM + n + 1) ∣ d} {X₀ : Set (Site (SequenceAverages.N0 Φ.D₀.toSeqDom))} {h₀ : X₀ ⊆ Site.cast Φ.D₀.size_eq_N0 '' Y}

/-- **The pairs of the collected terms are carried by a shift**, if the families of the `𝐑`-terms agree on the small domains. -/
theorem carriedBy_collected (hS : SameSystem C₁ C₂) (𝒲 : StepWorld Φ) (𝒲' : StepWorld Φ') (hk₁ : n < C₁.k) (hk₂ : n < C₂.k) (e : 𝒲'.consts = 𝒲.consts) (hdr : (C₁.r (n + 1) hk₁).side ∣ d)
    (hRf : ∀ j (hj : j ≤ C₁.k), 1 ≤ j → j ≤ n → Φ.IsRFamily hj (Rf j hj))
    (hR : ∀ j (hj₁ : j ≤ C₁.k) (hj₂ : j ≤ C₂.k), 1 ≤ j → j ≤ n → (Rf j hj₁).Agrees (Rf' j hj₂) (C₁.r j hj₁).side) {Z : Set (Tor (ellT C₁.L C₁.mT))} (hZ : fineSet Φ.D₀.toSeqDom Z ⊆ X₀) :
    ∀ m ≤ n + 1, CarriedBy (τ.toGridMap Φ.D₀ Φ'.D₀ n hd h₀) Z m (Φ.collected Rf m) (Φ'.collected Rf' m) := by
  intro m hm
  have hdep : Φ'.c.collection.depth C₂ = Φ.c.collection.depth C₁ := congrArg StepConsts.depth e
  unfold StepFrame.collected
  rw [hdep]
  refine carriedBy_collectedPairs (G := G) (hS.sameScales 𝒲 𝒲' hk₁ hk₂) rfl rfl hm (fun i hi => by omega) hZ fun i hi hi' hI => ?_
  have him : i ≤ n := Nat.lt_succ_iff.1 ((𝒲.classes.lt_of_collected (hm.trans hk₁) hI).trans_le hm)
  have e1 : (Φ.rGrid i hi).side = (C₁.r i hi).side := (CubeGrid.exists_cast Φ.D₀.size_eq_N0 (C₁.r i hi)).choose_spec
  have e2 : (Φ'.rGrid i hi').side = (C₂.r i hi').side := (CubeGrid.exists_cast Φ'.D₀.size_eq_N0 (C₂.r i hi')).choose_spec
  refine ⟨e2.trans ((hS.r_side hi hi').trans e1.symm), fun μ => ?_, e1.symm ▸ (hR i hi hi' hI.1 him).castGrid Φ.D₀.size_eq_N0 Φ'.D₀.size_eq_N0 _ rfl _ rfl, ?_⟩
  · rw [e1]
    exact (Int.natCast_dvd_natCast.2 ((𝒲.rn.r_dvd n hk₁ i him hI.1).trans hdr)).trans (τ.dvd μ)
  · obtain ⟨𝔘, r, h1, -⟩ := (hRf i hi hI.1 him).bounded.castGrid_side Φ.D₀.size_eq_N0 (stepGrid Φ.D₀.toSeqDom hi) rfl
    exact ⟨𝔘, r, _, _, h1⟩

/-- **The classes of the recursion are carried by a shift.** -/
theorem carriedBy_class (hS : SameSystem C₁ C₂) (𝒲 : StepWorld Φ) (𝒲' : StepWorld Φ') (hk₁ : n < C₁.k) (hk₂ : n < C₂.k) (e : 𝒲'.consts = 𝒲.consts) (hdr : (C₁.r (n + 1) hk₁).side ∣ d)
    (hRf : ∀ j (hj : j ≤ C₁.k), 1 ≤ j → j ≤ n → Φ.IsRFamily hj (Rf j hj))
    (hR : ∀ j (hj₁ : j ≤ C₁.k) (hj₂ : j ≤ C₂.k), 1 ≤ j → j ≤ n → (Rf j hj₁).Agrees (Rf' j hj₂) (C₁.r j hj₁).side) {Z : Set (Tor (ellT C₁.L C₁.mT))} (hZ : fineSet Φ.D₀.toSeqDom Z ⊆ X₀) :
    ∀ m ≤ n + 1, CarriedBy (τ.toGridMap Φ.D₀ Φ'.D₀ n hd h₀) Z m (pairClass Φ.Q₀ (min Φ.c.ᾱ₀ Φ.c.ᾱ₁) (Φ.collected Rf) m) (pairClass Φ'.Q₀ (min Φ'.c.ᾱ₀ Φ'.c.ᾱ₁) (Φ'.collected Rf') m) := by
  have hβ : Φ'.Q₀.βd = Φ.Q₀.βd := 𝒲'.numbers.βd_eq.trans ((congrArg (fun K : StepConsts G => K.ν.βd) e).trans 𝒲.numbers.βd_eq.symm)
  have hα : min Φ'.c.ᾱ₀ Φ'.c.ᾱ₁ = min Φ.c.ᾱ₀ Φ.c.ᾱ₁ := congrArg (fun K : StepConsts G => min K.ᾱ₀ K.ᾱ₁) e
  rw [hα]
  exact carriedBy_pairClass hβ (hS.sameScales 𝒲 𝒲' hk₁ hk₂) hZ le_rfl (carriedBy_collected τ hS 𝒲 𝒲' hk₁ hk₂ e hdr hRf hR hZ)

namespace TorusStep

variable {Dc : DensityCouplings N C₁} {Dc' : DensityCouplings N C₂}

/-- The conditions of the comparison of two steps: the systems, the constants, the old families, and the domains. -/
structure IsShift (𝒯 : TorusStep 𝒲 hk₁ Rf Dc) (𝒯' : TorusStep 𝒲' hk₂ Rf' Dc') (F : Finset (C₁.pi (n + 1) hk₁).Idx) (F' : Finset (C₂.pi (n + 1) hk₂).Idx)
    (τ : LocalShift C₁.size C₂.size (C₁.r (n + 1) hk₁).side ((C₁.pi (n + 1) hk₁).unionSites F)) : Prop where
  same : SameSystem C₁ C₂
  consts : 𝒲'.consts = 𝒲.consts
  mem : F ∈ Cubes.domains (C₁.pi (n + 1) hk₁).num
  mem' : F' ∈ Cubes.domains (C₂.pi (n + 1) hk₂).num
  image : ((C₁.pi (n + 1) hk₁).unionSites F).image τ.map = (C₂.pi (n + 1) hk₂).unionSites F'
  rFamily : ∀ j (hj : j ≤ C₁.k), 1 ≤ j → j ≤ n → Φ.IsRFamily hj (Rf j hj)
  β : ∀ j, 1 ≤ j → j ≤ n → Dc'.β j = Dc.β j
  βc : ∀ j, 1 ≤ j → j ≤ n → Dc'.βc j = Dc.βc j
  rTerm : ∀ j (hj₁ : j ≤ C₁.k) (hj₂ : j ≤ C₂.k), 1 ≤ j → j ≤ n → (Rf j hj₁).Agrees (Rf' j hj₂) (C₁.r j hj₁).side
  regular : ∀ j (hj₁ : j ≤ C₁.k) (hj₂ : j ≤ C₂.k), 1 ≤ j → j ≤ n → (Dc.E j hj₁).Agrees (Dc'.E j hj₂) (Φ.Sp.regularPairs Φ.c j hj₁) (Φ'.Sp.regularPairs Φ'.c j hj₂) (C₁.r j hj₁).side
  regularC : ∀ j (hj₁ : j ≤ C₁.k) (hj₂ : j ≤ C₂.k), 1 ≤ j → j ≤ n →
    (Dc.Ec j hj₁).Agrees (Dc'.Ec j hj₂) (overPairs (torusOver Φ.D₀ hj₁ (Φ.openOver Rf j))) (overPairs (torusOver Φ'.D₀ hj₂ (Φ'.openOver Rf' j))) (C₁.r j hj₁).side

variable {𝒯 : TorusStep 𝒲 hk₁ Rf Dc} {𝒯' : TorusStep 𝒲' hk₂ Rf' Dc'} {F : Finset (C₁.pi (n + 1) hk₁).Idx} {F' : Finset (C₂.pi (n + 1) hk₂).Idx}
  {τ : LocalShift C₁.size C₂.size (C₁.r (n + 1) hk₁).side ((C₁.pi (n + 1) hk₁).unionSites F)}

/-- The grid map of the shift of a domain of the scale `n + 1`. -/
abbrev gridMap (Φ : StepFrame C₁ G) (Φ' : StepFrame C₂ G) (τ : LocalShift C₁.size C₂.size (C₁.r (n + 1) hk₁).side ((C₁.pi (n + 1) hk₁).unionSites F)) :
    GridMap Φ.D₀.toSeqDom Φ'.D₀.toSeqDom n (fineSet Φ.D₀.toSeqDom (C₁.toTorus ((C₁.pi (n + 1) hk₁).unionSites F))) :=
  τ.toGridMap Φ.D₀ Φ'.D₀ n (pow_dvd_r_side hk₁) (Φ.D₀.ef_preimage_toTorus ((C₁.pi (n + 1) hk₁).unionSites F)).le

namespace IsShift

variable (h : IsShift 𝒯 𝒯' F F' τ)
include h

theorem image_gridMap : (gridMap Φ Φ' τ).map '' fineSet Φ.D₀.toSeqDom (C₁.toTorus ((C₁.pi (n + 1) hk₁).unionSites F)) = fineSet Φ'.D₀.toSeqDom (C₂.toTorus ((C₂.pi (n + 1) hk₂).unionSites F')) :=
  (congrArg _ (Φ.D₀.ef_preimage_toTorus ((C₁.pi (n + 1) hk₁).unionSites F))).trans
    (((τ.toGridMap_image Φ.D₀ Φ'.D₀ (pow_dvd_r_side hk₁) (Φ.D₀.ef_preimage_toTorus ((C₁.pi (n + 1) hk₁).unionSites F)).le).2 h.image).trans (Φ'.D₀.ef_preimage_toTorus ((C₂.pi (n + 1) hk₂).unionSites F')).symm)

/-- **The old terms of the first family have the same values** at pairs with representatives. -/
theorem regular_eq {j : ℕ} (hj1 : 1 ≤ j) (hjn : j ≤ n) {Y : Set (Tor (ellT C₁.L C₁.mT))} {X₀ : Set (Site (SequenceAverages.N0 Φ.D₀.toSeqDom))} {h₀ : X₀ ⊆ Site.cast Φ.D₀.size_eq_N0 '' ((C₁.pi (n + 1) hk₁).unionSites F : Set (Site C₁.size))}
    (hYX : fineSet Φ.D₀.toSeqDom Y ⊆ Site.cast Φ.D₀.size_eq_N0 '' ((C₁.pi (n + 1) hk₁).unionSites F : Set (Site C₁.size))) (hY : IsLocDomain Φ.D₀.toSeqDom j Y)
    {Y' : Set (Tor (ellT C₂.L C₂.mT))} (hY' : IsLocDomain Φ'.D₀.toSeqDom j Y') (hYY : (τ.toGridMap Φ.D₀ Φ'.D₀ n (pow_dvd_r_side hk₁) h₀).map '' fineSet Φ.D₀.toSeqDom Y = fineSet Φ'.D₀.toSeqDom Y')
    {x : Site (SequenceAverages.N0 Φ.D₀.toSeqDom)} (hx : x ∈ fineSet Φ.D₀.toSeqDom Y) (hxT : Φ.D₀.toSeqDom.ef x ∈ Φ.D₀.toSeqDom.TL j) {q : RetainedSmallField.PairOn (N := N) Φ.D₀.toSeqDom Y}
    {q' : RetainedSmallField.PairOn (N := N) Φ'.D₀.toSeqDom Y'} (hqq : PairCorrOn (τ.toGridMap Φ.D₀ Φ'.D₀ n (pow_dvd_r_side hk₁) h₀) q q') (hq : q ∈ pairSpace₂ Φ.Q₀ j Y Φ.c.ᾱ₀ Φ.c.ᾱ₁) (hq' : q' ∈ pairSpace₂ Φ'.Q₀ j Y' Φ'.c.ᾱ₀ Φ'.c.ᾱ₁) :
    regularTermFamily Φ'.D₀ Dc'.E j Y' q' (Φ'.D₀.toSeqDom.ef ((τ.toGridMap Φ.D₀ Φ'.D₀ n (pow_dvd_r_side hk₁) h₀).map x)) = regularTermFamily Φ.D₀ Dc.E j Y q (Φ.D₀.toSeqDom.ef x) := by
  obtain ⟨j, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, (Nat.sub_add_cancel hj1).symm⟩
  have hj₁ : j + 1 ≤ C₁.k := hjn.trans hk₁.le
  have hj₂ : j + 1 ≤ C₂.k := hjn.trans hk₂.le
  exact regularTermFamily_shift τ h.same.L ((Nat.le_succ j).trans hjn) hj₁ hj₂ (𝒲.rn.r_dvd n hk₁ (j + 1) hjn hj1) (h.regular (j + 1) hj₁ hj₂ hj1 hjn) hY
    hYX hY' hYY hx hxT hqq (fun F₁ hF₁ => (𝒲.classes.mem_regularPairs hY hF₁ hq).1)
    fun F₁ hF₁ => (𝒲'.classes.mem_regularPairs hY' hF₁ hq').1

/-- **The old terms of the second family have the same values** at the pairs of the open classes. -/
theorem regularC_eq {j : ℕ} (hj1 : 1 ≤ j) (hjn : j ≤ n) {Y : Set (Tor (ellT C₁.L C₁.mT))} {X₀ : Set (Site (SequenceAverages.N0 Φ.D₀.toSeqDom))} {h₀ : X₀ ⊆ Site.cast Φ.D₀.size_eq_N0 '' ((C₁.pi (n + 1) hk₁).unionSites F : Set (Site C₁.size))}
    (hYX : fineSet Φ.D₀.toSeqDom Y ⊆ Site.cast Φ.D₀.size_eq_N0 '' ((C₁.pi (n + 1) hk₁).unionSites F : Set (Site C₁.size))) (hY : IsLocDomain Φ.D₀.toSeqDom j Y)
    {Y' : Set (Tor (ellT C₂.L C₂.mT))} (hY' : IsLocDomain Φ'.D₀.toSeqDom j Y') (hYY : (τ.toGridMap Φ.D₀ Φ'.D₀ n (pow_dvd_r_side hk₁) h₀).map '' fineSet Φ.D₀.toSeqDom Y = fineSet Φ'.D₀.toSeqDom Y')
    {x : Site (SequenceAverages.N0 Φ.D₀.toSeqDom)} (hx : x ∈ fineSet Φ.D₀.toSeqDom Y) (hxT : Φ.D₀.toSeqDom.ef x ∈ Φ.D₀.toSeqDom.TL j) {q : RetainedSmallField.PairOn (N := N) Φ.D₀.toSeqDom Y}
    {q' : RetainedSmallField.PairOn (N := N) Φ'.D₀.toSeqDom Y'} {U : SupportedConfig Φ.D₀.toSeqDom (fineSet Φ.D₀.toSeqDom Y) N} {U' : SupportedConfig Φ'.D₀.toSeqDom (fineSet Φ'.D₀.toSeqDom Y') N}
    (hqq : PairCorrOn (τ.toGridMap Φ.D₀ Φ'.D₀ n (pow_dvd_r_side hk₁) h₀) q q') (hq : (q, U) ∈ Φ.openOver Rf j Y) (hq' : (q', U') ∈ Φ'.openOver Rf' j Y') :
    regularTermFamily Φ'.D₀ Dc'.Ec j Y' q' (Φ'.D₀.toSeqDom.ef ((τ.toGridMap Φ.D₀ Φ'.D₀ n (pow_dvd_r_side hk₁) h₀).map x)) = regularTermFamily Φ.D₀ Dc.Ec j Y q (Φ.D₀.toSeqDom.ef x) := by
  obtain ⟨j, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, (Nat.sub_add_cancel hj1).symm⟩
  have hj₁ : j + 1 ≤ C₁.k := hjn.trans hk₁.le
  have hj₂ : j + 1 ≤ C₂.k := hjn.trans hk₂.le
  refine regularTermFamily_shift τ h.same.L ((Nat.le_succ j).trans hjn) hj₁ hj₂ (𝒲.rn.r_dvd n hk₁ (j + 1) hjn hj1) (h.regularC (j + 1) hj₁ hj₂ hj1 hjn) hY
    hYX hY' hYY hx hxT hqq (fun F₁ hF₁ => ?_) fun F₁ hF₁ => ?_
  · have e1 := (𝒲.classes.mem_regularPairs hY hF₁ ⟨U, hq.2⟩).2
    refine ⟨fun μ y => if hb : (μ, y) ∈ bondsIn ((C₁.pi (j + 1) hj₁).unionSites F₁) then U (bondsInEquivOfEq hF₁ ⟨(μ, y), hb⟩) else 1, (mem_torusOver_iff e1 hF₁ fun b => ?_).2 hq⟩
    rw [dite_eq_left (show (b.1.1, b.1.2) ∈ bondsIn ((C₁.pi (j + 1) hj₁).unionSites F₁) from b.2)]
  · have e1 := (𝒲'.classes.mem_regularPairs hY' hF₁ ⟨U', hq'.2⟩).2
    refine ⟨fun μ y => if hb : (μ, y) ∈ bondsIn ((C₂.pi (j + 1) hj₂).unionSites F₁) then U' (bondsInEquivOfEq hF₁ ⟨(μ, y), hb⟩) else 1, (mem_torusOver_iff e1 hF₁ fun b => ?_).2 hq'⟩
    rw [dite_eq_left (show (b.1.1, b.1.2) ∈ bondsIn ((C₂.pi (j + 1) hj₂).unionSites F₁) from b.2)]

omit h in
/-- The radii of the spaces of the old terms, for the step of the first family. -/
theorem spaceRadii₀ (𝒯 : TorusStep 𝒲 hk₁ Rf Dc) : 𝒯.X₀.SpaceRadii Φ.Q₀.Br Φ.c.ᾱ₀ Φ.c.ᾱ₁ :=
  ⟨𝒯.spaces_old.pos₀, 𝒯.spaces_old.pos₁, 𝒯.spaces_old.sum, 𝒯.spaces_old.seven, 𝒯.spaces_old.three, 𝒯.spaces_old.five⟩

variable {q : RetainedSmallField.PairOn (N := N) Φ.D₀.toSeqDom (C₁.toTorus ((C₁.pi (n + 1) hk₁).unionSites F))}
  {q' : RetainedSmallField.PairOn (N := N) Φ'.D₀.toSeqDom (C₂.toTorus ((C₂.pi (n + 1) hk₂).unionSites F'))}

/-- **The new terms of the first family on two tori** (`thm:small-field-step`(ii)). -/
theorem newE_eq (hq : q ∈ pairSpace₂ Φ.Q₀ (n + 1) (C₁.toTorus ((C₁.pi (n + 1) hk₁).unionSites F)) Φ.c.ᾱ₀ Φ.c.ᾱ₁) (hqq : PairCorrOn (gridMap Φ Φ' τ) q q') (z z') :
    𝒯'.X₀.newE (𝒲'.pot hk₂) Φ'.Q₀.Br 𝒲'.Br_eq (C₂.toTorus ((C₂.pi (n + 1) hk₂).unionSites F')) q' z' =
      𝒯.X₀.newE (𝒲.pot hk₁) Φ.Q₀.Br 𝒲.Br_eq (C₁.toTorus ((C₁.pi (n + 1) hk₁).unionSites F)) q z := by
  obtain ⟨U, A', hrep⟩ := hq
  have hloc := isLocDomain_toTorus (D := Φ.D₀) (hk := hk₁) h.mem
  have hloc' := isLocDomain_toTorus (D := Φ'.D₀) (hk := hk₂) h.mem'
  exact (newE_corr (K := 𝒲.consts) (K' := 𝒲'.consts) (n := n) (𝒢 := 𝒯.geo) (𝒢' := 𝒯'.geo) (𝒞 := 𝒯.𝒞₀) (𝒞' := 𝒯'.𝒞₀) h.consts 𝒲.hasCorr 𝒯.X₀ 𝒯'.X₀ (h0 := 𝒲.thr_pos n hk₁) (h1 := 𝒲.thr_le n hk₁) (h0' := 𝒲'.thr_pos n hk₂) (h1' := 𝒲'.thr_le n hk₂) rfl rfl
    𝒲.Br_eq 𝒲'.Br_eq 𝒯.g₀ 𝒯'.g₀ (fun j h1 h2 => (𝒯'.β₀ j h1 h2).trans ((h.β j h1 h2).trans (𝒯.β₀ j h1 h2).symm)) 𝒯.cut₀ 𝒯'.cut₀ (spaceRadii₀ 𝒯) (h.same.sameScales 𝒲 𝒲' hk₁ hk₂) hloc
    (toTorus_nonempty hk₁ h.mem) (𝒯.isTorus.Λ ▸ subset_univ _) (gridMap Φ Φ' τ) rfl hloc' (𝒯'.isTorus.Λ ▸ subset_univ _) h.image_gridMap (𝒪 := fun _ _ => univ) (𝒪' := fun _ _ => univ)
    (fun j _ _ Y q hq => by
      rw [(𝒯.full₀ j).set_eq] at hq
      obtain ⟨U, A', hr⟩ := hq
      exact ⟨U, A', mem_univ _, hr⟩)
    (fun _ _ _ _ _ _ _ _ _ _ _ _ _ => mem_univ _)
    (fun j h1 h2 Y hYZ hY Y' hY' hYY x hx hxT q q' U U' hqq _ hr _ hr' => by
      rw [𝒯.T₀ j h1 h2, 𝒯'.T₀ j h1 h2]
      exact h.regular_eq h1 h2 ((preimage_mono hYZ).trans (Φ.D₀.ef_preimage_toTorus ((C₁.pi (n + 1) hk₁).unionSites F)).le) hY hY' hYY hx hxT hqq ⟨U, hr⟩ ⟨U', hr'⟩)
    (fun j _ _ _ _ _ _ _ _ _ _ _ _ => (𝒯'.full₀ j).arg _ _) hrep (fun j _ _ _ _ _ => (𝒯.full₀ j).arg _ _) hqq).2 z z'

/-- **The new terms of the sum of the two families on two tori**, at the pairs of the open class. -/
theorem newE₁_eq {U : SupportedConfig Φ.D₀.toSeqDom (fineSet Φ.D₀.toSeqDom (C₁.toTorus ((C₁.pi (n + 1) hk₁).unionSites F))) N}
    (hq : (q, U) ∈ Φ.openOver Rf (n + 1) (C₁.toTorus ((C₁.pi (n + 1) hk₁).unionSites F))) (hqq : PairCorrOn (gridMap Φ Φ' τ) q q') (z z') :
    𝒯'.X₁.newE (𝒲'.pot hk₂) Φ'.Q₀.Br 𝒲'.Br_eq (C₂.toTorus ((C₂.pi (n + 1) hk₂).unionSites F')) q' z' =
      𝒯.X₁.newE (𝒲.pot hk₁) Φ.Q₀.Br 𝒲.Br_eq (C₁.toTorus ((C₁.pi (n + 1) hk₁).unionSites F)) q z := by
  obtain ⟨hcl, A', hrep⟩ := hq
  have hloc := isLocDomain_toTorus (D := Φ.D₀) (hk := hk₁) h.mem
  have hloc' := isLocDomain_toTorus (D := Φ'.D₀) (hk := hk₂) h.mem'
  have hs := h.same.sameScales 𝒲 𝒲' hk₁ hk₂
  have hc := carriedBy_class (hd := pow_dvd_r_side hk₁) (h₀ := (Φ.D₀.ef_preimage_toTorus ((C₁.pi (n + 1) hk₁).unionSites F)).le) τ h.same 𝒲 𝒲' hk₁ hk₂ h.consts dvd_rfl h.rFamily h.rTerm
    (Z := C₁.toTorus ((C₁.pi (n + 1) hk₁).unionSites F)) subset_rfl
  have hβ : Φ'.Q₀.βd = Φ.Q₀.βd := 𝒲'.numbers.βd_eq.trans ((congrArg (fun K : StepConsts G => K.ν.βd) h.consts).trans 𝒲.numbers.βd_eq.symm)
  have hα : min Φ'.c.ᾱ₀ Φ'.c.ᾱ₁ = min Φ.c.ᾱ₀ Φ.c.ᾱ₁ := congrArg (fun K : StepConsts G => min K.ᾱ₀ K.ᾱ₁) h.consts
  exact (newE_corr (K := 𝒲.consts) (K' := 𝒲'.consts) (n := n) (𝒢 := 𝒯.geo) (𝒢' := 𝒯'.geo) (𝒞 := 𝒯.𝒞₁) (𝒞' := 𝒯'.𝒞₁) h.consts 𝒲.hasCorr 𝒯.X₁ 𝒯'.X₁ (h0 := 𝒲.thr_pos n hk₁) (h1 := 𝒲.thr_le n hk₁) (h0' := 𝒲'.thr_pos n hk₂) (h1' := 𝒲'.thr_le n hk₂) rfl rfl
    𝒲.Br_eq 𝒲'.Br_eq 𝒯.g₁ 𝒯'.g₁ (fun j h1 h2 => (𝒯'.β₁ j h1 h2).trans ((congrArg₂ (· + ·) (h.β j h1 h2) (h.βc j h1 h2)).trans (𝒯.β₁ j h1 h2).symm)) 𝒯.cut₁ 𝒯'.cut₁ 𝒯.spaces_old hs hloc
    (toTorus_nonempty hk₁ h.mem) (𝒯.isTorus.Λ ▸ subset_univ _) (gridMap Φ Φ' τ) rfl hloc' (𝒯'.isTorus.Λ ▸ subset_univ _) h.image_gridMap
    (𝒪 := pairClass Φ.Q₀ (min Φ.c.ᾱ₀ Φ.c.ᾱ₁) (Φ.collected Rf)) (𝒪' := pairClass Φ'.Q₀ (min Φ'.c.ᾱ₀ Φ'.c.ᾱ₁) (Φ'.collected Rf'))
    (fun j h1 h2 Y q hq => by
      obtain ⟨U, hU⟩ := 𝒯.set₁ j h1 h2 Y q hq
      rw [congrFun (𝒯.over₁ j h1 h2) Y] at hU
      obtain ⟨h3, A', h4⟩ := hU
      exact ⟨U, A', h3, h4⟩)
    (fun j _ h2 => hc j (h2.trans (Nat.le_succ n)))
    (fun j h1 h2 Y hYZ hY Y' hY' hYY x hx hxT q q' U U' hqq hO hr hO' hr' => by
      rw [𝒯.T₁ j h1 h2, 𝒯'.T₁ j h1 h2, regularTermFamily_add, regularTermFamily_add]
      exact congrArg₂ (· + ·) (h.regular_eq h1 h2 ((preimage_mono hYZ).trans (Φ.D₀.ef_preimage_toTorus ((C₁.pi (n + 1) hk₁).unionSites F)).le) hY hY' hYY hx hxT hqq ⟨U, hr⟩ ⟨U', hr'⟩) (h.regularC_eq h1 h2 ((preimage_mono hYZ).trans (Φ.D₀.ef_preimage_toTorus ((C₁.pi (n + 1) hk₁).unionSites F)).le) hY hY' hYY hx hxT hqq ⟨hO, hr⟩ ⟨hO', hr'⟩))
    (fun j h1 h2 => by
      rw [𝒯.args₁ j h1 h2, 𝒯'.args₁ j h1 h2, hα]
      exact (hα ▸ hc j (h2.trans (Nat.le_succ n))).moveArgs hβ hs subset_rfl h2)
    hrep (fun j h1 h2 Y hYZ hY => by
      rw [congrFun (𝒯.args₁ j h1 h2) Y]
      exact (mem_pairClass.1 hcl).2 j (Nat.lt_succ_iff.2 h2) h1 Y hYZ hY) hqq).2 z z'

/-- **The gain on two tori** (`thm:collected-step`(ii)), at the pairs of the open class. -/
theorem gain_eq {U : SupportedConfig Φ.D₀.toSeqDom (fineSet Φ.D₀.toSeqDom (C₁.toTorus ((C₁.pi (n + 1) hk₁).unionSites F))) N}
    (hq : (q, U) ∈ Φ.openOver Rf (n + 1) (C₁.toTorus ((C₁.pi (n + 1) hk₁).unionSites F))) (hqq : PairCorrOn (gridMap Φ Φ' τ) q q') (z z') :
    gain (𝒢 := 𝒯'.geo) 𝒯'.X₀ 𝒯'.X₁ (𝒲'.pot hk₂) Φ'.Q₀.Br 𝒲'.Br_eq (C₂.toTorus ((C₂.pi (n + 1) hk₂).unionSites F')) q' z' =
      gain (𝒢 := 𝒯.geo) 𝒯.X₀ 𝒯.X₁ (𝒲.pot hk₁) Φ.Q₀.Br 𝒲.Br_eq (C₁.toTorus ((C₁.pi (n + 1) hk₁).unionSites F)) q z :=
  congrArg₂ (· - ·) (h.newE₁_eq hq hqq z z') (h.newE_eq ⟨U, hq.2⟩ hqq z z')

end IsShift

end TorusStep

end TwoTori

end CoreLean.WilsonLoop

end
