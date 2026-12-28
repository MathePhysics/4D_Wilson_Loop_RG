module

public import CoreLean.WilsonLoop.Core.TorusInput
public import CoreLean.WilsonLoop.Core.TorusStepTerms
public import CoreLean.WilsonLoop.Core.StepDensityGaps

@[expose] public section

/-!
# The New `𝐑`-Terms of a Step of the Density on Two Tori

The new `𝐑`-terms of a step are formed at the pairs of the sets `createdDat`, and their values are given by the fluctuation integral of the step. A shift of a domain of the scale `n + 1` between two
tori with the same constants carries these sets, and the values agree (`cor:step-r-invariance`(ii)).

## Main Statements

* `TorusStep.IsShift.created_shift`: **the pairs at which the new terms are formed, and the values, on two tori**.
-/

open Set Filter
open scoped Classical Matrix Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean.WilsonLoop

open RetainedUnit Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge RetainedVariational MultiscaleAverages
  LatticePaths RelativeAverage WalkLocal PairConcrete WalkFamilies WalkBridge RetainedSmallField SequenceOperators GridMaps
open Cubes CubeGrid Blocks

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {C₁ C₂ : CubeSystem} {Φ : StepFrame C₁ G} {Φ' : StepFrame C₂ G} {𝒲 : StepWorld Φ} {𝒲' : StepWorld Φ'} {n : ℕ}
  {hk₁ : n < C₁.k} {hk₂ : n < C₂.k} {Rf : ∀ j (hj : j ≤ C₁.k), RTermFamily N (C₁.pi j hj)} {Rf' : ∀ j (hj : j ≤ C₂.k), RTermFamily N (C₂.pi j hj)}

namespace TorusStep

variable {Dc : DensityCouplings N C₁} {Dc' : DensityCouplings N C₂} {𝒯 : TorusStep 𝒲 hk₁ Rf Dc} {𝒯' : TorusStep 𝒲' hk₂ Rf' Dc'} {F : Finset (C₁.pi (n + 1) hk₁).Idx} {F' : Finset (C₂.pi (n + 1) hk₂).Idx}
  {τ : LocalShift C₁.size C₂.size (C₁.r (n + 1) hk₁).side ((C₁.pi (n + 1) hk₁).unionSites F)}

/-- Every cube of the scale `n + 1` lies in the region of a step on the torus. -/
theorem mem_ΛF (𝒯 : TorusStep 𝒲 hk₁ Rf Dc) (F : Finset (scaleGrid Φ.D₀.toSeqDom (n + 1)).Idx) : F ⊆ 𝒯.X₁.ΛF :=
  (gset_subset_iff (S := Φ.D₀.toSeqDom) hk₁).1 ((subset_univ _).trans (𝒯.X₁.gset_ΛF.trans 𝒯.isTorus.Λ).superset)

/-- **The pairs at which the new `𝐑`-terms are formed are carried by a shift, and the values agree** (`cor:step-r-invariance`(ii)). -/
theorem IsShift.created_shift (h : IsShift 𝒯 𝒯' F F' τ) (hRf' : ∀ j (hj : j ≤ C₂.k), 1 ≤ j → j ≤ n → Φ'.IsRFamily hj (Rf' j hj)) {q : PairOn N (termSites (C₁.pi (n + 1) hk₁) 0 F)}
    {q' : PairOn N (termSites (C₂.pi (n + 1) hk₂) 0 F')} (hqq : τ.Corr q q')
    (hq : q ∈ FluctStepRead.createdDat 𝒯.X₁ hk₁ (FluctStep.createdInput 𝒯.old 𝒯.source 𝒯.nums) Φ.Q₀.one_le_Br (Φ.c.fR / 2 * Φ.c.α₀ (n + 1)) (Φ.c.fR / 2 * Φ.c.α₁ (n + 1)) F) :
    q' ∈ FluctStepRead.createdDat 𝒯'.X₁ hk₂ (FluctStep.createdInput 𝒯'.old 𝒯'.source 𝒯'.nums) Φ'.Q₀.one_le_Br (Φ'.c.fR / 2 * Φ'.c.α₀ (n + 1)) (Φ'.c.fR / 2 * Φ'.c.α₁ (n + 1)) F' ∧
      FluctStepRead.createdVal 𝒯'.X₁ (𝒲'.pot hk₂) hk₂ (FluctStep.createdInput 𝒯'.old 𝒯'.source 𝒯'.nums) F' q' =
        FluctStepRead.createdVal 𝒯.X₁ (𝒲.pot hk₁) hk₁ (FluctStep.createdInput 𝒯.old 𝒯.source 𝒯.nums) F q := by
  have hF : (scaleGrid Φ.D₀.toSeqDom (n + 1)).Conn F := Cubes.mem_domains.1 h.mem
  have hF' : (scaleGrid Φ'.D₀.toSeqDom (n + 1)).Conn F' := Cubes.mem_domains.1 h.mem'
  have hΛ := 𝒯.mem_ΛF F
  have hΛ' := 𝒯'.mem_ΛF F'
  have hs := h.same.sameScales 𝒲 𝒲' hk₁ hk₂
  have hd := pow_dvd_r_side hk₁
  have hZ : fineSet Φ.D₀.toSeqDom (𝒯.X₁.gs F) = Site.cast Φ.D₀.size_eq_N0 '' ((C₁.pi (n + 1) hk₁).unionSites F : Set (Site C₁.size)) := fineSet_gset_cast Φ.D₀ hk₁ F
  have hZ' : fineSet Φ'.D₀.toSeqDom (𝒯'.X₁.gs F') = Site.cast Φ'.D₀.size_eq_N0 '' ((C₂.pi (n + 1) hk₂).unionSites F' : Set (Site C₂.size)) := fineSet_gset_cast Φ'.D₀ hk₂ F'
  let σ : GridMap Φ.D₀.toSeqDom Φ'.D₀.toSeqDom n (fineSet Φ.D₀.toSeqDom (𝒯.X₁.gs F)) := τ.toGridMap Φ.D₀ Φ'.D₀ n hd hZ.le
  have hon : σ.map '' fineSet Φ.D₀.toSeqDom (𝒯.X₁.gs F) = fineSet Φ'.D₀.toSeqDom (𝒯'.X₁.gs F') :=
    (congrArg _ hZ).trans (((τ.toGridMap_image Φ.D₀ Φ'.D₀ hd hZ.le).2 h.image).trans hZ'.symm)
  have hpp : PairCorrOn σ (FluctStepRead.readPair 𝒯.X₁ hk₁ F q) (FluctStepRead.readPair 𝒯'.X₁ hk₂ F' q') := hqq.pairCorrOn hZ hZ'
  have hc := carriedBy_class (hd := hd) (h₀ := hZ.le) τ h.same 𝒲 𝒲' hk₁ hk₂ h.consts dvd_rfl h.rFamily h.rTerm (Z := 𝒯.X₁.gs F) subset_rfl
  have hβ : Φ'.Q₀.βd = Φ.Q₀.βd := 𝒲'.numbers.βd_eq.trans ((congrArg (fun K : StepConsts G => K.ν.βd) h.consts).trans 𝒲.numbers.βd_eq.symm)
  have hα : min Φ'.c.ᾱ₀ Φ'.c.ᾱ₁ = min Φ.c.ᾱ₀ Φ.c.ᾱ₁ := congrArg (fun K : StepConsts G => min K.ᾱ₀ K.ᾱ₁) h.consts
  have htb : 𝒯'.tb = 𝒯.tb := by
    rw [𝒯'.tb_eq, 𝒯.tb_eq, 𝒯'.g₁, 𝒯.g₁]
    exact congrArg (fun K : StepConsts G => 3 / 5 * (5 / 3 * K.s.ϑ n / K.s.g n)) h.consts
  -- the old `𝐑`-terms
  have hRP : ∀ i ∈ 𝒯.old.T, coarseSet Φ.D₀.toSeqDom 𝒯.geo.step.lt_k i.hat ⊆ F → (i.map σ : FinerIdx 𝒯'.geo.step.lt_k.le) ∈ 𝒯'.old.T → ∀ Q Q', PairsCorr σ i.dom Q Q' → Q ∈ (𝒯.old.R i.1).pairSet i.2 →
      Q' ∈ (𝒯'.old.R (i.map σ : FinerIdx 𝒯'.geo.step.lt_k.le).1).pairSet (i.map σ : FinerIdx 𝒯'.geo.step.lt_k.le).2 ∧
        (𝒯'.old.R (i.map σ : FinerIdx 𝒯'.geo.step.lt_k.le).1).onPairs (i.map σ : FinerIdx 𝒯'.geo.step.lt_k.le).2 Q' = (𝒯.old.R i.1).onPairs i.2 Q := by
    intro i hi hiF hi' Q Q' hQQ hQ
    obtain ⟨-, -, hj1, -⟩ := (𝒯.old_T i).1 hi
    have hjn : (i.1 : ℕ) ≤ n := Nat.lt_succ_iff.1 i.1.2
    have hj₁ : (i.1 : ℕ) ≤ C₁.k := hjn.trans hk₁.le
    have hj₂ : (i.1 : ℕ) ≤ C₂.k := hjn.trans hk₂.le
    have hA : (𝒯.old.R i.1).Agrees (𝒯'.old.R i.1) (C₁.r i.1 hj₁).side := by
      rw [𝒯.old_R, 𝒯'.old_R]
      exact (h.rTerm i.1 hj₁ hj₂ hj1 hjn).castGrid Φ.D₀.size_eq_N0 Φ'.D₀.size_eq_N0 _ rfl _ rfl
    obtain ⟨𝔘, r, hb, -⟩ := 𝒯.old.bounded i hi
    have hP := hA.pairs_map (τ := σ) hs rfl rfl (fun μ => (Int.natCast_dvd_natCast.2 (𝒲.rn.r_dvd n hk₁ i.1 hjn hj1)).trans (τ.dvd μ)) hb i.1.2.le (𝒯.old.mem i hi).1 (𝒯'.old.mem _ hi').1
      (fun x hx => i.dom_subset_coarse hiF hx) hb.sites_subset hQQ
    exact ⟨hP.1.1 hQ, hP.2 hQ⟩
  have H := newR_corr (K := 𝒲.consts) (K' := 𝒲'.consts) (n := n) (𝒢 := 𝒯.geo) (𝒢' := 𝒯'.geo) (𝒞 := 𝒯.𝒞₁) (𝒞' := 𝒯'.𝒞₁) (X := 𝒯.X₁) (X' := 𝒯'.X₁) (O := 𝒯.obj) (O' := 𝒯'.obj) h.consts 𝒲.hasCorr
    𝒲.hasWalks (h0 := 𝒲.thr_pos n hk₁) (h1 := 𝒲.thr_le n hk₁) (h0' := 𝒲'.thr_pos n hk₂) (h1' := 𝒲'.thr_le n hk₂) rfl rfl Φ.Q₀.one_le_Br Φ'.Q₀.one_le_Br 𝒯.g₁ 𝒯'.g₁
    (fun j h1 h2 => (𝒯'.β₁ j h1 h2).trans ((congrArg₂ (· + ·) (h.β j h1 h2) (h.βc j h1 h2)).trans (𝒯.β₁ j h1 h2).symm)) 𝒯.cut₁ 𝒯'.cut₁ 𝒯.spaces_old hs 𝒯.isTorus.OD hΛ hF σ rfl hΛ' hF' hon
    (𝒪 := pairClass Φ.Q₀ (min Φ.c.ᾱ₀ Φ.c.ᾱ₁) (Φ.collected Rf)) (𝒪' := pairClass Φ'.Q₀ (min Φ'.c.ᾱ₀ Φ'.c.ᾱ₁) (Φ'.collected Rf'))
    (fun j h1 h2 Y q hq => by
      obtain ⟨U, hU⟩ := 𝒯.set₁ j h1 h2 Y q hq
      rw [congrFun (𝒯.over₁ j h1 h2) Y] at hU
      obtain ⟨h3, A', h4⟩ := hU
      exact ⟨U, A', h3, h4⟩)
    (fun j _ h2 => hc j (h2.trans (Nat.le_succ n)))
    (fun j h1 h2 Y hYZ hY Y' hY' hYY x hx hxT q q' U U' hqq hO hr hO' hr' => by
      rw [𝒯.T₁ j h1 h2, 𝒯'.T₁ j h1 h2, regularTermFamily_add, regularTermFamily_add]
      have hYX := (preimage_mono hYZ).trans hZ.le
      exact congrArg₂ (· + ·) (h.regular_eq h1 h2 hYX hY hY' hYY hx hxT hqq ⟨U, hr⟩ ⟨U', hr'⟩) (h.regularC_eq h1 h2 hYX hY hY' hYY hx hxT hqq ⟨hO, hr⟩ ⟨hO', hr'⟩))
    (fun j h1 h2 => by
      rw [𝒯.args₁ j h1 h2, 𝒯'.args₁ j h1 h2, hα]
      exact (hα ▸ hc j (h2.trans (Nat.le_succ n))).moveArgs hβ hs subset_rfl h2)
    𝒯.mv_eq 𝒯'.mv_eq htb 𝒯.source 𝒯'.source 𝒯.nums 𝒯'.nums (good := 𝒲.good) 𝒯.grid 𝒯.old_T 𝒯'.old_T hRP hpp (congrArg (fun K : StepConsts G => K.fR / 2 * K.α₀ (n + 1)) h.consts)
    (congrArg (fun K : StepConsts G => K.fR / 2 * K.α₁ (n + 1)) h.consts) 𝒯.spaces_new hq
  have e1 : FluctStepRead.createdVal 𝒯.X₁ (𝒲.pot hk₁) hk₁ (FluctStep.createdInput 𝒯.old 𝒯.source 𝒯.nums) F q =
      FluctStep.createdR (𝒲.pot hk₁) (FluctStep.createdInput 𝒯.old 𝒯.source 𝒯.nums) hΛ hF (FluctStepRead.readPair 𝒯.X₁ hk₁ F q) := dite_eq_left (And.intro hΛ hF)
  have e2 : FluctStepRead.createdVal 𝒯'.X₁ (𝒲'.pot hk₂) hk₂ (FluctStep.createdInput 𝒯'.old 𝒯'.source 𝒯'.nums) F' q' =
      FluctStep.createdR (𝒲'.pot hk₂) (FluctStep.createdInput 𝒯'.old 𝒯'.source 𝒯'.nums) hΛ' hF' (FluctStepRead.readPair 𝒯'.X₁ hk₂ F' q') := dite_eq_left (And.intro hΛ' hF')
  exact ⟨H.1, e2.trans ((H.2 (𝒯.localDom_sub h.rFamily hΛ _ hq) (𝒯'.localDom_sub hRf' hΛ' _ H.1)).trans e1.symm)⟩

end TorusStep

end CoreLean.WilsonLoop

end
