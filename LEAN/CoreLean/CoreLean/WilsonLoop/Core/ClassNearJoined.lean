module

public import CoreLean.WilsonLoop.Core.RegionClass
public import CoreLean.WilsonLoop.Core.MoveRead
public import CoreLean.WilsonLoop.Core.LayerArgPotentials
public import CoreLean.WilsonLoop.Core.PairArgsClass

@[expose] public section

/-!
# The arguments near a joined pair lie in an open class

Core, `cor:second-family-pairs` with the hypothesis (d′), at the pairs of a new boundary term: if the pair on `X` of a joined pair of the step belongs to an open class of pairs with a gauge field, then
so do the pairs on `X` of all arguments near a representative of a transform of the joined pair.

* `RepArgs.classRead`: the arguments whose pair on `X` lies in the class.
* `isGoodAt_classRead`: the theorem.
-/

open Set Filter

open scoped Classical Matrix Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean.WilsonLoop

open RetainedUnit Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge RetainedVariational MultiscaleAverages
  LatticePaths RelativeAverage WalkLocal PairConcrete WalkFamilies WalkBridge RetainedSmallField SequenceOperators

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {hG : G.LieInput} {S : SeqDom} {i : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

variable (G) in
/-- **The arguments whose pair on `X`, with the gauge field, lies in a class.** -/
def RepArgs.classRead (𝒪 : RealPairSets S N) (X : Set (Tor (ellT S.L S.mT))) : Set (RepArgs N (SequenceAverages.N0 S) i) :=
  {x | x.IsBase G → x.LieForms G → (x.layerPair X, restrictSupport S (fineSet S X) x.U) ∈ 𝒪 X}

/-- The pair of an argument with a base has values in `G^c` and `𝔤^c`. -/
theorem RepArgs.layerPair_mem_pairManifold (hle : G.carrier ≤ G.complexified) {x : RepArgs N (SequenceAverages.N0 S) i} (hb : x.IsBase G) (hl : x.LieForms G)
    (X : Set (Tor (ellT S.L S.mT))) (hG : G.LieInput) : x.layerPair X ∈ PairManifold S G X := fun b =>
  have h := RepArgs.isComplexPair hG hle hb hl b.val.1 b.val.2
  ⟨h.1, h.2⟩

/-- The pair of the arguments on `X` is continuous in the coordinates. -/
theorem RepArgs.continuous_layerPair (x : RepArgs N (SequenceAverages.N0 S) i) (X : Set (Tor (ellT S.L S.mT))) :
    Continuous fun z : RepCoords hG (SequenceAverages.N0 S) i => (x.ofCoords z).layerPair X := by
  refine Continuous.prodMk (continuous_pi fun b => ?_) (continuous_pi fun b => ?_)
  · have h1 : Continuous fun z : RepCoords hG (SequenceAverages.N0 S) i => (z.1 b.val.1 b.val.2 : Mat) :=
      continuous_subtype_val.comp ((continuous_apply b.val.2).comp ((continuous_apply b.val.1).comp continuous_fst))
    exact (continuous_expU.comp ((h1.const_smul (aC S)).const_smul Complex.I)).mul continuous_const
  · exact continuous_iff_continuousAt.2 fun z => (RepArgs.analyticAt_current z b.val.1 b.val.2).continuousAt

/-- **The class is read at all arguments near an argument which has its pair in the class.** -/
theorem RepArgs.eventually_mem_classRead (hle : G.carrier ≤ G.complexified) {𝒪 : RealPairSets S N} (h𝒪 : IsPairClass G 𝒪) {X : Set (Tor (ellT S.L S.mT))}
    {x : RepArgs N (SequenceAverages.N0 S) i} (hb : x.IsBase G) (hl : x.LieForms G) (hh : ∀ l μ y, x.h l μ y ∈ G.lieC)
    (h : (x.layerPair X, restrictSupport S (fineSet S X) x.U) ∈ 𝒪 X) : ∀ᶠ z in 𝓝 (x.coords hG), x.ofCoords z ∈ RepArgs.classRead G 𝒪 X := by
  have e0 : x.ofCoords (x.coords hG) = x := RepArgs.ofCoords_coords hl.1 hl.2 hh
  have h1 := h𝒪.nhds X _ _ h (RepArgs.layerPair_mem_pairManifold hle hb hl X hG)
  have h2 : Tendsto (fun z : RepCoords hG (SequenceAverages.N0 S) i => (x.ofCoords z).layerPair X) (𝓝 (x.coords hG)) (𝓝 (x.layerPair X)) := by
    have h3 := (x.continuous_layerPair (hG := hG) X).continuousAt (x := x.coords hG)
    rwa [ContinuousAt, e0] at h3
  exact (h2.eventually h1).mono fun z hz hb' hl' => hz (RepArgs.layerPair_mem_pairManifold hle hb' hl' X hG)

section Good

variable {R' : ℕ} {hR' : 1 ≤ R'} {Ω' : ℕ → Set (Tor (ellT S.L S.mT))} {h0 : Ω' 0 = univ} {h1 : ∀ j, Ω' (j + 1) ⊆ Ω' j} {h2 : ∀ j, S.k < j → Ω' j = ∅}
  {h3 : ∀ j, 1 ≤ j → j ≤ S.k → ∃ C : Set (Tor (ellT S.L S.mT)),
    C ⊆ Lat (ellT S.L S.mT) ((S.L ^ S.mM : ℕ) * sp S.L S.k j) ∧ Ω' j = ⋃ c ∈ C, cell ((S.L ^ S.mM : ℕ) * sp S.L S.k j) c}
  {h4 : ∀ j, 1 ≤ j → j < S.k → (Ω' j)ᶜ.Nonempty → (Ω' (j + 1)).Nonempty → ((R' * S.L ^ S.mM : ℕ) : ℝ) * sp S.L S.k j < setDist (Ω' j)ᶜ (Ω' (j + 1))}

set_option hygiene false in
local notation "S'" => setDomains S R' hR' Ω' h0 h1 h2 h3 h4

variable {Q : PairSetting hG (S')} {Y W : Finset (Site (SequenceAverages.N0 S))} {Yt Ys : Set (Tor (ellT S.L S.mT))} {t₀ ν₁ γ₀ : ℝ}
  {Ωb : ℕ → Finset (Site (SequenceAverages.N0 S))} {Sb : ℕ → Set (Fin 4 × Site (SequenceAverages.N0 S))} {ad : Set (Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ)}
  {P : PairData (S') N} {F : BaseForms N (S')} {Rb : Fin i → Set (Fin 4 × Site (SequenceAverages.N0 S))} {rb : BoundaryRadii}

/-- **The arguments near the representatives of a joined pair have their pairs on `X` in an open class**, if the pair on `X` of the joined pair belongs to the class. -/
theorem isGoodAt_classRead (hle : G.carrier ≤ G.complexified) {𝒪 : RealPairSets S N} (h𝒪 : IsPairClass G 𝒪) {X : Set (Tor (ellT S.L S.mT))} (hXP : X ⊆ P.X)
    (hXW : ∀ y ∈ fineSet S X, y ∈ Y ∩ W) (hP : ((restrictPair S X P.Ub P.J, restrictSupport S (fineSet S X) P.U) :
      RetainedSmallField.PairOn (N := N) S X × SupportedConfig S (fineSet S X) N) ∈ 𝒪 X) :
    IsGoodAt Q (RepArgs.classRead G 𝒪 X) Y W Rb Yt Ys t₀ ν₁ γ₀ Ωb rb Sb ad P F := by
  intro r h _ _ _ u hu _ x hx _ hxr hxh hxU
  have hXP' : ∀ {μ y}, y ∈ bondsOf (fineSet S X) μ → y ∈ bondsOf (fineSet S P.X) μ := fun hy => ⟨hXP hy.1, hXP hy.2⟩
  have hYW : ∀ {μ y}, y ∈ bondsOf (fineSet S X) μ → ((μ, y) : Fin 4 × Site (SequenceAverages.N0 S)) ∈ bondsIn (Y ∩ W) := fun hy => mem_bondsIn.2 ⟨hXW _ hy.1, hXW _ hy.2⟩
  refine RepArgs.eventually_mem_classRead hle h𝒪 (hx.isBase hxr) ⟨hx.A_mem, hx.p_mem⟩ hxh ?_
  have k1 := h𝒪.gauge X _ _ hP u hu
  have eU : supportGauge (restrictSupport S (fineSet S X) P.U) u = restrictSupport S (fineSet S X) x.U :=
    (supportGauge_restrict S (fineSet S X) P.U u).trans (funext fun b => ((hxU b.val.1 b.val.2 (hXP' b.property)).1).symm)
  rw [eU] at k1
  refine h𝒪.interior X _ _ k1 _ (funext fun b => ?_) fun b hb => ?_
  · refine ((hx.eq_U ⟨(b.val.1, b.val.2), bondsIn_mono Finset.inter_subset_left (hYW b.property)⟩ (hYW b.property)).symm.trans (ite_eq_left (hYW b.property))).trans ?_
    refine Eq.symm ((configValue_on S _ b.property).symm.trans ((pairConfig_gaugePair (S := S) (restrictPair S X P.Ub P.J) u (c := (b.val.1, b.val.2)) b.property).trans ?_))
    exact congrArg (fun V => u b.val.2 * V * (u (b.val.2 + unit _ b.val.1))⁻¹) (configValue_on S (restrictSupport S (fineSet S X) P.Ub) b.property)
  · have e1 : ((b.val.1, b.val.2) : Fin 4 × Site (SequenceAverages.N0 S)) ∈ innerBondsIn (Y ∩ W) :=
      RepArgs.mem_innerBondsIn_of_isInteriorBond (WalkFamilies.isInteriorBond_mono (fun z hz => Finset.mem_coe.2 (hXW z hz)) hb)
    refine ((hx.eq_J ⟨(b.val.1, b.val.2), bondsIn_mono Finset.inter_subset_left (hYW b.property)⟩ (hYW b.property) e1).symm.trans (ite_eq_left ⟨hYW b.property, e1⟩)).trans ?_
    exact (gaugePair_snd (S := S) u (restrictPair S X P.Ub P.J) b).symm

end Good

end CoreLean.WilsonLoop

end
