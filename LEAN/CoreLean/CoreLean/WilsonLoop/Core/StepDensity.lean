module

public import CoreLean.WilsonLoop.Core.DensityStepOld
public import CoreLean.WilsonLoop.Core.RegularTermsLink
public import CoreLean.WilsonLoop.Core.InitialDensity
public import CoreLean.WilsonLoop.Core.HistoryFactor
public import CoreLean.WilsonLoop.Core.MinimiserBase
public import CoreLean.WilsonLoop.Core.MinimiserRoots
public import CoreLean.WilsonLoop.Core.LayerPlaquettes
public import CoreLean.WilsonLoop.Core.CollectedSum
public import CoreLean.WilsonLoop.Core.ClassConj
public import CoreLean.WilsonLoop.Core.TorusFamilyRegular
public import CoreLean.CoverInfinite

@[expose] public section

/-!
# The step on a density: the class of densities, and the image of a step

Core (`BALABAN_CORE.tex`), `thm:step-density`. The theorem maps densities of the order `n` into densities of the order `n + 1`; its hypotheses beyond `def:density` are properties which the new density
has again. They form the class of densities `IsStepDensity`, with the data which stay fixed during the construction (`StepFrame`).

* `StepFrame`: the constants, the spaces, the numbers, the reference sequence of domains `D₀` over which the pairs of the constructions are formed, and their radii.
* `Label.Formation.fluctClass`: the class `𝔉` of the fluctuation fields at which the terms of a label are defined: at each scale the bounds of the outer variable of the step which formed it.
* `StepFrame.IsStepDensity`: **the class of densities.**
* `Density.IsStepOf`: the density of the order `n + 1` is the image of the density of the order `n` under the average, times the factor of `c_{n+1}`.
* `StepFrame.IsFresh`: the properties (iii) of the terms which the step creates.
-/

open Set Filter

open scoped Classical Matrix Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean.WilsonLoop

open RetainedUnit Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge RetainedVariational MultiscaleAverages
  LatticePaths RelativeAverage WalkLocal PairConcrete WalkFamilies WalkBridge RetainedSmallField SequenceOperators BlockFormDirichlet BlockFormDirichlet.LayerBump
open Cubes CubeGrid Blocks

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {C : CubeSystem}

/-- **The conditions on the bases of the roots of a step** (`def:evaluation-pairs`(i), (ii)), over a reference sequence `D₀`: the supports are the wide supports of the sequences with the block size `M` and the separation `27`, and the bases are the minimisers at complex data near regular data, `MinimiserConstants.IsMinimiserBase`, for a sequence which contains the domains of the label inside the set of the pair; `reg` are the numbers of the regularity of the gauge fields. The bounds of the form of a base are a condition on the pair, `Root.HasBaseForm`. -/
def rootBases {r : ℝ} {L : ℕ} (K : MinimiserConstants G r L) (hr : G.IsLogRadius r) (hG : G.LieInput) (nb : BaseNumbers) (Kreg : ℝ) (reg : ℕ → ℝ) {R : ℕ} [NeZero R] (D₀ : DomainSeq C.toScales C.eM C.eM_le_mT R) :
    RootBases (Tor (ellT D₀.toSeqDom.L D₀.toSeqDom.mT)) (Site (SequenceAverages.N0 D₀.toSeqDom)) (Config N (SequenceAverages.N0 D₀.toSeqDom)) where
  Kreg := Kreg
  reg := reg
  support R' Ω' W := R' = 27 ∧ ∃ (D : DomainSeq C.toScales C.eM C.eM_le_mT 27) (T : Finset (Site C.size)), D.toSeqDom.Ω = Ω' ∧ W = Site.cast D₀.size_eq_N0 '' (T : Set (Site C.size)) ∧ D.IsWideSupport T
  holds j Ω X U W := ∃ (Λ : ℕ → Finset (Site C.size)) (Y : Finset (Site C.size)), (∀ l ≤ j, Ω l ∩ X ⊆ C.toScales.toTorus (Λ l)) ∧ X ⊆ C.toScales.toTorus Y ∧
    K.IsMinimiserBase hr hG nb.Kd C.toScales nb.ϱ nb.ε nb.η j Λ Y (U.cast D₀.size_eq_N0.symm) (W.cast D₀.size_eq_N0.symm)
  mono := fun ⟨Λ, Y, h1, h2, h⟩ hj hΩ hX => ⟨Λ, Y, fun l hl => (inter_subset_inter (hΩ l hl) hX).trans (h1 l (hl.trans hj)), hX.trans h2, h.mono le_rfl hj (fun _ _ => Finset.Subset.rfl) Finset.Subset.rfl⟩

/-- The torus is a support for the sequence of the scale `m` whose domains are the torus. -/
theorem rootBases_support_univ {r : ℝ} {L : ℕ} (K : MinimiserConstants G r L) (hr : G.IsLogRadius r) (hG : G.LieInput) (nb : BaseNumbers) (Kreg : ℝ) (reg : ℕ → ℝ) {R : ℕ} [NeZero R] (D₀ : DomainSeq C.toScales C.eM C.eM_le_mT R)
    {m : ℕ} (hm : m ≤ C.k) : (rootBases K hr hG nb Kreg reg D₀).support 27 (fun l => if l ≤ m then univ else ∅) univ := by
  refine ⟨rfl, .torus C.toScales C.eM C.eM_le_mT 27 m hm, Finset.univ, funext fun l => ?_, ?_, DomainSeq.isWideSupport_univ _⟩
  · rw [DomainSeq.toSeqDom_Ω]
    change C.toScales.toTorus (if l ≤ m then Finset.univ else ∅) = _
    split_ifs
    · exact C.toScales.toTorus_univ
    · exact Scales.toTorus_empty
  · rw [Finset.coe_univ]
    exact (Set.image_univ_of_surjective fun x => ⟨x.cast D₀.size_eq_N0.symm, Site.cast_cast_symm _ _⟩).symm

/-- **The data which stay fixed during the construction.** -/
structure StepFrame (C : CubeSystem) (G : GaugeGroup N) [CompactSpace G.carrier] where
  /-- The constants of the densities. -/
  c : DensityConstants C G
  /-- The spaces of pairs of the densities. -/
  Sp : DensitySpaces N C
  /-- The numbers `g_j`, `ĝ_j`, `ε_j`, `ϑ_j`, `α_{0,j}`, `α_{1,j}`. -/
  s : StepNumbers
  /-- The parameters of the spaces `𝔘^c_j(X)`. -/
  Pd : PairSpaceParams N C G
  /-- The separation of the reference sequence. -/
  R₁ : ℕ
  [ne : NeZero R₁]
  /-- The reference sequence of domains, over which the pairs of the constructions are formed. -/
  D₀ : DomainSeq C.toScales C.eM C.eM_le_mT R₁
  /-- The radii `ρ` of the pairs of the constructions. -/
  ρ : StepRadii
  /-- The numbers `r₀`, `r₁`, `c` of the derived pairs (`def:derived-terms`). -/
  r₀ : ℝ
  r₁ : ℝ
  cD : ℝ
  /-- The numbers of the regularity of the roots. -/
  αr : ℕ → ℝ
  /-- The room of the moves near the anchors, their bounds, and the regularity of the gauge fields. -/
  Da : ℕ
  θmv : ℕ → ℝ
  τr : ℕ → ℝ
  /-- The bounds `K₁ϑ_n/g_n`, `K₂ϑ_n/g_n` of the outer variable, at the bonds of `𝖻^∂(Λ)` and at all bonds. -/
  K₁ : ℝ
  K₂ : ℝ
  /-- The bounds of the data in the layers of a label, and those `α_{n,l}` of the background of a term of the order `n` in the layer `l`: for the terms of the class, and for the terms which a step has
  just formed (Core, `prop:history-regular`). -/
  δd : ℕ → ℝ
  lay : ℕ → ℕ → ℝ
  layNew : ℕ → ℕ → ℝ
  /-- The numbers of the reference coefficients, and the reference length. -/
  ref : RefNumbers
  ℓr : ℝ
  /-- The numbers of the condition on the bases of the pairs of the constructions. -/
  nb : BaseNumbers

namespace StepFrame

attribute [instance] StepFrame.ne

variable (Φ : StepFrame C G)

/-- The setting of the pairs over the reference sequence. -/
def Q₀ : PairSetting Φ.c.hG Φ.D₀.toSeqDom := Φ.Pd.setting.pair.transport Φ.D₀.toSeqDom rfl rfl Φ.Pd.setting.pair.mc_le

/-- The roots of the pairs of the constructions. -/
def roots : Set (Root Φ.D₀.toSeqDom N) := stepRoots Φ.c.hG Φ.D₀.toSeqDom Φ.αr (rootBases Φ.c.minimiser Φ.c.hr Φ.c.hG Φ.nb Φ.ρ.Kreg Φ.ρ.reg Φ.D₀)

/-- The critical gauge fields of the first and the third kind of a step. -/
def criticalFields : Set (Root Φ.D₀.toSeqDom N) := layerRoots Φ.c.hG Φ.D₀.toSeqDom Φ.αr (rootBases Φ.c.minimiser Φ.c.hr Φ.c.hG Φ.nb Φ.ρ.Kreg Φ.ρ.reg Φ.D₀)

theorem criticalFields_subset_roots : Φ.criticalFields ⊆ Φ.roots := (layerRoots_subset_criticalRoots _).trans (criticalRoots_subset_stepRoots _)

/-! ### The classes of the second family -/

/-- The grid `𝗋_j` on the lattice of the reference sequence. -/
def rGrid (j : ℕ) (hj : j ≤ Φ.D₀.toSeqDom.k) : CubeGrid (SequenceAverages.N0 Φ.D₀.toSeqDom) := (CubeGrid.exists_cast Φ.D₀.size_eq_N0 (C.r j hj)).choose

theorem rGrid_side (j : ℕ) (hj : j ≤ Φ.D₀.toSeqDom.k) : (Φ.rGrid j hj).side = (C.r j hj).side := (CubeGrid.exists_cast Φ.D₀.size_eq_N0 (C.r j hj)).choose_spec

/-- The `𝐑`-terms on the lattice of the reference sequence. -/
def rCast (Rf : ∀ j (hj : j ≤ C.k), RTermFamily N (C.pi j hj)) (j : ℕ) (hj : j ≤ Φ.D₀.toSeqDom.k) : RTermFamily N (stepGrid Φ.D₀.toSeqDom hj) :=
  (Rf j hj).castGrid Φ.D₀.size_eq_N0 (stepGrid Φ.D₀.toSeqDom hj) rfl

/-- The pairs at which the `𝐑`-terms collected at the scale `m` are defined. -/
def collected (Rf : ∀ j (hj : j ≤ C.k), RTermFamily N (C.pi j hj)) (m : ℕ) : RealPairSets Φ.D₀.toSeqDom N :=
  collectedPairs (Φ.rCast Rf) Φ.rGrid (fun m i => 1 ≤ i ∧ i + Φ.c.collection.depth C i = m) m

/-- **The open class of the pairs of the scale `m`** at which the terms of the second family are defined: the pairs with a representative of `𝔘^c_m(X; ᾱ₀, ᾱ₁)` over the gauge field, at
which the terms collected at the scale `m` are defined, and over which the moved pairs of every smaller scale lie in the class of this scale. It contains the pairs of the constructions. -/
def openOver (Rf : ∀ j (hj : j ≤ C.k), RTermFamily N (C.pi j hj)) (m : ℕ) : RealPairSets Φ.D₀.toSeqDom N := fun X =>
  {p | p ∈ pairClass Φ.Q₀ (min Φ.c.ᾱ₀ Φ.c.ᾱ₁) (Φ.collected Rf) m X ∧ ∃ A', PairSpaceRep Φ.Q₀ m X Φ.c.ᾱ₀ Φ.c.ᾱ₁ Φ.c.ᾱ₀ p.1 p.2 A'}

/-- **A family of `𝐑`-terms of the construction** (`def:other-terms`(i), `def:density`(iv)): bounded in the spaces of its scale, with open domains which are closed under the conjugation, real at
the real pairs, and defined at the pairs of the constructions. -/
structure IsRFamily {j : ℕ} (hj : j ≤ Φ.D₀.toSeqDom.k) (R : RTermFamily N (C.pi j hj)) : Prop where
  bounded : R.IsBounded G (fun X ↦ Φ.Sp.pairs j (R.sites X) (Φ.c.fR * Φ.c.α₀ j) (Φ.c.fR * Φ.c.α₁ j)) (C.r j hj) (Φ.c.ϱ j) Φ.c.κ
  openDomains : R.HasOpenDomains G
  conj_mem : ∀ X, ∀ q ∈ R.domain X, q.conj ∈ R.domain X
  real : R.IsRealOnReal G
  defined : (R.castGrid Φ.D₀.size_eq_N0 (stepGrid Φ.D₀.toSeqDom hj) rfl).IsDefinedOnJoined (hj := hj) (Φ.rGrid j hj) Φ.Q₀ Φ.ρ Φ.roots

end StepFrame

/-- **The bounds of the outer variable of a step**, for a form on the fine sites which records it at the centres of the cells (`fluctForm`): it has values in `𝔤`, with `g‖A‖ < 1/64` and
`‖A‖ ≤ φ₂` at the bonds of `𝖻^*(Ω)` outside `𝖻^*(Λ)`, and `‖A‖ ≤ φ₁` at those of `𝖻^∂(Λ)`. -/
def Label.StepChoice.OuterBound {n : ℕ} {ℓ : Label C n} {hk : n < C.k} (σ : ℓ.StepChoice hk) (G : GaugeGroup N) (g φ₁ φ₂ : ℝ) (A : Form1 N C.size) : Prop :=
  ∀ b : Fin 4 × Site (C.cellNum n), C.unitBond n hk b ∈ σ.outerBonds σ.newΛ →
    A b.1 ((C.cells n hk.le).centre b.2) ∈ G.lie ∧ g * ‖A b.1 ((C.cells n hk.le).centre b.2)‖ < 1 / 64 ∧ ‖A b.1 ((C.cells n hk.le).centre b.2)‖ ≤ φ₂ ∧
      (b ∈ C.bondsAtBoundary hk σ.region σ.newΛ → ‖A b.1 ((C.cells n hk.le).centre b.2)‖ ≤ φ₁)

/-- **The class `𝔉` of the fluctuation fields of a label** (`def:other-terms`): the field of the scale `i` has the bounds of the outer variable of the step which formed the scale `i`. An operation does not
change the class. -/
def Label.Formation.fluctClass (G : GaugeGroup N) (s : StepNumbers) (K₁ K₂ : ℝ) : {n : ℕ} → {ℓ : Label C n} → ℓ.Formation → Set (ScaleForms N C.size)
  | _, _, .zero => Set.univ
  | _, _, .step (n := n) f _ σ _ => {F | F ∈ f.fluctClass G s K₁ K₂ ∧ σ.OuterBound G (s.g n) (K₁ * (s.ϑ n / s.g n)) (K₂ * (s.ϑ n / s.g n)) (F (n + 1))}
  | _, _, .operation f _ _ => f.fluctClass G s K₁ K₂

namespace StepFrame

variable (Φ : StepFrame C G)

/-- **The data belong to the system of parameters `s`**: the thresholds of the tests and the radii of the spaces are those of `s`, the bound of the `𝐑`-terms is `ĝ_j^{κ₀}`, that of the
second family of regular terms is `E₀ᶜĝ_j^{κ₀-4}`, the radii of the rotations and of the boundary fields are `c_θg_{i-1}/ε_{i-1}` and `c_hg_{i-1}²/ε_{i-1}`, and the regular terms are defined on the spaces
`𝔘^c_j(X; ᾱ₀, ᾱ₁)`. -/
structure IsFor (s : StepNumbers) (κ κ₀ E₀c cθ ch : ℝ) : Prop where
  s_eq : Φ.s = s
  κ_eq : Φ.c.κ = κ
  κs_eq : Φ.c.κs = s.κs
  ε_eq : ∀ j ≤ C.k, Φ.c.ε j = ENNReal.ofReal (s.ε j)
  ϑ_eq : ∀ j ≤ C.k, Φ.c.ϑ j = ENNReal.ofReal (s.ϑ j)
  α₀_eq : ∀ j ≤ C.k, Φ.c.α₀ j = s.α₀ j
  α₁_eq : ∀ j ≤ C.k, Φ.c.α₁ j = s.α₁ j
  ϱ_eq : ∀ j ≤ C.k, Φ.c.ϱ j = s.ĝ j ^ κ₀
  Ec_eq : ∀ j ≤ C.k, Φ.c.Ec j = E₀c * s.ĝ j ^ (κ₀ - 4)
  rotation_eq : ∀ i, Φ.c.rotationRadius i = s.turnRadius C.k cθ i
  field_eq : ∀ i, Φ.c.boundaryFieldRadius i = s.bdFieldRadius C.k ch i
  pairs_eq : ∀ j Y a₀ a₁, Φ.Sp.pairs j Y a₀ a₁ = pairSpace Φ.Pd j Y a₀ a₁ a₀
  layerPairs_eq : ∀ j Ω Y a₀ a₁, Φ.Sp.layerPairs j Ω Y a₀ a₁ = layerPairSpace Φ.Pd Ω j Y a₀ a₁
  /-- The sets `𝔓_j(X)` are those of the pairs of the constructions. -/
  derivedOver_eq : ∀ j hj, Φ.Sp.derivedOver j hj = torusOver Φ.D₀ hj (orbitOver Φ.Q₀ Φ.ρ Φ.r₀ Φ.r₁ Φ.cD Φ.roots Φ.roots j Φ.c.ᾱ₀ Φ.c.ᾱ₁)

/-- The class `𝔉` of a formation, on the lattice of the reference sequence. -/
def fluct {n : ℕ} {ℓ : Label C n} (f : ℓ.Formation) : Set (ScaleForms N (SequenceAverages.N0 Φ.D₀.toSeqDom)) :=
  {F | (fun l => Form1.cast Φ.D₀.size_eq_N0.symm (F l)) ∈ f.fluctClass G Φ.s Φ.K₁ Φ.K₂}

/-- **`β` is a reference coefficient of the family `𝐄^{(j)}`** with the bound `E₀` (`def:reference-coefficient`), with the reference length of the construction. -/
def IsCoefficient (E : (j : ℕ) → (hj : j ≤ C.k) → RegularFamily N (C.pi j hj) (C.cells j hj)) (E₀ β : ℝ) (j : ℕ) (hj : j ≤ Φ.D₀.toSeqDom.k) : Prop :=
  ∃ T : OldFamily Φ.Q₀ j Φ.c.ᾱ₀ Φ.c.ᾱ₁ E₀ Φ.c.κ, T.E = regularTermFamily Φ.D₀ E j ∧ ∃ ch : ZoneChart Φ.D₀.toSeqDom Φ.Q₀ univ j hj,
    Cover.IsRefCoefficient Φ.ref.a₆ Φ.ref.C₂₀ Φ.ref.δ₆ Φ.ref.Ct Φ.ref.Cs Φ.D₀.toSeqDom Φ.Q₀ hj ch T (β / N) Φ.ℓr

/-- **The class of the densities of the construction** (Core, the hypotheses of `thm:step-density`): densities of the order `n`, with the couplings of the system and with reference coefficients, whose
`𝐑`-terms are those of the families `Rf` for every label, whose measures are free of the background up to relic terms, whose boundary terms are countable, whose labels are nested with confined relic
regions, whose backgrounds are the axial minimisers of the data, whose data and backgrounds are regular in every layer, and whose terms are defined at the pairs of the constructions. -/
structure IsStepDensity {n : ℕ} (Rf : ∀ j (hj : j ≤ C.k), RTermFamily N (C.pi j hj)) (ϱ : Density C G n) : Prop where
  le_k : n ≤ Φ.D₀.toSeqDom.k
  isDensity : ϱ.IsDensity Φ.c Φ.Sp
  /-- The couplings are those of the system of parameters. -/
  coupling_eq : ∀ j ≤ C.k, ϱ.couplings.coupling j = Φ.s.g j
  /-- The coefficients are reference coefficients of the families. -/
  coefficient : ∀ j (hj : j ≤ n), 1 ≤ j → Φ.IsCoefficient ϱ.couplings.E Φ.c.E₀ (ϱ.couplings.β j) j (hj.trans le_k)
  coefficientC : ∀ j (hj : j ≤ n), 1 ≤ j → Φ.IsCoefficient ϱ.couplings.Ec (Φ.c.Ec j) (ϱ.couplings.βc j) j (hj.trans le_k)
  /-- The families of `𝐑`-terms do not depend on the label. -/
  rTerms_eq : ∀ ℓ j (hj : j ≤ C.k), 1 ≤ j → j ≤ n → (ϱ.term ℓ).action.R j hj = Rf j hj
  /-- They are families of the construction. -/
  rFamilies : ∀ j (hj : j ≤ C.k), 1 ≤ j → j ≤ n → Φ.IsRFamily hj (Rf j hj)
  /-- The second family is regular along the open classes, and its sums are covariant there. -/
  second : ∀ j (hj : j ≤ C.k), 1 ≤ j → j ≤ n → (ϱ.couplings.Ec j hj).IsRegularAlong G (torusOver Φ.D₀ hj (Φ.openOver Rf j)) (Φ.c.Ec j) Φ.c.κ
  second_sum : ∀ j (hj : j + 1 ≤ C.k), j + 1 ≤ n → (ϱ.couplings.Ec (j + 1) hj).SumCovariant Φ.c.hG hj Φ.c.a₀v (overPairs (torusOver Φ.D₀ hj (Φ.openOver Rf (j + 1))))
  /-- The measures are free of the background up to relic terms. -/
  stateLocal : ∀ ℓ, ∃ f : (ϱ.term ℓ).ComponentForm, f.StateLocal
  /-- The function under the operation is integrable. -/
  integrable : ∀ ℓ, MeasureTheory.Integrable (ϱ.term ℓ).integrand (ϱ.term ℓ).measure
  /-- **The weight of every term is `1`** (`CoreTerm.weight`): the densities of the measures `τ_X`
  are those of the component forms.  A stop-gap of the merge of the two mechanisms of densities
  (`CoreTerm.weight` and `ComponentForm.weight`); the follow-up moves the tests of the step into the
  integrand, removes `CoreTerm.weight` and this field. -/
  weight_one : ∀ ℓ, (ϱ.term ℓ).weight = 1
  countable : ϱ.HasCountableBoundaryTerms
  confined : ∀ ℓ, (ϱ.term ℓ).label.ConfinedRelics
  nested : ∀ ℓ, (ϱ.term ℓ).label.IsNested
  /-- The background is that of the label at the data, in the axial gauge (`def:density`(i)). -/
  axial : ∀ ℓ, (ϱ.term ℓ).HasAxialBackground Φ.c Φ.c.historyTests.𝔱
  /-- The data and the backgrounds are regular in every layer (`prop:history-regular`). -/
  regularLayers : ∀ ℓ, (ϱ.term ℓ).HasRegularLayers Φ.c Φ.δd (Φ.lay n)
  /-- The fluctuation fields of the terms lie in the class `𝔉` of their formation. -/
  fluct_mem : ∀ ℓ, ∀ x ∈ (ϱ.term ℓ).history, (ϱ.term ℓ).fluct x ∈ (ϱ.term ℓ).formation.fluctClass G Φ.s Φ.K₁ Φ.K₂
  /-- The `𝐑`-terms are defined at the pairs of the constructions. -/
  rTerms_defined : ∀ ℓ (i : FinerIdx (S := Φ.D₀.toSeqDom) le_k), 1 ≤ (i.1 : ℕ) →
    ∃ r, ((ϱ.term ℓ).action.rFam Φ.D₀ le_k i).IsDefinedOnJoined (hj := (Nat.lt_succ_iff.1 i.1.2).trans le_k) r Φ.Q₀ Φ.ρ Φ.roots
  /-- The boundary and relic terms are defined at the pairs of the constructions, with the rotations and the boundary fields. -/
  defined : ∀ ℓ, (ϱ.term ℓ).IsDefinedOnMoves Φ.c Φ.D₀ le_k Φ.Q₀ Φ.ρ Φ.roots Φ.Da Φ.θmv Φ.τr (Φ.fluct (ϱ.term ℓ).formation)
  /-- The relic terms are holomorphic along the families of the constructions, for every sequence of domains which continues the label. -/
  evalFamilies : ∀ ℓ {R : ℕ} [NeZero R] (D : DomainSeq C.toScales C.eM C.eM_le_mT R) (hn : n ≤ D.toSeqDom.k), (∀ l ≤ n, D.Ω l = (ϱ.term ℓ).label.Ω l) →
    (ϱ.term ℓ).ContainsEvalFamilies Φ.c Φ.Sp D hn Φ.Q₀ Φ.ρ Φ.roots

/-- **The properties (iii) of the terms which a step creates** (Core, `thm:step-density`(iii)): the `𝐑`-terms and the regular terms have the rate `(23/20)κ`, the boundary terms the rate `(1 + 4β)κ`
with `β = 1/32`, the bound of the `𝐑`-terms is `½ϱ_{n+1}`, the `𝐑`-terms and the boundary terms are defined at the pairs of the larger sets `𝔈_{n+1}(X; ρ)`, and the backgrounds have the bounds of the terms which a step has just formed. -/
structure IsFresh {n : ℕ} (hk : n < C.k) (Rf : ∀ j (hj : j ≤ C.k), RTermFamily N (C.pi j hj)) (ϱ : Density C G (n + 1)) : Prop where
  rTerm : (Rf (n + 1) hk).IsBounded G (fun X ↦ Φ.Sp.pairs (n + 1) ((Rf (n + 1) hk).sites X) (Φ.c.fR * Φ.c.α₀ (n + 1)) (Φ.c.fR * Φ.c.α₁ (n + 1)))
    (C.r (n + 1) hk) (Φ.c.ϱ (n + 1) / 2) (23 / 20 * Φ.c.κ)
  /-- The `𝐑`-terms are defined at the pairs of `𝔈_{n+1}(X; ρ)` (`prop:chain-membership`(ii)). -/
  rTerm_defined : ∃ r, ((Rf (n + 1) hk).castGrid Φ.D₀.size_eq_N0 (stepGrid Φ.D₀.toSeqDom hk) rfl).IsDefinedOnJoined (hj := hk) r Φ.Q₀ Φ.ρ Φ.roots .large
  regular : (ϱ.couplings.E (n + 1) hk).IsRegular G (Φ.Sp.regularPairs Φ.c (n + 1) hk) (Real.exp (9 / 4 * Φ.c.κ) * Φ.c.E₀) (23 / 20 * Φ.c.κ)
  regularC : (ϱ.couplings.Ec (n + 1) hk).IsRegularAlong G (Φ.Sp.derivedOver (n + 1) hk) (Φ.c.Ec (n + 1)) (23 / 20 * Φ.c.κ)
  boundary : ∀ ℓ, ∃ ρ : BoundaryRadii, ((ϱ.term ℓ).bFamily (Fin.last n)).IsBounded G ((ϱ.term ℓ).label.boundaryDomains (Fin.last n))
      (fun X ↦ Φ.Sp.layerPairsIn (n + 1) (ϱ.term ℓ).label.Ω (fun i ↦ Φ.c.fR * Φ.c.α₀ i) (fun i ↦ Φ.c.fR * Φ.c.α₁ i) (ϱ.term ℓ).label.support
        (((ϱ.term ℓ).bFamily (Fin.last n)).support X)) ((ϱ.term ℓ).label.rotationLayers (n + 1) hk) ρ ((ϱ.term ℓ).label.boundaryGeometry (n + 1) hk) (ϱ.term ℓ).formation.boundaryBonds
      ((ϱ.term ℓ).boundaryRotations Φ.c ρ (Fin.last n)) Φ.c.B₀ (9 / 8 * Φ.c.κ) ∧ ρ.rotation = Φ.c.rotationRadius ∧ ρ.field = Φ.c.boundaryFieldRadius
  /-- The boundary terms are defined at the pairs of `𝔈_{n+1}(X; ρ)` (`prop:chain-membership`(ii)). -/
  defined : ∀ ℓ, (ϱ.term ℓ).IsDefinedLast Φ.c Φ.D₀ hk Φ.Q₀ Φ.ρ Φ.roots Φ.τr (Φ.fluct (ϱ.term ℓ).formation)
  regularLayers : ∀ ℓ, (ϱ.term ℓ).HasRegularLayers Φ.c Φ.δd (Φ.layNew (n + 1))

end StepFrame

/-- **The step on a density** (Core, `thm:step-density`, the measure `F_{n+1}Tϱ_n`): `ϱ'` is a density `ϱT` with each term multiplied by the factor `exp(a A(φ_{n+1}, U_{n+1}))`, and `ϱT` is the image of
`ϱ` under the average `V_n ↦ M(V_n)`: every term of `ϱ` is the sum of the finitely many terms of `ϱT` over it, whose labels are its label extended by a step. -/
structure Density.IsStepOf {n : ℕ} (hk : n < C.k) {r : ℝ} (hr : G.IsLogRadius r) (ϱ : Density C G n) (a : ℝ) (ϱ' : Density C G (n + 1)) : Prop where
  exists_image : ∃ ϱT : Density C G (n + 1), ϱ' = ϱT.mulFactor a ∧ ∃ π : ϱT.Index → ϱ.Index, (∀ ℓ, (π ⁻¹' {ℓ}).Finite) ∧
    (∀ i, ∃ (σ : (ϱ.term (π i)).label.StepChoice hk) (hLR : 27 < 8 * C.L * C.R (n + 1)), (ϱT.term i).label = (ϱ.term (π i)).label.step σ hLR) ∧
    ∀ ℓ (F : GField G (C.cellNum (n + 1)) → ℝ), Measurable F → (∃ b, ∀ V, |F V| ≤ b) →
      (ϱ.term ℓ).complexIntegral (fun V ↦ (F (stepAverage C.toScales hr n hk V) : ℂ)) = ∑ᶠ i ∈ π ⁻¹' {ℓ}, (ϱT.term i).complexIntegral fun V ↦ (F V : ℂ)

end CoreLean.WilsonLoop

end
