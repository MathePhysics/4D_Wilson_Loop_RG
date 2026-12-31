module

public import CoreLean.WilsonLoop.Core.DensityMargin
public import CoreLean.WilsonLoop.Core.ExplicitRepresentative
public import CoreLean.WilsonLoop.Core.StepDensity
public import CoreLean.WilsonLoop.Core.StrictRoot

@[expose] public section

/-!
# The numbers of the pairs of a step

Core, `prop:membership-background`, `lem:layer-gauge-condition`: the conditions on the numbers of a frame under which the background of a step is a pair of the constructions with the strict radii, the pairs
of the constructions lie in the spaces of several scales, and the new boundary terms have the bound `B₀`.

* `StepPairNums`: the conditions.
-/

open Set Filter

open scoped Classical Matrix Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices Blocks SeqDom SequenceAverages SequenceIndex WalkBridge WalkLocal MultiscaleAverages RetainedGauge RetainedUnit RetainedVariational RetainedSmallField PairConcrete
  WalkFamilies

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {C : CubeSystem}

/-- **The numbers of the pairs of a step**, with their conditions. -/
structure StepPairNums (Φ : StepFrame C G) where
  /-- The spaces of the pairs of several scales are those of the parameters, and the radii of the pairs of the constructions are smaller, also those of the larger sets `𝔈_j(X; ρ)`. -/
  layerPairs_eq : ∀ j Ω Y a₀ a₁, Φ.Sp.layerPairs j Ω Y a₀ a₁ = layerPairSpace Φ.Pd Ω j Y a₀ a₁
  radii₀ : ∀ n < C.k, ∀ l ≤ n + 1, Φ.ρ.factor .large (n + 1) l * Φ.ρ.ρ₀ l < layerFactor Φ.Pd.β (n + 1) l * (Φ.c.fR * Φ.c.α₀ l)
  radii₁ : ∀ n < C.k, ∀ l ≤ n + 1, Φ.ρ.factor .large (n + 1) l * Φ.ρ.ρ₁ l < layerFactor Φ.Pd.β (n + 1) l * (Φ.c.fR * Φ.c.α₁ l)
  gauge₀ : ∀ l ≤ C.k, Φ.ρ.gaugeFactor .large * Φ.ρ.ρ₀ l ≤ Φ.c.fR * Φ.c.α₀ l
  ρ₂_pos : ∀ n < C.k, 0 < Φ.ρ.ρ₂ n
  θmv_nonneg : ∀ m, 0 ≤ Φ.θmv m
  /-- The gauge fields of the roots are regular in the layers, with constants which are small against the radii. -/
  roots_regular : ∀ r ∈ Φ.roots, IsLayerRegular Φ.c.hG Φ.D₀.toSeqDom Φ.ρ.Kreg Φ.ρ.reg r.P
  Kreg_le : ∀ l, Φ.ρ.Kreg * Φ.ρ.reg l ≤ Φ.τr l
  /-- Those of the backgrounds and of the minimal configurations for small data are regular with room for the smallest factor of the layers. -/
  criticalFields_regular : ∀ r ∈ Φ.criticalFields, IsLayerRegular Φ.c.hG Φ.D₀.toSeqDom Φ.ρ.Kreg (fun l => 1 / 16 * Φ.ρ.reg l) r.P
  τr_le : ∀ l ≤ C.k, 16 * Φ.ρ.CJ * Φ.τr l ≤ Φ.ρ.ρ₀ l
  /-- **The gauge fields of the roots are representatives over themselves** on the interior domains of the scales `j ≥ 1` (`lem:regular-membership`, `exists_currentPair_rep`). -/
  roots_rep : ∀ r ∈ Φ.roots, ∀ {j : ℕ} {Ω : ℕ → Set (Tor (ellT Φ.D₀.toSeqDom.L Φ.D₀.toSeqDom.mT))} {X : Set (Tor (ellT Φ.D₀.toSeqDom.L Φ.D₀.toSeqDom.mT))}, 1 ≤ j → j ≤ C.k → IsBelow r.P j Ω X →
    (r.P.restrict j Ω X).IsInterior → PairSpaceRep Φ.Q₀ j X Φ.c.ᾱ₀ Φ.c.ᾱ₁ Φ.c.ᾱ₀ (currentPair Φ.D₀.toSeqDom Φ.c.hG X r.P.U)
      (restrictSupport Φ.D₀.toSeqDom (RetainedSmallField.fineSet Φ.D₀.toSeqDom X) r.P.U) 0
  /-- **The formed pairs with the explicit conditions are representatives in the spaces of the regular terms** on the interior domains of the scales `j ≥ 1`, up to the second entry at the bonds which are not
  interior (`lem:sets-in-spaces`, `exists_explicit_rep`). -/
  explicit_rep : ∀ {s : PairSize} {r : Root Φ.D₀.toSeqDom N} {tw : Bool} {P R : PairData Φ.D₀.toSeqDom N} {F : BaseForms N Φ.D₀.toSeqDom}, 1 ≤ P.j → P.j ≤ C.k → 4 * (Φ.D₀.toSeqDom.L ^ P.j + 2) < SequenceAverages.N0 Φ.D₀.toSeqDom → P.IsInterior →
    ExplicitConditions Φ.D₀.toSeqDom G Φ.Q₀.βd P.Ω P.j P.X (Φ.ρ.factor s P.j) Φ.ρ.ρ₀ Φ.ρ.ρ₁ Φ.ρ.CJ P.Ub P.J P.U F.A F.K F.ψ F.p →
    Formed Φ.Q₀ Φ.ρ Φ.roots r tw P R →
      PairSpaceRep Φ.Q₀ P.j P.X Φ.c.ᾱ₀ Φ.c.ᾱ₁ Φ.c.ᾱ₀ (innerPair (restrictPair Φ.D₀.toSeqDom P.X P.Ub P.J)) (restrictSupport Φ.D₀.toSeqDom (RetainedSmallField.fineSet Φ.D₀.toSeqDom P.X) P.U)
        (restrictForm Φ.D₀.toSeqDom P.X F.A)
  /-- **The gauges (E2)** over a set of sites of a label (`Label.exists_layerGauges_of_margin`), with the radii `θρ₀`. -/
  gauges : ∀ {n : ℕ} (ℓ : Label C n) {j : ℕ}, j ≤ n → j ≤ Φ.D₀.toSeqDom.k → ∀ (A : Finset (Site C.size)) {Ω : ℕ → Set (Tor (ellT Φ.D₀.toSeqDom.L Φ.D₀.toSeqDom.mT))}
    {U : Config N (SequenceAverages.N0 Φ.D₀.toSeqDom)}, (∀ l ≤ j, Ω l = C.toScales.toTorus (ℓ.Ω l)) → (∀ μ x, U μ x ∈ G.carrier) →
    IsRegularIn Φ.c.hG Φ.D₀.toSeqDom Φ.τr j Ω (extSet Φ.D₀.toSeqDom (C.toScales.toTorus A) (24 * ((Φ.D₀.toSeqDom.L : ℝ) ^ Φ.D₀.toSeqDom.mM * sp Φ.D₀.toSeqDom.L Φ.D₀.toSeqDom.k j)) ∩
      latSupport Φ.D₀.toSeqDom (Site.cast Φ.D₀.size_eq_N0 '' (ℓ.supportPlus : Set (Site C.size)))) U →
    LayerGauges Φ.D₀.toSeqDom G Φ.Q₀.Br Ω j (C.toScales.toTorus (A ∩ ℓ.support)) (fun l => Φ.ρ.θ * Φ.ρ.ρ₀ l) U
  /-- The ranges of the radii of the rotations and of the boundary fields. -/
  rotation_mem : ∀ i, 1 ≤ i → i ≤ C.k → Φ.c.rotationRadius i ∈ Set.Ioc 0 1
  field_mem : ∀ i, 1 ≤ i → i ≤ C.k → Φ.c.boundaryFieldRadius i ∈ Set.Ioc 0 1
  /-- The bound of the numbers `P(X)`, and that of the new boundary terms. -/
  bP : ℝ
  κ_ge : 40 ≤ Φ.c.κ
  B₀_ge : ∀ n < C.k, bP + 2 ^ 9 * ((C.L : ℝ) ^ C.eM) ^ 4 * (Φ.c.E₀ + Φ.c.Ec (n + 1) / 2) + Φ.c.ϱ (n + 1) / 2 + Φ.c.Ec (n + 1) / 2 ≤ Φ.c.B₀

end CoreLean.WilsonLoop

end
