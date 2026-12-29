module

public import CoreLean.WilsonLoop.Core.DensityDefinedStep
public import CoreLean.WilsonLoop.Core.OpenClasses
public import CoreLean.WilsonLoop.Core.LayerPairSpace

@[expose] public section

/-!
# The classes of the old boundary and relic terms after a step

Core (`BALABAN_CORE.tex`), `thm:step-density`(ii): "the families at scales `j ≤ n` are those of `ϱ_n`". A boundary term of the scale `j` uses the bonds of the boundary fields of the scales `i ≤ j` only, and
the space of the pairs of the scale `j` reads the domains `Ω_i`, `i ≤ j + 1`; a larger domain `Ω_{j+1}` leaves fewer cubes on which a gauge is asked, so that the space of a label lies in that of its step.

* `BoundaryFamily.IsBoundaryShape.congr_step`, `IsBounded.congr_step`, `HasOpenDomains.congr_step`, `IsRelicTerm.congr_step`: the classes for other bonds at the scales beyond `j`, and for larger spaces.
* `layerPairSpace_subset_of_eq`: the spaces of the pairs of several scales for two sequences of domains.
-/

open Set Filter
open scoped Classical Matrix Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean.WilsonLoop

open RetainedUnit Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge RetainedVariational MultiscaleAverages
  LatticePaths RelativeAverage WalkLocal PairConcrete WalkFamilies WalkBridge RetainedSmallField SequenceOperators BlockFormDirichlet BlockFormDirichlet.LayerBump
open Cubes CubeGrid Blocks

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

namespace BoundaryFamily

variable {n j : ℕ} [NeZero n] {P : Type*} {π : CubeGrid n} {B : BoundaryFamily N π j P} {𝒟 : Set (Finset π.Idx)} {𝔘 𝔘' : (X : Finset π.Idx) → Set (PairOn N (B.support X))} {Ω : ℕ → Finset (Site n)}
  {ρ : BoundaryRadii} {geo : BoundaryGeometry π} {S S' : ℕ → Set (Fin 4 × Site n)} {adm : Finset π.Idx → Set (Site n → (Matrix (Fin N) (Fin N) ℂ)ˣ)}

theorem isBoundaryField_congr (hS : ∀ i : Fin j, S' (i + 1) = S (i + 1)) (Y : Finset (Site n)) (h : Fin j → Form1 N n) :
    IsBoundaryField G ρ j (geo.boundaryBondsIn S' Y) h ↔ IsBoundaryField G ρ j (geo.boundaryBondsIn S Y) h := by
  have eb : ∀ i : Fin j, geo.boundaryBondsIn S' Y (i + 1) = geo.boundaryBondsIn S Y (i + 1) := fun i => congrArg (· ∩ geo.fieldBondsIn Y (i + 1)) (hS i)
  unfold IsBoundaryField
  simp only [eb]

theorem IsBoundaryShape.congr_step (hB : B.IsBoundaryShape G 𝒟 𝔘 Ω ρ geo S adm) (hS : ∀ i : Fin j, S' (i + 1) = S (i + 1)) (h𝔘 : ∀ X ∈ 𝒟, 𝔘 X ⊆ 𝔘' X) :
    B.IsBoundaryShape G 𝒟 𝔘' Ω ρ geo S' adm := by
  have eb : ∀ (Y : Finset (Site n)) (i : Fin j), geo.boundaryBondsIn S' Y (i + 1) = geo.boundaryBondsIn S Y (i + 1) := fun Y i => congrArg (· ∩ geo.fieldBondsIn Y (i + 1)) (hS i)
  have er : ∀ (w k : ℕ) (Y : Finset π.Idx) (i : Fin j), geo.reachBondsIn S' w k Y (i + 1) = geo.reachBondsIn S w k Y (i + 1) := fun w k Y i => by
    unfold BoundaryGeometry.reachBondsIn
    exact iUnion₂_congr fun A _ => eb A i
  exact { hB with
    domain_subset := fun X hX F p t ht hJ => h𝔘 X hX (hB.domain_subset X hX F p t ht hJ)
    domain_admissible := fun Y hY F p t ht => ⟨(hB.domain_admissible Y hY F p t ht).1, (isBoundaryField_congr hS _ _).2 (hB.domain_admissible Y hY F p t ht).2⟩
    holomorphicAlong := fun Y hY F p => by simpa only [eb] using hB.holomorphicAlong Y hY F p
    boundary_local := fun Y hY F p q r h h' e => hB.boundary_local Y hY F p q r h h' fun i μ x hx => e i μ x (by rw [eb]; exact hx)
    boundary_reach := fun Y hY F p q r h h' h1 h2 e => hB.boundary_reach Y hY F p q r h h' h1 h2 fun i μ x hx => e i μ x (by rw [er]; exact hx) }

theorem IsBounded.congr_step {B₀ κ : ℝ} (hB : B.IsBounded G 𝒟 𝔘 Ω ρ geo S adm B₀ κ) (hS : ∀ i : Fin j, S' (i + 1) = S (i + 1)) (h𝔘 : ∀ X ∈ 𝒟, 𝔘 X ⊆ 𝔘' X) :
    B.IsBounded G 𝒟 𝔘' Ω ρ geo S' adm B₀ κ :=
  { hB.toIsBoundaryShape.congr_step hS h𝔘 with norm_le := hB.norm_le }

theorem HasOpenDomains.congr_step (hB : B.HasOpenDomains G 𝒟 Ω ρ geo S adm) (hS : ∀ i : Fin j, S' (i + 1) = S (i + 1)) : B.HasOpenDomains G 𝒟 Ω ρ geo S' adm := fun X hX F p => by
  simpa only [isBoundaryField_congr hS] using hB X hX F p

theorem IsRelicTerm.congr_step {cube : π.Idx} {𝒜 : Set (PolydiscFamily (PairOn N (B.support {cube}) × (Site n → (Matrix (Fin N) (Fin N) ℂ)ˣ) × (Fin j → Form1 N n)))} {B₀ 𝒩 : ℝ} {anchors : Finset (Site n)}
    {θa : ℝ} (hB : B.IsRelicTerm G cube 𝔘 Ω ρ geo S 𝒜 B₀ 𝒩 anchors θa) (hS : ∀ i : Fin j, S' (i + 1) = S (i + 1)) (h𝔘 : 𝔘 {cube} ⊆ 𝔘' {cube}) :
    B.IsRelicTerm G cube 𝔘' Ω ρ geo S' 𝒜 B₀ 𝒩 anchors θa :=
  { hB.toIsBoundaryShape.congr_step hS fun X hX => by rw [Set.mem_singleton_iff.1 hX]; exact h𝔘 with
    margin_eq := hB.margin_eq
    isRealAt := hB.isRealAt
    bddAbove := hB.bddAbove
    dist_le := hB.dist_le
    anchor_rotation := hB.anchor_rotation }

end BoundaryFamily

/-- **The space of the pairs of several scales for two sequences of domains** which agree up to the scale `j`, the second with a larger domain of the scale `j + 1`. -/
theorem layerPairSpace_subset_of_eq {C : CubeSystem} (P : PairSpaceParams N C G) {Ω Ω' : ℕ → Finset (Site C.size)} {j : ℕ} (h : ∀ l ≤ j, Ω l = Ω' l) (h1 : Ω (j + 1) ⊆ Ω' (j + 1))
    (X : Finset (Site C.size)) (α₀ α₁ : ℕ → ℝ) : layerPairSpace P Ω j X α₀ α₁ ⊆ layerPairSpace P Ω' j X α₀ α₁ := by
  have hl : ∀ m ≤ j, layerOf Ω' j X m = layerOf Ω j X m := fun m hm => by
    unfold layerOf
    split_ifs with h'
    · rw [h m hm, h (m + 1) h']
    · rw [h j le_rfl]
  have h2 : ∀ m < j, Ω (m + 2) ⊆ Ω' (m + 2) := fun m hm => by
    rcases Nat.lt_or_ge (m + 1) j with h' | h'
    · rw [h (m + 2) h']
    · obtain rfl : j = m + 1 := by omega
      exact h1
  rintro q ⟨U, A', F, r⟩
  refine ⟨U, A', F, { r with
    plaq_le := fun m hm x μ ν hμν hc hx => r.plaq_le m hm x μ ν hμν hc (by rw [← hl m hm]; exact hx)
    plaq_pair_le := fun m hm x μ ν hμν hc hx => r.plaq_pair_le m hm x μ ν hμν hc (by rw [← hl m hm]; exact hx)
    size := fun m hm => by rw [hl m hm]; exact r.size m hm
    box_class := fun m hm B hB => r.box_class m hm B ⟨hB.1, fun z hz => ?_, ?_⟩
    box_top := fun B hB hz => r.box_top B hB fun z hz' => by rw [h j le_rfl]; exact hz z hz'
    form_le := fun m hm b hb hbl => r.form_le m hm b hb (by rw [← hl m hm]; exact hbl)
    grad_le := fun m hm x hx => r.grad_le m hm x (by rw [← hl m hm]; exact hx) }⟩
  · have h3 := Finset.mem_sdiff.1 (hB.2.1 z hz)
    exact Finset.mem_sdiff.2 ⟨by rw [h m hm.le]; exact h3.1, fun h4 => h3.2 (h2 m hm h4)⟩
  · rw [h m hm.le, h (m + 1) hm]; exact hB.2.2

end CoreLean.WilsonLoop

end
