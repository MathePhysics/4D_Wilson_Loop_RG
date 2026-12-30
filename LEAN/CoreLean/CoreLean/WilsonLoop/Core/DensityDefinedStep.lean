module

public import CoreLean.WilsonLoop.Core.DensityTermZones
public import CoreLean.WilsonLoop.Core.StepCounts

@[expose] public section

/-!
# The old terms of the new term of a step are defined at the moved pairs

Core, `def:other-terms`, `thm:step-density`(iii). The clause `CoreTerm.IsDefinedOnMoves` on the boundary and relic terms of a density is carried by a step: the terms of the scales `j ≤ n` and the relic terms
of the new density are those of the old one, with the same domains, layers, supports, and bonds of the boundary fields. The clause is stated for the data of one family (`FamilyData`), which do not
depend on the order of the label.

* `FamilyData`, `FamilyData.IsDefined`: the data of a boundary or relic term, and the clause for them.
* `CoreTerm.isDefinedAt_iff`: the clause of the density is the clause for the data of its terms.
* `isDefinedOnMoves_stepNewTerm`: the clause for the new term, from that for the old term and that for the new boundary terms (`newFamilyData`).
-/

open Set Filter
open scoped Classical Matrix Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean.WilsonLoop

open RetainedUnit Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge RetainedVariational MultiscaleAverages
  LatticePaths RelativeAverage WalkLocal PairConcrete WalkFamilies WalkBridge RetainedSmallField SequenceOperators BlockFormDirichlet BlockFormDirichlet.LayerBump
open Cubes CubeGrid Blocks

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

section Bonds

variable {n j : ℕ} [NeZero n] {P : Type*} {π : CubeGrid n} {B : BoundaryFamily N π j P} {X : Finset π.Idx} {Ω : ℕ → Finset (Site n)} {ρ : BoundaryRadii} {geo : BoundaryGeometry π}

/-- **A term of the scale `j` uses the bonds of the boundary fields of the scales `i ≤ j` only.** -/
theorem BoundaryFamily.HasShapeAt.congr_bonds {S S' : ℕ → Set (Fin 4 × Site n)} {ad : Set (Site n → (Matrix (Fin N) (Fin N) ℂ)ˣ)} {An : Finset (Site n)}
    (h : B.HasShapeAt G X Ω ρ geo S ad An) (hS : ∀ i : Fin j, S' (i + 1) = S (i + 1)) : B.HasShapeAt G X Ω ρ geo S' ad An := by
  obtain ⟨𝒟, 𝔘, adm, anchors, hB, hO, hX, hR, hA, had⟩ := h.shape
  have eb : ∀ (Y : Finset (Site n)) (i : Fin j), geo.boundaryBondsIn S' Y (i + 1) = geo.boundaryBondsIn S Y (i + 1) := fun Y i => congrArg (· ∩ geo.fieldBondsIn Y (i + 1)) (hS i)
  have er : ∀ (w k : ℕ) (Y : Finset π.Idx) (i : Fin j), geo.reachBondsIn S' w k Y (i + 1) = geo.reachBondsIn S w k Y (i + 1) := fun w k Y i => by
    unfold BoundaryGeometry.reachBondsIn
    exact iUnion₂_congr fun A _ => eb A i
  have ef : ∀ (Y : Finset (Site n)) (h : Fin j → Form1 N n), IsBoundaryField G ρ j (geo.boundaryBondsIn S' Y) h ↔ IsBoundaryField G ρ j (geo.boundaryBondsIn S Y) h := fun Y h => by
    unfold IsBoundaryField
    simp only [eb]
  refine ⟨⟨𝒟, 𝔘, adm, anchors, ?_, fun Y hY F p => ?_, hX, hR, hA, had⟩, h.inner, h.anchors_subset⟩
  · exact { hB with
      domain_admissible := fun Y hY F p t ht => ⟨(hB.domain_admissible Y hY F p t ht).1, (ef _ _).2 (hB.domain_admissible Y hY F p t ht).2⟩
      holomorphicAlong := fun Y hY F p => by simpa only [eb] using hB.holomorphicAlong Y hY F p
      boundary_local := fun Y hY F p q r h h' e => hB.boundary_local Y hY F p q r h h' fun i μ x hx => e i μ x (by rw [eb]; exact hx)
      boundary_reach := fun Y hY F p q r h h' h1 h2 e => hB.boundary_reach Y hY F p q r h h' h1 h2 fun i μ x hx => e i μ x (by rw [er]; exact hx) }
  · simpa only [ef] using hO Y hY F p

end Bonds

section Labels

variable {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {hk : n < C.k}

/-- The pieces of the supports of the terms of the scales `j ≤ n` do not change in a step. -/
theorem Label.step_boundaryGeometry (σ : ℓ.StepChoice hk) (hLR : 27 < 8 * C.L * C.R (n + 1)) {j : ℕ} (hjn : j ≤ n) (hj : j ≤ C.k) :
    (ℓ.step σ hLR).boundaryGeometry j hj = ℓ.boundaryGeometry j hj := by
  have e : (ℓ.step σ hLR).Λ j = ℓ.Λ j := Label.step_Λ_of_ne σ hLR (Nat.ne_of_lt (Nat.lt_succ_of_le hjn))
  have e1 : (ℓ.step σ hLR).largeLayers j hj = ℓ.largeLayers j hj := by
    unfold Label.largeLayers Label.largeCubes Label.Z
    rw [e]
  unfold Label.boundaryGeometry Label.boundarySupport Label.boundaryFieldReach
  rw [e1]
  rfl

/-- The layers of the rotations of the terms of the scales `j ≤ n` do not change in a step. -/
theorem Label.step_rotationLayers (σ : ℓ.StepChoice hk) (hLR : 27 < 8 * C.L * C.R (n + 1)) {j : ℕ} (hjn : j ≤ n) (hj : j ≤ C.k) :
    (ℓ.step σ hLR).rotationLayers j hj = ℓ.rotationLayers j hj := by
  funext i
  unfold Label.rotationLayers
  split_ifs with hi
  · exact Label.step_Ω_of_ne σ hLR (Nat.ne_of_lt (Nat.lt_succ_of_le (hi.trans hjn)))
  · exact Label.step_innerΛ_of_ne σ hLR hj (Nat.ne_of_lt (Nat.lt_succ_of_le hjn))

end Labels

variable [CompactSpace G.carrier] {C : CubeSystem} {n : ℕ} {R₀ R₁ : ℕ} [NeZero R₀] [NeZero R₁] {P : Type*}

/-- **The data of a boundary or relic term** which enter the clause on its domain: the scale `j`, the family, the domain `X`, the relic regions near it, the pieces of its support, the layers of its rotations,
the bonds of the boundary fields, and the sets `W`, `W⁺` of the label. -/
structure FamilyData (N : ℕ) [NeZero N] (C : CubeSystem) (P : Type*) where
  j : ℕ
  hj : j ≤ C.k
  B : BoundaryFamily N (C.pi j hj) j P
  X : Finset (C.pi j hj).Idx
  regions : Finset (ℕ × Finset (Site C.size))
  geo : BoundaryGeometry (C.pi j hj)
  layers : ℕ → Finset (Site C.size)
  bonds : ℕ → Set (Fin 4 × Site C.size)
  W : Finset (Site C.size)
  Wp : Finset (Site C.size)

namespace FamilyData

variable (d : FamilyData N C P) (D : DomainSeq C.toScales C.eM C.eM_le_mT R₀)

/-- The layers of the rotations on the lattice of the sequence. -/
def lay (l : ℕ) : Finset (Site (SequenceAverages.N0 D.toSeqDom)) := (d.layers l).image (Site.cast D.size_eq_N0)

/-- The bonds of the boundary fields on the lattice of the sequence. -/
def bds (l : ℕ) : Set (Fin 4 × Site (SequenceAverages.N0 D.toSeqDom)) := {b | (b.1, b.2.cast D.size_eq_N0.symm) ∈ d.bonds l}

/-- The family on the lattice of the sequence, on the set `W`. -/
def fam (c : DensityConstants C G) (lam : ℝ) : BoundaryFamily N (stepGrid D.toSeqDom d.hj) d.j P :=
  ((d.B.cut d.W).castGrid D.size_eq_N0 (stepGrid D.toSeqDom d.hj) rfl).onRotations G (d.lay D) ⟨c.rotationRadius, lam, c.boundaryFieldRadius⟩

/-- The pieces of the support on the lattice of the sequence. -/
def geom : BoundaryGeometry (stepGrid D.toSeqDom d.hj) := (d.geo.cut d.W).castGrid D.size_eq_N0 (stepGrid D.toSeqDom d.hj) rfl

/-- The rotations which are close to `1` at the anchors. -/
def rot (c : DensityConstants C G) (lam : ℝ) : Set (Site (SequenceAverages.N0 D.toSeqDom) → (Matrix (Fin N) (Fin N) ℂ)ˣ) :=
  {r | ∀ q ∈ d.regions, ∀ y ∈ C.relicAnchors q, y ∈ d.W → AnchorBound (r (y.cast D.size_eq_N0)) (lam * (C.anchorConst * c.collection.ρ₂ q.1) * 2⁻¹ ^ (d.j - q.1))}

/-- The support `X^♮ ∩ W` in the torus. -/
def supp : Set (Tor (ellT D.toSeqDom.L D.toSeqDom.mT)) := C.toScales.toTorus (d.B.support d.X ∩ d.W)

/-- The margin of the support. -/
def margin : Set (Tor (ellT D.toSeqDom.L D.toSeqDom.mT)) :=
  extSet D.toSeqDom (C.toScales.toTorus (d.B.support d.X)) (24 * ((D.toSeqDom.L : ℝ) ^ D.toSeqDom.mM * sp D.toSeqDom.L D.toSeqDom.k d.j)) ∩
    WalkFamilies.latSupport D.toSeqDom (Site.cast D.size_eq_N0 '' (d.Wp : Set (Site C.size)))

/-- **The clause on the domain of a term** (`CoreTerm.IsDefinedAt`) for its data, with the domains `dom l`, `l ≤ j`, of the label. -/
def IsDefined (c : DensityConstants C G) {D₀ : DomainSeq C.toScales C.eM C.eM_le_mT R₁} {hG : G.LieInput} (Q : PairSetting hG D₀.toSeqDom) (ρ : StepRadii) (𝓡 : Set (Root D₀.toSeqDom N)) (Da : ℕ)
    (θmv τ : ℕ → ℝ) (𝔉 : Set (ScaleForms N (SequenceAverages.N0 D₀.toSeqDom))) (dom : ℕ → Finset (Site C.size)) (n : ℕ) (lam : ℝ) : Prop :=
  (d.fam D c lam).HasShapeAt G d.X (d.lay D) ⟨c.rotationRadius, lam, c.boundaryFieldRadius⟩ (d.geom D) (d.bds D) (d.rot D c lam)
      (((d.regions.biUnion C.relicAnchors) ∩ d.W).image (Site.cast D.size_eq_N0)) ∧
    ∀ (fl : ScaleForms N (SequenceAverages.N0 D.toSeqDom)), fl ∈ 𝔉 → (∀ l μ x, fl l μ x ∈ G.lie) → ∀ (p : P) (n' : ℕ), n ≤ n' → ∀ (P : PairData D₀.toSeqDom N)
      (Ω : ℕ → Set (Tor (ellT D.toSeqDom.L D.toSeqDom.mT))), (∀ l ≤ d.j, Ω l = C.toScales.toTorus (dom l)) →
      ∀ 𝔄 : Form1 N (SequenceAverages.N0 D.toSeqDom),
        PairData.IsJoined Q ρ 𝓡 .strict (P.move hG d.j Ω (d.supp D) 𝔄 0) →
        (P.move hG d.j Ω (d.supp D) 𝔄 0).HasRoom Q ρ n' (ρ.θ * ρ.β / 8) {z | ∃ q ∈ d.regions, z ∈ CoreTerm.anchorSites D Da q} →
        (∀ q ∈ d.regions, AnchorMove D₀.toSeqDom q.1 (d.supp D) (CoreTerm.anchorSites D Da q) P.U 𝔄 (θmv q.1 * 4⁻¹ ^ (n' - q.1))) →
        IsRegularIn hG D₀.toSeqDom τ d.j Ω (d.margin D) P.U →
        ∀ (r : Site (SequenceAverages.N0 D.toSeqDom) → (Matrix (Fin N) (Fin N) ℂ)ˣ) (h : Fin d.j → Form1 N (SequenceAverages.N0 D.toSeqDom)),
          IsRotation G (d.lay D) ⟨c.rotationRadius, lam, c.boundaryFieldRadius⟩ d.j ((d.fam D c lam).support d.X) r → r ∈ d.rot D c lam →
          IsBoundaryField G ⟨c.rotationRadius, lam, c.boundaryFieldRadius⟩ d.j ((d.geom D).boundaryBondsIn (d.bds D) ((d.fam D c lam).support d.X)) h →
          (pairRestrict ((d.fam D c lam).support d.X) ((P.move hG d.j Ω (d.supp D) 𝔄 0).Ub, (P.move hG d.j Ω (d.supp D) 𝔄 0).J), r, h) ∈ (d.fam D c lam).domain d.X fl p

/-- **The term is defined at all joined pairs of the size `s`** on its support with the domains `dom l`, `l ≤ j`, of the label (Core, `prop:chain-membership`(ii)): without a condition on a room or on a
move. The terms which a step creates have this property for the pairs of `𝔈_j(X; ρ)`. -/
def IsDefinedOver (c : DensityConstants C G) {D₀ : DomainSeq C.toScales C.eM C.eM_le_mT R₁} {hG : G.LieInput} (Q : PairSetting hG D₀.toSeqDom) (ρ : StepRadii) (𝓡 : Set (Root D₀.toSeqDom N))
    (τ : ℕ → ℝ) (𝔉 : Set (ScaleForms N (SequenceAverages.N0 D₀.toSeqDom))) (dom : ℕ → Finset (Site C.size)) (lam : ℝ) (s : PairSize) : Prop :=
  (d.fam D c lam).HasShapeAt G d.X (d.lay D) ⟨c.rotationRadius, lam, c.boundaryFieldRadius⟩ (d.geom D) (d.bds D) (d.rot D c lam)
      (((d.regions.biUnion C.relicAnchors) ∩ d.W).image (Site.cast D.size_eq_N0)) ∧
    ∀ (fl : ScaleForms N (SequenceAverages.N0 D.toSeqDom)), fl ∈ 𝔉 → (∀ l μ x, fl l μ x ∈ G.lie) → ∀ (p : P) (P : PairData D₀.toSeqDom N), P.j = d.j →
      (∀ l ≤ d.j, P.Ω l = C.toScales.toTorus (dom l)) → P.X = d.supp D → PairData.IsJoined Q ρ 𝓡 s P → IsRegularIn hG D₀.toSeqDom τ d.j P.Ω (d.margin D) P.U →
        ∀ (r : Site (SequenceAverages.N0 D.toSeqDom) → (Matrix (Fin N) (Fin N) ℂ)ˣ) (h : Fin d.j → Form1 N (SequenceAverages.N0 D.toSeqDom)),
          IsRotation G (d.lay D) ⟨c.rotationRadius, lam, c.boundaryFieldRadius⟩ d.j ((d.fam D c lam).support d.X) r → r ∈ d.rot D c lam →
          IsBoundaryField G ⟨c.rotationRadius, lam, c.boundaryFieldRadius⟩ d.j ((d.geom D).boundaryBondsIn (d.bds D) ((d.fam D c lam).support d.X)) h →
          (pairRestrict ((d.fam D c lam).support d.X) (P.Ub, P.J), r, h) ∈ (d.fam D c lam).domain d.X fl p

/-- A term which is defined at all joined pairs of `𝔈_j(X; θρ)` satisfies the clause on the moved pairs. -/
theorem IsDefinedOver.isDefined {d : FamilyData N C P} {D : DomainSeq C.toScales C.eM C.eM_le_mT R₀} {c : DensityConstants C G} {D₀ : DomainSeq C.toScales C.eM C.eM_le_mT R₁} {hG : G.LieInput}
    {Q : PairSetting hG D₀.toSeqDom} {ρ : StepRadii} {𝓡 : Set (Root D₀.toSeqDom N)} {τ : ℕ → ℝ} {𝔉 : Set (ScaleForms N (SequenceAverages.N0 D₀.toSeqDom))} {dom : ℕ → Finset (Site C.size)} {lam : ℝ}
    (h : d.IsDefinedOver D c Q ρ 𝓡 τ 𝔉 dom lam .strict) (Da : ℕ) (θmv : ℕ → ℝ) (n : ℕ) : d.IsDefined D c Q ρ 𝓡 Da θmv τ 𝔉 dom n lam :=
  ⟨h.1, fun fl hf hl p _ _ P Ω hΩ 𝔄 hJ _ _ hreg r f hr hrad hb => h.2 fl hf hl p (P.move hG d.j Ω (d.supp D) 𝔄 0) rfl hΩ rfl hJ hreg r f hr hrad hb⟩

/-- **The clause at the later scales**, and for bonds of the boundary fields and domains of the label which agree up to the scale of the term. -/
theorem IsDefined.mono {d : FamilyData N C P} {D : DomainSeq C.toScales C.eM C.eM_le_mT R₀} {c : DensityConstants C G} {D₀ : DomainSeq C.toScales C.eM C.eM_le_mT R₁} {hG : G.LieInput}
    {Q : PairSetting hG D₀.toSeqDom} {ρ : StepRadii} {𝓡 : Set (Root D₀.toSeqDom N)} {Da : ℕ} {θmv τ : ℕ → ℝ} {𝔉 𝔉₁ : Set (ScaleForms N (SequenceAverages.N0 D₀.toSeqDom))} {dom dom' : ℕ → Finset (Site C.size)} {n n₁ : ℕ} {lam : ℝ}
    (h : d.IsDefined D c Q ρ 𝓡 Da θmv τ 𝔉 dom n lam) (h𝔉 : 𝔉₁ ⊆ 𝔉) (hn : n ≤ n₁) (hdom : ∀ l ≤ d.j, dom' l = dom l) {b' : ℕ → Set (Fin 4 × Site C.size)} (hb : ∀ i : Fin d.j, b' (i + 1) = d.bonds (i + 1)) :
    ({ d with bonds := b' } : FamilyData N C P).IsDefined D c Q ρ 𝓡 Da θmv τ 𝔉₁ dom' n₁ lam := by
  have eb : ∀ i : Fin d.j, ({ d with bonds := b' } : FamilyData N C P).bds D (i + 1) = d.bds D (i + 1) := fun i => by
    unfold bds
    exact congrArg (fun s : Set (Fin 4 × Site C.size) => {b : Fin 4 × Site (SequenceAverages.N0 D.toSeqDom) | (b.1, b.2.cast D.size_eq_N0.symm) ∈ s}) (hb i)
  refine ⟨h.1.congr_bonds eb, fun fl hf𝔉 hfl p n' hn' P Ω hΩ 𝔄 hJ hroom ham hreg r f hr hrad hf => h.2 fl (h𝔉 hf𝔉) hfl p n' (hn.trans hn') P Ω (fun l hl => (hΩ l hl).trans (by rw [hdom l hl])) 𝔄 hJ hroom ham hreg r f hr hrad
    fun i μ x hx => hf i μ x ⟨?_, hx.2⟩⟩
  rw [eb i]
  exact hx.1

end FamilyData

namespace CoreTerm

/-- **The data of the term of the index `i`.** -/
def familyData (t : CoreTerm C G n) (D : DomainSeq C.toScales C.eM C.eM_le_mT R₀) (hn : n ≤ D.toSeqDom.k) (i : FinerIdx (S := D.toSeqDom) hn ⊕ {r // r ∈ t.label.relics}) :
    FamilyData N C t.Pending where
  j := (t.action.bdIdx t.label D hn i).1
  hj := (Nat.lt_succ_iff.1 (t.action.bdIdx t.label D hn i).1.2).trans hn
  B := t.oldFamily D hn i
  X := (t.action.bdIdx t.label D hn i).2
  regions := t.oldRegions D hn i
  geo := t.label.boundaryGeometry _ ((Nat.lt_succ_iff.1 (t.action.bdIdx t.label D hn i).1.2).trans hn)
  layers := t.label.rotationLayers (t.action.bdIdx t.label D hn i).1 ((Nat.lt_succ_iff.1 (t.action.bdIdx t.label D hn i).1.2).trans hn)
  bonds := t.formation.boundaryBonds
  W := t.label.support
  Wp := t.label.supportPlus

/-- **The clause of the density is the clause for the data of its terms.** -/
theorem isDefinedAt_iff (t : CoreTerm C G n) (c : DensityConstants C G) (D : DomainSeq C.toScales C.eM C.eM_le_mT R₀) (hn : n ≤ D.toSeqDom.k) {D₀ : DomainSeq C.toScales C.eM C.eM_le_mT R₁}
    {hG : G.LieInput} (Q : PairSetting hG D₀.toSeqDom) (ρ : StepRadii) (𝓡 : Set (Root D₀.toSeqDom N)) (Da : ℕ) (θmv τ : ℕ → ℝ) (𝔉 : Set (ScaleForms N (SequenceAverages.N0 D₀.toSeqDom))) (i : FinerIdx (S := D.toSeqDom) hn ⊕ {r // r ∈ t.label.relics})
    (lam : ℝ) : t.IsDefinedAt c D hn Q ρ 𝓡 Da θmv τ 𝔉 i lam ↔ (t.familyData D hn i).IsDefined D c Q ρ 𝓡 Da θmv τ 𝔉 t.label.Ω n lam := by
  rcases i with i | i
  · exact Iff.rfl
  · exact Iff.rfl

/-- **The data of the new boundary term** with the domain `X`, for the new family `B` and the label of the step with the choice `σ`. -/
def newFamilyData (t : CoreTerm C G n) {hk : n < C.k} (σ : t.label.StepChoice hk) (hLR : 27 < 8 * C.L * C.R (n + 1)) (B : BoundaryFamily N (C.pi (n + 1) hk) (n + 1) t.Pending)
    (X : Finset (C.pi (n + 1) hk).Idx) : FamilyData N C t.Pending where
  j := n + 1
  hj := hk
  B := B
  X := X
  regions := (t.label.step σ hLR).nearRelics (n + 1) ((C.pi (n + 1) hk).unionSites (enlargeIter B.width X))
  geo := (t.label.step σ hLR).boundaryGeometry (n + 1) hk
  layers := (t.label.step σ hLR).rotationLayers (n + 1) hk
  bonds := (t.formation.step hk σ hLR).boundaryBonds
  W := (t.label.step σ hLR).support
  Wp := (t.label.step σ hLR).supportPlus

/-- **The boundary terms of the last scale are defined at all joined pairs of `𝔈_{n+1}(X; ρ)`** (Core, `prop:chain-membership`(ii), for the families `B^{(n+1)}` which a step creates), at the fluctuation
fields of the class `𝔉`, with every admissible rotation and every boundary field. -/
def IsDefinedLast (t : CoreTerm C G (n + 1)) (c : DensityConstants C G) (D₀ : DomainSeq C.toScales C.eM C.eM_le_mT R₁) (hn : n + 1 ≤ D₀.toSeqDom.k) {hG : G.LieInput} (Q : PairSetting hG D₀.toSeqDom)
    (ρ : StepRadii) (𝓡 : Set (Root D₀.toSeqDom N)) (τ : ℕ → ℝ) (𝔉 : Set (ScaleForms N (SequenceAverages.N0 D₀.toSeqDom))) : Prop :=
  ∀ X ∈ t.label.boundaryDomains (Fin.last n), (t.familyData D₀ hn (.inl ⟨(Fin.last n).succ, X⟩)).IsDefinedOver D₀ c Q ρ 𝓡 τ 𝔉 t.label.Ω 1 .large

section Step

open DensityTerm.ComponentForm HistoryTests

variable {t : CoreTerm C G n} {c : DensityConstants C G} {f : t.ComponentForm} {r : ℝ} {L : ℕ}
  {O : OldTestsConstants} {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput} {eMc : ℕ} {hk : n < C.k}
  {T : c.historyTests.StepIdentitySetting O K hr hG eMc t.label hk} {Ω : t.label.newRegions hk} {R : Finset (C.s (n + 1) hk).Idx} {Λ : Finset (C.r (n + 1) hk).Idx}
  (hΛ : (Label.StepChoice.ofCascade (ℓ := t.label) Ω R Λ).newΛ = Λ) {w : StepWeights (f := f) T (Ω := Ω) (R := R) (Λ := Λ)}
  {I : t.stepTermField c f T Ω R Λ → ℂ} {hI : Measurable I} {S : Set (t.stepTermField c f T Ω R Λ)} {hS : MeasurableSet S}
  (ρc : CollectionRadii) (φ : Site C.size → ℝ) (Rn : (hj : n + 1 ≤ C.k) → RTermFamily N (C.pi (n + 1) hj))
  (B : (hj : n + 1 ≤ C.k) → BoundaryFamily N (C.pi (n + 1) hj) (n + 1) t.Pending) (e : ℝ)

/-- **The clause on the domains is carried by a step**: it holds for the terms of the new density if it holds for those of the old one and for the new boundary terms. -/
theorem isDefinedOnMoves_stepNewTerm {D₀ : DomainSeq C.toScales C.eM C.eM_le_mT R₁} {hn₀ : n ≤ D₀.toSeqDom.k} {hn₁ : n + 1 ≤ D₀.toSeqDom.k} {hG' : G.LieInput} {Q : PairSetting hG' D₀.toSeqDom}
    {ρ : StepRadii} {𝓡 : Set (Root D₀.toSeqDom N)} {Da : ℕ} {θmv τ : ℕ → ℝ}
    {𝔉 𝔉₁ : Set (ScaleForms N (SequenceAverages.N0 D₀.toSeqDom))} (h𝔉 : 𝔉₁ ⊆ 𝔉) (h : t.IsDefinedOnMoves c D₀ hn₀ Q ρ 𝓡 Da θmv τ 𝔉)
    (hnew : ∀ X ∈ (stepLabel T Ω R Λ).boundaryDomains (Fin.last n), ∃ lam : ℝ, (lam = 7 / 8 ∨ lam = 1) ∧
      (t.newFamilyData (.ofCascade Ω R Λ) T.hLR (B hk) X).IsDefined D₀ c Q ρ 𝓡 Da θmv τ 𝔉₁ (stepLabel T Ω R Λ).Ω (n + 1) lam) :
    (stepNewTerm hΛ w I hI (t.action.extend (stepLabel T Ω R Λ) ρc φ Rn B e) S hS).IsDefinedOnMoves c D₀ hn₁ Q ρ 𝓡 Da θmv τ 𝔉₁ := by
  -- the clause for an old family with the data of the new label
  have key : ∀ (hn : 1 ≤ n) (j : ℕ) (hjn : j ≤ n) (hj : j ≤ C.k) (B₀ : BoundaryFamily N (C.pi j hj) j t.Pending) (X : Finset (C.pi j hj).Idx) (reg : Finset (ℕ × Finset (Site C.size))) (lam : ℝ),
      FamilyData.IsDefined ⟨j, hj, B₀, X, reg, t.label.boundaryGeometry j hj, t.label.rotationLayers j hj, t.formation.boundaryBonds, t.label.support, t.label.supportPlus⟩ D₀ c Q ρ 𝓡 Da θmv τ 𝔉 t.label.Ω n lam →
      FamilyData.IsDefined ⟨j, hj, B₀, X, reg, (stepLabel T Ω R Λ).boundaryGeometry j hj, (stepLabel T Ω R Λ).rotationLayers j hj, (t.formation.step hk (.ofCascade Ω R Λ) T.hLR).boundaryBonds,
        (stepLabel T Ω R Λ).support, (stepLabel T Ω R Λ).supportPlus⟩ D₀ c Q ρ 𝓡 Da θmv τ 𝔉₁ (stepLabel T Ω R Λ).Ω (n + 1) lam := by
    intro hn j hjn hj B₀ X reg lam h1
    have e1 : (stepLabel T Ω R Λ).boundaryGeometry j hj = t.label.boundaryGeometry j hj := Label.step_boundaryGeometry _ _ hjn hj
    have e2 : (stepLabel T Ω R Λ).rotationLayers j hj = t.label.rotationLayers j hj := Label.step_rotationLayers _ _ hjn hj
    have e3 : (stepLabel T Ω R Λ).support = t.label.support := Label.step_support _ _ hn
    have e4 : (stepLabel T Ω R Λ).supportPlus = t.label.supportPlus := Label.step_supportPlus _ _ hn
    rw [e1, e2, e3, e4]
    exact h1.mono h𝔉 (Nat.le_succ n) (fun l hl => Label.step_Ω_of_ne _ _ (Nat.ne_of_lt (Nat.lt_succ_of_le (hl.trans hjn)))) fun i =>
      Label.Formation.boundaryBonds_step_of_ne t.formation hk _ T.hLR (Nat.ne_of_lt (Nat.lt_succ_of_le ((Nat.succ_le_of_lt i.2).trans hjn)))
  intro i hi
  rcases i with i | m
  · obtain ⟨j, X, hX, rfl⟩ := CoreTerm.exists_of_mem_bdSet_inl hi
    rcases Fin.eq_castSucc_or_eq_last j with ⟨j, rfl⟩ | rfl
    · -- a boundary term of a scale `j + 1 ≤ n`
      have hX' : X ∈ t.label.boundaryDomains j := (Finset.ext_iff.1 (boundaryDomains_stepLabel (T := T) (Ω := Ω) (R := R) (Λ := Λ) j) X).1 hX
      obtain ⟨lam, hl, hd⟩ := h (.inl ⟨j.succ, X⟩) (Finset.inl_mem_disjSum.2 (Finset.mem_sigma.2 ⟨Finset.mem_univ _, hX'⟩))
      refine ⟨lam, hl, (isDefinedAt_iff _ _ _ _ _ _ _ _ _ _ _ _ _).2 ?_⟩
      have k1 := key (Nat.one_le_iff_ne_zero.2 fun e => by subst e; exact j.elim0) (j + 1) j.2 (t.label.succ_le_k j) (t.action.B (j + 1) (t.label.succ_le_k j)) X _ lam
        ((isDefinedAt_iff _ _ _ _ _ _ _ _ _ _ _ _ _).1 hd)
      have eB := TermAction.extend_B_of_ne t.action (stepLabel T Ω R Λ) ρc φ Rn B e (j := j + 1) (by have := j.isLt; omega) (t.label.succ_le_k j)
      show FamilyData.IsDefined ⟨j + 1, t.label.succ_le_k j, (t.action.extend (stepLabel T Ω R Λ) ρc φ Rn B e).B (j + 1) (t.label.succ_le_k j), X,
        (stepLabel T Ω R Λ).nearRelics (j + 1) ((C.pi (j + 1) (t.label.succ_le_k j)).unionSites (enlargeIter ((t.action.extend (stepLabel T Ω R Λ) ρc φ Rn B e).B (j + 1) (t.label.succ_le_k j)).width X)),
        _, _, _, _, _⟩ D₀ c Q ρ 𝓡 Da θmv τ 𝔉₁ _ (n + 1) lam
      rw [eB]
      exact k1
    · -- a new boundary term
      obtain ⟨lam, hl, hd⟩ := hnew X hX
      refine ⟨lam, hl, (isDefinedAt_iff _ _ _ _ _ _ _ _ _ _ _ _ _).2 ?_⟩
      have eB := TermAction.extend_B_self t.action (stepLabel T Ω R Λ) ρc φ Rn B e hk
      show FamilyData.IsDefined ⟨n + 1, hk, (t.action.extend (stepLabel T Ω R Λ) ρc φ Rn B e).B (n + 1) hk, X,
        (stepLabel T Ω R Λ).nearRelics (n + 1) ((C.pi (n + 1) hk).unionSites (enlargeIter ((t.action.extend (stepLabel T Ω R Λ) ρc φ Rn B e).B (n + 1) hk).width X)),
        _, _, _, _, _⟩ D₀ c Q ρ 𝓡 Da θmv τ 𝔉₁ _ (n + 1) lam
      rw [eB]
      exact hd
  · -- a relic term
    have hm := t.label.relic_scale m.1 m.2
    obtain ⟨lam, hl, hd⟩ := h (.inr m) (Finset.inr_mem_disjSum.2 (Finset.mem_attach _ _))
    refine ⟨lam, hl, (isDefinedAt_iff _ _ _ _ _ _ _ _ _ _ _ _ _).2 ?_⟩
    exact key (hm.1.trans hm.2) m.1.1 hm.2 (t.label.relic_scale_le_k m.2) (t.relicTerm m.1 m.2).term {(t.relicTerm m.1 m.2).cube} _ lam ((isDefinedAt_iff _ _ _ _ _ _ _ _ _ _ _ _ _).1 hd)

/-- **The new boundary terms of a step are defined at the joined pairs of `𝔈_{n+1}(X; ρ)`**, if the new family is. -/
theorem isDefinedLast_stepNewTerm {D₀ : DomainSeq C.toScales C.eM C.eM_le_mT R₁} {hn₁ : n + 1 ≤ D₀.toSeqDom.k} {hG' : G.LieInput} {Q : PairSetting hG' D₀.toSeqDom}
    {ρ : StepRadii} {𝓡 : Set (Root D₀.toSeqDom N)} {τ : ℕ → ℝ} {𝔉 : Set (ScaleForms N (SequenceAverages.N0 D₀.toSeqDom))}
    (hnew : ∀ X ∈ (stepLabel T Ω R Λ).boundaryDomains (Fin.last n), (t.newFamilyData (.ofCascade Ω R Λ) T.hLR (B hk) X).IsDefinedOver D₀ c Q ρ 𝓡 τ 𝔉 (stepLabel T Ω R Λ).Ω 1 .large) :
    (stepNewTerm hΛ w I hI (t.action.extend (stepLabel T Ω R Λ) ρc φ Rn B e) S hS).IsDefinedLast c D₀ hn₁ Q ρ 𝓡 τ 𝔉 := by
  intro X hX
  have eB := TermAction.extend_B_self t.action (stepLabel T Ω R Λ) ρc φ Rn B e hk
  show FamilyData.IsDefinedOver ⟨n + 1, hk, (t.action.extend (stepLabel T Ω R Λ) ρc φ Rn B e).B (n + 1) hk, X,
    (stepLabel T Ω R Λ).nearRelics (n + 1) ((C.pi (n + 1) hk).unionSites (enlargeIter ((t.action.extend (stepLabel T Ω R Λ) ρc φ Rn B e).B (n + 1) hk).width X)),
    _, _, _, _, _⟩ D₀ c Q ρ 𝓡 τ 𝔉 _ 1 .large
  rw [eB]
  exact hnew X hX

end Step

end CoreTerm

end CoreLean.WilsonLoop

end
