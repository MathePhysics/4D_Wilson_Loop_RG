module

public import CoreLean.WilsonLoop.Core.NewBoundaryFamily
public import CoreLean.WilsonLoop.Core.StepNewPairs
public import CoreLean.WilsonLoop.Core.StepSetParts
public import CoreLean.WilsonLoop.Core.StepTermZones
public import CoreLean.WilsonLoop.Core.LayerPairRead

@[expose] public section

/-!
# The new boundary family of a step from the numbers `P(X)`

Core (`BALABAN_CORE.tex`), `thm:step-density` and its proof, `eq:new-boundary-term`: the numbers `P(X)` of a family of steps are parts on the set of the arguments of a step. From these
parts the family of the new boundary terms is formed: the new regular terms and the new `𝐑`-terms are subtracted, the collected terms are added, and the family has the clauses of a
density at the last scale and the values of the new boundary terms at the backgrounds.

* `HistoryTests.BoundaryChangeStep.newArgs`: **the set of the arguments of the new boundary term**, on the lattice of the density.
* `HistoryTests.BoundaryChangeStep.exists_stepFamily`: **the new boundary family.**
-/

open Set Filter

open scoped Classical Matrix Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices Blocks SeqDom SequenceAverages SequenceIndex WalkBridge WalkLocal PartitionUnity MultiscaleAverages RetainedGauge RetainedUnit
  RetainedVariational RetainedSmallField GaugeGroup GaugeGroup.LieSpace WalkFamilies Cubes CubeGrid DomainSeq PairConcrete GridMaps

/-- **The cubes `X^{∼w}`, `w ≤ 3`, of a set `X ⊆ Λ_j^{∼-1}` of cubes of `π_j` lie in `Λ_j`**, for `R_j ≥ 24`. -/
theorem Label.unionSites_enlargeIter_subset_Λ {C : CubeSystem} {m : ℕ} (ℓ : Label C m) {j : ℕ} (hj : j ≤ C.k) (hR : 24 ≤ C.R j) {X : Finset (C.pi j hj).Idx}
    (hX : (C.pi j hj).unionSites X ⊆ ℓ.innerΛ j hj) {w : ℕ} (hw : w ≤ 3) : (C.pi j hj).unionSites (Cubes.enlargeIter w X) ⊆ ℓ.Λ j := fun x hx => by
  obtain ⟨c, hc, hnear⟩ := Cubes.mem_enlargeIter.1 (CubeGrid.mem_unionSites.1 hx)
  obtain ⟨y, hy, hd⟩ := (C.pi j hj).exists_cubeOf_eq_dinf_le (Cubes.near_comm.1 hnear)
  have h1 : y ∈ ℓ.innerΛ j hj := hX (CubeGrid.mem_unionSites.2 (hy ▸ hc))
  have h2 : dinf y x ≤ (C.r j hj).side := by
    refine (Blocks.dinf_comm y x).trans_le (hd.trans ?_)
    rw [CubeSystem.r_side]
    calc w * (C.pi j hj).side = w * (C.M * C.L ^ j) := congrArg (w * ·) (pow_add C.L C.eM j)
      _ ≤ C.R j * (C.M * C.L ^ j) := Nat.mul_le_mul_right _ (hw.trans ((by norm_num : 3 ≤ 24).trans hR))
      _ = C.M * C.R j * C.L ^ j := by ring
  exact CubeGrid.unionSites_inner_subset _ (CubeGrid.mem_unionSites_of_mem_shrink h1 h2)

/-- The region `Λ_j` lies in the support of the label. -/
theorem Label.Λ_subset_support {C : CubeSystem} {m : ℕ} (ℓ : Label C m) {j : ℕ} (hj1 : 1 ≤ j) (hjm : j ≤ m) : ℓ.Λ j ⊆ ℓ.support := fun _ hx =>
  ℓ.Ω_one_subset_support (hj1.trans hjm) (ℓ.toDomainSeq.Ω_anti hj1 (ℓ.Λ_subset_Ω _ hx))

/-- The enlargements of the domains of the `𝐑`-terms lie in the support of the label. -/
theorem Label.unionSites_enlargeIter_subset_support {C : CubeSystem} {m : ℕ} (ℓ : Label C m) {j : ℕ} (hj1 : 1 ≤ j) (hjm : j ≤ m) (hj : j ≤ C.k) (hR : 24 ≤ C.R j) {X : Finset (C.pi j hj).Idx}
    (hX : (C.pi j hj).unionSites X ⊆ ℓ.innerΛ j hj) {w : ℕ} (hw : w ≤ 3) : (C.pi j hj).unionSites (Cubes.enlargeIter w X) ⊆ ℓ.support :=
  (ℓ.unionSites_enlargeIter_subset_Λ hj hR hX hw).trans (ℓ.Λ_subset_support hj1 hjm)

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {C : CubeSystem} {H : HistoryTests C G} {n : ℕ} {hk : n < C.k} {eM₁ R₂ : ℕ}
  {ℓ : Label C n} {σ : ℓ.StepChoice hk} (S : H.BoundaryChangeStep eM₁ R₂ σ) {P : Type*}

local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

set_option quotPrecheck false in
set_option hygiene false in
local notation "ℓn" => ℓ.step σ S.hLR
set_option quotPrecheck false in
set_option hygiene false in
local notation "eN" => (ℓ.step σ S.hLR).toDomainSeq.size_eq_N0

namespace HistoryTests.BoundaryChangeStep

/-- **The set of the arguments of the new boundary term** of `X` on the lattice of the density: the arguments of the step (`stepSet`) whose pairs lie in the sets of the subtracted
and of the collected `𝐑`-terms. -/
def newArgs (hG : G.LieInput) (Λ : Finset (C.r (n + 1) hk).Idx) {mw : ℕ} (hmw : mw ≤ (oldSeq S.seqDom n).mM) (hC : RetainedBaseCells (oldSeq S.seqDom n) mw) (k : ℕ)
    (R : RTermFamily N (C.pi (n + 1) hk)) (D : ℕ → ℕ) (Ro : (i : Fin n) → RTermFamily N (C.pi (i + 1) (Nat.succ_le_of_lt (i.2.trans hk)))) (βd t₀ n' γ₀ θ : ℝ) (δ : Fin (n + 1) → ℝ)
    (g φ₁ φ₂ : ℝ) (Nb : Set (Fin 4 × Site (SequenceAverages.N0 S.seqDom)))
    (𝒟 : Finset (C.pi (n + 1) hk).Idx → ScaleForms N (SequenceAverages.N0 S.seqDom) → P → Set (RepArgs N (SequenceAverages.N0 S.seqDom) (n + 1))) (X : Finset (C.pi (n + 1) hk).Idx) :
    ScaleForms N C.size → P → Set (BdArgs N C.size (n + 1) ((ℓn).boundarySupport (n + 1) hk 0 k X)) :=
  castArgs eN (rfl : S.termSites k X = _) (newTermPairs (Λi := (ℓn).innerΛ (n + 1) hk) R ℓn D Ro X ((ℓn).boundarySupport (n + 1) hk 0 k X) ∩ univ)
    (stepSet hG S.seqDom S.labelSites (S.fieldZone k X) (S.formZone k X) βd t₀ n' γ₀ θ (S.outerRecs Λ hmw hC) δ g φ₁ φ₂ (Fin.last n) Nb univ (𝒟 X))

variable {S}

/-- **The new boundary family of a step** (Core, `thm:step-density`). The numbers `P(X)` of the steps are parts on the set of the arguments; the family of the terms
`eq:new-boundary-term` is bounded, has open domains, reads the support of the label and the rotated fields, is real, and has the values of the new terms at the backgrounds. -/
theorem exists_stepFamily {hG : G.LieInput} (hGc : IsClosed G.mats) (hle : G.carrier ≤ G.complexified) {Sp : DensitySpaces N C} {Pd : PairSpaceParams N C G}
    (hSp : ∀ i Ω Y a₀ a₁, Sp.layerPairs i Ω Y a₀ a₁ = layerPairSpace Pd Ω i Y a₀ a₁) {ρb : BoundaryRadii} (hρb : ρb.IsValid (n + 1)) {k : ℕ} (hkR : k ≤ C.R (n + 1) / 8 + 4)
    {A₀ A₁ : ℕ → ℝ} {B₀ κ : ℝ} {Sb : ℕ → Set (Fin 4 × Site C.size)} {b : ℕ → ℝ} {Λ : Finset (C.r (n + 1) hk).Idx} {mw : ℕ} {hmw : mw ≤ (oldSeq S.seqDom n).mM}
    {hC : RetainedBaseCells (oldSeq S.seqDom n) mw} {βd t₀ n' γ₀ θ g φ₁ φ₂ : ℝ} {δ : Fin (n + 1) → ℝ} {Nb : Set (Fin 4 × Site (SequenceAverages.N0 S.seqDom))}
    {𝒟 : Finset (C.pi (n + 1) hk).Idx → ScaleForms N (SequenceAverages.N0 S.seqDom) → P → Set (RepArgs N (SequenceAverages.N0 S.seqDom) (n + 1))}
    (h𝒟L : ∀ X ∈ (ℓn).boundaryDomains (Fin.last n), ∀ F p, 𝒟 X F p ⊆ layerRead (ℓn).toDomainSeq Pd (ℓn).Ω (n + 1) (S.termSet k X) A₀ A₁)
    (h𝒟f : ∀ X ∈ (ℓn).boundaryDomains (Fin.last n), (ℓn).bdRelics (Fin.last n) X = ∅ → ∀ F p p', 𝒟 X F p = 𝒟 X F p')
    -- the new regular terms, the new `𝐑`-terms, and the collected terms
    {E : RegularFamily N (C.pi (n + 1) hk) (C.cells (n + 1) hk)} {𝔘E : PairSets N (C.pi (n + 1) hk)} {E₀ κE : ℝ} (hE : E.IsReadRegular G 𝔘E E₀ κE) (hE₀ : 0 ≤ E₀)
    (hEm : ∀ X ∈ (ℓn).boundaryDomains (Fin.last n), ∀ hXY : (C.pi (n + 1) hk).unionSites X ⊆ (ℓn).boundarySupport (n + 1) hk 0 k X, (C.pi (n + 1) hk).unionSites X ⊆ (ℓn).Λ (n + 1) →
      ∀ F p (s : BdArgs N C.size (n + 1) ((ℓn).boundarySupport (n + 1) hk 0 k X)), BdArgs.cast eN (rfl : S.termSites k X = _) s ∈
        stepSet hG S.seqDom S.labelSites (S.fieldZone k X) (S.formZone k X) βd t₀ n' γ₀ θ (S.outerRecs Λ hmw hC) δ g φ₁ φ₂ (Fin.last n) Nb univ (𝒟 X) F p → s.1.restrict hXY ∈ 𝔘E X)
    {R : RTermFamily N (C.pi (n + 1) hk)} {𝔘R : (X : Finset (C.pi (n + 1) hk).Idx) → Set (PairOn N (R.sites X))} {ρR : CubeGrid C.size} {ϱ κR : ℝ}
    (hR : R.IsBounded G 𝔘R ρR ϱ κR) (hRo : R.HasOpenDomains G) (hϱ : 0 ≤ ϱ) {D : ℕ → ℕ} {Ro : (i : Fin n) → RTermFamily N (C.pi (i + 1) (Nat.succ_le_of_lt (i.2.trans hk)))}
    {𝔘o : (i : Fin n) → (X : Finset (C.pi (i + 1) (Nat.succ_le_of_lt (i.2.trans hk))).Idx) → Set (PairOn N ((Ro i).sites X))} {ρo : Fin n → CubeGrid C.size} {ϱo : Fin n → ℝ} {κo : ℝ}
    (ho : ∀ i, (Ro i).IsBounded G (𝔘o i) (ρo i) (ϱo i) κo) (hoo : ∀ i, (Ro i).HasOpenDomains G) (hϱo : ∀ i, 0 ≤ ϱo i)
    (hRw : R.width = 0) (hR24 : ∀ i ≤ n, 24 ≤ C.R i)
    {bC : Finset (C.pi (n + 1) hk).Idx → Fin n → ℝ} (hbC₀ : ∀ X i, 0 ≤ bC X i)
    (hbC : ∀ X ∈ (ℓn).boundaryDomains (Fin.last n), ∀ i : Fin n, ∀ hD : ((i : ℕ) + 1) + D (i + 1) = n + 1, IsCollectedBound C (Nat.succ_le_of_lt (i.2.trans hk)) hD hk X (ϱo i) κo (bC X i))
    -- the numbers `P(X)`
    {Ωs : Type*} {F : Ωs → ScaleForms N C.size} {p : Ωs → P} {U : Ωs → Config N C.size} {h : Ωs → Fin (n + 1) → Form1 N C.size} {a : ℂ}
    {Pt : Ωs → Finset (C.pi (n + 1) hk).Idx → ℂ} {bP : Finset (C.pi (n + 1) hk).Idx → ℝ}
    (hP : ∀ X ∈ (ℓn).boundaryDomains (Fin.last n), HasPart G S.labelSites (S.readRecs Sb k X) (((ℓn).bdRelics (Fin.last n) X).biUnion C.relicAnchors |>.image (Site.cast eN))
      (stepSet hG S.seqDom S.labelSites (S.fieldZone k X) (S.formZone k X) βd t₀ n' γ₀ θ (S.outerRecs Λ hmw hC) δ g φ₁ φ₂ (Fin.last n) Nb univ (𝒟 X))
      (fun ω l => Form1.cast eN (cutForms (n + 1) (F ω) l)) p (fun ω => (PairOn.ofCurrent a hG (S.termSites k X) (Config.cast eN (U ω)), 1, fun i => Form1.cast eN (h ω i)))
      ((ℓn).bdRelics (Fin.last n) X = ∅) (fun ω => Pt ω X) (bP X))
    (hB : ∀ X ∈ (ℓn).boundaryDomains (Fin.last n), bP X + ((C.cells (n + 1) hk).pointsIn ((C.pi (n + 1) hk).unionSites X ∩ (ℓn).innerΛ (n + 1) hk)).card * (E₀ * Real.exp (-κE * (C.pi (n + 1) hk).linSize X)) +
      ϱ * Real.exp (-κR * (C.pi (n + 1) hk).linSize X) + ∑ i, bC X i ≤ B₀ * Real.exp (-κ * (C.pi (n + 1) hk).linSize X))
    (hF : ∀ ω i μ x, F ω i μ x ∈ G.lie)
    (ht : ∀ X ∈ (ℓn).boundaryDomains (Fin.last n), ∀ ω, BdArgs.Real G (PairOn.ofCurrent a hG ((ℓn).boundarySupport (n + 1) hk 0 k X) (U ω), 1, h ω))
    (ht𝒜 : ∀ X ∈ (ℓn).boundaryDomains (Fin.last n), ∀ ω,
      (PairOn.ofCurrent a hG ((ℓn).boundarySupport (n + 1) hk 0 k X) (U ω), 1, h ω) ∈ S.newArgs hG Λ hmw hC k R D Ro βd t₀ n' γ₀ θ δ g φ₁ φ₂ Nb 𝒟 X (cutForms (n + 1) (F ω)) (p ω) ∧
      BdArgs.normal (ℓn).support (BoundaryFamily.readBonds ((ℓn).boundaryGeometry (n + 1) hk) Sb 0 k X) (PairOn.ofCurrent a hG ((ℓn).boundarySupport (n + 1) hk 0 k X) (U ω), 1, h ω) ∈
        S.newArgs hG Λ hmw hC k R D Ro βd t₀ n' γ₀ θ δ g φ₁ φ₂ Nb 𝒟 X (cutForms (n + 1) (F ω)) (p ω)) :
    ∃ Dat val, (((ℓn).partsFamily G (Fin.last n) ρb Sb k b Dat val).IsBounded G ((ℓn).boundaryDomains (Fin.last n))
        (fun X ↦ Sp.layerPairsIn (n + 1) (ℓn).Ω A₀ A₁ (ℓn).support (((ℓn).partsFamily G (Fin.last n) ρb Sb k b Dat val).support X)) ((ℓn).rotationLayers (n + 1) (hk)) ρb ((ℓn).boundaryGeometry (n + 1) (hk)) Sb
        (fun X => (ℓn).anchorRotations N (n + 1) ((C.pi (n + 1) (hk)).unionSites (enlargeIter 0 X)) b) B₀ κ ∧
      (∀ X ∈ (ℓn).boundaryDomains (Fin.last n), ∀ F p, ∀ s ∈ ((ℓn).partsFamily G (Fin.last n) ρb Sb k b Dat val).domain X F p,
        s.2.1 ∈ (ℓn).anchorRotations N (n + 1) ((C.pi (n + 1) (hk)).unionSites (enlargeIter 0 X)) b) ∧
      ((ℓn).partsFamily G (Fin.last n) ρb Sb k b Dat val).HasOpenDomains G ((ℓn).boundaryDomains (Fin.last n)) ((ℓn).rotationLayers (n + 1) (hk)) ρb ((ℓn).boundaryGeometry (n + 1) (hk)) Sb
        (fun X => (ℓn).anchorRotations N (n + 1) ((C.pi (n + 1) (hk)).unionSites (enlargeIter 0 X)) b)) ∧
      (∀ X ∈ (ℓn).boundaryDomains (Fin.last n), ¬ ((ℓn).partsFamily G (Fin.last n) ρb Sb k b Dat val).PendingFree X → ((ℓn).bdRelics (Fin.last n) X).Nonempty) ∧
      ((ℓn).partsFamily G (Fin.last n) ρb Sb k b Dat val).ReadsOn ((ℓn).boundaryDomains (Fin.last n)) (ℓn).support ∧
      ((ℓn).partsFamily G (Fin.last n) ρb Sb k b Dat val).ReadsRotatedFields G ((ℓn).boundaryDomains (Fin.last n)) (fun X => ((ℓn).bdRelics (Fin.last n) X).biUnion C.relicAnchors) ∧
      ((ℓn).partsFamily G (Fin.last n) ρb Sb k b Dat val).IsRealOnReal G ∧
      (∀ X ∈ (ℓn).boundaryDomains (Fin.last n), ∀ F p, ∀ s ∈ ((ℓn).partsFamily G (Fin.last n) ρb Sb k b Dat val).domain X F p,
        BdArgs.normal (ℓn).support (BoundaryFamily.readBonds ((ℓn).boundaryGeometry (n + 1) (hk)) Sb 0 k X) s ∈ S.newArgs hG Λ hmw hC k R D Ro βd t₀ n' γ₀ θ δ g φ₁ φ₂ Nb 𝒟 X (cutForms (n + 1) F) p) ∧
      (∀ X ∈ (ℓn).boundaryDomains (Fin.last n), ∀ F p (s : BdArgs N C.size (n + 1) ((ℓn).boundarySupport (n + 1) (hk) 0 k X)),
        s.2.1 ∈ (ℓn).anchorRotations N (n + 1) ((C.pi (n + 1) (hk)).unionSites (enlargeIter 0 X)) b →
        IsRotation G ((ℓn).rotationLayers (n + 1) (hk)) ρb (n + 1) ((ℓn).boundarySupport (n + 1) (hk) 0 k X) s.2.1 →
        IsBoundaryField G ρb (n + 1) (((ℓn).boundaryGeometry (n + 1) (hk)).boundaryBondsIn Sb ((ℓn).boundarySupport (n + 1) (hk) 0 k X)) s.2.2 →
        (∀ u : Site C.size → GLN, (∀ x, u x ∈ G.carrier) → u * s.2.1 ∈ (ℓn).anchorRotations N (n + 1) ((C.pi (n + 1) (hk)).unionSites (enlargeIter 0 X)) b →
          (s.gauge u).normal (ℓn).support (BoundaryFamily.readBonds ((ℓn).boundaryGeometry (n + 1) (hk)) Sb 0 k X) ∈ S.newArgs hG Λ hmw hC k R D Ro βd t₀ n' γ₀ θ δ g φ₁ φ₂ Nb 𝒟 X (cutForms (n + 1) F) p) →
        (∀ u : Site C.size → GLN, (∀ x, u x ∈ G.carrier) → u * s.2.1 ∈ (ℓn).anchorRotations N (n + 1) ((C.pi (n + 1) (hk)).unionSites (enlargeIter 0 X)) b →
          (s.conj.gauge u).normal (ℓn).support (BoundaryFamily.readBonds ((ℓn).boundaryGeometry (n + 1) (hk)) Sb 0 k X) ∈ S.newArgs hG Λ hmw hC k R D Ro βd t₀ n' γ₀ θ δ g φ₁ φ₂ Nb 𝒟 X (cutForms (n + 1) (conjForms F)) p) →
          s ∈ ((ℓn).partsFamily G (Fin.last n) ρb Sb k b Dat val).domain X F p) ∧
      ∀ X ∈ (ℓn).boundaryDomains (Fin.last n), ∀ ω, (PairOn.ofCurrent a hG ((ℓn).boundarySupport (n + 1) hk 0 k X) (U ω), 1, h ω) ∈ ((ℓn).partsFamily G (Fin.last n) ρb Sb k b Dat val).domain X (F ω) (p ω) →
        ((ℓn).partsFamily G (Fin.last n) ρb Sb k b Dat val) X (PairOn.ofCurrent a hG ((ℓn).boundarySupport (n + 1) hk 0 k X) (U ω)) (F ω) (p ω) 1 (h ω) = ((newBoundaryTerm (Pt ω) E R a hG ((ℓn).Λ (n + 1)) ((ℓn).innerΛ (n + 1) hk) (U ω) X +
          ∑ i : Fin n, if hD : ((i : ℕ) + 1) + D (i + 1) = n + 1 then (Ro i).collectedBoundaryInto ℓn hD hk X (PairOn.ofCurrent a hG ((C.pi (n + 1) hk).unionSites X) (U ω)) else 0).re : ℂ) := by
  have hY : ∀ X, (C.pi (n + 1) hk).unionSites X ⊆ (ℓn).boundarySupport (n + 1) hk 0 k X := fun X => (ℓn).enlargeIter_subset_boundarySupport (n + 1) hk 0 k X
  have hd : ∀ X ∈ (ℓn).boundaryDomains (Fin.last n), X ∈ Cubes.domains (C.pi (n + 1) hk).num := fun X hX => (Finset.mem_filter.1 hX).1
  -- the sites of the terms lie in the support of the label
  have hΛW : ∀ X : Finset (C.pi (n + 1) hk).Idx, (C.pi (n + 1) hk).unionSites X ⊆ (ℓn).Λ (n + 1) → (C.pi (n + 1) hk).unionSites X ⊆ (ℓn).support := fun X hX =>
    hX.trans (((ℓn).Λ_subset_Ω _).trans (((ℓn).toDomainSeq.Ω_anti (Nat.succ_pos n)).trans ((ℓn).Ω_one_subset_support (Nat.succ_pos n))))
  have hRs : ∀ X, R.sites X = (C.pi (n + 1) hk).unionSites X := fun X => congrArg (fun w => (C.pi (n + 1) hk).unionSites (Cubes.enlargeIter w X)) hRw
  have hRW : ∀ X, (C.pi (n + 1) hk).unionSites X ⊆ (ℓn).innerΛ (n + 1) hk → R.sites X ⊆ (ℓn).support ∧ R.sites X ⊆ (ℓn).boundarySupport (n + 1) hk 0 k X := fun X hX =>
    ⟨(hRs X).subset.trans (hΛW X (hX.trans ((C.r (n + 1) hk).shrinkSites_subset ((ℓn).Λ (n + 1)) 1))), (hRs X).subset.trans (hY X)⟩
  have hoW : ∀ X : Finset (C.pi (n + 1) hk).Idx, ∀ i : Fin n, ((i : ℕ) + 1) + D (i + 1) = n + 1 → ∀ X' ∈ Cubes.domains (C.pi (i + 1) (Nat.succ_le_of_lt (i.2.trans hk))).num,
      (C.pi (i + 1) (Nat.succ_le_of_lt (i.2.trans hk))).unionSites X' ⊆ (ℓn).innerΛ (i + 1) (Nat.succ_le_of_lt (i.2.trans hk)) →
        (Ro i).sites X' ⊆ (C.pi (n + 1) hk).unionSites X → (Ro i).sites X' ⊆ (ℓn).support := fun X i _ X' _ h1 _ =>
    (ℓn).unionSites_enlargeIter_subset_support (Nat.succ_pos _) (Nat.succ_le_succ i.2.le) _ (hR24 _ i.2) h1 ((ho i).width_eq.elim (fun h => h.trans_le (Nat.zero_le 3)) fun h => h.le)
  refine Label.exists_newBoundaryFamily (ℓ := ℓn) (j := Fin.last n) (ρ := ρb) (Sb := Sb) (k := k) (b := b) (α₀ := A₀) (α₁ := A₁) (B₀ := B₀) (κ := κ) hG hGc hle hSp hρb hkR
    (𝒜 := S.newArgs hG Λ hmw hC k R D Ro βd t₀ n' γ₀ θ δ g φ₁ φ₂ Nb 𝒟)
    (fun X hX Fv pv s hs _ => ?_) (fun X hX Fv pv => ?_) (fun X hX hf => ?_) (F := F) (p := p) (t := fun X ω => (PairOn.ofCurrent a hG ((ℓn).boundarySupport (n + 1) hk 0 k X) (U ω), 1, h ω))
    (z := fun X ω => newBoundaryTerm (Pt ω) E R a hG ((ℓn).Λ (n + 1)) ((ℓn).innerΛ (n + 1) hk) (U ω) X +
        ∑ i : Fin n, if hD : ((i : ℕ) + 1) + D (i + 1) = n + 1 then (Ro i).collectedBoundaryInto ℓn hD hk X (PairOn.ofCurrent a hG ((C.pi (n + 1) hk).unionSites X) (U ω)) else 0)
    (fun X hX => HasPart.newBoundary_castArgs (F := fun ω => cutForms (n + 1) (F ω)) eN rfl rfl rfl (fun i μ x => ?_) (hP X hX) (hd X hX) (hY X) (hΛW X) hE hE₀ (hEm X hX (hY X)) hR hϱ
      (fun hc => (hRW X hc).1) (fun hc => (hRW X hc).2) ho hϱo (hoW X) (hbC₀ X) (hbC X hX)) hB hF ht ht𝒜
  · -- the pairs lie in the space of the density
    rw [DensitySpaces.mem_layerPairsIn, hSp]
    exact restrict_mem_layerPairSpace (D := (ℓn).toDomainSeq) (hG := hG) rfl Finset.inter_subset_left (Finset.image_subset_image Finset.inter_subset_right) (h𝒟L X hX _ pv) (stepSet_subset_stepDat hs.2)
  · -- the set is open
    exact isRelOpen_castArgs eN rfl ((termPairSet_newTermPairs (hd X hX) hR hRo (fun hc => (hRW X hc).1) ho hoo (hoW X)).inter TermPairSet.univ) (isRelOpen_stepSet hGc TermPairSet.univ)
  · -- the pending variables
    refine castArgs_congr eN rfl fun Fv p p' => ?_
    unfold stepSet
    rw [h𝒟f X hX hf Fv p p']
  · -- the bonds of the boundary field
    change (μ, (x.cast eN).cast (eN).symm) ∈ ((ℓn).boundaryGeometry (n + 1) hk).reachBondsIn Sb 0 k X (i + 1) ↔ _
    rw [Site.cast_cast_symm]
    exact Iff.rfl

end HistoryTests.BoundaryChangeStep

end CoreLean.WilsonLoop

end
