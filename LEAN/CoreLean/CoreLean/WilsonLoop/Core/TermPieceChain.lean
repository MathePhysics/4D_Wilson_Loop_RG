module

public import CoreLean.WilsonLoop.Core.ChainCollars
public import CoreLean.WilsonLoop.Core.ChainDomainStages
public import CoreLean.WilsonLoop.Core.ChainFieldsNonempty
public import CoreLean.WilsonLoop.Core.PieceIdentity
public import CoreLean.WilsonLoop.Core.PieceLinking

/-!
# The three expansions of a term of the old label

Core, `def:term-pieces` and `lem:term-pieces`(i).  The reading set is in the grid of the
parameters. Its first enlargement `Y₁` is a set of sites on the finer grid. The domains of the
three configurations grow in the reverse order to that in which the configurations are formed.
-/

@[expose] public section

open Finset Metric Function
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Cubes Label ParamExp

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]
  {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : ROperationParams}
  {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)}

namespace Cubes

variable {m : ℕ} [NeZero m] {κ : Type*} [Fintype κ] {X : κ → Finset (Fin 4 → ZMod m)}
  {D : Finset (Fin 4 → ZMod m)} {σ : ℕ → Finset (Fin 4 → ZMod m)}

/-- **The cubes of the parameters of an expansion do not touch the complement of its domain** (Core,
`def:term-pieces`(i)): the cubes of `σ_i` and the inner cubes which lie in the domain `D°_{i+1}` lie
there with a margin of one cube.  So a field of the chain on the domain reads its parameters without a
cut-off (`def:chain-fields`). -/
theorem inter_pieceDomain_subset_shrink
    (hsep : Pairwise fun k l ↦ Disjoint (enlarge (enlargeIter 3 (X k))) (enlargeIter 3 (X l)))
    (i : ℕ) : (σ i ∪ innerCubes X) ∩ pieceDomain X D σ (i + 1) ⊆
      shrink 1 (pieceDomain X D σ (i + 1)) := by
  intro c hc
  obtain ⟨hc, hcD⟩ := mem_inter.1 hc
  have key {A : Finset (Fin 4 → ZMod m)} (hcA : c ∈ A)
      (hA : enlarge A ⊆ pieceDomain X D σ (i + 1)) : c ∈ shrink 1 (pieceDomain X D σ (i + 1)) :=
    (enlargeIter_subset_iff (k := 1)).1 hA hcA
  obtain hc | hc := mem_union.1 hc
  · exact key (mem_union_right (pieceDomain X D σ i) hc) subset_union_left
  · obtain ⟨k, hk⟩ := mem_innerCubes.1 hc
    -- the set `X^{∼3}` of the component is one of those which are joined to the domain
    have hmeet : (enlargeIter 3 (X k) ∩ enlarge (pieceDomain X D σ i ∪ σ i)).Nonempty := by
      obtain hcB | hcB := mem_union.1 hcD
      · exact ⟨c, mem_inter.2 ⟨hk, hcB⟩⟩
      · obtain ⟨l, hl, hcl⟩ := mem_meetingUnion.1 hcB
        obtain rfl : l = k := by
          by_contra hlk
          exact disjoint_left.1 (hsep hlk) hcl hk
        exact hl
    exact key hk ((subset_meetingUnion (A := fun k ↦ enlarge (enlargeIter 3 (X k))) hmeet).trans
      subset_union_right)

end Cubes

namespace Label

/-- The fixed data of a chain for a term (Core, `def:term-pieces`). -/
structure TermPieceChain (ℓ : Label C n) (G : GaugeGroup N) [CompactSpace G.carrier]
    (P : ROperationParams) (𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)) where
  h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳
  hL : 28 ≤ C.L
  𝔫 : StageNumbers C G
  R : Finset (C.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)
  size : ℝ
  centre : ℓ.BodyCentre P.toOperationParams G 𝔫.cubeTest.hG
  κ : ℝ
  E : ChainFamilies h𝒳 hL 𝔫.toBoundaryParams κ
  /-- The reading set `X'ₙₐₜ`. -/
  D : Finset (C.pi n ℓ.ord_le).Idx
  /-- The enlargement of `D_*` by a layer of the finer grid. -/
  Y₁ : Finset (Site C.size)

end Label

namespace Label.TermPieceChain


variable (A : TermPieceChain ℓ G P 𝒳)

/-- The pair and component fields at which the term is read (Core, `def:chain-fields`).
The first frame can be chosen before `s₂` and the second before `s₁`. -/
structure TermPiecePoint (A : TermPieceChain ℓ G P 𝒳) where
  F : PairFrame N C.size
  f : Finset (C.pi n ℓ.ord_le).Idx → ComponentFields C n P.toOperationParams G
  inner : Config N C.size
  frame₃ : ℓ.ChainDomains → ((C.pi n ℓ.ord_le).Idx → ℂ) → PairFrame N C.size
  frame₂ : ℓ.ChainDomains → ((C.pi n ℓ.ord_le).Idx → ℂ) → ((C.pi n ℓ.ord_le).Idx → ℂ) → PairFrame N C.size

/-- The sets of the three expansions in the numbering of `Cubes.pieceDomain`. -/
def pieceTriple {α : Type*} (a b c : α) : ℕ → α
  | 0 => a
  | 1 => b
  | _ + 2 => c

/-- The domains after `k` expansions. Later domains are still the torus (Core, `def:term-pieces`). -/
def pieceStages (σ : ℕ → Finset (C.pi n ℓ.ord_le).Idx) (k : ℕ) : ℓ.ChainDomains where
  Y₁ := A.Y₁
  Y₂ := if 1 ≤ k then pieceDomain (fun X : 𝒳 ↦ X.val) A.D σ 1 else univ
  Y₃ := if 2 ≤ k then pieceDomain (fun X : 𝒳 ↦ X.val) A.D σ 2 else univ
  Y := if 3 ≤ k then pieceDomain (fun X : 𝒳 ↦ X.val) A.D σ 3 else univ

/-- The parameters live one layer inside the domain of their pair (Core, `def:chain-fields`). -/
def pieceParameters (D : ℓ.ChainDomains) (s : Fin 3 → (C.pi n ℓ.ord_le).Idx → ℂ) : ℓ.ChainParameters where
  s₁ := (shrink 1 D.Y₂).piecewise (s 0) 0
  s₂ := (shrink 1 D.Y₃).piecewise (s 1) 0
  s₃ := (shrink 1 D.Y).piecewise (s 2) 0

variable {A} (u : A.TermPiecePoint) (D : ℓ.ChainDomains) (s : Fin 3 → (C.pi n ℓ.ord_le).Idx → ℂ)

/-- Frames of the two intermediate pairs (Core, `def:chain-entries`). -/
def TermPiecePoint.pieceFrames : ChainFrames N C.size where
  first := u.frame₃ D (pieceParameters D s).s₃
  second := u.frame₂ D (pieceParameters D s).s₂ (pieceParameters D s).s₃
  inner := u.inner

/-- The first configuration, on `Y₃`. -/
def TermPiecePoint.pieceFirst : Config N C.size :=
  A.h𝒳.domainFirstConfig A.hL A.𝔫 A.R A.size D A.centre A.E u.F u.f (pieceParameters D s)

/-- The second configuration, on `Y₂`. -/
def TermPiecePoint.pieceSecond : Config N C.size :=
  A.h𝒳.domainSecondConfig A.hL A.𝔫 A.R A.size D A.centre A.E u.F u.f (pieceParameters D s)
    (u.pieceFrames D s)

/-- The third configuration, on `Y₁` (Core, `def:term-pieces`(iii)). -/
def TermPiecePoint.pieceThird : Config N C.size :=
  A.h𝒳.domainThirdConfig A.hL A.𝔫 A.R A.size D A.centre A.E u.F u.f (pieceParameters D s)
    (u.pieceFrames D s)

/-- Data of the reading of the third configuration. The boundary field may depend on the
configuration through `eq:read-boundary-field`. -/
structure TermPieceRead (N : ℕ) (C : CubeSystem) where
  gauge : Config N C.size → Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ
  boundary : Config N C.size → ScaleForms N C.size

/-- The representative `R` in the evaluation pair, with `c₁ = R^{t⁻¹}`. -/
def TermPieceRead.pieceRep (b : TermPieceRead N C) (U : Config N C.size) : Config N C.size :=
  U.gauge (b.gauge U)

/-- The geometric hypotheses on the reading set (Core, `def:term-pieces`). -/
structure IsPieceGeometry (A : TermPieceChain ℓ G P 𝒳) : Prop where
  separated : Pairwise fun X X' : 𝒳 ↦ Disjoint (enlarge (enlargeIter 3 X.val))
    (enlargeIter 3 X'.val)
  cells : (C.cells n ℓ.ord_le).IsUnion A.Y₁
  subset : A.Y₁ ⊆ (C.pi n ℓ.ord_le).unionSites (enlarge (pieceBase (fun X : 𝒳 ↦ X.val) A.D))
  /-- `Y₁ = D_*^⊛` contains the cubes of the finer grid which touch the reading set. -/
  layer : (C.grid (C.eM - 1 + n) (C.eM_sub_one_add_le ℓ.ord_le)).enlargeSites 1 ((C.pi n ℓ.ord_le).unionSites (pieceBase (fun X : 𝒳 ↦ X.val) A.D)) ⊆ A.Y₁

/-- The frames and the bounds on the data at one point of the polydisc (Core,
`prop:parameter-field`, `def:chain-entries`). -/
structure TermPiecePoint.IsPieceFrame : Prop where
  frames : A.h𝒳.AreDomainFrames A.hL A.𝔫 A.R A.size D A.centre A.E u.F u.f
    (pieceParameters D s) (u.pieceFrames D s)
  small : ∀ a : ℝ, a = 16 ∨ a = 1 → A.h𝒳.IsDomainDefined A.hL A.𝔫 A.R A.size D A.centre
    A.E u.F u.f (pieceParameters D s) (u.pieceFrames D s) a
  base_mem : ∀ b ∈ bondsIn ((C.pi n ℓ.ord_le).unionSites D.Y), u.F.config b.1 b.2 ∈ G.complexified
  first_mem : ∀ b ∈ bondsIn ((C.pi n ℓ.ord_le).unionSites D.Y₃),
    (u.pieceFrames D s).first.config b.1 b.2 ∈ G.complexified
  second_mem : ∀ b ∈ bondsIn ((C.pi n ℓ.ord_le).unionSites D.Y₂),
    (u.pieceFrames D s).second.config b.1 b.2 ∈ G.complexified

/-- The frames on nested domains have real transitions where they describe the same pair
(Core, `lem:second-entry`(i)). -/
structure TermPiecePoint.PieceTransitions (D' : ℓ.ChainDomains) (s' : Fin 3 → (C.pi n ℓ.ord_le).Idx → ℂ) : Prop where
  first : EqOnBondsIn ((C.pi n ℓ.ord_le).unionSites D.Y₃) (u.pieceFirst D s)
      (u.pieceFirst D' s') → ∀ x ∈ (C.pi n ℓ.ord_le).unionSites D.Y₃,
    ((u.pieceFrames D' s').first.gauge x)⁻¹ * (u.pieceFrames D s).first.gauge x ∈ G.carrier
  second : EqOnBondsIn ((C.pi n ℓ.ord_le).unionSites D.Y₂) (u.pieceSecond D s)
      (u.pieceSecond D' s') → ∀ x ∈ (C.pi n ℓ.ord_le).unionSites D.Y₂,
    ((u.pieceFrames D' s').second.gauge x)⁻¹ * (u.pieceFrames D s).second.gauge x ∈ G.carrier

/-- The stages used by the expansion. -/
def IsPieceStage (A : TermPieceChain ℓ G P 𝒳) (D : ℓ.ChainDomains) : Prop :=
  ∃ σ k, D = A.pieceStages σ k

/-- All stages of the expansion. -/
def pieceStageSet (A : TermPieceChain ℓ G P 𝒳) : Set ℓ.ChainDomains := {D | A.IsPieceStage D}

/-- The hypotheses on the chain at the parameters in `𝒮` (Core, `def:chain-fields`), for the stages in `𝒟`. The sum of the pieces at a real pair uses all stages, some of which have the domain `𝕋`. A piece uses
its last stage only, and a complex pair is given on the domain of this stage only. -/
structure TermPiecePoint.IsPieceChain (𝒟 : Set ℓ.ChainDomains) (𝒮 : Set (Fin 3 → (C.pi n ℓ.ord_le).Idx → ℂ)) : Prop where
  geometry : A.IsPieceGeometry
  pos : 0 < A.κ
  pair : A.E.IsPairFunction
  defined : ∀ D ∈ 𝒟, ∀ s ∈ 𝒮, u.IsPieceFrame D s

/-- The hypotheses for fewer stages. -/
theorem TermPiecePoint.IsPieceChain.mono {u : A.TermPiecePoint} {𝒟 𝒟' : Set ℓ.ChainDomains} {𝒮 : Set (Fin 3 → (C.pi n ℓ.ord_le).Idx → ℂ)} (H : u.IsPieceChain 𝒟 𝒮) (h : 𝒟' ⊆ 𝒟) : u.IsPieceChain 𝒟' 𝒮 where
  geometry := H.geometry
  pos := H.pos
  pair := H.pair
  defined D hD := H.defined D (h hD)

/-- The hypotheses for the parameters of two sets. -/
theorem TermPiecePoint.IsPieceChain.union {u : A.TermPiecePoint} {𝒟 : Set ℓ.ChainDomains} {𝒮 𝒮' : Set (Fin 3 → (C.pi n ℓ.ord_le).Idx → ℂ)} (H : u.IsPieceChain 𝒟 𝒮) (H' : u.IsPieceChain 𝒟 𝒮') : u.IsPieceChain 𝒟 (𝒮 ∪ 𝒮') where
  geometry := H.geometry
  pos := H.pos
  pair := H.pair
  defined D hD s hs := hs.elim (H.defined D hD s) (H'.defined D hD s)

/-- **The transitions between the frames of one pair are real at the real parameters** (Core, `def:chain-entries`, `lem:second-entry`(i)), between two of the stages in `𝒟` and within one stage. This is a property of a real
argument: there the transformations of the frames have values in `G` at the real parameters. At complex parameters they have not. -/
def TermPiecePoint.PieceCompatible (u : A.TermPiecePoint) (𝒟 : Set ℓ.ChainDomains) (𝒮 : Set (Fin 3 → (C.pi n ℓ.ord_le).Idx → ℂ)) : Prop :=
  ∀ D ∈ 𝒟, ∀ D' ∈ 𝒟, D.Y₃ ⊆ D'.Y₃ → D.Y₂ ⊆ D'.Y₂ → ∀ s ∈ 𝒮, ∀ s' ∈ 𝒮,
    (∀ j i, (s j i).im = 0) → (∀ j i, (s' j i).im = 0) → u.PieceTransitions D s D' s'

/-- The transitions for fewer stages. -/
theorem TermPiecePoint.PieceCompatible.mono {u : A.TermPiecePoint} {𝒟 𝒟' : Set ℓ.ChainDomains} {𝒮 : Set (Fin 3 → (C.pi n ℓ.ord_le).Idx → ℂ)} (H : u.PieceCompatible 𝒟 𝒮) (h : 𝒟' ⊆ 𝒟) : u.PieceCompatible 𝒟' 𝒮 :=
  fun D hD D' hD' ↦ H D (h hD) D' (h hD')

/-- The transitions for fewer parameters. -/
theorem TermPiecePoint.PieceCompatible.mono_params {u : A.TermPiecePoint} {𝒟 : Set ℓ.ChainDomains} {𝒮 𝒮' : Set (Fin 3 → (C.pi n ℓ.ord_le).Idx → ℂ)} (H : u.PieceCompatible 𝒟 𝒮) (h : 𝒮' ⊆ 𝒮) : u.PieceCompatible 𝒟 𝒮' :=
  fun D hD D' hD' h₃ h₂ s hs s' hs' ↦ H D hD D' hD' h₃ h₂ s (h hs) s' (h hs')

/-- The identities of `prop:chain-real` on the domains where a member is replaced.
Off their supports the first two minimisers are continued by the same centre. -/
structure TermPiecePoint.AtMembers (U₃ U₂ U₁ : GField G C.size) : Prop where
  first : ∀ D, A.IsPieceStage D → D.Y = univ →
    EqOnBondsIn ((C.pi n ℓ.ord_le).unionSites D.Y₃ ∩ (ℓ.linkSupport ∪ ℓ.treatedRegion 𝒳))
      (u.pieceFirst D 1) U₃.toConfig
  first_off : ∀ D, A.IsPieceStage D → D.Y = univ →
    ∀ b ∉ bondsIn ((C.pi n ℓ.ord_le).unionSites D.Y₃ ∩ (ℓ.linkSupport ∪ ℓ.treatedRegion 𝒳)),
      u.pieceFirst D 1 b.1 b.2 = A.centre.chain.field₃.toConfig b.1 b.2
  second : ∀ D, A.IsPieceStage D → D.Y = univ → D.Y₃ = univ →
    EqOnBondsIn ((C.pi n ℓ.ord_le).unionSites D.Y₂ ∩
      (ℓ.chainOuterRegion P.toOperationParams 𝒳 ∩ ℓ.linkSupport)) (u.pieceSecond D 1) U₂.toConfig
  second_off : ∀ D, A.IsPieceStage D → D.Y = univ → D.Y₃ = univ →
    ∀ b ∉ bondsIn ((C.pi n ℓ.ord_le).unionSites D.Y₂ ∩
      (ℓ.chainOuterRegion P.toOperationParams 𝒳 ∩ ℓ.linkSupport)),
      u.pieceSecond D 1 b.1 b.2 = A.centre.chain.field₂.toConfig b.1 b.2
  third : u.pieceThird (A.pieceStages (fun _ ↦ ∅) 0) 1 = U₁.toConfig


variable {u D s} {σ : ℕ → Finset (C.pi n ℓ.ord_le).Idx}

omit [NeZero N] in
private theorem eqOnBondsIn_common_continuation {m : ℕ} [NeZero m]
    {X Y W : Finset (Site m)} {U V R Z : Config N m} (h : X ⊆ Y)
    (hu : EqOnBondsIn (X ∩ W) U R) (hv : EqOnBondsIn (Y ∩ W) V R)
    (hu' : ∀ b ∉ bondsIn (X ∩ W), U b.1 b.2 = Z b.1 b.2)
    (hv' : ∀ b ∉ bondsIn (Y ∩ W), V b.1 b.2 = Z b.1 b.2) : EqOnBondsIn X U V := by
  intro b hb
  by_cases hb' : b ∈ bondsIn (Y ∩ W)
  · have hW := mem_bondsIn.1 hb'
    exact (hu b (mem_bondsIn.2 ⟨mem_inter.2 ⟨(mem_bondsIn.1 hb).1, (mem_inter.1 hW.1).2⟩,
      mem_inter.2 ⟨(mem_bondsIn.1 hb).2, (mem_inter.1 hW.2).2⟩⟩)).trans (hv b hb').symm
  exact (hu' b (fun hx ↦ hb' (bondsIn_mono (inter_subset_inter h Subset.rfl) hx))).trans
    (hv' b hb').symm

/-- The domains of the expansion contain the components they meet. -/
theorem IsPieceGeometry.union_pieceDomain (h : A.IsPieceGeometry) (i : ℕ) :
    IsUnionOfComponents 𝒳 (pieceDomain (fun X : 𝒳 ↦ X.val) A.D σ i) :=
  fun X hX ↦ subset_pieceDomain_of_nonempty_inter (k := ⟨X, hX⟩) h.separated

/-- At the parameters of a coefficient, cutting to the interior of the next domain leaves
every parameter in that domain unchanged. -/
theorem IsPieceGeometry.pieceCut_eq (h : A.IsPieceGeometry) (i : ℕ)
    {p : (C.pi n ℓ.ord_le).Idx → ℂ}
    (hp : ∀ x ∉ σ i ∪ innerCubes (fun X : 𝒳 ↦ X.val), p x = 0) :
    let Y := pieceDomain (fun X : 𝒳 ↦ X.val) A.D σ (i + 1)
    ∀ x ∈ Y, (shrink 1 Y).piecewise p 0 x = (shrink 1 univ).piecewise p 0 x := by
  intro Y x hx
  by_cases hx' : x ∈ shrink 1 Y
  · simp [hx', shrink_mono (subset_univ Y) 1 hx']
  have he : p x = 0 := hp x fun h' ↦ hx' (inter_pieceDomain_subset_shrink h.separated i
    (mem_inter.2 ⟨h', hx⟩))
  simp [Finset.piecewise, he]

/-- **The domains of a piece** (Core, `lem:term-pieces`(ii)). -/
theorem IsPieceGeometry.pieceDomains_subset (h : A.IsPieceGeometry)
    (σ : ℕ → Finset (C.pi n ℓ.ord_le).Idx) :
    let Y := indexDomain (fun X : 𝒳 ↦ X.val) A.D σ 3
    let D := A.pieceStages σ 3
    pieceBase (fun X : 𝒳 ↦ X.val) A.D ⊆ Y ∧
      D.Y₁ ⊆ (C.pi n ℓ.ord_le).unionSites (enlarge Y) ∧ D.Y₂ ⊆ enlarge Y ∧
      D.Y₃ ⊆ enlargeIter 2 Y ∧ D.Y ⊆ enlargeIter 3 Y :=
  ⟨pieceBase_subset_indexDomain, h.subset.trans (CubeGrid.unionSites_mono enlarge_pieceBase_subset),
    pieceDomain_subset_enlargeIter_indexDomain (i := 1) (by decide : 1 ≤ 3),
    pieceDomain_subset_enlargeIter_indexDomain (i := 2) (by decide : 2 ≤ 3),
    pieceDomain_subset_enlargeIter_indexDomain (i := 3) le_rfl⟩

/-- Every component used on a domain of the chain lies in the index domain. -/
theorem pieceDomain_component_subset_indexDomain {X : Finset (C.pi n ℓ.ord_le).Idx} (hX : X ∈ 𝒳)
    (h : (X ∩ (A.pieceStages σ 3).Y).Nonempty) :
    X ⊆ indexDomain (fun X : 𝒳 ↦ X.val) A.D σ 3 :=
  (subset_enlargeIter 3 X).trans (enlargeIter_three_subset_indexDomain (X := fun X : 𝒳 ↦ X.val)
    (D := A.D) (σ := σ) (r := 3) (k := ⟨X, hX⟩) h)


variable [ConnectedSpace G.carrier] {𝒮 : Set (Fin 3 → (C.pi n ℓ.ord_le).Idx → ℂ)} {D' : ℓ.ChainDomains}
  {𝒟 : Set ℓ.ChainDomains} (H : u.IsPieceChain 𝒟 𝒮) (hD : D ∈ 𝒟) (hD' : D' ∈ 𝒟)
  (hs : s ∈ 𝒮)

include H hD hD' hs

/-- Restricting the pair to the last domain gives the same first configuration. -/
theorem TermPiecePoint.IsPieceChain.pieceFirst_eq (h₃ : D.Y₃ = D'.Y₃)
    (h₃Y : D.Y₃ ⊆ D.Y) (hY : D.Y ⊆ D'.Y) (hu : IsUnionOfComponents 𝒳 D.Y)
    (ht : ∀ i ∈ D.Y, (pieceParameters D s).s₃ i = (pieceParameters D' s).s₃ i) :
    u.pieceFirst D s = u.pieceFirst D' s := by
  have h := (H.defined D hD s hs).small 16 (.inl rfl)
  have h' := (H.defined D' hD' s hs).small 1 (.inr rfl)
  have hF : PairFrame.SamePairOn G (C.spacing 0) ((C.pi n ℓ.ord_le).unionSites D.Y) u.F u.F :=
    ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ ↦ by rw [inv_mul_cancel]; exact G.carrier.one_mem⟩
  unfold TermPiecePoint.pieceFirst AreSmallOld.domainFirstConfig
  rw [← h₃]
  refine AreSmallOld.firstConfig_congr (ℓ.isUnion_cells_unionSites _) (fun _ _ ↦ rfl)
    (fun _ _ _ ↦ rfl) fun b hb ↦ ?_
  exact DomainSeq.paramCubeField_apply_eq_on_subdomain H.pos H.pair.new hY h.first h'.first
    (A.h𝒳.fieldCubes_subset_shrink hu h.first.parameters) (fun i hi _ ↦ ht i hi) hF
    (H.defined D hD s hs).base_mem (fun _ _ ↦ rfl) h.first_small h'.first_small
    (CubeGrid.unionSites_mono h₃Y (mem_bondsIn.1 hb).1) b.1

/-- The second configuration when the domain of the first is restricted. -/
theorem TermPiecePoint.IsPieceChain.pieceSecond_eq (Hc : u.PieceCompatible 𝒟 𝒮) (hre : ∀ j i, (s j i).im = 0) (h₂ : D.Y₂ = D'.Y₂) (h₂₃ : D.Y₂ ⊆ D.Y₃)
    (h₃ : D.Y₃ ⊆ D'.Y₃) (hu : IsUnionOfComponents 𝒳 D.Y₃)
    (ht : ∀ i ∈ D.Y₃, (pieceParameters D s).s₂ i = (pieceParameters D' s).s₂ i)
    (hc : EqOnBondsIn ((C.pi n ℓ.ord_le).unionSites D.Y₃) (u.pieceFirst D s) (u.pieceFirst D' s)) :
    u.pieceSecond D s = u.pieceSecond D' s := by
  have h := H.defined D hD s hs
  have h' := H.defined D' hD' s hs
  exact AreSmallOld.domainSecondConfig_eq H.pos H.pair.outer h₂ h₂₃ h₃ hu h.frames h'.frames
    (h.small 16 (.inl rfl)) (h'.small 1 (.inr rfl)) (fun i hi _ ↦ ht i hi)
    ((Hc D hD D' hD' h₃ (le_of_eq h₂) s hs s hs hre hre).first hc) (fun b hb ↦
      h'.first_mem b (bondsIn_mono (CubeGrid.unionSites_mono h₃) hb)) hc

/-- The third configuration when the domain of the second is restricted. -/
theorem TermPiecePoint.IsPieceChain.pieceThird_eq (Hc : u.PieceCompatible 𝒟 𝒮) (hre : ∀ j i, (s j i).im = 0) (h₁ : D.Y₁ = A.Y₁) (h₁' : D'.Y₁ = A.Y₁)
    (h₁₂ : D.Y₁ ⊆ (C.pi n ℓ.ord_le).unionSites D.Y₂)
    (h₂ : D.Y₂ ⊆ D'.Y₂) (h₃ : D.Y₃ ⊆ D'.Y₃) (hu : IsUnionOfComponents 𝒳 D.Y₂)
    (ht : ∀ i ∈ D.Y₂, (pieceParameters D s).s₁ i = (pieceParameters D' s).s₁ i)
    (hc : EqOnBondsIn ((C.pi n ℓ.ord_le).unionSites D.Y₂) (u.pieceSecond D s) (u.pieceSecond D' s)) :
    u.pieceThird D s = u.pieceThird D' s := by
  have h := H.defined D hD s hs
  have h' := H.defined D' hD' s hs
  exact AreSmallOld.domainThirdConfig_eq H.pos H.pair.label A.𝔫.one_le_eMc (h₁.trans h₁'.symm)
    h₁₂ h₂ (h₁.symm ▸ H.geometry.cells) hu h.frames h'.frames (h.small 16 (.inl rfl))
    (h'.small 1 (.inr rfl)) (fun i hi _ ↦ ht i hi)
    ((Hc D hD D' hD' h₃ h₂ s hs s hs hre hre).second hc) (fun b hb ↦
      h'.second_mem b (bondsIn_mono (CubeGrid.unionSites_mono h₂) hb)) (fun _ _ ↦ rfl) hc

omit hD hD' hs H


omit [ConnectedSpace G.carrier] in
/-- The first domain lies in the second. -/
theorem IsPieceGeometry.pieceStage_subset (h : A.IsPieceGeometry) :
    A.Y₁ ⊆ (C.pi n ℓ.ord_le).unionSites (pieceDomain (fun X : 𝒳 ↦ X.val) A.D σ 1) :=
  h.subset.trans (CubeGrid.unionSites_mono (enlarge_pieceDomain_subset 0))

namespace TermPiecePoint.IsPieceChain

variable (Ha : u.IsPieceChain A.pieceStageSet 𝒮) (Hc : u.PieceCompatible A.pieceStageSet 𝒮) {U₃ U₂ U₀ : GField G C.size} (hU : u.AtMembers U₃ U₂ U₀)
  (σ : ℕ → Finset (C.pi n ℓ.ord_le).Idx)
  {p q : (C.pi n ℓ.ord_le).Idx → ℂ}
  (hp : ∀ i ∉ σ 0 ∪ innerCubes (fun X : 𝒳 ↦ X.val), p i = 0)
  (hq : ∀ i ∉ σ 1 ∪ innerCubes (fun X : 𝒳 ↦ X.val), q i = 0)

include Ha Hc hU hp in
/-- **The second expansion at one** (Core, `lem:term-pieces`(i)). -/
theorem pieceStage_one (ht : ![p, 1, 1] ∈ 𝒮) (hre : ∀ j i, ((![p, 1, 1] : Fin 3 → (C.pi n ℓ.ord_le).Idx → ℂ) j i).im = 0) :
    u.pieceThird (A.pieceStages σ 1) ![p, 1, 1] =
      u.pieceThird (A.pieceStages σ 0) ![p, 1, 1] := by
  have d : A.IsPieceStage (A.pieceStages σ 1) := ⟨_, _, rfl⟩
  have e : A.IsPieceStage (A.pieceStages σ 0) := ⟨_, _, rfl⟩
  refine Ha.pieceThird_eq (𝒟 := A.pieceStageSet) d e ht Hc hre rfl rfl (Ha.geometry.pieceStage_subset (σ := σ)) (subset_univ _)
    Subset.rfl (Ha.geometry.union_pieceDomain (σ := σ) 1) (Ha.geometry.pieceCut_eq (σ := σ) 0 hp) ?_
  have h₂ : ∀ B, u.pieceSecond B ![p, 1, 1] = u.pieceSecond B 1 := fun _ ↦ by
    unfold TermPiecePoint.pieceSecond AreSmallOld.domainSecondConfig
    unfold AreSmallOld.domainFirstField AreSmallOld.domainSecondField
    rfl
  rw [h₂, h₂]
  exact eqOnBondsIn_common_continuation
        (X := (C.pi n ℓ.ord_le).unionSites (A.pieceStages σ 1).Y₂)
        (Y := (C.pi n ℓ.ord_le).unionSites (A.pieceStages σ 0).Y₂)
        (W := ℓ.chainOuterRegion P.toOperationParams 𝒳 ∩ ℓ.linkSupport) (R := U₂.toConfig)
        (U := u.pieceSecond (A.pieceStages σ 1) 1) (V := u.pieceSecond (A.pieceStages σ 0) 1)
        (Z := A.centre.chain.field₂.toConfig)
        (CubeGrid.unionSites_mono (subset_univ _))
    (hU.second _ d rfl rfl) (hU.second _ e rfl rfl)
    (hU.second_off _ d rfl rfl) (hU.second_off _ e rfl rfl)

include Ha Hc hU hq in
/-- **The third expansion at one** (Core, `lem:term-pieces`(i)). -/
theorem pieceStage_two (ht : ![p, q, 1] ∈ 𝒮) (hre : ∀ j i, ((![p, q, 1] : Fin 3 → (C.pi n ℓ.ord_le).Idx → ℂ) j i).im = 0) :
    u.pieceThird (A.pieceStages σ 2) ![p, q, 1] =
      u.pieceThird (A.pieceStages σ 1) ![p, q, 1] := by
  have d : A.IsPieceStage (A.pieceStages σ 2) := ⟨_, _, rfl⟩
  have e : A.IsPieceStage (A.pieceStages σ 1) := ⟨_, _, rfl⟩
  refine Ha.pieceThird_eq (𝒟 := A.pieceStageSet) d e ht Hc hre rfl rfl (Ha.geometry.pieceStage_subset (σ := σ)) Subset.rfl (subset_univ _)
    (Ha.geometry.union_pieceDomain (σ := σ) 1) (fun _ _ ↦ rfl) ?_
  have h₃ : ∀ B, u.pieceFirst B ![p, q, 1] = u.pieceFirst B 1 := fun _ ↦ by
    unfold TermPiecePoint.pieceFirst AreSmallOld.domainFirstConfig AreSmallOld.domainFirstField
    rfl
  have hc := Ha.pieceSecond_eq (𝒟 := A.pieceStageSet) d e ht Hc hre rfl (pieceDomain_mono (by decide : 1 ≤ 2)) (subset_univ _)
    (Ha.geometry.union_pieceDomain (σ := σ) 2) (Ha.geometry.pieceCut_eq (σ := σ) 1 hq)
    (by
      rw [h₃, h₃]
      exact eqOnBondsIn_common_continuation
        (X := (C.pi n ℓ.ord_le).unionSites (A.pieceStages σ 2).Y₃)
        (Y := (C.pi n ℓ.ord_le).unionSites (A.pieceStages σ 1).Y₃)
        (W := ℓ.linkSupport ∪ ℓ.treatedRegion 𝒳) (R := U₃.toConfig)
        (U := u.pieceFirst (A.pieceStages σ 2) 1) (V := u.pieceFirst (A.pieceStages σ 1) 1)
        (Z := A.centre.chain.field₃.toConfig)
        (CubeGrid.unionSites_mono (subset_univ _))
        (hU.first _ d rfl) (hU.first _ e rfl) (hU.first_off _ d rfl) (hU.first_off _ e rfl))
  rw [hc]

include Ha Hc hs in
/-- **The last coefficient reads the pair on `Y`** (Core, `lem:term-pieces`(i), (ii)). -/
theorem pieceStage_three
    (ht : ∀ i ∉ σ 2 ∪ innerCubes (fun X : 𝒳 ↦ X.val), s 2 i = 0) (hre : ∀ j i, (s j i).im = 0) :
    u.pieceThird (A.pieceStages σ 3) s = u.pieceThird (A.pieceStages σ 2) s := by
  have d : A.IsPieceStage (A.pieceStages σ 3) := ⟨_, _, rfl⟩
  have e : A.IsPieceStage (A.pieceStages σ 2) := ⟨_, _, rfl⟩
  have hc := Ha.pieceFirst_eq (𝒟 := A.pieceStageSet) d e hs rfl (pieceDomain_mono (by decide : 2 ≤ 3)) (subset_univ _)
    (Ha.geometry.union_pieceDomain (σ := σ) 3) (Ha.geometry.pieceCut_eq (σ := σ) 2 ht)
  have hc' := Ha.pieceSecond_eq (𝒟 := A.pieceStageSet) d e hs Hc hre rfl (pieceDomain_mono (by decide : 1 ≤ 2)) Subset.rfl
    (Ha.geometry.union_pieceDomain (σ := σ) 2) (fun _ _ ↦ rfl) (by rw [hc])
  exact Ha.pieceThird_eq (𝒟 := A.pieceStageSet) d e hs Hc hre rfl rfl (Ha.geometry.pieceStage_subset (σ := σ)) Subset.rfl Subset.rfl
    (Ha.geometry.union_pieceDomain (σ := σ) 1) (fun _ _ ↦ rfl) (by rw [hc'])

end TermPiecePoint.IsPieceChain


end Label.TermPieceChain

end CoreLean.WilsonLoop

end

