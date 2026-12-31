module

public import CoreLean.WilsonLoop.Core.TermPieceLocal
public import CoreLean.WilsonLoop.Core.TermPieceReach
public import CoreLean.WilsonLoop.Core.OperationExponent
public import CoreLean.WilsonLoop.Core.PieceParameterLine
public import CoreLean.WilsonLoop.Core.ThirdPairRead

/-!
# The pieces of a term of the old label

Core, `def:term-pieces`, `lem:term-pieces`(i)–(iii), `prop:r-local-terms`(i)–(iii).
The three expansions use the readings of the third configurations at a fixed pair
(`Label.TermPieceChain.PieceReading`). The representative and the boundary field are supplied by the
reading, including the data of the plain chain when needed; readings of one configuration have the
same value by continuation from the real pairs (`StepFrame.PieceValuesAgree`). The hypotheses on holomorphy and the bound concern the unexpanded
term. The statements apply to all six summands of `Label.TermIdx`.
-/

@[expose] public section

open Finset Metric Function Filter
open scoped Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean.WilsonLoop

open Cubes Label ParamExp

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]
  {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : ROperationParams}
  {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)}

open Label.TermPieceChain


namespace TermAction

variable {Q : Type*} (T : TermAction N C Q) (τ : ℓ.TermIdx)

/-- The reading set `D` in the grid of the parameters (Core, `def:term-pieces`). For a
boundary term this uses the enlargement of its support in `Label.readingSet`. -/
def pieceReadingSet : Finset (C.pi n ℓ.ord_le).Idx :=
  (C.pi n ℓ.ord_le).meeting (T.termSet τ)

omit [NeZero N] in
/-- Every set counted by `outsideValue` is a union of cubes of the parameter grid. -/
theorem isUnion_termSet : (C.pi n ℓ.ord_le).IsUnion (T.termSet τ) := by
  have hs {j : ℕ} (hj : j ≤ n) (X : Finset (C.pi j (hj.trans ℓ.ord_le)).Idx) :
      (C.pi n ℓ.ord_le).IsUnion (C.scaleSet hj ℓ.ord_le X) := by
    rcases hj.eq_or_lt with rfl | h
    · rw [CubeSystem.scaleSet, dite_eq_right (lt_irrefl _)]
      exact CubeGrid.isUnion_unionSites _
    rw [CubeSystem.scaleSet_of_lt h]
    exact CubeGrid.isUnion_unionSites _
  match τ with
  | .inl ⟨_, _⟩ => exact CubeGrid.isUnion_unionSites _
  | .inr (.inl ⟨j, _, X⟩) => exact hs j.2 X
  | .inr (.inr (.inl ⟨j, _, X⟩)) => exact hs j.2 X
  | .inr (.inr (.inr (.inl ⟨j, z⟩))) => exact hs j.2 (ℓ.couplingDomain j z)
  | .inr (.inr (.inr (.inr (.inl ⟨j, X⟩)))) => exact hs j.2 X
  | .inr (.inr (.inr (.inr (.inr ⟨j, X⟩)))) =>
    exact (hs j.2 X).union ((C.pi n ℓ.ord_le).isUnion_enlargeSites 1 _)

omit [NeZero N] in
/-- Passing to cubes introduces no new sites. -/
theorem unionSites_pieceReadingSet :
    (C.pi n ℓ.ord_le).unionSites (T.pieceReadingSet τ) = T.termSet τ := by
  rw [pieceReadingSet, (T.isUnion_termSet τ).meeting_eq_inner, (T.isUnion_termSet τ).unionSites_inner]

/-- The set used by the old exponent lies in the index domain of each of its pieces. -/
theorem termSet_subset_pieceIndex {A : TermPieceChain ℓ G P 𝒳} (hD : A.D = T.pieceReadingSet τ)
    (σ : ℕ → Finset (C.pi n ℓ.ord_le).Idx) :
    T.termSet τ ⊆ (C.pi n ℓ.ord_le).unionSites (indexDomain (fun X : 𝒳 ↦ X.val) A.D σ 3) := by
  rw [← T.unionSites_pieceReadingSet τ, ← hD]
  exact CubeGrid.unionSites_mono (subset_indexDomain 3)

end TermAction

namespace Label.TermPieceChain

variable (A : TermPieceChain ℓ G P 𝒳) (σ : ℕ → Finset (C.pi n ℓ.ord_le).Idx) (i : ℕ)

/-- The sets `J_X` of the components admitted at expansion `i` (Core, `def:term-pieces`(i)). -/
def admittedPieceSources (X : 𝒳) : Finset (C.pi n ℓ.ord_le).Idx :=
  if (enlargeIter 3 X.val ∩ enlarge
    (pieceDomain (fun X : 𝒳 ↦ X.val) A.D σ i ∪ σ i)).Nonempty then ℓ.pieceSources 𝒳 X else ∅

variable {A}

/-- An active path from an outer cube stays one layer inside the domain. In particular
the source it reaches was admitted at this expansion. -/
theorem IsPieceGeometry.subset_touchingPart_admitted (h : A.IsPieceGeometry)
    {T : Finset (C.pi n ℓ.ord_le).Idx} (hT : T ⊆ innerCubes (fun X : 𝒳 ↦ X.val)) :
    let Γ := wallGraph (ZMod (C.pi n ℓ.ord_le).num)
    σ i ⊆ Γ.touchingPart (σ i ∪ T) (besideSources (ℓ.pieceSources 𝒳)) ↔
    σ i ⊆ Γ.touchingPart (σ i ∪ T) (besideSources (A.admittedPieceSources σ i)) := by
  intro Γ
  let Y := pieceDomain (fun X : 𝒳 ↦ X.val) A.D σ (i + 1)
  have hint : (σ i ∪ T) ∩ Y ⊆ shrink 1 Y :=
    (inter_subset_inter (union_subset_union Subset.rfl hT) Subset.rfl).trans
      (inter_pieceDomain_subset_shrink h.separated i)
  constructor
  · intro hs c hc
    obtain ⟨hc', hm⟩ := SimpleGraph.mem_touchingPart.1 (hs hc)
    obtain ⟨d, hd, hd'⟩ := not_disjoint_iff.1 hm
    obtain ⟨X, e, he, hde⟩ := mem_besideSources.1 hd'
    have hcY : c ∈ Y := mem_union_left _ (subset_enlarge _ (mem_union_right _ hc))
    have hdY : d ∈ (shrink 1 Y : Set (C.pi n ℓ.ord_le).Idx) :=
      (SimpleGraph.mem_part_componentsIn.1 hd).2.2.mem_of_closed (hint (mem_inter.2 ⟨hc', hcY⟩))
        fun _ hu v hv huv ↦ hint (mem_inter.2 ⟨hv, mem_shrink.1 hu v (touch_of_adj huv)⟩)
    have heY : e ∈ Y := hde.elim (fun h' ↦ h' ▸ shrink_subset 1 Y hdY)
      (fun h' ↦ mem_shrink.1 hdY _ (touch_of_adj h'))
    have hX := nonempty_enlargeIter_inter_of_pieceDomain_succ (D := A.D) (σ := σ)
      (i := i) (k := X) h.separated ⟨e, mem_inter.2 ⟨pieceSources_subset X he, heY⟩⟩
    exact SimpleGraph.mem_touchingPart.2 ⟨hc', not_disjoint_iff.2 ⟨d, hd,
      mem_besideSources.2 ⟨X, e, by rw [admittedPieceSources, ite_eq_left hX]; exact he, hde⟩⟩⟩
  · intro hs
    refine hs.trans (SimpleGraph.touchingPart_mono ?_)
    intro d hd
    obtain ⟨X, e, he, hde⟩ := mem_besideSources.1 hd
    unfold admittedPieceSources at he
    split_ifs at he
    · exact mem_besideSources.2 ⟨X, e, he, hde⟩
    exact (notMem_empty _ he).elim

/-- **The minimum `mᵢ°` in `CubeGrid.pieceCount` counts precisely the connections to admitted
sources** (Core, `lem:term-pieces`(iii)), also when no connection is possible. -/
theorem IsPieceGeometry.joinNumber_admitted (h : A.IsPieceGeometry) :
    let Γ := wallGraph (ZMod (C.pi n ℓ.ord_le).num)
    let N := innerCubes (fun X : 𝒳 ↦ X.val)
    joinNumber Γ (besideSources (ℓ.pieceSources 𝒳)) N (σ i) =
      joinNumber Γ (besideSources (A.admittedPieceSources σ i)) N (σ i) := by
  intro Γ N
  unfold joinNumber
  refine congrArg (sInf : Set ℕ → ℕ) (Set.ext fun m ↦ ?_)
  constructor
  · rintro ⟨T, hT, hσ, rfl⟩
    exact ⟨T, hT, (h.subset_touchingPart_admitted σ i hT).1 hσ, rfl⟩
  · rintro ⟨T, hT, hσ, rfl⟩
    exact ⟨T, hT, (h.subset_touchingPart_admitted σ i hT).2 hσ, rfl⟩

end Label.TermPieceChain

/-- The rotation `κg` supplied with the argument of a piece (Core, `def:term-pieces`(iii)).
The transformation `t` of the third configuration acts on the left. -/
structure TermPieceReading (N : ℕ) (C : CubeSystem) extends TermPieceRead N C where
  inputRotation : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ := 1

/-- **The readings of the third configurations of a chain** (Core, `def:term-pieces`(iii)). The transformation `t` with `c₁ = R^{t⁻¹}` is formed from the frames, so that the reading depends on the
domains and on the parameters. The points `member x`, for `x` near zero, are the real pairs from which the pair of the chain is continued: two readings of one configuration have the same value, if the
configurations agree at these points as well. -/
structure Label.TermPieceChain.PieceReading (A : TermPieceChain ℓ G P 𝒳) where
  member : ℝ → A.TermPiecePoint
  read : ℓ.ChainDomains → (Fin 3 → (C.pi n ℓ.ord_le).Idx → ℂ) → TermPieceReading N C

/-- Read the boundary families at rotation `w` when `termValue` supplies the identity
(Core, `def:term-pieces`(iii)). The other families and the supports are unchanged. -/
def TermAction.withPieceRotation {Q : Type*} (T : TermAction N C Q)
    (w : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ) : TermAction N C Q :=
  { T with B := fun j hj ↦
    { T.B j hj with
      domain := fun X F p ↦ {q | (q.1, w * q.2.1, q.2.2) ∈ (T.B j hj).domain X F p}
      toFun := fun X q F p g h ↦ T.B j hj X q F p (w * g) h } }

omit [NeZero N] in
/-- At the identity the reading is that of the original action. -/
theorem TermAction.withPieceRotation_one {Q : Type*} (T : TermAction N C Q) :
    T.withPieceRotation 1 = T := by
  simp only [withPieceRotation, one_mul]
  rfl

/-- The sites of the set `D_*` of a term (Core, `def:term-pieces`), on which the term is read. -/
def Label.TermPieceChain.readSites (A : TermPieceChain ℓ G P 𝒳) : Finset (Site C.size) :=
  (C.pi n ℓ.ord_le).unionSites (pieceBase (fun X : 𝒳 ↦ X.val) A.D)

namespace StepFrame

variable (Φ : StepFrame C G) (t : CoreTerm C G n) {P : ROperationParams}
  {𝒳 : Finset (Finset (C.pi n t.label.ord_le).Idx)}
  {A : TermPieceChain t.label G P 𝒳} (u : A.TermPiecePoint) (b : A.PieceReading)
  (L : DensityCouplings N C) (F : ScaleForms N C.size) (p : t.Pending) (τ : t.label.TermIdx)


/-- The one function expanded three times (Core, `def:term-pieces`). The current of the
representative is formed by `TermAction.termValue`. -/
def termPieceFunction (D : t.label.ChainDomains) (s : Fin 3 → (C.pi n t.label.ord_le).Idx → ℂ) : ℂ :=
  let U := u.pieceThird D s
  let q := b.read D s
  (t.action.withPieceRotation (q.gauge U * q.inputRotation)).termValue L (C.spacing 0)
    Φ.c.hG (q.pieceRep U) F p (q.boundary U) τ

/-- **Two readings have the same values** where the third configurations agree, at the pair and at the real pairs from which it is continued (Core, `def:term-pieces`(iii): the value agrees on the real
family and hence by continuation). At the real pairs the parameters are the real ones of the line through `s` (`pieceParameterLine`), at which the third configuration has its values in `G`. -/
def PieceValuesAgree (v : A.TermPiecePoint) (b' : A.PieceReading) (𝒟 : Set t.label.ChainDomains) (r : ℝ) : Prop :=
  ∀ D ∈ 𝒟, ∀ D' ∈ 𝒟,
    ∀ s ∈ ball (0 : Fin 3 → (C.pi n t.label.ord_le).Idx → ℂ) r,
    ∀ s' ∈ ball (0 : Fin 3 → (C.pi n t.label.ord_le).Idx → ℂ) r,
      u.pieceThird D s = v.pieceThird D' s' →
      (∀ᶠ x in 𝓝 (0 : ℝ), (b.member x).pieceThird D (pieceParameterLine s x) = (b'.member x).pieceThird D' (pieceParameterLine s' x)) →
      Φ.termPieceFunction t u b L F p τ D s = Φ.termPieceFunction t v b' L F p τ D' s'

/-- The piece on its own four domains (Core, `def:term-pieces`(iii)). -/
def termPiece (σ₁ σ₂ σ₃ : Finset (C.pi n t.label.ord_le).Idx) : ℂ :=
  stagesCoeff (innerCubes (fun X : 𝒳 ↦ X.val)) ![σ₁, σ₂, σ₃]
    (Φ.termPieceFunction t u b L F p τ (A.pieceStages (pieceTriple σ₁ σ₂ σ₃) 3))

/-- The pair of the third configuration is read on the discs (Core, `prop:chain-membership`(iii)).
The terms are read on `D_*`, not on all of `Y₁`: the membership of the pair is known at a
distance from the boundary of `Y₁` only (Core, `prop:membership-chain`). The analytic input is the holomorphy of the old term on these families. -/
structure ReadsTermPiece (hn : n ≤ Φ.D₀.toSeqDom.k) (𝒟 : Set t.label.ChainDomains) (r : ℝ) : Prop where
  chain : ∀ᶠ x in 𝓝 (0 : ℝ), (b.member x).IsPieceChain 𝒟 r
  compatible : ∀ᶠ x in 𝓝 (0 : ℝ), ∀ D ∈ 𝒟, (b.member x).PieceCompatible D r
  values : Φ.PieceValuesAgree t u b L F p τ u b 𝒟 r
  reads : ∀ D ∈ 𝒟, ∀ s ∈ ball (0 : Fin 3 → (C.pi n t.label.ord_le).Idx → ℂ) r,
    Φ.ReadsOldTerms t hn A.readSites ((b.read D s).pieceRep (u.pieceThird D s))
  analytic : ∀ D ∈ 𝒟,
    (∀ s ∈ ball (0 : Fin 3 → (C.pi n t.label.ord_le).Idx → ℂ) r,
      Φ.ReadsOldTerms t hn A.readSites ((b.read D s).pieceRep (u.pieceThird D s))) →
    AnalyticOnNhd ℂ (Φ.termPieceFunction t u b L F p τ D) (ball 0 r)

variable {Φ t u b L F p τ}

private theorem pieceVec_mem_ball {α : Type*} [Fintype α] {r : ℝ} {x y z : α → ℂ}
    (hx : x ∈ ball (0 : α → ℂ) r) (hy : y ∈ ball (0 : α → ℂ) r)
    (hz : z ∈ ball (0 : α → ℂ) r) : ![x, y, z] ∈ ball (0 : Fin 3 → α → ℂ) r := by
  rw [mem_ball_zero_iff, pi_norm_lt_iff ((norm_nonneg _).trans_lt (mem_ball_zero_iff.1 hx))]
  intro j
  fin_cases j
  exacts [mem_ball_zero_iff.1 hx, mem_ball_zero_iff.1 hy, mem_ball_zero_iff.1 hz]

private theorem pieceVec_eta {α : Type*} (s : Fin 3 → α) : ![s 0, s 1, s 2] = s := by
  funext i
  fin_cases i <;> rfl

/-- The hypotheses for fewer stages. -/
theorem ReadsTermPiece.mono {hn : n ≤ Φ.D₀.toSeqDom.k} {𝒟 𝒟' : Set t.label.ChainDomains} {r : ℝ} (H : Φ.ReadsTermPiece t u b L F p τ hn 𝒟 r) (h : 𝒟' ⊆ 𝒟) : Φ.ReadsTermPiece t u b L F p τ hn 𝒟' r where
  chain := H.chain.mono fun _ hx ↦ hx.mono h
  compatible := H.compatible.mono fun _ hx D hD ↦ hx D (h hD)
  values D hD D' hD' := H.values D (h hD) D' (h hD')
  reads D hD := H.reads D (h hD)
  analytic D hD := H.analytic D (h hD)

/-- Holomorphy at a stage of the expansion (Core, `lem:term-pieces`(iii)). -/
theorem ReadsTermPiece.analyticOnNhd_pieceStages {hn : n ≤ Φ.D₀.toSeqDom.k} {𝒟 : Set t.label.ChainDomains} {r : ℝ}
    (hT : Φ.ReadsTermPiece t u b L F p τ hn 𝒟 r) (σ : ℕ → Finset (C.pi n t.label.ord_le).Idx)
    (k : ℕ) (hk : A.pieceStages σ k ∈ 𝒟) : AnalyticOnNhd ℂ (Φ.termPieceFunction t u b L F p τ (A.pieceStages σ k))
      (ball 0 r) :=
  hT.analytic _ hk (hT.reads _ hk)

variable [ConnectedSpace G.carrier]


/-- **The sum of the pieces at the new background** (Core, `lem:term-pieces`(i)), in an
arbitrary frame of the evaluation pair. -/
theorem sum_termPiece_at_rep {hn : n ≤ Φ.D₀.toSeqDom.k} {r : ℝ} (hr : 1 < r)
    (H : u.IsPieceChain A.pieceStageSet r) (hT : Φ.ReadsTermPiece t u b L F p τ hn A.pieceStageSet r)
    {U₃ U₂ U₀ : GField G C.size} (hU : u.AtMembers U₃ U₂ U₀)
    (hm : ∀ᶠ x in 𝓝 (0 : ℝ), ∃ V₃ V₂ V₀ : GField G C.size, (b.member x).AtMembers V₃ V₂ V₀) :
    let S := (innerCubes (fun X : 𝒳 ↦ X.val))ᶜ.powerset
    let q := b.read (A.pieceStages (fun _ ↦ ∅) 0) 1
    ∑ σ₁ ∈ S, ∑ σ₂ ∈ S, ∑ σ₃ ∈ S, Φ.termPiece t u b L F p τ σ₁ σ₂ σ₃ =
      (t.action.withPieceRotation (q.gauge U₀.toConfig * q.inputRotation)).termValue L
        (C.spacing 0) Φ.c.hG (q.pieceRep U₀.toConfig) F p (q.boundary U₀.toConfig) τ := by
  let V := Φ.termPieceFunction t u b L F p τ
  let Y := fun (a c d : Finset (C.pi n t.label.ord_le).Idx) ↦ A.pieceStages (pieceTriple a c d)
  have one : (1 : (C.pi n t.label.ord_le).Idx → ℂ) ∈ ball 0 r := one_mem_ball hr
  have hol := fun σ k ↦ hT.analyticOnNhd_pieceStages σ k ⟨σ, k, rfl⟩
  have sum := sum_stagesCoeff_three (N := innerCubes (fun X : 𝒳 ↦ X.val))
    (f₁ := fun x ↦ V (Y ∅ ∅ ∅ 0) ![x, 1, 1])
    (f₂ := fun a x y ↦ V (Y a ∅ ∅ 1) ![x, y, 1])
    (f₃ := fun a c x y z ↦ V (Y a c ∅ 2) ![x, y, z]) hr ?_ ?_ ?_ ?_ ?_
  · simp only [pieceVec_eta] at sum
    refine Eq.trans (b := ∑ a ∈ (innerCubes (fun X : 𝒳 ↦ X.val))ᶜ.powerset,
      ∑ c ∈ (innerCubes (fun X : 𝒳 ↦ X.val))ᶜ.powerset,
      ∑ d ∈ (innerCubes (fun X : 𝒳 ↦ X.val))ᶜ.powerset,
        stagesCoeff (innerCubes (fun X : 𝒳 ↦ X.val)) ![a, c, d] (V (Y a c ∅ 2))) ?_ (sum.trans ?_)
    · refine sum_congr rfl fun a _ ↦ sum_congr rfl fun c _ ↦ sum_congr rfl fun d _ ↦ ?_
      refine stagesCoeff_congr hr (hol (pieceTriple a c d) 3)
        (hol (pieceTriple a c ∅) 2) fun s hs ↦ ?_
      have he := H.pieceStage_three (admissibleParams_subset_ball (one_pos.trans hr) hs)
        (pieceTriple a c d) (hs 2).2
      have e : Y a c d 2 = Y a c ∅ 2 := by
        simp [Y, pieceStages, pieceDomain_succ, pieceTriple]
      have hb := admissibleParams_subset_ball (one_pos.trans hr) hs
      change Φ.termPieceFunction t u b L F p τ (A.pieceStages (pieceTriple a c d) 3) s = Φ.termPieceFunction t u b L F p τ (A.pieceStages (pieceTriple a c ∅) 2) s
      rw [show A.pieceStages (pieceTriple a c ∅) 2 = A.pieceStages (pieceTriple a c d) 2 from e.symm]
      exact hT.values _ ⟨_, _, rfl⟩ _ ⟨_, _, rfl⟩ s hb s hb he
        ((hT.chain.and (eventually_pieceParameterLine_mem_ball hb)).mono fun x Hx ↦
          Hx.1.pieceStage_three Hx.2 (pieceTriple a c d) fun i hi ↦ pieceParameterLine_zero ((hs 2).2 i hi) _)
    · have e : ![(1 : (C.pi n t.label.ord_le).Idx → ℂ), 1, 1] = 1 := pieceVec_eta 1
      rw [e]
      have e₀ : Y ∅ ∅ ∅ 0 = A.pieceStages (fun _ ↦ ∅) 0 := by simp [Y, pieceStages]
      rw [e₀]
      unfold V termPieceFunction
      simp only [hU.third]
  · intro x hx
    refine AnalyticAt.comp (g := V (Y ∅ ∅ ∅ 0)) (f := fun x ↦ ![x, 1, 1])
      (hol (pieceTriple ∅ ∅ ∅) 0 _ (pieceVec_mem_ball hx one one)) (analyticAt_pi_iff.2 ?_)
    intro j
    fin_cases j
    exacts [analyticAt_id, analyticAt_const, analyticAt_const]
  · intro a _ x hx
    have hx' := (pi_norm_lt_iff (one_pos.trans hr)).1 (mem_ball_zero_iff.1 hx)
    refine AnalyticAt.comp (g := V (Y a ∅ ∅ 1))
      (f := fun x : Fin 2 → (C.pi n t.label.ord_le).Idx → ℂ ↦ ![x 0, x 1, 1])
      (hol (pieceTriple a ∅ ∅) 1 _ (pieceVec_mem_ball (mem_ball_zero_iff.2 (hx' 0))
        (mem_ball_zero_iff.2 (hx' 1)) one)) (analyticAt_pi_iff.2 ?_)
    intro j
    fin_cases j
    exacts [analyticAt_pi_iff.1 analyticAt_id 0, analyticAt_pi_iff.1 analyticAt_id 1, analyticAt_const]
  · intro a _ c _
    simp only [pieceVec_eta]
    exact hol (pieceTriple a c ∅) 2
  · intro a _ x hx hx'
    have he := H.pieceStage_one hU (pieceTriple a ∅ ∅) hx' (pieceVec_mem_ball hx one one)
    have e : Y a ∅ ∅ 0 = Y ∅ ∅ ∅ 0 := by simp [Y, pieceStages]
    rw [← e]
    exact hT.values _ ⟨_, _, rfl⟩ _ ⟨_, _, rfl⟩ _ (pieceVec_mem_ball hx one one) _
      (pieceVec_mem_ball hx one one) he (((hT.chain.and hm).and (eventually_pieceParameterLine_mem_ball (pieceVec_mem_ball hx one one))).mono fun z ⟨⟨Hz, _, _, _, hz⟩, hb⟩ ↦ by
        have e₁ : pieceParameterLine ![x, 1, 1] z = ![pieceParameterLine ![x, 1, 1] z 0, 1, 1] := by
          rw [← pieceVec_eta (pieceParameterLine ![x, 1, 1] z), pieceParameterLine_one (s := ![x, 1, 1]) (j := 1) rfl, pieceParameterLine_one (s := ![x, 1, 1]) (j := 2) rfl]
          rfl
        rw [e₁] at hb ⊢
        exact Hz.pieceStage_one hz (pieceTriple a ∅ ∅) (fun i hi ↦ pieceParameterLine_zero (s := ![x, 1, 1]) (j := 0) (hx' i hi) _) hb)
  · intro a _ c _ x hx _ y hy hy'
    have he := H.pieceStage_two hU (pieceTriple a c ∅) hy' (pieceVec_mem_ball hx hy one)
    have e : Y a c ∅ 1 = Y a ∅ ∅ 1 := by simp [Y, pieceStages, pieceDomain_succ, pieceTriple]
    rw [← e]
    exact hT.values _ ⟨_, _, rfl⟩ _ ⟨_, _, rfl⟩ _ (pieceVec_mem_ball hx hy one) _
      (pieceVec_mem_ball hx hy one) he (((hT.chain.and hm).and (eventually_pieceParameterLine_mem_ball (pieceVec_mem_ball hx hy one))).mono fun z ⟨⟨Hz, _, _, _, hz⟩, hb⟩ ↦ by
        have e₁ : pieceParameterLine ![x, y, 1] z = ![pieceParameterLine ![x, y, 1] z 0, pieceParameterLine ![x, y, 1] z 1, 1] := by
          rw [← pieceVec_eta (pieceParameterLine ![x, y, 1] z), pieceParameterLine_one (s := ![x, y, 1]) (j := 2) rfl]
          rfl
        rw [e₁] at hb ⊢
        exact Hz.pieceStage_two hz (pieceTriple a c ∅) (fun i hi ↦ pieceParameterLine_zero (s := ![x, y, 1]) (j := 1) (hy' i hi) _) hb)

/-- **The sum of the pieces at the new background** (Core, `lem:term-pieces`(i)), in the
normalisation of `TermAction.outsideValue`. -/
theorem sum_termPiece {hn : n ≤ Φ.D₀.toSeqDom.k} {r : ℝ} (hr : 1 < r)
    (H : u.IsPieceChain A.pieceStageSet r) (hT : Φ.ReadsTermPiece t u b L F p τ hn A.pieceStageSet r)
    {U₃ U₂ U₀ : GField G C.size} (hU : u.AtMembers U₃ U₂ U₀)
    (hm : ∀ᶠ x in 𝓝 (0 : ℝ), ∃ V₃ V₂ V₀ : GField G C.size, (b.member x).AtMembers V₃ V₂ V₀)
    (hg : (b.read (A.pieceStages (fun _ ↦ ∅) 0) 1).gauge U₀.toConfig = 1)
    (hi : (b.read (A.pieceStages (fun _ ↦ ∅) 0) 1).inputRotation = 1)
    {h : ScaleForms N C.size} (hb : (b.read (A.pieceStages (fun _ ↦ ∅) 0) 1).boundary U₀.toConfig = h) :
    let S := (innerCubes (fun X : 𝒳 ↦ X.val))ᶜ.powerset
    ∑ σ₁ ∈ S, ∑ σ₂ ∈ S, ∑ σ₃ ∈ S, Φ.termPiece t u b L F p τ σ₁ σ₂ σ₃ =
      t.action.termValue L (C.spacing 0) Φ.c.hG U₀.toConfig F p h τ := by
  have hsum := sum_termPiece_at_rep hr H hT hU hm
  simpa only [TermPieceRead.pieceRep, hg, hi, mul_one, TermAction.withPieceRotation_one,
    Config.gauge_one, hb] using hsum


/-- **The old terms outside the bodies** in `TermAction.outsideValue` (Core,
`prop:r-local-terms`(i)). Only the indices which count in no body need a chain. -/
theorem sum_termPiece_outside {hn : n ≤ Φ.D₀.toSeqDom.k} {r : ℝ} (hr : 1 < r)
    (A : t.label.TermIdx → TermPieceChain t.label G P 𝒳)
    (u : ∀ τ, (A τ).TermPiecePoint) (b : ∀ τ, (A τ).PieceReading)
    {U₃ U₂ U₀ : GField G C.size} {h : ScaleForms N C.size}
    (H : ∀ τ ∈ t.action.termIdx t.label, (∀ X ∈ 𝒳, ¬t.action.termSet τ ⊆ t.label.bodyDomain X 0) →
      (u τ).IsPieceChain (A τ).pieceStageSet r ∧ Φ.ReadsTermPiece t (u τ) (b τ) L F p τ hn (A τ).pieceStageSet r ∧
      (u τ).AtMembers U₃ U₂ U₀ ∧
      (∀ᶠ x in 𝓝 (0 : ℝ), ∃ V₃ V₂ V₀ : GField G C.size, ((b τ).member x).AtMembers V₃ V₂ V₀) ∧
      ((b τ).read ((A τ).pieceStages (fun _ ↦ ∅) 0) 1).gauge U₀.toConfig = 1 ∧
      ((b τ).read ((A τ).pieceStages (fun _ ↦ ∅) 0) 1).inputRotation = 1 ∧
      ((b τ).read ((A τ).pieceStages (fun _ ↦ ∅) 0) 1).boundary U₀.toConfig = h) :
    let S := (innerCubes (fun X : 𝒳 ↦ X.val))ᶜ.powerset
    (∑ τ ∈ t.action.termIdx t.label with ∀ X ∈ 𝒳, ¬t.action.termSet τ ⊆ t.label.bodyDomain X 0,
      t.action.termValue L (C.spacing 0) Φ.c.hG U₀.toConfig F p h τ) =
    ∑ τ ∈ t.action.termIdx t.label with ∀ X ∈ 𝒳, ¬t.action.termSet τ ⊆ t.label.bodyDomain X 0,
      ∑ a ∈ S, ∑ c ∈ S, ∑ d ∈ S, Φ.termPiece t (u τ) (b τ) L F p τ a c d := by
  refine sum_congr rfl fun τ hτ ↦ ?_
  obtain ⟨h₁, h₂, h₃, hm, hg, hi, hb⟩ := H τ (mem_filter.1 hτ).1 (mem_filter.1 hτ).2
  exact (sum_termPiece hr h₁ h₂ h₃ hm hg hi hb).symm

section Locality

variable {hn : n ≤ Φ.D₀.toSeqDom.k} {r : ℝ}
  {a c d : Finset (C.pi n t.label.ord_le).Idx}

/-- **A piece reads the pair on `Y` and the fields of the components in `Y_ι` only**
(Core, `lem:term-pieces`(ii)), if the two readings have the same values where the third configurations agree. -/
theorem termPiece_congr {v : A.TermPiecePoint} {b' : A.PieceReading} (hr : 1 < r) (H : u.IsPieceChain {A.pieceStages (pieceTriple a c d) 3} r)
    (H' : v.IsPieceChain {A.pieceStages (pieceTriple a c d) 3} r) (hT : Φ.ReadsTermPiece t u b L F p τ hn {A.pieceStages (pieceTriple a c d) 3} r)
    (hT' : Φ.ReadsTermPiece t v b' L F p τ hn {A.pieceStages (pieceTriple a c d) 3} r) (hv : Φ.PieceValuesAgree t u b L F p τ v b' {A.pieceStages (pieceTriple a c d) 3} r)
    (h : u.AgreeOnPiece v (pieceTriple a c d))
    (ht : ∀ s ∈ admissibleParams (innerCubes (fun X : 𝒳 ↦ X.val)) ![a, c, d] r,
      u.PieceFrameChange v (A.pieceStages (pieceTriple a c d) 3) s)
    (hm : ∀ᶠ x in 𝓝 (0 : ℝ), (b.member x).AgreeOnPiece (b'.member x) (pieceTriple a c d) ∧
      ∀ s ∈ admissibleParams (innerCubes (fun X : 𝒳 ↦ X.val)) ![a, c, d] r,
        (b.member x).PieceFrameChange (b'.member x) (A.pieceStages (pieceTriple a c d) 3) s) :
    Φ.termPiece t u b L F p τ a c d = Φ.termPiece t v b' L F p τ a c d := by
  refine stagesCoeff_congr hr (hT.analyticOnNhd_pieceStages (pieceTriple a c d) 3 (Set.mem_singleton _))
    (hT'.analyticOnNhd_pieceStages (pieceTriple a c d) 3 (Set.mem_singleton _)) fun s hs ↦ ?_
  have hb := admissibleParams_subset_ball (one_pos.trans hr) hs
  exact hv _ (Set.mem_singleton _) _ (Set.mem_singleton _) s hb s hb (h.pieceThird_congr H H' hb (ht s hs))
    (((hm.and (hT.chain.and hT'.chain)).and (eventually_pieceParameterLine_mem (one_pos.trans hr) hs)).mono fun x hx ↦
      hx.1.1.1.pieceThird_congr hx.1.2.1 hx.1.2.2 (admissibleParams_subset_ball (one_pos.trans hr) hx.2) (hx.1.1.2 _ hx.2))

/-- The two ways to restrict the active parameters, before taking a coefficient. -/
theorem dependsOnReached_termPieceFunction (hr : 0 < r) (H : u.IsPieceChain {A.pieceStages (pieceTriple a c d) 3} r)
    (hT : Φ.ReadsTermPiece t u b L F p τ hn {A.pieceStages (pieceTriple a c d) 3} r)
    (hc : u.PieceCompatible (A.pieceStages (pieceTriple a c d) 3) r)
    (j : Fin 3) {ρ : Finset (C.pi n t.label.ord_le).Idx → Finset (C.pi n t.label.ord_le).Idx}
    (hρ : ∀ S, IsPieceMask S (univ.biUnion (t.label.pieceSources 𝒳))
      (A.pieceTarget (pieceTriple a c d) j) (ρ S))
    (s : Fin 3 → (C.pi n t.label.ord_le).Idx → ℂ)
    (hs : s ∈ admissibleParams (innerCubes (fun X : 𝒳 ↦ X.val)) ![a, c, d] r) :
    DependsOnReached ρ (![a, c, d] j ∪ innerCubes (fun X : 𝒳 ↦ X.val)) r fun q ↦
      Φ.termPieceFunction t u b L F p τ (A.pieceStages (pieceTriple a c d) 3) (update s j q) :=
  fun M hM q hq hq₀ ↦ by
    have hb := admissibleParams_subset_ball hr hs
    have hball : q ∈ ball (0 : (C.pi n t.label.ord_le).Idx → ℂ) r := mem_ball_zero_iff.2 ((pi_norm_lt_iff hr).2 hq)
    have hup : ∀ w ∈ ball (0 : (C.pi n t.label.ord_le).Idx → ℂ) r, update s j w ∈ ball (0 : Fin 3 → (C.pi n t.label.ord_le).Idx → ℂ) r := by
      intro w hw
      rw [mem_ball_zero_iff, pi_norm_lt_iff hr] at hb ⊢
      intro i
      by_cases hi : i = j
      · subst i
        rw [update_self]
        exact mem_ball_zero_iff.1 hw
      rw [update_of_ne hi]
      exact hb i
    exact hT.values _ (Set.mem_singleton _) _ (Set.mem_singleton _) _ (hup _ hball) _ (hup _ (piecewise_mem_ball hball (mem_ball_self hr)))
      (H.dependsOnReached_pieceThird hc hb id j hρ M hM q hq hq₀)
      (((hT.chain.and hT.compatible).and ((eventually_pieceParameterLine_mem_ball hb).and (eventually_pieceParameterLine_mem_ball (hup _ hball)))).mono fun x hx ↦ by
        have hq' := mem_ball_zero_iff.1 hx.2.2
        rw [pieceParameterLine_update, pi_norm_lt_iff hr] at hq'
        have hj := hq' j
        rw [update_self, pi_norm_lt_iff hr] at hj
        rw [pieceParameterLine_update, pieceParameterLine_update, pieceParameterLine_piecewise]
        exact hx.1.1.dependsOnReached_pieceThird (hx.1.2 _ (Set.mem_singleton _)) hx.2.1 id j hρ M hM _ hj fun i hi ↦ pieceParameterLine_zero (s := fun _ ↦ q) (hq₀ i hi) _)

/-- **Vanishing of the disconnected pieces** (Core, `lem:term-pieces`(ii)). A nonzero
coefficient requires, in each expansion, inner cubes joining every outer group to a source
and connecting the resulting component to the preceding domain. -/
theorem termPiece_connections_of_ne_zero (hr : 1 < r) (H : u.IsPieceChain {A.pieceStages (pieceTriple a c d) 3} r)
    (hT : Φ.ReadsTermPiece t u b L F p τ hn {A.pieceStages (pieceTriple a c d) 3} r)
    (hc : u.PieceCompatible (A.pieceStages (pieceTriple a c d) 3) r)
    (h : Φ.termPiece t u b L F p τ a c d ≠ 0) (j : Fin 3) :
    let Γ := wallGraph (ZMod (C.pi n t.label.ord_le).num)
    let J := t.label.pieceSources 𝒳
    let σ := ![a, c, d] j
    ∃ T ⊆ innerCubes (fun X : 𝒳 ↦ X.val),
      σ ⊆ Γ.touchingPart (σ ∪ T) (besideSources J) ∩
        Γ.touchingPart (σ ∪ T ∪ univ.biUnion J) (A.pieceTarget (pieceTriple a c d) j) := by
  intro Γ J σ
  have h₀ := one_pos.trans hr
  exact exists_subset_of_stagesCoeff_ne_zero hr (hT.analyticOnNhd_pieceStages (pieceTriple a c d) 3 (Set.mem_singleton _))
    j (fun s hs ↦ DependsOnReached.inter
      (dependsOnReached_termPieceFunction h₀ H hT hc j (fun _ ↦ isPieceMask_sources J) s hs)
      (dependsOnReached_termPieceFunction h₀ H hT hc j (fun _ ↦ isPieceMask_domain) s hs) h₀) h

/-- A piece is zero when a stage cannot be joined to the admitted sources and the
preceding domain (Core, `lem:term-pieces`(ii), (iii)). -/
theorem termPiece_eq_zero (hr : 1 < r) (H : u.IsPieceChain {A.pieceStages (pieceTriple a c d) 3} r)
    (hT : Φ.ReadsTermPiece t u b L F p τ hn {A.pieceStages (pieceTriple a c d) 3} r)
    (hc : u.PieceCompatible (A.pieceStages (pieceTriple a c d) 3) r) (j : Fin 3)
    (h : let Γ := wallGraph (ZMod (C.pi n t.label.ord_le).num)
         let σ := pieceTriple a c d
         ∀ T ⊆ innerCubes (fun X : 𝒳 ↦ X.val),
           ¬σ j ⊆ Γ.touchingPart (σ j ∪ T) (besideSources (A.admittedPieceSources σ j)) ∩
             Γ.touchingPart (σ j ∪ T ∪ univ.biUnion (t.label.pieceSources 𝒳)) (A.pieceTarget σ j)) :
    Φ.termPiece t u b L F p τ a c d = 0 := by
  by_contra hne
  obtain ⟨T, hT', hσ⟩ := termPiece_connections_of_ne_zero hr H hT hc hne j
  have e : ![a, c, d] j = pieceTriple a c d j := by fin_cases j <;> rfl
  rw [e] at hσ
  exact h T hT' (subset_inter ((H.geometry.subset_touchingPart_admitted _ _ hT').1
    (hσ.trans inter_subset_left)) (hσ.trans inter_subset_right))

/-- Minimal inner sets for the linking construction of `lem:piece-domain`. -/
theorem exists_isMinimalJoin_of_termPiece (hr : 1 < r) (H : u.IsPieceChain {A.pieceStages (pieceTriple a c d) 3} r)
    (hT : Φ.ReadsTermPiece t u b L F p τ hn {A.pieceStages (pieceTriple a c d) 3} r)
    (hc : u.PieceCompatible (A.pieceStages (pieceTriple a c d) 3) r)
    (h : Φ.termPiece t u b L F p τ a c d ≠ 0) :
    ∃ T : ℕ → Finset (C.pi n t.label.ord_le).Idx, ∀ i < 3,
      IsMinimalJoin (fun X : 𝒳 ↦ X.val) (t.label.pieceSources 𝒳) (pieceTriple a c d i) (T i) := by
  have hmin : ∀ j : Fin 3, ∃ T,
      IsMinimalJoin (fun X : 𝒳 ↦ X.val) (t.label.pieceSources 𝒳) (pieceTriple a c d j) T := by
    intro j
    obtain ⟨T, hT', hσ⟩ := termPiece_connections_of_ne_zero hr H hT hc h j
    have e : ![a, c, d] j = pieceTriple a c d j := by fin_cases j <;> rfl
    rw [e] at hσ
    obtain ⟨T', h₁, h₂, h₃⟩ := exists_card_eq_joinNumber hT' (hσ.trans inter_subset_left)
    exact ⟨T', h₁, h₂, h₃⟩
  exact ⟨fun i ↦ if hi : i < 3 then (hmin ⟨i, hi⟩).choose else ∅, fun i hi ↦ by
    simp only [dite_eq_left hi]
    exact (hmin ⟨i, hi⟩).choose_spec⟩

/-- **The bound with `q` of the piece** (Core, `lem:term-pieces`(iii)). The hypothesis on
the term is needed only on the parameters of its coefficient, at the representative with
its current. -/
theorem norm_termPiece_le {κ₁ M : ℝ} (hκ : 1 ≤ κ₁) (H : u.IsPieceChain {A.pieceStages (pieceTriple a c d) 3} (Real.exp κ₁))
    (hT : Φ.ReadsTermPiece t u b L F p τ hn {A.pieceStages (pieceTriple a c d) 3} (Real.exp κ₁))
    (hc : u.PieceCompatible (A.pieceStages (pieceTriple a c d) 3) (Real.exp κ₁))
    (hM : ∀ s ∈ admissibleParams (innerCubes (fun X : 𝒳 ↦ X.val)) ![a, c, d] (Real.exp κ₁),
      let D := A.pieceStages (pieceTriple a c d) 3
      Φ.ReadsOldTerms t hn A.readSites ((b.read D s).pieceRep (u.pieceThird D s)) →
        ‖Φ.termPieceFunction t u b L F p τ D s‖ ≤ M) :
    ‖Φ.termPiece t u b L F p τ a c d‖ ≤ M * Real.exp (-(κ₁ - 1) *
      CubeGrid.pieceCount (g := C.pi n t.label.ord_le) (fun X : 𝒳 ↦ X.val)
        (t.label.pieceSources 𝒳) (pieceTriple a c d) 3) := by
  have h₀ := Real.exp_pos κ₁
  have he : (fun j : Fin 3 ↦ pieceTriple a c d j) = ![a, c, d] := by
    funext j
    fin_cases j <;> rfl
  unfold CubeGrid.pieceCount
  rw [← Fin.sum_univ_eq_sum_range]
  simp only [show ∀ j : Fin 3, pieceTriple a c d j = ![a, c, d] j from congrFun he]
  exact norm_stagesCoeff_le_exp_joinNumber
    (A := fun _ ↦ besideSources (t.label.pieceSources 𝒳)) hκ
    (hT.analyticOnNhd_pieceStages (pieceTriple a c d) 3 (Set.mem_singleton _))
    (fun s hs ↦ hM s hs (hT.reads _ (Set.mem_singleton _) s
      (admissibleParams_subset_ball h₀ hs)))
    (fun j ↦ dependsOnReached_termPieceFunction h₀ H hT hc j
      fun _ ↦ isPieceMask_sources (t.label.pieceSources 𝒳))

omit [ConnectedSpace G.carrier] in
/-- **Holomorphy along a family** (Core, `lem:term-pieces`(iii)). The reading, including
the boundary field, may vary with the member of the family. -/
theorem analyticOnNhd_termPiece {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {U : Set E}
    (hr : 1 < r) (hU : IsOpen U) (u : E → A.TermPiecePoint) (b : E → A.PieceReading)
    (hread : ∀ x ∈ U, ∀ s ∈ ball (0 : Fin 3 → (C.pi n t.label.ord_le).Idx → ℂ) r,
      Φ.ReadsOldTerms t hn A.readSites (((b x).read (A.pieceStages (pieceTriple a c d) 3) s).pieceRep ((u x).pieceThird
        (A.pieceStages (pieceTriple a c d) 3) s)))
    (hol : (∀ x ∈ U, ∀ s ∈ ball (0 : Fin 3 → (C.pi n t.label.ord_le).Idx → ℂ) r,
      Φ.ReadsOldTerms t hn A.readSites (((b x).read (A.pieceStages (pieceTriple a c d) 3) s).pieceRep ((u x).pieceThird
        (A.pieceStages (pieceTriple a c d) 3) s))) →
      AnalyticOnNhd ℂ (fun w : E × (Fin 3 → (C.pi n t.label.ord_le).Idx → ℂ) ↦
        Φ.termPieceFunction t (u w.1) (b w.1) L F p τ (A.pieceStages (pieceTriple a c d) 3) w.2)
        (U ×ˢ ball 0 r)) :
    AnalyticOnNhd ℂ (fun x ↦ Φ.termPiece t (u x) (b x) L F p τ a c d) U :=
  analyticOnNhd_stagesCoeff (f := fun x ↦ Φ.termPieceFunction t (u x) (b x) L F p τ
    (A.pieceStages (pieceTriple a c d) 3)) hr hU (hol hread)

end Locality

end StepFrame

end CoreLean.WilsonLoop

end
