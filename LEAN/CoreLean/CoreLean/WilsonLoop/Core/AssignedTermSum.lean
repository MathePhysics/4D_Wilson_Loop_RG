module

public import CoreLean.WilsonLoop.Core.AssignedTermBody
public import CoreLean.WilsonLoop.Core.AssignedTermLocal
public import CoreLean.WilsonLoop.Core.AssignedTermBound

/-!
# Collection on domains without components

Core, `def:left-behind`(K1)–(K4), `cor:assigned-terms`. The index of a summand
keeps its original domain separate from the domain of a linking. The former decides
whether a summand counts in a body. The latter decides where its shares are read.
-/

@[expose] public section

open Finset
open scoped Classical Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Cubes Label Label.TermPieceChain

/-- One summand of `def:left-behind` outside the lumped terms. `piece` includes
ordinary, action and relic pieces, `body` is the expansion of the sum in (K4),
and `pair` is the subtraction in (K1) or (K3). -/
inductive AssignedIndex (m : ℕ) where
  | piece (P S : Finset (Fin 4 → ZMod m)) (σ : ℕ → Finset (Fin 4 → ZMod m))
  | body (N X D : Finset (Fin 4 → ZMod m)) (σ : ℕ → Finset (Fin 4 → ZMod m))
  | pair (P D : Finset (Fin 4 → ZMod m))

namespace AssignedIndex

variable {m : ℕ} [NeZero m] {κ : Type*} [Fintype κ]
  (X J : κ → Finset (Fin 4 → ZMod m)) (R : ℕ)

/-- The domain before the division into shares. -/
def original : AssignedIndex m → Finset (Fin 4 → ZMod m)
  | .piece P S σ => indexDomain X (P ∪ S) σ 3
  | .body _ _ D _ => D
  | .pair _ D => D

/-- The coefficients in the assignment. The sign of the subtraction is in `signedValue`. -/
def weight : AssignedIndex m → Finset (Fin 4 → ZMod m) → ℝ
  | .piece P S σ => assignedShare X J P S σ R
  | .body N B D σ => assignedBody N (besideSources J) B D σ R
  | .pair P _ => assignedPair P

/-- At the pair the value on input is that of the new term. -/
def signedValue : AssignedIndex m → ℂ → ℂ
  | .pair _ _ => Neg.neg
  | _ => id

/-- The translation and permutation act on all sets, including the marks. -/
def transport (h : LatticeSymm m) : AssignedIndex m → AssignedIndex m
  | .piece P S σ => .piece (P.image h.site) (S.image h.site) (fun i ↦ (σ i).image h.site)
  | .body N B D σ => .body (N.image h.site) (B.image h.site) (D.image h.site)
      (fun i ↦ (σ i).image h.site)
  | .pair P D => .pair (P.image h.site) (D.image h.site)

theorem original_transport (h : LatticeSymm m) (i : AssignedIndex m) :
    (i.transport h).original (fun k ↦ (X k).image h.site) =
      (i.original X).image h.site := by
  cases i
  · simp only [transport, original, ← image_union, indexDomain_image_site]
  · rfl
  · rfl

theorem weight_transport (h : LatticeSymm m) (i : AssignedIndex m)
    (Y : Finset (Fin 4 → ZMod m)) :
    (i.transport h).weight (fun k ↦ (X k).image h.site) (fun k ↦ (J k).image h.site)
      R (Y.image h.site) = i.weight X J R Y := by
  cases i
  · exact assignedShare_image_site h
  · rw [transport, weight, besideSources_image_site, assignedBody_image_site]
    rfl
  · exact assignedPair_image_site h

/-- The connectivity in `prop:r-local-terms`(i) and the minimising choices of
`lem:piece-domain`, for a nonzero summand. -/
def CanLink : AssignedIndex m → Prop
  | .piece P S σ =>
      PieceGeometry X J P S R ∧
      ((nearGraph m 3).induce (indexDomain X (P ∪ S) σ 3 : Set (Fin 4 → ZMod m))).Connected ∧
      ∃ T : ℕ → Finset (Fin 4 → ZMod m), ∀ i < 3, IsMinimalJoin X J (σ i) (T i)
  | .body N B D σ =>
      AssignedBodyGeometry N (besideSources J) B D σ R ∧
      ((nearGraph m 3).induce (D : Set (Fin 4 → ZMod m))).Connected ∧
      (assignedJoins N (besideSources J) σ).Nonempty
  | .pair P _ => IsConn P

variable {X J R}

theorem sum_weight {i : AssignedIndex m} (h : i.CanLink X J R) :
    ∑ Y ∈ domains m, i.weight X J R Y = 1 := by
  cases i with
  | piece => exact h.1.sum_assignedShare h.2.1 h.2.2
  | body => exact h.1.sum_assignedBody h.2.1 h.2.2
  | pair => exact sum_assignedPair (mem_domains.2 h)

theorem weight_nonneg (i : AssignedIndex m) (Y : Finset (Fin 4 → ZMod m)) :
    0 ≤ i.weight X J R Y := by
  cases i with
  | piece => exact assignedPiece_nonneg _
  | body => exact assignedMean_nonneg (fun _ _ ↦ assignedPiece_nonneg) _
  | pair => simp only [weight, assignedPair]; split <;> norm_num

theorem weight_le_one (i : AssignedIndex m) (Y : Finset (Fin 4 → ZMod m)) :
    i.weight X J R Y ≤ 1 := by
  cases i with
  | piece => exact assignedPiece_le_one
  | body => exact assignedBody_le_one
  | pair => simp only [weight, assignedPair]; split <;> norm_num

variable {ι : Type*}

/-- **The function left on `Y`** at a fixed argument (Core, `cor:assigned-terms`).
`I` indexes the functions in (K1)–(K4), including the prescribed omission at zero
parameters. The body test is made on the original domain. -/
def assignedValue (X J : κ → Finset (Fin 4 → ZMod m)) (R : ℕ)
    (bodies : κ → Finset (Fin 4 → ZMod m)) (I : Finset ι) (u : ι → AssignedIndex m)
    (v : ι → ℂ) (Y : Finset (Fin 4 → ZMod m)) : ℂ :=
  ∑ i ∈ I with ∀ k, ¬(u i).original X ⊆ bodies k,
    ((u i).weight X J R Y : ℂ) * (u i).signedValue (v i)

/-- **Covariance** (Core, `cor:assigned-terms`(iv)). The summands and components
are indexed in corresponding order on the two sides. -/
theorem assignedValue_transport (h : LatticeSymm m)
    (bodies : κ → Finset (Fin 4 → ZMod m)) (I : Finset ι) (u : ι → AssignedIndex m)
    (v : ι → ℂ) (Y : Finset (Fin 4 → ZMod m)) :
    assignedValue (fun k ↦ (X k).image h.site) (fun k ↦ (J k).image h.site) R
      (fun k ↦ (bodies k).image h.site) I (fun i ↦ (u i).transport h) v (Y.image h.site) =
      assignedValue X J R bodies I u v Y := by
  have hinj : Function.Injective h.site := h.siteEquiv.injective
  simp only [assignedValue, original_transport, image_subset_image_iff hinj, weight_transport]
  refine sum_congr rfl fun i _ ↦ ?_
  cases u i <;> rfl


section Size

open CubeGrid Real

variable {n : ℕ} [NeZero n] {g : CubeGrid n} {Y B : Finset g.Idx}
  {U V : κ → Finset g.Idx} {σ : ℕ → Finset g.Idx} {q : ℕ} {i : AssignedIndex g.num}

/-- How a summand is counted at a fixed `Y`. A body may use any mark in `Y` for
the estimate, since its linear size as a singleton is zero. A subtraction has
neither outer cubes nor inner joins. -/
def CountsAt (g : CubeGrid n) (U V : κ → Finset g.Idx) (Y B : Finset g.Idx)
    (σ : ℕ → Finset g.Idx) (q : ℕ) : AssignedIndex g.num → Prop
  | .piece P _ τ => P = B ∧ τ = σ ∧ q = pieceCount (g := g) U V σ 3 ∧
      ∀ j < 3, Disjoint (σ j) (innerCubes U)
  | .body N X _ τ => (∃ x ∈ X ∩ Y, B = {x}) ∧ τ = σ ∧
      q = assignedBodyCount N (besideSources V) σ
  | .pair P _ => P = B ∧ σ = (fun _ ↦ ∅) ∧ q = 0

/-- The same size and containment estimates apply to all three kinds of shares. -/
theorem assigned_size (hR : 180 ≤ R) (hl : i.CanLink U V R)
    (hc : i.CountsAt g U V Y B σ q) (hy : i.weight U V R Y ≠ 0) :
    IsConn B ∧ B ⊆ Y ∧ (∀ j < 3, σ j ⊆ Y) ∧
      g.linSize Y ≤ g.linSize B + 420 * q ∧ #(σ 0) + #(σ 1) + #(σ 2) ≤ q ∧
      (∀ j < 3, (σ j).Nonempty → R - 1 ≤ q) := by
  cases i with
  | piece P S τ =>
    obtain ⟨rfl, rfl, rfl, hd⟩ := hc
    obtain ⟨T, ht, Λ, hΛ, rfl⟩ := exists_of_assignedShare_ne_zero hy
    obtain ⟨hb, hs⟩ := subset_of_assignedPiece_ne_zero hy
    refine ⟨hl.1.isConn_term, hb, hs, linSize_linkedUnion_le hl.1 hd ht hl.2.1 hΛ,
      ?_, fun j hj h ↦ ?_⟩
    · simp only [pieceCount, sum_range_succ, sum_range_zero]
      omega
    · exact (Nat.sub_le _ _).trans (lt_pieceCount (g := g) hl.1 hd ht hj h).le
  | body N X D τ =>
    obtain ⟨⟨x, hx, rfl⟩, rfl, rfl⟩ := hc
    obtain ⟨hconn, _, hcard, hs, hq⟩ := hl.1.card_of_assignedBody hl.2.1 hR hy
    refine ⟨isConn_singleton _, singleton_subset_iff.2 (mem_inter.1 hx).2, hs, ?_, ?_, hq⟩
    · have he : (#Y : ℝ) ≤ 1 + 420 * (assignedBodyCount N (besideSources V) τ : ℝ) := by
        exact_mod_cast hcard
      exact (linSize_le_card_sub_one hconn).trans (by
        linarith only [he, linSize_nonneg (g := g) {x}])
    · simp only [assignedBodyCount, sum_range_succ, sum_range_zero]
      omega
  | pair P D =>
    obtain ⟨rfl, rfl, rfl⟩ := hc
    have he : P = Y := by simpa [weight, assignedPair] using hy
    subst Y
    exact ⟨hl, subset_rfl, fun _ _ ↦ empty_subset _, by simp, by simp, by simp⟩

/-- The bound after division and reservation, for use with `norm_sum_assigned_le`.
The size lower bound on the empty triple is used only in that case. -/
theorem norm_assigned_mul_le {v : ℂ} {a k kT k₁ d M : ℝ} (hR : 180 ≤ R)
    (hl : i.CanLink U V R) (hc : i.CountsAt g U V Y B σ q)
    (hM : 0 ≤ M) (hk : 0 ≤ k + 3) (hT : k + kappaC + 4 ≤ kT)
    (ha : 0 ≤ a) (h₁ : 420 * (k + 3) + 2 * a ≤ k₁ - 1)
    (hd : (∀ j < 3, σ j = ∅) → d ≤ g.linSize B)
    (hv : ‖v‖ ≤ M * exp (-kT * g.linSize B) * exp (-(k₁ - 1) * q))
    (hy : i.weight U V R Y ≠ 0) :
    (∀ j < 3, σ j ⊆ Y) ∧
      ‖(i.weight U V R Y : ℂ) * i.signedValue v‖ ≤
        M * (exp (-d) + exp (-a * (R - 1 : ℕ))) * exp (-(kappaC * g.linSize B)) *
        exp (-(k + 3) * g.linSize Y) *
        (exp (-a) ^ #(σ 0) * exp (-a) ^ #(σ 1) * exp (-a) ^ #(σ 2)) := by
  obtain ⟨_, _, hs, hsize, hq, hgap⟩ := assigned_size hR hl hc hy
  have ht : ‖i.signedValue v‖ = ‖v‖ := by cases i <;> simp [signedValue]
  refine ⟨hs, ?_⟩
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (weight_nonneg _ _), ht]
  refine (mul_le_of_le_one_left (norm_nonneg v) (weight_le_one _ _)).trans
    ((assigned_decay hM hk hT ha h₁ hsize hq hv).trans ?_)
  have hres : g.assignedReserve B a q ≤ exp (-d) + exp (-a * (R - 1 : ℕ)) := by
    unfold assignedReserve
    by_cases he : ∀ j < 3, σ j = ∅
    · exact le_add_of_le_of_nonneg (exp_le_exp.2
        ((sub_le_self _ (mul_nonneg ha (Nat.cast_nonneg _))).trans (neg_le_neg (hd he))))
        (exp_pos _).le
    push Not at he
    obtain ⟨j, hj, hn⟩ := he
    have hh : ((R - 1 : ℕ) : ℝ) ≤ q := by exact_mod_cast hgap j hj hn
    refine le_add_of_nonneg_of_le (exp_pos _).le (exp_le_exp.2 ?_)
    linarith only [linSize_nonneg B, mul_le_mul_of_nonneg_left hh ha]
  gcongr

end Size

end AssignedIndex

namespace StepFrame

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]
  {C : CubeSystem} {n : ℕ} {t : FormedTerm C G n} {ρ : t.1.label.RChoice}

section Geometry

omit [NeZero N]

/-- Components and their bodies as sets of cubes of the parameter grid. -/
def assignedBodies (ρ : t.1.label.RChoice) (X : ρ.treated) :
    Finset (C.pi n t.1.label.ord_le).Idx :=
  (C.pi n t.1.label.ord_le).inner (t.1.label.bodyDomain X.val 0)

/-- The tests in `def:left-behind` for summands with no outer parameters. -/
def AssignedAt (ρ : t.1.label.RChoice) : AssignedIndex (C.pi n t.1.label.ord_le).num → Prop
  | .piece B S σ => (∀ i < 3, σ i = ∅) → ∃ X : ρ.treated,
      (X.val ∩ pieceDomain (fun X : ρ.treated ↦ X.val) (B ∪ S) σ 3).Nonempty
  | .body _ X _ _ => X ∈ ρ.treated
  | .pair B _ => (nearTreated ρ B).Nonempty


/-- The geometry needed for the subtraction in (K1) follows by tracing the empty
triple back to the term. -/
theorem assignedAt_pair_of_empty {B S D : Finset (C.pi n t.1.label.ord_le).Idx}
    (hR : 22 ≤ C.R n)
    (hg : PieceGeometry (fun X : ρ.treated ↦ X.val) (t.1.label.pieceSources ρ.treated)
      B S (C.R n))
    (hm : ∃ X : ρ.treated, (X.val ∩ pieceDomain (fun X : ρ.treated ↦ X.val)
      (B ∪ S) (fun _ ↦ ∅) 3).Nonempty) :
    AssignedAt ρ (.pair B D) := by
  obtain ⟨X, hx⟩ := hm
  obtain ⟨c, hc, y, hy, hn⟩ := hg.exists_near_component le_rfl hx
  have hy' : y ∈ B := hy.resolve_right (by simp)
  let g := C.pi n t.1.label.ord_le
  have hz : g.centre y ∈ g.unionSites (enlargeIter (C.R n) X.val) :=
    CubeGrid.mem_unionSites.2 (by rw [CubeGrid.cubeOf_centre]; exact mem_enlargeIter.2 ⟨c, hc, hn.mono (by omega)⟩)
  exact ⟨X.val, mem_filter.2 ⟨X.property, not_disjoint_iff.2 ⟨g.centre y,
    CubeGrid.mem_unionSites.2 (by rw [CubeGrid.cubeOf_centre]; exact hy'),
    assigned_componentNbhd X.val hz⟩⟩⟩

/-- The subtraction in (K3) has a domain meeting a treated component. -/
theorem assignedAt_pair_of_meets {B D : Finset (C.pi n t.1.label.ord_le).Idx}
    (hm : ∃ X : ρ.treated, (X.val ∩ B).Nonempty) : AssignedAt ρ (.pair B D) := by
  obtain ⟨X, hx⟩ := hm
  obtain ⟨z, hz⟩ := (CubeGrid.unionSites_nonempty (g := C.pi n t.1.label.ord_le)).2 hx
  obtain ⟨hx', hb⟩ := mem_inter.1 (CubeGrid.mem_unionSites.1 hz)
  exact ⟨X.val, mem_filter.2 ⟨X.property, not_disjoint_iff.2 ⟨z, CubeGrid.mem_unionSites.2 hb,
    t.1.label.unionSites_subset_componentNbhd X.val (CubeGrid.mem_unionSites.2 hx')⟩⟩⟩

/-- An old term counted in no body by `TermAction.outsideValue` has no piece lost
to the body test. -/
theorem assignedBodies_of_outside {τ : t.1.label.TermIdx}
    {B S : Finset (C.pi n t.1.label.ord_le).Idx}
    (hd : t.1.action.pieceReadingSet τ = B ∪ S)
    (hout : ∀ X ∈ ρ.treated, ¬t.1.action.termSet τ ⊆ t.1.label.bodyDomain X 0)
    (σ : ℕ → Finset (C.pi n t.1.label.ord_le).Idx) (X : ρ.treated) :
    ¬(AssignedIndex.piece B S σ).original (fun X : ρ.treated ↦ X.val) ⊆ assignedBodies ρ X := by
  intro h
  apply hout X.val X.property
  rw [← t.1.action.unionSites_pieceReadingSet τ, hd]
  exact (CubeGrid.unionSites_mono ((subset_indexDomain 3).trans h)).trans
    (CubeGrid.unionSites_inner_subset _)

end Geometry

/-- A nonzero old coefficient supplies both hypotheses on the linking construction. -/
theorem canLink_termPiece [ConnectedSpace G.carrier]
    {Φ : StepFrame C G} {P : ROperationParams}
    {A : TermPieceChain t.1.label G P ρ.treated} {u : A.TermPiecePoint}
    {b : A.PieceReading} {L : DensityCouplings N C}
    {F : ScaleForms N C.size} {p : t.1.Pending} {τ : t.1.label.TermIdx}
    {hn : n ≤ Φ.D₀.toSeqDom.k} {r : ℝ}
    {a c d B S : Finset (C.pi n t.1.label.ord_le).Idx}
    (hr : 1 < r) (H : u.IsPieceChain {A.pieceStages (pieceTriple a c d) 3} r) (hT : Φ.ReadsTermPiece t.1 u b L F p τ hn {A.pieceStages (pieceTriple a c d) 3} r)
    (hc : u.PieceCompatible (A.pieceStages (pieceTriple a c d) 3) r)
    (hD : A.D = B ∪ S)
    (hg : PieceGeometry (fun X : ρ.treated ↦ X.val) (t.1.label.pieceSources ρ.treated)
      B S (C.R n))
    (hz : Φ.termPiece t.1 u b L F p τ a c d ≠ 0) :
    (AssignedIndex.piece B S (pieceTriple a c d)).CanLink (fun X : ρ.treated ↦ X.val)
      (t.1.label.pieceSources ρ.treated) (C.R n) :=
  ⟨hg, connected_indexDomain_of_termPiece hr H hT hc hD hg hz,
    exists_isMinimalJoin_of_termPiece hr H hT hc hz⟩


omit [NeZero N]

variable {i : AssignedIndex (C.pi n t.1.label.ord_le).num}
  {Y : Finset (C.pi n t.1.label.ord_le).Idx}

/-- **Vanishing off the domains** (Core, `cor:assigned-terms`(ii)). -/
theorem mem_restDomains_of_assigned (hR : 180 ≤ C.R n) (ha : AssignedAt ρ i)
    (hl : i.CanLink (fun X : ρ.treated ↦ X.val) (t.1.label.pieceSources ρ.treated) (C.R n))
    (hy : i.weight (fun X : ρ.treated ↦ X.val) (t.1.label.pieceSources ρ.treated) (C.R n) Y ≠ 0) :
    Y ∈ restDomains ρ := by
  cases i with
  | piece => exact mem_restDomains_of_assignedShare hl.1 (by omega) hy ha
  | body N X D σ =>
    obtain ⟨hc, hm, _⟩ := hl.1.card_of_assignedBody hl.2.1 hR hy
    obtain ⟨z, hz⟩ := (CubeGrid.unionSites_nonempty (g := C.pi n t.1.label.ord_le)).2 hm
    obtain ⟨hx, hY⟩ := mem_inter.1 (CubeGrid.mem_unionSites.1 hz)
    exact mem_filter.2 ⟨mem_domains.2 hc, X, mem_filter.2 ⟨ha, not_disjoint_iff.2
      ⟨z, CubeGrid.mem_unionSites.2 hY, t.1.label.unionSites_subset_componentNbhd X
        (CubeGrid.mem_unionSites.2 hx)⟩⟩⟩
  | pair B D =>
    have he : B = Y := by simpa [AssignedIndex.weight, assignedPair] using hy
    subst Y
    exact mem_filter.2 ⟨mem_domains.2 hl, ha⟩

variable {ι : Type*} (I : Finset ι) (u : ι → AssignedIndex (C.pi n t.1.label.ord_le).num)
  (v : ι → ℂ)

/-- The assigned value on the grid of the operation. -/
def assignedRest (ρ : t.1.label.RChoice) (I : Finset ι)
    (u : ι → AssignedIndex (C.pi n t.1.label.ord_le).num) (v : ι → ℂ) :
    Finset (C.pi n t.1.label.ord_le).Idx → ℂ :=
  AssignedIndex.assignedValue (fun X : ρ.treated ↦ X.val) (t.1.label.pieceSources ρ.treated)
    (C.R n) (assignedBodies ρ) I u v

variable (hR : 180 ≤ C.R n)
  (h : ∀ i ∈ I, (∀ X, ¬(u i).original (fun X : ρ.treated ↦ X.val) ⊆ assignedBodies ρ X) →
    v i ≠ 0 → AssignedAt ρ (u i) ∧ (u i).CanLink (fun X : ρ.treated ↦ X.val)
      (t.1.label.pieceSources ρ.treated) (C.R n))

include hR h

theorem assignedRest_eq_zero (hy : Y ∉ restDomains ρ) : assignedRest ρ I u v Y = 0 := by
  refine sum_eq_zero fun i hi ↦ ?_
  by_cases hv : v i = 0
  · rw [hv]
    cases u i <;> simp [AssignedIndex.signedValue]
  obtain ⟨ha, hl⟩ := h i (mem_filter.1 hi).1 (mem_filter.1 hi).2 hv
  have hw := not_ne_iff.mp (mt (mem_restDomains_of_assigned (Y := Y) hR ha hl) hy)
  rw [hw, Complex.ofReal_zero, zero_mul]

/-- **Sum over domains** (Core, `cor:assigned-terms`(i)), with the exact sum used
in `OperationTerms.IsLocal.sum_eq`. -/
theorem sum_assignedRest :
    ∑ Y ∈ restDomains ρ, assignedRest ρ I u v Y =
      ∑ i ∈ I with ∀ X, ¬(u i).original (fun X : ρ.treated ↦ X.val) ⊆ assignedBodies ρ X,
        (u i).signedValue (v i) := by
  refine (sum_subset (filter_subset _ _) (fun Y _ hy ↦ assignedRest_eq_zero I u v hR h hy)).trans ?_
  unfold assignedRest AssignedIndex.assignedValue
  rw [sum_comm]
  refine sum_congr rfl fun i hi ↦ ?_
  rw [← sum_mul, ← Complex.ofReal_sum]
  by_cases hv : v i = 0
  · rw [hv]
    cases u i <;> simp [AssignedIndex.signedValue]
  rw [AssignedIndex.sum_weight (h i (mem_filter.1 hi).1 (mem_filter.1 hi).2 hv).2,
    Complex.ofReal_one, one_mul]

end StepFrame

end CoreLean.WilsonLoop

end
