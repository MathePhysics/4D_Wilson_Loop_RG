module

public import CoreLean.WilsonLoop.Core.LumpedFamilyRelic
public import CoreLean.WilsonLoop.Core.LumpedFamilyFar

/-!
# The lower boundary domains in the body

Core (`BALABAN_CORE.tex`), `lem:lumped-oscillation`(5), (6).
Short domains are counted in the layer of their support. All scales
at a fixed parent cube enter one application of `eq:countable`.
-/

@[expose] public section

open Finset
open scoped Classical Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Metric Filter Label CoreTerm Cubes CubeGrid

namespace LumpedOscillation

variable {C : CubeSystem} {n N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]
  (t : CoreTerm C G n) (c : DensityConstants C G)

/-- The boundary summand of `Label.TermIdx`, with its scale. -/
abbrev BodyBoundaryIndex :=
  Σ j : Fin n, Finset (C.pi (j + 1) (t.label.succ_le_k j)).Idx

/-- The nonzero attached lower boundary domains in the body below the cutoff
for the far sum. -/
def shortBoundary (P : OperationParams) (X : Finset (C.pi n t.label.ord_le).Idx) :
    Finset (BodyBoundaryIndex t) :=
  univ.sigma fun j : Fin n ↦ (t.label.boundaryDomains j).filter fun Y ↦
    ¬ (t.bFamily j).VanishesAt Y ∧
    t.label.readingSet j.2 Y ((t.bFamily j).support Y) ⊆ t.label.bodyDomain X 0 ∧
    ¬ Disjoint ((t.bFamily j).support Y)
      (t.label.Z (P.oldOrder n) ∩ (C.pi n t.label.ord_le).unionSites X) ∧
    j.val + 1 ≤ P.oldOrder n ∧ (C.pi (j + 1) (t.label.succ_le_k j)).linSize Y ≤
      (C.R (P.oldOrder n) : ℝ) * C.L ^ (P.oldOrder n - (j + 1)) / 2

/-- The layer in `eq:countable`. -/
def bodyBoundaryLayer (i : BodyBoundaryIndex t) : ℕ :=
  t.label.layerIndex ((t.bFamily i.1).support i.2) (i.1 + 1)

/-- The triple read in the boundary summand of `CoreTerm.bodyTermValue`. -/
def bodyBoundaryArgs (i : BodyBoundaryIndex t) (U : Config N C.size) (b : TermPieceReading N C) :
    BdArgs N C.size (i.1 + 1) ((t.bFamily i.1).support i.2) :=
  (PairOn.ofCurrent (C.spacing 0) c.hG _ (b.pieceRep U), b.gauge U * b.inputRotation,
    fun k ↦ b.boundary U (k + 1))

/-- Identification with the reading of the term at the third configuration. -/
theorem bodyTermValue_boundary (D : DensityCouplings N C) (i : BodyBoundaryIndex t) (U : Config N C.size)
    (b : TermPieceReading N C) (F : ScaleForms N C.size) (p : t.Pending) :
    let q := bodyBoundaryArgs t c i U b
    t.bodyTermValue (D := D) c U b F p (.inr (.inr (.inr (.inr (.inr i))))) =
      t.bFamily i.1 i.2 q.1 F p q.2.1 q.2.2 := by
  intro q
  simp only [bodyTermValue, TermAction.termValue, TermAction.withPieceRotation, mul_one]
  rfl

variable {t c} {Dc : DensityCouplings N C} {Sp : DensitySpaces N C} {P : OperationParams}
  {X : Finset (C.pi n t.label.ord_le).Idx}

/-- A short boundary domain and its support lie in the comparison region,
and the counting layer is at most the old order. -/
theorem short_boundary_inside (ht : t.IsDensityTerm c Dc Sp) (hX : t.label.IsSmallOld P X)
    (hR : ∀ i ≤ P.oldOrder n, 16 ≤ C.R i) {i : BodyBoundaryIndex t}
    (hi : i ∈ shortBoundary t P X) :
    (t.bFamily i.1).support i.2 ⊆ t.label.thirdInsideSites P X 8 ∧
    (C.pi (i.1 + 1) (t.label.succ_le_k i.1)).unionSites i.2 ⊆
      t.label.oldNbhd X (P.oldOrder n) 3 ∧ bodyBoundaryLayer t i ≤ P.oldOrder n := by
  obtain ⟨hY,_,hb,_,hj,hd⟩ := mem_filter.1 (mem_sigma.1 hi).2
  obtain ⟨_,h,_⟩ := ht.boundary i.1
  have he := h.support_eq i.2 hY
  rw [he] at hb
  have hs := boundary_inside_of_small hX hj hR hY
    (w := (t.bFamily i.1).width) (by rcases h.width_eq with h|h <;> rw [h]; decide)
    h.range_le hb hd
  have hsub := (unionSites_mono (subset_enlargeIter _ i.2)).trans
    ((t.label.enlargeIter_subset_boundarySupport _ _ _ _ _).trans hs)
  have hs' : (t.bFamily i.1).support i.2 ⊆ t.label.thirdInsideSites P X 8 := by rw [he]; exact hs
  exact ⟨hs', fun _ hx ↦ (mem_filter.1 (hsub hx)).1, layer_le_of_inside hX hs' hj⟩

/-- The bound of all short boundary terms of one layer in the units
of `forSmall_old_layers`. -/
theorem sum_short_boundary (ht : t.IsDensityTerm c Dc Sp) (hX : t.label.IsSmallOld P X)
    (hR : ∀ i ≤ P.oldOrder n, 16 ≤ C.R i) (hc : t.HasCountableBoundaryTerms)
    {B : ℝ} (hB : 0 ≤ B) {l : ℕ} (hl : l ≤ P.oldOrder n) :
    ∑ i ∈ shortBoundary t P X with bodyBoundaryLayer t i = l,
      2 * B * Real.exp (-(kappaC + 1) * (C.pi (i.1 + 1) (t.label.succ_le_k i.1)).linSize i.2) ≤
      (100 ^ 4 * (2 * B * (2 * PolymerGrid.D7))) * (C.L * C.R (P.oldOrder n + 1) : ℝ) ^ 5 *
        (C.L : ℝ) ^ (5 * (P.oldOrder n - l + 1)) := by
  rw [shortBoundary,filter_sigma,sum_sigma]
  refine (sum_boundary_layer_le hc hX hl _ ?_ (mul_nonneg two_pos.le hB)
    (fun j Y ↦ 2 * B * Real.exp (-(kappaC + 1) *
      (C.pi (j + 1) (t.label.succ_le_k j)).linSize Y)) (fun _ _ _ ↦ le_rfl)).trans ?_
  · intro j Y hY
    obtain ⟨hm,he⟩ := mem_filter.1 hY
    exact ⟨(mem_filter.1 hm).1,(mem_filter.1 hm).2.1,he,
      (short_boundary_inside ht hX hR (i := ⟨j,Y⟩) (mem_sigma.2 ⟨mem_univ _,hm⟩)).2.1⟩
  · have h₇ := PolymerGrid.D7_pos
    have hL : (1 : ℝ) ≤ C.L := Nat.one_le_cast.2 C.L_pos
    have hr : (1 : ℝ) ≤ C.R (P.oldOrder n + 1) := Nat.one_le_cast.2 (pow_pos C.L_pos _)
    have hr' := one_le_mul_of_one_le_of_one_le hL hr
    calc
      _ = (100 ^ 4 * (2 * B * (2 * PolymerGrid.D7))) * (C.L * C.R (P.oldOrder n + 1) : ℝ) ^ 4 *
          (C.L : ℝ) ^ (4 * (P.oldOrder n - l)) := by ring
      _ ≤ _ := by gcongr <;> omega

/-- The contribution of the short boundary terms to (6), using the
reduced radii for the transport of the boundary fields. -/
theorem forSmall_short_boundary (D : ThresholdData) {L : ℕ} (hL : 16 ≤ L)
    {B ε : ℝ} (hB : 0 ≤ B) (hε : 0 < ε) :
    ForSmall D fun s C => C.L = L → ∀ {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]
      {n : ℕ} {t : CoreTerm C G n} {c : DensityConstants C G}
      {Dc : DensityCouplings N C} {Sp : DensitySpaces N C} {P : OperationParams}
      {X : Finset (C.pi n t.label.ord_le).Idx}, t.IsDensityTerm c Dc Sp →
      t.label.IsSmallOld P X → t.HasCountableBoundaryTerms → c.B₀ ≤ B → kappaC + 1 ≤ c.κ →
      ∀ N₀, s.IsDepth D C n N₀ P.depth →
      let S := shortBoundary t P X
      let Z := fun i ↦ bodyDiscRadius (logInv (s.ĝ n)) D.r C.L (P.oldOrder n) (bodyBoundaryLayer t i)
      ∀ (F : ScaleForms N C.size) (p : t.Pending)
        (Q : ∀ i : BodyBoundaryIndex t, ℂ → BdArgs N C.size (i.1 + 1) ((t.bFamily i.1).support i.2)),
      (∀ i ∈ S, let T := t.bFamily i.1
        AnalyticOnNhd ℂ (T.tripleEmbedding i.2 ∘ Q i) (ball 0 (Z i)) ∧
        Set.MapsTo (Q i) (ball 0 (Z i)) (T.domain i.2 F p) ∧
        ∀ z ∈ ball (0 : ℂ) (Z i), (Q i z).1.MemComplexified G ∧ ∀ x, (Q i z).2.1 x ∈ G.complexified) →
      let v := fun i ↦ discValue (t.bFamily i.1) i.2 F p (Q i)
      ‖(∑ i ∈ S, v i 1) - ∑ i ∈ S, v i 0‖ ≤ ε := by
  have h₇ := PolymerGrid.D7_pos
  have hA : 0 ≤ 100 ^ 4 * (2 * B * (2 * PolymerGrid.D7)) := by positivity
  obtain ⟨γ₁,h₁,h₁',H⟩ := forSmall_old_layers D (show 1 < L by omega) hA hε
  obtain ⟨γ₂,h₂,_,H'⟩ := exists_gamma_of_eventually (eventually_gt_atTop (1 : ℝ))
  refine ⟨min γ₁ γ₂,lt_min h₁ h₂,(min_le_left _ _).trans_lt h₁',?_⟩
  intro γ hγ hsmall s C hs hCL N _ G _ n t c Dc Sp P X ht hX hc hb hκ N₀ hd S Z F p Q hq v
  have hlog := H' γ hγ (hsmall.trans (min_le_right _ _))
  have hLC : 16 ≤ C.L := hCL.symm ▸ hL
  have hR : ∀ i ≤ P.oldOrder n, 16 ≤ C.R i := fun _ hi ↦
    hLC.trans (hs.L_le_R hlog ((hi.trans hX.oldOrder_lt.le).trans t.label.ord_le))
  let M := fun i : BodyBoundaryIndex t ↦ 2 * B * Real.exp (-(kappaC + 1) *
    (C.pi (i.1 + 1) (t.label.succ_le_k i.1)).linSize i.2)
  have hsum := H γ hγ (hsmall.trans (min_le_left _ _)) hs hCL n t.label.ord_le N₀ P.depth hd
    S (bodyBoundaryLayer t) v M
  rw [← hCL] at hsum
  refine hsum (fun _ h ↦ (short_boundary_inside ht hX hR h).2.2)
    (fun _ hl ↦ sum_short_boundary ht hX hR hc hB hl) ?_ ?_
  · intro i hi
    obtain ⟨_,h,_⟩ := ht.boundary i.1
    obtain ⟨ha,hm,hc'⟩ := hq i hi
    exact analyticOnNhd_boundary_read h.toIsBoundaryShape (mem_filter.1 (mem_sigma.1 hi).2).1 ha hm hc'
  · intro i hi z hz
    obtain ⟨_,h,_⟩ := ht.boundary i.1
    have hY := (mem_filter.1 (mem_sigma.1 hi).2).1
    have hm := (hq i hi).2.1
    have hx : 0 < logInv (s.ĝ n) := one_pos.trans (hlog.trans_le (hs.logInv_ge t.label.ord_le))
    have hL' := C.L_pos
    have h0 : (0 : ℂ) ∈ ball 0 (Z i) := mem_ball_self (by unfold Z bodyDiscRadius; positivity)
    have hnorm (u : ℂ) (hu : u ∈ ball 0 (Z i)) :
        ‖v i u‖ ≤ B * Real.exp (-(kappaC + 1) *
          (C.pi (i.1 + 1) (t.label.succ_le_k i.1)).linSize i.2) := by
      refine (h.norm_le _ hY F p _ (hm hu)).trans ?_
      have hsize := CubeGrid.linSize_nonneg (g := C.pi (i.1 + 1) (t.label.succ_le_k i.1)) i.2
      gcongr
    unfold M
    rw [mul_assoc,two_mul]
    exact (norm_sub_le ..).trans (add_le_add (hnorm _ hz) (hnorm _ h0))

/-- The boundary domains of (K1) and (K2) attached to `Z_h ∩ X`. -/
def attachedBoundary (t : CoreTerm C G n) (P : OperationParams)
    (X : Finset (C.pi n t.label.ord_le).Idx) : Finset (BodyBoundaryIndex t) :=
  univ.sigma fun j : Fin n ↦ (t.label.boundaryDomains j).filter fun Y ↦
    t.label.readingSet j.2 Y ((t.bFamily j).support Y) ⊆ t.label.bodyDomain X 0 ∧
    ¬ Disjoint ((t.bFamily j).support Y)
      (t.label.Z (P.oldOrder n) ∩ (C.pi n t.label.ord_le).unionSites X)

omit [NeZero N] [CompactSpace G.carrier] in
/-- Split the boundary sum by the geometric cutoff of part (6). Zero
terms in the short sum may be omitted before applying the count. -/
theorem sum_attached_boundary (v : BodyBoundaryIndex t → ℂ)
    (hv : ∀ i ∈ attachedBoundary t P X, (t.bFamily i.1).VanishesAt i.2 → v i = 0) :
    ∑ i ∈ attachedBoundary t P X, v i =
      (∑ i ∈ shortBoundary t P X, v i) +
      ∑ j, ∑ Y ∈ bodyFarBoundary t P X j, v ⟨j,Y⟩ := by
  let short := fun i : BodyBoundaryIndex t ↦ i.1.val + 1 ≤ P.oldOrder n ∧
    (C.pi (i.1 + 1) (t.label.succ_le_k i.1)).linSize i.2 ≤
      (C.R (P.oldOrder n) : ℝ) * C.L ^ (P.oldOrder n - (i.1 + 1)) / 2
  rw [← sum_filter_add_sum_filter_not (attachedBoundary t P X) short v]
  refine congrArg₂ (· + ·) ?_ ?_
  · refine (sum_subset (fun i hi ↦ ?_) (fun i hi hn ↦ hv i (mem_filter.1 hi).1 ?_)).symm
    · obtain ⟨hY,_,hr,ha,hs⟩ := mem_filter.1 (mem_sigma.1 hi).2
      exact mem_filter.2 ⟨mem_sigma.2 ⟨mem_univ _,mem_filter.2 ⟨hY,hr,ha⟩⟩,hs⟩
    · obtain ⟨hi,hs⟩ := mem_filter.1 hi
      obtain ⟨hY,hr,ha⟩ := mem_filter.1 (mem_sigma.1 hi).2
      exact by_contra fun h ↦ hn (mem_sigma.2 ⟨mem_univ _,mem_filter.2 ⟨hY,h,hr,ha,hs⟩⟩)
  · rw [attachedBoundary,filter_sigma,sum_sigma]
    refine sum_congr rfl fun j _ ↦ sum_congr ?_ fun _ _ ↦ rfl
    ext Y
    simp only [bodyFarBoundary,mem_filter,short,not_and,not_le,and_assoc]

/-- All attached boundary readings, including the scales above the
old order. Class membership is needed at the endpoints of every
term, and throughout the smaller disc only for a short term. -/
theorem forSmall_attached_boundary (D : ThresholdData) {L : ℕ} (hL : 16 ≤ L)
    {B ε : ℝ} (hB : 0 ≤ B) (hε : 0 < ε) :
    ForSmall D fun s C => C.L = L → ∀ {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]
      {n : ℕ} {t : CoreTerm C G n} {c : DensityConstants C G}
      {Dc : DensityCouplings N C} {Sp : DensitySpaces N C} {P : OperationParams}
      {X : Finset (C.pi n t.label.ord_le).Idx}, t.IsDensityTerm c Dc Sp →
      t.label.IsSmallOld P X → t.label.IsolatedRelics → t.HasCountableBoundaryTerms →
      c.B₀ ≤ B → kappaC + 1 ≤ c.κ → ∀ N₀, s.IsDepth D C n N₀ P.depth →
      let Z := fun i ↦ bodyDiscRadius (logInv (s.ĝ n)) D.r C.L (P.oldOrder n) (bodyBoundaryLayer t i)
      ∀ (F : ScaleForms N C.size) (p : t.Pending)
        (U : BodyBoundaryIndex t → ℂ → Config N C.size)
        (b : BodyBoundaryIndex t → ℂ → TermPieceReading N C),
      let Q := fun i z ↦ bodyBoundaryArgs t c i (U i z) (b i z)
      (∀ i ∈ attachedBoundary t P X, Q i 1 ∈ (t.bFamily i.1).domain i.2 F p ∧
        Q i 0 ∈ (t.bFamily i.1).domain i.2 F p) →
      (∀ i ∈ shortBoundary t P X, let T := t.bFamily i.1
        AnalyticOnNhd ℂ (T.tripleEmbedding i.2 ∘ Q i) (ball 0 (Z i)) ∧
        Set.MapsTo (Q i) (ball 0 (Z i)) (T.domain i.2 F p) ∧
        ∀ z ∈ ball (0 : ℂ) (Z i), (Q i z).1.MemComplexified G ∧ ∀ x, (Q i z).2.1 x ∈ G.complexified) →
      let V := fun i z ↦ t.bodyTermValue Dc c (U i z) (b i z) F p
        (.inr (.inr (.inr (.inr (.inr i)))))
      ‖∑ i ∈ attachedBoundary t P X, (V i 1 - V i 0)‖ ≤ ε := by
  refine ((forSmall_short_boundary D hL hB (half_pos hε)).and
    (forSmall_far_boundary D hL hB (half_pos hε))).mono ?_
  intro s C H hCL N _ G _ n t c Dc Sp P X ht hX hiso hc hb hκ N₀ hd Z F p U b Q hm ha V
  have hs := H.1 hCL ht hX hc hb hκ N₀ hd F p Q ha
  have hf := H.2 hCL ht hX hiso hb hκ N₀ hd F p (fun j Y ↦ Q ⟨j,Y⟩ 1)
    (fun j Y ↦ Q ⟨j,Y⟩ 0) (fun j Y hY ↦ by
      obtain ⟨hdom,hr,ht',_⟩ := mem_filter.1 hY
      exact hm ⟨j,Y⟩ (mem_sigma.2 ⟨mem_univ _,mem_filter.2 ⟨hdom,hr,ht'⟩⟩))
  have he : V = fun i ↦ discValue (t.bFamily i.1) i.2 F p (Q i) :=
    funext fun i ↦ funext fun z ↦ bodyTermValue_boundary t c Dc i (U i z) (b i z) F p
  rw [he, sum_attached_boundary]
  · dsimp only at hs
    rw [← sum_sub_distrib] at hs
    exact (norm_add_le ..).trans ((add_le_add hs hf).trans_eq (add_halves _))
  · intro i hi hv
    exact sub_eq_zero.2 ((hv F p _ (hm i hi).1).trans (hv F p _ (hm i hi).2).symm)

end LumpedOscillation

end CoreLean.WilsonLoop

end
