module

public import CoreLean.WilsonLoop.Core.LumpedFamilyGeometry
public import CoreLean.WilsonLoop.Core.LumpedValue
public import CoreLean.WilsonLoop.Core.LumpedOscillationTransport
public import CoreLean.WilsonLoop.Core.LumpedOscillationDisc
public import CoreLean.WilsonLoop.Core.LastTestsConditions

/-!
# The old relics on the discs of the body

Core (`BALABAN_CORE.tex`), `lem:lumped-oscillation`(4)–(6). The radius for
a term which reads a boundary field is `ℓ^(7r) L^(8(h-l))`. The disjoint
volumes of the relic regions pay for four powers of their radii. The
bound on the sum of the changes is uniform in the pending variables.
-/

@[expose] public section

open Finset
open scoped Classical Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Metric Filter Label CoreTerm

namespace LumpedOscillation

/-- Radius for a reading of layer `l` in the old region at order `h`. -/
def bodyDiscRadius (x r : ℝ) (L h l : ℕ) : ℝ := x ^ (7 * r) * (L : ℝ) ^ (8 * (h - l))

variable {C : CubeSystem} {n N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]
  (t : CoreTerm C G n) (c : DensityConstants C G)

/-- The layer of the support of the marked cube, including the scale of
the region itself. -/
def bodyRelicLayer (q : t.label.relics) : ℕ :=
  let T := t.relicTerm q.val q.property
  t.label.layerIndex (T.term.support {T.cube}) q.val.1

/-- The triple read in `CoreTerm.bodyRelicValue`. -/
def bodyRelicArgs (q : t.label.relics) (U : Config N C.size) (b : TermPieceReading N C) :
    BdArgs N C.size q.val.1
      ((t.relicTerm q.val q.property).term.support {(t.relicTerm q.val q.property).cube}) :=
  (PairOn.ofCurrent (C.spacing 0) c.hG _ (b.pieceRep U), b.gauge U * b.inputRotation,
    fun i ↦ b.boundary U (i + 1))

variable {t c} {Dc : DensityCouplings N C} {Sp : DensitySpaces N C} {P : OperationParams}
  {X : Finset (C.pi n t.label.ord_le).Idx}

/-- All the relic readings in the component fall under the comparison
of the third configurations. -/
theorem body_relic_layer (ht : t.IsDensityTerm c Dc Sp)
    (hX : t.label.IsSmallOld P X) (hiso : t.label.IsolatedRelics)
    (hR : ∀ i ≤ n, 16 ≤ C.R i) {q : t.label.relics}
    (hq : q ∈ t.bodyRelics ((C.pi n t.label.ord_le).unionSites X)) :
    let T := t.relicTerm q.val q.property
    T.term.support {T.cube} ⊆ t.label.thirdInsideSites P X 8 ∧
      bodyRelicLayer t q ≤ P.oldOrder n := by
  intro T
  obtain ⟨_,h,_⟩ := ht.relic q.val q.property
  have hqX := (mem_filter.1 hq).2
  have hs : T.term.support {T.cube} ⊆ t.label.thirdInsideSites P X 8 := by
    unfold T
    rw [h.support_eq _ (Set.mem_singleton _)]
    exact body_relic_inside hX hiso q.property hqX (hR _ (t.label.relic_scale _ q.property).2)
      (CubeGrid.mem_inner.1 (ht.relic_cube _ q.property).1)
      (by rcases h.width_eq with h|h <;> rw [h]; decide) h.range_le
  exact ⟨hs,layer_le_of_inside hX hs (hX.relic_scale_le_oldOrder hiso q.property hqX)⟩

/-- The change of all the old relic readings in (K2), on the discs of
the individual terms. The family class and the domain are precisely the
ones from `IsDensityTerm.relic`, on the support of the old label. -/
theorem forSmall_body_relics (D : ThresholdData) {L : ℕ} (hL : 16 ≤ L)
    {B ε : ℝ} (hB : 0 ≤ B) (hε : 0 < ε) :
    ForSmall D fun s C => C.L = L → ∀ {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]
      {n : ℕ} {t : CoreTerm C G n} {c : DensityConstants C G}
      {Dc : DensityCouplings N C} {Sp : DensitySpaces N C} {P : OperationParams}
      {X : Finset (C.pi n t.label.ord_le).Idx}, t.IsDensityTerm c Dc Sp →
      t.label.IsSmallOld P X → t.label.ConfinedRelics → t.label.IsolatedRelics →
      c.B₀ ≤ B → (∀ q, Sp.relicNumber q = relicCount C s.ĝ q.1) →
      ∀ N₀, s.IsDepth D C n N₀ P.depth →
      let S := t.bodyRelics ((C.pi n t.label.ord_le).unionSites X)
      let Z := fun q ↦ bodyDiscRadius (logInv (s.ĝ n)) D.r C.L (P.oldOrder n) (bodyRelicLayer t q)
      ∀ (F : ScaleForms N C.size) (p : t.Pending) (U : t.label.relics → ℂ → Config N C.size)
        (b : t.label.relics → ℂ → TermPieceReading N C),
      (∀ q ∈ S, let T := t.relicTerm q.val q.property
        let Q := fun z ↦ bodyRelicArgs t c q (U q z) (b q z)
        linePolydisc Q (Z q) ∈ Sp.relicFamiliesIn q.val.1 t.label.support (T.term.support {T.cube}) ∧
        AnalyticOnNhd ℂ (T.term.tripleEmbedding {T.cube} ∘ Q) (ball 0 (Z q)) ∧
        Set.MapsTo Q (ball 0 (Z q)) (T.term.domain {T.cube} F p) ∧
        ∀ z ∈ ball (0 : ℂ) (Z q), (Q z).1.MemComplexified G ∧
          ∀ x, (Q z).2.1 x ∈ G.complexified) →
      ‖(∑ q ∈ S, t.bodyRelicValue c (U q 1) (b q 1) F p q) -
        ∑ q ∈ S, t.bodyRelicValue c (U q 0) (b q 0) F p q‖ ≤ ε := by
  let A := B * (2 * PolymerGrid.D7 * 104 ^ 4 * 100 ^ 4)
  have h₇ := PolymerGrid.D7_pos
  have hA : 0 ≤ A := by unfold A; positivity
  obtain ⟨γ₁,h₁,h₁',H⟩ := forSmall_old_layers D (show 1 < L by omega) hA hε
  obtain ⟨γ₂,h₂,_,H'⟩ := exists_gamma_of_eventually
    ((eventually_gt_atTop (1 : ℝ)).and (eventually_ge_atTop (4 * D.r * Real.log 2)))
  refine ⟨min γ₁ γ₂,lt_min h₁ h₂,(min_le_left _ _).trans_lt h₁',?_⟩
  intro γ hγ hsmall s C hs hCL N _ G _ n t c Dc Sp P X ht hX hconf hiso hc he N₀ hd S Z F p U b hq
  obtain ⟨hlog,hlog'⟩ := H' γ hγ (hsmall.trans (min_le_right _ _))
  have hLC : 16 ≤ C.L := hCL.symm ▸ hL
  have hR : ∀ i ≤ n, 16 ≤ C.R i := fun _ hi ↦ hLC.trans (hs.L_le_R hlog (hi.trans t.label.ord_le))
  let v := fun q z ↦ t.bodyRelicValue c (U q z) (b q z) F p q
  let M := fun q : t.label.relics ↦ B * relicCount C s.ĝ q.val.1
  have hsum := H γ hγ (hsmall.trans (min_le_left _ _)) hs hCL n t.label.ord_le N₀ P.depth hd
    S (bodyRelicLayer t) v M
  rw [← hCL] at hsum
  refine hsum (fun _ h ↦ (body_relic_layer ht hX hiso hR h).2) ?_ ?_ ?_
  · intro l _
    have hcount := sum_relic_layer_le hs hlog.le (show 4 ≤ C.L by omega)
      (fun _ hm ↦ hs.eR_le_add_two hlog' (hm.trans t.label.ord_le)) ht hconf hiso hX l
      (S.filter fun q ↦ bodyRelicLayer t q = l)
      (fun q h ↦ ⟨(mem_filter.1 (mem_filter.1 h).1).2,(mem_filter.1 h).2⟩)
    unfold M
    rw [← mul_sum]
    refine (mul_le_mul_of_nonneg_left hcount hB).trans_eq ?_
    unfold A OperationParams.oldOrder
    ring
  · intro q h
    obtain ⟨_,hrl,_⟩ := ht.relic _ q.property
    obtain ⟨_,ha,hm,hc'⟩ := hq q h
    exact analyticOnNhd_boundary_read hrl.toIsBoundaryShape (Set.mem_singleton _) ha hm hc'
  · intro q h z hz
    obtain ⟨_,hrl,_⟩ := ht.relic _ q.property
    obtain ⟨hf,ha,hm,_⟩ := hq q h
    let Q := fun z ↦ bodyRelicArgs t c q (U q z) (b q z)
    have hmap : Set.MapsTo (fun w : Fin 1 → ℂ ↦ w 0) (linePolydisc Q (Z q)).domain (ball 0 (Z q)) :=
      fun _ hw ↦ mem_polydisc.1 hw (0 : Fin 1)
    have hx : 0 < logInv (s.ĝ n) := one_pos.trans (hlog.trans_le (hs.logInv_ge t.label.ord_le))
    have hL' := C.L_pos
    have h0 : (0 : ℂ) ∈ ball 0 (Z q) := mem_ball_self (by unfold Z bodyDiscRadius; positivity)
    have hdist := hrl.dist_le F p _ hf
      (ha.differentiableOn.comp (differentiable_apply (0 : Fin 1)).differentiableOn hmap)
      (hm.comp hmap) (fun _ ↦ z) (mem_polydisc.2 fun _ ↦ hz) 0 (mem_polydisc.2 fun _ ↦ h0)
    rw [he] at hdist
    exact hdist.trans (mul_le_mul_of_nonneg_right hc (by unfold relicCount; positivity))

end LumpedOscillation

end CoreLean.WilsonLoop

end
