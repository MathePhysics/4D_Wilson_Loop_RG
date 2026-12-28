module

public import CoreLean.WilsonLoop.Core.DensityOldTerm
public import CoreLean.WilsonLoop.Core.LabelTermGeometry
public import CoreLean.WilsonLoop.Core.RelicReach

@[expose] public section

/-!
# The old boundary and relic terms of a density as terms with links

Core, `lem:boundary-geometry`, `prop:boundary-potentials-pairs`. The boundary terms and the relic terms of a term of the density have the geometry which the ranged potentials of a step
use: the blocks which meet their supports, the layers, the distances from the new region, and the counts.

* `CoreTerm.oldFamily`: the family of an index of `TermAction.bdSet`, with its set, width, range, and support.
* `CoreTerm.IsDensityTerm.termData`: the data of the term for its label.
* `CoreTerm.IsDensityTerm.bdTerm`: the term with links.
* `CoreTerm.IsDensityTerm.bdTerm_geometry`: the geometry of `lem:boundary-geometry`, with the count of `lem:relic-reach`(ii).
-/

open Set Filter

open scoped Classical Matrix Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean.WilsonLoop

open RetainedUnit Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge RetainedVariational MultiscaleAverages
  LatticePaths RelativeAverage WalkLocal PairConcrete WalkFamilies WalkBridge RetainedSmallField SequenceOperators
open Cubes CubeGrid Blocks

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {C : CubeSystem} {n : ℕ} {R₀ : ℕ} [NeZero R₀]

/-- A term with links which vanishes, with an empty set of sites. -/
def BoundaryTerm.trivial (N : ℕ) [NeZero N] (S : SeqDom) (n : ℕ) (hn : n ≤ S.k) : BoundaryTerm N S n hn where
  idx := ⟨0, {fun _ => 0}⟩
  dom := ∅
  inner := ∅
  nat := FinerIdx.hat ⟨0, {fun _ => 0}⟩
  lay := 0
  Φ _ := 0
  P _ := 0
  Pc := 0
  Dc := 0
  isConn := Cubes.isConn_singleton _
  dom_subset _ h := absurd h (Set.notMem_empty _)
  inner_subset := Set.Subset.rfl
  hat_subset := Finset.Subset.rfl
  lay_le := Nat.zero_le _
  Pc_le := le_rfl
  P_le _ _ := le_rfl
  link q hq := ⟨{q}, Finset.singleton_subset_iff.2 hq, Cubes.isConn_singleton _, Finset.mem_singleton_self _, ⟨q, Finset.mem_inter.2 ⟨Finset.mem_singleton_self _, hq⟩⟩, by simp⟩
  le_card _ _ _ _ _ h := absurd h (by omega)
  reads _ _ _ := rfl

namespace CoreTerm

variable (t : CoreTerm C G n) (D : DomainSeq C.toScales C.eM C.eM_le_mT R₀) (hn : n ≤ D.toSeqDom.k)

/-- The family of a boundary term or of a relic term, on the lattice of the density. -/
def oldFamily : (i : FinerIdx (S := D.toSeqDom) hn ⊕ {r // r ∈ t.label.relics}) →
    BoundaryFamily N (C.pi (t.action.bdIdx t.label D hn i).1 ((Nat.lt_succ_iff.1 (t.action.bdIdx t.label D hn i).1.2).trans hn)) (t.action.bdIdx t.label D hn i).1 t.Pending
  | .inl i => t.action.B i.1 ((Nat.lt_succ_iff.1 i.1.2).trans hn)
  | .inr r => (t.relicTerm r.1 r.2).term

/-- The support `X^♮` of a boundary term or of a relic term. -/
def oldSupport (i : FinerIdx (S := D.toSeqDom) hn ⊕ {r // r ∈ t.label.relics}) : Finset (Site C.size) :=
  (t.oldFamily D hn i).support (t.action.bdIdx t.label D hn i).2

variable {t D hn} {c : DensityConstants C G} {Dc : DensityCouplings N C} {Sp : DensitySpaces N C}

/-- **The support of an old term of a step** is `X^♮ ∩ W`. -/
theorem mem_oldTerm_support {lam : ℝ} {Ωb : ℕ → Finset (Site (SequenceAverages.N0 D.toSeqDom))} {i : FinerIdx (S := D.toSeqDom) hn ⊕ {r // r ∈ t.label.relics}} (x : Site C.size) :
    x.cast D.size_eq_N0 ∈ (t.oldTerm c D hn lam Ωb i).B.support (t.oldTerm c D hn lam Ωb i).X ↔ x ∈ t.oldSupport D hn i ∧ x ∈ t.label.support := by
  rw [← Finset.mem_inter]
  rcases i with i | r
  · exact ((t.action.B i.1 ((Nat.lt_succ_iff.1 i.1.2).trans hn)).cut t.label.support).castGrid_support D.size_eq_N0 (FinerIdx.grid (S := D.toSeqDom) hn i.1) rfl
      (TermAction.sameCubes_grid D hn i) x
  · exact ((t.relicTerm r.1 r.2).term.cut t.label.support).castGrid_support D.size_eq_N0 (FinerIdx.grid (S := D.toSeqDom) hn (t.action.relicIdx t.label D hn r).1) rfl
      (TermAction.sameCubes_grid D hn (t.action.relicIdx t.label D hn r)) x

/-- **The set, the width, the range, and the support of an old term**: the set is connected and has a point near `Z_j`. -/
theorem IsDensityTerm.oldFamily_facts (h : t.IsDensityTerm c Dc Sp) {i : FinerIdx (S := D.toSeqDom) hn ⊕ {r // r ∈ t.label.relics}} (hi : i ∈ TermAction.bdSet t.label D hn) :
    IsConn (t.action.bdIdx t.label D hn i).2 ∧ (t.oldFamily D hn i).width ≤ 3 ∧ (t.oldFamily D hn i).range ≤ C.R (t.action.bdIdx t.label D hn i).1 / 8 + 4 ∧
      (∃ y ∈ (C.pi (t.action.bdIdx t.label D hn i).1 ((Nat.lt_succ_iff.1 (t.action.bdIdx t.label D hn i).1.2).trans hn)).unionSites (t.action.bdIdx t.label D hn i).2,
        ∃ z ∈ t.label.Z (t.action.bdIdx t.label D hn i).1, dinf y z ≤ 2 * (C.M * C.R (t.action.bdIdx t.label D hn i).1 * C.L ^ ((t.action.bdIdx t.label D hn i).1 : ℕ))) ∧
      t.oldSupport D hn i = t.label.boundarySupport (t.action.bdIdx t.label D hn i).1 ((Nat.lt_succ_iff.1 (t.action.bdIdx t.label D hn i).1.2).trans hn) (t.oldFamily D hn i).width
        (t.oldFamily D hn i).range (t.action.bdIdx t.label D hn i).2 := by
  rcases i with i | r
  · obtain ⟨j, X, hX, rfl⟩ := exists_of_mem_bdSet_inl hi
    obtain ⟨ρ, hb, -⟩ := h.boundary j
    obtain ⟨h1, -, h3⟩ := Finset.mem_filter.1 hX
    obtain ⟨y, hy, hy'⟩ := Finset.not_disjoint_iff.1 h3
    exact ⟨Cubes.mem_domains.1 h1, hb.width_eq.elim (fun e => e.le.trans (Nat.zero_le _)) fun e => e.le, hb.range_le, ⟨y, hy, t.label.exists_dinf_le_of_mem_enlargedZ hy'⟩, hb.support_eq X hX⟩
  · obtain ⟨ρ, hb, -⟩ := h.relic r.1 r.2
    have hx := (C.pi r.1.1 (t.label.relic_scale_le_k r.2)).centre_mem_sites (t.relicTerm r.1 r.2).cube
    have hy := CubeGrid.mem_inner.1 (h.relic_cube r.1 r.2).1 hx
    refine ⟨Cubes.isConn_singleton _, hb.width_eq.elim (fun e => e.le.trans (Nat.zero_le _)) fun e => e.le, hb.range_le,
      ⟨_, CubeGrid.mem_unionSites.2 (Finset.mem_singleton.2 (CubeGrid.mem_sites.1 hx)), _, Finset.mem_compl.2 (Finset.disjoint_left.1 (t.label.relic_disjoint_Λ r.1 r.2) hy), ?_⟩, hb.support_eq _ rfl⟩
    rw [dinf_self]
    exact Nat.zero_le _

variable {hn1 : n + 1 ≤ C.k}

/-- **The data of an old term for its label**, with the function zero. -/
def IsDensityTerm.termData (h : t.IsDensityTerm c Dc Sp) (hn1 : n + 1 ≤ C.k) {i : FinerIdx (S := D.toSeqDom) (Nat.le_of_succ_le hn1) ⊕ {r // r ∈ t.label.relics}}
    (hi : i ∈ TermAction.bdSet t.label D (Nat.le_of_succ_le hn1)) : Label.TermData N D t.label hn1 where
  scale := (t.action.bdIdx t.label D (Nat.le_of_succ_le hn1) i).1
  X := (t.action.bdIdx t.label D (Nat.le_of_succ_le hn1) i).2
  w := (t.oldFamily D (Nat.le_of_succ_le hn1) i).width
  r := (t.oldFamily D (Nat.le_of_succ_le hn1) i).range
  Φ _ := 0
  isConn := (h.oldFamily_facts hi).1
  w_le := (h.oldFamily_facts hi).2.1
  r_le := (h.oldFamily_facts hi).2.2.1
  near_large := (h.oldFamily_facts hi).2.2.2.1
  reads _ _ _ := rfl

theorem IsDensityTerm.termData_supp (h : t.IsDensityTerm c Dc Sp) {i : FinerIdx (S := D.toSeqDom) (Nat.le_of_succ_le hn1) ⊕ {r // r ∈ t.label.relics}}
    (hi : i ∈ TermAction.bdSet t.label D (Nat.le_of_succ_le hn1)) : (h.termData hn1 hi).supp = t.oldSupport D (Nat.le_of_succ_le hn1) i := (h.oldFamily_facts hi).2.2.2.2.symm

/-- **An old term with its links** (`lem:boundary-geometry`), for the indices of the sum of the old terms. -/
def IsDensityTerm.bdTerm (h : t.IsDensityTerm c Dc Sp) (hn1 : n + 1 ≤ C.k) (hL : 15 ≤ C.L) (hR : 11 ≤ C.R (n + 1))
    (hΩ : DistGE (8 * (C.M * C.R (n + 1) * C.L ^ (n + 1))) (D.Ω (n + 1)) (t.label.Z n)) (i : FinerIdx (S := D.toSeqDom) (Nat.le_of_succ_le hn1) ⊕ {r // r ∈ t.label.relics}) :
    BoundaryTerm N D.toSeqDom n (Nat.le_of_succ_le hn1) :=
  if hi : i ∈ TermAction.bdSet t.label D (Nat.le_of_succ_le hn1) then (h.termData hn1 hi).toTerm hL hR hΩ else BoundaryTerm.trivial N D.toSeqDom n _

variable {hL : 15 ≤ C.L} {hR : 11 ≤ C.R (n + 1)} {hΩ : DistGE (8 * (C.M * C.R (n + 1) * C.L ^ (n + 1))) (D.Ω (n + 1)) (t.label.Z n)}

theorem IsDensityTerm.bdTerm_eq (h : t.IsDensityTerm c Dc Sp) {i : FinerIdx (S := D.toSeqDom) (Nat.le_of_succ_le hn1) ⊕ {r // r ∈ t.label.relics}}
    (hi : i ∈ TermAction.bdSet t.label D (Nat.le_of_succ_le hn1)) : h.bdTerm hn1 hL hR hΩ i = (h.termData hn1 hi).toTerm hL hR hΩ := dite_eq_left hi

variable (t D hn1) in
/-- The near terms: their supports lie near the region of the large fields. -/
def IsNearTerm (i : FinerIdx (S := D.toSeqDom) (Nat.le_of_succ_le hn1) ⊕ {r // r ∈ t.label.relics}) : Prop := t.label.IsNear (t.oldSupport D (Nat.le_of_succ_le hn1) i)

/-- **The geometry of the old terms of a density** (`lem:boundary-geometry`), with the count of `lem:relic-reach`(ii), for weights which vanish at the boundary terms which vanish
identically. -/
theorem IsDensityTerm.bdTerm_geometry {mw : ℕ} {hmw' : mw ≤ (oldSeq D.toSeqDom n).mM} {hC : RetainedBaseCells (oldSeq D.toSeqDom n) mw} (h : t.IsDensityTerm c Dc Sp)
    (hc : t.HasCountableBoundaryTerms) (hconf : t.label.ConfinedRelics) (hR11 : ∀ i ≤ n + 1, 11 ≤ C.R i) (hRR : ∀ m, m + 2 ≤ n → C.eR m ≤ C.eR (m + 2) + 1)
    (hD : ∀ i ≤ n, D.Ω i = t.label.Ω i) {w : FinerIdx (S := D.toSeqDom) (Nat.le_of_succ_le hn1) ⊕ {r // r ∈ t.label.relics} → ℝ} {B₀ : ℝ} {Wr : ℕ → ℝ} (hw : ∀ s, 0 ≤ w s)
    (hW0 : ∀ m, 0 ≤ Wr m) (hB₀ : 0 ≤ B₀) (hwB : ∀ i, w (.inl i) ≤ B₀) (hwv : ∀ (j : Fin n) X, (t.bFamily j).VanishesAt X → w (.inl ⟨j.succ, X⟩) = 0) (hwW : ∀ r, w (.inr r) ≤ Wr r.1.1) :
    TermGeometry (S := D.toSeqDom) hmw' hC (TermAction.bdSet t.label D (Nat.le_of_succ_le hn1)) (h.bdTerm hn1 hL hR hΩ) (t.IsNearTerm D hn1) w (4 * Label.reach C n)
      (fun i => B₀ * (2 * PolymerGrid.D7) + (Wr i + (C.L : ℝ) ^ 4 * Wr ((i : ℕ) - 1))) B₀ := by
  -- a relic term is a near term
  have hrel : ∀ (r : {r // r ∈ t.label.relics}), Sum.inr r ∈ TermAction.bdSet t.label D (Nat.le_of_succ_le hn1) → t.IsNearTerm D hn1 (.inr r) := fun r hr => by
    by_contra hf
    have h1 := (h.termData hn1 hr).far_size hR11 (by rw [Label.TermData.near, h.termData_supp hr]; exact hf)
    have h2 := linSize_le_card (g := C.pi r.1.1 (t.label.relic_scale_le_k r.2)) (Cubes.isConn_singleton (t.relicTerm r.1 r.2).cube)
    rw [Finset.card_singleton, Nat.cast_one, sub_self, mul_zero] at h2
    have h3 : (0 : ℝ) < 6 * (C.L : ℝ) ^ (n + 1 - ((h.termData hn1 hr).scale : ℕ)) := by
      have : (0 : ℝ) < C.L := by exact_mod_cast C.L_pos
      positivity
    exact absurd (h3.trans_le h1) (not_lt.2 h2)
  have hidx : ∀ s ∈ TermAction.bdSet t.label D (Nat.le_of_succ_le hn1), (h.bdTerm hn1 hL hR hΩ s).idx = t.action.bdIdx t.label D (Nat.le_of_succ_le hn1) s ∧
      (h.bdTerm hn1 hL hR hΩ s).lay = t.bdLayer D (Nat.le_of_succ_le hn1) s := fun s hs => by
    rw [h.bdTerm_eq hs]
    refine ⟨rfl, (congrArg (D.topLayer n) (h.termData_supp hs)).trans ?_⟩
    rcases s with i | r <;> rfl
  refine t.label.termGeometry hL hR11 hΩ ((t.label.Λ_subset_Ω n).trans (hD n le_rfl).ge) (fun i hi => h.termData hn1 hi) (fun i hi => h.bdTerm_eq hi)
    (fun i hi hf => by rw [Label.TermData.near, h.termData_supp hi]; exact hf) (fun i hi hf => by rw [Label.TermData.near, h.termData_supp hi]; exact hf) (fun i _ => hw i) (fun i Δ => ?_)
    (fun i hi i' hi' hf hf' e => ?_) (fun i hi hf => ?_) hB₀
  · refine le_trans (le_of_eq ?_) (t.sum_bdSet_count_le (D := D) (hn := Nat.le_of_succ_le hn1) h hc hconf ((by norm_num : 4 ≤ 15).trans hL) hRR hD hw hW0 hwB hwv hwW (t.IsNearTerm D hn1) i Δ)
    refine Finset.sum_congr (Finset.filter_congr fun s hs => ?_) fun s hs => ?_
    · obtain ⟨h1, h2⟩ := hidx s (Finset.mem_filter.1 hs).1
      rw [h1, h2]
    · rw [(hidx s (Finset.mem_filter.1 (Finset.mem_filter.1 hs).1).1).1]
  · rcases i with i | r
    · rcases i' with i' | r'
      · rw [h.bdTerm_eq hi, h.bdTerm_eq hi'] at e
        exact congrArg Sum.inl e
      · exact absurd (hrel r' hi') hf'
    · exact absurd (hrel r hi) hf
  · rcases i with i | r
    · exact hwB i
    · exact absurd (hrel r hi) hf

end CoreTerm

end CoreLean.WilsonLoop

end
