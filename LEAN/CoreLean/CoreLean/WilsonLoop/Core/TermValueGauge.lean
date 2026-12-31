module

public import CoreLean.WilsonLoop.Core.TermGaugeInvariance
public import CoreLean.WilsonLoop.Core.TermValueAnalytic

/-!
# The value of an old term at two real readings of one configuration

Core, `def:regular-terms`(ii), `def:derived-terms`(ii), `def:other-terms`(iii), `def:term-pieces`(iii): a term is invariant under the gauge transformations with values in `G` of the configuration, its
rotation, and its boundary fields at real arguments. Two readings of one configuration in different frames therefore have equal values at the real pairs.

* `CoreTerm.ReadsAlong.termValue_eq_of_gauge`: the equality for one term.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Cubes CubeGrid Label

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {C : CubeSystem} {n : ℕ} {V V' : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedAddCommGroup V'] [NormedSpace ℂ V']

namespace CoreTerm

variable {t : CoreTerm C G n} {c : DensityConstants C G} {Sp : DensitySpaces N C}

/-- The bonds of the sets `𝖲_i` with both ends in `Y`, at which the terms with the support in `Y` read the boundary fields. -/
def readBonds (t : CoreTerm C G n) (Y : Finset (Site C.size)) (i : ℕ) : Set (Fin 4 × Site C.size) :=
  (t.label.boundaryGeometry n t.label.ord_le).boundaryBondsIn t.formation.boundaryBonds Y i

/-- **The values of an old term at two real readings are equal** if the configuration, the rotation, and the boundary fields of the second are the transforms of those of the first by one gauge
transformation with values in `G` (Core, `def:term-pieces`(iii)). -/
theorem ReadsAlong.termValue_eq_of_gauge {Dc : DensityCouplings N C} (ht : t.IsDensityTerm c Dc Sp) {E₀ Ec₀ : ℕ → ℝ} {κ κc : ℝ}
    (hE : ∀ (j : ℕ) (hj : j ≤ C.k), 1 ≤ j → j ≤ n → (Dc.E j hj).IsRegular G (Sp.regularPairs c j hj) (E₀ j) κ)
    (hEc : ∀ (j : ℕ) (hj : j ≤ C.k), 1 ≤ j → j ≤ n → (Dc.Ec j hj).IsRegularAlong G (Sp.derivedOver j hj) (Ec₀ j) κc)
    {Y₁ : Finset (Site C.size)} {S : Set V} {S' : Set V'} {U : V → Config N C.size} {U' : V' → Config N C.size} {r : V → Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ}
    {r' : V' → Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ} {h : V → ScaleForms N C.size} {h' : V' → ScaleForms N C.size} {F : ScaleForms N C.size} {p : t.Pending}
    (H : t.ReadsAlong c Sp Y₁ S U r h F p) (H' : t.ReadsAlong c Sp Y₁ S' U' r' h' F p) {v : V} (hv : v ∈ S) {v' : V'} (hv' : v' ∈ S')
    (hUG : ∀ μ x, U v μ x ∈ G.carrier) (hrG : ∀ x, r v x ∈ G.carrier) (hhG : ∀ i μ x, h v i μ x ∈ G.lie) (hFG : ∀ i μ x, F i μ x ∈ G.lie)
    {w : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ} (hw : ∀ x, w x ∈ G.carrier) (hU : U' v' = (U v).gauge w) (hr : r' v' = w * r v)
    (hh : ∀ i μ x, (μ, x) ∈ t.readBonds Y₁ i → h' v' i μ x = Ad (w x) (h v i μ x)) {τ : t.label.TermIdx} (hτ : τ ∈ t.action.termIdx t.label) (hY : t.action.readSupport τ ⊆ Y₁) :
    (t.action.withPieceRotation (r' v')).termValue Dc (C.spacing 0 : ℂ) c.hG (U' v') F p (h' v') τ =
      (t.action.withPieceRotation (r v)).termValue Dc (C.spacing 0 : ℂ) c.hG (U v) F p (h v) τ := by
  have hpair : ∀ X : Finset (Site C.size), PairOn.ofCurrent (C.spacing 0 : ℂ) c.hG X (U' v') = (PairOn.ofCurrent (C.spacing 0 : ℂ) c.hG X (U v)).gauge w := fun X => by
    rw [hU, PairOn.ofCurrent_gauge_of_mem_carrier _ _ _ hw]
  have hact : ∀ g : Site C.size → ℝ, weightedAction g (U' v') = weightedAction g (U v) := fun g => by
    rw [hU]
    have h1 := weightedAction_gauge g (U v) w
    exact h1
  have hreal : ∀ X : Finset (Site C.size), (PairOn.ofCurrent (C.spacing 0 : ℂ) c.hG X (U v)).IsReal G := fun X => PairOn.isReal_ofCurrent c.hG (Complex.ofReal_im _) hUG
  have hbase : ∀ (j : ℕ) (hj : j ≤ C.k) (z : (C.cells j hj).Idx) (X : Finset (C.pi j hj).Idx), X ∈ t.label.baseDomains hj z →
      X ∈ Cubes.domains (C.pi j hj).num ∧ z ∈ (C.cells j hj).pointsIn ((C.pi j hj).unionSites X) ∧ (C.pi j hj).unionSites X ⊆ t.label.Λ j := fun _ _ _ _ hX => mem_filter.1 hX
  -- the regular terms of the first family
  have hreg : ∀ (j : Fin n) (z : (C.cells (j + 1) (t.label.succ_le_k j)).Idx) (X : Finset (C.pi (j + 1) (t.label.succ_le_k j)).Idx), X ∈ t.label.baseDomains (t.label.succ_le_k j) z →
      (C.pi (j + 1) (t.label.succ_le_k j)).unionSites X ⊆ Y₁ →
        Dc.E (j + 1) (t.label.succ_le_k j) X (PairOn.ofCurrent (C.spacing 0 : ℂ) c.hG ((C.pi (j + 1) (t.label.succ_le_k j)).unionSites X) (U' v')) z =
          Dc.E (j + 1) (t.label.succ_le_k j) X (PairOn.ofCurrent (C.spacing 0 : ℂ) c.hG ((C.pi (j + 1) (t.label.succ_le_k j)).unionSites X) (U v)) z := fun j z X hX hXY => by
    obtain ⟨hd, hz, hΛ⟩ := hbase (j + 1) (t.label.succ_le_k j) z X hX
    rw [hpair]
    exact (hE (j + 1) (t.label.succ_le_k j) (Nat.succ_pos _) j.isLt).gauge_invariant X hd z hz _ (H.regular (j + 1) (t.label.succ_le_k j) (Nat.succ_pos _) j.isLt X hd hΛ hXY v hv) w hw
  rcases τ with ⟨j, b⟩ | ⟨j, z, X⟩ | ⟨j, z, X⟩ | ⟨j, z⟩ | ⟨j, X⟩ | ⟨j, X⟩
  · -- a cell term
    change (t.action.withPieceRotation (r' v')).cellTerm Dc t.label (C.spacing 0 : ℂ) c.hG (t.label.succ_le_k j) b (U' v') =
      (t.action.withPieceRotation (r v)).cellTerm Dc t.label (C.spacing 0 : ℂ) c.hG (t.label.succ_le_k j) b (U v)
    unfold TermAction.cellTerm
    refine sum_congr rfl fun y hy => congrArg₂ (· - ·) ?_ (congrArg (((Dc.β (j + 1) : ℝ) : ℂ) * ·) (hact _))
    split_ifs with hi
    · exact sum_congr rfl fun X hX => congrArg (· - _)
        (hreg j y X (mem_filter.1 hX).1 ((Label.unionSites_subset_lowerCellCube (CubeGrid.mem_pointsIn.1 hy) hX).trans hY))
    · rfl
  · -- a regular term of the first family
    simp only [TermAction.termIdx, inr_mem_disjSum, inl_mem_disjSum, mem_sigma] at hτ
    exact congrArg (· - _) (hreg j z X (Label.singleDomains_subset (ℓ := t.label) j z hτ.2.2) hY)
  · -- a regular term of the second family
    simp only [TermAction.termIdx, inr_mem_disjSum, inl_mem_disjSum, mem_sigma] at hτ
    obtain ⟨hd, hz, hΛ⟩ := hbase (j + 1) (t.label.succ_le_k j) z X hτ.2.2
    obtain ⟨U₀, hU₀⟩ := H.derived (j + 1) (t.label.succ_le_k j) (Nat.succ_pos _) j.isLt X hd hΛ hY
    obtain ⟨U₁, hU₁⟩ := H'.derived (j + 1) (t.label.succ_le_k j) (Nat.succ_pos _) j.isLt X hd hΛ hY
    have h2 := hU₁ v' hv'
    rw [hpair] at h2
    refine congrArg (· - _) ?_
    rw [hpair]
    exact (hEc (j + 1) (t.label.succ_le_k j) (Nat.succ_pos _) j.isLt).gauge_invariant X hd z hz _ ⟨U₀, hU₀ v hv⟩ (hreal _) w hw ⟨U₁, h2⟩
  · -- the action of a coupling
    exact congrArg (fun a : ℂ => -(((if (j : ℕ) + 1 = n then Dc.β (j + 1) + Dc.βc (j + 1) else Dc.βc (j + 1) : ℝ) : ℂ) * a))
      (hact (t.action.cutoff (j + 1) * (C.cells (j + 1) (t.label.succ_le_k j)).hat z))
  · -- an `𝐑`-term
    simp only [TermAction.termIdx, inr_mem_disjSum, inl_mem_disjSum, mem_sigma] at hτ
    have h1 : t.rFamily j X (PairOn.ofCurrent (C.spacing 0 : ℂ) c.hG ((t.rFamily j).sites X) (U' v')) = t.rFamily j X (PairOn.ofCurrent (C.spacing 0 : ℂ) c.hG ((t.rFamily j).sites X) (U v)) := by
      rw [hpair]
      exact (ht.rTerm j).gauge_invariant X (TermAction.mem_rDomains.1 hτ.2).1 _ (H.rTerm j X hτ.2 hY v hv) (hreal _) w hw
    exact congrArg (· - t.rFamily j X (PairOn.ofCurrent (C.spacing 0 : ℂ) c.hG ((t.rFamily j).sites X) 1)) h1
  · -- a boundary term
    simp only [TermAction.termIdx, inr_mem_disjSum, mem_sigma] at hτ
    obtain ⟨ρ, hB, -⟩ := ht.boundary j
    have hm := H.boundary j X hτ.2 hY v hv
    have hm' := H'.boundary j X hτ.2 hY v' hv'
    rw [hpair, hr] at hm'
    obtain ⟨hd, he⟩ := hB.toIsBoundaryShape.boundary_local X hτ.2 F p ((PairOn.ofCurrent (C.spacing 0 : ℂ) c.hG ((t.bFamily j).support X) (U v)).gauge w) (w * r v)
      (fun i : Fin (j + 1) => h' v' (i + 1)) (adForms w fun i : Fin (j + 1) => h v (i + 1)) fun i μ x hx => hh (i + 1) μ x ⟨hx.1, hY hx.2.1, hY hx.2.2⟩
    have h1 := hB.toIsBoundaryShape.gauge_invariant X hτ.2 F p _ hm ⟨hreal _, hFG, hrG, fun i => hhG (i + 1)⟩ w hw (hd.1 hm')
    have h2 : t.bFamily j X (PairOn.ofCurrent (C.spacing 0 : ℂ) c.hG ((t.bFamily j).support X) (U' v')) F p (r' v') (fun i : Fin (j + 1) => h' v' (i + 1)) =
        t.bFamily j X (PairOn.ofCurrent (C.spacing 0 : ℂ) c.hG ((t.bFamily j).support X) (U v)) F p (r v) (fun i : Fin (j + 1) => h v (i + 1)) := by
      rw [hpair, hr]
      exact he.trans h1
    simp only [TermAction.termValue, TermAction.withPieceRotation, mul_one]
    exact h2

end CoreTerm

end CoreLean.WilsonLoop

end
