module

public import CoreLean.WilsonLoop.Core.DerivedTermRead
public import CoreLean.WilsonLoop.Core.FamilyDataLattice
public import CoreLean.WilsonLoop.Core.TermValueAnalytic
public import CoreLean.WilsonLoop.Core.JoinedUsers

/-!
# A family over one gauge field which the old terms read

Core, `prop:chain-membership`(ii), (iii), `def:term-pieces`(iii): a holomorphic family of configurations with their rotations and boundary fields, each member of which is read by the terms of a fresh
density through pairs over one gauge field, has its pairs in the domains of the terms. The values of the terms along the family are therefore holomorphic (`CoreTerm.ReadsAlong.analyticOnNhd_termValue`).

* `StepFrame.IsReadRotation`: the bounds on a rotation and a boundary field for a boundary term.
* `StepFrame.ReadsOldTerms.mem_boundaryDomain`: a boundary term is defined at a configuration which it reads, on the lattice of the label.
* `StepFrame.readsAlong_of_reads`: the family.
-/

@[expose] public section

open scoped Classical Matrix Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices Blocks SeqDom SequenceAverages SequenceIndex WalkBridge WalkLocal MultiscaleAverages RetainedGauge RetainedUnit RetainedVariational PairConcrete WalkFamilies
open Cubes CubeGrid CoreTerm

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {C : CubeSystem} {n : ℕ}

namespace StepFrame

variable (Φ : StepFrame C G)

/-- The margin with which a boundary term of the scale `j` of a density of the order `n` is defined: `1` for the terms of the last step, `7/8` for the older ones (Core, `def:other-terms`(ii)). -/
def readMargin (n j : ℕ) : ℝ := if j = n then 1 else 7 / 8

/-- **The rotation and the boundary field are admissible for the boundary term** of the scale `j + 1` and the domain `X` with the margin of its scale (Core, `def:other-terms`(ii), `eq:rotation-bound`,
`eq:anchor-rotation`, `eq:boundary-field-bound`): the rotation is `1` off the support of the label and close to `1` at the anchors of the relic regions near `X`. -/
structure IsReadRotation (t : CoreTerm C G n) (j : Fin n) (X : Finset (C.pi (j + 1) (t.label.succ_le_k j)).Idx) (r : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ) (h : Fin (j + 1) → Form1 N C.size) :
    Prop where
  off : ∀ x ∉ t.label.support, r x = 1
  rotation : IsRotation G (t.label.rotationLayers (j + 1) (t.label.succ_le_k j)) ⟨Φ.c.rotationRadius, readMargin n (j + 1), Φ.c.boundaryFieldRadius⟩ (j + 1) ((t.bFamily j).support X ∩ t.label.support) r
  anchor : ∀ q ∈ t.label.nearRelics (j + 1) ((C.pi (j + 1) (t.label.succ_le_k j)).unionSites (Cubes.enlargeIter (t.bFamily j).width X)), ∀ y ∈ C.relicAnchors q, y ∈ t.label.support →
    AnchorBound (r y) (readMargin n (j + 1) * (C.anchorConst * Φ.c.collection.ρ₂ q.1) * 2⁻¹ ^ (j + 1 - q.1))
  field : IsBoundaryField G ⟨Φ.c.rotationRadius, readMargin n (j + 1), Φ.c.boundaryFieldRadius⟩ (j + 1)
    (((t.label.boundaryGeometry (j + 1) (t.label.succ_le_k j)).cut t.label.support).boundaryBondsIn t.formation.boundaryBonds ((t.bFamily j).support X ∩ t.label.support)) h

variable {Φ}

/-- **A boundary term of a fresh density is defined at a configuration which it reads**, on the lattice of the label (`prop:chain-membership`(ii)). -/
theorem ReadsOldTerms.mem_boundaryDomain {t : CoreTerm C G (n + 1)} {hn : n + 1 ≤ Φ.D₀.toSeqDom.k} {Y₁ : Finset (Site C.size)} {R : Config N C.size} (h : Φ.ReadsOldTerms t hn Y₁ R)
    (hθ : ∀ m, 0 ≤ Φ.θmv m) {Dc : DensityCouplings N C} (ht : t.IsDensityTerm Φ.c Dc Φ.Sp)
    (hold : t.IsDefinedOnMoves Φ.c Φ.D₀ hn Φ.Q₀ Φ.ρ Φ.roots Φ.Da Φ.θmv Φ.τr (Φ.fluct t.formation)) (hlast : t.IsDefinedLast Φ.c Φ.D₀ hn Φ.Q₀ Φ.ρ Φ.roots Φ.τr (Φ.fluct t.formation))
    (hrel : ∀ q ∈ t.label.relics, q.1 ≤ n) {j : Fin (n + 1)} {X : Finset (C.pi (j + 1) (t.label.succ_le_k j)).Idx} (hX : X ∈ t.label.boundaryDomains j)
    (hY : (t.bFamily j).support X ∩ t.label.support ⊆ Y₁) {F : ScaleForms N C.size} (hF : (fun l => Form1.cast Φ.D₀.size_eq_N0 (F l)) ∈ Φ.fluct t.formation) (hFG : ∀ l μ x, F l μ x ∈ G.lie)
    (p : t.Pending) {r : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ} {b : Fin (j + 1) → Form1 N C.size} (hr : Φ.IsReadRotation t j X r b) :
    (PairOn.ofCurrent (C.spacing 0 : ℂ) Φ.c.hG ((t.bFamily j).support X) R, r, b) ∈ (t.bFamily j).domain X F p := by
  obtain ⟨i, hidef⟩ : ∃ i : FinerIdx (S := Φ.D₀.toSeqDom) hn ⊕ {r // r ∈ t.label.relics}, i = .inl ⟨j.succ, X⟩ := ⟨_, rfl⟩
  have hi : i ∈ TermAction.bdSet t.label Φ.D₀ hn := by
    rw [hidef]
    exact Finset.inl_mem_disjSum.2 (Finset.mem_sigma.2 ⟨Finset.mem_univ _, hX⟩)
  subst hidef
  obtain ⟨lam, hlam, hlam₁, H⟩ := h.mem_boundary hθ hold hlast hrel hi hY
  have hl : readMargin (n + 1) (j + 1) ≤ lam := by
    unfold readMargin
    split_ifs with hj
    · exact (hlam₁ hj).ge
    · rcases hlam with e | e <;> rw [e] <;> norm_num
  have hl₀ : 0 < readMargin (n + 1) (j + 1) := by
    unfold readMargin
    split_ifs <;> norm_num
  obtain ⟨ρ, hB, -, -, e1, e2⟩ := ht.boundary j
  have hv := hB.toIsBoundaryShape.radii_valid
  have h1 : ∀ i, 1 ≤ i → i ≤ (j : ℕ) + 1 → 0 ≤ Φ.c.rotationRadius i := fun i h1 h2 => e1 ▸ (hv.rotation_mem i h1 h2).1.le
  have h2 : ∀ i, 1 ≤ i → i ≤ (j : ℕ) + 1 → 0 ≤ Φ.c.boundaryFieldRadius i := fun i h1 h2 => e2 ▸ (hv.field_mem i h1 h2).1.le
  have hXX : SameCubes (π := C.pi (j + 1) (t.label.succ_le_k j)) Φ.D₀.size_eq_N0 (stepGrid Φ.D₀.toSeqDom (t.label.succ_le_k j)) X X := TermAction.sameCubes_grid Φ.D₀ hn ⟨j.succ, X⟩
  have hm := H (fun l => Form1.cast Φ.D₀.size_eq_N0 (F l)) hF (fun l μ x => by rw [Form1.cast_apply_eq]; exact hFG l μ (x.cast Φ.D₀.size_eq_N0.symm)) p (fun x => r (x.cast Φ.D₀.size_eq_N0.symm)) (fun i => Form1.cast Φ.D₀.size_eq_N0 (b i))
    (BoundaryFamily.isRotation_castGrid_cut (B := t.bFamily j) (W := t.label.support) Φ.D₀.size_eq_N0 (stepGrid Φ.D₀.toSeqDom (t.label.succ_le_k j)) rfl hXX (hr.rotation.mono_margin h1 hl))
    (fun q hq y hy hyW => by
      have h3 := hr.anchor q hq y hy hyW
      have h4 : 0 ≤ C.anchorConst * Φ.c.collection.ρ₂ q.1 * 2⁻¹ ^ ((j : ℕ) + 1 - q.1) := by
        have h5 := (norm_nonneg _).trans h3.1
        rw [mul_assoc] at h5
        exact nonneg_of_mul_nonneg_right h5 hl₀
      change AnchorBound (r ((y.cast Φ.D₀.size_eq_N0).cast Φ.D₀.size_eq_N0.symm)) (lam * (C.anchorConst * Φ.c.collection.ρ₂ q.1) * 2⁻¹ ^ ((j : ℕ) + 1 - q.1))
      rw [Site.cast_cast_symm]
      refine h3.mono ?_
      rw [mul_assoc, mul_assoc lam]
      exact mul_le_mul_of_nonneg_right hl h4)
    (BoundaryFamily.isBoundaryField_castGrid_cut (B := t.bFamily j) (W := t.label.support) (geo := t.label.boundaryGeometry (j + 1) (t.label.succ_le_k j)) Φ.D₀.size_eq_N0
      (stepGrid Φ.D₀.toSeqDom (t.label.succ_le_k j)) rfl hXX (hr.field.mono_margin h2 hl))
  exact ((ht.boundary_readsOn j).mem_castGrid_cut_ofCurrent hX Φ.D₀.size_eq_N0 (stepGrid Φ.D₀.toSeqDom (t.label.succ_le_k j)) rfl hXX (C.spacing 0 : ℂ) Φ.c.hG R F p hr.off b).1 hm.1

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]

/-- **A holomorphic family over one gauge field whose members are read by the terms has its pairs in their domains** (`prop:chain-membership`(ii), (iii)). -/
theorem readsAlong_of_reads (hΦ : Φ.HasClass) (hnum : StepPairNums Φ) {t : CoreTerm C G (n + 1)} {hn : n + 1 ≤ Φ.D₀.toSeqDom.k} (hθ : ∀ m, 0 ≤ Φ.θmv m) (hR24 : ∀ i ≤ n + 1, 24 ≤ C.R i)
    (hRM : 3 * (C.L : ℝ) ≤ ((27 * C.L ^ C.eM : ℕ) : ℝ)) {Dc : DensityCouplings N C} (ht : t.IsDensityTerm Φ.c Dc Φ.Sp)
    (hold : t.IsDefinedOnMoves Φ.c Φ.D₀ hn Φ.Q₀ Φ.ρ Φ.roots Φ.Da Φ.θmv Φ.τr (Φ.fluct t.formation)) (hlast : t.IsDefinedLast Φ.c Φ.D₀ hn Φ.Q₀ Φ.ρ Φ.roots Φ.τr (Φ.fluct t.formation))
    (hrel : ∀ q ∈ t.label.relics, q.1 ≤ n) (hRd : ∀ j : Fin (n + 1), (t.rFamily j).IsDefinedOnDeep Φ.D₀ Φ.Q₀ Φ.ρ Φ.roots (readSize (n + 1) (j + 1)))
    {Y₁ : Finset (Site C.size)} {S : Set V} {U : V → Config N C.size} {r : V → Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ} {h : V → ScaleForms N C.size}
    (hU : ∀ μ x, AnalyticOnNhd ℂ (fun v => (U v μ x : Matrix (Fin N) (Fin N) ℂ)) S) (hUG : ∀ v ∈ S, ∀ μ x, U v μ x ∈ G.complexified)
    (hr : ∀ x, AnalyticOnNhd ℂ (fun v => (r v x : Matrix (Fin N) (Fin N) ℂ)) S) (hrG : ∀ v ∈ S, ∀ x, r v x ∈ G.complexified) (hh : ∀ i μ x, AnalyticOnNhd ℂ (fun v => h v i μ x) S)
    (hread : ∀ v ∈ S, Φ.ReadsOldTerms t hn Y₁ (U v)) {U₀ : Config N (SequenceAverages.N0 Φ.D₀.toSeqDom)}
    (hover : ∀ v ∈ S, ∀ {j : ℕ}, j ≤ n + 1 → ∀ {X : Finset (Site C.size)}, X ⊆ Y₁ →
      ∃ P : PairData Φ.D₀.toSeqDom N, Φ.ReadsPairData t.label (readSize (n + 1) j) ∅ j X (U v) P ∧ P.U = U₀)
    (hrot : ∀ v ∈ S, ∀ j : Fin (n + 1), ∀ X ∈ t.label.boundaryDomains j, (t.bFamily j).support X ⊆ Y₁ → Φ.IsReadRotation t j X (r v) fun i => h v (i + 1))
    {F : ScaleForms N C.size} (hF : (fun l => Form1.cast Φ.D₀.size_eq_N0 (F l)) ∈ Φ.fluct t.formation) (hFG : ∀ l μ x, F l μ x ∈ G.lie) (p : t.Pending) :
    t.ReadsAlong Φ.c Φ.Sp Y₁ S U r h F p where
  config := hU
  config_mem := hUG
  rotation := hr
  rotation_mem := hrG
  field := hh
  regular j hj h1 h2 X hX hΛ hY v hv :=
    ((hread v hv).regular j h2 h1 X (Cubes.mem_domains.1 hX) hΛ hY).mem_regularPairs hΦ hnum t.formation hR24 h1 h2 hΛ (hΛ.trans (t.label.Λ_subset_support h1 h2)) (hUG v hv)
  derived j hj h1 h2 X hX hΛ hY := by
    refine ⟨U₀.cast Φ.D₀.size_eq_N0.symm, fun v hv => ?_⟩
    obtain ⟨P, hP, hPU⟩ := hover v hv h2 hY
    rw [← hPU]
    exact ReadsPairData.mem_derivedOver hΦ hnum t.formation hR24 hRM h1 h2 hΛ (hΛ.trans (t.label.Λ_subset_support h1 h2)) (hUG v hv) hP
  rTerm j X hX hY v hv := by
    obtain ⟨hd, hi, hc⟩ := TermAction.mem_rDomains.1 hX
    have hconn := Cubes.mem_domains.1 hd
    have hw : (t.rFamily j).width ≤ 3 := by rcases (ht.rTerm j).width_eq with e | e <;> exact e.le.trans (by decide)
    have hΛ : (t.rFamily j).sites X ⊆ t.label.Λ (j + 1) := t.label.unionSites_enlargeIter_subset_Λ _ (hR24 _ j.isLt) hi hw
    exact ((hread v hv).rTerm ⟨j.succ, X⟩ ((t.action.mem_rIdx t.label Φ.D₀ hn).2 ⟨hconn, Nat.succ_pos _, hi, hc⟩) hY).mem_rTerm t.formation hR24 hRM j.isLt (ht.rTerm j) (hRd j) hconn hΛ
      (hΛ.trans (t.label.Λ_subset_support (Nat.succ_pos _) j.isLt))
  boundary j X hX hY v hv := (hread v hv).mem_boundaryDomain hθ ht hold hlast hrel hX (Finset.inter_subset_left.trans hY) hF hFG p (hrot v hv j X hX hY)

end StepFrame

end CoreLean.WilsonLoop

end
