module

public import CoreLean.WilsonLoop.Core.StepAxialGauge
public import CoreLean.WilsonLoop.Core.StepBoundaryTerm

@[expose] public section

/-! # The boundary fields of a label in the notation of the moves

Core, `def:boundary-field`(iii) and `lem:boundary-transport`(iii). In the axial gauge the boundary field of a formation at a bond `b` of `𝖲_i` is
`(1/i) log(M^{i-1}(𝐔)(b) V^{(i-1)}_𝖸(b)⁻¹)`; the moves of the boundary terms are written with the averages on the lattice of the sequence.

* `averaged_eq_of_bondBlocks`: the two averages agree at a bond whose two blocks lie in the support of a regular field.
* `Label.Formation.boundaryFields_cast_eq`: the boundary field of a formation in the notation of the moves. -/

open Matrix Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

namespace WilsonLoop

open Cubes CubeGrid GaugeGroup GaugeGroup.LieSpace Blocks
open MultiscaleAverages Lattices SequenceIndex SequenceAverages RetainedGauge RetainedVariational SeqDom DomainSeq

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]

/-- **The averages at a bond with two blocks in the support**: the average of the lattice of the sequence is that of the label. -/
theorem averaged_eq_of_bondBlocks {r : ℝ} {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R] {D : DomainSeq S e he R} {T : SeqDom}
    (hT : T = D.toSeqDom) (e₀ : S.size = SequenceAverages.N0 T) (hr : G.IsLogRadius r) (hG : G.LieInput) {W : Finset (Site S.size)} {a : ℝ}
    (ha : 0 ≤ a) (hc : a ≤ regAvgSmallConst G r S.L) {F : GField G S.size} (hF : SupportField.restrict W F ∈ regularFields D W hG a)
    {i : ℕ} (hi : i ≤ S.k) {μ : Fin 4} {x : Site S.size} (hx : x = (S.cells i hi).centre ((S.cells i hi).cubeOf x)) {p₁ p₂ : BPt T}
    (hb : BondBlocks T i p₁ p₂ μ (crd T i (T.ef (x.cast e₀)))) (hW : ∀ z : Site S.size, z.cast e₀ ∈ twoBlocks T p₁ p₂ → z ∈ W) :
    averaged T (F.toConfig.cast e₀) i μ (crd T i (T.ef (x.cast e₀))) = (fieldAverage S hr i hi F μ ((S.cells i hi).cubeOf x) : (Matrix (Fin N) (Fin N) ℂ)ˣ) := by
  subst hT
  set y : Site (S.cellNum i) := (S.cells i hi).cubeOf x with hy
  have hef : ∀ w : Site S.size, D.toSeqDom.ef (w.cast e₀) = S.emb w := fun w => by rw [D.ef_eq_emb]; exact congrArg S.emb (Site.cast_symm_cast _ w)
  have hcrd : crd D.toSeqDom i (D.toSeqDom.ef (x.cast e₀)) = y.cast (D.cellNum_eq_nn hi) := by
    rw [hef, hx]
    exact D.crd_emb_centre hi _
  rw [hcrd] at hb ⊢
  have hbl : ∀ (y' : Site (S.cellNum i)) (w : Site S.size), (S.cells i hi).cubeOf w = y' →
      w.cast e₀ ∈ RetainedUnit.blockN D.toSeqDom i (y'.cast (D.cellNum_eq_nn hi)) := fun y' w hw => by
    change dist (D.toSeqDom.ef (w.cast e₀)) (levelPoint D.toSeqDom i (y'.cast (D.cellNum_eq_nn hi))) ≤ sp S.L S.k i / 2
    rw [hef, D.levelPoint_cast hi y']
    exact Metric.mem_closedBall.1 ((S.emb_mem_cell_centre_iff (he := by omega)).2 (CubeGrid.mem_sites.2 hw))
  have htwo : ∀ w ∈ S.bondCells hi (μ, y), w.cast e₀ ∈ twoBlocks D.toSeqDom p₁ p₂ := fun w hw => by
    rcases Scales.mem_bondCells.1 hw with h | h
    · exact Or.inl (hb.subset₁ _ (hbl y w h))
    · exact Or.inr (hb.subset₂ _ (Site.cast_add_unit (D.cellNum_eq_nn hi) y μ ▸ hbl _ w h))
  have hΩ : S.bondCells hi (μ, y) ⊆ D.Ω (i - 1) := fun w hw => by
    have key : ∀ p : BPt D.toSeqDom, p.val.1 = i + 1 ∨ p.val.1 = i → D.toSeqDom.ef (w.cast e₀) ∈ D.toSeqDom.Δy p.val → w ∈ D.Ω (i - 1) := fun p hp h =>
      D.Ω_anti (by omega : i - 1 ≤ p.val.1) (D.emb_mem_toSeqDom_Ω'.1 (hef w ▸ RetainedSmallField.Δy_subset_Ω_of_det D.toSeqDom p h))
    exact (htwo w hw).elim (key p₁ hb.order₁) (key p₂ hb.order₂)
  have hdom : F ∈ fineAvgDomainOn S hr (S.bondCells hi (μ, y)) i hi := by
    have h1 := extend_mem_fineAvgDomainOn_bondCells hr hG ha hc hF.1 F hi (μ, y) (fun w hw => hW w (htwo w hw)) hΩ
    rwa [SupportField.extend_restrict] at h1
  rw [fieldAverage_apply_eq_Mpow_LogM_of_mem_bondCells S hr hi (μ, y) hdom, ← GField.toConfig_cast]
  rfl

namespace Label.Formation

variable {C : CubeSystem} {P : BoundaryParams C G}

/-- **The boundary field of a formation in the notation of the moves**: at a configuration in the axial gauge which is regular on the support. -/
theorem boundaryFields_cast_eq {n : ℕ} {ℓ : Label C n} (f : ℓ.Formation) {T : SeqDom} (hT : T = ℓ.toDomainSeq.toSeqDom)
    (e₀ : C.size = SequenceAverages.N0 T) {F : GField G C.size} (hax : ℓ.toDomainSeq.IsAxialGauge P.𝔱 P.hr F) {W : Finset (Site C.size)} {a : ℝ}
    (ha : 0 ≤ a) (hc : a ≤ regAvgSmallConst G P.r C.L) (hF : SupportField.restrict W F ∈ regularFields ℓ.toDomainSeq W P.hG a) {i : ℕ} {μ : Fin 4}
    {x : Site C.size} (hx : (μ, x) ∈ f.boundaryBonds (i + 1)) {p₁ p₂ : BPt T} (hb : BondBlocks T i p₁ p₂ μ (crd T i (T.ef (x.cast e₀))))
    (hW : ∀ z : Site C.size, z.cast e₀ ∈ twoBlocks T p₁ p₂ → z ∈ W) :
    Form1.cast e₀ (f.boundaryFields P F (i + 1)) μ (x.cast e₀) =
      boundaryValue 1 1 (averaged T (F.toConfig.cast e₀) i μ (crd T i (T.ef (x.cast e₀)))) (f.localFields P F (i + 1) μ x) := by
  obtain ⟨m, hm, him, hxc, h1⟩ := f.boundaryFields_eq_of_isAxialGauge hax hx
  obtain rfl : i = m := Nat.succ_injective him
  have h2 : Form1.cast e₀ (f.boundaryFields P F (i + 1)) μ (x.cast e₀) = f.boundaryFields P F (i + 1) μ x :=
    Form1.cast_apply_cast e₀ _ μ x
  rw [h2, h1, averaged_eq_of_bondBlocks hT e₀ P.hr P.hG ha hc hF (Nat.le_of_succ_le hm) hxc hb hW]

end Label.Formation

end WilsonLoop

end CoreLean

end
