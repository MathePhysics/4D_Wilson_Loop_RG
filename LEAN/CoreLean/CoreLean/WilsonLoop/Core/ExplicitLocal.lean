module

public import CoreLean.WilsonLoop.Core.GluedPair

/-!
# The explicit conditions near every site

Core, `def:evaluation-pairs`, `prop:membership-chain`: the explicit conditions at a site of the layer `i` read the pair within the distance `a_i` only. They hold therefore on a set, if near every site they
hold on a set and with factors which may depend on the site.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open PairConcrete Blocks Lattices SeqDom RetainedVariational

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {C : CubeSystem} {hD₀ : C.eM ≤ C.mT} {R₀ : ℕ} [NeZero R₀]

omit [NeZero N] in
private theorem cast_offDiag {n n' : ℕ} (e : n = n') (F : SecondEntryForms N n) : F.offDiag.cast e = (F.cast e).offDiag := by
  subst e
  rfl

omit [NeZero R₀] in
/-- The explicit conditions do not read the diagonal of the second form. -/
theorem ExplicitConditions.of_offDiag {S : SeqDom} {β CJ : ℝ} {d ρ₀ ρ₁ : ℕ → ℝ} {j : ℕ} {Ω : ℕ → Set (Tor (ellT S.L S.mT))} {X : Set (Tor (ellT S.L S.mT))}
    {W U : Config N (SequenceAverages.N0 S)} {J A : Form1 N (SequenceAverages.N0 S)} {F : SecondEntryForms N (SequenceAverages.N0 S)}
    (h : ExplicitConditions S G β Ω j X d ρ₀ ρ₁ CJ W J U A F.offDiag.K F.offDiag.ψ F.offDiag.p) : ExplicitConditions S G β Ω j X d ρ₀ ρ₁ CJ W J U A F.K F.ψ F.p :=
  { h with
    K_mem := fun μ ν x hne hp ↦ by rw [← SecondEntryForms.offDiag_K_of_ne F hne]; exact h.K_mem μ ν x hne hp
    K_skew := fun μ ν x hne hp ↦ by rw [← SecondEntryForms.offDiag_K_of_ne F hne, ← SecondEntryForms.offDiag_K_of_ne F hne.symm]; exact h.K_skew μ ν x hne hp
    second := fun μ x hx ↦ by rw [← SecondEntryForms.Ds2_offDiag F (aC S) U]; exact h.second μ x hx
    K_sup := fun i x hi μ ν hne hp ↦ by rw [← SecondEntryForms.offDiag_K_of_ne F hne]; exact h.K_sup i x hi μ ν hne hp
    K_holder := fun i x hi μ ν x' γ hne hb hx hd hγ ↦ by
      rw [← SecondEntryForms.offDiag_K_of_ne F hne, ← SecondEntryForms.offDiag_K_of_ne F hne]
      exact h.K_holder i x hi μ ν x' γ hne hb hx hd hγ }

/-- **The explicit conditions from those near every site** (Core, `prop:membership-chain`). Near a site `x` of the layer `i` let them hold on a set `Y` which contains the sites of `X` within the distance
`a_i + 2a_0`, with factors `d'` with `d'_i ≤ d_i`. Then they hold on `X` with the factors `d`. -/
theorem ExplicitConditions.of_near (D₀ : DomainSeq C.toScales C.eM hD₀ R₀) {β CJ : ℝ} {d ρ₀ ρ₁ : ℕ → ℝ} {j : ℕ} {Ω : ℕ → Finset (Site C.size)} {X : Finset (Site C.size)} {W U : Config N C.size}
    {J A : Form1 N C.size} {F : SecondEntryForms N C.size} (hΩ : Ω 0 = Finset.univ) (hρ₀ : ∀ i, 0 ≤ ρ₀ i) (hρ₁ : ∀ i, 0 ≤ ρ₁ i) (hCJ : 0 < CJ) (hU : ∀ μ x, U μ x ∈ G.carrier)
    (hW : ∀ μ x, W μ x ∈ G.complexified)
    (h : ∀ x ∈ X, ∀ i ≤ j, x ∈ layerOf Ω j X i → ∃ (Y : Finset (Site C.size)) (d' : ℕ → ℝ), (∀ y ∈ X, y ∈ siteNbhd {x} (C.L ^ i + 2) → y ∈ Y) ∧ (∀ l ≤ j, 0 ≤ d' l) ∧ d' i ≤ d i ∧
      ExplicitConditions D₀.toSeqDom G β (fun l ↦ C.toTorus (Ω l)) j (C.toTorus Y) d' ρ₀ ρ₁ CJ (W.cast D₀.size_eq_N0) (Form1.cast D₀.size_eq_N0 J) (U.cast D₀.size_eq_N0) (Form1.cast D₀.size_eq_N0 A)
        (F.cast D₀.size_eq_N0).K (F.cast D₀.size_eq_N0).ψ (F.cast D₀.size_eq_N0).p) :
    ExplicitConditions D₀.toSeqDom G β (fun l ↦ C.toTorus (Ω l)) j (C.toTorus X) d ρ₀ ρ₁ CJ (W.cast D₀.size_eq_N0) (Form1.cast D₀.size_eq_N0 J) (U.cast D₀.size_eq_N0) (Form1.cast D₀.size_eq_N0 A)
      (F.cast D₀.size_eq_N0).K (F.cast D₀.size_eq_N0).ψ (F.cast D₀.size_eq_N0).p := by
  apply ExplicitConditions.of_offDiag (F := F.cast D₀.size_eq_N0)
  rw [← cast_offDiag D₀.size_eq_N0 F]
  refine ExplicitConditions.of_siteConditions (X := X) (Ω := Ω) (d := d) (ρ₀ := ρ₀) (ρ₁ := ρ₁) (CJ := CJ) (F := F.offDiag) D₀ hU hW (fun x hx i hi hl ↦ ?_) hΩ
  obtain ⟨Y, d', hY, hd', hle, hq⟩ := h x hx i hi hl
  have hxY : x ∈ Y := hY x hx (subset_siteNbhd _ _ (Finset.mem_singleton_self x))
  have k := SiteConditions.of_explicitConditions (X := Y) (Ω := Ω) (d := d') (ρ₀ := ρ₀) (ρ₁ := ρ₁) (CJ := CJ) (F := F) D₀ (fun l hl' ↦ mul_nonneg (hd' l hl') (div_nonneg (hρ₀ l) hCJ.le)) hq hxY hi
    (mem_layerOf_of_mem hl hxY)
  exact (k.of_local hY).mono (mul_le_mul_of_nonneg_right hle (hρ₀ i)) (mul_le_mul_of_nonneg_right hle (hρ₁ i)) (mul_le_mul_of_nonneg_right hle (div_nonneg (hρ₀ i) hCJ.le))

end CoreLean.WilsonLoop

end
