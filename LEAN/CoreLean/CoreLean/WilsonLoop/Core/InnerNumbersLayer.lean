module

public import CoreLean.WilsonLoop.Core.ExplicitChangeField
public import CoreLean.WilsonLoop.Core.ExplicitRestrict
public import CoreLean.WilsonLoop.Core.GluedFamilyPair
public import CoreLean.WilsonLoop.Core.ProductForm

/-!
# The change of unit in the annulus

Core `prop:membership-chain`(b). First read the original bounds in the unit
of the old layer. After changing the gauge field and adding the excess, use
the same comparison of units to pass to the layers of the term.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SeqDom SequenceAverages SequenceOperators RetainedSmallField RetainedVariational
  PairConcrete LatticePaths RetainedGauge Transports GridMaps PairTerms Blocks LatticeKappa

variable {C : CubeSystem} {he : C.eM ≤ C.mT} {R : ℕ} [NeZero R]
  {D : DomainSeq C.toScales C.eM he R} {N : ℕ} [NeZero N] {G : GaugeGroup N}
  {X : Finset (Site C.size)} {h j n : ℕ} {β CJ : ℝ} {d d' r₀ r₁ ρ₀ ρ₁ : ℕ → ℝ}

/-- The two product inequalities at a site suffice for all the bounds in
`prop:membership-chain`(b), including both Hölder quotients and the third form. -/
theorem ExplicitConditions.thirdZoneRestrict
    {Ω Ω' : ℕ → Set (Tor (ellT D.toSeqDom.L D.toSeqDom.mT))}
    {Y : Set (Tor (ellT D.toSeqDom.L D.toSeqDom.mT))}
    {W U : Config N (SequenceAverages.N0 D.toSeqDom)}
    {J A p : Form1 N (SequenceAverages.N0 D.toSeqDom)}
    {K : Form2 N (SequenceAverages.N0 D.toSeqDom)} {ψ : Form0 N (SequenceAverages.N0 D.toSeqDom)}
    (hq : ExplicitConditions D.toSeqDom G β Ω n Y d r₀ r₁ CJ W J U A K ψ p)
    (hβ : 0 ≤ β) (hΩ : Ω 0 = Set.univ) (hJ : 0 ≤ CJ) (hX : C.toTorus X ⊆ Y)
    (hl : ∀ x ∈ X, ∀ i m, InLayer D.toSeqDom Ω' j i (x.cast D.size_eq_N0) →
      InLayer D.toSeqDom Ω n m (x.cast D.size_eq_N0) → i ≤ m ∧
        C.spacing i / C.spacing m * (d m * r₀ m) ≤ d' i * ρ₀ i ∧
        C.spacing i / C.spacing m * (d m * r₁ m) ≤ d' i * ρ₁ i) :
    ExplicitConditions D.toSeqDom G β Ω' j (C.toTorus X) d' ρ₀ ρ₁ CJ W J U A K ψ p := by
  have step {u v : ℕ → ℝ} (hv : ∀ x ∈ X, ∀ i m,
      InLayer D.toSeqDom Ω' j i (x.cast D.size_eq_N0) →
      InLayer D.toSeqDom Ω n m (x.cast D.size_eq_N0) →
      C.spacing i / C.spacing m * u m ≤ v i) :
      LayerLe (S := D.toSeqDom) Ω Ω' n j (C.toTorus X) u v := by
    intro x hx i m hi hm
    obtain ⟨x, rfl⟩ := Site.cast_surjective D.size_eq_N0 x
    have hx' := D.ef_cast_mem_toTorus_iff.1 hx
    have h := (hl x hx' i m hi hm).1
    refine ⟨h, ?_⟩
    intro k hk T hT ht
    rw [D.sp_toSeqDom] at ht ⊢
    have hp := C.spacing_pos m
    have hh := (div_pos (C.spacing_pos i) hp).le
    have hd := (div_le_one hp).2 (C.spacing_monotone h)
    calc
      _ = (C.spacing i / C.spacing m) ^ k * (C.spacing m ^ k * T) := by
        rw [← mul_assoc, ← mul_pow, div_mul_cancel₀ _ hp.ne']
      _ ≤ C.spacing i / C.spacing m * u m := mul_le_mul
        (pow_le_of_le_one hh hd (by omega)) ht (mul_nonneg (pow_pos hp k).le hT) hh
      _ ≤ _ := hv x hx' i m hi hm
  refine hq.restrict hβ hΩ hX (step fun x hx i m hi hm ↦ (hl x hx i m hi hm).2.1)
    (step fun x hx i m hi hm ↦ (hl x hx i m hi hm).2.2) (step ?_)
  intro x hx i m hi hm
  simp only [← mul_div_assoc]
  exact div_le_div_of_nonneg_right (hl x hx i m hi hm).2.1 hJ

omit [NeZero N] in
/-- The field comparison in the single unit of `prop:third-pair`(iii)
gives all clauses of the change of gauge field on the annulus. -/
theorem thirdZoneFieldSize (D : DomainSeq C.toScales C.eM he R)
    {U : Config N C.size} {H : Form1 N C.size} {q : ℝ} (hq : q ∈ Set.Icc 0 (1 / 1024))
    (hb : ∀ x ∈ X, unitNorm U H (C.spacing h) x ≤ q) :
    FieldChangeSize D.toSeqDom (fun _ ↦ Set.univ) h (C.toTorus X)
      (U.cast D.size_eq_N0) (Form1.cast D.size_eq_N0 H) (fun _ _ ↦ q) := by
  have hX := D.ef_preimage_toTorus X
  refine ⟨fun _ _ _ _ ↦ hq, ?_, ?_⟩
  · intro i x hi _ μ y hy _
    obtain ⟨y,rfl⟩ := Site.cast_surjective D.size_eq_N0 y
    have hY := (mem_bondsIn.1 ((cast_mem_bondsOf_fineSet_iff hX).1 hy)).1
    rw [D.sp_toSeqDom, Form1.cast_apply_cast]
    exact (mul_le_mul_of_nonneg_right (C.spacing_monotone hi.le) (norm_nonneg _)).trans
      ((mul_norm_le_unitNorm (C.spacing_pos h).le μ).trans (hb y hY))
  · intro i x hi μ ν hp
    obtain ⟨x,rfl⟩ := Site.cast_surjective D.size_eq_N0 x
    have hx := (plaqCorners_subset_iff.1 ((plaqIn_fineSet_cast_iff hX).1 hp)).1
    rw [D.sp_toSeqDom, D.aC_toSeqDom, gradU, Dfw_cast]
    exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (C.spacing_pos i).le
      (C.spacing_monotone hi.le) 2) (norm_nonneg _)).trans
      ((sq_mul_norm_gradU_le_unitNorm (C.spacing_pos h).le (μ,ν)).trans (hb x hx))

omit [NeZero N] in
/-- Before shrinking the domain, use (E3) on a two-step neighbourhood
to bound the whole outer form required by the transition. -/
theorem unitNorm_thirdZone (D : DomainSeq C.toScales C.eM he R)
    {W U : Config N C.size} {J A : Form1 N C.size}
    {K : Form2 N (SequenceAverages.N0 D.toSeqDom)} {ψ : Form0 N (SequenceAverages.N0 D.toSeqDom)}
    {p : Form1 N (SequenceAverages.N0 D.toSeqDom)}
    (hq : ExplicitConditions D.toSeqDom G β (fun _ ↦ Set.univ) h (C.toTorus X) d r₀ r₁ CJ
      (W.cast D.size_eq_N0) (Form1.cast D.size_eq_N0 J) (U.cast D.size_eq_N0)
      (Form1.cast D.size_eq_N0 A) K ψ p)
    {x : Site C.size} (hx : ∀ μ ν, plaqCorners x μ ν ⊆ X) :
    unitNorm U A (C.spacing h) x ≤ 2 * (d h * r₁ h) := by
  have hX := D.ef_preimage_toTorus X
  have hy : InLayer D.toSeqDom (fun _ ↦ Set.univ) h h (x.cast D.size_eq_N0) :=
    ⟨le_rfl, Set.mem_univ _, fun hl ↦ absurd hl (lt_irrefl _)⟩
  have h₁ (μ : Fin 4) : C.spacing h * ‖A μ x‖ ≤ d h * r₁ h := by
    have hB := plaqCorners_subset_iff.1 (hx μ μ)
    have hb : (μ,x) ∈ bondsIn X := mem_bondsIn.2 ⟨hB.1, hB.2.1⟩
    have hv := hq.form_sup h _ hy μ ((cast_mem_bondsOf_fineSet_iff hX).2 hb)
    rwa [D.sp_toSeqDom, Form1.cast_apply_cast] at hv
  have hp := (mul_nonneg (C.spacing_pos h).le (norm_nonneg _)).trans (h₁ 0)
  rw [two_mul]
  refine unitNorm_le_add (C.spacing_pos h).le hp hp h₁ ?_
  rintro ⟨μ,ν⟩
  have hv := hq.form_grad h _ hy μ ν ((plaqIn_fineSet_cast_iff hX).2 (hx μ ν))
  rwa [D.sp_toSeqDom, D.aC_toSeqDom, gradU, Dfw_cast] at hv

end CoreLean.WilsonLoop
