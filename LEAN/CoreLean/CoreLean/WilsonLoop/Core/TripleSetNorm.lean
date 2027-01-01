module

public import CoreLean.KindsSources

/-!
# The norms of a source in divergence form on a set, by components

The norm `‖(K, ψ, p)‖_{β,1}` of a source on a set `Y` takes the supremum over the components of `K`
and `p` on the same set.  A component may be controlled on a larger set of its own: the component
`K_{μν}` at the plaquettes `p_{μν}` of a region, and `p_μ` at its interior bonds.

## Main statements

* `retainedTripleSetHolder_le_of_components`, `retainedTripleSetValue_le_of_components`: the norms
  on `Y` from the norms of the components on sets which contain `Y`.
* `retainedTripleSetHolder_zero` and `retainedTripleSetValue_zero` show that both terms vanish
  on the zero field.
* `retainedTripleSetSourceNorm_two_form` reduces the norm of `(K, 0, 0)` to the Hölder norm
  of the components of `K` at scaling degree `-2`.
* `retainedTripleSetHolder_mono`, `retainedTripleSetValue_mono`, `retainedTripleSetSourceNorm_mono`:
  the norms grow with the set.

## References

* Core `eq:divergence-source-norm`, `def:local-divergence-form`.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

namespace CoreLean.WalkLocal

open Lattices SequenceIndex SequenceAverages

variable {N : ℕ} {S : SeqDom} {ι : Type} {Y : Set (Tor (ellT S.L S.mT))}
  {Y' : ι → Set (Tor (ellT S.L S.mT))} {V : Config N (SequenceAverages.N0 S)} {w : Bp S → ℝ}
  {β σ C : ℝ} {f : ι → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ}

/-- **The Hölder norm on `Y` from those of the components**, each on a set which contains the sites
of `Y`.  The factor `2` is for the supremum and the Hölder quotient at different components. -/
theorem retainedTripleSetHolder_le_of_components (hw : ∀ y, 0 ≤ w y) (hC : 0 ≤ C)
    (hY : ∀ i z, S.ef z ∈ Y → S.ef z ∈ Y' i)
    (h : ∀ i, retainedTripleSetHolder (Y' i) V w β σ (fun _ : Unit ↦ f i) ≤ C) :
    retainedTripleSetHolder Y V w β σ f ≤ 2 * C := by
  refine Real.iSup_le (fun y ↦ ?_) (by positivity)
  dsimp only
  have ha : 0 < a0 S * aB S y := mul_pos (a0_pos S) (aB_pos S y)
  set W := w y * (a0 S * aB S y) ^ (-σ)
  have hW : 0 ≤ W := mul_nonneg (hw y) (Real.rpow_nonneg ha.le _)
  have hi (i : ι) := (le_ciSup (Set.finite_range _).bddAbove y).trans (h i)
  dsimp only at hi
  rcases hW.eq_or_lt with h0 | h0
  · rw [← h0, zero_mul]
    positivity
  have hvm (i : ι) := (le_div_iff₀' h0).2 (hi i)
  have hdiv : 0 ≤ C / W := by positivity
  have key {v m : ℝ} (h₁ : v ≤ C / W) (h₂ : m ≤ C / W) : W * (v + m) ≤ 2 * C := by
    calc W * (v + m) ≤ W * (C / W + C / W) := by gcongr
      _ = 2 * C := by field_simp; ring
  refine key (Real.sSup_le ?_ hdiv) (Real.sSup_le ?_ hdiv)
  · rintro _ ⟨i, x, hx, rfl⟩
    refine (le_trans ?_ (le_add_of_nonneg_right (Real.sSup_nonneg ?_))).trans (hvm i)
    · refine le_csSup (Set.Finite.bddAbove ?_) ⟨(), x, ⟨hY i x hx.1, hx.2⟩, rfl⟩
      refine (Set.finite_range fun x ↦ ‖f i x‖).subset ?_
      rintro _ ⟨-, x, -, rfl⟩
      exact ⟨x, rfl⟩
    · rintro _ ⟨-, x, x', path, -, -, -, -, -, rfl⟩
      positivity
  · rintro _ ⟨i, x, x', path, hx, hx', hne, hd, hp, rfl⟩
    refine (le_trans ?_ (le_add_of_nonneg_left (Real.sSup_nonneg ?_))).trans (hvm i)
    · exact le_csSup (WalkFamilies.tripleModulus_bdd _ V β (fun _ : Unit ↦ f i) y)
        ⟨(), x, x', path, ⟨hY i x hx.1, hx.2⟩, ⟨hY i x' hx'.1, hx'.2⟩, hne, hd, hp, rfl⟩
    · rintro _ ⟨-, x, -, rfl⟩
      exact norm_nonneg _

/-- **The pointwise norm on `Y` from those of the components.** -/
theorem retainedTripleSetValue_le_of_components (hC : 0 ≤ C)
    (hY : ∀ i z, S.ef z ∈ Y → S.ef z ∈ Y' i)
    (h : ∀ i, retainedTripleSetValue (Y' i) w σ (fun _ : Unit ↦ f i) ≤ C) :
    retainedTripleSetValue Y w σ f ≤ C := by
  refine Real.sSup_le ?_ hC
  rintro _ ⟨i, x, hx, rfl⟩
  refine (h i).trans' (le_csSup (Set.Finite.bddAbove ?_) ⟨(), x, hY i x hx, rfl⟩)
  refine (Set.finite_range fun x ↦
    landauSiteWeight w x * vectorBlockSpacing S x ^ (-σ) * ‖f i x‖).subset ?_
  rintro _ ⟨-, x, -, rfl⟩
  exact ⟨x, rfl⟩

/-- The pointwise norm is nonnegative. -/
theorem retainedTripleSetValue_nonneg (hw : ∀ y, 0 ≤ w y) : 0 ≤ retainedTripleSetValue Y w σ f :=
  Real.sSup_nonneg <| by
    rintro _ ⟨i, x, -, rfl⟩
    exact mul_nonneg (mul_nonneg (hw _) (Real.rpow_nonneg (vectorBlockSpacing_pos S x).le _))
      (norm_nonneg _)

variable (Y V w β σ) in
/-- The Hölder norm of `0` vanishes. -/
@[simp] theorem retainedTripleSetHolder_zero :
    retainedTripleSetHolder Y V w β σ
      (fun (_ : ι) _ ↦ (0 : Matrix (Fin N) (Fin N) ℂ)) = 0 := by
  have h₁ (t : Set ℝ) (ht : ∀ r ∈ t, r = 0) : sSup t = 0 :=
    le_antisymm (Real.sSup_nonpos fun r hr ↦ (ht r hr).le)
      (Real.sSup_nonneg fun r hr ↦ (ht r hr).ge)
  refine (iSup_congr fun y ↦ ?_).trans Real.iSup_const_zero
  dsimp only
  rw [h₁ _ (by rintro _ ⟨_, _, _, rfl⟩; exact norm_zero),
    h₁ _ (by rintro _ ⟨_, _, _, _, _, _, _, _, _, rfl⟩; simp [Ad]), add_zero, mul_zero]

variable (Y w σ) in
/-- The value term of the norm in Core `eq:divergence-source-norm` vanishes on zero. -/
@[simp] theorem retainedTripleSetValue_zero :
    retainedTripleSetValue Y w σ
      (0 : ι → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ) = 0 := by
  refine le_antisymm (Real.sSup_nonpos ?_) (Real.sSup_nonneg ?_) <;>
    rintro _ ⟨i, x, _, rfl⟩ <;> simp

variable (Y V w β) in
/-- For a pure two-form source, only the first term in Core `eq:divergence-source-norm`
contributes. -/
theorem retainedTripleSetSourceNorm_two_form (K : Form2 N (SequenceAverages.N0 S)) :
    retainedTripleSetSourceNorm Y V w β (K, 0, 0) =
      retainedTripleSetHolder Y V w β (-2) (fun i : Fin 4 × Fin 4 ↦ K i.1 i.2) := by
  rw [retainedTripleSetSourceNorm, retainedTripleSetValue_zero, add_zero, add_eq_left]
  exact retainedTripleSetHolder_zero Y V w β (-2)

/-! ### Monotonicity in the set

The norms read the points of a set on the finest lattice only, so the inclusion is asked there. -/

variable {Y₂ : Set (Tor (ellT S.L S.mT))}

variable (V β σ f) in
/-- **The Hölder norm grows with the set.** -/
theorem retainedTripleSetHolder_mono [Finite ι] (hY : ∀ z, S.ef z ∈ Y → S.ef z ∈ Y₂)
    (hw : ∀ y, 0 ≤ w y) :
    retainedTripleSetHolder Y V w β σ f ≤ retainedTripleSetHolder Y₂ V w β σ f := by
  cases nonempty_fintype ι
  refine ciSup_mono (Set.finite_range _).bddAbove fun y ↦ ?_
  dsimp only
  refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_)
    (mul_nonneg (hw y) (Real.rpow_nonneg (mul_pos (a0_pos S) (aB_pos S y)).le _))
  · refine Real.sSup_le ?_ (Real.sSup_nonneg ?_)
    · rintro _ ⟨i, x, hx, rfl⟩
      refine le_csSup (Set.Finite.bddAbove ?_) ⟨i, x, ⟨hY x hx.1, hx.2⟩, rfl⟩
      refine (Set.finite_range fun q : ι × Site (SequenceAverages.N0 S) ↦ ‖f q.1 q.2‖).subset ?_
      rintro _ ⟨i, x, -, rfl⟩
      exact ⟨(i, x), rfl⟩
    · rintro _ ⟨i, x, -, rfl⟩
      exact norm_nonneg _
  · refine Real.sSup_le ?_ (Real.sSup_nonneg ?_)
    · rintro _ ⟨i, x, x', path, hx, hx', hne, hd, hp, rfl⟩
      exact le_csSup (WalkFamilies.tripleModulus_bdd _ V β f y)
        ⟨i, x, x', path, ⟨hY x hx.1, hx.2⟩, ⟨hY x' hx'.1, hx'.2⟩, hne, hd, hp, rfl⟩
    · rintro _ ⟨i, x, x', path, -, -, -, -, -, rfl⟩
      positivity

variable (σ f) in
/-- **The pointwise norm grows with the set.** -/
theorem retainedTripleSetValue_mono [Finite ι] (hY : ∀ z, S.ef z ∈ Y → S.ef z ∈ Y₂)
    (hw : ∀ y, 0 ≤ w y) :
    retainedTripleSetValue Y w σ f ≤ retainedTripleSetValue Y₂ w σ f := by
  have h₀ (i : ι) (x : Site (SequenceAverages.N0 S)) :
      0 ≤ landauSiteWeight w x * vectorBlockSpacing S x ^ (-σ) * ‖f i x‖ :=
    mul_nonneg (mul_nonneg (hw _) (Real.rpow_nonneg (vectorBlockSpacing_pos S x).le _))
      (norm_nonneg _)
  refine Real.sSup_le ?_ (Real.sSup_nonneg ?_)
  · rintro _ ⟨i, x, hx, rfl⟩
    refine le_csSup (Set.Finite.bddAbove ?_) ⟨i, x, hY x hx, rfl⟩
    refine (Set.finite_range fun q : ι × Site (SequenceAverages.N0 S) ↦
      landauSiteWeight w q.2 * vectorBlockSpacing S q.2 ^ (-σ) * ‖f q.1 q.2‖).subset ?_
    rintro _ ⟨i, x, -, rfl⟩
    exact ⟨(i, x), rfl⟩
  · rintro _ ⟨i, x, -, rfl⟩
    exact h₀ i x

/-- **The norm `‖(K, ψ, p)‖_{β,1}` of a source grows with the set** (Core
`eq:divergence-source-norm`). -/
theorem retainedTripleSetSourceNorm_mono (hY : ∀ z, S.ef z ∈ Y → S.ef z ∈ Y₂)
    (V : Config N (SequenceAverages.N0 S))
    (hw : ∀ y, 0 ≤ w y) (β : ℝ)
    (𝔰 : Form2 N (SequenceAverages.N0 S) × Form0 N (SequenceAverages.N0 S) ×
      Form1 N (SequenceAverages.N0 S)) :
    retainedTripleSetSourceNorm Y V w β 𝔰 ≤ retainedTripleSetSourceNorm Y₂ V w β 𝔰 :=
  add_le_add (add_le_add (retainedTripleSetHolder_mono V β _ _ hY hw)
    (retainedTripleSetHolder_mono V β _ _ hY hw)) (retainedTripleSetValue_mono _ _ hY hw)

end CoreLean.WalkLocal
