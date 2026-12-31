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

end CoreLean.WalkLocal
