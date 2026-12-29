module

public import CoreLean.GridC2b

/-!
# The second derivative of a local function of a `1`-form

A function `f` of the `1`-forms of a torus `(ℤ/n)^4` which only reads the form on a box, such as
the dimensionless forms `A ↦ B^{(j)}(U, A)(c)` of Core `def:relative-average-order`, can be read on
another torus which contains the box.  Its second derivative at `0` is then the same on both tori,
without any differentiability (`fderiv_fderiv_eq_of_agree`): the two functions are each other's
composites with the local pull-backs between the boxes (`GridMaps.fderiv2_of_comp_idem`).  This
holds for arbitrary configurations `U`, also where the logarithm of the group mean is not smooth.

## Main statements

* `GridMaps.fderiv_fderiv_eq_of_agree`: the general statement.
* `GridMaps.fderiv_fderiv_Bseq_agree`: the second derivatives at `0` of the forms `B^{(l)}` agree
  for configurations and `1`-forms which agree on the fine boxes of `Bseq_agree`.

## References

Core `def:landau-operators`(iii) (`𝖢^{(2)}`), `def:relative-average-order`,
`prop:relative-average-order`(i).
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.GridMaps

open LatticePaths MultiscaleAverages PairConcrete

variable {N n n' : ℕ} [NeZero n] [NeZero n']

/-- **The second derivative at `0` of a local function of a `1`-form** does not depend on the torus
on which the function is read: if `g(A') = f(A)` whenever the forms `A'` and `A` agree on the boxes
of the radius `R` around `y'` and `y`, then `D²g(0)(A₁', A₂') = D²f(0)(A₁, A₂)` for such forms.  No
differentiability is needed (`fderiv2_of_comp_idem`). -/
theorem fderiv_fderiv_eq_of_agree {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H] {R : ℕ}
    (hn : 2 * R < n) (hn' : 2 * R < n') {y : Site n} {y' : Site n'} {f : Form1 N n → H}
    {g : Form1 N n' → H}
    (h : ∀ A A', (∀ v : Fin 4 → ℤ, (∀ i, |v i| ≤ (R : ℤ)) → ∀ μ,
      A' μ (ofs y' v) = A μ (ofs y v)) → g A' = f A)
    {A₁ A₂ : Form1 N n} {A₁' A₂' : Form1 N n'}
    (h₁ : ∀ v : Fin 4 → ℤ, (∀ i, |v i| ≤ (R : ℤ)) → ∀ μ, A₁' μ (ofs y' v) = A₁ μ (ofs y v))
    (h₂ : ∀ v : Fin 4 → ℤ, (∀ i, |v i| ≤ (R : ℤ)) → ∀ μ, A₂' μ (ofs y' v) = A₂ μ (ofs y v)) :
    fderiv ℂ (fderiv ℂ g) 0 A₁' A₂' = fderiv ℂ (fderiv ℂ f) 0 A₁ A₂ := by
  have hz : 2 * (R : ℤ) < n := by exact_mod_cast hn
  have hz' : 2 * (R : ℤ) < n' := by exact_mod_cast hn'
  let ρ := (locPull (N := N) y y' R).toContinuousLinearMap
  let σ := (locPull (N := N) y' y R).toContinuousLinearMap
  let π := (locPull (N := N) y y R).toContinuousLinearMap
  have hρ x : ρ x = locPull y y' R x := rfl
  have hσ x : σ x = locPull y' y R x := rfl
  have hπ x : π x = locPull y y R x := rfl
  have hgρ x : g x = f (ρ x) := h _ _ fun v hv μ ↦ (locPull_ofs y y' R hz x v hv μ).symm
  have hfσ x : f x = g (σ x) := (h _ _ fun v hv μ ↦ locPull_ofs y' y R hz' x v hv μ).symm
  have hσπ x : σ (π x) = σ x := by rw [hσ, hπ, hσ, locPull_comp y' y y R hz]
  have hfπ x : f x = f (π x) := by rw [hfσ x, hfσ (π x), hσπ]
  have hQ x : σ (ρ (σ (ρ x))) = σ (ρ x) := by
    simp only [hρ, hσ]
    rw [locPull_comp y' y y' R hz, locPull_comp y' y y' R hz, locPull_comp y' y' y' R hz']
  have hP x : ρ (σ (ρ (σ x))) = ρ (σ x) := by
    simp only [hρ, hσ]
    rw [locPull_comp y y' y R hz', locPull_comp y y' y R hz', locPull_comp y y y R hz]
  have hππ x : π (π x) = π x := by
    simp only [hπ]
    rw [locPull_comp y y y R hz]
  have e₁ : ρ A₁' = π A₁ := locPull_congr y y' R h₁
  have e₂ : ρ A₂' = π A₂ := locPull_congr y y' R h₂
  rw [fderiv2_of_comp_idem f g ρ σ hgρ hfσ hQ hP, e₁, e₂]
  exact (fderiv2_of_comp_idem f f π (.id ℂ _) hfπ (fun _ ↦ rfl) hππ hππ A₁ A₂).symm

/-- **The second derivatives at `0` of the dimensionless forms `B^{(l)}` agree** for configurations
and pairs of `1`-forms which agree on the fine boxes of the radius `radL_l R` (Core
`def:landau-operators`(iii), `prop:relative-average-order`(i)), at the points of the box of the
radius `R` of the level (`Bseq_agree`). -/
theorem fderiv_fderiv_Bseq_agree (hh : ℕ) {m k m' k' : ℕ}
    (inN : (Matrix (Fin N) (Fin N) ℂ)ˣ → Prop)
    (log : (Matrix (Fin N) (Fin N) ℂ)ˣ → Matrix (Fin N) (Fin N) ℂ)
    (U : Config N (nn hh m k 0)) (U' : Config N (nn hh m' k' 0)) {l : ℕ} (hl : l ≤ k)
    (hl' : l ≤ k') (y : Site (nn hh m k l)) (y' : Site (nn hh m' k' l)) (R : ℕ)
    (hn : 2 * radL hh l R < nn hh m k 0) (hn' : 2 * radL hh l R < nn hh m' k' 0)
    (hU : AgreeOn U U' (upN hh m k l y) (upN hh m' k' l y') (radL hh l R))
    {A₁ A₂ : Form1 N (nn hh m k 0)} {A₁' A₂' : Form1 N (nn hh m' k' 0)}
    (h₁ : ∀ v : Fin 4 → ℤ, (∀ i, |v i| ≤ (radL hh l R : ℤ)) → ∀ μ,
      A₁' μ (ofs (upN hh m' k' l y') v) = A₁ μ (ofs (upN hh m k l y) v))
    (h₂ : ∀ v : Fin 4 → ℤ, (∀ i, |v i| ≤ (radL hh l R : ℤ)) → ∀ μ,
      A₂' μ (ofs (upN hh m' k' l y') v) = A₂ μ (ofs (upN hh m k l y) v))
    (a : ℂ) {v : Fin 4 → ℤ} (hv : ∀ i, |v i| ≤ (R : ℤ)) (κ : Fin 4) :
    fderiv ℂ (fderiv ℂ fun A ↦ Bseq hh m' k' inN log U' (a • A) l κ (ofs y' v)) 0 A₁' A₂' =
      fderiv ℂ (fderiv ℂ fun A ↦ Bseq hh m k inN log U (a • A) l κ (ofs y v)) 0 A₁ A₂ :=
  fderiv_fderiv_eq_of_agree hn hn' (fun A A' h ↦
    Bseq_agree hh inN log U U' (a • A) (a • A') l hl hl' y y' R hU
      (fun v hv μ ↦ congrArg (a • ·) (h v hv μ)) v hv κ) h₁ h₂

end CoreLean.GridMaps
