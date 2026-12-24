module

public import CoreLean.UFW2b
public import CoreLean.WilsonLoop.Core.UnitGaugeFormSymm
public import CoreLean.GridU1

@[expose] public section

/-! # `C̃^{(2)}` of the unit form across lattices

`C̃(·)(y, μ)` of a configuration `V` depends on the `1`-form on the box of the radius `R ≥ 7h + 2` around `y` only, and
for configurations agreeing on the boxes around `y` and `y'` the maps of the two lattices agree on agreeing forms
(`Ct_agree`). So the two maps are each other's composites with the local pull-backs between the boxes, whose round
trips are idempotent, and their second derivatives at `0` correspond (`fderiv2_of_comp_idem`): `C̃^{(2)}` at `y'` on
two forms is `C̃^{(2)}` at `y` on forms agreeing with them on the box (`Ct2bil_agree`), without any differentiability.
* `Ct2bil_agree`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace GridMaps

open LatticePaths RelativeAverage RetainedUnit

variable {N : ℕ}

section Unit

variable {n n' : ℕ} [NeZero n] [NeZero n']

/-- **`C̃^{(2)}` of agreeing configurations on agreeing `1`-forms agree**: for configurations agreeing on the boxes of
the radius `R ≥ 7h + 2` around `y` and `y'`, `2R` below the sides, and forms agreeing on these boxes. -/
lemma Ct2bil_agree {V : Config N n} {V' : Config N n'} {y : Site n} {y' : Site n'} {R : ℕ}
    (h : AgreeOn V V' y y' R) (hh : ℕ) (hR : 7 * hh + 2 ≤ R) (hRn : 2 * (R : ℤ) < (n : ℤ))
    (hRn' : 2 * (R : ℤ) < (n' : ℤ)) {a b : Form1 N n} {a' b' : Form1 N n'}
    (ha : ∀ v : Fin 4 → ℤ, (∀ i, |v i| ≤ (R : ℤ)) → ∀ μ, a' μ (ofs y' v) = a μ (ofs y v))
    (hb : ∀ v : Fin 4 → ℤ, (∀ i, |v i| ≤ (R : ℤ)) → ∀ μ, b' μ (ofs y' v) = b μ (ofs y v)) (μ : Fin 4) :
    Ct2bil V' a' b' y' μ hh = Ct2bil V a b y μ hh := by
  have hself : AgreeOn V V y y R := fun _ _ _ => rfl
  set f := fun B : Form1 N n => Ct V B y μ hh with hf
  set g := fun B : Form1 N n' => Ct V' B y' μ hh with hg
  let ρ := LinearMap.toContinuousLinearMap (locPull (N := N) y y' R)
  let σ := LinearMap.toContinuousLinearMap (locPull (N := N) y' y R)
  let π := LinearMap.toContinuousLinearMap (locPull (N := N) y y R)
  have hρ : ∀ x, ρ x = locPull y y' R x := fun _ => rfl
  have hσ : ∀ x, σ x = locPull y' y R x := fun _ => rfl
  have hπ : ∀ x, π x = locPull y y R x := fun _ => rfl
  have hgρ : ∀ x, g x = f (ρ x) := fun x =>
    Ct_agree h hh hR hRn hRn' (B := ρ x) (B' := x) (fun v hv ν => by
      rw [hρ]
      exact (locPull_ofs y y' R hRn x v hv ν).symm) μ
  have hfσ : ∀ x, f x = g (σ x) := fun x =>
    (Ct_agree h hh hR hRn hRn' (B := x) (B' := σ x) (fun v hv ν => by
      rw [hσ]
      exact locPull_ofs y' y R hRn' x v hv ν) μ).symm
  have hfπ : ∀ x, f x = f (π x) := fun x =>
    (Ct_agree hself hh hR hRn hRn (B := x) (B' := π x) (fun v hv ν => by
      rw [hπ]
      exact locPull_ofs y y R hRn x v hv ν) μ).symm
  have hQ : ∀ x, σ (ρ (σ (ρ x))) = σ (ρ x) := fun x => by
    simp only [hρ, hσ]
    rw [locPull_comp y' y y' R hRn, locPull_comp y' y y' R hRn, locPull_comp y' y' y' R hRn']
  have hP : ∀ x, ρ (σ (ρ (σ x))) = ρ (σ x) := fun x => by
    simp only [hρ, hσ]
    rw [locPull_comp y y' y R hRn', locPull_comp y y' y R hRn', locPull_comp y y y R hRn]
  have hππ : ∀ x, π (π x) = π x := fun x => by
    simp only [hπ]
    rw [locPull_comp y y y R hRn]
  have d2 := fderiv2_of_comp_idem f g ρ σ hgρ hfσ hQ hP a' b'
  have d3 : ∀ a b, fderiv ℂ (fderiv ℂ f) 0 a b = fderiv ℂ (fderiv ℂ f) 0 (π a) (π b) := fun a b =>
    fderiv2_of_comp_idem f f π (ContinuousLinearMap.id ℂ _) hfπ (fun _ => rfl) (fun x => hππ x) (fun x => hππ x) a b
  have e₁ : ρ a' = π a := by rw [hρ, hπ]; exact locPull_congr y y' R ha
  have e₂ : ρ b' = π b := by rw [hρ, hπ]; exact locPull_congr y y' R hb
  show (2 : ℂ)⁻¹ • fderiv ℂ (fderiv ℂ g) 0 a' b' = (2 : ℂ)⁻¹ • fderiv ℂ (fderiv ℂ f) 0 a b
  rw [d2, e₁, e₂, ← d3]

/-- **`C̃^{(2)}` along `σ`.** -/
lemma Ct2bil_agreeP {σ : Equiv.Perm (Fin 4)} {V : Config N n} {V' : Config N n'} {y : Site n} {y' : Site n'} {R : ℕ}
    (h : AgreeP σ V V' y y' R) (hh : ℕ) (hR : 7 * hh + 2 ≤ R) (hRn : 2 * (R : ℤ) < (n : ℤ))
    (hRn' : 2 * (R : ℤ) < (n' : ℤ)) {a b : Form1 N n} {a' b' : Form1 N n'}
    (ha : ∀ v : Fin 4 → ℤ, (∀ i, |v i| ≤ (R : ℤ)) → ∀ μ, a' (σ μ) (ofs y' (v ∘ σ.symm)) = a μ (ofs y v))
    (hb : ∀ v : Fin 4 → ℤ, (∀ i, |v i| ≤ (R : ℤ)) → ∀ μ, b' (σ μ) (ofs y' (v ∘ σ.symm)) = b μ (ofs y v)) (μ : Fin 4) :
    Ct2bil V' a' b' y' (σ μ) hh = Ct2bil V a b y μ hh := by
  have e := (dirP σ).Ct2bil_config 0 y V μ hh rfl a b
  rw [add_zero] at e
  exact (Ct2bil_agree h.toOn hh hR hRn hRn' (isoForm_agreeP V ha) (isoForm_agreeP V hb) (σ μ)).trans e

end Unit

end GridMaps
end CoreLean
