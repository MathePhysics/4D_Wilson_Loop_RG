/-
The setting of `lem:near-cancellation` and `lem:jet-cancellation` of BALABAN_CORE.tex (`caba3218c234`, lines 8863 and
8988).

Lengths are in the units of `a_j`. Points are points of `ℝ⁴` with the Euclidean distance (`P`); a cube is closed: the
cube of the centre `q` and the side `2s` is `cube q s`, so that `Q = cube q (4R)`, `Q₁ = cube q (3R)`,
`Q₂ = cube q R`, and the concentric cube of the side `16R` is `cube q (8R)`. A bond of `ℤ⁴` is `⟨y, y + e_ν⟩`,
written `(y, ν)`; the bonds of `Q` are those with both ends in `Q` (`BondQ`). The graph `𝒢` (`NCGraph`) has a finite
set of oriented edges `Ed` with ends `src`, `tgt` in the cube of the side `16R`; its edges include the bonds of `Q`
(an injective map `bond` respecting the ends), and its other edges have both ends outside `Q₁`.

Functions on the edges take values in `𝔤^c` (`V`), with the supremum of the operator norm. A function `λ` on the
vertices is a function on `ℝ⁴` with values in `𝔤^c`, of which only the values at the ends of the edges enter;
`T_vB(c) = i⁻¹log(e^{iλ(c₋)}e^{iB(c)}e^{-iλ(c₊)})` (`Tv`) and `dλ(c) = λ(c₊) - λ(c₋)` (`dl`).
-/
module

public import CoreLean.Psi
public import CoreLean.VanishingMoments
public import CoreLean.OpNorm
public import CoreLean.Norms

@[expose] public section

open Matrix NormedSpace
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedNear

open VanishingMoments

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- The points of `ℝ⁴`, with the Euclidean distance. -/
abbrev P := EuclideanSpace ℝ (Fin 4)

/-- The point of `ℝ⁴` of a point of `ℤ⁴`. -/
def lpt (z : Z4) : P := WithLp.toLp 2 (fun i => (z i : ℝ))

@[simp] lemma lpt_apply (z : Z4) (i : Fin 4) : lpt z i = (z i : ℝ) := rfl

/-- The unit vector `e_ν` of `ℤ⁴`. -/
abbrev ev (ν : Fin 4) : Z4 := Pi.single ν 1

/-- The closed cube of the centre `q` and the side `2s`. -/
def cube (q : P) (s : ℝ) : Set P := {p | ∀ i, |p i - q i| ≤ s}

/-- The bond `⟨y, y + e_ν⟩` is a bond of the cube `cube q s`. -/
def InCube (q : P) (s : ℝ) (b : Z4 × Fin 4) : Prop := lpt b.1 ∈ cube q s ∧ lpt (b.1 + ev b.2) ∈ cube q s

/-- The bonds of `Q = cube q (4R)`. -/
def BondQ (q : P) (R : ℝ) : Type := {b : Z4 × Fin 4 // InCube q (4 * R) b}

/-- The graph `𝒢` of `lem:near-cancellation`. -/
structure NCGraph (q : P) (R : ℝ) (Ed : Type*) where
  src : Ed → P
  tgt : Ed → P
  bond : BondQ q R → Ed
  bond_inj : Function.Injective bond
  src_bond : ∀ b, src (bond b) = lpt b.1.1
  tgt_bond : ∀ b, tgt (bond b) = lpt (b.1.1 + ev b.1.2)
  other : ∀ c, (∀ b, bond b ≠ c) → src c ∉ cube q (3 * R) ∧ tgt c ∉ cube q (3 * R)
  inside : ∀ c, src c ∈ cube q (8 * R) ∧ tgt c ∈ cube q (8 * R)

variable {G : GaugeGroup N}

/-- `𝔤^c`. -/
abbrev gc (hG : G.LieInput) : Submodule ℂ Mat := GaugeGroup.lieCSubmodule hG

/-- The functions on the edges with values in `𝔤^c`. -/
abbrev V (hG : G.LieInput) (Ed : Type*) := Ed → gc hG

variable {q : P} {R : ℝ} {Ed : Type*}

/-- `T_vB(c) = i⁻¹log(e^{iλ(c₋)}e^{iB(c)}e^{-iλ(c₊)})` for `v = e^{iλ}`. -/
def Tv {hG : G.LieInput} (Γ : NCGraph q R Ed) (lam : P → gc hG) (B : V hG Ed) (c : Ed) : Mat :=
  (Complex.I)⁻¹ • LogM (exp (Complex.I • (lam (Γ.src c) : Mat)) * exp (Complex.I • (B c : Mat)) *
    exp (-(Complex.I • (lam (Γ.tgt c) : Mat))))

/-- `dλ(c) = λ(c₊) - λ(c₋)`. -/
def dl {hG : G.LieInput} (Γ : NCGraph q R Ed) (lam : P → gc hG) : V hG Ed := fun c => lam (Γ.tgt c) - lam (Γ.src c)

/-- The sum `𝔚 = Σ_X 𝔚_X`. -/
def Wsum {hG : G.LieInput} {ι : Type*} [Fintype ι] (Wf : ι → V hG Ed → ℂ) (B : V hG Ed) : ℂ := ∑ X, Wf X B

/-- The value of a function on the edges at the bond `(y, ν)` of `ℤ⁴`, and zero if it is not a bond of `Q`. -/
def Bz {hG : G.LieInput} (Γ : NCGraph q R Ed) (B : V hG Ed) (y : Z4) (ν : Fin 4) : Mat := by
  classical
  exact if h : InCube q (4 * R) (y, ν) then (B (Γ.bond ⟨(y, ν), h⟩) : Mat) else 0

/-- The hypotheses (a), (b), (c) of `lem:near-cancellation` on `𝔚 = Σ_X 𝔚_X`, for the rate `δ`, the radius `r`, and the
numbers `C_Φ`, `Φ⁰`, `ϑ`, `Φ⁰_X`. Besides the core's hypotheses the sets `X` are assumed nonempty and bounded (the core
uses `dist(x, X)` and `diam X` as finite numbers). -/
structure NCHyp (hG : G.LieInput) (Γ : NCGraph q R Ed) [Fintype Ed] [DecidableEq Ed] {ι : Type*} [Fintype ι] (δ r CΦ Φ0 ϑ : ℝ)
    (Xs : ι → Set P) (Wf : ι → V hG Ed → ℂ) (Φx : ι → ℝ) : Prop where
  X_ne : ∀ X, (Xs X).Nonempty
  X_bdd : ∀ X, Bornology.IsBounded (Xs X)
  anal : ∀ X, AnalyticOnNhd ℂ (Wf X) (Metric.ball 0 (2 * r))
  /-- (a), the invariance. -/
  inv : ∀ (lam : P → gc hG) (B'' : V hG Ed), (∀ c, ‖lam (Γ.src c)‖ ≤ r / 32 ∧ ‖lam (Γ.tgt c)‖ ≤ r / 32) →
    ‖B''‖ ≤ r / 32 → ∀ W : V hG Ed, (∀ c, (W c : Mat) = Tv Γ lam B'' c) → Wsum Wf W = Wsum Wf B''
  /-- (a), `D𝔚(0) = 0`. -/
  d1 : fderiv ℂ (Wsum Wf) 0 = 0
  /-- (a), `D²𝔚(0)[dλ, B₁] = 0`. -/
  d2 : ∀ (lam : P → gc hG) (B₁ : V hG Ed), iteratedFDeriv ℂ 2 (Wsum Wf) 0 ![dl Γ lam, B₁] = 0
  /-- (b), with `e^{-δ max_i dist(X, supp B_i)} = min_i e^{-δ dist(X, supp B_i)}` and the distance of `X` from the
  support of `B_i` given by every lower bound `D` of the distances of `X` from the ends of the edges at which `B_i`
  does not vanish. -/
  bnd : ∀ X (m : ℕ), 1 ≤ m → m ≤ 4 → ∀ B'' : V hG Ed, ‖B''‖ ≤ r → ∀ (Bs : Fin m → V hG Ed) (i : Fin m) (D : ℝ),
    (∀ c, Bs i c ≠ 0 → D ≤ Metric.infDist (Γ.src c) (Xs X) ∧ D ≤ Metric.infDist (Γ.tgt c) (Xs X)) →
    ‖iteratedFDeriv ℂ m (Wf X) B'' Bs‖ ≤ Φx X * (CΦ / r) ^ m * Real.exp (-δ * D) * ∏ j, ‖Bs j‖
  Φx_nonneg : ∀ X, 0 ≤ Φx X
  /-- (b), the first part of `eq:near-cancellation-sum`. -/
  sum1 : ∀ x ∈ cube q (4 * R), ∑ X, Φx X * (2 + Metric.diam (Xs X)) ^ 16 *
    Real.exp (-δ * Metric.infDist x (Xs X) / 64) ≤ Φ0
  /-- (b), the second part of `eq:near-cancellation-sum`. -/
  sum2 : ∀ x ∈ cube q (4 * R), ∑ X ∈ Finset.univ.filter (fun X => R ≤ Metric.diam (Xs X)),
    Φx X * (2 + Metric.diam (Xs X)) ^ 16 * Real.exp (-δ * Metric.infDist x (Xs X) / 64) ≤ ϑ * Φ0
  /-- (c), the kernel `K` with vanishing moments up to the order three and the errors `ε(b, c)`. The norm of
  `K(z)` is the largest modulus of its entries. -/
  kernel : ∃ K : Fin 4 → Fin 4 → Z4 → ℂ,
    (∀ μ ν z, ‖K μ ν z‖ ≤ (CΦ / r) ^ 2 * Φ0 * Real.exp (-δ * n1 z)) ∧ (∀ μ ν, VanMom (K μ ν) 4) ∧
    ∃ ε : BondQ q R → BondQ q R → ℂ, ∀ b c : BondQ q R, lpt b.1.1 ∈ cube q R →
      (∀ X' Y' : gc hG, iteratedFDeriv ℂ 2 (Wsum Wf) 0 ![Pi.single (Γ.bond b) X', Pi.single (Γ.bond c) Y'] =
        (K b.1.2 c.1.2 (c.1.1 - b.1.1) + ε b c) * ntr ((X' : Mat) * (Y' : Mat))) ∧
      ‖ε b c‖ ≤ ϑ * (CΦ / r) ^ 2 * Φ0 * Real.exp (-δ * n1 (c.1.1 - b.1.1))

/-- The data bounds `eq:near-cancellation-data` for a function `B` on the edges which vanishes outside the bonds of
`Q`: `‖B(c)‖ ≤ hα`, `‖B(c + e) - B(c)‖ ≤ h²α`, `‖B(c + e + e') - B(c + e) - B(c + e') + B(c)‖ ≤ h^{2+β}α` for the
bonds `c` of `Q` and `e, e'` for which `c + e`, `c + e'`, `c + e + e'` are bonds of `Q`. -/
structure DataBounds {hG : G.LieInput} (Γ : NCGraph q R Ed) (h α β : ℝ) (B : V hG Ed) : Prop where
  out : ∀ c, (∀ b, Γ.bond b ≠ c) → B c = 0
  first : ∀ y ν, InCube q (4 * R) (y, ν) → ‖Bz Γ B y ν‖ ≤ h * α
  diff1 : ∀ y ν e, InCube q (4 * R) (y, ν) → InCube q (4 * R) (y + ev e, ν) →
    ‖Bz Γ B (y + ev e) ν - Bz Γ B y ν‖ ≤ h ^ 2 * α
  diff2 : ∀ y ν e e', InCube q (4 * R) (y, ν) → InCube q (4 * R) (y + ev e, ν) →
    InCube q (4 * R) (y + ev e', ν) → InCube q (4 * R) (y + ev e + ev e', ν) →
    ‖Bz Γ B (y + ev e + ev e') ν - Bz Γ B (y + ev e) ν - Bz Γ B (y + ev e') ν + Bz Γ B y ν‖ ≤ h ^ (2 + β) * α

end RetainedNear
end CoreLean

end
