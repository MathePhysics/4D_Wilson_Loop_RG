module

public import CoreLean.WilsonLoop.Core.VertexSymbolsContDiff
public import CoreLean.WilsonLoop.Core.VertexSymbolsVanishingBounds
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Calculus.ContDiff.JetBoundsDeriv
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Normed.Operator.FiniteDimension

/-!
# Jet bounds of the symbols of a family and of its vertices in the external momentum

Supplement `S-prop:bare-polarisation`, Steps 2 and 3: on the outer region the symbols of the
factors of `S_D 𝒲` are counted by their degrees, "`|D₀| ≤ a`, `s ≥ (4/π²) a²`, …
`|𝐇₁| ≤ C(a + a')`", a vertex costs one degree and "a derivative in `ξ` costs at most one factor
`a⁻¹`".

Along a filter on the pairs of momenta `(p', p) = (x' a, x a)`, the symbols `σ` of a family have
*jet bounds* with the weight `u` and the cost `κ` (`VertexSymbols.HasJetBounds`) if, as functions
of the external momentum `p` at a fixed `p'`,
* the symbol at `0` at the momenta `p' + kp`, `|k| ≤ 1`, has the jet bounds `IsBigOJet` with the
  weight `u` and the cost `κ` of a derivative;
* the vertices of first order, from `p' + kp` to `p' + (k ± 1)p`, have them with the weight `u κ`;
* the vertex of second order at `p'` has them with the weight `u κ²`:

each vertex and each derivative in `p` costs one factor `κ`.  These are the momenta at which the
Leibniz rules of `VertexSymbols.comp` and the expansion of `VertexSymbols.inverse` evaluate the
factors, so the bounds pass to sums, composites (the weights multiply) and inverses (the weight
is inverted), and the bounds of a composite family are read off those of its factors.

For symbols which are smooth in the momenta and vanish to the order `d`, `d - 1`, `d - 2` at zero
momenta (the symbol at `0` and the vertices of first and of second order:
`VertexSymbols.VanishesToOrder`), the weight is `|p'|^d` and the cost `|p'|⁻¹`, along bounded
momenta with `p' ≠ 0` and `p = O(p')` (`VertexSymbols.IsContDiff.hasJetBounds`): the symbols of
`D`, `Dᵀ` (`d = 1`) and of `𝐇` (`d = 2`) on the outer region `|ℓ| > c|ξ|`.

## Main definitions

* `VertexSymbols.HasJetBounds σ n l x' x u κ`: the jet bounds of order `n` of the symbols `σ`, with
  the weight `u` and the cost `κ`, along `l` at the momenta `(x', x)`.

## Main statements

* `VertexSymbols.HasJetBounds.comp`, `.inverse`, `.add`, `.sub`, `.neg`, `.withSymbolZero`,
  `VertexSymbols.hasJetBounds_const`: the calculus of the jet bounds;
  `VertexSymbols.HasJetBounds.comp_zpow`, `.inverse_zpow`: for weights `r ^ d`, the degrees add
  and change sign.
* `VertexSymbols.IsContDiff.hasJetBounds`: smooth symbols vanishing to the order `d` at zero
  momenta have the jet bounds with the weight `|p'|^d` and the cost `|p'|⁻¹`.

## References

* Supplement `S-prop:bare-polarisation` (Steps 2 and 3), `S-eq:vertex-symbols`.
-/

@[expose] public section

open Asymptotics Filter Set
open scoped Topology

noncomputable section

namespace CoreLean.WilsonLoop.VertexSymbols

variable {E D V' D' W' D'' U' : Type*} [Fintype D] [NormedAddCommGroup V'] [NormedSpace ℂ V']
  [FiniteDimensional ℂ V'] [Fintype D'] [NormedAddCommGroup W'] [NormedSpace ℂ W']
  [Fintype D''] [NormedAddCommGroup U'] [NormedSpace ℂ U'] {α : Type*} {n : ℕ} {l : Filter α}
  {x' x : α → EuclideanSpace ℝ (Fin 4)} {u v κ : α → ℝ}

/-- **Jet bounds of the symbols of a family in the external momentum** (Supplement
`S-prop:bare-polarisation`, Step 3: "a derivative in `ξ` costs at most one factor `a⁻¹`"): along
`l`, at the momenta `(p', p) = (x' a, x a)` and as functions of `p`, the symbol at `0` at
`p' + kp`, `|k| ≤ 1`, the vertices of first order from `p' + kp` to `p' + (k ± 1)p` and the vertex
of second order at `p'` have the jet bounds of order `n` (`IsBigOJet`) with the weights `u`, `u κ`
and `u κ²` and the cost `κ`, in operator norm. -/
structure HasJetBounds (σ : VertexSymbols E D V' D' W') (n : ℕ) (l : Filter α)
    (x' x : α → EuclideanSpace ℝ (Fin 4)) (u κ : α → ℝ) : Prop where
  /-- The symbol at `0`, at the momenta `p' + kp`, `|k| ≤ 1`. -/
  f₀ (k : ℤ) (hk : k ∈ Icc (-1 : ℤ) 1) : IsBigOJet ℝ n l
    (fun a p ↦ LinearMap.toContinuousLinearMap (σ.f₀ (x' a + k • p))) x u κ
  /-- The vertices of first order at the plane waves, from `p' + kp` to `p' + (k + 1)p`,
  `k = -1, 0`. -/
  s₁ (k : ℤ) (hk : k ∈ Icc (-1 : ℤ) 0) (ν : Fin 4) (X : E) : IsBigOJet ℝ n l
    (fun a p ↦ LinearMap.toContinuousLinearMap (σ.s₁ (x' a + k • p) p ν X)) x (u * κ) κ
  /-- The vertices of first order at the conjugate plane waves, from `p' + kp` to
  `p' + (k - 1)p`, `k = 0, 1`. -/
  s₁' (k : ℤ) (hk : k ∈ Icc (0 : ℤ) 1) (μ : Fin 4) (X : E) : IsBigOJet ℝ n l
    (fun a p ↦ LinearMap.toContinuousLinearMap (σ.s₁' (x' a + k • p) p μ X)) x (u * κ) κ
  /-- The vertices of second order at `p'`. -/
  s₂ (μ ν : Fin 4) (X : E) : IsBigOJet ℝ n l
    (fun a p ↦ LinearMap.toContinuousLinearMap (σ.s₂ (x' a) p μ ν X)) x (u * κ ^ 2) κ

/-! ### A symbol at the momenta `p'`, `p' ± p` -/

section Shifts

variable {F : EuclideanSpace ℝ (Fin 4) → (D → V') →ₗ[ℂ] (D' → W')}
  (h : ∀ k ∈ Icc (-1 : ℤ) 1, IsBigOJet ℝ n l
    (fun a p ↦ LinearMap.toContinuousLinearMap (F (x' a + k • p))) x u κ)
include h

private theorem jet_zero :
    IsBigOJet ℝ n l (fun a _ ↦ LinearMap.toContinuousLinearMap (F (x' a))) x u κ := by
  simpa only [zero_smul, add_zero] using h 0 (by simp)

private theorem jet_add :
    IsBigOJet ℝ n l (fun a p ↦ LinearMap.toContinuousLinearMap (F (x' a + p))) x u κ := by
  simpa only [one_smul] using h 1 (by simp)

private theorem jet_sub :
    IsBigOJet ℝ n l (fun a p ↦ LinearMap.toContinuousLinearMap (F (x' a - p))) x u κ := by
  simpa only [neg_smul, one_smul, ← sub_eq_add_neg] using h (-1) (by simp)

private theorem jet_succ {k : ℤ} (hk : k ∈ Icc (-1 : ℤ) 0) :
    IsBigOJet ℝ n l (fun a p ↦ LinearMap.toContinuousLinearMap (F (x' a + k • p + p))) x u κ := by
  simpa only [add_smul, one_smul, add_assoc] using
    h (k + 1) ⟨by have := hk.1; omega, by have := hk.2; omega⟩

private theorem jet_pred {k : ℤ} (hk : k ∈ Icc (0 : ℤ) 1) :
    IsBigOJet ℝ n l (fun a p ↦ LinearMap.toContinuousLinearMap (F (x' a + k • p - p))) x u κ := by
  simpa only [sub_smul, one_smul, add_sub_assoc] using
    h (k - 1) ⟨by have := hk.1; omega, by have := hk.2; omega⟩

end Shifts

/-- A family `s t` with `s = O(1)` is `O(t)`. -/
private theorem isBigO_mul_of_isBigO_one {s t : α → ℝ} (hs : s =O[l] fun _ ↦ (1 : ℝ)) :
    (s * t) =O[l] t :=
  (hs.mul (isBigO_refl t l)).congr_right fun a ↦ one_mul (t a)

namespace HasJetBounds

variable {σ σ' : VertexSymbols E D V' D' W'} {τ : VertexSymbols E D' W' D'' U'}

/-! ### The symbols at the momenta of the Leibniz rules -/

section Accessors

variable (h : σ.HasJetBounds n l x' x u κ)
include h

/-- The symbol at `0` at `p'`. -/
theorem f₀_zero :
    IsBigOJet ℝ n l (fun a _ ↦ LinearMap.toContinuousLinearMap (σ.f₀ (x' a))) x u κ :=
  jet_zero h.f₀

/-- The symbol at `0` at `p' + p`. -/
theorem f₀_add :
    IsBigOJet ℝ n l (fun a p ↦ LinearMap.toContinuousLinearMap (σ.f₀ (x' a + p))) x u κ :=
  jet_add h.f₀

/-- The symbol at `0` at `p' - p`. -/
theorem f₀_sub :
    IsBigOJet ℝ n l (fun a p ↦ LinearMap.toContinuousLinearMap (σ.f₀ (x' a - p))) x u κ :=
  jet_sub h.f₀

/-- The vertices of first order from `p'` to `p' + p`. -/
theorem s₁_zero (ν : Fin 4) (X : E) : IsBigOJet ℝ n l
    (fun a p ↦ LinearMap.toContinuousLinearMap (σ.s₁ (x' a) p ν X)) x (u * κ) κ := by
  simpa only [zero_smul, add_zero] using h.s₁ 0 (by simp) ν X

/-- The vertices of first order from `p' - p` to `p'`. -/
theorem s₁_sub (ν : Fin 4) (X : E) : IsBigOJet ℝ n l
    (fun a p ↦ LinearMap.toContinuousLinearMap (σ.s₁ (x' a - p) p ν X)) x (u * κ) κ := by
  simpa only [neg_smul, one_smul, ← sub_eq_add_neg] using h.s₁ (-1) (by simp) ν X

/-- The vertices of first order at the conjugate plane waves from `p'` to `p' - p`. -/
theorem s₁'_zero (μ : Fin 4) (X : E) : IsBigOJet ℝ n l
    (fun a p ↦ LinearMap.toContinuousLinearMap (σ.s₁' (x' a) p μ X)) x (u * κ) κ := by
  simpa only [zero_smul, add_zero] using h.s₁' 0 (by simp) μ X

/-- The vertices of first order at the conjugate plane waves from `p' + p` to `p'`. -/
theorem s₁'_add (μ : Fin 4) (X : E) : IsBigOJet ℝ n l
    (fun a p ↦ LinearMap.toContinuousLinearMap (σ.s₁' (x' a + p) p μ X)) x (u * κ) κ := by
  simpa only [one_smul] using h.s₁' 1 (by simp) μ X

end Accessors

/-! ### Weights, orders and filters -/

/-- A larger weight. -/
theorem trans_isBigO (h : σ.HasJetBounds n l x' x u κ) (huv : u =O[l] v) :
    σ.HasJetBounds n l x' x v κ where
  f₀ k hk := (h.f₀ k hk).trans_isBigO huv
  s₁ k hk ν X := (h.s₁ k hk ν X).trans_isBigO (huv.mul (isBigO_refl κ l))
  s₁' k hk μ X := (h.s₁' k hk μ X).trans_isBigO (huv.mul (isBigO_refl κ l))
  s₂ μ ν X := (h.s₂ μ ν X).trans_isBigO (huv.mul (isBigO_refl (κ ^ 2) l))

/-- Jet bounds of a lower order. -/
theorem of_le {m : ℕ} (h : σ.HasJetBounds n l x' x u κ) (hm : m ≤ n) :
    σ.HasJetBounds m l x' x u κ where
  f₀ k hk := (h.f₀ k hk).of_le hm
  s₁ k hk ν X := (h.s₁ k hk ν X).of_le hm
  s₁' k hk μ X := (h.s₁' k hk μ X).of_le hm
  s₂ μ ν X := (h.s₂ μ ν X).of_le hm

/-- Jet bounds along a smaller filter. -/
theorem mono {l' : Filter α} (h : σ.HasJetBounds n l x' x u κ) (hl : l' ≤ l) :
    σ.HasJetBounds n l' x' x u κ where
  f₀ k hk := (h.f₀ k hk).mono hl
  s₁ k hk ν X := (h.s₁ k hk ν X).mono hl
  s₁' k hk μ X := (h.s₁' k hk μ X).mono hl
  s₂ μ ν X := (h.s₂ μ ν X).mono hl

/-! ### Sums and constants -/

/-- The zero symbols have the jet bounds of every weight. -/
theorem zero : (0 : VertexSymbols E D V' D' W').HasJetBounds n l x' x u κ where
  f₀ k hk := by simpa only [zero_f₀, Pi.zero_apply, map_zero] using IsBigOJet.zero
  s₁ k hk ν X := by simpa only [zero_s₁, Pi.zero_apply, map_zero] using IsBigOJet.zero
  s₁' k hk μ X := by simpa only [zero_s₁', Pi.zero_apply, map_zero] using IsBigOJet.zero
  s₂ μ ν X := by simpa only [zero_s₂, Pi.zero_apply, map_zero] using IsBigOJet.zero

/-- A sum keeps the weight. -/
theorem add (h : σ.HasJetBounds n l x' x u κ) (h' : σ'.HasJetBounds n l x' x u κ) :
    (σ + σ').HasJetBounds n l x' x u κ where
  f₀ k hk := by
    simpa only [add_f₀, Pi.add_apply, map_add] using (h.f₀ k hk).add (h'.f₀ k hk)
  s₁ k hk ν X := by
    simpa only [add_s₁, Pi.add_apply, map_add] using (h.s₁ k hk ν X).add (h'.s₁ k hk ν X)
  s₁' k hk μ X := by
    simpa only [add_s₁', Pi.add_apply, map_add] using (h.s₁' k hk μ X).add (h'.s₁' k hk μ X)
  s₂ μ ν X := by
    simpa only [add_s₂, Pi.add_apply, map_add] using (h.s₂ μ ν X).add (h'.s₂ μ ν X)

/-- The negative keeps the weight. -/
theorem neg (h : σ.HasJetBounds n l x' x u κ) : (-σ).HasJetBounds n l x' x u κ where
  f₀ k hk := by simpa only [neg_f₀, Pi.neg_apply, map_neg] using (h.f₀ k hk).neg
  s₁ k hk ν X := by simpa only [neg_s₁, Pi.neg_apply, map_neg] using (h.s₁ k hk ν X).neg
  s₁' k hk μ X := by simpa only [neg_s₁', Pi.neg_apply, map_neg] using (h.s₁' k hk μ X).neg
  s₂ μ ν X := by simpa only [neg_s₂, Pi.neg_apply, map_neg] using (h.s₂ μ ν X).neg

/-- A difference keeps the weight. -/
theorem sub (h : σ.HasJetBounds n l x' x u κ) (h' : σ'.HasJetBounds n l x' x u κ) :
    (σ - σ').HasJetBounds n l x' x u κ := by
  simpa only [sub_eq_add_neg] using h.add h'.neg

/-- The jet bounds do not see the symbol at `0`, which is replaced with its bounds. -/
theorem withSymbolZero (h : σ.HasJetBounds n l x' x u κ)
    {g₀ : EuclideanSpace ℝ (Fin 4) → (D → V') →ₗ[ℂ] (D' → W')}
    (hg : ∀ k ∈ Icc (-1 : ℤ) 1, IsBigOJet ℝ n l
      (fun a p ↦ LinearMap.toContinuousLinearMap (g₀ (x' a + k • p))) x u κ) :
    (σ.withSymbolZero g₀).HasJetBounds n l x' x u κ :=
  ⟨hg, h.s₁, h.s₁', h.s₂⟩

end HasJetBounds

/-- **The symbols of a constant family have the jet bounds of its symbol at `0`**: the vertices
vanish. -/
theorem hasJetBounds_const {c₀ : EuclideanSpace ℝ (Fin 4) → (D → V') →ₗ[ℂ] (D' → W')}
    (hc : ∀ k ∈ Icc (-1 : ℤ) 1, IsBigOJet ℝ n l
      (fun a p ↦ LinearMap.toContinuousLinearMap (c₀ (x' a + k • p))) x u κ) :
    (const c₀ : VertexSymbols E D V' D' W').HasJetBounds n l x' x u κ :=
  (HasJetBounds.zero : (0 : VertexSymbols E D V' D' W').HasJetBounds n l x' x u κ).withSymbolZero hc

/-- **The symbols of the family constantly equal to a fixed map** have the jet bounds of every
weight bounded below. -/
theorem hasJetBounds_const_const (c : (D → V') →ₗ[ℂ] (D' → W'))
    (hu : (fun _ ↦ (1 : ℝ)) =O[l] u) :
    (const (fun _ ↦ c) : VertexSymbols E D V' D' W').HasJetBounds n l x' x u κ :=
  hasJetBounds_const fun _ _ ↦ IsBigOJet.const ℝ n l x κ _ hu

namespace HasJetBounds

variable [FiniteDimensional ℂ W'] {σ : VertexSymbols E D V' D' W'}
  {τ : VertexSymbols E D' W' D'' U'}

/-! ### Composites and inverses -/

/-- **The jet bounds of a composite**: the weights multiply.  The Leibniz rules of
`VertexSymbols.comp` evaluate the factors at the momenta `p' + kp` of `HasJetBounds`, and each
term has one vertex or two in all (`IsBigOJet.compL`). -/
theorem comp (hτ : τ.HasJetBounds n l x' x v κ) (hσ : σ.HasJetBounds n l x' x u κ) :
    (τ.comp σ).HasJetBounds n l x' x (v * u) κ where
  f₀ k hk := (hτ.f₀ k hk).compL (hσ.f₀ k hk)
  s₁ k hk ν X := by
    have h₁ := (hτ.s₁ k hk ν X).compL (hσ.f₀ k ⟨hk.1, by have := hk.2; omega⟩)
    have h₂ := (jet_succ hτ.f₀ hk).compL (hσ.s₁ k hk ν X)
    rw [show v * κ * u = v * u * κ by ring] at h₁
    rw [show v * (u * κ) = v * u * κ by ring] at h₂
    exact h₁.add h₂
  s₁' k hk μ X := by
    have h₁ := (hτ.s₁' k hk μ X).compL (hσ.f₀ k ⟨by have := hk.1; omega, hk.2⟩)
    have h₂ := (jet_pred hτ.f₀ hk).compL (hσ.s₁' k hk μ X)
    rw [show v * κ * u = v * u * κ by ring] at h₁
    rw [show v * (u * κ) = v * u * κ by ring] at h₂
    exact h₁.add h₂
  s₂ μ ν X := by
    have h₁ := (hτ.s₂ μ ν X).compL hσ.f₀_zero
    have h₂ := (hτ.s₁'_add μ X).compL (hσ.s₁_zero ν X)
    have h₃ := (hτ.s₁_sub ν X).compL (hσ.s₁'_zero μ X)
    have h₄ := hτ.f₀_zero.compL (hσ.s₂ μ ν X)
    rw [show v * κ ^ 2 * u = v * u * κ ^ 2 by ring] at h₁
    rw [show v * κ * (u * κ) = v * u * κ ^ 2 by ring] at h₂ h₃
    rw [show v * (u * κ ^ 2) = v * u * κ ^ 2 by ring] at h₄
    exact ((h₁.add h₂).add h₃).add h₄

/-- **The jet bounds of an inverse**: if the symbols `σ` have the weight `u`, and the symbol `g₀`
of the inverse at `0` the weight `v` with `v u = O(1)`, then the symbols of the inverse
(`VertexSymbols.inverse`) have the weight `v`: each vertex `g₀ s₁ g₀`, `g₀ s₁' g₀ s₁ g₀`,
`g₀ s₂ g₀` of the expansion has one more factor `g₀` than vertices of `σ`. -/
theorem inverse (hσ : σ.HasJetBounds n l x' x u κ)
    {g₀ : EuclideanSpace ℝ (Fin 4) → (D' → W') →ₗ[ℂ] (D → V')}
    (hg : ∀ k ∈ Icc (-1 : ℤ) 1, IsBigOJet ℝ n l
      (fun a p ↦ LinearMap.toContinuousLinearMap (g₀ (x' a + k • p))) x v κ)
    (hvu : (v * u) =O[l] fun _ ↦ (1 : ℝ)) :
    (σ.inverse g₀).HasJetBounds n l x' x v κ where
  f₀ := hg
  s₁ k hk ν X := by
    have h := ((jet_succ hg hk).compL ((hσ.s₁ k hk ν X).compL
      (hg k ⟨hk.1, by have := hk.2; omega⟩))).neg
    rw [show v * (u * κ * v) = v * u * (v * κ) by ring] at h
    exact h.trans_isBigO (isBigO_mul_of_isBigO_one hvu)
  s₁' k hk μ X := by
    have h := ((jet_pred hg hk).compL ((hσ.s₁' k hk μ X).compL
      (hg k ⟨by have := hk.1; omega, hk.2⟩))).neg
    rw [show v * (u * κ * v) = v * u * (v * κ) by ring] at h
    exact h.trans_isBigO (isBigO_mul_of_isBigO_one hvu)
  s₂ μ ν X := by
    have h₀ := jet_zero hg
    have h₁ := h₀.compL ((hσ.s₁'_add μ X).compL ((jet_add hg).compL
      ((hσ.s₁_zero ν X).compL h₀)))
    have h₂ := h₀.compL ((hσ.s₁_sub ν X).compL ((jet_sub hg).compL
      ((hσ.s₁'_zero μ X).compL h₀)))
    have h₃ := h₀.compL ((hσ.s₂ μ ν X).compL h₀)
    rw [show v * (u * κ * (v * (u * κ * v))) = v * u * (v * u * (v * κ ^ 2)) by ring] at h₁ h₂
    rw [show v * (u * κ ^ 2 * v) = v * u * (v * κ ^ 2) by ring] at h₃
    have hvu' := isBigO_mul_of_isBigO_one (t := v * κ ^ 2) hvu
    exact ((h₁.trans_isBigO ((isBigO_mul_of_isBigO_one hvu).trans hvu')).add
      (h₂.trans_isBigO ((isBigO_mul_of_isBigO_one hvu).trans hvu'))).sub (h₃.trans_isBigO hvu')

/-! ### Weights which are powers: the degrees -/

variable {r : α → ℝ} {d e : ℤ}

/-- **The degrees of a composite add**: for weights `r ^ d`, `r ^ e` with `r ≠ 0`, the composite
has the weight `r ^ m`, `m = d + e`. -/
theorem comp_zpow {m : ℤ} (hτ : τ.HasJetBounds n l x' x (fun a ↦ r a ^ d) κ)
    (hr : ∀ᶠ a in l, r a ≠ 0) (hσ : σ.HasJetBounds n l x' x (fun a ↦ r a ^ e) κ)
    (hm : d + e = m) : (τ.comp σ).HasJetBounds n l x' x (fun a ↦ r a ^ m) κ :=
  (hτ.comp hσ).trans_isBigO (EventuallyEq.isBigO (hr.mono fun _ ha ↦ by
    simp only [Pi.mul_apply, ← hm, zpow_add₀ ha]))

/-- **The degree of an inverse is the negative**: for the weights `r ^ d` of the symbols and
`r ^ (-d)` of the symbol of the inverse at `0`, with `r ≠ 0`. -/
theorem inverse_zpow (hσ : σ.HasJetBounds n l x' x (fun a ↦ r a ^ d) κ)
    (hr : ∀ᶠ a in l, r a ≠ 0)
    {g₀ : EuclideanSpace ℝ (Fin 4) → (D' → W') →ₗ[ℂ] (D → V')}
    (hg : ∀ k ∈ Icc (-1 : ℤ) 1, IsBigOJet ℝ n l
      (fun a p ↦ LinearMap.toContinuousLinearMap (g₀ (x' a + k • p))) x (fun a ↦ r a ^ (-d)) κ) :
    (σ.inverse g₀).HasJetBounds n l x' x (fun a ↦ r a ^ (-d)) κ :=
  hσ.inverse hg (EventuallyEq.isBigO (hr.mono fun a ha ↦ by
    simp only [Pi.mul_apply]
    rw [← zpow_add₀ ha, neg_add_cancel, zpow_zero]))

end HasJetBounds

/-! ### Smooth symbols which vanish at zero momenta -/

section ContDiff

variable [FiniteDimensional ℂ W'] {σ : VertexSymbols E D V' D' W'} {m : WithTop ℕ∞} {d : ℕ}

/-- **Smooth symbols which vanish at zero momenta have jet bounds with the weight `|p'|^d`**
(Supplement `S-prop:bare-polarisation`, Steps 2 and 3: `|D₀| ≤ a`, `|𝐇₁| ≤ C(a + a')`, … and "a
derivative in `ξ` costs at most one factor `a⁻¹`"): if the symbols `σ` are of class `C^m` in the
momenta, `m ≥ n, d`, and the symbol at `0` and the vertices of first and of second order vanish at
zero momenta to the orders `d`, `d - 1` and `d - 2` (`VertexSymbols.VanishesToOrder`), then along
bounded momenta `p' = x'`, `p = x` with `p' ≠ 0` and `p = O(p')`, they have the jet bounds of
order `n` with the weight `|p'|^d` and the cost `|p'|⁻¹`
(`ContDiff.isBigOJet_of_vanishesToOrder`).

The symbols of the local operators are trigonometric polynomials, of every class; `d = 1` for `D`
and `Dᵀ`, `d = 2` for `𝐇`, and `d = 0` asks nothing. -/
theorem IsContDiff.hasJetBounds (hσ : σ.IsContDiff m) (hn : n ≤ m) (hd : d ≤ m)
    (h : σ.VanishesToOrder d) (hx' : x' =O[l] fun _ ↦ (1 : ℝ)) (hx'₀ : ∀ᶠ a in l, x' a ≠ 0)
    (hx : x =O[l] x') :
    σ.HasJetBounds n l x' x (fun a ↦ ‖x' a‖ ^ d) fun a ↦ ‖x' a‖⁻¹ := by
  have hr := hx'.norm_left
  have hr₀ : ∀ᶠ a in l, ‖x' a‖ ≠ 0 := hx'₀.mono fun _ ha ↦ norm_ne_zero_iff.2 ha
  have hc : (fun a ↦ (x' a, (0 : EuclideanSpace ℝ (Fin 4)))) =O[l] x' :=
    (isBigO_refl x' l).prod_left (isBigO_zero _ _)
  have hw₁ : (fun a ↦ ‖x' a‖ ^ (d - 1)) =O[l] ((fun a ↦ ‖x' a‖ ^ d) * fun a ↦ ‖x' a‖⁻¹) :=
    (hr.pow_tsub_isBigO_pow_mul_inv_pow hr₀ d 1).congr_right fun a ↦ by
      simp only [Pi.mul_apply, pow_one]
  have hw₂ : (fun a ↦ ‖x' a‖ ^ (d - 2)) =O[l]
      ((fun a ↦ ‖x' a‖ ^ d) * (fun a ↦ ‖x' a‖⁻¹) ^ 2) :=
    hr.pow_tsub_isBigO_pow_mul_inv_pow hr₀ d 2
  -- the linear parts `p ↦ kp` and `p ↦ (kp, p)` of the reparametrisations
  set L₀ : ℤ → EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4) := fun k ↦
    (k : ℝ) • ContinuousLinearMap.id ℝ _ with hL₀
  set L₁ : ℤ → EuclideanSpace ℝ (Fin 4) →L[ℝ]
      EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) := fun k ↦
    (L₀ k).prod (ContinuousLinearMap.id ℝ _) with hL₁
  have hd₁ : ((d - 1 : ℕ) : WithTop ℕ∞) ≤ m := le_trans (by exact_mod_cast d.sub_le 1) hd
  have hd₂ : ((d - 2 : ℕ) : WithTop ℕ∞) ≤ m := le_trans (by exact_mod_cast d.sub_le 2) hd
  refine ⟨fun k _ ↦ ?_, fun k _ ν X ↦ ?_, fun k _ μ X ↦ ?_, fun μ ν X ↦ ?_⟩
  · have hj := (hσ.weaklyContDiff_f₀.map
      (LinearMap.toContinuousLinearMap : _ ≃ₗ[ℂ] _).toLinearMap).contDiff.isBigOJet_comp_add_clm
      hn hd h.f₀ hx' hx'₀ hx (isBigO_refl x' l) (L₀ k)
    simpa [hL₀, Int.cast_smul_eq_zsmul] using hj
  · have hj := (((hσ.weaklyContDiff_s₁ ν X).map
      (LinearMap.toContinuousLinearMap : _ ≃ₗ[ℂ] _).toLinearMap).contDiff.isBigOJet_comp_add_clm
      hn hd₁ (h.s₁ ν X) hx' hx'₀ hx hc (L₁ k)).trans_isBigO hw₁
    simpa [hL₁, hL₀, Int.cast_smul_eq_zsmul] using hj
  · have hj := (((hσ.weaklyContDiff_s₁' μ X).map
      (LinearMap.toContinuousLinearMap : _ ≃ₗ[ℂ] _).toLinearMap).contDiff.isBigOJet_comp_add_clm
      hn hd₁ (h.s₁' μ X) hx' hx'₀ hx hc (L₁ k)).trans_isBigO hw₁
    simpa [hL₁, hL₀, Int.cast_smul_eq_zsmul] using hj
  · have hj := (((hσ.weaklyContDiff_s₂ μ ν X).map
      (LinearMap.toContinuousLinearMap : _ ≃ₗ[ℂ] _).toLinearMap).contDiff.isBigOJet_comp_add_clm
      hn hd₂ (h.s₂ μ ν X) hx' hx'₀ hx hc (L₁ 0)).trans_isBigO hw₂
    simpa [hL₁, hL₀] using hj

end ContDiff

end CoreLean.WilsonLoop.VertexSymbols
