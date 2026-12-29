module

public import CoreLean.WilsonLoop.Core.TorusCharacters
public import CoreLean.WilsonLoop.Core.TorusSymbol
public import CoreLean.WilsonLoop.ForMathlib.RepresentationTheory.BlochFibre
public import CoreLean.WilsonLoop.ForMathlib.Topology.Algebra.Module.ModuleTopology

/-!
# The symbols of the fibres of composites, for every reading of the symbols

Supplement `S-sec:symbols` ("Symbols"), `S-prop:bare-polarisation`, Step 2.  The fibre at the
plane wave of `q'` of a composite `T' T` of operators of the tori `(ℤ/K_a)^d`, where `T_a(q)`
shifts the quasi-momenta by `k ψ_q`, is the product of the fibre of `T'` at `q' + kq` and that of
`T` at `q'` (`Representation.IsTwistedIntertwiningMap.blochFibre_comp`).  So the symbols of the
fibres of composites are products of the symbols of the factors at shifted momenta
(`IsTorusSymbolOn.blochFibre_comp`), and those of the terms of the Leibniz rules and of the
expansion of the inverse are sums of such products.

This file proves these rules once, for symbols with any reading (`IsTorusSymbolOn l K R L`: the
regular set `R` of pairs of momenta, the pairs of labels `L` at which the symbol is read).  The
factors read at the unshifted momenta are symbols on the reading `(R, L)` of the composite; a
factor read at the momentum shifted by `k` is a symbol on a reading into which `(R, L)` shifts
(`IsTorusReadingShift`).  The rules apply to the two readings in use:

* the symbols of the one-loop integrands (`IsTorusSymbolAlong`), whose regular sets move with the
  shifts (`IsTorusReadingShift.torusSymbolRegularSet`; `IsTorusSymbolAlong.blochFibre_comp`, …,
  `Core/VertexCalculus.lean`);
* the fibre symbols (`IsTorusFibreSymbolAlong`), continuous everywhere and read at every pair of
  labels, where the shifts need no condition (`IsTorusReadingShift.univ`).

The factors of order zero of the Leibniz rules and of the expansion of the inverse commute with
the translations, but they may depend on the external label `q`, as an external factor does
(`HasFibreSymbol.isTorusFibreSymbolAlong_external`), so their symbols `f₀(p', p)`, `g₀(p', p)` are
functions of both momenta.

## Main statements

* `IsTorusSymbolOn.blochFibre_comp`, `IsTorusSymbolOn.blochFibre_comp_of_isIntertwiningMap`: the
  symbol of the fibres of a composite.
* `IsTorusSymbolOn.blochFibre_leibniz`, `IsTorusSymbolOn.blochFibre_leibniz₂`: the symbols of the
  fibres of the terms of the Leibniz rules.
* `IsTorusSymbolOn.blochFibre_comp_comp`, `IsTorusSymbolOn.blochFibre_comp_comp_comp_comp`: the
  symbols of the fibres of `B₀ T₁ B₀` and `B₀ T₁' B₀ T₁ B₀`, `B₀` commuting with the
  translations.
* `IsTorusSymbolOn.blochFibre_inverse`, `IsTorusSymbolOn.blochFibre_inverse₂`: the symbols of the
  fibres of the terms of the expansion of the inverse.

## References

* Supplement (`BALABAN_SUPPLEMENT.tex`) `S-sec:symbols` ("Symbols"), `S-prop:bare-polarisation`.
-/

@[expose] public section

open Filter Function Representation

noncomputable section

namespace CoreLean.WilsonLoop

variable {D D' D'' V' W' U' : Type*} [AddCommGroup V'] [Module ℂ V'] [AddCommGroup W']
  [Module ℂ W'] [AddCommGroup U'] [Module ℂ U'] [FiniteDimensional ℂ W'] [FiniteDimensional ℂ U']
  [Finite D'] [Finite D'']
  [TopologicalSpace ((D → V') →ₗ[ℂ] (D' → W'))] [IsModuleTopology ℂ ((D → V') →ₗ[ℂ] (D' → W'))]
  [TopologicalSpace ((D' → W') →ₗ[ℂ] (D'' → U'))]
  [IsModuleTopology ℂ ((D' → W') →ₗ[ℂ] (D'' → U'))]
  [TopologicalSpace ((D → V') →ₗ[ℂ] (D'' → U'))] [IsModuleTopology ℂ ((D → V') →ₗ[ℂ] (D'' → U'))]
  {d : ℕ} {α : Type*} {l : Filter α} {K : α → ℕ} [∀ a, NeZero (K a)]
  {Y Y' Y'' : α → Type*} [∀ a, AddAction (Fin d → ZMod (K a)) (Y a)]
  [∀ a, AddAction (Fin d → ZMod (K a)) (Y' a)] [∀ a, AddAction (Fin d → ZMod (K a)) (Y'' a)]
  {c : ∀ a, AddAction.FundamentalChart (Fin d → ZMod (K a)) D (Y a)}
  {c' : ∀ a, AddAction.FundamentalChart (Fin d → ZMod (K a)) D' (Y' a)}
  {c'' : ∀ a, AddAction.FundamentalChart (Fin d → ZMod (K a)) D'' (Y'' a)}
  {R R₁ R₂ R₃ : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))}
  {L L₁ L₂ L₃ : ∀ a, (Fin d → ZMod (K a)) → (Fin d → ZMod (K a)) → Prop}

/-! ### The symbols of composites -/

/-- **The symbol of the fibres of a composite** (Supplement `S-sec:symbols`, "Symbols": the
internal lines are at the shifted quasi-momenta).  If the maps `T_a(q)` shift the quasi-momenta
by `k ψ_q` and the fibres of `T` and `T'` at the plane waves have the symbols `M` on `(R, L)` and
`M'` on a reading `(R₁, L₁)` into which `(R, L)` shifts by `k`, then the fibres of `T' T` have the
symbol `M'(p' + k p, p) M(p', p)` on `(R, L)`.  The shifts need only hold eventually along `l`,
as the symbols only read the tori eventually along `l`; the same holds for the hypotheses of the
rules below. -/
theorem IsTorusSymbolOn.blochFibre_comp (k : ℤ)
    {T : ∀ a, (Fin d → ZMod (K a)) → (Y a → V') →ₗ[ℂ] (Y' a → W')}
    {T' : ∀ a, (Fin d → ZMod (K a)) → (Y' a → W') →ₗ[ℂ] (Y'' a → U')}
    (hT : ∀ᶠ a in l, ∀ q : Fin d → ZMod (K a),
      (translation ℂ V' (Fin d → ZMod (K a)) (Y a)).IsTwistedIntertwiningMap
        (translation ℂ W' (Fin d → ZMod (K a)) (Y' a)) (planeWave (k • q)) (T a q))
    {M : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → (D → V') →ₗ[ℂ] (D' → W')}
    {M' : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → (D' → W') →ₗ[ℂ] (D'' → U')}
    (h : IsTorusSymbolOn l K R L
      (fun a q' q ↦ blochFibre (c a) (c' a) (planeWave q') (T a q)) M)
    (h' : IsTorusSymbolOn l K R₁ L₁
      (fun a q' q ↦ blochFibre (c' a) (c'' a) (planeWave q') (T' a q)) M')
    (hk : IsTorusReadingShift K k R L R₁ L₁) :
    IsTorusSymbolOn l K R L
      (fun a q' q ↦ blochFibre (c a) (c'' a) (planeWave q') (T' a q ∘ₗ T a q))
      fun p' p ↦ M' (p' + k • p) p ∘ₗ M p' p :=
  (h.map₂_shift h' k LinearMap.continuous_uncurry_comp hk).congr' (hT.mono fun a ha q' q _ ↦ by
    rw [(ha q).blochFibre_comp (c' := c' a), planeWave_add, add_comm]) fun _ _ ↦ rfl

/-- **The symbol of the fibres of a composite whose first factor commutes with the
translations**: if the fibres of `T` and `T'` at the plane waves have the symbols `M` and `M'` on
`(R, L)`, then the fibres of `T' T` have the symbol `M'(p', p) M(p', p)` on `(R, L)`
(`Representation.IsIntertwiningMap.blochFibre_comp`).  This is `blochFibre_comp` with the shift
`0`, with the symbol `M'(p', p)` in place of `M'(p' + 0 • p, p)` and no condition on the
readings. -/
theorem IsTorusSymbolOn.blochFibre_comp_of_isIntertwiningMap
    {T : ∀ a, (Fin d → ZMod (K a)) → (Y a → V') →ₗ[ℂ] (Y' a → W')}
    {T' : ∀ a, (Fin d → ZMod (K a)) → (Y' a → W') →ₗ[ℂ] (Y'' a → U')}
    (hT : ∀ᶠ a in l, ∀ q : Fin d → ZMod (K a),
      (translation ℂ V' (Fin d → ZMod (K a)) (Y a)).IsIntertwiningMap
        (translation ℂ W' (Fin d → ZMod (K a)) (Y' a)) (T a q))
    {M : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → (D → V') →ₗ[ℂ] (D' → W')}
    {M' : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → (D' → W') →ₗ[ℂ] (D'' → U')}
    (h : IsTorusSymbolOn l K R L
      (fun a q' q ↦ blochFibre (c a) (c' a) (planeWave q') (T a q)) M)
    (h' : IsTorusSymbolOn l K R L
      (fun a q' q ↦ blochFibre (c' a) (c'' a) (planeWave q') (T' a q)) M') :
    IsTorusSymbolOn l K R L
      (fun a q' q ↦ blochFibre (c a) (c'' a) (planeWave q') (T' a q ∘ₗ T a q))
      fun p' p ↦ M' p' p ∘ₗ M p' p :=
  (h'.map₂ h LinearMap.continuous_uncurry_comp).congr'
    (hT.mono fun a ha _ q _ ↦ ((ha q).blochFibre_comp (c' := c' a) _).symm) fun _ _ ↦ rfl

/-! ### The symbols of the terms of the Leibniz rules -/

/-- **The symbol of the fibres of the terms of first order of the Leibniz rule** (Supplement
`S-sec:symbols`, "Symbols": the internal lines are at the shifted quasi-momenta): if `F₀_a(q)`
keeps the quasi-momenta and `F₁_a(q)` shifts them by `k ψ_q`, and the fibres at the plane waves of
`F₀`, `F₁`, `Γ₁` have the symbols `f₀`, `s`, `t` on `(R, L)` and those of `Γ₀` the symbol `g₀`
on a reading `(R₁, L₁)` into which `(R, L)` shifts by `k`, then the fibres of
`Γ₁ F₀ + Γ₀ F₁` have the symbol `t(p', p) f₀(p', p) + g₀(p' + k p, p) s(p', p)` on `(R, L)`: the
sum of two composites (`blochFibre_comp_of_isIntertwiningMap`, `blochFibre_comp`). -/
theorem IsTorusSymbolOn.blochFibre_leibniz (k : ℤ)
    {F₀ F₁ : ∀ a, (Fin d → ZMod (K a)) → (Y a → V') →ₗ[ℂ] (Y' a → W')}
    {Γ₀ Γ₁ : ∀ a, (Fin d → ZMod (K a)) → (Y' a → W') →ₗ[ℂ] (Y'' a → U')}
    (hF₀ : ∀ᶠ a in l, ∀ q : Fin d → ZMod (K a),
      (translation ℂ V' (Fin d → ZMod (K a)) (Y a)).IsIntertwiningMap
        (translation ℂ W' (Fin d → ZMod (K a)) (Y' a)) (F₀ a q))
    (hF₁ : ∀ᶠ a in l, ∀ q : Fin d → ZMod (K a),
      (translation ℂ V' (Fin d → ZMod (K a)) (Y a)).IsTwistedIntertwiningMap
        (translation ℂ W' (Fin d → ZMod (K a)) (Y' a)) (planeWave (k • q)) (F₁ a q))
    {f₀ s : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → (D → V') →ₗ[ℂ] (D' → W')}
    {g₀ t : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → (D' → W') →ₗ[ℂ] (D'' → U')}
    (hf₀ : IsTorusSymbolOn l K R L (fun a q' q ↦ blochFibre (c a) (c' a) (planeWave q')
      (F₀ a q)) f₀)
    (hg₀ : IsTorusSymbolOn l K R₁ L₁ (fun a q' q ↦ blochFibre (c' a) (c'' a) (planeWave q')
      (Γ₀ a q)) g₀)
    (hs : IsTorusSymbolOn l K R L (fun a q' q ↦ blochFibre (c a) (c' a) (planeWave q')
      (F₁ a q)) s)
    (ht : IsTorusSymbolOn l K R L (fun a q' q ↦ blochFibre (c' a) (c'' a) (planeWave q')
      (Γ₁ a q)) t)
    (hk : IsTorusReadingShift K k R L R₁ L₁) :
    IsTorusSymbolOn l K R L (fun a q' q ↦ blochFibre (c a) (c'' a) (planeWave q')
      (Γ₁ a q ∘ₗ F₀ a q + Γ₀ a q ∘ₗ F₁ a q))
      fun p' p ↦ t p' p ∘ₗ f₀ p' p + g₀ (p' + k • p) p ∘ₗ s p' p := by
  have := IsModuleTopology.toContinuousAdd ℂ ((D → V') →ₗ[ℂ] (D'' → U'))
  exact ((blochFibre_comp_of_isIntertwiningMap hF₀ hf₀ ht).add
    (blochFibre_comp k hF₁ hs hg₀ hk)).congr (fun _ _ _ ↦ (blochFibre_add ..).symm) fun _ _ ↦ rfl

/-- **The symbol of the fibres of the terms of second order of the Leibniz rule** (Supplement
`S-sec:symbols`, "Symbols"): if `F₀_a(q)` keeps the quasi-momenta and `F₁`, `F₁'`, `F₂` shift them
by `k ψ_q`, `k' ψ_q`, `k₂ ψ_q`, and the fibres of `F₀`, `F₁`, `F₁'`, `F₂`, `Γ₂` have the symbols
`f₀`, `s₁`, `s₁'`, `s₂`, `t₂` on `(R, L)`, and those of `Γ₁'`, `Γ₁`, `Γ₀` the symbols `t₁'`, `t₁`,
`g₀` on readings `(R₁, L₁)`, `(R₂, L₂)`, `(R₃, L₃)` into which `(R, L)` shifts by `k`, `k'`, `k₂`,
then the fibres of `Γ₂ F₀ + Γ₁' F₁ + Γ₁ F₁' + Γ₀ F₂` have the symbol
`t₂(p', p) f₀(p', p) + t₁'(p' + k p, p) s₁(p', p) + t₁(p' + k' p, p) s₁'(p', p) +
g₀(p' + k₂ p, p) s₂(p', p)` on `(R, L)`: the sum of four composites. -/
theorem IsTorusSymbolOn.blochFibre_leibniz₂ (k k' k₂ : ℤ)
    {F₀ F₁ F₁' F₂ : ∀ a, (Fin d → ZMod (K a)) → (Y a → V') →ₗ[ℂ] (Y' a → W')}
    {Γ₀ Γ₁ Γ₁' Γ₂ : ∀ a, (Fin d → ZMod (K a)) → (Y' a → W') →ₗ[ℂ] (Y'' a → U')}
    (hF₀ : ∀ᶠ a in l, ∀ q : Fin d → ZMod (K a),
      (translation ℂ V' (Fin d → ZMod (K a)) (Y a)).IsIntertwiningMap
        (translation ℂ W' (Fin d → ZMod (K a)) (Y' a)) (F₀ a q))
    (hF₁ : ∀ᶠ a in l, ∀ q : Fin d → ZMod (K a),
      (translation ℂ V' (Fin d → ZMod (K a)) (Y a)).IsTwistedIntertwiningMap
        (translation ℂ W' (Fin d → ZMod (K a)) (Y' a)) (planeWave (k • q)) (F₁ a q))
    (hF₁' : ∀ᶠ a in l, ∀ q : Fin d → ZMod (K a),
      (translation ℂ V' (Fin d → ZMod (K a)) (Y a)).IsTwistedIntertwiningMap
        (translation ℂ W' (Fin d → ZMod (K a)) (Y' a)) (planeWave (k' • q)) (F₁' a q))
    (hF₂ : ∀ᶠ a in l, ∀ q : Fin d → ZMod (K a),
      (translation ℂ V' (Fin d → ZMod (K a)) (Y a)).IsTwistedIntertwiningMap
        (translation ℂ W' (Fin d → ZMod (K a)) (Y' a)) (planeWave (k₂ • q)) (F₂ a q))
    {f₀ s₁ s₁' s₂ :
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → (D → V') →ₗ[ℂ] (D' → W')}
    {g₀ t₁ t₁' t₂ :
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → (D' → W') →ₗ[ℂ] (D'' → U')}
    (hf₀ : IsTorusSymbolOn l K R L (fun a q' q ↦ blochFibre (c a) (c' a) (planeWave q')
      (F₀ a q)) f₀)
    (hs₁ : IsTorusSymbolOn l K R L (fun a q' q ↦ blochFibre (c a) (c' a) (planeWave q')
      (F₁ a q)) s₁)
    (hs₁' : IsTorusSymbolOn l K R L (fun a q' q ↦ blochFibre (c a) (c' a) (planeWave q')
      (F₁' a q)) s₁')
    (hs₂ : IsTorusSymbolOn l K R L (fun a q' q ↦ blochFibre (c a) (c' a) (planeWave q')
      (F₂ a q)) s₂)
    (ht₂ : IsTorusSymbolOn l K R L (fun a q' q ↦ blochFibre (c' a) (c'' a) (planeWave q')
      (Γ₂ a q)) t₂)
    (ht₁' : IsTorusSymbolOn l K R₁ L₁ (fun a q' q ↦ blochFibre (c' a) (c'' a) (planeWave q')
      (Γ₁' a q)) t₁')
    (ht₁ : IsTorusSymbolOn l K R₂ L₂ (fun a q' q ↦ blochFibre (c' a) (c'' a) (planeWave q')
      (Γ₁ a q)) t₁)
    (hg₀ : IsTorusSymbolOn l K R₃ L₃ (fun a q' q ↦ blochFibre (c' a) (c'' a) (planeWave q')
      (Γ₀ a q)) g₀)
    (hk : IsTorusReadingShift K k R L R₁ L₁) (hk' : IsTorusReadingShift K k' R L R₂ L₂)
    (hk₂ : IsTorusReadingShift K k₂ R L R₃ L₃) :
    IsTorusSymbolOn l K R L (fun a q' q ↦ blochFibre (c a) (c'' a) (planeWave q')
      (Γ₂ a q ∘ₗ F₀ a q + Γ₁' a q ∘ₗ F₁ a q + Γ₁ a q ∘ₗ F₁' a q + Γ₀ a q ∘ₗ F₂ a q))
      fun p' p ↦ t₂ p' p ∘ₗ f₀ p' p + t₁' (p' + k • p) p ∘ₗ s₁ p' p +
        t₁ (p' + k' • p) p ∘ₗ s₁' p' p + g₀ (p' + k₂ • p) p ∘ₗ s₂ p' p := by
  have := IsModuleTopology.toContinuousAdd ℂ ((D → V') →ₗ[ℂ] (D'' → U'))
  exact ((((blochFibre_comp_of_isIntertwiningMap hF₀ hf₀ ht₂).add
    (blochFibre_comp k hF₁ hs₁ ht₁' hk)).add (blochFibre_comp k' hF₁' hs₁' ht₁ hk')).add
    (blochFibre_comp k₂ hF₂ hs₂ hg₀ hk₂)).congr (fun _ _ _ ↦ by simp only [blochFibre_add])
    fun _ _ ↦ rfl

/-! ### The symbols of the terms of the expansion of the inverse -/

section Inverse

open scoped LinearMap.ModuleTopology

variable [FiniteDimensional ℂ V'] [Finite D]
  [TopologicalSpace ((D' → W') →ₗ[ℂ] (D → V'))] [IsModuleTopology ℂ ((D' → W') →ₗ[ℂ] (D → V'))]
  {B₀ : ∀ a, (Fin d → ZMod (K a)) → (Y' a → W') →ₗ[ℂ] (Y a → V')}
  {g₀ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → (D' → W') →ₗ[ℂ] (D → V')}

/-- **The symbol of the fibres of `B₀ T₁ B₀`** (Supplement `S-prop:bare-polarisation`, Step 2;
`S-sec:symbols`, "Symbols"): if `B₀_a(q)` commutes with the translations and `T₁_a(q)` shifts the
quasi-momenta by `k ψ_q`, and the fibres at the plane waves of `B₀` and `T₁` have the symbols
`g₀` and `s` on `(R, L)`, and those of `B₀` the symbol `g₀` also on a reading `(R₁, L₁)` into which
`(R, L)` shifts by `k`, then the fibres of `B₀ T₁ B₀` have the symbol
`g₀(p' + k p, p) s(p', p) g₀(p', p)` on `(R, L)`: the composite of `T₁ B₀`, which shifts the
quasi-momenta by `k ψ_q`, with `B₀`. -/
theorem IsTorusSymbolOn.blochFibre_comp_comp (k : ℤ)
    {T₁ : ∀ a, (Fin d → ZMod (K a)) → (Y a → V') →ₗ[ℂ] (Y' a → W')}
    (hB₀ : ∀ᶠ a in l, ∀ q : Fin d → ZMod (K a),
      (translation ℂ W' (Fin d → ZMod (K a)) (Y' a)).IsIntertwiningMap
        (translation ℂ V' (Fin d → ZMod (K a)) (Y a)) (B₀ a q))
    (hT₁ : ∀ᶠ a in l, ∀ q : Fin d → ZMod (K a),
      (translation ℂ V' (Fin d → ZMod (K a)) (Y a)).IsTwistedIntertwiningMap
        (translation ℂ W' (Fin d → ZMod (K a)) (Y' a)) (planeWave (k • q)) (T₁ a q))
    {s : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → (D → V') →ₗ[ℂ] (D' → W')}
    (hg₀ : IsTorusSymbolOn l K R L (fun a q' q ↦ blochFibre (c' a) (c a) (planeWave q')
      (B₀ a q)) g₀)
    (hs : IsTorusSymbolOn l K R L (fun a q' q ↦ blochFibre (c a) (c' a) (planeWave q')
      (T₁ a q)) s)
    (hg₀₁ : IsTorusSymbolOn l K R₁ L₁ (fun a q' q ↦ blochFibre (c' a) (c a) (planeWave q')
      (B₀ a q)) g₀)
    (hk : IsTorusReadingShift K k R L R₁ L₁) :
    IsTorusSymbolOn l K R L (fun a q' q ↦ blochFibre (c' a) (c a) (planeWave q')
      (B₀ a q ∘ₗ T₁ a q ∘ₗ B₀ a q)) fun p' p ↦ g₀ (p' + k • p) p ∘ₗ s p' p ∘ₗ g₀ p' p :=
  blochFibre_comp k ((hB₀.and hT₁).mono fun _ ha q ↦ by
    simpa using (ha.2 q).comp (ha.1 q).isTwistedIntertwiningMap)
    (blochFibre_comp_of_isIntertwiningMap hB₀ hg₀ hs) hg₀₁ hk

/-- **The symbol of the fibres of `B₀ T₁' B₀ T₁ B₀`** (Supplement `S-prop:bare-polarisation`,
Step 2; `S-sec:symbols`, "Symbols"): if `B₀_a(q)` commutes with the translations and `T₁`, `T₁'`
shift the quasi-momenta by `k ψ_q`, `k' ψ_q`, and the fibres at the plane waves of `B₀` and `T₁`
have the symbols `g₀` and `s` on `(R, L)`, those of `B₀` the symbol `g₀` also on a reading
`(R₁, L₁)` into which `(R, L)` shifts by `k` and by `k + k'`, and those of `T₁'` the symbol `s'` on
a reading `(R₂, L₂)` into which `(R, L)` shifts by `k`, then the fibres of `B₀ T₁' B₀ T₁ B₀` have
the symbol `g₀(p' + k p + k' p, p) s'(p' + k p, p) g₀(p' + k p, p) s(p', p) g₀(p', p)` on `(R, L)`:
the composite of `B₀ T₁ B₀` (`blochFibre_comp_comp`), which shifts the quasi-momenta by `k ψ_q`,
with `B₀ T₁'`. -/
theorem IsTorusSymbolOn.blochFibre_comp_comp_comp_comp (k k' : ℤ)
    {T₁ T₁' : ∀ a, (Fin d → ZMod (K a)) → (Y a → V') →ₗ[ℂ] (Y' a → W')}
    (hB₀ : ∀ᶠ a in l, ∀ q : Fin d → ZMod (K a),
      (translation ℂ W' (Fin d → ZMod (K a)) (Y' a)).IsIntertwiningMap
        (translation ℂ V' (Fin d → ZMod (K a)) (Y a)) (B₀ a q))
    (hT₁ : ∀ᶠ a in l, ∀ q : Fin d → ZMod (K a),
      (translation ℂ V' (Fin d → ZMod (K a)) (Y a)).IsTwistedIntertwiningMap
        (translation ℂ W' (Fin d → ZMod (K a)) (Y' a)) (planeWave (k • q)) (T₁ a q))
    (hT₁' : ∀ᶠ a in l, ∀ q : Fin d → ZMod (K a),
      (translation ℂ V' (Fin d → ZMod (K a)) (Y a)).IsTwistedIntertwiningMap
        (translation ℂ W' (Fin d → ZMod (K a)) (Y' a)) (planeWave (k' • q)) (T₁' a q))
    {s s' : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → (D → V') →ₗ[ℂ] (D' → W')}
    (hg₀ : IsTorusSymbolOn l K R L (fun a q' q ↦ blochFibre (c' a) (c a) (planeWave q')
      (B₀ a q)) g₀)
    (hs : IsTorusSymbolOn l K R L (fun a q' q ↦ blochFibre (c a) (c' a) (planeWave q')
      (T₁ a q)) s)
    (hg₀₁ : IsTorusSymbolOn l K R₁ L₁ (fun a q' q ↦ blochFibre (c' a) (c a) (planeWave q')
      (B₀ a q)) g₀)
    (hs' : IsTorusSymbolOn l K R₂ L₂ (fun a q' q ↦ blochFibre (c a) (c' a) (planeWave q')
      (T₁' a q)) s')
    (hk : IsTorusReadingShift K k R L R₁ L₁) (hkk' : IsTorusReadingShift K (k + k') R L R₁ L₁)
    (hk₂ : IsTorusReadingShift K k R L R₂ L₂) :
    IsTorusSymbolOn l K R L (fun a q' q ↦ blochFibre (c' a) (c a) (planeWave q')
      (B₀ a q ∘ₗ T₁' a q ∘ₗ B₀ a q ∘ₗ T₁ a q ∘ₗ B₀ a q)) fun p' p ↦
        g₀ (p' + k • p + k' • p) p ∘ₗ s' (p' + k • p) p ∘ₗ g₀ (p' + k • p) p ∘ₗ s p' p ∘ₗ
          g₀ p' p :=
  blochFibre_comp (T := fun a q ↦ B₀ a q ∘ₗ T₁ a q ∘ₗ B₀ a q)
    (T' := fun a q ↦ B₀ a q ∘ₗ T₁' a q) k
    ((hB₀.and hT₁).mono fun _ ha q ↦ by
      simpa using (ha.1 q).isTwistedIntertwiningMap.comp
        ((ha.2 q).comp (ha.1 q).isTwistedIntertwiningMap))
    (blochFibre_comp_comp k hB₀ hT₁ hg₀ hs hg₀₁ hk)
    (blochFibre_comp (R := {x | x ∈ R₂ ∧ (x.1 + k' • x.2, x.2) ∈ R₁})
      (L := fun a q' q ↦ L₂ a q' q ∧ L₁ a (q' + k' • q) q) k' hT₁'
      (hs'.mono (fun _ hx ↦ hx.1) fun _ _ _ hq ↦ hq.1) hg₀₁
      ⟨fun _ hx ↦ hx.2, fun _ _ _ hq ↦ hq.2⟩)
    ⟨fun x hx ↦ ⟨hk₂.regular x hx, by simpa only [add_smul, add_assoc] using hkk'.regular x hx⟩,
      fun a q' q hq ↦ ⟨hk₂.labels a q' q hq, by
        simpa only [add_smul, add_assoc] using hkk'.labels a q' q hq⟩⟩

/-- **The symbol of the fibres of the term of first order of the expansion of the inverse**
(Supplement `S-prop:bare-polarisation`, Step 2; `S-sec:symbols`, "Symbols"): if `B₀_a(q)` commutes
with the translations and `T₁_a(q)` shifts the quasi-momenta by `k ψ_q`, and the fibres at the
plane waves of `B₀` and `T₁` have the symbols `g₀` and `s` on `(R, L)`, and those of `B₀` the
symbol `g₀` also on a reading `(R₁, L₁)` into which `(R, L)` shifts by `k`, then the fibres of
`-B₀ T₁ B₀` have the symbol `-g₀(p' + k p, p) s(p', p) g₀(p', p)` on `(R, L)`
(`blochFibre_comp_comp`). -/
theorem IsTorusSymbolOn.blochFibre_inverse (k : ℤ)
    {T₁ : ∀ a, (Fin d → ZMod (K a)) → (Y a → V') →ₗ[ℂ] (Y' a → W')}
    (hB₀ : ∀ᶠ a in l, ∀ q : Fin d → ZMod (K a),
      (translation ℂ W' (Fin d → ZMod (K a)) (Y' a)).IsIntertwiningMap
        (translation ℂ V' (Fin d → ZMod (K a)) (Y a)) (B₀ a q))
    (hT₁ : ∀ᶠ a in l, ∀ q : Fin d → ZMod (K a),
      (translation ℂ V' (Fin d → ZMod (K a)) (Y a)).IsTwistedIntertwiningMap
        (translation ℂ W' (Fin d → ZMod (K a)) (Y' a)) (planeWave (k • q)) (T₁ a q))
    {s : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → (D → V') →ₗ[ℂ] (D' → W')}
    (hg₀ : IsTorusSymbolOn l K R L (fun a q' q ↦ blochFibre (c' a) (c a) (planeWave q')
      (B₀ a q)) g₀)
    (hs : IsTorusSymbolOn l K R L (fun a q' q ↦ blochFibre (c a) (c' a) (planeWave q')
      (T₁ a q)) s)
    (hg₀₁ : IsTorusSymbolOn l K R₁ L₁ (fun a q' q ↦ blochFibre (c' a) (c a) (planeWave q')
      (B₀ a q)) g₀)
    (hk : IsTorusReadingShift K k R L R₁ L₁) :
    IsTorusSymbolOn l K R L (fun a q' q ↦ blochFibre (c' a) (c a) (planeWave q')
      (-(B₀ a q ∘ₗ T₁ a q ∘ₗ B₀ a q))) fun p' p ↦ -(g₀ (p' + k • p) p ∘ₗ s p' p ∘ₗ g₀ p' p) := by
  have := IsModuleTopology.isTopologicalAddGroup ℂ ((D' → W') →ₗ[ℂ] (D → V'))
  exact (blochFibre_comp_comp k hB₀ hT₁ hg₀ hs hg₀₁ hk).neg.congr
    (fun _ _ _ ↦ (blochFibre_neg ..).symm) fun _ _ ↦ rfl

/-- **The symbol of the fibres of the terms of second order of the expansion of the inverse**
(Supplement `S-prop:bare-polarisation`, Step 2; `S-sec:symbols`, "Symbols"): if `B₀_a(q)` commutes
with the translations and `T₁`, `T₁'`, `T₂` shift the quasi-momenta by `k ψ_q`, `k' ψ_q`,
`k₂ ψ_q`, with fibre symbols `g₀`, `s₁`, `s₁'`, `s₂` on `(R, L)`, and with `g₀` also on a reading
`(R₁, L₁)` into which `(R, L)` shifts by `k`, `k'`, `k + k'` and `k₂`, `s₁` on a reading
`(R₂, L₂)` into which it shifts by `k'`, `s₁'` on a reading `(R₃, L₃)` into which it shifts by
`k`, then the fibres of `B₀ T₁' B₀ T₁ B₀ + B₀ T₁ B₀ T₁' B₀ - B₀ T₂ B₀` have the symbol
`g₀(p' + k p + k' p, p) s₁'(p' + k p, p) g₀(p' + k p, p) s₁(p', p) g₀(p', p) +
g₀(p' + k' p + k p, p) s₁(p' + k' p, p) g₀(p' + k' p, p) s₁'(p', p) g₀(p', p) -
g₀(p' + k₂ p, p) s₂(p', p) g₀(p', p)` on `(R, L)` (`blochFibre_comp_comp_comp_comp`,
`blochFibre_comp_comp`). -/
theorem IsTorusSymbolOn.blochFibre_inverse₂ (k k' k₂ : ℤ)
    {T₁ T₁' T₂ : ∀ a, (Fin d → ZMod (K a)) → (Y a → V') →ₗ[ℂ] (Y' a → W')}
    (hB₀ : ∀ᶠ a in l, ∀ q : Fin d → ZMod (K a),
      (translation ℂ W' (Fin d → ZMod (K a)) (Y' a)).IsIntertwiningMap
        (translation ℂ V' (Fin d → ZMod (K a)) (Y a)) (B₀ a q))
    (hT₁ : ∀ᶠ a in l, ∀ q : Fin d → ZMod (K a),
      (translation ℂ V' (Fin d → ZMod (K a)) (Y a)).IsTwistedIntertwiningMap
        (translation ℂ W' (Fin d → ZMod (K a)) (Y' a)) (planeWave (k • q)) (T₁ a q))
    (hT₁' : ∀ᶠ a in l, ∀ q : Fin d → ZMod (K a),
      (translation ℂ V' (Fin d → ZMod (K a)) (Y a)).IsTwistedIntertwiningMap
        (translation ℂ W' (Fin d → ZMod (K a)) (Y' a)) (planeWave (k' • q)) (T₁' a q))
    (hT₂ : ∀ᶠ a in l, ∀ q : Fin d → ZMod (K a),
      (translation ℂ V' (Fin d → ZMod (K a)) (Y a)).IsTwistedIntertwiningMap
        (translation ℂ W' (Fin d → ZMod (K a)) (Y' a)) (planeWave (k₂ • q)) (T₂ a q))
    {s₁ s₁' s₂ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → (D → V') →ₗ[ℂ] (D' → W')}
    (hg₀ : IsTorusSymbolOn l K R L (fun a q' q ↦ blochFibre (c' a) (c a) (planeWave q')
      (B₀ a q)) g₀)
    (hs₁ : IsTorusSymbolOn l K R L (fun a q' q ↦ blochFibre (c a) (c' a) (planeWave q')
      (T₁ a q)) s₁)
    (hs₁' : IsTorusSymbolOn l K R L (fun a q' q ↦ blochFibre (c a) (c' a) (planeWave q')
      (T₁' a q)) s₁')
    (hs₂ : IsTorusSymbolOn l K R L (fun a q' q ↦ blochFibre (c a) (c' a) (planeWave q')
      (T₂ a q)) s₂)
    (hg₀₁ : IsTorusSymbolOn l K R₁ L₁ (fun a q' q ↦ blochFibre (c' a) (c a) (planeWave q')
      (B₀ a q)) g₀)
    (hs₁₂ : IsTorusSymbolOn l K R₂ L₂ (fun a q' q ↦ blochFibre (c a) (c' a) (planeWave q')
      (T₁ a q)) s₁)
    (hs₁'₃ : IsTorusSymbolOn l K R₃ L₃ (fun a q' q ↦ blochFibre (c a) (c' a) (planeWave q')
      (T₁' a q)) s₁')
    (hk₁ : ∀ j ∈ ({k, k', k + k', k₂} : Finset ℤ), IsTorusReadingShift K j R L R₁ L₁)
    (hk₂ : IsTorusReadingShift K k' R L R₂ L₂) (hk₃ : IsTorusReadingShift K k R L R₃ L₃) :
    IsTorusSymbolOn l K R L (fun a q' q ↦ blochFibre (c' a) (c a) (planeWave q')
      (B₀ a q ∘ₗ T₁' a q ∘ₗ B₀ a q ∘ₗ T₁ a q ∘ₗ B₀ a q +
        B₀ a q ∘ₗ T₁ a q ∘ₗ B₀ a q ∘ₗ T₁' a q ∘ₗ B₀ a q - B₀ a q ∘ₗ T₂ a q ∘ₗ B₀ a q))
      fun p' p ↦
        g₀ (p' + k • p + k' • p) p ∘ₗ s₁' (p' + k • p) p ∘ₗ g₀ (p' + k • p) p ∘ₗ s₁ p' p ∘ₗ
            g₀ p' p +
          g₀ (p' + k' • p + k • p) p ∘ₗ s₁ (p' + k' • p) p ∘ₗ g₀ (p' + k' • p) p ∘ₗ
            s₁' p' p ∘ₗ g₀ p' p -
          g₀ (p' + k₂ • p) p ∘ₗ s₂ p' p ∘ₗ g₀ p' p := by
  have := IsModuleTopology.isTopologicalAddGroup ℂ ((D' → W') →ₗ[ℂ] (D → V'))
  exact (((blochFibre_comp_comp_comp_comp k k' hB₀ hT₁ hT₁' hg₀ hs₁ hg₀₁ hs₁'₃
      (hk₁ k (by simp)) (hk₁ (k + k') (by simp)) hk₃).add
    (blochFibre_comp_comp_comp_comp k' k hB₀ hT₁' hT₁ hg₀ hs₁' hg₀₁ hs₁₂ (hk₁ k' (by simp))
      (add_comm k k' ▸ hk₁ (k + k') (by simp)) hk₂)).sub
    (blochFibre_comp_comp k₂ hB₀ hT₂ hg₀ hs₂ hg₀₁ (hk₁ k₂ (by simp)))).congr
    (fun _ _ _ ↦ by simp only [blochFibre_add, blochFibre_sub]) fun _ _ ↦ rfl

end Inverse

end CoreLean.WilsonLoop
