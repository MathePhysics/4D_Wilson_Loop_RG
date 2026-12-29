module

public import CoreLean.WilsonLoop.Core.BilinearBlochSymbolApply
public import CoreLean.WilsonLoop.Core.BlochVertexFieldMap
public import CoreLean.WilsonLoop.ForMathlib.LinearAlgebra.Complex.RealFormPiCompLeft
public import CoreLean.WilsonLoop.ForMathlib.LinearAlgebra.Complex.RealFormPiMap
public import CoreLean.WilsonLoop.ForMathlib.LinearAlgebra.Complex.RealFormProd
public import CoreLean.WilsonLoop.ForMathlib.RepresentationTheory.BlochFibrePointwise

/-!
# Maps of the fields with symbols

The maps `Φ` of the fields along which the operators of a step are read, such as the current `J(V)`
and the field `H(V)ᵀ J(V)` of Core `def:landau-operators`(iii), vanish at `0`, commute with the
translations, and their first and second derivatives at `0` have symbols at the Bloch waves
(Supplement `S-sec:symbols`, "Symbols"; `S-lem:top-taylor` (i)).  This file collects these
properties in one structure and proves the rules for it: a product `A(z) J(z)` of a covariant family
of operators and such a map is one, a pair `(z, w(z))` is one, and a Bloch vertex family read along
one is a Bloch vertex family.

For the product only the value and the first vertices of `A` at `0` occur, since `J(0) = 0`.

## Main definitions

* `IsBlochFieldMapOn`: the structure, on a reading of the symbols; `IsBlochFibreFieldMapAlong` at
  every pair of labels.

## Main statements

* `IsBlochVertexFamilyOn.comp_isBlochFieldMapOn`: the family `y ↦ A(Φ(y))`;
  `IsBlochVertexFamilyOn.comp_field`: along a linear map of the fields.
* `IsBlochFieldMapOn.clm_apply`: **the product `z ↦ A(z) J(z)`**.
* `IsBlochFibreFieldMapAlong.clm_apply_family`: the same with a Bloch vertex family `A`.
* `IsBlochFieldMapOn.fieldPair`: the pair `z ↦ (z, w(z))`.

## References

Core `def:landau-operators`(iii).  Supplement `S-sec:symbols` ("Symbols"), `S-eq:vertex-symbols`,
`S-lem:top-taylor` (i).
-/

@[expose] public section

open Filter AddAction Representation
open scoped Real Topology

noncomputable section

namespace CoreLean.WilsonLoop

open scoped LinearMap.ModuleTopology

section Def

variable {Dz Dz₁ Z' Z₁' : Type*} [AddCommGroup Z'] [Module ℂ Z'] [AddCommGroup Z₁'] [Module ℂ Z₁']
  {α : Type*} {K : α → ℕ} [∀ a, NeZero (K a)] {Yz Yz₁ Z Z₁ : α → Type*}
  [∀ a, AddAction (Site (K a)) (Yz a)] [∀ a, AddAction (Site (K a)) (Yz₁ a)]
  [∀ a, NormedAddCommGroup (Z a)] [∀ a, NormedSpace ℝ (Z a)]
  [∀ a, NormedAddCommGroup (Z₁ a)] [∀ a, NormedSpace ℝ (Z₁ a)]

/-- **A map of the fields with symbols** (Supplement `S-sec:symbols`, "Symbols"; `S-lem:top-taylor`
(i)): the maps `Φ_a` of the fields on the tori `(ℤ/K_a)⁴` vanish at `0`, commute near `0` with the
translations and are of class `C²` at `0`; their derivatives at `0` have the fibre symbol `t(p)`,
periodic, and continuous on the regular set `R`; and their second derivatives at `0` have the
bilinear symbol `t₂(p)` at the Bloch waves of `-q` and `q`, on `R` and at the labels `L`. -/
structure IsBlochFieldMapOn (R : Set (EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)))
    (L : ∀ a, Site (K a) → Site (K a) → Prop) (l : Filter α)
    (cz₁ : ∀ a, FundamentalChart (Site (K a)) Dz₁ (Yz₁ a))
    (cz : ∀ a, FundamentalChart (Site (K a)) Dz (Yz a))
    (ez₁ : ∀ a, RealForm (Z₁ a) (Yz₁ a → Z₁')) (ez : ∀ a, RealForm (Z a) (Yz a → Z'))
    (ζ₁ : ∀ a, Representation ℝ (Multiplicative (Site (K a))) (Z₁ a))
    (ζ : ∀ a, Representation ℝ (Multiplicative (Site (K a))) (Z a)) (Φ : ∀ a, Z₁ a → Z a)
    (t : EuclideanSpace ℝ (Fin 4) → (Dz₁ → Z₁') →ₗ[ℂ] (Dz → Z'))
    (t₂ : EuclideanSpace ℝ (Fin 4) → (Dz₁ → Z₁') →ₗ[ℂ] (Dz₁ → Z₁') →ₗ[ℂ] (Dz → Z')) : Prop where
  /-- The translations of the fields `Z₁` are those of the complex fields. -/
  isComplexification : ∀ a, (ez₁ a).IsComplexification (ζ₁ a)
    (translation ℂ Z₁' (Site (K a)) (Yz₁ a))
  map_zero : ∀ᶠ a in l, Φ a 0 = 0
  isEquivariantNear : ∀ᶠ a in l, (ζ₁ a).IsEquivariantNear (ζ a) (Φ a) 0
  contDiffAt : ∀ᶠ a in l, ContDiffAt ℝ 2 (Φ a) 0
  hasFibreSymbol : HasFibreSymbol l cz₁ cz
    (fun a ↦ (ez₁ a).extendHom (ez a) (fderiv ℝ (Φ a) 0 : Z₁ a →ₗ[ℝ] Z a)) t
  periodic : ∀ ℓ ∈ EuclideanSpace.cubicLattice (Fin 4) π, ∀ p, t (p + ℓ) = t p
  continuousOn : ContinuousOn
    (fun x : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) ↦ t x.2) R
  hasBlochSymbol₂ : HasBlochSymbol₂On l cz₁ cz R L
    (fun a ↦ complexFDeriv₂ (ez₁ a) (ez a) (Φ a)) t₂

/-- **A map of the fields with symbols at every pair of labels**, continuous everywhere:
`IsBlochFieldMapOn` for the reading of `IsBlochFibreFamilyAlong`.  The current is one. -/
abbrev IsBlochFibreFieldMapAlong (l : Filter α)
    (cz₁ : ∀ a, FundamentalChart (Site (K a)) Dz₁ (Yz₁ a))
    (cz : ∀ a, FundamentalChart (Site (K a)) Dz (Yz a))
    (ez₁ : ∀ a, RealForm (Z₁ a) (Yz₁ a → Z₁')) (ez : ∀ a, RealForm (Z a) (Yz a → Z'))
    (ζ₁ : ∀ a, Representation ℝ (Multiplicative (Site (K a))) (Z₁ a))
    (ζ : ∀ a, Representation ℝ (Multiplicative (Site (K a))) (Z a)) (Φ : ∀ a, Z₁ a → Z a)
    (t : EuclideanSpace ℝ (Fin 4) → (Dz₁ → Z₁') →ₗ[ℂ] (Dz → Z'))
    (t₂ : EuclideanSpace ℝ (Fin 4) → (Dz₁ → Z₁') →ₗ[ℂ] (Dz₁ → Z₁') →ₗ[ℂ] (Dz → Z')) : Prop :=
  IsBlochFieldMapOn Set.univ (fun _ _ _ ↦ True) l cz₁ cz ez₁ ez ζ₁ ζ Φ t t₂

end Def

section Comp

variable {D D' Dz Dz₁ V' W' Z' Z₁' : Type*} [AddCommGroup V'] [Module ℂ V'] [AddCommGroup W']
  [Module ℂ W'] [AddCommGroup Z'] [Module ℂ Z'] [AddCommGroup Z₁'] [Module ℂ Z₁']
  [Finite Dz] [Module.Finite ℂ Z']
  {α : Type*} {l : Filter α} {K : α → ℕ} [∀ a, NeZero (K a)] {Y Y' Yz Yz₁ V W Z Z₁ : α → Type*}
  [∀ a, AddAction (Site (K a)) (Y a)] [∀ a, AddAction (Site (K a)) (Y' a)]
  [∀ a, AddAction (Site (K a)) (Yz a)] [∀ a, AddAction (Site (K a)) (Yz₁ a)]
  [∀ a, NormedAddCommGroup (V a)] [∀ a, NormedSpace ℝ (V a)] [∀ a, NormedAddCommGroup (W a)]
  [∀ a, NormedSpace ℝ (W a)] [∀ a, NormedAddCommGroup (Z a)] [∀ a, NormedSpace ℝ (Z a)]
  [∀ a, FiniteDimensional ℝ (Z a)] [∀ a, NormedAddCommGroup (Z₁ a)] [∀ a, NormedSpace ℝ (Z₁ a)]
  [∀ a, FiniteDimensional ℝ (Z₁ a)]
  {c : ∀ a, FundamentalChart (Site (K a)) D (Y a)}
  {c' : ∀ a, FundamentalChart (Site (K a)) D' (Y' a)}
  {cz : ∀ a, FundamentalChart (Site (K a)) Dz (Yz a)}
  {cz₁ : ∀ a, FundamentalChart (Site (K a)) Dz₁ (Yz₁ a)}
  {e : ∀ a, RealForm (V a) (Y a → V')} {e' : ∀ a, RealForm (W a) (Y' a → W')}
  {ez : ∀ a, RealForm (Z a) (Yz a → Z')} {ez₁ : ∀ a, RealForm (Z₁ a) (Yz₁ a → Z₁')}
  {ζ : ∀ a, Representation ℝ (Multiplicative (Site (K a))) (Z a)}
  {ζ₁ : ∀ a, Representation ℝ (Multiplicative (Site (K a))) (Z₁ a)}
  {R : Finset ℤ → Set (EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4))}
  {L : ∀ a, Site (K a) → Site (K a) → Prop} [IsNegReading K (R ∅) L]
  {ρ : ∀ a, Representation ℝ (Multiplicative (Site (K a))) (V a)}
  {σ : ∀ a, Representation ℝ (Multiplicative (Site (K a))) (W a)}

/-- **A Bloch vertex family along a map of the fields with symbols**
(`IsBlochVertexFamilyOn.comp_fieldMap`). -/
theorem IsBlochVertexFamilyOn.comp_isBlochFieldMapOn (hR : IsShiftReading K R L)
    {A : ∀ a, Site (K a) → Z a → V a →L[ℝ] W a} {s : BlochVertexSymbols Dz Z' D V' D' W'}
    (h : IsBlochVertexFamilyOn R L l c c' cz e e' ez ζ ρ σ A s) {Φ : ∀ a, Z₁ a → Z a}
    {t : EuclideanSpace ℝ (Fin 4) → (Dz₁ → Z₁') →ₗ[ℂ] (Dz → Z')}
    {t₂ : EuclideanSpace ℝ (Fin 4) → (Dz₁ → Z₁') →ₗ[ℂ] (Dz₁ → Z₁') →ₗ[ℂ] (Dz → Z')}
    (hΦ : IsBlochFieldMapOn (R ∅) L l cz₁ cz ez₁ ez ζ₁ ζ Φ t t₂) :
    IsBlochVertexFamilyOn R L l c c' cz₁ e e' ez₁ ζ₁ ρ σ (fun a q z ↦ A a q (Φ a z))
      (s.compFieldMap t t₂) :=
  h.comp_fieldMap hR hΦ.isComplexification hΦ.map_zero hΦ.isEquivariantNear hΦ.contDiffAt
    hΦ.hasFibreSymbol hΦ.periodic hΦ.continuousOn hΦ.hasBlochSymbol₂

/-- **A Bloch vertex family along a linear map of the fields** (Supplement `S-sec:symbols`,
"Symbols", `S-eq:vertex-symbols`), such as `B ↦ Qᵀ B`: the linear maps `T_a` of the fields commute
with the translations and have the fibre symbol `t`, periodic, and continuous on the reading. -/
theorem IsBlochVertexFamilyOn.comp_field (hR : IsShiftReading K R L)
    {A : ∀ a, Site (K a) → Z a → V a →L[ℝ] W a} {s : BlochVertexSymbols Dz Z' D V' D' W'}
    (h : IsBlochVertexFamilyOn R L l c c' cz e e' ez ζ ρ σ A s)
    (hζ₁ : ∀ a, (ez₁ a).IsComplexification (ζ₁ a) (translation ℂ Z₁' (Site (K a)) (Yz₁ a)))
    {T : ∀ a, Z₁ a →L[ℝ] Z a}
    (hT : ∀ a, (ζ₁ a).IsIntertwiningMap (ζ a) (T a : Z₁ a →ₗ[ℝ] Z a))
    {t : EuclideanSpace ℝ (Fin 4) → (Dz₁ → Z₁') →ₗ[ℂ] (Dz → Z')}
    (ht : HasFibreSymbol l cz₁ cz
      (fun a ↦ (ez₁ a).extendHom (ez a) (T a : Z₁ a →ₗ[ℝ] Z a)) t)
    (hper : ∀ ℓ ∈ EuclideanSpace.cubicLattice (Fin 4) π, ∀ p, t (p + ℓ) = t p)
    (hcont : ContinuousOn
      (fun x : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) ↦ t x.2) (R ∅)) :
    IsBlochVertexFamilyOn R L l c c' cz₁ e e' ez₁ ζ₁ ρ σ (fun a q z ↦ A a q (T a z))
      (s.compFieldMap t 0) :=
  h.comp_isBlochFieldMapOn hR (Φ := fun a ↦ T a)
    { isComplexification := hζ₁
      map_zero := .of_forall fun a ↦ _root_.map_zero (T a)
      isEquivariantNear := .of_forall fun a g ↦ .of_forall fun z ↦ (hT a).isIntertwining g z
      contDiffAt := .of_forall fun a ↦ (T a).contDiff.contDiffAt
      hasFibreSymbol := by simpa only [ContinuousLinearMap.fderiv] using ht
      periodic := hper
      continuousOn := hcont
      hasBlochSymbol₂ := (HasBlochSymbol₂On.zero l cz₁ cz).congr'
        (.of_forall fun a ↦ complexFDeriv₂_continuousLinearMap _ _ (T a)) fun _ ↦ rfl }

end Comp

namespace IsBlochFieldMapOn

variable {R : Set (EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4))}

section Apply

variable {D Dz Dw V' W' Z' : Type*} [AddCommGroup V'] [Module ℂ V'] [AddCommGroup W']
  [Module ℂ W'] [AddCommGroup Z'] [Module ℂ Z'] [FiniteDimensional ℂ V'] [FiniteDimensional ℂ W']
  [Finite D] [Finite Dw]
  {α : Type*} {l : Filter α} {K : α → ℕ} [∀ a, NeZero (K a)]
  {L : ∀ a, Site (K a) → Site (K a) → Prop} {Y Yz Yw Z V W : α → Type*}
  [∀ a, AddAction (Site (K a)) (Y a)] [∀ a, AddAction (Site (K a)) (Yz a)]
  [∀ a, AddAction (Site (K a)) (Yw a)]
  [∀ a, NormedAddCommGroup (Z a)] [∀ a, NormedSpace ℝ (Z a)] [∀ a, FiniteDimensional ℝ (Z a)]
  [∀ a, NormedAddCommGroup (V a)] [∀ a, NormedSpace ℝ (V a)] [∀ a, FiniteDimensional ℝ (V a)]
  [∀ a, NormedAddCommGroup (W a)] [∀ a, NormedSpace ℝ (W a)]
  {c : ∀ a, FundamentalChart (Site (K a)) D (Y a)}
  {cz : ∀ a, FundamentalChart (Site (K a)) Dz (Yz a)}
  {cw : ∀ a, FundamentalChart (Site (K a)) Dw (Yw a)}
  {ez : ∀ a, RealForm (Z a) (Yz a → Z')} {ev : ∀ a, RealForm (V a) (Y a → V')}
  {ew : ∀ a, RealForm (W a) (Yw a → W')}
  {ζ : ∀ a, Representation ℝ (Multiplicative (Site (K a))) (Z a)}
  {ρ : ∀ a, Representation ℝ (Multiplicative (Site (K a))) (V a)}
  {σ : ∀ a, Representation ℝ (Multiplicative (Site (K a))) (W a)}

/-- **The product `z ↦ A(z) J(z)`** (Supplement `S-sec:symbols`, "Symbols"; `S-lem:top-taylor` (i)).
Let `J` be a map of the fields with the symbols `j₁`, `j₂`, and `A(z)` operators, covariant near `0`
and of class `C²` at `0`, whose values at `0` have the fibre symbol `a₀`, periodic, and continuous
on the regular set `R`, and whose first vertices at the Bloch waves of `-q` have at the plane wave
of `q` the symbols `a₁(p)`.  Then `z ↦ A(z) J(z)` is a map of the fields with the symbols
`a₀(p) j₁(p)` and

`(u, u') ↦ a₀(0) j₂(p)[u, u'] + a₁(p)[u] j₁(p) u' + a₁(-p)[u'] j₁(-p) u`

(`HasBlochSymbol₂On.clm_apply`).  The second vertices of `A` do not occur, as `J(0) = 0`. -/
theorem clm_apply [IsNegReading K R L] {J : ∀ a, Z a → V a}
    {j₁ : EuclideanSpace ℝ (Fin 4) → (Dz → Z') →ₗ[ℂ] (D → V')}
    {j₂ : EuclideanSpace ℝ (Fin 4) → (Dz → Z') →ₗ[ℂ] (Dz → Z') →ₗ[ℂ] (D → V')}
    (hJ : IsBlochFieldMapOn R L l cz c ez ev ζ ρ J j₁ j₂)
    (hρ : ∀ a, (ev a).IsComplexification (ρ a) (translation ℂ V' (Site (K a)) (Y a)))
    {A : ∀ a, Z a → V a →L[ℝ] W a} (hAe : ∀ᶠ a in l, (ζ a).IsCovariantNear (ρ a) (σ a) (A a) 0)
    (hA : ∀ᶠ a in l, ContDiffAt ℝ 2 (A a) 0)
    {a₀ : EuclideanSpace ℝ (Fin 4) → (D → V') →ₗ[ℂ] (Dw → W')}
    (hA₀ : HasFibreSymbol l c cw
      (fun a ↦ (ev a).extendHom (ew a) (A a 0 : V a →ₗ[ℝ] W a)) a₀)
    (hper : ∀ ℓ ∈ EuclideanSpace.cubicLattice (Fin 4) π, ∀ p, a₀ (p + ℓ) = a₀ p)
    (hcont : ContinuousOn
      (fun x : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) ↦ a₀ x.2) R)
    {a₁ : EuclideanSpace ℝ (Fin 4) → (Dz → Z') →ₗ[ℂ] (D → V') →ₗ[ℂ] (Dw → W')}
    (hA₁ : ∀ u, IsTorusSymbolOn l K R L (fun a _ q ↦ blochFibre (c a) (cw a) (planeWave q)
      (complexDerivMap (ez a) (ev a) (ew a) (A a) (blochWave (cz a) (planeWave (-q)) u)))
      fun _ p ↦ a₁ p u) :
    IsBlochFieldMapOn R L l cz cw ez ew ζ σ (fun a z ↦ A a z (J a z)) (fun p ↦ a₀ p ∘ₗ j₁ p)
      fun p ↦ (j₂ p).compr₂ (a₀ 0) +
        ((a₁ p).compl₂ (j₁ p) + ((a₁ (-p)).compl₂ (j₁ (-p))).flip) where
  isComplexification := hJ.isComplexification
  map_zero := hJ.map_zero.mono fun a ha ↦ by rw [ha, _root_.map_zero]
  isEquivariantNear := by
    filter_upwards [hJ.isEquivariantNear, hAe] with a h₁ h₂ g
    filter_upwards [h₁ g, h₂ g] with z hz hAz
    rw [hz]
    refine (LinearMap.congr_fun hAz _).trans ?_
    simp [linHom_apply]
  contDiffAt := by
    filter_upwards [hA, hJ.contDiffAt] with a h₁ h₂
    exact h₁.clm_apply h₂
  hasFibreSymbol := by
    have hJi : ∀ᶠ a in l, (translation ℂ Z' (Site (K a)) (Yz a)).IsIntertwiningMap
        (translation ℂ V' (Site (K a)) (Y a))
        ((ez a).extendHom (ev a) (fderiv ℝ (J a) 0 : Z a →ₗ[ℝ] V a)) := by
      filter_upwards [hJ.isEquivariantNear] with a ha
      exact (hJ.isComplexification a).isIntertwiningMap_extendHom (hρ a)
        ⟨fun g x ↦ by simpa using ha.fderiv_apply g x⟩
    filter_upwards [hJ.hasFibreSymbol.comp hA₀ hJi, hA, hJ.contDiffAt, hJ.map_zero]
      with a ha h₁ h₂ h₀ q
    rw [← ha q, ← RealForm.extendHom_comp]
    refine congrArg (fun T ↦ blochFibre _ _ _ ((ez a).extendHom (ew a) T))
      (LinearMap.ext fun x ↦ ?_)
    rw [fderiv_clm_apply (h₁.differentiableAt two_ne_zero) (h₂.differentiableAt two_ne_zero), h₀]
    simp
  periodic ℓ hℓ p := by simp only [hper ℓ hℓ p, hJ.periodic ℓ hℓ p]
  continuousOn := hcont.linearMap_comp hJ.continuousOn
  hasBlochSymbol₂ := hJ.hasBlochSymbol₂.clm_apply hJ.isComplexification hρ hA hJ.contDiffAt
    hJ.map_zero hJ.isEquivariantNear hA₀.eventually_blochFibre_zero hA₁
    (hJ.hasFibreSymbol.isTorusSymbolOn_external hJ.periodic hJ.continuousOn)

/-- **The product `z ↦ A(z) J(z)` with a Bloch vertex family `A` with symbols at every pair of
labels** is a map of the fields with symbols at every pair of labels
(`IsBlochFieldMapOn.clm_apply`): the value of `A` at `0` and its vertices at the labels `q' = q` are
read from the symbols of `A`. -/
theorem _root_.CoreLean.WilsonLoop.IsBlochFibreFieldMapAlong.clm_apply_family {J : ∀ a, Z a → V a}
    {j₁ : EuclideanSpace ℝ (Fin 4) → (Dz → Z') →ₗ[ℂ] (D → V')}
    {j₂ : EuclideanSpace ℝ (Fin 4) → (Dz → Z') →ₗ[ℂ] (Dz → Z') →ₗ[ℂ] (D → V')}
    (hJ : IsBlochFibreFieldMapAlong l cz c ez ev ζ ρ J j₁ j₂) {A : ∀ a, Z a → V a →L[ℝ] W a}
    {s : BlochVertexSymbols Dz Z' D V' Dw W'}
    (hA : IsBlochFibreFamilyAlong l c cw cz ev ew ez ζ ρ σ (fun a _ ↦ A a) s) :
    IsBlochFibreFieldMapAlong l cz cw ez ew ζ σ (fun a z ↦ A a z (J a z))
      (fun p ↦ s.f₀ p ∘ₗ j₁ p) fun p ↦ (j₂ p).compr₂ (s.f₀ 0) +
        ((s.g₁' p p).compl₂ (j₁ p) + ((s.g₁' (-p) (-p)).compl₂ (j₁ (-p))).flip) := by
  have h₀ : HasFibreSymbol l c cw
      (fun a ↦ (ev a).extendHom (ew a) (A a 0 : V a →ₗ[ℝ] W a)) s.f₀ :=
    IsTorusFibreSymbolAlong.hasFibreSymbol hA.symbol_zero
  have hc : Continuous fun x : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) ↦ s.f₀ x.2 := by
    have := IsTorusFibreSymbolAlong.continuous hA.symbol_zero
    exact this.comp (continuous_snd.prodMk (continuous_const (y := 0)))
  have h₁ (u : Dz → Z') := IsTorusFibreSymbolAlong.diag (hA.hasBlochVertexSymbols.vertex' u)
  refine IsBlochFieldMapOn.clm_apply hJ hA.isComplexification_left
    (hA.isCovariantNear.mono fun _ h ↦ h 0) (hA.contDiffAt.mono fun _ h ↦ h 0) h₀ ?_
    hc.continuousOn (a₁ := fun p ↦ s.g₁' p p) ?_
  · exact fun ℓ hℓ p ↦ hA.symbol_zero.periodic_left ℓ hℓ p 0
  · exact h₁

end Apply

section Pair

variable {Dz Z' U' Z₀ U₀ : Type*} [AddCommGroup Z'] [Module ℂ Z'] [AddCommGroup U'] [Module ℂ U']
  [NormedAddCommGroup Z₀] [NormedSpace ℝ Z₀] [FiniteDimensional ℝ Z₀]
  [NormedAddCommGroup U₀] [InnerProductSpace ℝ U₀] [FiniteDimensional ℝ U₀] [Finite Dz]
  {α : Type*} {l : Filter α} {K : α → ℕ} [∀ a, NeZero (K a)]
  {L : ∀ a, Site (K a) → Site (K a) → Prop} {Yz : α → Type*}
  [∀ a, Fintype (Yz a)] [∀ a, AddAction (Site (K a)) (Yz a)]
  {cz : ∀ a, FundamentalChart (Site (K a)) Dz (Yz a)} {eZ : RealForm Z₀ Z'} {eU : RealForm U₀ U'}

/-- **The pair `z ↦ (z, w(z))`** of a field and a map `w` of the fields with symbols, valued in the
`ℓ²` functions, as a map to the fields of pairs.  The operators `Δ^{(2)}(V, J(V))` of Core
`def:landau-operators`(iii) are read along such a pair. -/
theorem fieldPair {w : ∀ a, (Yz a → Z₀) → PiLp 2 fun _ : Yz a ↦ U₀}
    {t : EuclideanSpace ℝ (Fin 4) → (Dz → Z') →ₗ[ℂ] (Dz → U')}
    {t₂ : EuclideanSpace ℝ (Fin 4) → (Dz → Z') →ₗ[ℂ] (Dz → Z') →ₗ[ℂ] (Dz → U')}
    (hw : IsBlochFieldMapOn R L l cz cz (fun a ↦ RealForm.pi fun _ : Yz a ↦ eZ)
      (fun a ↦ RealForm.piLp (fun _ : Yz a ↦ eU) 2)
      (fun a ↦ translation ℝ Z₀ (Site (K a)) (Yz a))
      (fun a ↦ translationL2 ℝ U₀ (Site (K a)) (Yz a)) w t t₂) :
    IsBlochFieldMapOn R L l cz cz (fun a ↦ RealForm.pi fun _ : Yz a ↦ eZ)
      (fun a ↦ RealForm.pi fun _ : Yz a ↦ eZ.prod eU)
      (fun a ↦ translation ℝ Z₀ (Site (K a)) (Yz a))
      (fun a ↦ translation ℝ (Z₀ × U₀) (Site (K a)) (Yz a))
      (fun a z x ↦ (z x, (w a z).ofLp x))
      (fun p ↦ (LinearMap.inl ℂ Z' U').compLeft Dz + (LinearMap.inr ℂ Z' U').compLeft Dz ∘ₗ t p)
      fun p ↦ (t₂ p).compr₂ ((LinearMap.inr ℂ Z' U').compLeft Dz) := by
  have := eZ.finiteDimensional_complex
  have := eU.finiteDimensional_complex
  -- the pair as a sum of continuous linear maps of `z` and of `w(z)`
  let I (a : α) : (Yz a → Z₀) →L[ℝ] (Yz a → Z₀ × U₀) :=
    LinearMap.toContinuousLinearMap ((LinearMap.inl ℝ Z₀ U₀).compLeft (Yz a))
  let T (a : α) : (PiLp 2 fun _ : Yz a ↦ U₀) →L[ℝ] (Yz a → Z₀ × U₀) :=
    LinearMap.toContinuousLinearMap ((LinearMap.inr ℝ Z₀ U₀).compLeft (Yz a) ∘ₗ
      (WithLp.linearEquiv 2 ℝ (Yz a → U₀)).toLinearMap)
  have hsum (a : α) : (fun (z : Yz a → Z₀) x ↦ (z x, (w a z).ofLp x)) =
      fun z ↦ I a z + T a (w a z) :=
    funext fun z ↦ funext fun x ↦ Prod.ext (add_zero _).symm (zero_add _).symm
  have hIe (a : α) : (RealForm.pi fun _ : Yz a ↦ eZ).extendHom
      (RealForm.pi fun _ : Yz a ↦ eZ.prod eU) (I a : _ →ₗ[ℝ] _) =
        (LinearMap.inl ℂ Z' U').compLeft (Yz a) := by
    rw [LinearMap.coe_toContinuousLinearMap, RealForm.pi_extendHom_compLeft, RealForm.extendHom_inl]
  have hTe (a : α) : (RealForm.piLp (fun _ : Yz a ↦ eU) 2).extendHom
      (RealForm.pi fun _ : Yz a ↦ eZ.prod eU) (T a : _ →ₗ[ℝ] _) =
        (LinearMap.inr ℂ Z' U').compLeft (Yz a) := by
    rw [LinearMap.coe_toContinuousLinearMap, RealForm.piLp_extendHom, LinearMap.comp_assoc,
      LinearEquiv.comp_symm, LinearMap.comp_id, RealForm.pi_extendHom_compLeft,
      RealForm.extendHom_inr]
  have hz (a : α) := RealForm.isComplexification_translation (Site (K a)) (Yz a) eZ
  have hU (a : α) := RealForm.isComplexification_translationL2 (Site (K a)) (Yz a) eU
  rw [show (fun a (z : Yz a → Z₀) x ↦ (z x, (w a z).ofLp x)) = fun a z ↦ I a z + T a (w a z) from
    funext hsum]
  refine ⟨hz, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · filter_upwards [hw.map_zero] with a ha
    simp only [ha, _root_.map_zero, add_zero]
  · filter_upwards [hw.isEquivariantNear] with a ha g
    filter_upwards [ha g] with z hz
    rw [← congrFun (hsum a), ← congrFun (hsum a), hz]
    rfl
  · filter_upwards [hw.contDiffAt] with a ha
    exact (I a).contDiff.contDiffAt.add ((T a).contDiff.contDiffAt.comp _ ha)
  · have hwi : ∀ᶠ a in l, (translation ℂ Z' (Site (K a)) (Yz a)).IsIntertwiningMap
        (translation ℂ U' (Site (K a)) (Yz a)) ((RealForm.pi fun _ : Yz a ↦ eZ).extendHom
          (RealForm.piLp (fun _ : Yz a ↦ eU) 2)
          (fderiv ℝ (w a) 0 : (Yz a → Z₀) →ₗ[ℝ] PiLp 2 fun _ : Yz a ↦ U₀)) := by
      filter_upwards [hw.isEquivariantNear] with a ha
      exact (hz a).isIntertwiningMap_extendHom (hU a)
        ⟨fun g x ↦ by simpa using ha.fderiv_apply g x⟩
    filter_upwards [hw.hasFibreSymbol, hwi, hw.contDiffAt] with a hta hwa hwda q
    have hd : fderiv ℝ (fun z ↦ I a z + T a (w a z)) 0 = I a + (T a).comp (fderiv ℝ (w a) 0) :=
      ((I a).hasFDerivAt.add ((T a).hasFDerivAt.comp 0
        (hwda.differentiableAt two_ne_zero).hasFDerivAt)).fderiv
    rw [hd, ContinuousLinearMap.toLinearMap_add, map_add, ContinuousLinearMap.toLinearMap_comp,
      RealForm.extendHom_comp _ (RealForm.piLp (fun _ : Yz a ↦ eU) 2), hIe, hTe, blochFibre_add,
      blochFibre_compLeft, hwa.blochFibre_comp, blochFibre_compLeft, hta]
  · intro ℓ hℓ p
    simp only [hw.periodic ℓ hℓ p]
  · exact continuousOn_const.add (continuousOn_const.linearMap_comp hw.continuousOn)
  · refine (hw.hasBlochSymbol₂.compr₂ (hw.isEquivariantNear.mono fun a ha ↦
      isIntertwiningMap_complexFDeriv₂ (hz a) (hU a) ha)
      (T := fun a ↦ (LinearMap.inr ℂ Z' U').compLeft (Yz a))
      (.of_forall fun a ↦ blochFibre_compLeft (cz a) (planeWave 0) _)).congr' ?_ fun _ ↦ rfl
    filter_upwards [hw.contDiffAt] with a ha
    have hT : ContDiffAt ℝ 2 (fun z ↦ T a (w a z)) 0 := (T a).contDiff.contDiffAt.comp _ ha
    rw [complexFDeriv₂_add _ _ (I a).contDiff.contDiffAt hT,
      complexFDeriv₂_continuousLinearMap, zero_add,
      complexFDeriv₂_clm_comp _ _ (RealForm.piLp (fun _ : Yz a ↦ eU) 2) _ ha, hTe]

end Pair

end IsBlochFieldMapOn

end CoreLean.WilsonLoop
