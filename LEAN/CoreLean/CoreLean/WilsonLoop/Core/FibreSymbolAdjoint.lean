module

public import CoreLean.WilsonLoop.Core.FibreSymbolUnique
public import CoreLean.WilsonLoop.ForMathlib.LinearAlgebra.Complex.RealFormSesq
public import CoreLean.WilsonLoop.ForMathlib.LinearAlgebra.Complex.RealFormTopology
public import CoreLean.WilsonLoop.ForMathlib.RepresentationTheory.BlochAdjoint
public import CoreLean.WilsonLoop.ForMathlib.RepresentationTheory.TwistedIntertwiningAdjoint

/-!
# The fibre symbol of the transpose of an operator

Supplement `S-sec:symbols`, "Symbols": the fibres at `U = 1` of the operators of the levels are
their symbols, and the symbol of the transpose `Tᵀ` of a real operator `T` is the conjugate
transpose of the symbol of `T`.

For real operators `T_m` between the `ℓ²` fields `PiLp 2 (X_m → E₀)`, `PiLp 2 (Y_m → E₀')` of a
family of tori, with values in real inner product spaces `E₀`, `E₀'` (for the levels, the Lie
algebra `𝔤`), the complex extensions to the fields with values in the complexifications `V₀`, `W₀`
(`𝔤^c`) carry the extended inner products `Σ_x b₀(f x, g x)` (`RealForm.sesqExtend_piLp_inner`),
for which the extension of `T_mᵀ` is the adjoint of that of `T_m` (`RealForm.adjoint_extendHom`).
The adjoint of a complex operator commuting with the translations commutes with them, and their
Bloch fibres at the plane wave of `q`, unitary, are adjoint for the extended inner products of the
cells (`Representation.IsIntertwiningMap.isAdjointPair_blochFibre`).  So if complex operators have
the fibre symbol `s`, their adjoints have the symbol `p ↦ s(p)^*`, the adjoint of `s(p)` for the
extended inner products of the cells (`RealForm.adjoint`, `HasFibreSymbol.realFormAdjoint`); the
extensions of `T_mᵀ` have the adjoint of the symbol of `T_m` (`HasFibreSymbol.adjoint`), and those
of `T_mᵀ F_m` the symbol `t(p)^* f(p)` (`HasFibreSymbol.adjoint_comp`): the symbols of the normal
equations `(Σ_i E_iᵀE_i) X = Σ_i E_iᵀF_i` of a system of equations `E_i X = F_i`, whose kernel is
the joint kernel of the `E_i` (`RealForm.ker_adjoint_comp_self_add_add`): "inverses, projections,
and Schur complements are taken fibrewise".

## Main statements

* `HasFibreSymbol.realFormAdjoint`: the symbol of the adjoints of complex operators is the
  adjoint of the symbol.
* `HasFibreSymbol.adjoint`: the symbol of the transposes is the adjoint of the symbol.
* `HasFibreSymbol.adjoint_comp`: the symbol of `Tᵀ F` is `t(p)^* f(p)`.
* `HasFibreSymbol.adjoint_comp_self`, `HasFibreSymbol.exists_adjoint_comp_self`: the Gram
  operators `Tᵀ T` have the symbol `t(p)^* t(p)`, continuous and periodic with `t`
  (`Continuous.realFormAdjoint_comp_self`).
* `HasFibreSymbol.adjoint_comp_comp`, `HasFibreSymbol.exists_adjoint_comp_comp`: the operators
  `Tᵀ M T` have the symbol `t(p)^* s(p) t(p)`, continuous and periodic with `t` and `s`.

## TODO

* `ZeroCouplingSetting.exists_hasFibreSymbol_chainLandauGramOne` (`LandauSymbolsKernel`) proves
  its three Gram symbols with `HasFibreSymbol.adjoint_comp`; rewire it to
  `HasFibreSymbol.exists_adjoint_comp_self`.

## References

* Supplement (`BALABAN_SUPPLEMENT.tex`) `S-sec:symbols` ("Symbols").
-/

@[expose] public section

open Filter Representation AddAction
open scoped ComplexConjugate

noncomputable section

namespace CoreLean.WilsonLoop

variable {ι : Type*} {l : Filter ι} {d : ℕ} {K : ι → ℕ} [∀ m, NeZero (K m)]
  {D D' E₀ E₀' V₀ W₀ : Type*} [Fintype D] [Fintype D']
  [NormedAddCommGroup E₀] [InnerProductSpace ℝ E₀] [FiniteDimensional ℝ E₀]
  [NormedAddCommGroup E₀'] [InnerProductSpace ℝ E₀'] [FiniteDimensional ℝ E₀']
  [AddCommGroup V₀] [Module ℂ V₀] [AddCommGroup W₀] [Module ℂ W₀]
  {X Y : ι → Type*} [∀ m, Fintype (X m)] [∀ m, Fintype (Y m)]
  [∀ m, AddAction (Fin d → ZMod (K m)) (X m)] [∀ m, AddAction (Fin d → ZMod (K m)) (Y m)]

/-- **The symbol of the adjoint is the adjoint of the symbol** (Supplement `S-sec:symbols`,
"Symbols"): if complex operators `T_m` from the `V₀`-valued fields of the tori to the `W₀`-valued
ones commute with the translations and have the fibre symbol `s`, then their adjoints `T_m^*` for
the extended `ℓ²` inner products of the fields along real forms `E₀`, `E₀'` of `V₀`, `W₀`
(`RealForm.adjoint`) have the symbol `p ↦ s(p)^*`, the adjoint for the extended inner products of
the cells.  The adjoints commute with the translations
(`Representation.IsIntertwiningMap.realFormAdjoint_translation`), the fibres at the plane waves of
adjoint operators are adjoint (`Representation.IsIntertwiningMap.isAdjointPair_blochFibre`), and
the adjoint is unique (`RealForm.eq_adjoint_of_isAdjointPair`). -/
theorem HasFibreSymbol.realFormAdjoint (e₀ : RealForm E₀ V₀) (e₀' : RealForm E₀' W₀)
    {c : ∀ m, FundamentalChart (Fin d → ZMod (K m)) D (X m)}
    {c' : ∀ m, FundamentalChart (Fin d → ZMod (K m)) D' (Y m)}
    {T : ∀ m, (X m → V₀) →ₗ[ℂ] (Y m → W₀)}
    {s : EuclideanSpace ℝ (Fin d) → (D → V₀) →ₗ[ℂ] (D' → W₀)}
    (h : HasFibreSymbol l c c' T s)
    (hT : ∀ᶠ m in l, (translation ℂ V₀ (Fin d → ZMod (K m)) (X m)).IsIntertwiningMap
      (translation ℂ W₀ (Fin d → ZMod (K m)) (Y m)) (T m)) :
    HasFibreSymbol l c' c
      (fun m ↦ (RealForm.piLp (fun _ ↦ e₀) 2).adjoint (RealForm.piLp (fun _ ↦ e₀') 2) (T m))
      fun p ↦ (RealForm.piLp (fun _ : D ↦ e₀) 2).adjoint (RealForm.piLp (fun _ : D' ↦ e₀') 2)
        (s p) := by
  filter_upwards [h, hT] with m hm hTm q
  have : NeZero (Fintype.card (Fin d → ZMod (K m)) : ℂ) :=
    ⟨Nat.cast_ne_zero.2 Fintype.card_ne_zero⟩
  refine RealForm.eq_adjoint_of_isAdjointPair _ _ ?_
  rw [← hm q, RealForm.sesqExtend_piLp_inner, RealForm.sesqExtend_piLp_inner]
  refine hTm.isAdjointPair_blochFibre (c := c m) (c' := c' m)
    (hTm.realFormAdjoint_translation e₀ e₀') ?_ fun x ↦ AddChar.mul_conj_apply _ x
  rw [← RealForm.sesqExtend_piLp_inner, ← RealForm.sesqExtend_piLp_inner]
  exact RealForm.isAdjointPair_adjoint _ _ _

/-- **The symbol of the transposes is the adjoint of the symbol** (Supplement `S-sec:symbols`,
"Symbols").  Let `T_m` be real operators between the `ℓ²` fields of the tori with values in real
forms `E₀`, `E₀'` of `V₀`, `W₀`, whose complex extensions commute with the translations and have
the fibre symbol `s`.  Then the extensions of the transposes `T_mᵀ` (`LinearMap.adjoint`) have the
fibre symbol `p ↦ s(p)^*`, the adjoint of `s(p)` for the extended inner products of the cells
(`RealForm.adjoint`): the extension of `T_mᵀ` is the adjoint of the extension of `T_m`
(`RealForm.adjoint_extendHom`, `HasFibreSymbol.realFormAdjoint`). -/
theorem HasFibreSymbol.adjoint (e₀ : RealForm E₀ V₀) (e₀' : RealForm E₀' W₀)
    {c : ∀ m, FundamentalChart (Fin d → ZMod (K m)) D (X m)}
    {c' : ∀ m, FundamentalChart (Fin d → ZMod (K m)) D' (Y m)}
    {T : ∀ m, (PiLp 2 fun _ : X m ↦ E₀) →ₗ[ℝ] (PiLp 2 fun _ : Y m ↦ E₀')}
    {s : EuclideanSpace ℝ (Fin d) → (D → V₀) →ₗ[ℂ] (D' → W₀)}
    (h : HasFibreSymbol l c c' (fun m ↦
      (RealForm.piLp (fun _ ↦ e₀) 2).extendHom (RealForm.piLp (fun _ ↦ e₀') 2) (T m)) s)
    (hT : ∀ᶠ m in l, (translation ℂ V₀ (Fin d → ZMod (K m)) (X m)).IsIntertwiningMap
      (translation ℂ W₀ (Fin d → ZMod (K m)) (Y m))
      ((RealForm.piLp (fun _ ↦ e₀) 2).extendHom (RealForm.piLp (fun _ ↦ e₀') 2) (T m))) :
    HasFibreSymbol l c' c (fun m ↦
      (RealForm.piLp (fun _ ↦ e₀') 2).extendHom (RealForm.piLp (fun _ ↦ e₀) 2) (T m).adjoint)
      fun p ↦ (RealForm.piLp (fun _ : D ↦ e₀) 2).adjoint (RealForm.piLp (fun _ : D' ↦ e₀') 2)
        (s p) := by
  simpa only [RealForm.adjoint_extendHom] using h.realFormAdjoint e₀ e₀' hT

section Comp

variable {D'' E₀'' U₀ : Type*} [Fintype D''] [NormedAddCommGroup E₀''] [InnerProductSpace ℝ E₀'']
  [FiniteDimensional ℝ E₀''] [AddCommGroup U₀] [Module ℂ U₀] {Z : ι → Type*} [∀ m, Fintype (Z m)]
  [∀ m, AddAction (Fin d → ZMod (K m)) (Z m)]

omit [Fintype D] [FiniteDimensional ℝ E₀] [∀ m, Fintype (X m)] in
/-- **The symbol of `Tᵀ F` is `t(p)^* f(p)`** (Supplement `S-sec:symbols`, "Symbols"): for real
operators `T_m`, `F_m` between the `ℓ²` fields of the tori commuting with the translations, whose
complex extensions have the symbols `t`, `f`, the complex extension of `T_mᵀ F_m` has the symbol
`t(p)^* f(p)`, the adjoint for the extended inner products of the cells (`HasFibreSymbol.adjoint`,
`HasFibreSymbol.comp`). -/
theorem HasFibreSymbol.adjoint_comp (e₀ : RealForm E₀ V₀) (e₀' : RealForm E₀' W₀)
    (e₀'' : RealForm E₀'' U₀) {c : ∀ m, FundamentalChart (Fin d → ZMod (K m)) D (X m)}
    {c' : ∀ m, FundamentalChart (Fin d → ZMod (K m)) D' (Y m)}
    {c'' : ∀ m, FundamentalChart (Fin d → ZMod (K m)) D'' (Z m)}
    {T : ∀ m, (PiLp 2 fun _ : Y m ↦ E₀') →ₗ[ℝ] (PiLp 2 fun _ : Z m ↦ E₀'')}
    {F : ∀ m, (PiLp 2 fun _ : X m ↦ E₀) →ₗ[ℝ] (PiLp 2 fun _ : Z m ↦ E₀'')}
    {t : EuclideanSpace ℝ (Fin d) → (D' → W₀) →ₗ[ℂ] (D'' → U₀)}
    {f : EuclideanSpace ℝ (Fin d) → (D → V₀) →ₗ[ℂ] (D'' → U₀)}
    (ht : HasFibreSymbol l c' c'' (fun m ↦
      (RealForm.piLp (fun _ ↦ e₀') 2).extendHom (RealForm.piLp (fun _ ↦ e₀'') 2) (T m)) t)
    (hf : HasFibreSymbol l c c'' (fun m ↦
      (RealForm.piLp (fun _ ↦ e₀) 2).extendHom (RealForm.piLp (fun _ ↦ e₀'') 2) (F m)) f)
    (hT : ∀ᶠ m in l, (translationL2 ℝ E₀' (Fin d → ZMod (K m)) (Y m)).IsIntertwiningMap
      (translationL2 ℝ E₀'' (Fin d → ZMod (K m)) (Z m)) (T m))
    (hF : ∀ᶠ m in l, (translationL2 ℝ E₀ (Fin d → ZMod (K m)) (X m)).IsIntertwiningMap
      (translationL2 ℝ E₀'' (Fin d → ZMod (K m)) (Z m)) (F m)) :
    HasFibreSymbol l c c' (fun m ↦
      (RealForm.piLp (fun _ ↦ e₀) 2).extendHom (RealForm.piLp (fun _ ↦ e₀') 2)
        ((T m).adjoint ∘ₗ F m))
      fun p ↦ (RealForm.piLp (fun _ : D' ↦ e₀') 2).adjoint (RealForm.piLp (fun _ : D'' ↦ e₀'') 2)
        (t p) ∘ₗ f p := by
  have hTa := ht.adjoint e₀' e₀'' (hT.mono fun _ h ↦ h.extendHom_translationL2 e₀' e₀'')
  simpa only [← RealForm.extendHom_comp] using
    hf.comp hTa (hF.mono fun _ h ↦ h.extendHom_translationL2 e₀ e₀'')

end Comp

/-! ### The Gram operators `Tᵀ T` -/

section Gram

/-- **The symbol of `Tᵀ T` is `t(p)^* t(p)`** (Supplement `S-sec:symbols`, "Symbols"): the Gram
operators of real operators `T_m` commuting with the translations, whose complex extensions have
the symbol `t` (`HasFibreSymbol.adjoint_comp` at `F = T`). -/
theorem HasFibreSymbol.adjoint_comp_self (e₀ : RealForm E₀ V₀) (e₀' : RealForm E₀' W₀)
    {c : ∀ m, FundamentalChart (Fin d → ZMod (K m)) D (X m)}
    {c' : ∀ m, FundamentalChart (Fin d → ZMod (K m)) D' (Y m)}
    {T : ∀ m, (PiLp 2 fun _ : X m ↦ E₀) →ₗ[ℝ] (PiLp 2 fun _ : Y m ↦ E₀')}
    {t : EuclideanSpace ℝ (Fin d) → (D → V₀) →ₗ[ℂ] (D' → W₀)}
    (ht : HasFibreSymbol l c c' (fun m ↦
      (RealForm.piLp (fun _ ↦ e₀) 2).extendHom (RealForm.piLp (fun _ ↦ e₀') 2) (T m)) t)
    (hT : ∀ᶠ m in l, (translationL2 ℝ E₀ (Fin d → ZMod (K m)) (X m)).IsIntertwiningMap
      (translationL2 ℝ E₀' (Fin d → ZMod (K m)) (Y m)) (T m)) :
    HasFibreSymbol l c c (fun m ↦
      (RealForm.piLp (fun _ ↦ e₀) 2).extend ((T m).adjoint ∘ₗ T m))
      fun p ↦ (RealForm.piLp (fun _ : D ↦ e₀) 2).adjoint (RealForm.piLp (fun _ : D' ↦ e₀') 2)
        (t p) ∘ₗ t p := by
  simpa only [RealForm.extendHom_self] using ht.adjoint_comp e₀ e₀ e₀' ht hT hT

omit [Fintype D] [Fintype D'] in
open scoped LinearMap.ModuleTopology in
/-- **The Gram operators `Tᵀ T` have a continuous periodic symbol** when `T` has one
(`HasFibreSymbol.adjoint_comp_self`, `Continuous.realFormAdjoint_comp_self`,
`MomentumPeriodic.comp`). -/
theorem HasFibreSymbol.exists_adjoint_comp_self [Finite D] [Finite D'] [FiniteDimensional ℂ V₀]
    [FiniteDimensional ℂ W₀] (e₀ : RealForm E₀ V₀) (e₀' : RealForm E₀' W₀)
    {c : ∀ m, FundamentalChart (Fin d → ZMod (K m)) D (X m)}
    {c' : ∀ m, FundamentalChart (Fin d → ZMod (K m)) D' (Y m)}
    {T : ∀ m, (PiLp 2 fun _ : X m ↦ E₀) →ₗ[ℝ] (PiLp 2 fun _ : Y m ↦ E₀')}
    {t : EuclideanSpace ℝ (Fin d) → (D → V₀) →ₗ[ℂ] (D' → W₀)}
    (ht : HasFibreSymbol l c c' (fun m ↦
      (RealForm.piLp (fun _ ↦ e₀) 2).extendHom (RealForm.piLp (fun _ ↦ e₀') 2) (T m)) t)
    (htc : Continuous t) (htp : MomentumPeriodic t)
    (hT : ∀ᶠ m in l, (translationL2 ℝ E₀ (Fin d → ZMod (K m)) (X m)).IsIntertwiningMap
      (translationL2 ℝ E₀' (Fin d → ZMod (K m)) (Y m)) (T m)) :
    ∃ s : EuclideanSpace ℝ (Fin d) → Module.End ℂ (D → V₀),
      Continuous s ∧ MomentumPeriodic s ∧
      HasFibreSymbol l c c (fun m ↦
        (RealForm.piLp (fun _ ↦ e₀) 2).extend ((T m).adjoint ∘ₗ T m)) s := by
  have := Fintype.ofFinite D
  have := Fintype.ofFinite D'
  exact ⟨_, htc.realFormAdjoint_comp_self (RealForm.piLp (fun _ : D ↦ e₀) 2)
      (RealForm.piLp (fun _ : D' ↦ e₀') 2),
      htp.comp fun u ↦ (RealForm.piLp (fun _ : D ↦ e₀) 2).adjoint
        (RealForm.piLp (fun _ : D' ↦ e₀') 2) u ∘ₗ u, ht.adjoint_comp_self e₀ e₀' hT⟩

/-- **The symbol of `Tᵀ M T` is `t(p)^* s(p) t(p)`** (Supplement `S-sec:symbols`, "Symbols"), for
real operators `T_m`, `M_m` commuting with the translations whose complex extensions have the
symbols `t` and `s` (`HasFibreSymbol.adjoint_comp` at `F = M T`, `HasFibreSymbol.comp`). -/
theorem HasFibreSymbol.adjoint_comp_comp (e₀ : RealForm E₀ V₀) (e₀' : RealForm E₀' W₀)
    {c : ∀ m, FundamentalChart (Fin d → ZMod (K m)) D (X m)}
    {c' : ∀ m, FundamentalChart (Fin d → ZMod (K m)) D' (Y m)}
    {T : ∀ m, (PiLp 2 fun _ : X m ↦ E₀) →ₗ[ℝ] (PiLp 2 fun _ : Y m ↦ E₀')}
    {M : ∀ m, Module.End ℝ (PiLp 2 fun _ : Y m ↦ E₀')}
    {t : EuclideanSpace ℝ (Fin d) → (D → V₀) →ₗ[ℂ] (D' → W₀)}
    {s : EuclideanSpace ℝ (Fin d) → Module.End ℂ (D' → W₀)}
    (ht : HasFibreSymbol l c c' (fun m ↦
      (RealForm.piLp (fun _ ↦ e₀) 2).extendHom (RealForm.piLp (fun _ ↦ e₀') 2) (T m)) t)
    (hs : HasFibreSymbol l c' c' (fun m ↦ (RealForm.piLp (fun _ ↦ e₀') 2).extend (M m)) s)
    (hT : ∀ᶠ m in l, (translationL2 ℝ E₀ (Fin d → ZMod (K m)) (X m)).IsIntertwiningMap
      (translationL2 ℝ E₀' (Fin d → ZMod (K m)) (Y m)) (T m))
    (hM : ∀ᶠ m in l, (translationL2 ℝ E₀' (Fin d → ZMod (K m)) (Y m)).IsIntertwiningMap
      (translationL2 ℝ E₀' (Fin d → ZMod (K m)) (Y m)) (M m)) :
    HasFibreSymbol l c c (fun m ↦
      (RealForm.piLp (fun _ ↦ e₀) 2).extend ((T m).adjoint ∘ₗ M m ∘ₗ T m))
      fun p ↦ (RealForm.piLp (fun _ : D ↦ e₀) 2).adjoint (RealForm.piLp (fun _ : D' ↦ e₀') 2)
        (t p) ∘ₗ s p ∘ₗ t p := by
  have hMT : HasFibreSymbol l c c' (fun m ↦ (RealForm.piLp (fun _ ↦ e₀) 2).extendHom
      (RealForm.piLp (fun _ ↦ e₀') 2) (M m ∘ₗ T m)) fun p ↦ s p ∘ₗ t p := by
    simpa only [← RealForm.extendHom_self, ← RealForm.extendHom_comp] using
      ht.comp hs (hT.mono fun _ h ↦ h.extendHom_translationL2 e₀ e₀')
  simpa only [RealForm.extendHom_self] using ht.adjoint_comp e₀ e₀ e₀' hMT hT
    (hT.mp (hM.mono fun _ hM hT ↦ hM.comp hT))

omit [Fintype D] [Fintype D'] in
open scoped LinearMap.ModuleTopology in
/-- **The operators `Tᵀ M T` have a continuous periodic symbol**, `t(p)^* s(p) t(p)`, when `T` and
`M` have continuous periodic symbols `t` and `s` (`HasFibreSymbol.adjoint_comp_comp`). -/
theorem HasFibreSymbol.exists_adjoint_comp_comp [Finite D] [Finite D'] [FiniteDimensional ℂ V₀]
    [FiniteDimensional ℂ W₀] (e₀ : RealForm E₀ V₀) (e₀' : RealForm E₀' W₀)
    {c : ∀ m, FundamentalChart (Fin d → ZMod (K m)) D (X m)}
    {c' : ∀ m, FundamentalChart (Fin d → ZMod (K m)) D' (Y m)}
    {T : ∀ m, (PiLp 2 fun _ : X m ↦ E₀) →ₗ[ℝ] (PiLp 2 fun _ : Y m ↦ E₀')}
    {M : ∀ m, Module.End ℝ (PiLp 2 fun _ : Y m ↦ E₀')}
    {t : EuclideanSpace ℝ (Fin d) → (D → V₀) →ₗ[ℂ] (D' → W₀)}
    {s : EuclideanSpace ℝ (Fin d) → Module.End ℂ (D' → W₀)}
    (ht : HasFibreSymbol l c c' (fun m ↦
      (RealForm.piLp (fun _ ↦ e₀) 2).extendHom (RealForm.piLp (fun _ ↦ e₀') 2) (T m)) t)
    (hs : HasFibreSymbol l c' c' (fun m ↦ (RealForm.piLp (fun _ ↦ e₀') 2).extend (M m)) s)
    (htc : Continuous t) (htp : MomentumPeriodic t) (hsc : Continuous s) (hsp : MomentumPeriodic s)
    (hT : ∀ᶠ m in l, (translationL2 ℝ E₀ (Fin d → ZMod (K m)) (X m)).IsIntertwiningMap
      (translationL2 ℝ E₀' (Fin d → ZMod (K m)) (Y m)) (T m))
    (hM : ∀ᶠ m in l, (translationL2 ℝ E₀' (Fin d → ZMod (K m)) (Y m)).IsIntertwiningMap
      (translationL2 ℝ E₀' (Fin d → ZMod (K m)) (Y m)) (M m)) :
    ∃ g : EuclideanSpace ℝ (Fin d) → Module.End ℂ (D → V₀),
      Continuous g ∧ MomentumPeriodic g ∧
      HasFibreSymbol l c c (fun m ↦
        (RealForm.piLp (fun _ ↦ e₀) 2).extend ((T m).adjoint ∘ₗ M m ∘ₗ T m)) g := by
  have := Fintype.ofFinite D
  have := Fintype.ofFinite D'
  refine ⟨_, ?_, fun ℓ hℓ p ↦ ?_, ht.adjoint_comp_comp e₀ e₀' hs hT hM⟩
  · exact (((RealForm.piLp (fun _ : D ↦ e₀) 2).continuous_adjoint
      (RealForm.piLp (fun _ : D' ↦ e₀') 2)).comp htc).linearMap_comp (hsc.linearMap_comp htc)
  · simp only [htp ℓ hℓ p, hsp ℓ hℓ p]

end Gram

end CoreLean.WilsonLoop
