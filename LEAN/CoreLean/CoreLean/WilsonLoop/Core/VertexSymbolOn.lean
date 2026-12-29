module

public import CoreLean.WilsonLoop.Core.ComplexDerivCalculus
public import CoreLean.WilsonLoop.Core.TorusSymbolBlochFibre

/-!
# The symbols of the fibres of the vertices of composites and inverses, for every reading

Supplement `S-sec:symbols` ("Symbols"), `S-eq:vertex-symbols`, `S-prop:bare-polarisation`,
Step 2.  The vertices of a composite `z ↦ Γ(z) F(z)` and of the inverses `z ↦ A(z)⁻¹` of families
of maps of a field `z` are given by the Leibniz rules and by the expansion of the inverse at the
complex fields (`complexDerivMap_comp`, `complexDeriv₂Map_comp`, `complexDerivMap_inverse`,
`complexDeriv₂Map_inverse`).  If the vertices of the factors at the fields `w_a(q)` shift the
quasi-momenta by multiples of `ψ_q`, the symbols of the fibres of the vertices of the composite
and of the inverse at `w` are the products of the symbols of the factors at shifted momenta
(`IsTorusSymbolOn.blochFibre_leibniz`, …, `Core/TorusSymbolBlochFibre.lean`).

These rules hold for every reading of the symbols (`IsTorusSymbolOn l K R L`) and at every
family of fields `w`: they are the vertex fields of the rules of `HasBlochVertexSymbolsAlong`
(the symbols of the one-loop integrands, at the Bloch waves) and of `HasBlochVertexFibresAlong`
(the fibre symbols, at every pair of labels), each of which applies them with its own reading.

The vertices of a family covariant under the translations at the Bloch waves of `k ψ_q` shift the
quasi-momenta by `k ψ_q` (`isTwistedIntertwiningMap_complexDerivMap_blochWave`, …), which is the
hypothesis of these rules at the Bloch waves.

## Main statements

* `isTwistedIntertwiningMap_complexDerivMap_blochWave`,
  `isTwistedIntertwiningMap_complexDeriv₂Map_blochWave`: the derivatives of a covariant family at
  the Bloch waves shift the quasi-momenta; at the Bloch waves of `q`, `-q` and `0`,
  `isTwistedIntertwiningMap_complexDerivMap_blochWave_self`, `…_neg`, `…_zero`.
* `IsTorusSymbolOn.blochFibre_complexDerivMap_comp`,
  `IsTorusSymbolOn.blochFibre_complexDeriv₂Map_comp`: the vertices of a composite.
* `IsTorusSymbolOn.blochFibre_complexDerivMap_inverse`,
  `IsTorusSymbolOn.blochFibre_complexDeriv₂Map_inverse`: the vertices of the inverses.

## References

* Supplement (`BALABAN_SUPPLEMENT.tex`) `S-sec:symbols` ("Symbols"), `S-eq:vertex-symbols`,
  `S-prop:bare-polarisation`.
-/

@[expose] public section

open Filter Function Representation AddAction

noncomputable section

namespace CoreLean.WilsonLoop

/-! ### The derivatives at the Bloch waves shift the quasi-momenta

The forms `ψ_{k q}` of the shifts are those of `IsTorusSymbolOn.blochFibre_complexDerivMap_comp`. -/

section BlochWave

variable {K : ℕ} [NeZero K] {Dz Z' V' W' Yz Y Y' Z V W : Type*} [AddCommGroup Z'] [Module ℂ Z']
  [AddCommGroup V'] [Module ℂ V'] [AddCommGroup W'] [Module ℂ W'] [AddAction (Site K) Yz]
  [AddAction (Site K) Y] [AddAction (Site K) Y'] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [FiniteDimensional ℝ Z] [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  {ζ : Representation ℝ (Multiplicative (Site K)) Z}
  {ρ : Representation ℝ (Multiplicative (Site K)) V}
  {σ : Representation ℝ (Multiplicative (Site K)) W} {ez : RealForm Z (Yz → Z')}
  {e : RealForm V (Y → V')} {e' : RealForm W (Y' → W')} {G : Z → V →L[ℝ] W}
  (hζ : ez.IsComplexification ζ (translation ℂ Z' (Site K) Yz))
  (he : e.IsComplexification ρ (translation ℂ V' (Site K) Y))
  (he' : e'.IsComplexification σ (translation ℂ W' (Site K) Y'))
  (hG : ζ.IsCovariantNear ρ σ G 0) (cz : FundamentalChart (Site K) Dz Yz)

include hζ he he' hG

/-- **The derivative at the Bloch waves of `k ψ_q` shifts the quasi-momenta by `k ψ_q`**
(`isTwistedIntertwiningMap_complexDerivMap`, `blochWave_mem_isotypic`). -/
theorem isTwistedIntertwiningMap_complexDerivMap_blochWave (k : ℤ) (q : Site K) (u : Dz → Z') :
    (translation ℂ V' (Site K) Y).IsTwistedIntertwiningMap (translation ℂ W' (Site K) Y')
      (planeWave (k • q)) (complexDerivMap ez e e' G (blochWave cz (planeWave (k • q)) u)) :=
  isTwistedIntertwiningMap_complexDerivMap hζ he he' hG (blochWave_mem_isotypic cz _ u)

/-- The derivative at the Bloch waves of `ψ_q` shifts the quasi-momenta by `1 • ψ_q`. -/
theorem isTwistedIntertwiningMap_complexDerivMap_blochWave_self (q : Site K) (u : Dz → Z') :
    (translation ℂ V' (Site K) Y).IsTwistedIntertwiningMap (translation ℂ W' (Site K) Y')
      (planeWave ((1 : ℤ) • q)) (complexDerivMap ez e e' G (blochWave cz (planeWave q) u)) := by
  simpa only [one_zsmul] using
    isTwistedIntertwiningMap_complexDerivMap_blochWave hζ he he' hG cz 1 q u

/-- The derivative at the Bloch waves of `ψ_{-q}` shifts the quasi-momenta by `(-1) • ψ_q`. -/
theorem isTwistedIntertwiningMap_complexDerivMap_blochWave_neg (q : Site K) (u : Dz → Z') :
    (translation ℂ V' (Site K) Y).IsTwistedIntertwiningMap (translation ℂ W' (Site K) Y')
      (planeWave ((-1 : ℤ) • q)) (complexDerivMap ez e e' G (blochWave cz (planeWave (-q)) u)) := by
  simpa only [neg_one_zsmul] using
    isTwistedIntertwiningMap_complexDerivMap_blochWave hζ he he' hG cz (-1) q u

/-- The derivative at the Bloch waves of `ψ_0` keeps the quasi-momenta: it shifts them by
`0 • ψ_q`. -/
theorem isTwistedIntertwiningMap_complexDerivMap_blochWave_zero (q : Site K) (u : Dz → Z') :
    (translation ℂ V' (Site K) Y).IsTwistedIntertwiningMap (translation ℂ W' (Site K) Y')
      (planeWave ((0 : ℤ) • q)) (complexDerivMap ez e e' G (blochWave cz (planeWave 0) u)) := by
  simpa only [zero_zsmul] using
    isTwistedIntertwiningMap_complexDerivMap_blochWave hζ he he' hG cz 0 q u

/-- **The second derivative at the Bloch waves of `-ψ_q` and `ψ_q` keeps the quasi-momenta**
(`isTwistedIntertwiningMap_complexDeriv₂Map`, `blochWave_mem_isotypic`). -/
theorem isTwistedIntertwiningMap_complexDeriv₂Map_blochWave (q : Site K) (u u' : Dz → Z') :
    (translation ℂ V' (Site K) Y).IsTwistedIntertwiningMap (translation ℂ W' (Site K) Y')
      (planeWave ((0 : ℤ) • q)) (complexDeriv₂Map ez e e' G (blochWave cz (planeWave (-q)) u)
        (blochWave cz (planeWave q) u')) := by
  rw [zero_smul, ← neg_add_cancel q, planeWave_add]
  exact isTwistedIntertwiningMap_complexDeriv₂Map hζ he he' hG (blochWave_mem_isotypic cz _ u)
    (blochWave_mem_isotypic cz _ u')

end BlochWave

variable {d : ℕ} {α : Type*} {l : Filter α} {K : α → ℕ} [∀ a, NeZero (K a)]
  {R R₁ R₂ R₃ : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))}
  {L L₁ L₂ L₃ : ∀ a, (Fin d → ZMod (K a)) → (Fin d → ZMod (K a)) → Prop}

/-! ### The vertices of composites -/

section Comp

variable {D D' D'' V' W' U' : Type*} [AddCommGroup V'] [Module ℂ V'] [AddCommGroup W']
  [Module ℂ W'] [AddCommGroup U'] [Module ℂ U'] [FiniteDimensional ℂ W'] [FiniteDimensional ℂ U']
  [Finite D'] [Finite D'']
  [TopologicalSpace ((D → V') →ₗ[ℂ] (D' → W'))] [IsModuleTopology ℂ ((D → V') →ₗ[ℂ] (D' → W'))]
  [TopologicalSpace ((D' → W') →ₗ[ℂ] (D'' → U'))]
  [IsModuleTopology ℂ ((D' → W') →ₗ[ℂ] (D'' → U'))]
  [TopologicalSpace ((D → V') →ₗ[ℂ] (D'' → U'))] [IsModuleTopology ℂ ((D → V') →ₗ[ℂ] (D'' → U'))]
  {Y Y' Y'' V W U Z Vz : α → Type*} [∀ a, AddAction (Fin d → ZMod (K a)) (Y a)]
  [∀ a, AddAction (Fin d → ZMod (K a)) (Y' a)] [∀ a, AddAction (Fin d → ZMod (K a)) (Y'' a)]
  [∀ a, NormedAddCommGroup (V a)] [∀ a, NormedSpace ℝ (V a)]
  [∀ a, NormedAddCommGroup (W a)] [∀ a, NormedSpace ℝ (W a)]
  [∀ a, NormedAddCommGroup (U a)] [∀ a, NormedSpace ℝ (U a)]
  [∀ a, NormedAddCommGroup (Z a)] [∀ a, NormedSpace ℝ (Z a)] [∀ a, AddCommGroup (Vz a)]
  [∀ a, Module ℂ (Vz a)]
  {c : ∀ a, FundamentalChart (Fin d → ZMod (K a)) D (Y a)}
  {c' : ∀ a, FundamentalChart (Fin d → ZMod (K a)) D' (Y' a)}
  {c'' : ∀ a, FundamentalChart (Fin d → ZMod (K a)) D'' (Y'' a)}
  {e : ∀ a, RealForm (V a) (Y a → V')} {e' : ∀ a, RealForm (W a) (Y' a → W')}
  {e'' : ∀ a, RealForm (U a) (Y'' a → U')} {ez : ∀ a, RealForm (Z a) (Vz a)}
  {F : ∀ a, (Fin d → ZMod (K a)) → Z a → V a →L[ℝ] W a}
  {Γ : ∀ a, (Fin d → ZMod (K a)) → Z a → W a →L[ℝ] U a}
  {f₀ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → (D → V') →ₗ[ℂ] (D' → W')}
  {g₀ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → (D' → W') →ₗ[ℂ] (D'' → U')}

/-- **The symbol of the fibres of the vertex of a composite** (Supplement `S-eq:vertex-symbols`,
`S-sec:symbols`): if `F_a(q)` and `Γ_a(q)` are differentiable at `0`, `F̃(0)` commutes with the
translations and the vertex `F̃₁[w]` of `F` at the fields `w_a(q)` shifts the quasi-momenta by
`k ψ_q`, then the fibres of the vertex of `z ↦ Γ(z) F(z)` at `w`, `Γ̃₁[w] F̃(0) + Γ̃(0) F̃₁[w]`
(`complexDerivMap_comp`), have the symbol `t(p', p) f₀(p', p) + g₀(p' + k p, p) s(p', p)` from
the symbols `f₀`, `g₀` of `F̃(0)`, `Γ̃(0)` and `s`, `t` of the vertices of `F`, `Γ` at `w`
(`IsTorusSymbolOn.blochFibre_leibniz`), on the reading `(R, L)` of the factors read at the
unshifted momenta, `g₀` being read on a reading into which `(R, L)` shifts by `k`. -/
theorem IsTorusSymbolOn.blochFibre_complexDerivMap_comp (k : ℤ)
    {w : ∀ a, (Fin d → ZMod (K a)) → Vz a}
    (hF₀ : ∀ᶠ a in l, ∀ q : Fin d → ZMod (K a),
      (translation ℂ V' (Fin d → ZMod (K a)) (Y a)).IsIntertwiningMap
        (translation ℂ W' (Fin d → ZMod (K a)) (Y' a))
        ((e a).extendHom (e' a) (F a q 0 : V a →ₗ[ℝ] W a)))
    (hF₁ : ∀ᶠ a in l, ∀ q : Fin d → ZMod (K a),
      (translation ℂ V' (Fin d → ZMod (K a)) (Y a)).IsTwistedIntertwiningMap
        (translation ℂ W' (Fin d → ZMod (K a)) (Y' a)) (planeWave (k • q))
        (complexDerivMap (ez a) (e a) (e' a) (F a q) (w a q)))
    (hd : ∀ᶠ a in l, ∀ q, DifferentiableAt ℝ (F a q) 0 ∧ DifferentiableAt ℝ (Γ a q) 0)
    {s : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → (D → V') →ₗ[ℂ] (D' → W')}
    {t : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → (D' → W') →ₗ[ℂ] (D'' → U')}
    (hf₀ : IsTorusSymbolOn l K R L (fun a q' q ↦ blochFibre (c a) (c' a) (planeWave q')
      ((e a).extendHom (e' a) (F a q 0 : V a →ₗ[ℝ] W a))) f₀)
    (hg₀ : IsTorusSymbolOn l K R₁ L₁ (fun a q' q ↦ blochFibre (c' a) (c'' a) (planeWave q')
      ((e' a).extendHom (e'' a) (Γ a q 0 : W a →ₗ[ℝ] U a))) g₀)
    (hs : IsTorusSymbolOn l K R L (fun a q' q ↦ blochFibre (c a) (c' a) (planeWave q')
      (complexDerivMap (ez a) (e a) (e' a) (F a q) (w a q))) s)
    (ht : IsTorusSymbolOn l K R L (fun a q' q ↦ blochFibre (c' a) (c'' a) (planeWave q')
      (complexDerivMap (ez a) (e' a) (e'' a) (Γ a q) (w a q))) t)
    (hk : IsTorusReadingShift K k R L R₁ L₁) :
    IsTorusSymbolOn l K R L (fun a q' q ↦ blochFibre (c a) (c'' a) (planeWave q')
      (complexDerivMap (ez a) (e a) (e'' a) (fun z ↦ (Γ a q z).comp (F a q z)) (w a q)))
      fun p' p ↦ t p' p ∘ₗ f₀ p' p + g₀ (p' + k • p) p ∘ₗ s p' p :=
  (IsTorusSymbolOn.blochFibre_leibniz k hF₀ hF₁ hf₀ hg₀ hs ht hk).congr'
    (hd.mono fun a ha q' q _ ↦ by
      rw [complexDerivMap_comp (ez a) (e a) (e' a) (e'' a) (ha q).2 (ha q).1]) fun _ _ ↦ rfl

/-- **The symbol of the fibres of the vertex of second order of a composite** (Supplement
`S-eq:vertex-symbols`, `S-sec:symbols`): if `F_a(q)` and `Γ_a(q)` are of class `C²` at `0`,
`F̃(0)` commutes with the translations and the vertices `F̃₁[w']`, `F̃₁[w]`, `F̃₂[w, w']` shift the
quasi-momenta by `k ψ_q`, `k' ψ_q`, `k₂ ψ_q`, then the fibres of the vertex of second order of
`z ↦ Γ(z) F(z)` at `w`, `w'`,
`Γ̃₂[w, w'] F̃(0) + Γ̃₁[w] F̃₁[w'] + Γ̃₁[w'] F̃₁[w] + Γ̃(0) F̃₂[w, w']` (`complexDeriv₂Map_comp`),
have the symbol
`t₂(p', p) f₀(p', p) + t₁'(p' + k p, p) s₁(p', p) + t₁(p' + k' p, p) s₁'(p', p) +
g₀(p' + k₂ p, p) s₂(p', p)` (`IsTorusSymbolOn.blochFibre_leibniz₂`), with `s₁`, `s₁'`, `t₁`, `t₁'`
the symbols of the vertices of `F` and `Γ` at `w'` and `w`, on the reading `(R, L)` of the
factors read at the unshifted momenta, each shifted factor being read on a reading into which
`(R, L)` shifts as the factor is. -/
theorem IsTorusSymbolOn.blochFibre_complexDeriv₂Map_comp (k k' k₂ : ℤ)
    {w w' : ∀ a, (Fin d → ZMod (K a)) → Vz a}
    (hF₀ : ∀ᶠ a in l, ∀ q : Fin d → ZMod (K a),
      (translation ℂ V' (Fin d → ZMod (K a)) (Y a)).IsIntertwiningMap
        (translation ℂ W' (Fin d → ZMod (K a)) (Y' a))
        ((e a).extendHom (e' a) (F a q 0 : V a →ₗ[ℝ] W a)))
    (hF₁ : ∀ᶠ a in l, ∀ q : Fin d → ZMod (K a),
      (translation ℂ V' (Fin d → ZMod (K a)) (Y a)).IsTwistedIntertwiningMap
        (translation ℂ W' (Fin d → ZMod (K a)) (Y' a)) (planeWave (k • q))
        (complexDerivMap (ez a) (e a) (e' a) (F a q) (w' a q)))
    (hF₁' : ∀ᶠ a in l, ∀ q : Fin d → ZMod (K a),
      (translation ℂ V' (Fin d → ZMod (K a)) (Y a)).IsTwistedIntertwiningMap
        (translation ℂ W' (Fin d → ZMod (K a)) (Y' a)) (planeWave (k' • q))
        (complexDerivMap (ez a) (e a) (e' a) (F a q) (w a q)))
    (hF₂ : ∀ᶠ a in l, ∀ q : Fin d → ZMod (K a),
      (translation ℂ V' (Fin d → ZMod (K a)) (Y a)).IsTwistedIntertwiningMap
        (translation ℂ W' (Fin d → ZMod (K a)) (Y' a)) (planeWave (k₂ • q))
        (complexDeriv₂Map (ez a) (e a) (e' a) (F a q) (w a q) (w' a q)))
    (hd : ∀ᶠ a in l, ∀ q, ContDiffAt ℝ 2 (F a q) 0 ∧ ContDiffAt ℝ 2 (Γ a q) 0)
    {s₁ s₁' s₂ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → (D → V') →ₗ[ℂ] (D' → W')}
    {t₁ t₁' t₂ :
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → (D' → W') →ₗ[ℂ] (D'' → U')}
    (hf₀ : IsTorusSymbolOn l K R L (fun a q' q ↦ blochFibre (c a) (c' a) (planeWave q')
      ((e a).extendHom (e' a) (F a q 0 : V a →ₗ[ℝ] W a))) f₀)
    (hs₁ : IsTorusSymbolOn l K R L (fun a q' q ↦ blochFibre (c a) (c' a) (planeWave q')
      (complexDerivMap (ez a) (e a) (e' a) (F a q) (w' a q))) s₁)
    (hs₁' : IsTorusSymbolOn l K R L (fun a q' q ↦ blochFibre (c a) (c' a) (planeWave q')
      (complexDerivMap (ez a) (e a) (e' a) (F a q) (w a q))) s₁')
    (hs₂ : IsTorusSymbolOn l K R L (fun a q' q ↦ blochFibre (c a) (c' a) (planeWave q')
      (complexDeriv₂Map (ez a) (e a) (e' a) (F a q) (w a q) (w' a q))) s₂)
    (ht₂ : IsTorusSymbolOn l K R L (fun a q' q ↦ blochFibre (c' a) (c'' a) (planeWave q')
      (complexDeriv₂Map (ez a) (e' a) (e'' a) (Γ a q) (w a q) (w' a q))) t₂)
    (ht₁' : IsTorusSymbolOn l K R₁ L₁ (fun a q' q ↦ blochFibre (c' a) (c'' a) (planeWave q')
      (complexDerivMap (ez a) (e' a) (e'' a) (Γ a q) (w a q))) t₁')
    (ht₁ : IsTorusSymbolOn l K R₂ L₂ (fun a q' q ↦ blochFibre (c' a) (c'' a) (planeWave q')
      (complexDerivMap (ez a) (e' a) (e'' a) (Γ a q) (w' a q))) t₁)
    (hg₀ : IsTorusSymbolOn l K R₃ L₃ (fun a q' q ↦ blochFibre (c' a) (c'' a) (planeWave q')
      ((e' a).extendHom (e'' a) (Γ a q 0 : W a →ₗ[ℝ] U a))) g₀)
    (hk : IsTorusReadingShift K k R L R₁ L₁) (hk' : IsTorusReadingShift K k' R L R₂ L₂)
    (hk₂ : IsTorusReadingShift K k₂ R L R₃ L₃) :
    IsTorusSymbolOn l K R L (fun a q' q ↦ blochFibre (c a) (c'' a) (planeWave q')
      (complexDeriv₂Map (ez a) (e a) (e'' a) (fun z ↦ (Γ a q z).comp (F a q z)) (w a q)
        (w' a q)))
      fun p' p ↦ t₂ p' p ∘ₗ f₀ p' p + t₁' (p' + k • p) p ∘ₗ s₁ p' p +
        t₁ (p' + k' • p) p ∘ₗ s₁' p' p + g₀ (p' + k₂ • p) p ∘ₗ s₂ p' p :=
  (IsTorusSymbolOn.blochFibre_leibniz₂ k k' k₂ hF₀ hF₁ hF₁' hF₂ hf₀ hs₁ hs₁' hs₂ ht₂ ht₁' ht₁ hg₀
    hk hk' hk₂).congr' (hd.mono fun a ha q' q _ ↦ by
      rw [complexDeriv₂Map_comp (ez a) (e a) (e' a) (e'' a) (ha q).2 (ha q).1]) fun _ _ ↦ rfl

end Comp

/-! ### The vertices of inverses -/

section Inverse

variable {D D' V' W' : Type*} [AddCommGroup V'] [Module ℂ V'] [AddCommGroup W'] [Module ℂ W']
  [FiniteDimensional ℂ V'] [FiniteDimensional ℂ W'] [Finite D] [Finite D']
  [TopologicalSpace ((D → V') →ₗ[ℂ] (D' → W'))] [IsModuleTopology ℂ ((D → V') →ₗ[ℂ] (D' → W'))]
  [TopologicalSpace ((D' → W') →ₗ[ℂ] (D → V'))] [IsModuleTopology ℂ ((D' → W') →ₗ[ℂ] (D → V'))]
  {Y Y' V W Z Vz : α → Type*} [∀ a, AddAction (Fin d → ZMod (K a)) (Y a)]
  [∀ a, AddAction (Fin d → ZMod (K a)) (Y' a)]
  [∀ a, NormedAddCommGroup (V a)] [∀ a, NormedSpace ℝ (V a)] [∀ a, CompleteSpace (V a)]
  [∀ a, NormedAddCommGroup (W a)] [∀ a, NormedSpace ℝ (W a)]
  [∀ a, NormedAddCommGroup (Z a)] [∀ a, NormedSpace ℝ (Z a)] [∀ a, AddCommGroup (Vz a)]
  [∀ a, Module ℂ (Vz a)]
  {c : ∀ a, FundamentalChart (Fin d → ZMod (K a)) D (Y a)}
  {c' : ∀ a, FundamentalChart (Fin d → ZMod (K a)) D' (Y' a)}
  {e : ∀ a, RealForm (V a) (Y a → V')} {e' : ∀ a, RealForm (W a) (Y' a → W')}
  {ez : ∀ a, RealForm (Z a) (Vz a)} {A : ∀ a, (Fin d → ZMod (K a)) → Z a → V a →L[ℝ] W a}
  {g₀ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → (D' → W') →ₗ[ℂ] (D → V')}

/-- **The symbol of the fibres of the vertex of the inverses** (Supplement
`S-prop:bare-polarisation`, Step 2; `S-sec:symbols`, "Symbols"): if `A_a(q)` is differentiable at
`0` with `A_a(q)(0)` invertible, the complex extension of the inverse at `0` commutes with the
translations and the vertex `Ã₁[w]` at the fields `w_a(q)` shifts the quasi-momenta by `k ψ_q`,
then the fibres of the vertex of `z ↦ A(z)⁻¹` at `w`, `-Ã(0)⁻¹ Ã₁[w] Ã(0)⁻¹`
(`complexDerivMap_inverse`), have the symbol `-g₀(p' + k p, p) s(p', p) g₀(p', p)`
(`IsTorusSymbolOn.blochFibre_inverse`), on the reading `(R, L)` of `g₀` and `s`, `g₀` being read
also on a reading into which `(R, L)` shifts by `k`. -/
theorem IsTorusSymbolOn.blochFibre_complexDerivMap_inverse (k : ℤ)
    {w : ∀ a, (Fin d → ZMod (K a)) → Vz a}
    (hB₀ : ∀ᶠ a in l, ∀ q : Fin d → ZMod (K a),
      (translation ℂ W' (Fin d → ZMod (K a)) (Y' a)).IsIntertwiningMap
        (translation ℂ V' (Fin d → ZMod (K a)) (Y a))
        ((e' a).extendHom (e a) ((A a q 0).inverse : W a →ₗ[ℝ] V a)))
    (hA₁ : ∀ᶠ a in l, ∀ q : Fin d → ZMod (K a),
      (translation ℂ V' (Fin d → ZMod (K a)) (Y a)).IsTwistedIntertwiningMap
        (translation ℂ W' (Fin d → ZMod (K a)) (Y' a)) (planeWave (k • q))
        (complexDerivMap (ez a) (e a) (e' a) (A a q) (w a q)))
    (hd : ∀ᶠ a in l, ∀ q, DifferentiableAt ℝ (A a q) 0 ∧ (A a q 0).IsInvertible)
    {s : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → (D → V') →ₗ[ℂ] (D' → W')}
    (hg₀ : IsTorusSymbolOn l K R L (fun a q' q ↦ blochFibre (c' a) (c a) (planeWave q')
      ((e' a).extendHom (e a) ((A a q 0).inverse : W a →ₗ[ℝ] V a))) g₀)
    (hs : IsTorusSymbolOn l K R L (fun a q' q ↦ blochFibre (c a) (c' a) (planeWave q')
      (complexDerivMap (ez a) (e a) (e' a) (A a q) (w a q))) s)
    (hg₀₁ : IsTorusSymbolOn l K R₁ L₁ (fun a q' q ↦ blochFibre (c' a) (c a) (planeWave q')
      ((e' a).extendHom (e a) ((A a q 0).inverse : W a →ₗ[ℝ] V a))) g₀)
    (hk : IsTorusReadingShift K k R L R₁ L₁) :
    IsTorusSymbolOn l K R L (fun a q' q ↦ blochFibre (c' a) (c a) (planeWave q')
      (complexDerivMap (ez a) (e' a) (e a) (fun z ↦ (A a q z).inverse) (w a q)))
      fun p' p ↦ -(g₀ (p' + k • p) p ∘ₗ s p' p ∘ₗ g₀ p' p) :=
  (IsTorusSymbolOn.blochFibre_inverse k hB₀ hA₁ hg₀ hs hg₀₁ hk).congr' (hd.mono fun a ha q' q _ ↦ by
    rw [complexDerivMap_inverse (ez a) (e a) (e' a) (ha q).1 (ha q).2]) fun _ _ ↦ rfl

/-- **The symbol of the fibres of the vertex of second order of the inverses** (Supplement
`S-prop:bare-polarisation`, Step 2; `S-sec:symbols`, "Symbols"): if `A_a(q)` is of class `C²` at
`0` with `A_a(q)(0)` invertible, the complex extension `B₀` of the inverse at `0` commutes with the
translations and the vertices `Ã₁[w']`, `Ã₁[w]`, `Ã₂[w, w']` shift the quasi-momenta by
`k ψ_q`, `k' ψ_q`, `k₂ ψ_q`, then the fibres of the vertex of second order of `z ↦ A(z)⁻¹` at
`w`, `w'`, `B₀ Ã₁[w] B₀ Ã₁[w'] B₀ + B₀ Ã₁[w'] B₀ Ã₁[w] B₀ - B₀ Ã₂[w, w'] B₀`
(`complexDeriv₂Map_inverse`), have the symbol of `IsTorusSymbolOn.blochFibre_inverse₂`, with `s₁`,
`s₁'` the symbols of the vertices at `w'` and `w`, on the reading `(R, L)` of the factors read at
the unshifted momenta, each factor being read at its shifts on a reading into which `(R, L)`
shifts as the factor is. -/
theorem IsTorusSymbolOn.blochFibre_complexDeriv₂Map_inverse (k k' k₂ : ℤ)
    {w w' : ∀ a, (Fin d → ZMod (K a)) → Vz a}
    (hB₀ : ∀ᶠ a in l, ∀ q : Fin d → ZMod (K a),
      (translation ℂ W' (Fin d → ZMod (K a)) (Y' a)).IsIntertwiningMap
        (translation ℂ V' (Fin d → ZMod (K a)) (Y a))
        ((e' a).extendHom (e a) ((A a q 0).inverse : W a →ₗ[ℝ] V a)))
    (hA₁ : ∀ᶠ a in l, ∀ q : Fin d → ZMod (K a),
      (translation ℂ V' (Fin d → ZMod (K a)) (Y a)).IsTwistedIntertwiningMap
        (translation ℂ W' (Fin d → ZMod (K a)) (Y' a)) (planeWave (k • q))
        (complexDerivMap (ez a) (e a) (e' a) (A a q) (w' a q)))
    (hA₁' : ∀ᶠ a in l, ∀ q : Fin d → ZMod (K a),
      (translation ℂ V' (Fin d → ZMod (K a)) (Y a)).IsTwistedIntertwiningMap
        (translation ℂ W' (Fin d → ZMod (K a)) (Y' a)) (planeWave (k' • q))
        (complexDerivMap (ez a) (e a) (e' a) (A a q) (w a q)))
    (hA₂ : ∀ᶠ a in l, ∀ q : Fin d → ZMod (K a),
      (translation ℂ V' (Fin d → ZMod (K a)) (Y a)).IsTwistedIntertwiningMap
        (translation ℂ W' (Fin d → ZMod (K a)) (Y' a)) (planeWave (k₂ • q))
        (complexDeriv₂Map (ez a) (e a) (e' a) (A a q) (w a q) (w' a q)))
    (hd : ∀ᶠ a in l, ∀ q, ContDiffAt ℝ 2 (A a q) 0 ∧ (A a q 0).IsInvertible)
    {s₁ s₁' s₂ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → (D → V') →ₗ[ℂ] (D' → W')}
    (hg₀ : IsTorusSymbolOn l K R L (fun a q' q ↦ blochFibre (c' a) (c a) (planeWave q')
      ((e' a).extendHom (e a) ((A a q 0).inverse : W a →ₗ[ℝ] V a))) g₀)
    (hs₁ : IsTorusSymbolOn l K R L (fun a q' q ↦ blochFibre (c a) (c' a) (planeWave q')
      (complexDerivMap (ez a) (e a) (e' a) (A a q) (w' a q))) s₁)
    (hs₁' : IsTorusSymbolOn l K R L (fun a q' q ↦ blochFibre (c a) (c' a) (planeWave q')
      (complexDerivMap (ez a) (e a) (e' a) (A a q) (w a q))) s₁')
    (hs₂ : IsTorusSymbolOn l K R L (fun a q' q ↦ blochFibre (c a) (c' a) (planeWave q')
      (complexDeriv₂Map (ez a) (e a) (e' a) (A a q) (w a q) (w' a q))) s₂)
    (hg₀₁ : IsTorusSymbolOn l K R₁ L₁ (fun a q' q ↦ blochFibre (c' a) (c a) (planeWave q')
      ((e' a).extendHom (e a) ((A a q 0).inverse : W a →ₗ[ℝ] V a))) g₀)
    (hs₁₂ : IsTorusSymbolOn l K R₂ L₂ (fun a q' q ↦ blochFibre (c a) (c' a) (planeWave q')
      (complexDerivMap (ez a) (e a) (e' a) (A a q) (w' a q))) s₁)
    (hs₁'₃ : IsTorusSymbolOn l K R₃ L₃ (fun a q' q ↦ blochFibre (c a) (c' a) (planeWave q')
      (complexDerivMap (ez a) (e a) (e' a) (A a q) (w a q))) s₁')
    (hk₁ : ∀ j ∈ ({k, k', k + k', k₂} : Finset ℤ), IsTorusReadingShift K j R L R₁ L₁)
    (hk₂ : IsTorusReadingShift K k' R L R₂ L₂) (hk₃ : IsTorusReadingShift K k R L R₃ L₃) :
    IsTorusSymbolOn l K R L (fun a q' q ↦ blochFibre (c' a) (c a) (planeWave q')
      (complexDeriv₂Map (ez a) (e' a) (e a) (fun z ↦ (A a q z).inverse) (w a q) (w' a q)))
      fun p' p ↦
        g₀ (p' + k • p + k' • p) p ∘ₗ s₁' (p' + k • p) p ∘ₗ g₀ (p' + k • p) p ∘ₗ s₁ p' p ∘ₗ
            g₀ p' p +
          g₀ (p' + k' • p + k • p) p ∘ₗ s₁ (p' + k' • p) p ∘ₗ g₀ (p' + k' • p) p ∘ₗ
            s₁' p' p ∘ₗ g₀ p' p -
          g₀ (p' + k₂ • p) p ∘ₗ s₂ p' p ∘ₗ g₀ p' p :=
  (IsTorusSymbolOn.blochFibre_inverse₂ k k' k₂ hB₀ hA₁ hA₁' hA₂ hg₀ hs₁ hs₁' hs₂ hg₀₁ hs₁₂ hs₁'₃
    hk₁ hk₂ hk₃).congr'
    (hd.mono fun a ha q' q _ ↦ by
      rw [complexDeriv₂Map_inverse (ez a) (e a) (e' a) (ha q).1 (ha q).2]) fun _ _ ↦ rfl

end Inverse

end CoreLean.WilsonLoop
