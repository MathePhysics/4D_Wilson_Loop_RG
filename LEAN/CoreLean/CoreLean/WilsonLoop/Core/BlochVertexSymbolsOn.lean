module

public import CoreLean.WilsonLoop.Core.BlochVertexFibres
public import CoreLean.WilsonLoop.Core.ComplexDerivLinear
public import CoreLean.WilsonLoop.Core.VertexCalculus
public import CoreLean.WilsonLoop.Core.VertexSymbolOn
public import CoreLean.WilsonLoop.Core.VertexSymbolOnAdjoint

/-!
# The symbols of the vertices at the Bloch waves, on a reading which depends on the singular shifts

Supplement `S-sec:symbols` ("Symbols"), `S-eq:vertex-symbols`, `S-prop:bare-polarisation`,
Step 2.  The vertices of a family `G_a(q)` of maps of a field `z` at the Bloch waves of `q`, `-q`
and `0`, and of second order at those of `-q` and `q`, are read with symbols in two ways:

* at the labels `q ≠ 0`, `q' ∉ ℤq`, off the singular points `p' ≡ -k p` of the shifts `k` of the
  vertex (`HasBlochVertexSymbolsAlong`), as the one-loop integrands are;
* at every pair of labels, with symbols continuous everywhere (`HasBlochVertexFibresAlong`), as
  the cross terms of the second derivative of the criticality map need.

Both are readings `R(S)` of the symbols which depend on the set `S` of the singular shifts: they
shrink as `S` grows, and a symbol read on `R(T)` may be read at the momenta shifted by `k` on
`R(S)` whenever `S + k ⊆ T` (`IsShiftReading`).  The rules of the calculus of the vertices
(composites, inverses, transposes and linear combinations) hold on every such reading
(`HasBlochVertexSymbolsOn.comp`, `.inverse`, `.adjoint`, `.add`, …), from the rules at one vertex
(`IsTorusSymbolOn.blochFibre_complexDerivMap_comp`, …, `Core/VertexSymbolOn.lean`,
`Core/VertexSymbolOnAdjoint.lean`).  `HasBlochVertexSymbolsAlong` and `HasBlochVertexFibresAlong`
are `HasBlochVertexSymbolsOn` (`Core/VertexChainRule.lean`) on the two readings, so these rules
are theirs as well.

## Main definitions

* `IsShiftReading K R L`: a reading `(R(S), L)` which depends on the singular shifts `S` and
  shifts along them.

## Main statements

* `isShiftReading_torusSymbolRegularSet`, `isShiftReading_univ`: the two readings.
* `HasBlochVertexSymbolsOn.comp`, `.inverse`, `.adjoint`: **the rules of composites, inverses and
  transposes**.
* `HasBlochVertexSymbolsOn.add`, `.neg`, `.sub`, `.const_smul`, `.add_const`, `.const_sub`: the
  rules of linear combinations.
* `HasBlochVertexSymbolsOn.congr_of_eventuallyEq`: families with the same germs at `0`.

## References

* Supplement (`BALABAN_SUPPLEMENT.tex`) `S-sec:symbols` ("Symbols"), `S-eq:vertex-symbols`,
  `S-prop:bare-polarisation`.
-/

@[expose] public section

open Filter Function Representation AddAction

noncomputable section

namespace CoreLean.WilsonLoop

/-! ### Readings which depend on the singular shifts -/

section Reading

variable {ι α : Type*} (K : α → ℕ)

/-- **A reading of the symbols which depends on the singular shifts** (Supplement
`S-sec:symbols`, "Symbols"): to each finite set `S` of shifts a set `R(S)` of pairs of momenta,
with the condition `L` on the labels, such that `R(S)` shrinks as `S` grows, and that a symbol read
on `R(T)` is read at the momenta shifted by `k` on `R(S)` whenever `S + k ⊆ T`
(`IsTorusReadingShift`).  The symbols of `HasBlochVertexSymbolsAlong` are read on
`torusSymbolRegularSet` (`isShiftReading_torusSymbolRegularSet`), those of
`HasBlochVertexFibresAlong` everywhere (`isShiftReading_univ`). -/
structure IsShiftReading (R : Finset ℤ → Set (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι))
    (L : ∀ a, (ι → ZMod (K a)) → (ι → ZMod (K a)) → Prop) : Prop where
  /-- More singular shifts, fewer points. -/
  anti : ∀ {S T : Finset ℤ}, S ⊆ T → R T ⊆ R S
  /-- The reading of `T` shifts by `k` into that of `S` if `S + k ⊆ T`. -/
  shift : ∀ {S T : Finset ℤ} {k : ℤ}, S.image (· + k) ⊆ T →
    IsTorusReadingShift K k (R T) L (R S) L

/-- **The reading of the fibre symbols**: everywhere, at every pair of labels. -/
theorem isShiftReading_univ : IsShiftReading K (ι := ι) (fun _ ↦ Set.univ) fun _ _ _ ↦ True :=
  ⟨fun _ ↦ subset_rfl, fun _ ↦ .univ _⟩

/-- **The reading of the symbols with singular points**: off the singular points of the shifts,
at the labels `q ≠ 0`, `q' ∉ ℤq`. -/
theorem isShiftReading_torusSymbolRegularSet [Fintype ι] :
    IsShiftReading K (ι := ι) torusSymbolRegularSet (TorusSymbolRegularLabels K) :=
  ⟨fun h ↦ torusSymbolRegularSet_anti h, fun h ↦ .torusSymbolRegularSet h⟩

end Reading

/-! ### The symbols of the vertices on a reading -/

section Symbols

variable {D D' Dz V' W' Z' : Type*} [AddCommGroup V'] [Module ℂ V'] [AddCommGroup W'] [Module ℂ W']
  [AddCommGroup Z'] [Module ℂ Z'] [TopologicalSpace ((D → V') →ₗ[ℂ] (D' → W'))]
  {α : Type*} {K : α → ℕ} [∀ a, NeZero (K a)] {Y Y' Yz V W Z : α → Type*}
  [∀ a, AddAction (Site (K a)) (Y a)] [∀ a, AddAction (Site (K a)) (Y' a)]
  [∀ a, AddAction (Site (K a)) (Yz a)]
  [∀ a, NormedAddCommGroup (V a)] [∀ a, NormedSpace ℝ (V a)] [∀ a, NormedAddCommGroup (W a)]
  [∀ a, NormedSpace ℝ (W a)] [∀ a, NormedAddCommGroup (Z a)] [∀ a, NormedSpace ℝ (Z a)]

variable {R : Finset ℤ → Set (EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4))}
  {L : ∀ a, Site (K a) → Site (K a) → Prop}
  {l : Filter α} {c : ∀ a, FundamentalChart (Site (K a)) D (Y a)}
  {c' : ∀ a, FundamentalChart (Site (K a)) D' (Y' a)}
  {cz : ∀ a, FundamentalChart (Site (K a)) Dz (Yz a)}
  {e : ∀ a, RealForm (V a) (Y a → V')} {e' : ∀ a, RealForm (W a) (Y' a → W')}
  {ez : ∀ a, RealForm (Z a) (Yz a → Z')} {G : ∀ a, Site (K a) → Z a → V a →L[ℝ] W a}
  {g₁ g₁' : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) →
    (Dz → Z') →ₗ[ℂ] (D → V') →ₗ[ℂ] (D' → W')}
  {g₁₀ : EuclideanSpace ℝ (Fin 4) → (Dz → Z') →ₗ[ℂ] (D → V') →ₗ[ℂ] (D' → W')}
  {g₂ : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) →
    (Dz → Z') →ₗ[ℂ] (Dz → Z') →ₗ[ℂ] (D → V') →ₗ[ℂ] (D' → W')}

/-- **The symbols of the vertices depend only on the germs at `0` of the family**, eventually
along `l`: the vertices are the derivatives at `0` (`complexDerivMap_congr_of_eventuallyEq`,
`complexDeriv₂Map_congr_of_eventuallyEq`). -/
theorem HasBlochVertexSymbolsOn.congr_of_eventuallyEq
    (h : HasBlochVertexSymbolsOn R L l c c' cz e e' ez G g₁ g₁' g₁₀ g₂)
    {G' : ∀ a, Site (K a) → Z a → V a →L[ℝ] W a} (hG : ∀ᶠ a in l, ∀ q, G' a q =ᶠ[nhds 0] G a q) :
    HasBlochVertexSymbolsOn R L l c c' cz e e' ez G' g₁ g₁' g₁₀ g₂ where
  vertex u := (h.vertex u).congr' (hG.mono fun a ha q' q _ ↦ by
    rw [complexDerivMap_congr_of_eventuallyEq _ _ _ (ha q)]) fun _ _ ↦ rfl
  vertex' u := (h.vertex' u).congr' (hG.mono fun a ha q' q _ ↦ by
    rw [complexDerivMap_congr_of_eventuallyEq _ _ _ (ha q)]) fun _ _ ↦ rfl
  vertex₀ u := (h.vertex₀ u).congr' (hG.mono fun a ha q' q _ ↦ by
    rw [complexDerivMap_congr_of_eventuallyEq _ _ _ (ha q)]) fun _ _ ↦ rfl
  vertex₂ u u' := (h.vertex₂ u u').congr' (hG.mono fun a ha q' q _ ↦ by
    rw [complexDeriv₂Map_congr_of_eventuallyEq _ _ _ (ha q)]) fun _ _ ↦ rfl

end Symbols

/-! ### Composites -/

section Comp

variable {D D' D'' Dz V' W' U' Z' : Type*} [AddCommGroup V'] [Module ℂ V'] [AddCommGroup W']
  [Module ℂ W'] [AddCommGroup U'] [Module ℂ U'] [AddCommGroup Z'] [Module ℂ Z']
  [FiniteDimensional ℂ W'] [FiniteDimensional ℂ U'] [Finite D'] [Finite D'']
  [TopologicalSpace ((D → V') →ₗ[ℂ] (D' → W'))] [IsModuleTopology ℂ ((D → V') →ₗ[ℂ] (D' → W'))]
  [TopologicalSpace ((D' → W') →ₗ[ℂ] (D'' → U'))]
  [IsModuleTopology ℂ ((D' → W') →ₗ[ℂ] (D'' → U'))]
  [TopologicalSpace ((D → V') →ₗ[ℂ] (D'' → U'))] [IsModuleTopology ℂ ((D → V') →ₗ[ℂ] (D'' → U'))]
  {α : Type*} {l : Filter α} {K : α → ℕ} [∀ a, NeZero (K a)]
  {Y Y' Y'' Yz V W U Z : α → Type*} [∀ a, AddAction (Site (K a)) (Y a)]
  [∀ a, AddAction (Site (K a)) (Y' a)] [∀ a, AddAction (Site (K a)) (Y'' a)]
  [∀ a, AddAction (Site (K a)) (Yz a)]
  [∀ a, NormedAddCommGroup (V a)] [∀ a, NormedSpace ℝ (V a)] [∀ a, FiniteDimensional ℝ (V a)]
  [∀ a, NormedAddCommGroup (W a)] [∀ a, NormedSpace ℝ (W a)] [∀ a, FiniteDimensional ℝ (W a)]
  [∀ a, NormedAddCommGroup (U a)] [∀ a, NormedSpace ℝ (U a)]
  [∀ a, NormedAddCommGroup (Z a)] [∀ a, NormedSpace ℝ (Z a)] [∀ a, FiniteDimensional ℝ (Z a)]
  {c : ∀ a, FundamentalChart (Site (K a)) D (Y a)}
  {c' : ∀ a, FundamentalChart (Site (K a)) D' (Y' a)}
  {c'' : ∀ a, FundamentalChart (Site (K a)) D'' (Y'' a)}
  {cz : ∀ a, FundamentalChart (Site (K a)) Dz (Yz a)}
  {e : ∀ a, RealForm (V a) (Y a → V')} {e' : ∀ a, RealForm (W a) (Y' a → W')}
  {e'' : ∀ a, RealForm (U a) (Y'' a → U')} {ez : ∀ a, RealForm (Z a) (Yz a → Z')}
  {R : Finset ℤ → Set (EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4))}
  {L : ∀ a, Site (K a) → Site (K a) → Prop}

/-- **The symbols of the vertices of a composite** (Supplement `S-eq:vertex-symbols`,
`S-sec:symbols`): on a reading of the singular shifts (`IsShiftReading`), if the vertices at the
Bloch waves of `F` and `Γ` have the symbols `s` and `t` (`HasBlochVertexSymbolsOn`), their values
at `0` the symbols `f₀(p')` and `g₀(p')` on `R {0}`, `F` is covariant near `0` under the
translations and both are of class `C²` at `0`, then the vertices of `z ↦ Γ(z) F(z)` have the
symbols of the Leibniz rules, each factor at its quasi-momentum:
* `t₁(p', p) u f₀(p') + g₀(p' + p) s₁(p', p) u` at the Bloch waves of `q`;
* `t₁'(p', p) u f₀(p') + g₀(p' - p) s₁'(p', p) u` at those of `-q`;
* `t₁₀(p') u f₀(p') + g₀(p') s₁₀(p') u` at those of `0`;
* `t₂(p', p) u u' f₀(p') + t₁'(p' + p, p) u s₁(p', p) u' + t₁(p' - p, p) u' s₁'(p', p) u +
  g₀(p') s₂(p', p) u u'` for the vertices of second order

(`IsTorusSymbolOn.blochFibre_complexDerivMap_comp`,
`IsTorusSymbolOn.blochFibre_complexDeriv₂Map_comp`). -/
theorem HasBlochVertexSymbolsOn.comp (hR : IsShiftReading K R L)
    {ζ : ∀ a, Representation ℝ (Multiplicative (Site (K a))) (Z a)}
    {ρ : ∀ a, Representation ℝ (Multiplicative (Site (K a))) (V a)}
    {σ : ∀ a, Representation ℝ (Multiplicative (Site (K a))) (W a)}
    (hζ : ∀ a, (ez a).IsComplexification (ζ a) (translation ℂ Z' (Site (K a)) (Yz a)))
    (hρ : ∀ a, (e a).IsComplexification (ρ a) (translation ℂ V' (Site (K a)) (Y a)))
    (hσ : ∀ a, (e' a).IsComplexification (σ a) (translation ℂ W' (Site (K a)) (Y' a)))
    {F : ∀ a, Site (K a) → Z a → V a →L[ℝ] W a} {Γ : ∀ a, Site (K a) → Z a → W a →L[ℝ] U a}
    (hF : ∀ᶠ a in l, ∀ q, (ζ a).IsCovariantNear (ρ a) (σ a) (F a q) 0)
    (hF₂ : ∀ᶠ a in l, ∀ q, ContDiffAt ℝ 2 (F a q) 0)
    (hΓ₂ : ∀ᶠ a in l, ∀ q, ContDiffAt ℝ 2 (Γ a q) 0)
    {f₀ : EuclideanSpace ℝ (Fin 4) → (D → V') →ₗ[ℂ] (D' → W')}
    {g₀ : EuclideanSpace ℝ (Fin 4) → (D' → W') →ₗ[ℂ] (D'' → U')}
    (hf₀ : IsTorusSymbolOn l K (R {0}) L (fun a q' q ↦ blochFibre (c a) (c' a) (planeWave q')
      ((e a).extendHom (e' a) (F a q 0 : V a →ₗ[ℝ] W a))) fun p' _ ↦ f₀ p')
    (hg₀ : IsTorusSymbolOn l K (R {0}) L (fun a q' q ↦ blochFibre (c' a) (c'' a) (planeWave q')
      ((e' a).extendHom (e'' a) (Γ a q 0 : W a →ₗ[ℝ] U a))) fun p' _ ↦ g₀ p')
    {s₁ s₁' : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) →
      (Dz → Z') →ₗ[ℂ] (D → V') →ₗ[ℂ] (D' → W')}
    {s₁₀ : EuclideanSpace ℝ (Fin 4) → (Dz → Z') →ₗ[ℂ] (D → V') →ₗ[ℂ] (D' → W')}
    {s₂ : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) →
      (Dz → Z') →ₗ[ℂ] (Dz → Z') →ₗ[ℂ] (D → V') →ₗ[ℂ] (D' → W')}
    {t₁ t₁' : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) →
      (Dz → Z') →ₗ[ℂ] (D' → W') →ₗ[ℂ] (D'' → U')}
    {t₁₀ : EuclideanSpace ℝ (Fin 4) → (Dz → Z') →ₗ[ℂ] (D' → W') →ₗ[ℂ] (D'' → U')}
    {t₂ : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) →
      (Dz → Z') →ₗ[ℂ] (Dz → Z') →ₗ[ℂ] (D' → W') →ₗ[ℂ] (D'' → U')}
    (hvF : HasBlochVertexSymbolsOn R L l c c' cz e e' ez F s₁ s₁' s₁₀ s₂)
    (hvΓ : HasBlochVertexSymbolsOn R L l c' c'' cz e' e'' ez Γ t₁ t₁' t₁₀ t₂) :
    HasBlochVertexSymbolsOn R L l c c'' cz e e'' ez (fun a q z ↦ (Γ a q z).comp (F a q z))
      (fun p' p ↦ LinearMap.lcomp ℂ _ (f₀ p') ∘ₗ t₁ p' p +
        LinearMap.llcomp ℂ _ _ _ (g₀ (p' + p)) ∘ₗ s₁ p' p)
      (fun p' p ↦ LinearMap.lcomp ℂ _ (f₀ p') ∘ₗ t₁' p' p +
        LinearMap.llcomp ℂ _ _ _ (g₀ (p' - p)) ∘ₗ s₁' p' p)
      (fun p' ↦ LinearMap.lcomp ℂ _ (f₀ p') ∘ₗ t₁₀ p' +
        LinearMap.llcomp ℂ _ _ _ (g₀ p') ∘ₗ s₁₀ p')
      (fun p' p ↦ (t₂ p' p).compr₂ (LinearMap.lcomp ℂ _ (f₀ p')) +
        (LinearMap.llcomp ℂ _ _ _).compl₁₂ (t₁' (p' + p) p) (s₁ p' p) +
        ((LinearMap.llcomp ℂ _ _ _).compl₁₂ (t₁ (p' - p) p) (s₁' p' p)).flip +
        (s₂ p' p).compr₂ (LinearMap.llcomp ℂ _ _ _ (g₀ p'))) := by
  obtain ⟨hs₁, hs₁', hs₁₀, hs₂⟩ := hvF
  obtain ⟨ht₁, ht₁', ht₁₀, ht₂⟩ := hvΓ
  -- the factor at `0` commutes with the translations, and the derivatives at the Bloch waves
  -- shift the quasi-momenta by their characters
  have hF₀ := hF.mono fun a ha q ↦ isIntertwiningMap_extendHom_of_covariant (hρ a) (hσ a) (ha q)
  have hT (u : Dz → Z') := hF.mono fun a ha q ↦
    isTwistedIntertwiningMap_complexDerivMap_blochWave_self (hζ a) (hρ a) (hσ a) (ha q) (cz a) q u
  have hT' (u : Dz → Z') := hF.mono fun a ha q ↦
    isTwistedIntertwiningMap_complexDerivMap_blochWave_neg (hζ a) (hρ a) (hσ a) (ha q) (cz a) q u
  have hT₀ (u : Dz → Z') := hF.mono fun a ha q ↦
    isTwistedIntertwiningMap_complexDerivMap_blochWave_zero (hζ a) (hρ a) (hσ a) (ha q) (cz a) q u
  have hd := (hF₂.and hΓ₂).mono fun a ha q ↦
    (⟨ha.1 q, ha.2 q⟩ : ContDiffAt ℝ 2 (F a q) 0 ∧ ContDiffAt ℝ 2 (Γ a q) 0)
  have hd₁ := hd.mono fun a ha q ↦
    (⟨(ha q).1.differentiableAt (by simp), (ha q).2.differentiableAt (by simp)⟩ :
      DifferentiableAt ℝ (F a q) 0 ∧ DifferentiableAt ℝ (Γ a q) 0)
  -- the Leibniz rules, each factor read on the reading of its shifts
  refine ⟨fun u ↦ ?_, fun u ↦ ?_, fun u ↦ ?_, fun u u' ↦ ?_⟩
  · refine (IsTorusSymbolOn.blochFibre_complexDerivMap_comp (f₀ := fun p' _ ↦ f₀ p')
      (g₀ := fun p' _ ↦ g₀ p') 1 hF₀ (hT u) hd₁ (hf₀.mono (hR.anti (by decide)) fun _ _ _ ↦ id)
      hg₀ (hs₁ u) (ht₁ u) (hR.shift (by decide))).congr (fun _ _ _ ↦ rfl) fun p' p ↦ ?_
    rw [one_smul]
    rfl
  · refine (IsTorusSymbolOn.blochFibre_complexDerivMap_comp (f₀ := fun p' _ ↦ f₀ p')
      (g₀ := fun p' _ ↦ g₀ p') (-1) hF₀ (hT' u) hd₁
      (hf₀.mono (hR.anti (by decide)) fun _ _ _ ↦ id) hg₀ (hs₁' u) (ht₁' u)
      (hR.shift (by decide))).congr (fun _ _ _ ↦ rfl) fun p' p ↦ ?_
    rw [neg_one_smul, sub_eq_add_neg]
    rfl
  · refine (IsTorusSymbolOn.blochFibre_complexDerivMap_comp (f₀ := fun p' _ ↦ f₀ p')
      (g₀ := fun p' _ ↦ g₀ p') 0 hF₀ (hT₀ u) hd₁ hf₀ hg₀ (hs₁₀ u) (ht₁₀ u)
      (hR.shift (by decide))).congr (fun _ _ _ ↦ rfl) fun p' p ↦ ?_
    rw [zero_smul, add_zero]
    rfl
  · refine (IsTorusSymbolOn.blochFibre_complexDeriv₂Map_comp (f₀ := fun p' _ ↦ f₀ p')
      (g₀ := fun p' _ ↦ g₀ p') 1 (-1) 0 hF₀ (hT u') (hT' u)
      (hF.mono fun a ha q ↦ isTwistedIntertwiningMap_complexDeriv₂Map_blochWave (hζ a) (hρ a)
        (hσ a) (ha q) (cz a) q u u') hd (hf₀.mono (hR.anti (by decide)) fun _ _ _ ↦ id)
      ((hs₁ u').mono (hR.anti (by decide)) fun _ _ _ ↦ id)
      ((hs₁' u).mono (hR.anti (by decide)) fun _ _ _ ↦ id) (hs₂ u u') (ht₂ u u') (ht₁' u)
      (ht₁ u') hg₀ (hR.shift (by decide)) (hR.shift (by decide))
      (hR.shift (by decide))).congr (fun _ _ _ ↦ rfl) fun p' p ↦ ?_
    rw [one_smul, neg_one_smul, zero_smul, add_zero, sub_eq_add_neg]
    rfl

end Comp

/-! ### Inverses -/

section Inverse

variable {D D' Dz V' W' Z' : Type*} [AddCommGroup V'] [Module ℂ V'] [AddCommGroup W']
  [Module ℂ W'] [AddCommGroup Z'] [Module ℂ Z'] [FiniteDimensional ℂ V'] [FiniteDimensional ℂ W']
  [Finite D] [Finite D']
  [TopologicalSpace ((D → V') →ₗ[ℂ] (D' → W'))] [IsModuleTopology ℂ ((D → V') →ₗ[ℂ] (D' → W'))]
  [TopologicalSpace ((D' → W') →ₗ[ℂ] (D → V'))] [IsModuleTopology ℂ ((D' → W') →ₗ[ℂ] (D → V'))]
  {α : Type*} {l : Filter α} {K : α → ℕ} [∀ a, NeZero (K a)]
  {Y Y' Yz V W Z : α → Type*} [∀ a, AddAction (Site (K a)) (Y a)]
  [∀ a, AddAction (Site (K a)) (Y' a)] [∀ a, AddAction (Site (K a)) (Yz a)]
  [∀ a, NormedAddCommGroup (V a)] [∀ a, NormedSpace ℝ (V a)] [∀ a, FiniteDimensional ℝ (V a)]
  [∀ a, NormedAddCommGroup (W a)] [∀ a, NormedSpace ℝ (W a)] [∀ a, FiniteDimensional ℝ (W a)]
  [∀ a, NormedAddCommGroup (Z a)] [∀ a, NormedSpace ℝ (Z a)] [∀ a, FiniteDimensional ℝ (Z a)]
  {c : ∀ a, FundamentalChart (Site (K a)) D (Y a)}
  {c' : ∀ a, FundamentalChart (Site (K a)) D' (Y' a)}
  {cz : ∀ a, FundamentalChart (Site (K a)) Dz (Yz a)}
  {e : ∀ a, RealForm (V a) (Y a → V')} {e' : ∀ a, RealForm (W a) (Y' a → W')}
  {ez : ∀ a, RealForm (Z a) (Yz a → Z')}
  {R : Finset ℤ → Set (EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4))}
  {L : ∀ a, Site (K a) → Site (K a) → Prop}

/-- **The symbols of the vertices of the inverses** (Supplement `S-prop:bare-polarisation`,
Step 2; `S-sec:symbols`, "Symbols"): on a reading of the singular shifts (`IsShiftReading`), if
the vertices at the Bloch waves of `A` have the symbols `s` (`HasBlochVertexSymbolsOn`), `A` is
covariant near `0` under the translations and of class `C²` at `0` with `A_a(q)(0)` invertible,
and the inverses at `0` have the symbol `g₀(p')` on `R {0}`, then the vertices of
`z ↦ A(z)⁻¹` have the symbols of the expansion of the inverse (`complexDerivMap_inverse`,
`complexDeriv₂Map_inverse`), each factor at its quasi-momentum:
* `-g₀(p' + p) s₁(p', p) u g₀(p')` at the Bloch waves of `q`, `-g₀(p' - p) s₁'(p', p) u g₀(p')`
  at those of `-q`, `-g₀(p') s₁₀(p') u g₀(p')` at those of `0`;
* `g₀(p') s₁'(p' + p, p) u g₀(p' + p) s₁(p', p) u' g₀(p') +
  g₀(p') s₁(p' - p, p) u' g₀(p' - p) s₁'(p', p) u g₀(p') - g₀(p') s₂(p', p) u u' g₀(p')` for the
  vertices of second order

(`IsTorusSymbolOn.blochFibre_complexDerivMap_inverse`,
`IsTorusSymbolOn.blochFibre_complexDeriv₂Map_inverse`).  For the inverses of local operators,
`g₀(p')` is the inverse of their fibre symbol. -/
theorem HasBlochVertexSymbolsOn.inverse (hR : IsShiftReading K R L)
    {ζ : ∀ a, Representation ℝ (Multiplicative (Site (K a))) (Z a)}
    {ρ : ∀ a, Representation ℝ (Multiplicative (Site (K a))) (V a)}
    {σ : ∀ a, Representation ℝ (Multiplicative (Site (K a))) (W a)}
    (hζ : ∀ a, (ez a).IsComplexification (ζ a) (translation ℂ Z' (Site (K a)) (Yz a)))
    (hρ : ∀ a, (e a).IsComplexification (ρ a) (translation ℂ V' (Site (K a)) (Y a)))
    (hσ : ∀ a, (e' a).IsComplexification (σ a) (translation ℂ W' (Site (K a)) (Y' a)))
    {A : ∀ a, Site (K a) → Z a → V a →L[ℝ] W a}
    (hA : ∀ᶠ a in l, ∀ q, (ζ a).IsCovariantNear (ρ a) (σ a) (A a q) 0)
    (hA₂ : ∀ᶠ a in l, ∀ q, ContDiffAt ℝ 2 (A a q) 0)
    (hA₀ : ∀ᶠ a in l, ∀ q, (A a q 0).IsInvertible)
    {g₀ : EuclideanSpace ℝ (Fin 4) → (D' → W') →ₗ[ℂ] (D → V')}
    (hg₀ : IsTorusSymbolOn l K (R {0}) L (fun a q' q ↦ blochFibre (c' a) (c a) (planeWave q')
      ((e' a).extendHom (e a) ((A a q 0).inverse : W a →ₗ[ℝ] V a))) fun p' _ ↦ g₀ p')
    {s₁ s₁' : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) →
      (Dz → Z') →ₗ[ℂ] (D → V') →ₗ[ℂ] (D' → W')}
    {s₁₀ : EuclideanSpace ℝ (Fin 4) → (Dz → Z') →ₗ[ℂ] (D → V') →ₗ[ℂ] (D' → W')}
    {s₂ : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) →
      (Dz → Z') →ₗ[ℂ] (Dz → Z') →ₗ[ℂ] (D → V') →ₗ[ℂ] (D' → W')}
    (hv : HasBlochVertexSymbolsOn R L l c c' cz e e' ez A s₁ s₁' s₁₀ s₂) :
    HasBlochVertexSymbolsOn R L l c' c cz e' e ez (fun a q z ↦ (A a q z).inverse)
      (fun p' p ↦ -(LinearMap.llcomp ℂ _ _ _ (g₀ (p' + p)) ∘ₗ LinearMap.lcomp ℂ _ (g₀ p') ∘ₗ
        s₁ p' p))
      (fun p' p ↦ -(LinearMap.llcomp ℂ _ _ _ (g₀ (p' - p)) ∘ₗ LinearMap.lcomp ℂ _ (g₀ p') ∘ₗ
        s₁' p' p))
      (fun p' ↦ -(LinearMap.llcomp ℂ _ _ _ (g₀ p') ∘ₗ LinearMap.lcomp ℂ _ (g₀ p') ∘ₗ s₁₀ p'))
      (fun p' p ↦ (LinearMap.llcomp ℂ _ _ _).compl₁₂
          (LinearMap.llcomp ℂ _ _ _ (g₀ p') ∘ₗ s₁' (p' + p) p)
          (LinearMap.llcomp ℂ _ _ _ (g₀ (p' + p)) ∘ₗ LinearMap.lcomp ℂ _ (g₀ p') ∘ₗ s₁ p' p) +
        ((LinearMap.llcomp ℂ _ _ _).compl₁₂
          (LinearMap.llcomp ℂ _ _ _ (g₀ p') ∘ₗ s₁ (p' - p) p)
          (LinearMap.llcomp ℂ _ _ _ (g₀ (p' - p)) ∘ₗ LinearMap.lcomp ℂ _ (g₀ p') ∘ₗ
            s₁' p' p)).flip -
        (s₂ p' p).compr₂ (LinearMap.llcomp ℂ _ _ _ (g₀ p') ∘ₗ LinearMap.lcomp ℂ _ (g₀ p'))) := by
  obtain ⟨hs₁, hs₁', hs₁₀, hs₂⟩ := hv
  -- the inverse at `0` commutes with the translations, and the derivatives at the Bloch waves
  -- shift the quasi-momenta by their characters
  have hB₀ := hA.mono fun a ha q ↦
    isIntertwiningMap_extendHom_of_covariant (hσ a) (hρ a) (ha q).inverse
  have hT (u : Dz → Z') := hA.mono fun a ha q ↦
    isTwistedIntertwiningMap_complexDerivMap_blochWave_self (hζ a) (hρ a) (hσ a) (ha q) (cz a) q u
  have hT' (u : Dz → Z') := hA.mono fun a ha q ↦
    isTwistedIntertwiningMap_complexDerivMap_blochWave_neg (hζ a) (hρ a) (hσ a) (ha q) (cz a) q u
  have hT₀ (u : Dz → Z') := hA.mono fun a ha q ↦
    isTwistedIntertwiningMap_complexDerivMap_blochWave_zero (hζ a) (hρ a) (hσ a) (ha q) (cz a) q u
  have hd := (hA₂.and hA₀).mono fun a ha q ↦
    (⟨ha.1 q, ha.2 q⟩ : ContDiffAt ℝ 2 (A a q) 0 ∧ (A a q 0).IsInvertible)
  have hd₁ := hd.mono fun a ha q ↦
    (⟨(ha q).1.differentiableAt (by simp), (ha q).2⟩ :
      DifferentiableAt ℝ (A a q) 0 ∧ (A a q 0).IsInvertible)
  -- the expansion of the inverse, each factor read on the reading of its shifts
  refine ⟨fun u ↦ ?_, fun u ↦ ?_, fun u ↦ ?_, fun u u' ↦ ?_⟩
  · refine (IsTorusSymbolOn.blochFibre_complexDerivMap_inverse (g₀ := fun p' _ ↦ g₀ p') 1 hB₀
      (hT u) hd₁ (hg₀.mono (hR.anti (by decide)) fun _ _ _ ↦ id) (hs₁ u) hg₀
      (hR.shift (by decide))).congr (fun _ _ _ ↦ rfl) fun p' p ↦ ?_
    rw [one_smul]
    rfl
  · refine (IsTorusSymbolOn.blochFibre_complexDerivMap_inverse (g₀ := fun p' _ ↦ g₀ p') (-1) hB₀
      (hT' u) hd₁ (hg₀.mono (hR.anti (by decide)) fun _ _ _ ↦ id) (hs₁' u) hg₀
      (hR.shift (by decide))).congr (fun _ _ _ ↦ rfl) fun p' p ↦ ?_
    rw [neg_one_smul, sub_eq_add_neg]
    rfl
  · refine (IsTorusSymbolOn.blochFibre_complexDerivMap_inverse (g₀ := fun p' _ ↦ g₀ p') 0 hB₀
      (hT₀ u) hd₁ hg₀ (hs₁₀ u) hg₀ (hR.shift (by decide))).congr (fun _ _ _ ↦ rfl)
      fun p' p ↦ ?_
    rw [zero_smul, add_zero]
    rfl
  · refine (IsTorusSymbolOn.blochFibre_complexDeriv₂Map_inverse (g₀ := fun p' _ ↦ g₀ p') 1 (-1) 0
      hB₀ (hT u') (hT' u)
      (hA.mono fun a ha q ↦ isTwistedIntertwiningMap_complexDeriv₂Map_blochWave (hζ a) (hρ a)
        (hσ a) (ha q) (cz a) q u u') hd (hg₀.mono (hR.anti (by decide)) fun _ _ _ ↦ id)
      ((hs₁ u').mono (hR.anti (by decide)) fun _ _ _ ↦ id)
      ((hs₁' u).mono (hR.anti (by decide)) fun _ _ _ ↦ id) (hs₂ u u') hg₀ (hs₁ u') (hs₁' u)
      (fun j hj ↦ hR.shift ?_) (hR.shift (by decide)) (hR.shift (by decide))).congr
      (fun _ _ _ ↦ rfl) fun p' p ↦ ?_
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hj
      rcases hj with rfl | rfl | rfl | rfl <;> decide
    simp only [one_smul, neg_one_smul, zero_smul, add_zero, add_neg_cancel_right,
      neg_add_cancel_right, sub_eq_add_neg]
    rfl

end Inverse

/-! ### Transposes -/

section Adjoint

variable {D D' Dz E₀ E₀' Z₀ V₀ W₀ Z' : Type*} [Fintype D] [Fintype D']
  [NormedAddCommGroup E₀] [InnerProductSpace ℝ E₀] [FiniteDimensional ℝ E₀]
  [NormedAddCommGroup E₀'] [InnerProductSpace ℝ E₀'] [FiniteDimensional ℝ E₀']
  [NormedAddCommGroup Z₀] [NormedSpace ℝ Z₀] [FiniteDimensional ℝ Z₀]
  [AddCommGroup V₀] [Module ℂ V₀] [AddCommGroup W₀] [Module ℂ W₀] [AddCommGroup Z'] [Module ℂ Z']
  [TopologicalSpace ((D → V₀) →ₗ[ℂ] (D' → W₀))] [IsModuleTopology ℂ ((D → V₀) →ₗ[ℂ] (D' → W₀))]
  [TopologicalSpace ((D' → W₀) →ₗ[ℂ] (D → V₀))] [IsModuleTopology ℂ ((D' → W₀) →ₗ[ℂ] (D → V₀))]
  {α : Type*} {l : Filter α} {K : α → ℕ} [∀ a, NeZero (K a)] {Y Y' Yz : α → Type*}
  [∀ a, Fintype (Y a)] [∀ a, Fintype (Y' a)] [∀ a, Fintype (Yz a)]
  [∀ a, AddAction (Site (K a)) (Y a)] [∀ a, AddAction (Site (K a)) (Y' a)]
  [∀ a, AddAction (Site (K a)) (Yz a)]
  {c : ∀ a, FundamentalChart (Site (K a)) D (Y a)}
  {c' : ∀ a, FundamentalChart (Site (K a)) D' (Y' a)}
  {cz : ∀ a, FundamentalChart (Site (K a)) Dz (Yz a)}
  {e₀ : RealForm E₀ V₀} {e₀' : RealForm E₀' W₀} {eZ : RealForm Z₀ Z'}
  {ζ : ∀ a, Representation ℝ (Multiplicative (Site (K a))) (Yz a → Z₀)}
  {ρ : ∀ a, Representation ℝ (Multiplicative (Site (K a))) (PiLp 2 fun _ : Y a ↦ E₀)}
  {σ : ∀ a, Representation ℝ (Multiplicative (Site (K a))) (PiLp 2 fun _ : Y' a ↦ E₀')}
  {A : ∀ a, Site (K a) → (Yz a → Z₀) →
    (PiLp 2 fun _ : Y a ↦ E₀) →L[ℝ] (PiLp 2 fun _ : Y' a ↦ E₀')}
  {R : Finset ℤ → Set (EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4))}
  {L : ∀ a, Site (K a) → Site (K a) → Prop}

/-- **The symbols of the vertices of the transposes** (implicit in Supplement `S-sec:symbols`,
"Symbols", and `S-eq:vertex-symbols`): on a reading of the singular shifts (`IsShiftReading`), if
the family `A` of maps of the `ℓ²` fields of the tori, between representations complexified to
the translations, is covariant near `0` and of class `C²` there, and its vertices at the Bloch
waves have the symbols `g₁`, `g₁'`, `g₁₀`, `g₂`, then the vertices of its transposes
`z ↦ A(z)ᵀ` have the symbols
* `g₁'(p' + p, p)^*` at the Bloch waves of `q`, `g₁(p' - p, p)^*` at those of `-q`,
  `g₁₀(p')^*` at those of `0`, conjugate linear in the values on the cell;
* `g₂(p', p)^*` with the two fields exchanged, for the vertices of second order

(`IsTorusSymbolOn.blochFibre_complexDerivMap_adjoint`,
`IsTorusSymbolOn.blochFibre_complexDeriv₂Map_adjoint`): the conjugate of a Bloch wave of `ψ_q` is
the Bloch wave of `ψ_{-q}` (`RealForm.pi_conjₛₗ_blochWave_planeWave`). -/
theorem HasBlochVertexSymbolsOn.adjoint (hR : IsShiftReading K R L)
    (hζ : ∀ a, (RealForm.pi fun _ : Yz a ↦ eZ).IsComplexification (ζ a)
      (translation ℂ Z' (Site (K a)) (Yz a)))
    (hρ : ∀ a, (RealForm.piLp (fun _ : Y a ↦ e₀) 2).IsComplexification (ρ a)
      (translation ℂ V₀ (Site (K a)) (Y a)))
    (hσ : ∀ a, (RealForm.piLp (fun _ : Y' a ↦ e₀') 2).IsComplexification (σ a)
      (translation ℂ W₀ (Site (K a)) (Y' a)))
    (hA : ∀ᶠ a in l, ∀ q, (ζ a).IsCovariantNear (ρ a) (σ a) (A a q) 0)
    (hA₂ : ∀ᶠ a in l, ∀ q, ContDiffAt ℝ 2 (A a q) 0)
    {g₁ g₁' : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) →
      (Dz → Z') →ₗ[ℂ] (D → V₀) →ₗ[ℂ] (D' → W₀)}
    {g₁₀ : EuclideanSpace ℝ (Fin 4) → (Dz → Z') →ₗ[ℂ] (D → V₀) →ₗ[ℂ] (D' → W₀)}
    {g₂ : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) →
      (Dz → Z') →ₗ[ℂ] (Dz → Z') →ₗ[ℂ] (D → V₀) →ₗ[ℂ] (D' → W₀)}
    (h : HasBlochVertexSymbolsOn R L l c c' cz (fun a ↦ RealForm.piLp (fun _ : Y a ↦ e₀) 2)
      (fun a ↦ RealForm.piLp (fun _ : Y' a ↦ e₀') 2) (fun a ↦ RealForm.pi fun _ : Yz a ↦ eZ) A
      g₁ g₁' g₁₀ g₂) :
    HasBlochVertexSymbolsOn R L l c' c cz (fun a ↦ RealForm.piLp (fun _ : Y' a ↦ e₀') 2)
      (fun a ↦ RealForm.piLp (fun _ : Y a ↦ e₀) 2) (fun a ↦ RealForm.pi fun _ : Yz a ↦ eZ)
      (fun a q z ↦ ContinuousLinearMap.adjoint (A a q z))
      (fun p' p ↦ (RealForm.pi fun _ : Dz ↦ eZ).conjAdjoint (RealForm.piLp (fun _ : D ↦ e₀) 2)
        (RealForm.piLp (fun _ : D' ↦ e₀') 2) (g₁' (p' + p) p))
      (fun p' p ↦ (RealForm.pi fun _ : Dz ↦ eZ).conjAdjoint (RealForm.piLp (fun _ : D ↦ e₀) 2)
        (RealForm.piLp (fun _ : D' ↦ e₀') 2) (g₁ (p' - p) p))
      (fun p' ↦ (RealForm.pi fun _ : Dz ↦ eZ).conjAdjoint (RealForm.piLp (fun _ : D ↦ e₀) 2)
        (RealForm.piLp (fun _ : D' ↦ e₀') 2) (g₁₀ p'))
      (fun p' p ↦ (RealForm.pi fun _ : Dz ↦ eZ).conjAdjoint₂ (RealForm.piLp (fun _ : D ↦ e₀) 2)
        (RealForm.piLp (fun _ : D' ↦ e₀') 2) (g₂ p' p).flip) := by
  -- the vertices of the transposes are the adjoints of those of `A` at the conjugate Bloch waves,
  -- which shift the quasi-momenta by the opposite characters
  have hc (a : α) := RealForm.pi_conjₛₗ_blochWave_planeWave eZ (cz a)
  set cZ := RealForm.pi fun _ : Dz ↦ eZ
  refine ⟨fun u ↦ ?_, fun u ↦ ?_, fun u ↦ ?_, fun u u' ↦ ?_⟩
  · refine (IsTorusSymbolOn.blochFibre_complexDerivMap_adjoint 1 (fun a q ↦ hc a q u)
      (hA.mono fun a ha q ↦ isTwistedIntertwiningMap_complexDerivMap_blochWave_neg (hζ a) (hρ a)
        (hσ a) (ha q) (cz a) q (cZ.conjₛₗ u))
      (h.vertex' (cZ.conjₛₗ u)) (hR.shift (by decide))).congr
      (fun _ _ _ ↦ rfl) fun p' p ↦ by rw [one_zsmul]; rfl
  · refine (IsTorusSymbolOn.blochFibre_complexDerivMap_adjoint (-1)
      (fun a q ↦ by rw [hc a (-q) u, neg_neg])
      (hA.mono fun a ha q ↦ by
        simpa only [neg_neg] using isTwistedIntertwiningMap_complexDerivMap_blochWave_self (hζ a)
          (hρ a) (hσ a) (ha q) (cz a) q (cZ.conjₛₗ u))
      (h.vertex (cZ.conjₛₗ u)) (hR.shift (by decide))).congr
      (fun _ _ _ ↦ rfl) fun p' p ↦ by rw [neg_one_zsmul, ← sub_eq_add_neg]; rfl
  · refine (IsTorusSymbolOn.blochFibre_complexDerivMap_adjoint 0
      (fun a q ↦ by rw [hc a 0 u, neg_zero])
      (hA.mono fun a ha q ↦ by
        simpa only [neg_zero] using isTwistedIntertwiningMap_complexDerivMap_blochWave_zero (hζ a)
          (hρ a) (hσ a) (ha q) (cz a) q (cZ.conjₛₗ u))
      (h.vertex₀ (cZ.conjₛₗ u)) (hR.shift (by decide))).congr
      (fun _ _ _ ↦ rfl) fun p' p ↦ by rw [zero_zsmul, add_zero]; rfl
  · refine (IsTorusSymbolOn.blochFibre_complexDeriv₂Map_adjoint 0
      (fun a q ↦ by rw [hc a (-q) u, neg_neg]) (fun a q ↦ hc a q u') hA₂
      (hA.mono fun a ha q ↦ by
        simpa only [neg_zero] using isTwistedIntertwiningMap_complexDeriv₂Map_blochWave (hζ a)
          (hρ a) (hσ a) (ha q) (cz a) q (cZ.conjₛₗ u') (cZ.conjₛₗ u))
      (h.vertex₂ (cZ.conjₛₗ u') (cZ.conjₛₗ u)) (hR.shift (by decide))).congr
      (fun _ _ _ ↦ rfl) fun p' p ↦ by rw [zero_zsmul, add_zero]; rfl

end Adjoint

/-! ### Linear combinations -/

section Linear

variable {D D' Dz V' W' Z' : Type*} [AddCommGroup V'] [Module ℂ V'] [AddCommGroup W']
  [Module ℂ W'] [AddCommGroup Z'] [Module ℂ Z'] [TopologicalSpace ((D → V') →ₗ[ℂ] (D' → W'))]
  {α : Type*} {l : Filter α} {K : α → ℕ} [∀ a, NeZero (K a)] {Y Y' Yz V W Z : α → Type*}
  [∀ a, AddAction (Site (K a)) (Y a)] [∀ a, AddAction (Site (K a)) (Y' a)]
  [∀ a, AddAction (Site (K a)) (Yz a)]
  [∀ a, NormedAddCommGroup (V a)] [∀ a, NormedSpace ℝ (V a)] [∀ a, NormedAddCommGroup (W a)]
  [∀ a, NormedSpace ℝ (W a)] [∀ a, NormedAddCommGroup (Z a)] [∀ a, NormedSpace ℝ (Z a)]
  {c : ∀ a, FundamentalChart (Site (K a)) D (Y a)}
  {c' : ∀ a, FundamentalChart (Site (K a)) D' (Y' a)}
  {cz : ∀ a, FundamentalChart (Site (K a)) Dz (Yz a)}
  {e : ∀ a, RealForm (V a) (Y a → V')} {e' : ∀ a, RealForm (W a) (Y' a → W')}
  {ez : ∀ a, RealForm (Z a) (Yz a → Z')}
  {R : Finset ℤ → Set (EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4))}
  {L : ∀ a, Site (K a) → Site (K a) → Prop}
  {F G : ∀ a, Site (K a) → Z a → V a →L[ℝ] W a}
  {s₁ s₁' t₁ t₁' : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) →
    (Dz → Z') →ₗ[ℂ] (D → V') →ₗ[ℂ] (D' → W')}
  {s₁₀ t₁₀ : EuclideanSpace ℝ (Fin 4) → (Dz → Z') →ₗ[ℂ] (D → V') →ₗ[ℂ] (D' → W')}
  {s₂ t₂ : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) →
    (Dz → Z') →ₗ[ℂ] (Dz → Z') →ₗ[ℂ] (D → V') →ₗ[ℂ] (D' → W')}

namespace HasBlochVertexSymbolsOn

/-- **The symbols of the vertices of a sum** (Supplement `S-eq:vertex-symbols`, `S-sec:symbols`):
if the vertices at the Bloch waves of the families `F_a(q)` and `G_a(q)`, of class `C²` at `0`
eventually along `l`, have the symbols `s` and `t`, then those of `z ↦ F(z) + G(z)` have the
symbols `s + t` (`complexDerivMap_add`, `complexDeriv₂Map_add`). -/
theorem add [ContinuousAdd ((D → V') →ₗ[ℂ] (D' → W'))]
    (hF₂ : ∀ᶠ a in l, ∀ q, ContDiffAt ℝ 2 (F a q) 0)
    (hG₂ : ∀ᶠ a in l, ∀ q, ContDiffAt ℝ 2 (G a q) 0)
    (hF : HasBlochVertexSymbolsOn R L l c c' cz e e' ez F s₁ s₁' s₁₀ s₂)
    (hG : HasBlochVertexSymbolsOn R L l c c' cz e e' ez G t₁ t₁' t₁₀ t₂) :
    HasBlochVertexSymbolsOn R L l c c' cz e e' ez (fun a q z ↦ F a q z + G a q z) (s₁ + t₁)
      (s₁' + t₁') (s₁₀ + t₁₀) (s₂ + t₂) where
  vertex u := ((hF.vertex u).add (hG.vertex u)).congr' ((hF₂.and hG₂).mono fun a ha q' q _ ↦ by
    rw [complexDerivMap_add (ez a) (e a) (e' a) ((ha.1 q).differentiableAt (by simp))
      ((ha.2 q).differentiableAt (by simp)), LinearMap.add_apply, blochFibre_add])
    fun _ _ ↦ rfl
  vertex' u := ((hF.vertex' u).add (hG.vertex' u)).congr' ((hF₂.and hG₂).mono fun a ha q' q _ ↦ by
    rw [complexDerivMap_add (ez a) (e a) (e' a) ((ha.1 q).differentiableAt (by simp))
      ((ha.2 q).differentiableAt (by simp)), LinearMap.add_apply, blochFibre_add])
    fun _ _ ↦ rfl
  vertex₀ u := ((hF.vertex₀ u).add (hG.vertex₀ u)).congr' ((hF₂.and hG₂).mono fun a ha q' q _ ↦ by
    rw [complexDerivMap_add (ez a) (e a) (e' a) ((ha.1 q).differentiableAt (by simp))
      ((ha.2 q).differentiableAt (by simp)), LinearMap.add_apply, blochFibre_add])
    fun _ _ ↦ rfl
  vertex₂ u u' := ((hF.vertex₂ u u').add (hG.vertex₂ u u')).congr'
    ((hF₂.and hG₂).mono fun a ha q' q _ ↦ by
      rw [complexDeriv₂Map_add (ez a) (e a) (e' a) (ha.1 q) (ha.2 q), LinearMap.add_apply,
        LinearMap.add_apply, blochFibre_add])
    fun _ _ ↦ rfl

/-- **The symbols of the vertices of a negative** are the negatives of the symbols. -/
theorem neg [ContinuousNeg ((D → V') →ₗ[ℂ] (D' → W'))]
    (hF : HasBlochVertexSymbolsOn R L l c c' cz e e' ez F s₁ s₁' s₁₀ s₂) :
    HasBlochVertexSymbolsOn R L l c c' cz e e' ez (fun a q z ↦ -F a q z) (-s₁) (-s₁') (-s₁₀)
      (-s₂) where
  vertex u := (hF.vertex u).neg.congr (fun a q' q ↦ by
    rw [complexDerivMap_neg, LinearMap.neg_apply, blochFibre_neg]) fun _ _ ↦ rfl
  vertex' u := (hF.vertex' u).neg.congr (fun a q' q ↦ by
    rw [complexDerivMap_neg, LinearMap.neg_apply, blochFibre_neg]) fun _ _ ↦ rfl
  vertex₀ u := (hF.vertex₀ u).neg.congr (fun a q' q ↦ by
    rw [complexDerivMap_neg, LinearMap.neg_apply, blochFibre_neg]) fun _ _ ↦ rfl
  vertex₂ u u' := (hF.vertex₂ u u').neg.congr (fun a q' q ↦ by
    rw [complexDeriv₂Map_neg, LinearMap.neg_apply, LinearMap.neg_apply, blochFibre_neg])
    fun _ _ ↦ rfl

/-- **The symbols of the vertices of a difference** (`HasBlochVertexSymbolsOn.add`,
`HasBlochVertexSymbolsOn.neg`): the vertices of `z ↦ F(z) - G(z)` have the symbols `s - t`. -/
theorem sub [ContinuousAdd ((D → V') →ₗ[ℂ] (D' → W'))]
    [ContinuousNeg ((D → V') →ₗ[ℂ] (D' → W'))]
    (hF₂ : ∀ᶠ a in l, ∀ q, ContDiffAt ℝ 2 (F a q) 0)
    (hG₂ : ∀ᶠ a in l, ∀ q, ContDiffAt ℝ 2 (G a q) 0)
    (hF : HasBlochVertexSymbolsOn R L l c c' cz e e' ez F s₁ s₁' s₁₀ s₂)
    (hG : HasBlochVertexSymbolsOn R L l c c' cz e e' ez G t₁ t₁' t₁₀ t₂) :
    HasBlochVertexSymbolsOn R L l c c' cz e e' ez (fun a q z ↦ F a q z - G a q z) (s₁ - t₁)
      (s₁' - t₁') (s₁₀ - t₁₀) (s₂ - t₂) := by
  simpa only [sub_eq_add_neg] using hF.add hF₂ (hG₂.mono fun _ ha q ↦ (ha q).neg) hG.neg

/-- **The symbols of the vertices of a real multiple** are the complex multiples of the symbols.
No smoothness is needed. -/
theorem const_smul [ContinuousConstSMul ℂ ((D → V') →ₗ[ℂ] (D' → W'))]
    (hF : HasBlochVertexSymbolsOn R L l c c' cz e e' ez F s₁ s₁' s₁₀ s₂) (r : ℝ) :
    HasBlochVertexSymbolsOn R L l c c' cz e e' ez (fun a q z ↦ r • F a q z) ((r : ℂ) • s₁)
      ((r : ℂ) • s₁') ((r : ℂ) • s₁₀) ((r : ℂ) • s₂) where
  vertex u := ((hF.vertex u).const_smul (r : ℂ)).congr (fun a q' q ↦ by
    rw [complexDerivMap_const_smul, LinearMap.smul_apply, blochFibre_smul]) fun _ _ ↦ rfl
  vertex' u := ((hF.vertex' u).const_smul (r : ℂ)).congr (fun a q' q ↦ by
    rw [complexDerivMap_const_smul, LinearMap.smul_apply, blochFibre_smul]) fun _ _ ↦ rfl
  vertex₀ u := ((hF.vertex₀ u).const_smul (r : ℂ)).congr (fun a q' q ↦ by
    rw [complexDerivMap_const_smul, LinearMap.smul_apply, blochFibre_smul]) fun _ _ ↦ rfl
  vertex₂ u u' := ((hF.vertex₂ u u').const_smul (r : ℂ)).congr (fun a q' q ↦ by
    rw [complexDeriv₂Map_const_smul, LinearMap.smul_apply, LinearMap.smul_apply,
      blochFibre_smul]) fun _ _ ↦ rfl

/-- **The vertices of a sum with a constant** are those of the family. -/
theorem add_const (hF : HasBlochVertexSymbolsOn R L l c c' cz e e' ez F s₁ s₁' s₁₀ s₂)
    (C : ∀ a, Site (K a) → V a →L[ℝ] W a) :
    HasBlochVertexSymbolsOn R L l c c' cz e e' ez (fun a q z ↦ F a q z + C a q) s₁ s₁' s₁₀
      s₂ where
  vertex u := by simpa only [complexDerivMap_add_const] using hF.vertex u
  vertex' u := by simpa only [complexDerivMap_add_const] using hF.vertex' u
  vertex₀ u := by simpa only [complexDerivMap_add_const] using hF.vertex₀ u
  vertex₂ u u' := by simpa only [complexDeriv₂Map_add_const] using hF.vertex₂ u u'

/-- **The vertices of a constant minus a family** are the negatives of those of the family
(`HasBlochVertexSymbolsOn.neg`, `HasBlochVertexSymbolsOn.add_const`): for instance those of
`Π(X) = 1 - Q(X)ᵀ(Q(X)Q(X)ᵀ)⁻¹Q(X)`. -/
theorem const_sub [ContinuousNeg ((D → V') →ₗ[ℂ] (D' → W'))]
    (hF : HasBlochVertexSymbolsOn R L l c c' cz e e' ez F s₁ s₁' s₁₀ s₂)
    (C : ∀ a, Site (K a) → V a →L[ℝ] W a) :
    HasBlochVertexSymbolsOn R L l c c' cz e e' ez (fun a q z ↦ C a q - F a q z) (-s₁) (-s₁')
      (-s₁₀) (-s₂) := by
  simpa only [neg_add_eq_sub] using hF.neg.add_const C

end HasBlochVertexSymbolsOn

end Linear

end CoreLean.WilsonLoop
