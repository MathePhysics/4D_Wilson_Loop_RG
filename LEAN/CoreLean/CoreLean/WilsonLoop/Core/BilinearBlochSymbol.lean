module

public import CoreLean.WilsonLoop.Core.TaylorFibreSymbol
public import CoreLean.WilsonLoop.Core.TaylorSymbolEquation

/-!
# The calculus of the bilinear symbols at the Bloch waves

Supplement `S-sec:symbols` ("Symbols": the operators are local, their composites and their
inverses are taken fibrewise), `S-lem:top-taylor` (i).  The coefficient of second order of the
map `Φ` read off an equation `F ∘ Φ = Ψ` (`isTorusSymbolAlong_complexFieldDeriv₂_of_comp_eq`)
needs the bilinear symbol of the second derivative `F̃₂` of `F` at the Bloch waves of `-q` and `q`
(`HasBlochSymbol₂On`).  The maps `F` of the Supplement are sums of local maps composed with
local linear operators, so their second derivatives are sums of bilinear maps composed on the left
and on the right with linear operators which commute with the translations.  This file shows that
the bilinear symbols are stable under these operations:

* a bilinear map `B` which commutes with the translations takes the Bloch waves of `-q` and `q` to
  a Bloch wave of `0` (`Representation.IsIntertwiningMap.apply_apply_mem_isotypic`), so a linear
  operator `T` composed on the left acts on it through its fibre `t₀` at the trivial character:
  `T ∘ B` has the symbol `t₀ f₂(p)` (`HasBlochSymbol₂On.compr₂`);
* linear operators `S`, `S'` which commute with the translations, composed on the right, act on
  the Bloch waves of `-q` and `q` through their fibres, with the symbols `s(-p)` and `s'(p)`: the
  composite `B[S ·, S' ·]` has the symbol `f₂(p)[s(-p) ·, s'(p) ·]`
  (`HasBlochSymbol₂On.compl₁₂`);
* the symbols add, subtract, scale and sum (`HasBlochSymbol₂On.add`, …), and the exchange of
  the two arguments reads them at `-p` (`HasBlochSymbol₂On.flip`).

The second derivative of a map which commutes with the translations near `0` commutes with them
(`isIntertwiningMap_complexFDeriv₂`).

## Main statements

* `isIntertwiningMap_complexFDeriv₂`: the complex second derivative of an equivariant map is a
  bilinear map commuting with the complexified actions.
* `HasBlochSymbol₂On.of_eventually_eq`: a bilinear symbol from its values on all the labels.
* `HasBlochSymbol₂On.congr'`, `.zero`, `.add`, `.neg`, `.sub`, `.smul`, `.sum`, `.flip`.
* `HasBlochSymbol₂On.compr₂`: composition on the left with a linear operator.
* `HasBlochSymbol₂On.compl₁₂`: composition on the right with linear operators commuting with
  the translations.

## References

* Supplement (`BALABAN_SUPPLEMENT.tex`) `S-sec:symbols` ("Symbols"), `S-lem:top-taylor` (i).
-/

@[expose] public section

open Filter Function Representation AddAction
open scoped Topology

noncomputable section

namespace CoreLean.WilsonLoop

/-! ### The second derivative of an equivariant map commutes with the actions -/

section Equivariant

variable {G Z W Vz Vw : Type*} [Group G] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [FiniteDimensional ℝ Z] [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [AddCommGroup Vz] [Module ℂ Vz] [AddCommGroup Vw] [Module ℂ Vw] {ez : RealForm Z Vz}
  {ew : RealForm W Vw} {ζ : Representation ℝ G Z} {ξ : Representation ℝ G W}
  {σz : Representation ℂ G Vz} {σw : Representation ℂ G Vw}

/-- **The complex second derivative of an equivariant map commutes with the actions**: if
`F(ζ(g) z) = ξ(g) F(z)` near `0` and `σz`, `σw` complexify `ζ`, `ξ`, then
`F̃₂[σz(g) z̃, σz(g) z̃'] = σw(g) F̃₂[z̃, z̃']` (`IsEquivariantNear.fderiv_fderiv_apply`, the
extension being determined by the real fields, `RealForm.ext_incl`). -/
theorem isIntertwiningMap_complexFDeriv₂ (hz : ez.IsComplexification ζ σz)
    (hw : ew.IsComplexification ξ σw) {F : Z → W} (hF : ζ.IsEquivariantNear ξ F 0) :
    σz.IsIntertwiningMap (σz.linHom σw) (complexFDeriv₂ ez ew F) := by
  refine isIntertwiningMap_linHom_iff.2 fun g x y ↦ ?_
  have key : (complexFDeriv₂ ez ew F).compl₁₂ (σz g) (σz g) =
      (complexFDeriv₂ ez ew F).compr₂ (σw g) :=
    ez.ext_incl fun a ↦ ez.ext_incl fun b ↦ by
      have h := hF.fderiv_fderiv_apply g a b
      rw [map_zero] at h
      simp only [LinearMap.compl₁₂_apply, LinearMap.compr₂_apply, ← hz g, complexFDeriv₂_incl_incl,
        h, hw g]
  exact LinearMap.congr_fun (LinearMap.congr_fun key x) y

end Equivariant

/-! ### The calculus of the bilinear symbols -/

section Calculus

variable {α : Type*} {l : Filter α} {K : α → ℕ} [∀ a, NeZero (K a)]
  {Dz Dx Dw Dv Z' X' W' V' : Type*} [AddCommGroup Z'] [Module ℂ Z'] [AddCommGroup X']
  [Module ℂ X'] [AddCommGroup W'] [Module ℂ W'] [AddCommGroup V'] [Module ℂ V']
  {Yz Yx Yw Yv : α → Type*} [∀ a, AddAction (Site (K a)) (Yz a)]
  [∀ a, AddAction (Site (K a)) (Yx a)] [∀ a, AddAction (Site (K a)) (Yw a)]
  [∀ a, AddAction (Site (K a)) (Yv a)]
  {cz : ∀ a, FundamentalChart (Site (K a)) Dz (Yz a)}
  {cx : ∀ a, FundamentalChart (Site (K a)) Dx (Yx a)}
  {cw : ∀ a, FundamentalChart (Site (K a)) Dw (Yw a)}
  {cv : ∀ a, FundamentalChart (Site (K a)) Dv (Yv a)}
  {B B' : ∀ a, (Yz a → Z') →ₗ[ℂ] (Yz a → Z') →ₗ[ℂ] (Yw a → W')}
  {f₂ f₂' : EuclideanSpace ℝ (Fin 4) → (Dz → Z') →ₗ[ℂ] (Dz → Z') →ₗ[ℂ] (Dw → W')}
  {R R' : Set (EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4))}
  {L L' : ∀ a, Site (K a) → Site (K a) → Prop}

namespace HasBlochSymbol₂On

variable (l cz cw) in
/-- **A bilinear symbol from its values on all the labels**: if, eventually along `l`, the values
on the cell of `B_a[ψ_{-q} u, ψ_q u']` are `f₂(p)[u, u']` at the momentum `p` of every label `q`,
and `f₂` is periodic and its coordinates are continuous on `R`, then `f₂` is the bilinear
symbol of `B` (`HasBlochSymbol₂On`).  This is the form in which the bilinear maps of local
maps have their symbols, trigonometric polynomials read on the large tori. -/
theorem of_eventually_eq
    (h : ∀ᶠ a in l, ∀ q u u', blochRestrict ℂ (cw a)
      (B a (blochWave (cz a) (planeWave (-q)) u) (blochWave (cz a) (planeWave q) u')) =
        f₂ (torusMomentum q) u u')
    (hper : ∀ ℓ ∈ EuclideanSpace.cubicLattice (Fin 4) Real.pi, ∀ p, f₂ (p + ℓ) = f₂ p)
    (hcont : ∀ u u' (ℓ : Module.Dual ℂ (Dw → W')), ContinuousOn
      (fun x : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) ↦ ℓ (f₂ x.2 u u')) R) :
    HasBlochSymbol₂On l cz cw R L B f₂ := fun u u' ℓ ↦
  { periodic_left := fun _ _ _ _ ↦ rfl
    periodic_right := fun ℓ' hℓ' _ p ↦ by rw [hper ℓ' hℓ' p]
    continuousOn := hcont u u' ℓ
    eventually_apply_torusMomentum := by
      filter_upwards [h] with a ha q _ _
      rw [ha] }

variable (l cz cw) in
/-- `HasBlochSymbol₂On.of_eventually_eq` for a symbol continuous off `p ≡ 0`. -/
theorem _root_.CoreLean.WilsonLoop.HasBlochSymbol₂Along.of_eventually_eq
    (h : ∀ᶠ a in l, ∀ q u u', blochRestrict ℂ (cw a)
      (B a (blochWave (cz a) (planeWave (-q)) u) (blochWave (cz a) (planeWave q) u')) =
        f₂ (torusMomentum q) u u')
    (hper : ∀ ℓ ∈ EuclideanSpace.cubicLattice (Fin 4) Real.pi, ∀ p, f₂ (p + ℓ) = f₂ p)
    (hcont : ∀ u u' (ℓ : Module.Dual ℂ (Dw → W')),
      ContinuousOn (fun p ↦ ℓ (f₂ p u u')) {p | 0 < momentumDist p}) :
    HasBlochSymbol₂Along l cz cw B f₂ :=
  HasBlochSymbol₂On.of_eventually_eq l cz cw h hper fun u u' ℓ ↦
    (hcont u u' ℓ).comp continuous_snd.continuousOn fun _ hx ↦ hx.1

/-- **A bilinear symbol is one on a smaller set, read at fewer labels.** -/
theorem mono (h : HasBlochSymbol₂On l cz cw R L B f₂) (hR : R' ⊆ R)
    (hL : ∀ a q' q, L' a q' q → L a q' q) : HasBlochSymbol₂On l cz cw R' L' B f₂ := fun u u' ℓ ↦
  (h u u' ℓ).mono hR hL

/-- **A bilinear symbol at every pair of labels** is one off `p ≡ 0`. -/
theorem _root_.CoreLean.WilsonLoop.HasBlochFibreSymbol₂Along.hasBlochSymbol₂Along
    (h : HasBlochFibreSymbol₂Along l cz cw B f₂) : HasBlochSymbol₂Along l cz cw B f₂ :=
  h.mono (Set.subset_univ _) fun _ _ _ _ ↦ trivial

/-- **The bilinear symbol of a family which agrees eventually with one that has a symbol.** -/
theorem congr' (h : HasBlochSymbol₂On l cz cw R L B f₂) (hB : ∀ᶠ a in l, B' a = B a)
    (hf : ∀ p, f₂' p = f₂ p) : HasBlochSymbol₂On l cz cw R L B' f₂' := fun u u' ℓ ↦
  (h u u' ℓ).congr' (by filter_upwards [hB] with a ha _ _ _ using by rw [ha])
    fun _ p ↦ by rw [hf]

variable (l cz cw) in
/-- **The zero bilinear map has the symbol `0`.** -/
protected theorem zero :
    HasBlochSymbol₂On l cz cw R L (fun a ↦ (0 : (Yz a → Z') →ₗ[ℂ] (Yz a → Z') →ₗ[ℂ] (Yw a → W')))
      fun _ ↦ 0 := fun _ _ ℓ ↦
  (IsTorusSymbolOn.const l K R L (0 : ℂ)).congr (fun _ _ _ ↦ by simp) fun _ _ ↦ by simp

/-- **Bilinear symbols add.** -/
protected theorem add (h : HasBlochSymbol₂On l cz cw R L B f₂)
    (h' : HasBlochSymbol₂On l cz cw R L B' f₂') :
    HasBlochSymbol₂On l cz cw R L (fun a ↦ B a + B' a) fun p ↦ f₂ p + f₂' p := fun u u' ℓ ↦
  ((h u u' ℓ).add (h' u u' ℓ)).congr (fun _ _ _ ↦ by simp) fun _ _ ↦ by simp

/-- **Bilinear symbols negate.** -/
protected theorem neg (h : HasBlochSymbol₂On l cz cw R L B f₂) :
    HasBlochSymbol₂On l cz cw R L (fun a ↦ -B a) fun p ↦ -f₂ p := fun u u' ℓ ↦
  (h u u' ℓ).neg.congr (fun _ _ _ ↦ by simp) fun _ _ ↦ by simp

/-- **Bilinear symbols subtract.** -/
protected theorem sub (h : HasBlochSymbol₂On l cz cw R L B f₂)
    (h' : HasBlochSymbol₂On l cz cw R L B' f₂') :
    HasBlochSymbol₂On l cz cw R L (fun a ↦ B a - B' a) fun p ↦ f₂ p - f₂' p := fun u u' ℓ ↦
  ((h u u' ℓ).sub (h' u u' ℓ)).congr (fun _ _ _ ↦ by simp) fun _ _ ↦ by simp

/-- **Bilinear symbols scale.** -/
protected theorem smul (h : HasBlochSymbol₂On l cz cw R L B f₂) (c : ℂ) :
    HasBlochSymbol₂On l cz cw R L (fun a ↦ c • B a) fun p ↦ c • f₂ p := fun u u' ℓ ↦
  ((h u u' ℓ).const_smul c).congr (fun _ _ _ ↦ by simp) fun _ _ ↦ by simp

/-- **Finite sums of bilinear symbols are bilinear symbols.** -/
protected theorem sum {ι : Type*} (s : Finset ι)
    {B : ι → ∀ a, (Yz a → Z') →ₗ[ℂ] (Yz a → Z') →ₗ[ℂ] (Yw a → W')}
    {f₂ : ι → EuclideanSpace ℝ (Fin 4) → (Dz → Z') →ₗ[ℂ] (Dz → Z') →ₗ[ℂ] (Dw → W')}
    (h : ∀ i ∈ s, HasBlochSymbol₂On l cz cw R L (B i) (f₂ i)) :
    HasBlochSymbol₂On l cz cw R L (fun a ↦ ∑ i ∈ s, B i a) fun p ↦ ∑ i ∈ s, f₂ i p :=
  fun u u' ℓ ↦ (IsTorusSymbolOn.sum s fun i hi ↦ h i hi u u' ℓ).congr
    (fun _ _ _ ↦ by simp [LinearMap.sum_apply]) fun _ _ ↦ by simp [LinearMap.sum_apply]

/-- **The symbol of the bilinear maps with the arguments exchanged** is that of `B` with the
arguments exchanged, at the opposite momentum: `B_a[ψ_q u', ψ_{-q} u]` is the value of `B_a` at
the Bloch waves of the label `-q` (`IsTorusSymbolOn.comp_neg`). -/
protected theorem flip [IsNegReading K R L] (h : HasBlochSymbol₂On l cz cw R L B f₂) :
    HasBlochSymbol₂On l cz cw R L (fun a ↦ (B a).flip) fun p ↦ (f₂ (-p)).flip := fun u u' ℓ ↦
  (h u' u ℓ).comp_neg.congr (fun _ _ _ ↦ by simp) fun _ _ ↦ rfl

/-- **A linear operator composed on the left acts through its fibre at the trivial character**:
if the bilinear maps `B_a` commute with the translations, their values at the Bloch waves of `-q`
and `q` are Bloch waves of `0` (`Representation.IsIntertwiningMap.apply_apply_mem_isotypic`), so
the values on the cell of `T_a B_a[ψ_{-q} u, ψ_q u']` are those of `B_a[ψ_{-q} u, ψ_q u']` under
the fibre `t₀` of `T_a` at the trivial character, and `T ∘ B` has the symbol `t₀ f₂(p)`.  The
operators `T_a` need not commute with the translations: only their fibre at the trivial character
is read.  For a family `T` with a fibre symbol `t` this is `t(0)`
(`HasFibreSymbol.eventually_blochFibre_zero`). -/
theorem compr₂ (h : HasBlochSymbol₂On l cz cw R L B f₂)
    (hB : ∀ᶠ a in l, (translation ℂ Z' (Site (K a)) (Yz a)).IsIntertwiningMap
      ((translation ℂ Z' (Site (K a)) (Yz a)).linHom (translation ℂ W' (Site (K a)) (Yw a)))
      (B a))
    {T : ∀ a, (Yw a → W') →ₗ[ℂ] (Yv a → V')} {t₀ : (Dw → W') →ₗ[ℂ] (Dv → V')}
    (hT : ∀ᶠ a in l, blochFibre (cw a) (cv a) (planeWave 0) (T a) = t₀) :
    HasBlochSymbol₂On l cz cv R L (fun a ↦ (B a).compr₂ (T a)) fun p ↦ (f₂ p).compr₂ t₀ :=
  fun u u' ℓ ↦ (h u u' (ℓ ∘ₗ t₀)).congr' (by
    filter_upwards [hB, hT] with a hBa hTa _ q _
    have hmem := hBa.apply_apply_mem_isotypic (blochWave_mem_isotypic (cz a) (planeWave (-q)) u)
      (blochWave_mem_isotypic (cz a) (planeWave q) u')
    rw [planeWave_neg, neg_add_cancel, ← planeWave_zero_eq_zero (n := K a), ← planeWave_neg]
      at hmem
    rw [LinearMap.compr₂_apply, LinearMap.comp_apply, ← hTa, blochFibre_apply,
      blochWave_blochRestrict _ _ hmem]) fun _ _ ↦ rfl

/-- **Linear operators composed on the right act through their fibres**: if the operators `S_a`,
`S'_a` commute with the translations and their fibres at the plane waves of the external labels
have the symbols `s(p)`, `s'(p)` (as for a fibre symbol, periodic and continuous on the reading,
`HasFibreSymbol.isTorusSymbolOn_external`), then `B_a[S_a ·, S'_a ·]` has the bilinear symbol
`f₂(p)[s(-p) ·, s'(p) ·]`: the Bloch waves of `-q` and `q` are carried to the Bloch waves of their
fibres (`IsIntertwiningMap.apply_blochWave`), the fibre at `-q` having the symbol `s(-p)`
(`IsTorusSymbolOn.comp_neg`), and the bilinear symbol is evaluated at the symbols
(`IsTorusSymbolOn.linearMap_apply₂`). -/
theorem compl₁₂ [IsNegReading K R L] [Finite Dx] [Module.Finite ℂ X']
    [TopologicalSpace ((Dz → Z') →ₗ[ℂ] (Dx → X'))] [IsModuleTopology ℂ ((Dz → Z') →ₗ[ℂ] (Dx → X'))]
    {B : ∀ a, (Yx a → X') →ₗ[ℂ] (Yx a → X') →ₗ[ℂ] (Yw a → W')}
    {f₂ : EuclideanSpace ℝ (Fin 4) → (Dx → X') →ₗ[ℂ] (Dx → X') →ₗ[ℂ] (Dw → W')}
    (h : HasBlochSymbol₂On l cx cw R L B f₂) {S S' : ∀ a, (Yz a → Z') →ₗ[ℂ] (Yx a → X')}
    (hS : ∀ᶠ a in l, (translation ℂ Z' (Site (K a)) (Yz a)).IsIntertwiningMap
      (translation ℂ X' (Site (K a)) (Yx a)) (S a))
    (hS' : ∀ᶠ a in l, (translation ℂ Z' (Site (K a)) (Yz a)).IsIntertwiningMap
      (translation ℂ X' (Site (K a)) (Yx a)) (S' a))
    {s s' : EuclideanSpace ℝ (Fin 4) → (Dz → Z') →ₗ[ℂ] (Dx → X')}
    (hs : IsTorusSymbolOn l K R L (fun a _ q ↦ blochFibre (cz a) (cx a) (planeWave q) (S a))
      fun _ p ↦ s p)
    (hs' : IsTorusSymbolOn l K R L (fun a _ q ↦ blochFibre (cz a) (cx a) (planeWave q) (S' a))
      fun _ p ↦ s' p) :
    HasBlochSymbol₂On l cz cw R L (fun a ↦ (B a).compl₁₂ (S a) (S' a))
      fun p ↦ (f₂ p).compl₁₂ (s (-p)) (s' p) := fun u u' ℓ ↦ by
  -- the coordinates of the values on the cell of the fibres at the Bloch waves
  have coord {T : ∀ a, Site (K a) → Site (K a) → (Dz → Z') →ₗ[ℂ] (Dx → X')}
      {M : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) → (Dz → Z') →ₗ[ℂ] (Dx → X')}
      (hT : IsTorusSymbolOn l K R L T M) (u : Dz → Z') (ℓ' : Module.Dual ℂ (Dx → X')) :
      IsTorusSymbolOn l K R L (fun a q' q ↦ ℓ' (T a q' q u)) fun p' p ↦ ℓ' (M p' p u) :=
    hT.map (φ := ℓ' ∘ₗ LinearMap.applyₗ u)
      (IsModuleTopology.continuous_of_linearMap (ℓ' ∘ₗ LinearMap.applyₗ u))
  have hneg : IsTorusSymbolOn l K R L
      (fun a _ q ↦ blochFibre (cz a) (cx a) (planeWave (-q)) (S a)) fun _ p ↦ s (-p) :=
    hs.comp_neg
  have hL : ∀ v v', IsTorusSymbolOn l K R L
      (fun a (_ q : Site (K a)) ↦ ((B a).compl₁₂ (blochWave (cx a) (planeWave (-q)))
        (blochWave (cx a) (planeWave q))).compr₂ (ℓ ∘ₗ blochRestrict ℂ (cw a)) v v')
      fun _ p ↦ (f₂ p).compr₂ ℓ v v' := fun v v' ↦
    (h v v' ℓ).congr (fun _ _ _ ↦ by simp only [LinearMap.compr₂_apply, LinearMap.compl₁₂_apply,
      LinearMap.comp_apply]) fun _ _ ↦ by simp only [LinearMap.compr₂_apply]
  refine (IsTorusSymbolOn.linearMap_apply₂ hL (coord hneg u) (coord hs' u')).congr' ?_
    fun _ _ ↦ by simp only [LinearMap.compr₂_apply, LinearMap.compl₁₂_apply]
  filter_upwards [hS, hS'] with a hSa hS'a _ q _
  simp only [LinearMap.compr₂_apply, LinearMap.compl₁₂_apply, LinearMap.comp_apply]
  rw [hSa.apply_blochWave (c := cz a) (c' := cx a) (χ := planeWave (-q)) u,
    hS'a.apply_blochWave (c := cz a) (c' := cx a) (χ := planeWave q) u']

end HasBlochSymbol₂On

end Calculus

end CoreLean.WilsonLoop
