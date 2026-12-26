module

public import CoreLean.WilsonLoop.Core.TorusSymbolInverse
public import CoreLean.WilsonLoop.Core.VertexChainRule
public import CoreLean.WilsonLoop.ForMathlib.Topology.Algebra.Module.ModuleTopology

/-!
# The symbols of the coefficients of first order of a map of the fields from a fibre equation

Supplement `S-lem:top-taylor` (i) and `S-sec:symbols` ("Symbols": "inverses, projections, and
Schur complements are taken fibrewise"): the coefficient of first order of the logarithm `Φ` of
the configuration in the Landau gauge is `A₁ = a₀H_kB`, `H_k = GQ^*(QGQ^*)^{-1}` a composite of
local operators at `U = 1` and of inverses of such operators.  Its fibres at the plane waves are
read off a linear equation `A ∘ T = F` which the complex extension `T` of the derivative `DΦ(0)`
satisfies, with operators `A`, `F` whose fibres have symbols `s(p)`, `f(p)`, periodic and
continuous off `p ≡ 0`, and `s(p)` invertible there: the fibre of `T` at the plane wave of
`q ≠ 0` is `s(p)⁻¹ f(p)` (`IsTorusSymbolAlong.blochFibre_of_comp_eq`).

The derivative of a map `Φ` of the real fields at the complex fields `w ⊗ X`
(`complexFieldDeriv`) is the complex extension `complexFieldDerivMap eE ez Φ` of `DΦ(0)` at the
field `b ↦ w(b) X` (`complexFieldDerivMap_smul_incl`), which commutes with the translations when
`Φ` is equivariant (`isIntertwiningMap_complexFieldDerivMap`).  The plane wave `e_ν ψ_q ⊗ X` is the
Bloch wave of `ψ_q` with the values `e_ν ⊗ X` on the one-point cell of the top lattice
(`smul_incl_planeWaveField_eq_blochWave`), and its conjugate is the plane wave of `-q`
(`star_planeWaveField`).  So the symbol of the fibres of `T` gives the symbols `φ₁`, `φ₁'` of the
values on the cell of the coefficients of first order
(`HasTaylorCellSymbols₁Along.of_isTorusSymbolAlong_blochFibre`), read at `p` and `-p`
(`IsTorusSymbolOn.comp_neg`).

## Main definitions

* `complexFieldDerivMap eE ez Φ`: the complex extension of the derivative `DΦ(0)`.
* `planeWaveCell eE ν X`: the values `e_ν ⊗ X` of the plane wave `e_ν ψ_q ⊗ X` on the one-point
  cell of the top lattice.

## Main statements

* `torusMomentum_neg_add_mem_cubicLattice`, `IsTorusSymbolOn.comp_neg`: the momentum of `-q` is
  `-p_q` modulo `2πℤ^ι`, so symbols read at the opposite labels are read at the opposite momenta.
* `HasFibreSymbol.isTorusSymbolOn_external`, `HasFibreSymbol.isTorusSymbolAlong_external`: a
  periodic fibre symbol, continuous on the reading, is a symbol in the external momentum.
* `IsTorusSymbolAlong.blochFibre_of_comp_eq`,
  `HasFibreSymbol.isTorusSymbolAlong_blochFibre_of_comp_eq`: **the symbol of the solution of a
  fibre equation**.
* `complexFieldDerivMap_smul_incl`, `isIntertwiningMap_complexFieldDerivMap`.
* `HasTaylorCellSymbols₁Along.of_isTorusSymbolAlong_blochFibre`: the symbols of the coefficients
  of first order from the symbol of the fibres of the derivative.

## References

* Supplement (`BALABAN_SUPPLEMENT.tex`) `S-lem:top-taylor` (i), `S-sec:symbols` ("Symbols").
-/

@[expose] public section

open Filter Function Representation AddAction
open scoped Real

noncomputable section

namespace CoreLean.WilsonLoop

/-! ### The opposite labels -/

/-- **The momentum of `-q` is `-p_q` modulo `2πℤ^ι`**: `p_{-q} + p_q ∈ 2πℤ^ι`. -/
theorem torusMomentum_neg_add_mem_cubicLattice {ι : Type*} {N : ℕ} [NeZero N]
    (q : ι → ZMod N) :
    torusMomentum (-q) + torusMomentum q ∈ EuclideanSpace.cubicLattice ι π := by
  simpa [sub_eq_add_neg] using torusMomentum_add_zsmul_sub_mem_cubicLattice 0 q (-1)

/-- **A reading of the symbols which is stable under `(p', p) ↦ (-p', -p)`**: the regular set `R` of
the momenta and the condition `L` on the labels.  Both readings of the symbols are: off the singular
points of any shifts (`isNegReading_torusSymbolRegularSet`), and everywhere
(`isNegReading_univ`). -/
class IsNegReading {ι α : Type*} (K : α → ℕ) (R : Set (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι))
    (L : ∀ a, (ι → ZMod (K a)) → (ι → ZMod (K a)) → Prop) : Prop where
  /-- The regular set is stable. -/
  regular : ∀ x ∈ R, (-x.1, -x.2) ∈ R
  /-- The condition on the labels is stable. -/
  labels : ∀ a q' q, L a q' q → L a (-q') (-q)

instance isNegReading_univ {ι α : Type*} (K : α → ℕ) :
    IsNegReading K (Set.univ : Set (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)) fun _ _ _ ↦ True :=
  ⟨fun _ _ ↦ trivial, fun _ _ _ _ ↦ trivial⟩

instance isNegReading_torusSymbolRegularSet {ι α : Type*} [Fintype ι] (K : α → ℕ) (S : Finset ℤ) :
    IsNegReading K (torusSymbolRegularSet S : Set (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι))
      (TorusSymbolRegularLabels K) where
  regular x hx := by
    refine ⟨?_, fun k hk ↦ ?_⟩
    · change 0 < momentumDist (-x.2)
      rw [momentumDist_neg]
      exact hx.1
    · change 0 < momentumDist (-x.1 + k • -x.2)
      rw [smul_neg, ← neg_add, momentumDist_neg]
      exact hx.2 k hk
  labels _ q' q h := by
    refine ⟨neg_ne_zero.2 h.1, ?_⟩
    rw [AddSubgroup.zmultiples_neg, neg_mem_iff]
    exact h.2

/-- **A symbol read at the opposite labels is read at the opposite momenta**: if `M` is a symbol of
`g`, then `M(-p', -p)` is a symbol of `g_a(-q', -q)` on the same reading, the momentum of `-q` being
`-p_q` modulo `2πℤ^ι` (`torusMomentum_neg_add_mem_cubicLattice`). -/
theorem IsTorusSymbolOn.comp_neg {ι : Type*} [Finite ι] {α : Type*} {l : Filter α} {K : α → ℕ}
    [∀ a, NeZero (K a)] {E : Type*} [TopologicalSpace E]
    {R : Set (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)}
    {L : ∀ a, (ι → ZMod (K a)) → (ι → ZMod (K a)) → Prop} [hR : IsNegReading K R L]
    {g : ∀ a, (ι → ZMod (K a)) → (ι → ZMod (K a)) → E}
    {M : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι → E} (h : IsTorusSymbolOn l K R L g M) :
    IsTorusSymbolOn l K R L (fun a q' q ↦ g a (-q') (-q)) fun p' p ↦ M (-p') (-p) where
  periodic_left ℓ hℓ p' p := by
    rw [neg_add, h.periodic_left _ (neg_mem hℓ)]
  periodic_right ℓ hℓ p' p := by
    rw [neg_add, h.periodic_right _ (neg_mem hℓ)]
  continuousOn := by
    have := Fintype.ofFinite ι
    refine h.continuousOn.comp (f := fun x : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
      (-x.1, -x.2)) ?_ hR.regular
    exact (continuous_fst.neg.prodMk continuous_snd.neg).continuousOn
  eventually_apply_torusMomentum := by
    filter_upwards [h.eventually_apply_torusMomentum] with a hK q q' hq
    rw [← hK (-q) (-q') (hR.labels a q' q hq),
      ← h.periodic_left _ (torusMomentum_neg_add_mem_cubicLattice q'),
      ← h.periodic_right _ (torusMomentum_neg_add_mem_cubicLattice q)]
    simp

/-! ### The fibres of the solution of a linear equation -/

section FibreEquation

variable {α : Type*} {l : Filter α} {K : α → ℕ} [∀ a, NeZero (K a)]
  {D D' V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  {Y Y' : α → Type*} [∀ a, AddAction (Site (K a)) (Y a)] [∀ a, AddAction (Site (K a)) (Y' a)]
  {c : ∀ a, FundamentalChart (Site (K a)) D (Y a)}
  {c' : ∀ a, FundamentalChart (Site (K a)) D' (Y' a)}

/-- **A fibre symbol is a symbol in the external momentum**, on a reading: if the fibres of `T_a` at
the plane waves have the symbol `s` (`HasFibreSymbol`), periodic, and `(p', p) ↦ s(p)` is continuous
on `R`, then `s(p)` is the symbol of the fibres at the plane wave of the external label `q`.  This
is the form in which the coefficients of first order of a map of the fields are read
(`HasTaylorCellSymbolsAlong`); `HasFibreSymbol.isTorusSymbolAlong` reads the internal label. -/
theorem HasFibreSymbol.isTorusSymbolOn_external [TopologicalSpace ((D → V) →ₗ[ℂ] (D' → W))]
    {R : Set (EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4))}
    {L : ∀ a, Site (K a) → Site (K a) → Prop} {T : ∀ a, (Y a → V) →ₗ[ℂ] (Y' a → W)}
    {s : EuclideanSpace ℝ (Fin 4) → (D → V) →ₗ[ℂ] (D' → W)} (h : HasFibreSymbol l c c' T s)
    (hper : ∀ ℓ ∈ EuclideanSpace.cubicLattice (Fin 4) π, ∀ p, s (p + ℓ) = s p)
    (hcont : ContinuousOn (fun x : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) ↦ s x.2) R) :
    IsTorusSymbolOn l K R L (fun a _ q ↦ blochFibre (c a) (c' a) (planeWave q) (T a))
      fun _ p ↦ s p := by
  refine ⟨fun _ _ _ _ ↦ rfl, fun ℓ hℓ _ p ↦ hper ℓ hℓ p, hcont, ?_⟩
  filter_upwards [h] with a hK q q' _
  exact (hK q).symm

/-- `HasFibreSymbol.isTorusSymbolOn_external` for a fibre symbol continuous off `p ≡ 0`. -/
theorem HasFibreSymbol.isTorusSymbolAlong_external [TopologicalSpace ((D → V) →ₗ[ℂ] (D' → W))]
    {T : ∀ a, (Y a → V) →ₗ[ℂ] (Y' a → W)}
    {s : EuclideanSpace ℝ (Fin 4) → (D → V) →ₗ[ℂ] (D' → W)} (h : HasFibreSymbol l c c' T s)
    (hper : ∀ ℓ ∈ EuclideanSpace.cubicLattice (Fin 4) π, ∀ p, s (p + ℓ) = s p)
    (hcont : ContinuousOn s {p | 0 < momentumDist p}) :
    IsTorusSymbolAlong l K ∅ (fun a _ q ↦ blochFibre (c a) (c' a) (planeWave q) (T a))
      fun _ p ↦ s p :=
  h.isTorusSymbolOn_external hper (hcont.comp continuous_snd.continuousOn fun _ hx ↦ hx.1)

/-- **The symbol of the solution of a fibre equation** (Supplement `S-sec:symbols`, "Symbols":
"inverses ... are taken fibrewise"): let `T_a` commute with the translations and solve
`A_a ∘ T_a = F_a`, where the fibres of `A_a` and `F_a` at the plane waves of the external labels
have the symbols `s(p)`, `f(p)` (`IsTorusSymbolAlong`), with `s(p)` invertible at `p ≢ 0`.  Then
the fibres of `T_a` have the symbol `s(p)⁻¹ f(p)`: the fibre of `A_a ∘ T_a` is the composite of
the fibres (`IsIntertwiningMap.blochFibre_comp`), and the inverse of a symbol is a symbol
(`IsTorusSymbolAlong.moduleEnd_ringInverse`).  Nothing is asked at `p ≡ 0`, where the fibre
equation may be degenerate (the constant fields of the gauge directions). -/
theorem IsTorusSymbolAlong.blochFibre_of_comp_eq [Finite D'] [FiniteDimensional ℂ W]
    [TopologicalSpace (Module.End ℂ (D' → W))] [IsModuleTopology ℂ (Module.End ℂ (D' → W))]
    [TopologicalSpace ((D → V) →ₗ[ℂ] (D' → W))] [IsModuleTopology ℂ ((D → V) →ₗ[ℂ] (D' → W))]
    {T F : ∀ a, (Y a → V) →ₗ[ℂ] (Y' a → W)} {A : ∀ a, Module.End ℂ (Y' a → W)}
    {s : EuclideanSpace ℝ (Fin 4) → Module.End ℂ (D' → W)}
    {f : EuclideanSpace ℝ (Fin 4) → (D → V) →ₗ[ℂ] (D' → W)}
    (hT : ∀ᶠ a in l, (translation ℂ V (Site (K a)) (Y a)).IsIntertwiningMap
      (translation ℂ W (Site (K a)) (Y' a)) (T a))
    (hA : IsTorusSymbolAlong l K ∅ (fun a _ q ↦ blochFibre (c' a) (c' a) (planeWave q) (A a))
      fun _ p ↦ s p)
    (hF : IsTorusSymbolAlong l K ∅ (fun a _ q ↦ blochFibre (c a) (c' a) (planeWave q) (F a))
      fun _ p ↦ f p)
    (hAT : ∀ᶠ a in l, A a ∘ₗ T a = F a) (hs : ∀ p, 0 < momentumDist p → IsUnit (s p)) :
    IsTorusSymbolAlong l K ∅ (fun a _ q ↦ blochFibre (c a) (c' a) (planeWave q) (T a))
      fun _ p ↦ Ring.inverse (s p) ∘ₗ f p := by
  have hA' := hA.moduleEnd_ringInverse fun x hx ↦ hs x.2 hx.1
  refine ((hA'.map₂ hF LinearMap.continuous_uncurry_comp).congr_of_eventually ?_)
  filter_upwards [hT, hA.eventually_apply_torusMomentum, hAT] with a hTa hAa hATa q hq q' hq'
  have hu : IsUnit (blochFibre (c' a) (c' a) (planeWave q) (A a)) :=
    hAa q q' ⟨hq, hq'⟩ ▸ hs _ (momentumDist_torusMomentum_pos_iff.2 hq)
  rw [← hATa, hTa.blochFibre_comp, ← LinearMap.comp_assoc, ← Module.End.mul_eq_comp,
    Ring.inverse_mul_cancel _ hu, Module.End.one_eq_id, LinearMap.id_comp]

/-- **The symbol of the solution of a fibre equation, from fibre symbols**: as
`IsTorusSymbolAlong.blochFibre_of_comp_eq`, with fibre symbols `s`, `f` of `A`, `F` at all the
labels (`HasFibreSymbol`), periodic and continuous off `p ≡ 0`
(`HasFibreSymbol.isTorusSymbolAlong_external`). -/
theorem HasFibreSymbol.isTorusSymbolAlong_blochFibre_of_comp_eq [Finite D']
    [FiniteDimensional ℂ W]
    [TopologicalSpace (Module.End ℂ (D' → W))] [IsModuleTopology ℂ (Module.End ℂ (D' → W))]
    [TopologicalSpace ((D → V) →ₗ[ℂ] (D' → W))] [IsModuleTopology ℂ ((D → V) →ₗ[ℂ] (D' → W))]
    {T F : ∀ a, (Y a → V) →ₗ[ℂ] (Y' a → W)} {A : ∀ a, Module.End ℂ (Y' a → W)}
    {s : EuclideanSpace ℝ (Fin 4) → Module.End ℂ (D' → W)}
    {f : EuclideanSpace ℝ (Fin 4) → (D → V) →ₗ[ℂ] (D' → W)}
    (hT : ∀ᶠ a in l, (translation ℂ V (Site (K a)) (Y a)).IsIntertwiningMap
      (translation ℂ W (Site (K a)) (Y' a)) (T a))
    (hA : HasFibreSymbol l c' c' A s) (hF : HasFibreSymbol l c c' F f)
    (hAT : ∀ᶠ a in l, A a ∘ₗ T a = F a) (hs : ∀ p, 0 < momentumDist p → IsUnit (s p))
    (hsper : ∀ ℓ ∈ EuclideanSpace.cubicLattice (Fin 4) π, ∀ p, s (p + ℓ) = s p)
    (hfper : ∀ ℓ ∈ EuclideanSpace.cubicLattice (Fin 4) π, ∀ p, f (p + ℓ) = f p)
    (hscont : ContinuousOn s {p | 0 < momentumDist p})
    (hfcont : ContinuousOn f {p | 0 < momentumDist p}) :
    IsTorusSymbolAlong l K ∅ (fun a _ q ↦ blochFibre (c a) (c' a) (planeWave q) (T a))
      fun _ p ↦ Ring.inverse (s p) ∘ₗ f p :=
  IsTorusSymbolAlong.blochFibre_of_comp_eq hT (hA.isTorusSymbolAlong_external hsper hscont)
    (hF.isTorusSymbolAlong_external hfper hfcont) hAT hs

end FibreEquation

/-! ### The derivative of a map of the fields at the complex fields -/

section ComplexFieldDerivMap

variable {β E V Z Vz : Type*} [NormedAddCommGroup E]
  [NormedSpace ℝ E] [AddCommGroup V] [Module ℂ V] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [AddCommGroup Vz] [Module ℂ Vz] (eE : RealForm E V) (ez : RealForm Z Vz)

/-- **The complex extension of the derivative at `0` of a map of the fields**: `DΦ(0)`, a real
linear map of the real fields `β → E`, extended to the complex fields `β → V`
(`RealForm.extendHom`).  At the field `b ↦ w(b) X` it is `complexFieldDeriv`
(`complexFieldDerivMap_smul_incl`). -/
def complexFieldDerivMap (Φ : (β → E) → Z) : (β → V) →ₗ[ℂ] Vz :=
  (RealForm.pi fun _ : β ↦ eE).extendHom ez (fderiv ℝ Φ 0 : (β → E) →ₗ[ℝ] Z)

@[simp]
theorem complexFieldDerivMap_incl (Φ : (β → E) → Z) (b : β → E) :
    complexFieldDerivMap eE ez Φ ((RealForm.pi fun _ : β ↦ eE).incl b) =
      ez.incl (fderiv ℝ Φ 0 b) :=
  RealForm.extendHom_incl _ _ _ _

/-- **The extended derivative at the field `w ⊗ X` is `complexFieldDeriv`**:
`DΦ(0)~[b ↦ w(b) X] = Σ_b w(b) DΦ(0)[X 𝟙_b]` (`RealForm.extendLinear_pi_smul_incl`). -/
theorem complexFieldDerivMap_smul_incl [Fintype β] [DecidableEq β] (Φ : (β → E) → Z) (X : E)
    (w : β → ℂ) :
    complexFieldDerivMap eE ez Φ (fun b ↦ w b • eE.incl X) = complexFieldDeriv ez Φ X w := by
  rw [complexFieldDerivMap, RealForm.extendHom_eq_extendLinear,
    RealForm.extendLinear_pi_smul_incl, complexFieldDeriv]

/-- **The extended derivative of an equivariant map commutes with the translations**: if `Φ` is
equivariant near `0` under the translations of the fields and `ζ`, and `σ` complexifies `ζ`,
then `DΦ(0)~` intertwines the translations of the complex fields and `σ`
(`IsEquivariantNear.fderiv_apply`, `IsComplexification.isIntertwiningMap_extendHom`). -/
theorem isIntertwiningMap_complexFieldDerivMap [Finite β] [FiniteDimensional ℝ E]
    [FiniteDimensional ℝ Z]
    {H : Type*} [AddCommGroup H] [AddAction H β] {ζ : Representation ℝ (Multiplicative H) Z}
    {σ : Representation ℂ (Multiplicative H) Vz} (hζ : ez.IsComplexification ζ σ) {Φ : (β → E) → Z}
    (hΦ : (translation ℝ E H β).IsEquivariantNear ζ Φ 0) :
    (translation ℂ V H β).IsIntertwiningMap σ (complexFieldDerivMap eE ez Φ) :=
  have := Fintype.ofFinite β
  (RealForm.isComplexification_translation H β eE).isIntertwiningMap_extendHom hζ
    ⟨fun g x ↦ by
      have h := hΦ.fderiv_apply g x
      rw [map_zero] at h
      simpa using h⟩

end ComplexFieldDerivMap

/-! ### The plane waves on the one-point cells -/

section PlaneWave

attribute [local instance] AddAction.prodSnd

variable {K : ℕ} [NeZero K] {E V : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup V]
  [Module ℂ V]

/-- **The conjugate of a plane wave is the plane wave of `-q`**:
`(c e^{ip·y})^* = c^* e^{-ip·y}`. -/
theorem star_planeWaveField (q : Site K) (c : Fin 4 → ℂ) :
    star (planeWaveField q c) = planeWaveField (-q) (star c) := by
  funext b
  simp only [Pi.star_apply, planeWaveField, star_mul', planeWave_neg, AddChar.neg_apply,
    AddChar.map_neg_eq_conj, RCLike.star_def]

/-- **The values `e_ν ⊗ X` of the plane wave `e_ν ψ_q ⊗ X` on the one-point cell** of the chart
`(FundamentalChart.self _).prodSnd (Fin 4)` of the bonds of the top lattice. -/
def planeWaveCell (eE : RealForm E V) (ν : Fin 4) (X : E) : Fin 4 × Unit → V :=
  fun d ↦ (Pi.single ν 1 : Fin 4 → ℂ) d.1 • eE.incl X

/-- **The plane wave `c ψ_q ⊗ X` is a Bloch wave of `ψ_q`** on the bonds of the top lattice, with
the values `c ⊗ X` on the one-point cell (`FundamentalChart.self`, `FundamentalChart.prodSnd`). -/
theorem smul_incl_planeWaveField_eq_blochWave (eE : RealForm E V) (q : Site K) (ν : Fin 4)
    (X : E) :
    (fun b ↦ planeWaveField q (Pi.single ν 1) b • eE.incl X) =
      blochWave ((FundamentalChart.self (Site K)).prodSnd (Fin 4)) (planeWave q)
        (planeWaveCell eE ν X) := by
  funext b
  obtain ⟨⟨h, μ, u⟩, rfl⟩ := ((FundamentalChart.self (Site K)).prodSnd (Fin 4)).equiv.surjective b
  rw [blochWave_apply_equiv]
  simp only [FundamentalChart.prodSnd_equiv_apply, FundamentalChart.self_equiv_apply,
    planeWaveField, planeWaveCell, mul_smul, smul_comm (planeWave q h)]

end PlaneWave

/-! ### The symbols of the coefficients of first order -/

section Taylor

attribute [local instance] AddAction.prodSnd

variable {Dz E V Z' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [AddCommGroup V]
  [Module ℂ V] [AddCommGroup Z'] [Module ℂ Z'] {α : Type*} {l : Filter α} {K : α → ℕ}
  [∀ a, NeZero (K a)] {Yz Z : α → Type*} [∀ a, AddAction (Site (K a)) (Yz a)]
  [∀ a, NormedAddCommGroup (Z a)] [∀ a, NormedSpace ℝ (Z a)]
  {cz : ∀ a, FundamentalChart (Site (K a)) Dz (Yz a)} {ez : ∀ a, RealForm (Z a) (Yz a → Z')}

/-- **The symbols of the coefficients of first order from the symbol of the fibres of the
derivative** (Supplement `S-lem:top-taylor` (i), `S-sec:symbols`, "Symbols"): if the fibres of the
complex extensions `DΦ_a(0)~` of the derivatives (`complexFieldDerivMap`) at the plane waves of the
external labels `q` have the symbol `M(p)` from the one-point cells of the top lattice to the cells
`cz a`, then the values on the cell of the coefficients of first order at `e_ν ψ_q ⊗ X` and at its
conjugate have the symbols `M(p)[e_ν ⊗ X]` and `M(-p)[e_μ ⊗ X]` (`planeWaveCell`), the conjugate
being the plane wave of `-q` (`star_planeWaveField`, `IsTorusSymbolOn.comp_neg`). -/
theorem HasTaylorCellSymbols₁Along.of_isTorusSymbolAlong_blochFibre (eE : RealForm E V)
    [TopologicalSpace ((Fin 4 × Unit → V) →ₗ[ℂ] (Dz → Z'))]
    [IsModuleTopology ℂ ((Fin 4 × Unit → V) →ₗ[ℂ] (Dz → Z'))]
    {Φ : ∀ a, (Fin 4 × Site (K a) → E) → Z a}
    {M : EuclideanSpace ℝ (Fin 4) → (Fin 4 × Unit → V) →ₗ[ℂ] (Dz → Z')}
    (hM : IsTorusSymbolAlong l K ∅ (fun a _ q ↦ blochFibre
      ((FundamentalChart.self (Site (K a))).prodSnd (Fin 4)) (cz a) (planeWave q)
        (complexFieldDerivMap eE (ez a) (Φ a))) fun _ p ↦ M p) :
    HasTaylorCellSymbols₁Along l cz ez Φ (fun p ν X ↦ M p (planeWaveCell eE ν X))
      (fun p μ X ↦ M (-p) (planeWaveCell eE μ X)) where
  symbol₁ ν X ℓ := by
    refine (hM.map (φ := fun T ↦ ℓ (T (planeWaveCell eE ν X)))
      (IsModuleTopology.continuous_of_linearMap
        (ℓ ∘ₗ LinearMap.applyₗ (planeWaveCell eE ν X)))).congr (fun a _ q ↦ ?_) fun _ _ ↦ rfl
    rw [blochFibre_apply, ← smul_incl_planeWaveField_eq_blochWave,
      complexFieldDerivMap_smul_incl]
  symbol₁' μ X ℓ := by
    refine (hM.comp_neg.map (φ := fun T ↦ ℓ (T (planeWaveCell eE μ X)))
      (IsModuleTopology.continuous_of_linearMap
        (ℓ ∘ₗ LinearMap.applyₗ (planeWaveCell eE μ X)))).congr (fun a _ q ↦ ?_) fun _ _ ↦ rfl
    rw [blochFibre_apply, ← smul_incl_planeWaveField_eq_blochWave,
      complexFieldDerivMap_smul_incl, star_planeWaveField, ← Pi.single_star, star_one]

end Taylor

end CoreLean.WilsonLoop
