module

public import CoreLean.WilsonLoop.Core.VertexFamilyAdjoint
public import CoreLean.WilsonLoop.Core.VertexSymbolOn

/-!
# The symbols of the fibres of the vertices of transposes, for every reading

Implicit in Supplement `S-sec:symbols` ("Symbols") and `S-eq:vertex-symbols`.  The derivative of
the transposes `z ↦ A(z)ᵀ` of a family of maps of the real `ℓ²` fields at a complex field `w` is
the adjoint of the derivative of `A` at the conjugate field `w̄` (`complexDerivMap_adjoint`,
`complexDeriv₂Map_adjoint`), and the adjoint of a map which shifts the quasi-momenta by `-j ψ_q`
shifts them by `j ψ_q`, its fibre being the adjoint of the fibre of the map at the shifted momentum
(`blochFibre_adjoint_of_isTwistedIntertwiningMap`).  So a symbol `g(p', p)` of the fibres of the
vertex of `A` at `w̄`, on a reading `(R₁, L₁)`, gives the symbol `g(p' + j p, p)^*` of the fibres
of the vertex of `Aᵀ` at `w`, on every reading which shifts by `j` into `(R₁, L₁)`
(`IsTorusReadingShift`).

These are the vertex fields of the adjoint rules of `HasBlochVertexSymbolsAlong` and of
`HasBlochVertexFibresAlong`, each of which applies them with its own reading.

## Main statements

* `RealForm.pi_conjₛₗ_blochWave_planeWave`: the conjugate of a Bloch wave of `ψ_q` is a Bloch wave
  of `ψ_{-q}`.
* `IsTorusSymbolOn.blochFibre_complexDerivMap_adjoint`: the vertices of the transposes.
* `IsTorusSymbolOn.blochFibre_complexDeriv₂Map_adjoint`: the vertices of second order.

## References

* Supplement (`BALABAN_SUPPLEMENT.tex`) `S-sec:symbols` ("Symbols"), `S-eq:vertex-symbols`.
-/

@[expose] public section

open Filter Function Representation AddAction

noncomputable section

namespace CoreLean.WilsonLoop

/-! ### The conjugates of the Bloch waves -/

/-- **The conjugate of a Bloch wave of `ψ_q` is the Bloch wave of `ψ_{-q}` with the conjugate
values on the cell.** -/
theorem _root_.RealForm.pi_conjₛₗ_blochWave_planeWave {K : ℕ} [NeZero K] {Dz Yz Z₀ Z' : Type*}
    [AddAction (Site K) Yz] [AddCommGroup Z₀] [Module ℝ Z₀] [AddCommGroup Z'] [Module ℂ Z']
    (eZ : RealForm Z₀ Z') (cz : FundamentalChart (Site K) Dz Yz) (q : Site K) (u : Dz → Z') :
    (RealForm.pi fun _ : Yz ↦ eZ).conjₛₗ (blochWave cz (planeWave q) u) =
      blochWave cz (planeWave (-q)) ((RealForm.pi fun _ : Dz ↦ eZ).conjₛₗ u) := by
  funext y
  obtain ⟨⟨h, d⟩, rfl⟩ := cz.equiv.surjective y
  rw [RealForm.pi_conjₛₗ_apply, blochWave_apply_equiv, blochWave_apply_equiv,
    LinearMap.map_smulₛₗ, RealForm.pi_conjₛₗ_apply, planeWave_neg, AddChar.neg_apply,
    AddChar.map_neg_eq_conj]

variable {D D' E₀ E₀' Z₀ V₀ W₀ Z' : Type*} [Fintype D] [Fintype D']
  [NormedAddCommGroup E₀] [InnerProductSpace ℝ E₀] [FiniteDimensional ℝ E₀]
  [NormedAddCommGroup E₀'] [InnerProductSpace ℝ E₀'] [FiniteDimensional ℝ E₀']
  [NormedAddCommGroup Z₀] [NormedSpace ℝ Z₀]
  [AddCommGroup V₀] [Module ℂ V₀] [AddCommGroup W₀] [Module ℂ W₀] [AddCommGroup Z'] [Module ℂ Z']
  [TopologicalSpace ((D → V₀) →ₗ[ℂ] (D' → W₀))] [IsModuleTopology ℂ ((D → V₀) →ₗ[ℂ] (D' → W₀))]
  [TopologicalSpace ((D' → W₀) →ₗ[ℂ] (D → V₀))] [IsModuleTopology ℂ ((D' → W₀) →ₗ[ℂ] (D → V₀))]
  {d : ℕ} {α : Type*} {l : Filter α} {K : α → ℕ} [∀ a, NeZero (K a)] {Y Y' Yz : α → Type*}
  [∀ a, Fintype (Y a)] [∀ a, Fintype (Y' a)] [∀ a, Fintype (Yz a)]
  [∀ a, AddAction (Fin d → ZMod (K a)) (Y a)] [∀ a, AddAction (Fin d → ZMod (K a)) (Y' a)]
  {c : ∀ a, FundamentalChart (Fin d → ZMod (K a)) D (Y a)}
  {c' : ∀ a, FundamentalChart (Fin d → ZMod (K a)) D' (Y' a)}
  {e₀ : RealForm E₀ V₀} {e₀' : RealForm E₀' W₀} {eZ : RealForm Z₀ Z'}
  {A : ∀ a, (Fin d → ZMod (K a)) → (Yz a → Z₀) →
    (PiLp 2 fun _ : Y a ↦ E₀) →L[ℝ] (PiLp 2 fun _ : Y' a ↦ E₀')}
  {R R₁ : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))}
  {L L₁ : ∀ a, (Fin d → ZMod (K a)) → (Fin d → ZMod (K a)) → Prop}

/-- **The symbol of the fibres of the vertex of the transposes** (implicit in Supplement
`S-sec:symbols`, "Symbols", and `S-eq:vertex-symbols`): let `w̄_a(q)` be the conjugate of the
complex field `w_a(q)`.  If the vertex `Ã₁[w̄]` of `A` shifts the quasi-momenta by `-j ψ_q` (so
that its adjoint shifts them by `j ψ_q`) and its fibres have the symbol `g(p', p)` on `(R₁, L₁)`,
then the fibres of the vertex of `z ↦ A(z)ᵀ` at `w`, `Ã₁[w̄]^*`
(`complexDerivMap_adjoint`), have the symbol `g(p' + j p, p)^*`
(`blochFibre_adjoint_of_isTwistedIntertwiningMap`) on every reading which, shifted by `j`, lies in
`(R₁, L₁)`. -/
theorem IsTorusSymbolOn.blochFibre_complexDerivMap_adjoint (j : ℤ)
    {w w' : ∀ a, (Fin d → ZMod (K a)) → Yz a → Z'}
    (hw : ∀ a q, (RealForm.pi fun _ : Yz a ↦ eZ).conjₛₗ (w a q) = w' a q)
    (hT : ∀ᶠ a in l, ∀ q : Fin d → ZMod (K a),
      (translation ℂ V₀ (Fin d → ZMod (K a)) (Y a)).IsTwistedIntertwiningMap
        (translation ℂ W₀ (Fin d → ZMod (K a)) (Y' a)) (planeWave ((-j) • q))
        (complexDerivMap (RealForm.pi fun _ : Yz a ↦ eZ) (RealForm.piLp (fun _ : Y a ↦ e₀) 2)
          (RealForm.piLp (fun _ : Y' a ↦ e₀') 2) (A a q) (w' a q)))
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → (D → V₀) →ₗ[ℂ] (D' → W₀)}
    (h : IsTorusSymbolOn l K R₁ L₁ (fun a q' q ↦ blochFibre (c a) (c' a) (planeWave q')
      (complexDerivMap (RealForm.pi fun _ : Yz a ↦ eZ) (RealForm.piLp (fun _ : Y a ↦ e₀) 2)
        (RealForm.piLp (fun _ : Y' a ↦ e₀') 2) (A a q) (w' a q))) g)
    (hj : IsTorusReadingShift K j R L R₁ L₁) :
    IsTorusSymbolOn l K R L (fun a q' q ↦ blochFibre (c' a) (c a) (planeWave q')
      (complexDerivMap (RealForm.pi fun _ : Yz a ↦ eZ) (RealForm.piLp (fun _ : Y' a ↦ e₀') 2)
        (RealForm.piLp (fun _ : Y a ↦ e₀) 2) (fun z ↦ ContinuousLinearMap.adjoint (A a q z))
        (w a q)))
      fun p' p ↦ (RealForm.piLp (fun _ : D ↦ e₀) 2).adjoint (RealForm.piLp (fun _ : D' ↦ e₀') 2)
        (g (p' + j • p) p) := by
  refine ((h.shift j hj).map (RealForm.continuous_adjoint (RealForm.piLp (fun _ : D ↦ e₀) 2)
    (RealForm.piLp (fun _ : D' ↦ e₀') 2))).congr' (hT.mono fun a ha q' q _ ↦ ?_) fun _ _ ↦ rfl
  rw [complexDerivMap_adjoint, RealForm.conjAdjoint_apply, hw,
    blochFibre_adjoint_of_isTwistedIntertwiningMap e₀ e₀' (-j) q q' (ha q), neg_smul,
    sub_neg_eq_add]

/-- **The symbol of the fibres of the vertex of second order of the transposes** (implicit in
Supplement `S-sec:symbols`, "Symbols", and `S-eq:vertex-symbols`): let `w̄_a(q)`, `w̄'_a(q)` be the
conjugates of the complex fields `w_a(q)`, `w'_a(q)`, and `A_a(q)` of class `C²` at `0`.  If the
vertex `Ã₂[w̄', w̄]` of `A` shifts the quasi-momenta by `-j ψ_q` and its fibres have the symbol
`g(p', p)` on `(R₁, L₁)`, then the fibres of the vertex of second order of `z ↦ A(z)ᵀ` at `w`,
`w'`, `Ã₂[w̄, w̄']^* = Ã₂[w̄', w̄]^*` (`complexDeriv₂Map_adjoint`, `complexDeriv₂Map_comm`),
have the symbol `g(p' + j p, p)^*` on every reading which, shifted by `j`, lies in `(R₁, L₁)`. -/
theorem IsTorusSymbolOn.blochFibre_complexDeriv₂Map_adjoint (j : ℤ)
    {w w' v v' : ∀ a, (Fin d → ZMod (K a)) → Yz a → Z'}
    (hw : ∀ a q, (RealForm.pi fun _ : Yz a ↦ eZ).conjₛₗ (w a q) = v a q)
    (hw' : ∀ a q, (RealForm.pi fun _ : Yz a ↦ eZ).conjₛₗ (w' a q) = v' a q)
    (hA₂ : ∀ᶠ a in l, ∀ q, ContDiffAt ℝ 2 (A a q) 0)
    (hT : ∀ᶠ a in l, ∀ q : Fin d → ZMod (K a),
      (translation ℂ V₀ (Fin d → ZMod (K a)) (Y a)).IsTwistedIntertwiningMap
        (translation ℂ W₀ (Fin d → ZMod (K a)) (Y' a)) (planeWave ((-j) • q))
        (complexDeriv₂Map (RealForm.pi fun _ : Yz a ↦ eZ) (RealForm.piLp (fun _ : Y a ↦ e₀) 2)
          (RealForm.piLp (fun _ : Y' a ↦ e₀') 2) (A a q) (v' a q) (v a q)))
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → (D → V₀) →ₗ[ℂ] (D' → W₀)}
    (h : IsTorusSymbolOn l K R₁ L₁ (fun a q' q ↦ blochFibre (c a) (c' a) (planeWave q')
      (complexDeriv₂Map (RealForm.pi fun _ : Yz a ↦ eZ) (RealForm.piLp (fun _ : Y a ↦ e₀) 2)
        (RealForm.piLp (fun _ : Y' a ↦ e₀') 2) (A a q) (v' a q) (v a q))) g)
    (hj : IsTorusReadingShift K j R L R₁ L₁) :
    IsTorusSymbolOn l K R L (fun a q' q ↦ blochFibre (c' a) (c a) (planeWave q')
      (complexDeriv₂Map (RealForm.pi fun _ : Yz a ↦ eZ) (RealForm.piLp (fun _ : Y' a ↦ e₀') 2)
        (RealForm.piLp (fun _ : Y a ↦ e₀) 2) (fun z ↦ ContinuousLinearMap.adjoint (A a q z))
        (w a q) (w' a q)))
      fun p' p ↦ (RealForm.piLp (fun _ : D ↦ e₀) 2).adjoint (RealForm.piLp (fun _ : D' ↦ e₀') 2)
        (g (p' + j • p) p) := by
  refine ((h.shift j hj).map (RealForm.continuous_adjoint (RealForm.piLp (fun _ : D ↦ e₀) 2)
    (RealForm.piLp (fun _ : D' ↦ e₀') 2))).congr'
    ((hT.and hA₂).mono fun a ha q' q _ ↦ ?_) fun _ _ ↦ rfl
  rw [complexDeriv₂Map_adjoint, RealForm.conjAdjoint₂_apply, hw, hw',
    complexDeriv₂Map_comm (RealForm.pi fun _ : Yz a ↦ eZ) (RealForm.piLp (fun _ : Y a ↦ e₀) 2)
      (RealForm.piLp (fun _ : Y' a ↦ e₀') 2) (ha.2 q) (v a q) (v' a q),
    blochFibre_adjoint_of_isTwistedIntertwiningMap e₀ e₀' (-j) q q' (ha.1 q), neg_smul,
    sub_neg_eq_add]

end CoreLean.WilsonLoop
