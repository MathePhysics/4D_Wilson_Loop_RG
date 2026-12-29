module

public import CoreLean.WilsonLoop.Core.FibreSymbolAdjoint
public import CoreLean.WilsonLoop.Core.TorusSymbolInverse
public import CoreLean.WilsonLoop.Core.VertexCalculus
public import CoreLean.WilsonLoop.ForMathlib.RepresentationTheory.ComplexificationBlockFormInverse

/-!
# The fibre symbols of the covariance of an average and of its inverse

Supplement `S-sec:symbols`, "Symbols": "inverses, projections, and Schur complements are taken
fibrewise".  Let `Δ_m` and `Q_m` be complex operators between the fields of a family of tori, with
values in complexifications of real inner product spaces, commuting with the translations and with
the fibre symbols `Δ(p)`, `Q(p)`.  Where `Δ_m` is invertible, the covariance of the average
`Q_m Δ_m⁻¹ Q_m^*` (`RealForm.averageCovariance`) has the symbol `Q(p) Δ(p)⁻¹ Q(p)^*`
(`HasFibreSymbol.realFormAverageCovariance`; `HasFibreSymbol.realFormAverageInverseSq` for
`Q_m Δ_m⁻² Q_m^*`), and where it is itself invertible its inverse
`(Q_m Δ_m⁻¹ Q_m^*)⁻¹` (`RealForm.blockFormInverse`) has the symbol `(Q(p) Δ(p)⁻¹ Q(p)^*)⁻¹`
(`HasFibreSymbol.realFormBlockFormInverse`).  The covariance of a family `Δ_m(q)` which depends on a
label `q`, with a symbol in the sense of `IsTorusSymbolAlong`, has the symbol
`Q(p') Δ(p', p)⁻¹ Q(p')^*` (`IsTorusSymbolAlong.blochFibre_realFormAverageCovariance`).

The covariance needs `Δ_m` invertible: at a non-invertible `Δ_m` the inverse `Ring.inverse` is
`0`, while the fibre `Δ(p)` may be invertible at some momenta.

## References

* Supplement (`BALABAN_SUPPLEMENT.tex`) `S-sec:symbols` ("Symbols"), `S-eq:two-brackets`.
* Core (`BALABAN_CORE.tex`) `eq:unit-form`.
-/

@[expose] public section

open Filter Representation AddAction

noncomputable section

namespace CoreLean.WilsonLoop

variable {E₀ E₁ V₀ V₁ : Type*} [NormedAddCommGroup E₀] [InnerProductSpace ℝ E₀]
  [FiniteDimensional ℝ E₀] [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁]
  [FiniteDimensional ℝ E₁] [AddCommGroup V₀] [Module ℂ V₀] [AddCommGroup V₁] [Module ℂ V₁]
  (e₀ : RealForm E₀ V₀) (e₁ : RealForm E₁ V₁) {DX DZ : Type*} [Fintype DX] [Fintype DZ]

/-- The real form `PiLp 2 (X → E₀)` of the `V₀`-valued fields on `X`. -/
local notation "ℓ²[" X ", " e "]" => RealForm.piLp (fun _ : X ↦ e) 2

section HasFibreSymbol

variable {ι : Type*} {l : Filter ι} {d : ℕ} {K : ι → ℕ} [∀ m, NeZero (K m)]
  {X Z : ι → Type*} [∀ m, Fintype (X m)] [∀ m, Fintype (Z m)]
  [∀ m, AddAction (Fin d → ZMod (K m)) (X m)] [∀ m, AddAction (Fin d → ZMod (K m)) (Z m)]
  {cX : ∀ m, FundamentalChart (Fin d → ZMod (K m)) DX (X m)}
  {cZ : ∀ m, FundamentalChart (Fin d → ZMod (K m)) DZ (Z m)}
  {Δ : ∀ m, Module.End ℂ (X m → V₀)} {sΔ : EuclideanSpace ℝ (Fin d) → Module.End ℂ (DX → V₀)}
  {Q : ∀ m, (X m → V₀) →ₗ[ℂ] (Z m → V₁)}
  {sQ : EuclideanSpace ℝ (Fin d) → (DX → V₀) →ₗ[ℂ] (DZ → V₁)}

/-- **The symbol of the covariance of the average `Q Δ⁻¹ Q^*` is that of the symbols** (Supplement
`S-sec:symbols`, "Symbols"): if `Δ_m` and `Q_m` commute with the translations and have the symbols
`Δ(p)`, `Q(p)`, and `Δ_m` is eventually invertible, then `Q_m Δ_m⁻¹ Q_m^*` has the symbol
`Q(p) Δ(p)⁻¹ Q(p)^*` (`HasFibreSymbol.realFormAdjoint`, `HasFibreSymbol.ringInverse`). -/
theorem HasFibreSymbol.realFormAverageCovariance (hΔ : HasFibreSymbol l cX cX Δ sΔ)
    (hQ : HasFibreSymbol l cX cZ Q sQ)
    (hΔi : ∀ᶠ m in l, (translation ℂ V₀ (Fin d → ZMod (K m)) (X m)).IsIntertwiningMap
      (translation ℂ V₀ (Fin d → ZMod (K m)) (X m)) (Δ m))
    (hQi : ∀ᶠ m in l, (translation ℂ V₀ (Fin d → ZMod (K m)) (X m)).IsIntertwiningMap
      (translation ℂ V₁ (Fin d → ZMod (K m)) (Z m)) (Q m))
    (hΔu : ∀ᶠ m in l, IsUnit (Δ m)) :
    HasFibreSymbol l cZ cZ
      (fun m ↦ (ℓ²[X m, e₀]).averageCovariance (ℓ²[Z m, e₁]) (Δ m) (Q m))
      fun p ↦ (ℓ²[DX, e₀]).averageCovariance (ℓ²[DZ, e₁]) (sΔ p) (sQ p) := by
  have hQai := hQi.mono fun _ h ↦ h.realFormAdjoint_translation e₀ e₁
  exact ((hQ.realFormAdjoint e₀ e₁ hQi).comp (hΔ.ringInverse hΔi hΔu) hQai).comp hQ
    ((hΔi.and hQai).mono fun _ h ↦ h.1.ringInverse.comp h.2)

/-- **The symbol of the average of the squared inverse `Q Δ⁻² Q^*` is that of the symbols**
(Supplement `S-sec:symbols`, "Symbols"; the operator `Q'G'²Q'^*` of Core `def:operators`(iii),
`RealForm.averageInverseSq`): `HasFibreSymbol.realFormAverageCovariance` for `Δ²`. -/
theorem HasFibreSymbol.realFormAverageInverseSq (hΔ : HasFibreSymbol l cX cX Δ sΔ)
    (hQ : HasFibreSymbol l cX cZ Q sQ)
    (hΔi : ∀ᶠ m in l, (translation ℂ V₀ (Fin d → ZMod (K m)) (X m)).IsIntertwiningMap
      (translation ℂ V₀ (Fin d → ZMod (K m)) (X m)) (Δ m))
    (hQi : ∀ᶠ m in l, (translation ℂ V₀ (Fin d → ZMod (K m)) (X m)).IsIntertwiningMap
      (translation ℂ V₁ (Fin d → ZMod (K m)) (Z m)) (Q m))
    (hΔu : ∀ᶠ m in l, IsUnit (Δ m)) :
    HasFibreSymbol l cZ cZ
      (fun m ↦ (ℓ²[X m, e₀]).averageInverseSq (ℓ²[Z m, e₁]) (Δ m) (Q m))
      fun p ↦ (ℓ²[DX, e₀]).averageInverseSq (ℓ²[DZ, e₁]) (sΔ p) (sQ p) := by
  simp only [RealForm.averageInverseSq_eq_averageCovariance]
  exact (hΔ.comp hΔ hΔi).realFormAverageCovariance e₀ e₁ hQ (hΔi.mono fun _ h ↦ h.comp h) hQi
    (hΔu.mono fun _ h ↦ h.mul h)

/-- **The symbol of `(Q Δ⁻¹ Q^*)⁻¹` is that of the symbols** (Supplement `S-sec:symbols`,
"Symbols": "inverses ... are taken fibrewise"; the inverse `(Q G_1 Q^*)⁻¹` in the first term
`(Q G_1 Q^*)⁻¹ - 𝖺` of Core `eq:unit-form`, `G_1 = Δ_𝖺⁻¹` at `U = 1` (`J = 0`)): if `Δ_m` and `Q_m`
commute with the translations and have the symbols `Δ(p)`, `Q(p)`, and `Q_m Δ_m⁻¹ Q_m^*` is
eventually invertible on the tori, then `(Q_m Δ_m⁻¹ Q_m^*)⁻¹` has the symbol
`(Q(p) Δ(p)⁻¹ Q(p)^*)⁻¹` (`HasFibreSymbol.realFormAverageCovariance`,
`HasFibreSymbol.ringInverse`).  Where `Q_m Δ_m⁻¹ Q_m^*` is invertible so is `Δ_m`, unless the
fields on `Z_m` are trivial (`RealForm.isUnit_of_isUnit_averageCovariance`). -/
theorem HasFibreSymbol.realFormBlockFormInverse (hΔ : HasFibreSymbol l cX cX Δ sΔ)
    (hQ : HasFibreSymbol l cX cZ Q sQ)
    (hΔi : ∀ᶠ m in l, (translation ℂ V₀ (Fin d → ZMod (K m)) (X m)).IsIntertwiningMap
      (translation ℂ V₀ (Fin d → ZMod (K m)) (X m)) (Δ m))
    (hQi : ∀ᶠ m in l, (translation ℂ V₀ (Fin d → ZMod (K m)) (X m)).IsIntertwiningMap
      (translation ℂ V₁ (Fin d → ZMod (K m)) (Z m)) (Q m))
    (hM : ∀ᶠ m in l, IsUnit ((ℓ²[X m, e₀]).averageCovariance (ℓ²[Z m, e₁]) (Δ m) (Q m))) :
    HasFibreSymbol l cZ cZ (fun m ↦ (ℓ²[X m, e₀]).blockFormInverse (ℓ²[Z m, e₁]) (Δ m) (Q m))
      fun p ↦ (ℓ²[DX, e₀]).blockFormInverse (ℓ²[DZ, e₁]) (sΔ p) (sQ p) := by
  rcases subsingleton_or_nontrivial (DZ → V₁) with _ | _
  · exact .of_forall fun _ _ ↦ LinearMap.ext fun _ ↦ Subsingleton.elim _ _
  · have hΔu : ∀ᶠ m in l, IsUnit (Δ m) := hM.mono fun m h ↦
      have : Nontrivial (Z m → V₁) := by
        obtain ⟨f, g, hfg⟩ := exists_pair_ne (DZ → V₁)
        refine ⟨fun z ↦ f ((cZ m).equiv.symm z).2, fun z ↦ g ((cZ m).equiv.symm z).2, fun h' ↦
          hfg (funext fun D ↦ ?_)⟩
        simpa using congrFun h' ((cZ m).equiv (0, D))
      RealForm.isUnit_of_isUnit_averageCovariance h
    exact (hΔ.realFormAverageCovariance e₀ e₁ hQ hΔi hQi hΔu).ringInverse
      ((hΔi.and hQi).mono fun _ h ↦ h.1.realFormAverageCovariance_translation e₀ e₁ h.2) hM

end HasFibreSymbol

section IsTorusSymbolAlong

open scoped LinearMap.ModuleTopology

variable {α : Type*} {l : Filter α} {K : α → ℕ} [∀ a, NeZero (K a)]
  {X Z : α → Type*} [∀ a, Fintype (X a)] [∀ a, Fintype (Z a)]
  [∀ a, AddAction (Site (K a)) (X a)] [∀ a, AddAction (Site (K a)) (Z a)]
  {cX : ∀ a, FundamentalChart (Site (K a)) DX (X a)}
  {cZ : ∀ a, FundamentalChart (Site (K a)) DZ (Z a)} {S : Finset ℤ}
  {Δ : ∀ a, Site (K a) → Module.End ℂ (X a → V₀)}
  {M : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) → Module.End ℂ (DX → V₀)}
  {Q : ∀ a, (X a → V₀) →ₗ[ℂ] (Z a → V₁)}
  {s : EuclideanSpace ℝ (Fin 4) → (DX → V₀) →ₗ[ℂ] (DZ → V₁)}

/-- **The symbol of the covariance of the average of a labelled family** (Supplement
`S-sec:symbols`, "Symbols"): let the operators `Δ_a(q)` commute with the translations and be
eventually invertible, with a symbol `M(p', p)` of their fibres at the plane waves, invertible at
its regular points, and let `Q_a` commute with the translations with the continuous periodic fibre
symbol `s(p)`.  Then the fibres of `Q_a Δ_a(q)⁻¹ Q_a^*` have the symbol `s(p') M(p', p)⁻¹ s(p')^*`
(`IsTorusSymbolAlong.blochFibre_ringInverse`,
`IsTorusSymbolAlong.blochFibre_comp_of_isIntertwiningMap`). -/
theorem IsTorusSymbolAlong.blochFibre_realFormAverageCovariance
    (hΔ : IsTorusSymbolAlong l K S
      (fun a q' q ↦ blochFibre (cX a) (cX a) (planeWave q') (Δ a q)) M)
    (hΔi : ∀ a q, (translation ℂ V₀ (Site (K a)) (X a)).IsIntertwiningMap
      (translation ℂ V₀ (Site (K a)) (X a)) (Δ a q))
    (hΔu : ∀ᶠ a in l, ∀ q, IsUnit (Δ a q))
    (hM : ∀ x ∈ torusSymbolRegularSet S, IsUnit (M x.1 x.2))
    (hQ : HasFibreSymbol l cX cZ Q s)
    (hQi : ∀ᶠ a in l, (translation ℂ V₀ (Site (K a)) (X a)).IsIntertwiningMap
      (translation ℂ V₁ (Site (K a)) (Z a)) (Q a))
    (hsc : Continuous s) (hsp : MomentumPeriodic s) :
    IsTorusSymbolAlong l K ({0} ∪ S)
      (fun a q' q ↦ blochFibre (cZ a) (cZ a) (planeWave q')
        ((ℓ²[X a, e₀]).averageCovariance (ℓ²[Z a, e₁]) (Δ a q) (Q a)))
      fun p' p ↦ (ℓ²[DX, e₀]).averageCovariance (ℓ²[DZ, e₁]) (M p' p) (s p') := by
  have := e₀.finiteDimensional_complex
  have := e₁.finiteDimensional_complex
  have hQt := hQ.isTorusSymbolAlong hsp hsc.continuousOn
  have hQa := (hQ.realFormAdjoint e₀ e₁ hQi).isTorusSymbolAlong
    (fun ℓ hℓ p ↦ by simp only [hsp ℓ hℓ p])
    ((RealForm.continuous_adjoint _ _).comp hsc).continuousOn
  have hQai := hQi.mono fun a h ↦ h.realFormAdjoint_translation e₀ e₁
  exact ((hQa.blochFibre_comp_of_isIntertwiningMap (hQai.mono fun _ h _ ↦ h)
    (hΔ.blochFibre_ringInverse hΔi hΔu hM)).blochFibre_comp_of_isIntertwiningMap
      (hQai.mono fun a h q ↦ (hΔi a q).ringInverse.comp h) hQt).mono fun _ ↦ by simp

end IsTorusSymbolAlong

end CoreLean.WilsonLoop
