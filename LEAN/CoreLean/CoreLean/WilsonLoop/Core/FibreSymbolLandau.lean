module

public import CoreLean.WilsonLoop.Core.FibreSymbolAdjoint
public import CoreLean.WilsonLoop.Core.FibreSymbolBlockFormInverse
public import CoreLean.WilsonLoop.Core.FibreSymbolCoercive
public import CoreLean.WilsonLoop.Core.LandauOperatorIntertwining

/-!
# The fibre symbols of the Landau operators

Supplement `S-sec:symbols`, "Symbols": "inverses, projections, and Schur complements are taken
fibrewise".  For families of complex operators `h_m`, `D_m`, `Q_m`, `P_m` between the fields of a
family of tori, with values in the complexification `V₀` of a real inner product space `E₀`,
commuting with the translations and with fibre symbols `h(p)`, `D(p)`, `Q(p)`, `P(p)`, the
operators of `Core/LandauOperatorRealForm.lean` built from them (for the extended inner products of
the fields, `RealForm.adjoint`) have the symbols built from the symbols, for the extended inner
products of the cells:

* the adjoint `T_m^*` has the symbol `T(p)^*` (`HasFibreSymbol.realFormAdjoint`), and commutes
  with the translations (`Representation.IsIntertwiningMap.realFormAdjoint_translation`);
* `Δ'_𝖺 = D^*D + a P^*P` has the symbol `D(p)^*D(p) + a P(p)^*P(p)`
  (`HasFibreSymbol.realFormConstraintLaplacian`);
* `Δ_𝖺 = h + D R D^* + b Q^*Q` has the symbol `Δ_𝖺(p)` of the symbols, where `Δ'_𝖺` and
  `P G'² P^*` are invertible on the tori (`HasFibreSymbol.realFormLandauOperator`).

The operators `Δ'_𝖺`, `R` and `Δ_𝖺` of maps commuting with the translations commute with them
(`Core/LandauOperatorIntertwining.lean`).  The symbol of `(Q Δ⁻¹ Q^*)⁻¹` is
in `Core/FibreSymbolBlockFormInverse.lean`.

If the operators are the complex extensions of real operators which satisfy the identities of a
setting of the Landau operators (`IsLinearGaugeIdentities`) on the tori, their continuous periodic
symbols satisfy them at every momentum (`HasFibreSymbol.isLinearGaugeIdentities`).

## Main statements

* `HasFibreSymbol.realFormConstraintLaplacian`, `HasFibreSymbol.realFormLandauProjection`,
  `HasFibreSymbol.realFormLandauOperator`.
* `HasFibreSymbol.isLinearGaugeIdentities`: the identities of a setting pass to the symbols.

## References

* Supplement (`BALABAN_SUPPLEMENT.tex`) `S-sec:symbols` ("Symbols"), `S-eq:linear-setting`.
* Core `def:operators`.
-/

@[expose] public section

open Filter Representation AddAction

noncomputable section

namespace CoreLean.WilsonLoop

variable {ι : Type*} {l : Filter ι} {d : ℕ} {K : ι → ℕ} [∀ m, NeZero (K m)]
  {E₀ V₀ : Type*} [NormedAddCommGroup E₀] [InnerProductSpace ℝ E₀] [FiniteDimensional ℝ E₀]
  [AddCommGroup V₀] [Module ℂ V₀] (e₀ : RealForm E₀ V₀)
  {DX DY DYb DZ : Type*} [Fintype DX] [Fintype DY] [Fintype DYb] [Fintype DZ]
  {X Y Yb Z : ι → Type*} [∀ m, Fintype (X m)] [∀ m, Fintype (Y m)] [∀ m, Fintype (Yb m)]
  [∀ m, Fintype (Z m)]
  [∀ m, AddAction (Fin d → ZMod (K m)) (X m)] [∀ m, AddAction (Fin d → ZMod (K m)) (Y m)]
  [∀ m, AddAction (Fin d → ZMod (K m)) (Yb m)] [∀ m, AddAction (Fin d → ZMod (K m)) (Z m)]
  {cX : ∀ m, FundamentalChart (Fin d → ZMod (K m)) DX (X m)}
  {cY : ∀ m, FundamentalChart (Fin d → ZMod (K m)) DY (Y m)}
  {cYb : ∀ m, FundamentalChart (Fin d → ZMod (K m)) DYb (Yb m)}
  {cZ : ∀ m, FundamentalChart (Fin d → ZMod (K m)) DZ (Z m)}

/-- The real form `PiLp 2 (X → E₀)` of the `V₀`-valued fields on `X`. -/
local notation "ℓ²[" X "]" => RealForm.piLp (fun _ : X ↦ e₀) 2

variable {D : ∀ m, (Y m → V₀) →ₗ[ℂ] (X m → V₀)} {P : ∀ m, (Y m → V₀) →ₗ[ℂ] (Yb m → V₀)}
  {sD : EuclideanSpace ℝ (Fin d) → (DY → V₀) →ₗ[ℂ] (DX → V₀)}
  {sP : EuclideanSpace ℝ (Fin d) → (DY → V₀) →ₗ[ℂ] (DYb → V₀)}

/-- **The symbol of `Δ'_𝖺 = D^*D + a P^*P` is `D(p)^*D(p) + a P(p)^*P(p)`** (Supplement
`S-sec:symbols`, "Symbols"; `HasFibreSymbol.realFormAdjoint`, `HasFibreSymbol.comp`). -/
theorem HasFibreSymbol.realFormConstraintLaplacian (hD : HasFibreSymbol l cY cX D sD)
    (hP : HasFibreSymbol l cY cYb P sP)
    (hDi : ∀ᶠ m in l, (translation ℂ V₀ (Fin d → ZMod (K m)) (Y m)).IsIntertwiningMap
      (translation ℂ V₀ (Fin d → ZMod (K m)) (X m)) (D m))
    (hPi : ∀ᶠ m in l, (translation ℂ V₀ (Fin d → ZMod (K m)) (Y m)).IsIntertwiningMap
      (translation ℂ V₀ (Fin d → ZMod (K m)) (Yb m)) (P m))
    (a : ℝ) :
    HasFibreSymbol l cY cY
      (fun m ↦ (ℓ²[Y m]).constraintLaplacian (ℓ²[X m]) (ℓ²[Yb m]) (D m) (P m) a)
      fun p ↦ (ℓ²[DY]).constraintLaplacian (ℓ²[DX]) (ℓ²[DYb]) (sD p) (sP p) a :=
  (hD.comp (hD.realFormAdjoint e₀ e₀ hDi) hDi).add
    ((hP.comp (hP.realFormAdjoint e₀ e₀ hPi) hPi).smul _)

/-- **The symbol of `R = 1 - G' P^* (P G'² P^*)⁻¹ P G'` is `R` of the symbols** (Supplement
`S-sec:symbols`, "Symbols": "inverses, projections ... are taken fibrewise"), if `Δ'_𝖺` and
`P G'² P^*` are eventually invertible on the tori. -/
theorem HasFibreSymbol.realFormLandauProjection (hD : HasFibreSymbol l cY cX D sD)
    (hP : HasFibreSymbol l cY cYb P sP)
    (hDi : ∀ᶠ m in l, (translation ℂ V₀ (Fin d → ZMod (K m)) (Y m)).IsIntertwiningMap
      (translation ℂ V₀ (Fin d → ZMod (K m)) (X m)) (D m))
    (hPi : ∀ᶠ m in l, (translation ℂ V₀ (Fin d → ZMod (K m)) (Y m)).IsIntertwiningMap
      (translation ℂ V₀ (Fin d → ZMod (K m)) (Yb m)) (P m))
    {a : ℝ}
    (hΔ : ∀ᶠ m in l, IsUnit ((ℓ²[Y m]).constraintLaplacian (ℓ²[X m]) (ℓ²[Yb m]) (D m) (P m) a))
    (hM : ∀ᶠ m in l, IsUnit ((ℓ²[Y m]).averageInverseSq (ℓ²[Yb m])
      ((ℓ²[Y m]).constraintLaplacian (ℓ²[X m]) (ℓ²[Yb m]) (D m) (P m) a) (P m))) :
    HasFibreSymbol l cY cY
      (fun m ↦ (ℓ²[Y m]).landauProjection (ℓ²[X m]) (ℓ²[Yb m]) (D m) (P m) a)
      fun p ↦ (ℓ²[DY]).landauProjection (ℓ²[DX]) (ℓ²[DYb]) (sD p) (sP p) a := by
  -- `P^*`, `Δ'_𝖺` and `G' = Δ'_𝖺⁻¹`
  have hPai := hPi.mono fun _ h ↦ h.realFormAdjoint_translation e₀ e₀
  have hPa := hP.realFormAdjoint e₀ e₀ hPi
  have hΔi := (hDi.and hPi).mono fun _ h ↦ h.1.realFormConstraintLaplacian_translation e₀ h.2 a
  have hΔs := hD.realFormConstraintLaplacian e₀ hP hDi hPi a
  have hG := hΔs.ringInverse hΔi hΔ
  have hGi := hΔi.mono fun _ h ↦ h.ringInverse
  -- `M = P G' G' P^*` and its inverse
  have hMi := (hΔi.and hPi).mono fun _ h ↦
    h.1.realFormAverageInverseSq_translation e₀ e₀ h.2
  have hMinv := (hΔs.realFormAverageInverseSq e₀ e₀ hP hΔi hPi hΔ).ringInverse hMi hM
  -- `R = 1 - G' P^* M⁻¹ P G'`
  have hPGi := hGi.and hPi |>.mono fun _ h ↦ h.2.comp h.1
  have hMPGi := (hMi.and hPGi).mono fun _ h ↦ h.1.ringInverse.comp h.2
  exact (HasFibreSymbol.id l cY).sub ((((hG.comp hP hGi).comp hMinv hPGi).comp hPa
    hMPGi).comp hG ((hPai.and hMPGi).mono fun _ h ↦ h.1.comp h.2))

variable {h : ∀ m, Module.End ℂ (X m → V₀)} {Q : ∀ m, (X m → V₀) →ₗ[ℂ] (Z m → V₀)}
  {sh : EuclideanSpace ℝ (Fin d) → Module.End ℂ (DX → V₀)}
  {sQ : EuclideanSpace ℝ (Fin d) → (DX → V₀) →ₗ[ℂ] (DZ → V₀)}

/-- **The symbol of `Δ_𝖺 = h + D R D^* + b Q^*Q` is `Δ_𝖺` of the symbols** (Supplement
`S-sec:symbols`, "Symbols": "inverses, projections ... are taken fibrewise"; Core
`def:operators`): if `D_m`, `Q_m`, `P_m` commute with the translations (so do their adjoints),
`h_m`, `D_m`, `Q_m`, `P_m` have the symbols `h(p)`, `D(p)`, `Q(p)`, `P(p)`, and `Δ'_𝖺` and
`P G'² P^*` are eventually invertible on the tori, then `Δ_𝖺` has the symbol
`h(p) + D(p) R(p) D(p)^* + b Q(p)^*Q(p)`, `R(p)` built from `D(p)`, `P(p)` with the inverses of
their symbols (`HasFibreSymbol.ringInverse`). -/
theorem HasFibreSymbol.realFormLandauOperator (hh : HasFibreSymbol l cX cX h sh)
    (hD : HasFibreSymbol l cY cX D sD) (hQ : HasFibreSymbol l cX cZ Q sQ)
    (hP : HasFibreSymbol l cY cYb P sP)
    (hDi : ∀ᶠ m in l, (translation ℂ V₀ (Fin d → ZMod (K m)) (Y m)).IsIntertwiningMap
      (translation ℂ V₀ (Fin d → ZMod (K m)) (X m)) (D m))
    (hQi : ∀ᶠ m in l, (translation ℂ V₀ (Fin d → ZMod (K m)) (X m)).IsIntertwiningMap
      (translation ℂ V₀ (Fin d → ZMod (K m)) (Z m)) (Q m))
    (hPi : ∀ᶠ m in l, (translation ℂ V₀ (Fin d → ZMod (K m)) (Y m)).IsIntertwiningMap
      (translation ℂ V₀ (Fin d → ZMod (K m)) (Yb m)) (P m))
    {a : ℝ}
    (hΔ : ∀ᶠ m in l, IsUnit ((ℓ²[Y m]).constraintLaplacian (ℓ²[X m]) (ℓ²[Yb m]) (D m) (P m) a))
    (hM : ∀ᶠ m in l, IsUnit ((ℓ²[Y m]).averageInverseSq (ℓ²[Yb m])
      ((ℓ²[Y m]).constraintLaplacian (ℓ²[X m]) (ℓ²[Yb m]) (D m) (P m) a) (P m)))
    (b : ℝ) :
    HasFibreSymbol l cX cX
      (fun m ↦ (ℓ²[X m]).landauOperator (ℓ²[Y m]) (ℓ²[Yb m]) (ℓ²[Z m]) (h m) (D m) (Q m) (P m)
        a b)
      fun p ↦ (ℓ²[DX]).landauOperator (ℓ²[DY]) (ℓ²[DYb]) (ℓ²[DZ]) (sh p) (sD p) (sQ p) (sP p)
        a b := by
  have hDai := hDi.mono fun _ h ↦ h.realFormAdjoint_translation e₀ e₀
  have hDa := hD.realFormAdjoint e₀ e₀ hDi
  have hQa := hQ.realFormAdjoint e₀ e₀ hQi
  have hR := hD.realFormLandauProjection e₀ hP hDi hPi hΔ hM
  have hRi := (hDi.and hPi).mono fun _ h ↦ h.1.realFormLandauProjection_translation e₀ h.2 a
  exact (hh.add ((hDa.comp hR hDai).comp hD ((hRi.and hDai).mono fun _ h ↦ h.1.comp h.2))).add
    ((hQ.comp hQa hQi).smul _)

/-! ### The identities of a setting pass to the symbols -/

section Identities

open scoped LinearMap.ModuleTopology

variable {hR : ∀ m, Module.End ℝ (PiLp 2 fun _ : X m ↦ E₀)}
  {DR : ∀ m, (PiLp 2 fun _ : Y m ↦ E₀) →ₗ[ℝ] (PiLp 2 fun _ : X m ↦ E₀)}
  {QR : ∀ m, (PiLp 2 fun _ : X m ↦ E₀) →ₗ[ℝ] (PiLp 2 fun _ : Z m ↦ E₀)}
  {PR : ∀ m, (PiLp 2 fun _ : Y m ↦ E₀) →ₗ[ℝ] (PiLp 2 fun _ : Yb m ↦ E₀)}
  {DbR : ∀ m, (PiLp 2 fun _ : Yb m ↦ E₀) →ₗ[ℝ] (PiLp 2 fun _ : Z m ↦ E₀)}
  {sDb : EuclideanSpace ℝ (Fin d) → (DYb → V₀) →ₗ[ℂ] (DZ → V₀)}

/-- **The identities of a setting of the Landau operators pass to the symbols** (Supplement
`S-sec:symbols`, "Symbols"; `S-eq:linear-setting`): if real operators `h_m`, `D_m`, `Q_m`, `P_m`,
`D̄_m` of the tori eventually satisfy `h ≥ 0`, `h D = 0`, `P Pᵀ = 1`, `Q D = D̄ P`
(`IsLinearGaugeIdentities`), `h_m`, `D_m`, `P_m` commute with the translations, and the complex
extensions have continuous periodic symbols, then at every momentum the symbols, transported to
the complex inner product spaces of the cells, satisfy the same identities
(`RealForm.IsLinearGaugeIdentities`).  The symbols of composites and adjoints are the composites
and adjoints of the symbols (`HasFibreSymbol.comp`, `HasFibreSymbol.adjoint`) and a continuous
periodic symbol is unique (`HasFibreSymbol.unique`, `HasFibreSymbol.comp_eq_id`); the positivity
of `h` passes to the symbol as a closed condition
(`HasFibreSymbol.mul_re_sesqExtend_le_re_sesqExtend_apply`). -/
theorem HasFibreSymbol.isLinearGaugeIdentities [l.NeBot] (hK : Tendsto K l atTop)
    (hS : ∀ᶠ m in l, IsLinearGaugeIdentities (DR m) (hR m) (QR m) (PR m) (DbR m))
    (hhi : ∀ᶠ m in l, (translationL2 ℝ E₀ (Fin d → ZMod (K m)) (X m)).IsIntertwiningMap
      (translationL2 ℝ E₀ (Fin d → ZMod (K m)) (X m)) (hR m))
    (hDi : ∀ᶠ m in l, (translationL2 ℝ E₀ (Fin d → ZMod (K m)) (Y m)).IsIntertwiningMap
      (translationL2 ℝ E₀ (Fin d → ZMod (K m)) (X m)) (DR m))
    (hPi : ∀ᶠ m in l, (translationL2 ℝ E₀ (Fin d → ZMod (K m)) (Y m)).IsIntertwiningMap
      (translationL2 ℝ E₀ (Fin d → ZMod (K m)) (Yb m)) (PR m))
    (hh : HasFibreSymbol l cX cX (fun m ↦ (ℓ²[X m]).extend (hR m)) sh)
    (hD : HasFibreSymbol l cY cX (fun m ↦ (ℓ²[Y m]).extendHom (ℓ²[X m]) (DR m)) sD)
    (hQ : HasFibreSymbol l cX cZ (fun m ↦ (ℓ²[X m]).extendHom (ℓ²[Z m]) (QR m)) sQ)
    (hP : HasFibreSymbol l cY cYb (fun m ↦ (ℓ²[Y m]).extendHom (ℓ²[Yb m]) (PR m)) sP)
    (hDb : HasFibreSymbol l cYb cZ (fun m ↦ (ℓ²[Yb m]).extendHom (ℓ²[Z m]) (DbR m)) sDb)
    (hhc : Continuous sh) (hDc : Continuous sD) (hQc : Continuous sQ) (hPc : Continuous sP)
    (hDbc : Continuous sDb) (hhp : MomentumPeriodic sh) (hDp : MomentumPeriodic sD)
    (hQp : MomentumPeriodic sQ) (hPp : MomentumPeriodic sP) (hDbp : MomentumPeriodic sDb)
    (p : EuclideanSpace ℝ (Fin d)) :
    (ℓ²[DX]).IsLinearGaugeIdentities (ℓ²[DY]) (ℓ²[DYb]) (ℓ²[DZ]) (sD p) (sh p) (sQ p) (sP p)
      (sDb p) := by
  have := e₀.finiteDimensional_complex
  -- the complex extensions commute with the translations
  have hhic := hhi.mono fun _ h ↦ h.extendHom_translationL2 e₀ e₀
  have hDic := hDi.mono fun _ h ↦ h.extendHom_translationL2 e₀ e₀
  have hPic := hPi.mono fun _ h ↦ h.extendHom_translationL2 e₀ e₀
  have hPaic := hPi.mono fun _ h ↦ h.extendHom_adjoint_translationL2 e₀ e₀
  have hh' : HasFibreSymbol l cX cX (fun m ↦ (ℓ²[X m]).extendHom (ℓ²[X m]) (hR m)) sh := by
    simpa only [RealForm.extendHom_self] using hh
  refine RealForm.isLinearGaugeIdentities_iff.2 ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- `h(p)` is self-adjoint: `hᵀ = h` has the symbol `h(p)^*`
    have hha : HasFibreSymbol l cX cX
        (fun m ↦ (ℓ²[X m]).extendHom (ℓ²[X m]) (hR m).adjoint) sh := by
      filter_upwards [hh', hS] with m hm hSm
      rwa [hSm.isPositive_h.isSymmetric.adjoint_eq]
    exact congrFun ((hh'.adjoint e₀ e₀ hhic).unique hK hha
      ((RealForm.continuous_adjoint _ _).comp hhc) hhc
      (fun ℓ hℓ q ↦ congrArg _ (hhp ℓ hℓ q)) hhp) p
  · -- `h(p) ≥ 0`, a closed condition
    intro v
    simpa only [zero_mul] using hh.mul_re_sesqExtend_le_re_sesqExtend_apply e₀ hK hhc hhp
      (by simpa only [RealForm.extendHom_self] using hhic) (r := 0)
      (hS.mono fun m hm f ↦ by simpa only [zero_mul] using hm.isPositive_h.inner_nonneg_right f)
      p v
  · -- `h(p) D(p) = 0`
    refine (hD.comp hh' hDic).apply_mem_of_isClosed hK (hhc.linearMap_comp hDc)
      (fun ℓ hℓ q ↦ by simp only [hhp ℓ hℓ q, hDp ℓ hℓ q]) isClosed_singleton ?_ p
    filter_upwards [hS] with m hm q
    rw [← RealForm.extendHom_comp, hm.h_comp_D, map_zero, blochFibre_zero]
    rfl
  · -- `P(p) P(p)^* = 1`
    exact (hP.comp_eq_id hK (hP.adjoint e₀ e₀ hPic) hPaic
      (hS.mono fun m hm ↦ by rw [← RealForm.extendHom_comp, hm.P_comp_adjoint,
        RealForm.extendHom_self, RealForm.extend_id])
      hPc ((RealForm.continuous_adjoint _ _).comp hPc) hPp
      (fun ℓ hℓ q ↦ congrArg _ (hPp ℓ hℓ q)) p)
  · -- `Q(p) D(p) = D̄(p) P(p)`
    have hDbP : HasFibreSymbol l cY cZ
        (fun m ↦ (ℓ²[X m]).extendHom (ℓ²[Z m]) (QR m) ∘ₗ (ℓ²[Y m]).extendHom (ℓ²[X m]) (DR m))
        fun p ↦ sDb p ∘ₗ sP p := by
      filter_upwards [hP.comp hDb hPic, hS] with m hm hSm
      rwa [← RealForm.extendHom_comp, hSm.Q_comp_D, RealForm.extendHom_comp _ (ℓ²[Yb m])]
    exact congrFun ((hD.comp hQ hDic).unique hK hDbP (hQc.linearMap_comp hDc)
      (hDbc.linearMap_comp hPc) (fun ℓ hℓ q ↦ by simp only [hQp ℓ hℓ q, hDp ℓ hℓ q])
      (fun ℓ hℓ q ↦ by simp only [hDbp ℓ hℓ q, hPp ℓ hℓ q])) p

end Identities

end CoreLean.WilsonLoop
