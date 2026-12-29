module

public import CoreLean.WilsonLoop.Core.BareFeynmanGaugeFactorContDiff
public import CoreLean.WilsonLoop.Core.HessianDefectSymbols
public import CoreLean.WilsonLoop.Core.VertexSymbolsWard

/-!
# The Ward identity of the symbols of `D`, `Dᵀ` and `(Dᵀ D)⁻¹` on the bare lattice

Supplement `S-prop:bare-polarisation`, Step 3: "To first order in `β`, `U_β = (e^{iβ_μ})` is the
gauge transform of `1` by `g(x) = e^{-iβ·x}`, so that `D_{U_β} = g D_0 g⁻¹` …; `[x_μ, P]` has the
symbol `i ∂_{ℓ_μ} P` for translation-invariant `P`".  The covariant derivative is covariant
under the gauge transformations, `D_{U^g} = Ad(g) D_U Ad(g)⁻¹`, with `Ad(g)` acting at the sites
and at the base points of the bonds.  To first order in `g`, at the plane waves, this is the Ward
identity (`VertexSymbols.HasWardIdentityAt`) of the symbols of `b ↦ D_{e^{ib}}`, for the action
`⁅X, ·⁆` of `𝔤` on the cells (`cellAd`):

`Σ_ν (e^{ip_ν} - 1) e^{ip'_ν} ⁅X, ·⁆ e_ν = f(p' + p) ⁅X, ·⁆ - ⁅X, ·⁆ f(p')`,
`f(p)_ν = e^{ip_ν} - 1`.

Here it is read off the explicit symbols (`bareCovariantDerivativeSymbols`,
`bareAdjointCovariantDerivativeSymbols`), and carried to the ghost family `Dᵀ D`, to its inverses
off the zeros `2πℤ⁴` of the lattice Laplacian, and to `D + 2ι`, by the calculus of the identity.
At zero external momentum it gives the vertices at the constant fields as the derivatives of the
symbols at `U = 1` in the loop momentum
(`VertexSymbols.IsContDiffOff.hasLineDerivAt_f₀_comp_single`), the form in which Step 3 uses the
gauge covariance at a constant background.

## Main definitions

* `cellAd hG D X`: the bracket `⁅X, ·⁆` on the functions on a cell `D` with values in `𝔤^c`.

## Main statements

* `hasWardIdentityAt_bareCovariantDerivativeSymbols`,
  `hasWardIdentityAt_bareAdjointCovariantDerivativeSymbols`, `hasWardIdentityAt_bareGhostSymbols`,
  `hasWardIdentityAt_bareCovariantEndSumSymbols`: the Ward identity of `D`, `Dᵀ`, `Dᵀ D` and
  `D + 2ι`, at all momenta.
* `hasWardIdentityAt_bareGhostInverseSymbols`: the Ward identity of `(Dᵀ D)⁻¹`, at the momenta
  whose internal lines avoid `2πℤ⁴`; `eventually_hasWardIdentityAt_bareGhostInverseSymbols` near
  zero external momentum.
* `cellAd_realForm_incl_comp`, `fderiv_adField_expChart_zero_apply`: the bracket on a cell is the
  complex extension of the derivative of the constant gauge transformations `Ad(e^{iβ})` of the
  fields at `β = 0`.

## References

* Supplement `S-prop:bare-polarisation` (Step 3), `S-eq:vertex-symbols`; Core `lem:covariance`.
-/

@[expose] public section

open Filter CoreLean.MomentumSymbols EuclideanSpace
open scoped Topology Real

noncomputable section

namespace CoreLean.WilsonLoop

open _root_.CoreLean.GaugeGroup

variable {N : ℕ} {G : GaugeGroup N} (hG : G.LieInput)

/-! ### The bracket on the cells -/

/-- **The bracket with `X ∈ 𝔤` on the functions on a cell**: `⁅X, ·⁆ = i ad X` (`extendAd`) at
each point of the cell `D`, the action of the constant gauge transformations to first order on the
fibres of the fields. -/
def cellAd (D : Type*) (X : LieSpace hG) : Module.End ℂ (D → G.lieCSubmodule hG) :=
  (extendAd hG X).compLeft D

@[simp]
theorem cellAd_apply {D : Type*} (X : LieSpace hG) (u : D → G.lieCSubmodule hG) (d : D) :
    cellAd hG D X u d = extendAd hG X (u d) :=
  rfl

/-- On the real fields the bracket on a cell is the bracket of `𝔤` at each point. -/
theorem cellAd_realForm_incl_comp {D : Type*} (X : LieSpace hG) (B : D → LieSpace hG) :
    cellAd hG D X (fun d ↦ (LieSpace.realForm hG).incl (B d)) =
      fun d ↦ (LieSpace.realForm hG).incl ⁅X, B d⁆ :=
  funext fun d ↦ by rw [cellAd_apply, extendAd_realForm_incl]

/-- **The bracket on a cell is the complex extension of the derivative of the adjoint action**
at each point: `cellAd X = (D Ad(e^{i·})(0)[X])^c` on the values
(`extendHom_fderiv_adExp_zero`). -/
theorem cellAd_eq_compLeft_extendHom_fderiv_adExp (D : Type*) (X : LieSpace hG) :
    cellAd hG D X = ((LieSpace.realForm hG).extendHom (LieSpace.realForm hG)
      (fderiv ℝ (LieSpace.adExp hG) 0 X : LieSpace hG →ₗ[ℝ] LieSpace hG)).compLeft D := by
  rw [extendHom_fderiv_adExp_zero, cellAd]

/-- **The bracket is the derivative of the constant gauge transformations** (Core
`lem:covariance`; Supplement `S-prop:bare-polarisation`, Step 3): the derivative at `β = 0`, in
the direction `X`, of the constant gauge transformation `B ↦ Ad(e^{iβ}) ∘ B` of the real fields
on a cell (`adField`) is `B ↦ ⁅X, B ·⁆`, whose complex extension is `cellAd hG D X`
(`cellAd_realForm_incl_comp`).  So the Ward identity at zero external momentum
(`VertexSymbols.HasWardIdentityAt.f₀_comp_eq_comp_f₀`) is the covariance under the constant gauge
transformations to first order. -/
theorem fderiv_adField_expChart_zero_apply {D : Type*} [Finite D] (X : LieSpace hG)
    (B : D → LieSpace hG) :
    fderiv ℝ (fun β : LieSpace hG ↦ adField hG D (LieSpace.expChart β) B) 0 X =
      fun d ↦ ⁅X, B d⁆ := by
  have := Fintype.ofFinite D
  have hd (d : D) : HasFDerivAt (fun β : LieSpace hG ↦ LieSpace.adExp hG β (B d))
      ((ContinuousLinearMap.apply ℝ (LieSpace hG) (B d)).comp (fderiv ℝ (LieSpace.adExp hG) 0))
      0 :=
    (ContinuousLinearMap.apply ℝ (LieSpace hG) (B d)).hasFDerivAt.comp (0 : LieSpace hG)
      ((LieSpace.contDiffAt_adExp (n := 1) (0 : LieSpace hG)).differentiableAt
        one_ne_zero).hasFDerivAt
  have h : HasFDerivAt (fun β : LieSpace hG ↦ adField hG D (LieSpace.expChart β) B)
      (ContinuousLinearMap.pi fun d ↦ (ContinuousLinearMap.apply ℝ (LieSpace hG) (B d)).comp
        (fderiv ℝ (LieSpace.adExp hG) 0)) 0 := hasFDerivAt_pi.2 hd
  rw [h.fderiv]
  funext d
  simp [LieSpace.fderiv_adExp_zero_apply]

/-! ### The Ward identity of `D`, `Dᵀ` and `Dᵀ D` -/

section Ward

variable (X : LieSpace hG) (p' p : EuclideanSpace ℝ (Fin 4))

omit hG in
private theorem exp_add_apply (ν : Fin 4) : Complex.exp (Complex.I * ((p' + p) ν : ℂ)) =
    Complex.exp (Complex.I * (p' ν : ℂ)) * Complex.exp (Complex.I * (p ν : ℂ)) := by
  rw [← Complex.exp_add, PiLp.add_apply, Complex.ofReal_add, mul_add]

omit hG in
private theorem exp_sub_apply (ν : Fin 4) : Complex.exp (Complex.I * ((p' - p) ν : ℂ)) =
    Complex.exp (Complex.I * (p' ν : ℂ)) * (Complex.exp (Complex.I * (p ν : ℂ)))⁻¹ := by
  rw [← Complex.exp_neg, ← Complex.exp_add, PiLp.sub_apply, Complex.ofReal_sub, mul_sub,
    sub_eq_add_neg]

omit hG in
private theorem star_exp_sub_one (x : ℝ) : star (Complex.exp (Complex.I * (x : ℂ)) - 1) =
    (Complex.exp (Complex.I * (x : ℂ)))⁻¹ - 1 := by
  rw [star_sub, star_one, ← Complex.exp_neg, Complex.star_def, ← Complex.exp_conj, map_mul,
    Complex.conj_I, Complex.conj_ofReal, neg_mul]

/-- **The Ward identity of the covariant derivative** (Supplement `S-prop:bare-polarisation`,
Step 3: `D_{U_β} = g D_0 g⁻¹`): the symbols of `b ↦ D_{e^{ib}}` satisfy it at all momenta, for
the bracket on the cells of the sites and of the bonds;
`Σ_ν (e^{ip_ν} - 1) e^{ip'_ν} ⁅X, ·⁆ e_ν = f(p' + p) ⁅X, ·⁆ - ⁅X, ·⁆ f(p')`. -/
theorem hasWardIdentityAt_bareCovariantDerivativeSymbols :
    (bareCovariantDerivativeSymbols hG).HasWardIdentityAt X (cellAd hG Unit X)
      (cellAd hG (Fin 4 × Unit) X) p' p where
  s₁ := by
    refine LinearMap.ext fun u ↦ funext fun ⟨ν, ⟨⟩⟩ ↦ ?_
    simp only [bareCovariantDerivativeSymbols_s₁, bareCovariantDerivativeSymbols_f₀,
      LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.comp_apply,
      LinearMap.proj_apply, Finset.sum_apply, Pi.smul_apply, Pi.sub_apply, LinearMap.single_apply,
      forwardDifferenceSymbol_apply, cellAd_apply, map_smul]
    rw [Finset.sum_eq_single ν (fun ν' _ h ↦ by simp [h.symm]) (by simp)]
    simp only [Pi.single_eq_same, smul_smul, ← sub_smul, exp_add_apply]
    congr 1
    ring
  s₁' := by
    refine LinearMap.ext fun u ↦ funext fun ⟨ν, ⟨⟩⟩ ↦ ?_
    simp only [bareCovariantDerivativeSymbols_s₁', bareCovariantDerivativeSymbols_f₀,
      LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.comp_apply,
      LinearMap.proj_apply, Finset.sum_apply, Pi.smul_apply, Pi.sub_apply, LinearMap.single_apply,
      forwardDifferenceSymbol_apply, cellAd_apply, map_smul]
    rw [Finset.sum_eq_single ν (fun ν' _ h ↦ by simp [h.symm]) (by simp)]
    simp only [Pi.single_eq_same, smul_smul, ← sub_smul, exp_sub_apply, Complex.exp_neg]
    congr 1
    ring

/-- **The Ward identity of the adjoint of the covariant derivative** (Supplement
`S-prop:bare-polarisation`, Step 3): the symbols of `b ↦ D_{e^{ib}}ᵀ` satisfy it at all momenta;
`-Σ_ν (e^{ip_ν} - 1) e^{-i(p'_ν + p_ν)} ⁅X, ·⁆ π_ν = f(p' + p)^* ⁅X, ·⁆ - ⁅X, ·⁆ f(p')^*`. -/
theorem hasWardIdentityAt_bareAdjointCovariantDerivativeSymbols :
    (bareAdjointCovariantDerivativeSymbols hG).HasWardIdentityAt X
      (cellAd hG (Fin 4 × Unit) X) (cellAd hG Unit X) p' p where
  s₁ := by
    refine LinearMap.ext fun A ↦ funext fun u ↦ ?_
    simp only [bareAdjointCovariantDerivativeSymbols_s₁, bareAdjointCovariantDerivativeSymbols_f₀,
      LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.comp_apply,
      LinearMap.proj_apply, Finset.sum_apply, Pi.smul_apply, Pi.sub_apply, LinearMap.single_apply,
      Pi.single_eq_same, backwardDifferenceSymbol_apply, cellAd_apply, map_sum, map_smul,
      ← Finset.sum_sub_distrib, smul_smul, ← sub_smul, ← neg_smul]
    refine Finset.sum_congr rfl fun ν _ ↦ ?_
    congr 1
    rw [star_exp_sub_one, star_exp_sub_one, exp_add_apply, Complex.ofReal_add, mul_add, neg_add,
      Complex.exp_add, Complex.exp_neg, Complex.exp_neg]
    have ha := Complex.exp_ne_zero (Complex.I * (p' ν : ℂ))
    have hb := Complex.exp_ne_zero (Complex.I * (p ν : ℂ))
    field_simp
    ring
  s₁' := by
    refine LinearMap.ext fun A ↦ funext fun u ↦ ?_
    simp only [bareAdjointCovariantDerivativeSymbols_s₁',
      bareAdjointCovariantDerivativeSymbols_f₀, LinearMap.sum_apply, LinearMap.smul_apply,
      LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.proj_apply, Finset.sum_apply,
      Pi.smul_apply, Pi.sub_apply, LinearMap.single_apply, Pi.single_eq_same,
      backwardDifferenceSymbol_apply, cellAd_apply, map_sum, map_smul, ← Finset.sum_sub_distrib,
      smul_smul, ← sub_smul, ← neg_smul]
    refine Finset.sum_congr rfl fun ν _ ↦ ?_
    congr 1
    rw [star_exp_sub_one, star_exp_sub_one, exp_sub_apply, Complex.ofReal_sub, mul_sub,
      sub_eq_add_neg (Complex.I * (p ν : ℂ)), Complex.exp_add, Complex.exp_neg, Complex.exp_neg]
    have ha := Complex.exp_ne_zero (Complex.I * (p' ν : ℂ))
    have hb := Complex.exp_ne_zero (Complex.I * (p ν : ℂ))
    field_simp
    ring

/-- **The Ward identity of the ghost family** `Dᵀ D`: the composite of those of `Dᵀ` and `D`
(`VertexSymbols.HasWardIdentityAt.comp`), with the symbol `f(p')^* f(p') = s(p') · 1` at `0`. -/
theorem hasWardIdentityAt_bareGhostSymbols :
    (bareGhostSymbols hG).HasWardIdentityAt X (cellAd hG Unit X) (cellAd hG Unit X)
      p' p := by
  have hs (q : EuclideanSpace ℝ (Fin 4)) : (Del0 q.ofLp : ℂ) • (1 : Module.End ℂ _) =
      ((bareAdjointCovariantDerivativeSymbols hG).comp (bareCovariantDerivativeSymbols hG)).f₀ q :=
    (backwardDifferenceSymbol_comp_forwardDifferenceSymbol hG q).symm
  exact ((hasWardIdentityAt_bareAdjointCovariantDerivativeSymbols hG X p' p).comp
    (hasWardIdentityAt_bareCovariantDerivativeSymbols hG X p' p)).withSymbolZero (hs _) (hs _)
    (hs _)

/-- **The Ward identity of `D + 2ι`** (`bareCovariantEndSumSymbols`): that of `D`, and `ι`, which
reads a `0`-form at the base point of each bond, commutes with the bracket. -/
theorem hasWardIdentityAt_bareCovariantEndSumSymbols :
    (bareCovariantEndSumSymbols hG).HasWardIdentityAt X (cellAd hG Unit X)
      (cellAd hG (Fin 4 × Unit) X) p' p :=
  (hasWardIdentityAt_bareCovariantDerivativeSymbols hG X p' p).add
    (.const (LinearMap.ext fun _ ↦ funext fun _ ↦ by simp)
      (LinearMap.ext fun _ ↦ funext fun _ ↦ by simp))

variable {p' p} in
/-- **The Ward identity of the inverses of the ghost family** `(Dᵀ D)⁻¹` (Supplement
`S-prop:bare-polarisation`, Step 3: the factor `S_D = (Dᵀ D)⁻²`), at the momenta whose internal
lines `p'`, `p' ± p` avoid the zeros of `s` (`VertexSymbols.HasWardIdentityAt.inverse`). -/
theorem hasWardIdentityAt_bareGhostInverseSymbols (hp' : (Del0 p'.ofLp : ℂ) ≠ 0)
    (hadd : (Del0 (p' + p).ofLp : ℂ) ≠ 0) (hsub : (Del0 (p' - p).ofLp : ℂ) ≠ 0) :
    (bareGhostInverseSymbols hG).HasWardIdentityAt X (cellAd hG Unit X) (cellAd hG Unit X)
      p' p := by
  have hinv {q : EuclideanSpace ℝ (Fin 4)} (hq : (Del0 q.ofLp : ℂ) ≠ 0) :
      ((Del0 q.ofLp : ℂ)⁻¹ • (1 : Module.End ℂ (Unit → G.lieCSubmodule hG))) ∘ₗ
        (bareGhostSymbols hG).f₀ q = LinearMap.id := by
    rw [bareGhostSymbols_f₀, LinearMap.smul_comp, LinearMap.comp_smul, smul_smul,
      inv_mul_cancel₀ hq, one_smul]
    rfl
  have hinv' {q : EuclideanSpace ℝ (Fin 4)} (hq : (Del0 q.ofLp : ℂ) ≠ 0) :
      (bareGhostSymbols hG).f₀ q ∘ₗ
        ((Del0 q.ofLp : ℂ)⁻¹ • (1 : Module.End ℂ (Unit → G.lieCSubmodule hG))) =
          LinearMap.id := by
    rw [bareGhostSymbols_f₀, LinearMap.smul_comp, LinearMap.comp_smul, smul_smul,
      mul_inv_cancel₀ hq, one_smul]
    rfl
  rw [bareGhostInverseSymbols]
  exact (hasWardIdentityAt_bareGhostSymbols hG X p' p).inverse (hinv' hp') (hinv hadd) (hinv hsub)

end Ward

/-! ### Zero external momentum -/

section ZeroMomentum

variable {p' : EuclideanSpace ℝ (Fin 4)}

/-- **The Ward identity of `(Dᵀ D)⁻¹` near zero external momentum**, at a fibre off `2πℤ⁴`: the
internal lines `p' ± p` stay off the lattice, which is closed. -/
theorem eventually_hasWardIdentityAt_bareGhostInverseSymbols (X : LieSpace hG)
    (hp : p' ∉ cubicLattice (Fin 4) π) :
    ∀ᶠ p in 𝓝 (0 : EuclideanSpace ℝ (Fin 4)), (bareGhostInverseSymbols hG).HasWardIdentityAt
      X (cellAd hG Unit X) (cellAd hG Unit X) p' p := by
  have hopen := isClosed_cubicLattice.isOpen_compl.mem_nhds hp
  have hadd : ∀ᶠ p in 𝓝 (0 : EuclideanSpace ℝ (Fin 4)), p' + p ∉ cubicLattice (Fin 4) π :=
    ((continuous_const.add continuous_id).tendsto' 0 p' (add_zero p')).eventually hopen
  have hsub : ∀ᶠ p in 𝓝 (0 : EuclideanSpace ℝ (Fin 4)), p' - p ∉ cubicLattice (Fin 4) π :=
    ((continuous_const.sub continuous_id).tendsto' 0 p' (sub_zero p')).eventually hopen
  filter_upwards [hadd, hsub] with p h₁ h₂
  exact hasWardIdentityAt_bareGhostInverseSymbols hG X
    (ofReal_Del0_ofLp_ne_zero hp) (ofReal_Del0_ofLp_ne_zero h₁)
    (ofReal_Del0_ofLp_ne_zero h₂)

end ZeroMomentum

end CoreLean.WilsonLoop
