module

public import CoreLean.WilsonLoop.Core.BondStencilVertices
public import CoreLean.WilsonLoop.Core.OneLoopJet
public import CoreLean.WilsonLoop.Core.OneLoopReindex

/-!
# The change of a local operator to the first order in a bounded field

Let `A(z)` be a decimated bond-local stencil in a field `z` of a fine lattice, and `z = S(B)` the
image of a field `B` of the top lattice, `S(0) = 0`.  If `r DS(0)` is bounded in the norm of the
supremum, with the first derivative of its symbol in the momentum, then the change
`r (A(S(B)) - A(0))` has the degree `0` to the first order in `B`, with a constant which depends on
the stencil only and not on the size of the cells of the top lattice in the fine one (Supplement
`S-prop:current-terms`(d)).  With the spacing `r⁻¹` of the fine lattice in the units of a level this
concerns the covariant derivative and the curvature, whose own norms are not bounded.

The derivative of the stencil is a finite sum of the operators
`f ↦ ((y, d') ↦ β_{d'}(h(κ_j, ι(y) + w_j), f(ι₀(y) + v_r, d)))`, the multiplications by a shift of
the field `h` after a shift of `f`.

## Main definitions

* `stencilJetConst`: the constant.

## Main statements

* `IsDecimatedBondLocalStencil.isOneLoopJet_smul_sub`.

## References

* Supplement `S-prop:current-terms`(d), `S-sec:symbols` ("Symbols").
-/

@[expose] public section

open Filter Representation AddAction

noncomputable section

namespace CoreLean.WilsonLoop

open scoped LinearMap.ModuleTopology Topology

attribute [local instance] AddAction.prodSnd

variable {D D' Dc Dc' Dz J Q E E₁ V V₁ E₀ E₀' V₀ V₀' : Type*} [Fintype D] [Fintype D'] [Fintype Dc]
  [Fintype Dc'] [Fintype Dz] [Fintype J] [Fintype Q] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [AddCommGroup V] [Module ℂ V] [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁]
  [FiniteDimensional ℝ E₁] [AddCommGroup V₁] [Module ℂ V₁] [NormedAddCommGroup E₀]
  [InnerProductSpace ℝ E₀] [FiniteDimensional ℝ E₀] [AddCommGroup V₀] [Module ℂ V₀]
  [NormedAddCommGroup E₀'] [InnerProductSpace ℝ E₀'] [FiniteDimensional ℝ E₀'] [AddCommGroup V₀']
  [Module ℂ V₀']

/-- The bilinear map of the term `(r, d, j)` of the derivative of a stencil at `0`. -/
def stencilBilinear [DecidableEq J] (C : Q → D' → D → (J → E₁) → E₀ →L[ℝ] E₀') (r : Q) (d : D)
    (j : J) (d' : D') : E₁ →L[ℝ] E₀ →L[ℝ] E₀' :=
  fderiv ℝ (C r d' d) 0 ∘L ContinuousLinearMap.single ℝ (fun _ : J ↦ E₁) j

/-- The constant of the change of a stencil with the coefficients `C` and shifts of size `R` to the
first order. -/
def stencilJetConst [DecidableEq J] (e₁ : RealForm E₁ V₁) (e₀ : RealForm E₀ V₀)
    (e₀' : RealForm E₀' V₀') (C : Q → D' → D → (J → E₁) → E₀ →L[ℝ] E₀') (R : ℕ) : ℝ :=
  ∑ i : Q × D × J, 6 * ((∑ d', ‖e₁.valueL₂ e₀ e₀' (complexDerivMap e₁ e₀ e₀'
    (stencilBilinear C i.1 i.2.1 i.2.2 d'))‖) * (1 + 2 * (R + 1))) *
      (√(Fintype.card D') * (1 + 2 * (R + 1)))

omit [Fintype D] [Fintype D'] [Fintype Q] [FiniteDimensional ℝ E₁] [FiniteDimensional ℝ E₀]
  [FiniteDimensional ℝ E₀'] in
theorem fderiv_coeff_apply_eq_sum [DecidableEq J] (C : Q → D' → D → (J → E₁) → E₀ →L[ℝ] E₀') (r : Q)
    (d' : D') (d : D) (z : J → E₁) :
    fderiv ℝ (C r d' d) 0 z = ∑ j, stencilBilinear C r d j d' (z j) := by
  conv_lhs => rw [← Finset.univ_sum_single z, map_sum]
  rfl

-- `Fintype Y` enters the statement through the norms of the operators on `PiLp 2 _`.
set_option linter.unusedFintypeInType false in
omit [Fintype D'] [Fintype Dc'] [FiniteDimensional ℝ E₁] [FiniteDimensional ℝ E₀'] in
/-- **The derivative of a decimated stencil at `0` as a sum of multiplications by the field**, in
the chart of a coarser lattice. -/
theorem IsDecimatedBondLocalStencil.fderiv_eq_sum_pointwiseMul [DecidableEq J] {K n₀ n n' : ℕ}
    [NeZero n] {Y Y' : Type*} [AddAction (Site n₀) Y] [AddAction (Site n') Y']
    [AddAction (Site K) Y'] [Fintype Y] [Fintype Y'] {c : FundamentalChart (Site n₀) D Y}
    {c' : FundamentalChart (Site n') D' Y'} {ι₀ : Site n' → Site n₀} {ι : Site n' → Site n}
    {v : Q → Fin 4 → ℤ} {κ : J → Fin 4} {w : J → Fin 4 → ℤ}
    {C : Q → D' → D → (J → E₁) → E₀ →L[ℝ] E₀'}
    {A : (Fin 4 × Site n → E₁) → PiLp 2 (fun _ : Y ↦ E₀) →L[ℝ] PiLp 2 fun _ : Y' ↦ E₀'}
    (hA : IsDecimatedBondLocalStencil c c' ι₀ ι v κ w C A)
    (hC : ∀ r d' d, ContDiffAt ℝ 1 (C r d' d) 0)
    {cc' : FundamentalChart (Site K) Dc' Y'} {π' : Dc' → D'}
    (hπ : ∀ h b, ((c'.equiv.symm (cc'.equiv (h, b))).2) = π' b)
    {φ : Q → D → Y' → Y} (hφ : ∀ r d y d', φ r d (c'.equiv (y, d')) =
      c.equiv (ι₀ y + fun i ↦ (v r i : ZMod n₀), d))
    {ψ : J → Y' → Fin 4 × Site n} (hψ : ∀ j y d', ψ j (c'.equiv (y, d')) =
      (κ j, ι y + fun i ↦ (w j i : ZMod n))) (h : Fin 4 × Site n → E₁) :
    fderiv ℝ A 0 h = ∑ i : Q × D × J,
      pointwiseMul cc' (fun b ↦ stencilBilinear C i.1 i.2.1 i.2.2 (π' b)) (h ∘ ψ i.2.2) ∘L
        PiLp.funLeftL ℝ E₀ (φ i.1 i.2.1) := by
  refine ContinuousLinearMap.ext fun f ↦ PiLp.ext fun y' ↦ ?_
  obtain ⟨⟨x, b⟩, rfl⟩ := cc'.equiv.surjective y'
  have hb := hπ x b
  obtain ⟨⟨y, d'⟩, hy⟩ := c'.equiv.surjective (cc'.equiv (x, b))
  rw [← hy, Equiv.symm_apply_apply] at hb
  obtain rfl : d' = π' b := hb
  have hc : cc'.equiv.symm (c'.equiv (y, π' b)) = (x, b) := by rw [hy, Equiv.symm_apply_apply]
  rw [← hy, hA.ofLp_fderiv_apply hC, Fintype.sum_prod_type]
  simp only [FunLike.coe_sum, Finset.sum_apply, WithLp.ofLp_sum, Fintype.sum_prod_type,
    ContinuousLinearMap.comp_apply, pointwiseMul_apply_apply, hc, PiLp.funLeftL_apply, hφ, hψ,
    Function.comp_apply, fderiv_coeff_apply_eq_sum]

variable {α : Type*} {l : Filter α} {K n₀ n n' : α → ℕ} [∀ a, NeZero (K a)] [∀ a, NeZero (n a)]
  {Y Y' : α → Type*} [∀ a, Fintype (Y a)] [∀ a, Fintype (Y' a)]
  [∀ a, AddAction (Site (n₀ a)) (Y a)] [∀ a, AddAction (Site (n' a)) (Y' a)]
  [∀ a, AddAction (Site (K a)) (Y a)] [∀ a, AddAction (Site (K a)) (Y' a)]
  [∀ a, AddAction (Site (K a)) (Site (n a))]

/-- **The change of a local operator to the first order in a bounded field** (Supplement
`S-prop:current-terms`(d)).  The operators `A_a` are decimated stencils with the same shifts and
coefficients on all the tori, between lattices with `s₀` and `s'` points on a side of a cell of the
top lattice, in a field on the bonds of a lattice with `s` points on a side; `S_a(0) = 0`, and
`r_a DS_a(0)` is a bounded map of the fields.  The constant does not depend on `s₀`, `s'`, `s`. -/
theorem IsDecimatedBondLocalStencil.isOneLoopJet_smul_sub [FiniteDimensional ℝ E]
    [DecidableEq J] [Nonempty Q] [Nonempty D] [Nonempty J]
    {cc : ∀ a, FundamentalChart (Site (K a)) Dc (Y a)}
    {cc' : ∀ a, FundamentalChart (Site (K a)) Dc' (Y' a)}
    {cz : ∀ a, FundamentalChart (Site (K a)) Dz (Fin 4 × Site (n a))}
    {c : ∀ a, FundamentalChart (Site (n₀ a)) D (Y a)}
    {c' : ∀ a, FundamentalChart (Site (n' a)) D' (Y' a)} {s₀ s s' ρ₀ ρ R : ℕ}
    {o₀ : Dc → Fin 4 → ℤ} {π₀ : Dc → D} {o' : Dc' → Fin 4 → ℤ} {π' : Dc' → D'}
    {o : Dz → Fin 4 → ℤ} {π : Dz → Fin 4 × Unit} (hd₀ : IsCellDivision s₀ o₀ π₀)
    (hd' : IsCellDivision s' o' π') (hd : IsCellDivision s o π) (hs₀ : ρ₀ * s' = s₀)
    (hs : ρ * s' = s) (hcc : ∀ a, (cc a).IsAffineIntOver (c a) s₀ o₀ π₀)
    (hcc' : ∀ a, (cc' a).IsAffineIntOver (c' a) s' o' π')
    (hcz : ∀ a, (cz a).IsAffineIntOver ((FundamentalChart.self (Site (n a))).prodSnd (Fin 4)) s o π)
    (hn₀ : ∀ a, s₀ * K a = n₀ a) (hn : ∀ a, s * K a = n a)
    {ι₀ : ∀ a, Site (n' a) → Site (n₀ a)} {ι : ∀ a, Site (n' a) → Site (n a)}
    (hι₀ : ∀ a (z : Fin 4 → ℤ), ι₀ a (fun μ ↦ (z μ : ZMod (n' a))) =
      fun μ ↦ ((ρ₀ * z μ : ℤ) : ZMod (n₀ a)))
    (hι : ∀ a (z : Fin 4 → ℤ), ι a (fun μ ↦ (z μ : ZMod (n' a))) =
      fun μ ↦ ((ρ * z μ : ℤ) : ZMod (n a)))
    {v : Q → Fin 4 → ℤ} {κ : J → Fin 4} {w : J → Fin 4 → ℤ} (hv : ∀ r μ, |v r μ| ≤ R)
    (hw : ∀ j μ, |w j μ| ≤ R) {C : Q → D' → D → (J → E₁) → E₀ →L[ℝ] E₀'}
    {A : ∀ a, (Fin 4 × Site (n a) → E₁) →
      PiLp 2 (fun _ : Y a ↦ E₀) →L[ℝ] PiLp 2 fun _ : Y' a ↦ E₀'}
    (hA : ∀ a, IsDecimatedBondLocalStencil (c a) (c' a) (ι₀ a) (ι a) v κ w C (A a))
    (hC : ∀ r d' d, ContDiffAt ℝ 1 (C r d' d) 0) {e : RealForm E V} {e₁ : RealForm E₁ V₁}
    {e₀ : RealForm E₀ V₀} {e₀' : RealForm E₀' V₀'}
    {T : ∀ a, (Fin 4 × Site (K a) → E) →L[ℝ] (Fin 4 × Site (n a) → E₁)} {M : ℝ}
    (hT : IsBoundedFieldMap l cz e e₁ T M) {r : α → ℝ}
    {S : ∀ a, (Fin 4 × Site (K a) → E) → Fin 4 × Site (n a) → E₁} (hS0 : ∀ a, S a 0 = 0)
    (hS : ∀ᶠ a in l, ∃ S', HasFDerivAt (S a) S' 0 ∧ r a • S' = T a) :
    IsOneLoopJet l cc cc' e₀ e₀' (fun a ↦ translationL2 ℝ E₀ (Site (K a)) (Y a))
      (fun a ↦ translationL2 ℝ E₀' (Site (K a)) (Y' a))
      (fun a _ B ↦ r a • (A a (S a B) - A a 0)) 0 0 (stencilJetConst e₁ e₀ e₀' C R * M) := by
  classical
  choose k δ hk hδ hφ using fun (q : Q) (d : D) ↦
    exists_isCellReindex_of_isAffineIntOver hs₀ hd₀ hd' (fun _ ↦ d) (v := fun _ ↦ v q) fun _ ↦ hv q
  choose k' δ' hk' hδ' hψ using fun j : J ↦ exists_isCellReindex_of_isAffineIntOver hs hd hd'
    (fun _ ↦ (κ j, ())) (v := fun _ ↦ w j) fun _ ↦ hw j
  let φ (a : α) (q : Q) (d : D) (y : Y' a) : Y a :=
    (c a).equiv (ι₀ a ((c' a).equiv.symm y).1 + fun i ↦ (v q i : ZMod (n₀ a)), d)
  let ψ (a : α) (j : J) (y : Y' a) : Fin 4 × Site (n a) :=
    (κ j, ι a ((c' a).equiv.symm y).1 + fun i ↦ (w j i : ZMod (n a)))
  have hφ' (a : α) (q : Q) (d : D) : IsCellReindex (cc a) (cc' a) (φ a q d) (k q d) (δ q d) :=
    hφ q d (hcc a) (hcc' a) (hn₀ a) fun z d' ↦ by
      simp only [φ, Equiv.symm_apply_apply, hι₀]
      refine congrArg (c a).equiv (Prod.ext (funext fun μ ↦ ?_) rfl)
      simp
  have hψ' (a : α) (j : J) : IsCellReindex (cz a) (cc' a) (ψ a j) (k' j) (δ' j) :=
    hψ j (hcz a) (hcc' a) (hn a) fun z d' ↦ by
      simp only [ψ, Equiv.symm_apply_apply, hι]
      refine Prod.ext rfl (funext fun μ ↦ ?_)
      simp
  have key (i : Q × D × J) := (((hT.funLeft (fun a ↦ hψ' a i.2.2) (r := R + 1) (by positivity)
    fun b μ ↦ by exact_mod_cast hk' i.2.2 b μ).isOneLoopVertexFamily_pointwiseMul (e₀ := e₀)
      (e₀' := e₀') (β := fun b ↦ stencilBilinear C i.1 i.2.1 i.2.2 (π' b))
      (Finset.sum_nonneg fun d' _ ↦ norm_nonneg (e₁.valueL₂ e₀ e₀' (complexDerivMap e₁ e₀ e₀'
        (stencilBilinear C i.1 i.2.1 i.2.2 d')))) fun b ↦ Finset.single_le_sum
          (f := fun d' ↦ ‖e₁.valueL₂ e₀ e₀' (complexDerivMap e₁ e₀ e₀'
            (stencilBilinear C i.1 i.2.1 i.2.2 d'))‖) (fun _ _ ↦ norm_nonneg _)
              (Finset.mem_univ (π' b)))).comp
    (isOneLoopVertexFamily_funLeftL (E := E) (l := l) e₀ (fun a ↦ hφ' a i.1 i.2.1) (hδ i.1 i.2.1)
      (r := R + 1) (by positivity) (fun b μ ↦ by exact_mod_cast hk i.1 i.2.1 b μ) 0) le_rfl le_rfl
        (add_zero 0)
  have hsum := (IsOneLoopVertexFamily.sum _ Finset.univ_nonempty fun i _ ↦ key i).mono (le_of_eq
    (b := stencilJetConst e₁ e₀ e₀' C R * M) (by
      rw [stencilJetConst, Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ ↦ by ring))
  have hD (a : α) (B : Fin 4 × Site (K a) → E) := (hA a).fderiv_eq_sum_pointwiseMul hC
    (cc' := cc' a) (π' := π') (fun h b ↦ by rw [hcc' a h b, Equiv.symm_apply_apply])
    (φ := φ a) (fun q d y d' ↦ by simp only [φ, Equiv.symm_apply_apply]) (ψ := ψ a)
    (fun j y d' ↦ by simp only [ψ, Equiv.symm_apply_apply]) (T a B)
  refine ⟨_, (hsum.congr fun a q B ↦ (hD a B).symm), .of_forall fun a q ↦ ?_, ?_⟩
  · beta_reduce
    rw [hS0, sub_self, smul_zero, map_zero, map_zero]
  · filter_upwards [hS] with a ⟨S', hS', hr⟩ q
    have hAd := (((hA a).contDiffAt hC).differentiableAt one_ne_zero).hasFDerivAt
    rw [← hS0 a] at hAd
    refine ⟨r a • (fderiv ℝ (A a) (S a 0) ∘L S'),
      ((hAd.comp 0 hS').sub_const (A a 0)).fun_const_smul (r a), ?_⟩
    refine (r a • (fderiv ℝ (A a) (S a 0) ∘L S')).hasFDerivAt.congr_of_eventuallyEq
      (.of_forall fun B ↦ ?_)
    rw [← hr, hS0]
    exact (fderiv ℝ (A a) 0).map_smul (r a) (S' B)

end CoreLean.WilsonLoop
