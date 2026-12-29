module

public import CoreLean.WilsonLoop.Core.BondStencilVertices
public import CoreLean.WilsonLoop.Core.CurrentTaylor
public import CoreLean.WilsonLoop.Core.HessianDefectSymbols

/-!
# The vertices of the bracket with the current

Supplement `S-prop:bare-polarisation`, Step 2 ("`J₁ = 𝐇₀ b`", and the term of `J₂`),
`S-eq:hessian-defect`, `S-eq:vertex-symbols`; Core `lem:current-expansion`(i).  The vertices of a
family of maps depend on the family only through its first and second derivatives at `0`, and the
second only along pairs of fields of one direction `X` (`complexVertex`, `complexVertex₂`;
`HasVertexSymbolsAlong.congr_fderiv`).  For the bracket family `b ↦ ½ ⁅J(e^{ib}), ·⁆`
(`bareCurrentBracketFamily`) these are those of its linear part `b ↦ ½ ⁅𝐇(1) b, ·⁆`
(`bareCurrentBracketLin`): the derivative of the real current at `b = 0` is `𝐇(1)`
(`hasFDerivAt_projForm1L2_current_expField_one`) and its second derivative vanishes on two fields
along one direction (`fderiv_fderiv_current_expField_smul_eq_zero`).

The vanishing of the second derivative on the pairs of fields along one direction is our route,
stronger than the source's and pointwise on the pairs on which `HasVertexSymbolsAlong` reads the
vertices of second order: the Supplement discards the term of `J₂` only after the fibre trace,
since `Tr ad = 0`.

The linear part is a bond-local stencil (`isBondLocalStencil_bareCurrentBracketLin`): at the bond
`(μ, x)` it is `½ ⁅Σ_{q, ν} 𝐇_{q μ ν} b(ν, x + v_q), ·⁆`, with the shifts `v_q = hessShift q` and
the coefficients `𝐇_{q μ ν} = hessCoeff q μ ν` of `𝐇(1)`, read on the bonds of the slots
`(ν, x + v_q)`.  Its vertex of first order at the plane wave `e_ν ψ_p ⊗ X` has the symbol
`½ Σ_μ 𝐇₀(p)_{μν} ⁅X, ·⁆` on the component `μ`, which is `½ bondBracketSymbol (𝐇₀(p)) ν X`
(`bondStencilVertexSymbol_bareCurrentBracketCoeff`), and its vertex of second order vanishes.

The general facts on the vertices through the derivatives at `0` (`complexVertex_congr_fderiv`,
`complexVertex_coe_clm`, `HasVertexSymbolsAlong.congr_fderiv`) belong with the definitions of the
vertices (`complexVertex` in `BlochFibreIntegrandFibres`, `HasVertexSymbolsAlong` in
`OneLoopSymbol`), which many files import; they are stated here, at their first use, to keep the
rebuild small.  TODO: move them there.

## Main definitions

* `LieSpace.halfLieL2 hG ι`: half the pointwise bracket `j ↦ ½ ⁅j, ·⁆`, a continuous bilinear map.
* `bareCurrentBracketLin hG`: the linear family `b ↦ ½ ⁅𝐇(1) b, ·⁆`.
* `bareCurrentBracketCoeff hG`: its coefficients as a bond-local stencil.
* `bareCurrentBracketFamily hG`: the bracket family `b ↦ ½ ⁅J(e^{ib}), ·⁆`.

## Main statements

* `complexVertex_congr_fderiv`, `complexVertex₂_eq_zero_of_fderiv_fderiv_single`,
  `HasVertexSymbolsAlong.congr_fderiv`: the vertices through the derivatives at `0`.
* `isBondLocalStencil_bareCurrentBracketLin`: the linear family is a bond-local stencil.
* `hasVertexSymbols_bareCurrentBracketLin`: its vertices have the symbols
  `bareCurrentBracketSymbols`.
* `hasFDerivAt_bareCurrentBracketFamily_zero`,
  `fderiv_fderiv_bareCurrentBracketFamily_smul_eq_zero`: the first two derivatives of the bracket
  family at `0`.
* `hasVertexSymbols_bareCurrentBracketFamily`: the vertices of the bracket family have the symbols
  `bareCurrentBracketSymbols`.

## References

* Supplement `S-prop:bare-polarisation` (Step 2), `S-eq:hessian-defect`, `S-eq:vertex-symbols`.
* Core `def:current`, `lem:current-expansion`(i).
-/

@[expose] public section

open Filter Representation CoreLean.MomentumSymbols
open scoped Topology Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open _root_.CoreLean.GaugeGroup

attribute [local instance] AddAction.prodSnd

/-! ### The vertices through the derivatives at `0` -/

section Congr

variable {β E V W V₁ W₁ : Type*} [Fintype β] [DecidableEq β] [NormedAddCommGroup E]
  [NormedSpace ℝ E] [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W]
  [NormedSpace ℝ W] [AddCommGroup V₁] [Module ℂ V₁] [AddCommGroup W₁] [Module ℂ W₁]
  (e : RealForm V V₁) (e' : RealForm W W₁) {A B : (β → E) → V →L[ℝ] W}

/-- **The vertex of first order depends only on the derivative at `0`.** -/
theorem complexVertex_congr_fderiv (h : fderiv ℝ A 0 = fderiv ℝ B 0) (X : E) (w : β → ℂ) :
    complexVertex e e' A X w = complexVertex e e' B X w := by
  rw [complexVertex, complexVertex, h]

/-- **The vertex of first order depends only on the germ of the family at `0`.** -/
theorem complexVertex_congr (h : A =ᶠ[𝓝 0] B) (X : E) (w : β → ℂ) :
    complexVertex e e' A X w = complexVertex e e' B X w :=
  complexVertex_congr_fderiv e e' h.fderiv_eq X w

/-- **The vertex of second order depends only on the germ of the family at `0`.** -/
theorem complexVertex₂_congr (h : A =ᶠ[𝓝 0] B) (X : E) (w w' : β → ℂ) :
    complexVertex₂ e e' A X w w' = complexVertex₂ e e' B X w w' := by
  rw [complexVertex₂, complexVertex₂, h.fderiv.fderiv_eq]

/-- **The vertex of second order vanishes if the second derivative at `0` does on the fields of
one direction** `X 𝟙_b`, `X 𝟙_{b'}`. -/
theorem complexVertex₂_eq_zero_of_fderiv_fderiv_single {X : E}
    (h : ∀ b b', fderiv ℝ (fderiv ℝ A) 0 (Pi.single b X) (Pi.single b' X) = 0) (w w' : β → ℂ) :
    complexVertex₂ e e' A X w w' = 0 := by
  simp [complexVertex₂_apply, h]

/-- **The vertex of first order of a continuous linear family** `Φ` is `Σ_b w(b) Φ̃(X 𝟙_b)`. -/
theorem complexVertex_coe_clm (Φ : (β → E) →L[ℝ] V →L[ℝ] W) (X : E) (w : β → ℂ) :
    complexVertex e e' Φ X w = ∑ b, w b • e.extendHom e' (Φ (Pi.single b X) : V →ₗ[ℝ] W) := by
  rw [complexVertex_apply, Φ.fderiv]

/-- **A continuous linear family has no vertex of second order.** -/
@[simp]
theorem complexVertex₂_coe_clm (Φ : (β → E) →L[ℝ] V →L[ℝ] W) (X : E) (w w' : β → ℂ) :
    complexVertex₂ e e' Φ X w w' = 0 := by
  have h : fderiv ℝ (fderiv ℝ (Φ : (β → E) → V →L[ℝ] W)) 0 = 0 := by
    rw [show fderiv ℝ (Φ : (β → E) → V →L[ℝ] W) = fun _ ↦ Φ from funext fun _ ↦ Φ.fderiv,
      fderiv_const_apply]
  exact complexVertex₂_eq_zero_of_fderiv_fderiv_single e e' (fun _ _ ↦ by simp [h]) w w'

end Congr

section CongrSymbols

variable {D D' E V' W' : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [AddCommGroup V'] [Module ℂ V'] [AddCommGroup W'] [Module ℂ W']
  [TopologicalSpace ((D → V') →ₗ[ℂ] (D' → W'))]
  {α : Type*} {l : Filter α} {K : α → ℕ} [∀ a, NeZero (K a)] {Y Y' V W : α → Type*}
  [∀ a, AddAction (Site (K a)) (Y a)] [∀ a, AddAction (Site (K a)) (Y' a)]
  [∀ a, NormedAddCommGroup (V a)] [∀ a, NormedSpace ℝ (V a)] [∀ a, NormedAddCommGroup (W a)]
  [∀ a, NormedSpace ℝ (W a)] {c : ∀ a, AddAction.FundamentalChart (Site (K a)) D (Y a)}
  {c' : ∀ a, AddAction.FundamentalChart (Site (K a)) D' (Y' a)}
  {e : ∀ a, RealForm (V a) (Y a → V')} {e' : ∀ a, RealForm (W a) (Y' a → W')}

/-- **The symbols of the vertices depend only on the derivatives at `0`** (Supplement
`S-eq:vertex-symbols`): if two families have the same derivative at `0`, and second derivatives
at `0` which agree on the pairs of fields `X 𝟙_b`, `X 𝟙_{b'}` of one direction, their vertices
have the same symbols (`complexVertex`, `complexVertex₂`). -/
theorem HasVertexSymbolsAlong.congr_fderiv
    {A B : ∀ a, Site (K a) → (Fin 4 × Site (K a) → E) → V a →L[ℝ] W a}
    {s₁ s₁' : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) → Fin 4 → E →
      (D → V') →ₗ[ℂ] (D' → W')}
    {s₂ : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) → Fin 4 → Fin 4 → E →
      (D → V') →ₗ[ℂ] (D' → W')}
    (hA : HasVertexSymbolsAlong l c c' e e' A s₁ s₁' s₂)
    (h₁ : ∀ a q, fderiv ℝ (A a q) 0 = fderiv ℝ (B a q) 0)
    (h₂ : ∀ a q (X : E) b b', fderiv ℝ (fderiv ℝ (A a q)) 0 (Pi.single b X) (Pi.single b' X) =
      fderiv ℝ (fderiv ℝ (B a q)) 0 (Pi.single b X) (Pi.single b' X)) :
    HasVertexSymbolsAlong l c c' e e' B s₁ s₁' s₂ where
  vertex ν X := (hA.vertex ν X).congr (fun a q' q ↦ by
    rw [complexVertex_congr_fderiv _ _ (h₁ a q)]) fun _ _ ↦ rfl
  vertex' μ X := (hA.vertex' μ X).congr (fun a q' q ↦ by
    rw [complexVertex_congr_fderiv _ _ (h₁ a q)]) fun _ _ ↦ rfl
  vertex₂ μ ν X := (hA.vertex₂ μ ν X).congr (fun a q' q ↦ by
    simp only [complexVertex₂_apply, h₂ a q X]) fun _ _ ↦ rfl

end CongrSymbols

/-! ### The linear part of the bracket family -/

section Linear

variable {N : ℕ} {G : GaugeGroup N} (hG : G.LieInput)

/-- **The Hessian at `1` on the `𝔤`-valued forms is the stencil of `hessShift`, `hessCoeff`**:
`(𝐇(1) g)(μ, x) = Σ_q Σ_ν 𝐇_{q μ ν} g(ν, x + v_q)` (`hessLin_one_apply`, read through `val` and
`proj`). -/
theorem ofLp_levelHessian_one_apply [NeZero N] {n : ℕ} [NeZero n]
    (g : LieSpace.L2 hG (Fin 4 × Site n)) (μ : Fin 4) (x : Site n) :
    (levelHessian hG (1 : Config N n) g).ofLp (μ, x) =
      ∑ q, ∑ ν, hessCoeff q μ ν • g.ofLp (ν, x + fun i ↦ (hessShift q i : ZMod n)) := by
  simp only [levelHessian, LieSpace.compressForm1L2, LinearMap.comp_apply,
    LieSpace.ofLp_projForm1L2_apply, LinearMap.restrictScalars_apply, hessLin_one_apply,
    scalarStencilOp_apply, LieSpace.valForm1L2_apply]
  simp only [← map_smul, ← map_sum, LieSpace.proj_val]

/-- **Half the pointwise bracket** of the `𝔤`-valued `ℓ²` functions on a finite index type,
`j ↦ ½ ⁅j, ·⁆` (`LieSpace.lieL2`), as a continuous bilinear map: the bracket families
`b ↦ ½ ⁅J(e^{ib}), ·⁆` and `b ↦ ½ ⁅𝐇(1) b, ·⁆` are it applied to the current and to its part of
first order. -/
def _root_.CoreLean.GaugeGroup.LieSpace.halfLieL2 (ι : Type*) [Fintype ι] :
    LieSpace.L2 hG ι →L[ℝ] LieSpace.L2 hG ι →L[ℝ] LieSpace.L2 hG ι :=
  LinearMap.toContinuousLinearMap
    (LinearMap.toContinuousLinearMap.toLinearMap ∘ₗ ((2 : ℝ)⁻¹ • LieSpace.lieL2 hG ι))

theorem _root_.CoreLean.GaugeGroup.LieSpace.halfLieL2_apply {ι : Type*} [Fintype ι]
    (j : LieSpace.L2 hG ι) :
    LieSpace.halfLieL2 hG ι j =
      LinearMap.toContinuousLinearMap ((2 : ℝ)⁻¹ • LieSpace.lieL2 hG ι j) :=
  rfl

@[simp]
theorem _root_.CoreLean.GaugeGroup.LieSpace.ofLp_halfLieL2_apply_apply {ι : Type*} [Fintype ι]
    (j A : LieSpace.L2 hG ι) (i : ι) :
    (LieSpace.halfLieL2 hG ι j A).ofLp i = (2 : ℝ)⁻¹ • ⁅(j.ofLp i : LieSpace hG), A.ofLp i⁆ :=
  rfl

variable {K : ℕ} [NeZero K]

/-- **The linear part of the bracket family** (Supplement `S-prop:bare-polarisation`, Step 2:
"`J₁ = 𝐇₀ b`"): `b ↦ ½ ⁅𝐇(1) b, ·⁆` on the `1`-forms of a torus, the bracket with half the part
of first order of the current along `e^{ib}` (`hasFDerivAt_projForm1L2_current_expField_one`). -/
def bareCurrentBracketLin [NeZero N] :
    (Fin 4 × Site K → LieSpace hG) →L[ℝ]
      LieSpace.L2 hG (Fin 4 × Site K) →L[ℝ] LieSpace.L2 hG (Fin 4 × Site K) :=
  (LieSpace.halfLieL2 hG _).comp (LinearMap.toContinuousLinearMap
    (levelHessian hG (1 : Config N K) ∘ₗ
      (WithLp.linearEquiv 2 ℝ (Fin 4 × Site K → LieSpace hG)).symm.toLinearMap))

@[simp]
theorem ofLp_bareCurrentBracketLin_apply [NeZero N] (b : Fin 4 × Site K → LieSpace hG)
    (f : LieSpace.L2 hG (Fin 4 × Site K)) (c : Fin 4 × Site K) :
    (bareCurrentBracketLin hG b f).ofLp c =
      (2 : ℝ)⁻¹ • ⁅(levelHessian hG (1 : Config N K) (WithLp.toLp 2 b)).ofLp c, f.ofLp c⁆ := by
  simp [bareCurrentBracketLin]

/-- **The coefficients of the linear part as a bond-local stencil**: on the slots
`j = (q, ν)`, the bonds `(ν, x + v_q)`, the map `β ↦ ½ ⁅Σ_j 𝐇_{q μ ν} β_j, ·⁆` on the diagonal
`d' = d = μ` of the cell, and `0` off it. -/
def bareCurrentBracketCoeff (d' d : Fin 4 × Unit) :
    ((Option (Fin 4) × Option (Fin 4)) × Fin 4 → LieSpace hG) →L[ℝ]
      LieSpace hG →L[ℝ] LieSpace hG :=
  if d = d' then LinearMap.toContinuousLinearMap
    (LinearMap.toContinuousLinearMap.toLinearMap ∘ₗ ((2 : ℝ)⁻¹ •
      (LieModule.toEnd ℝ (LieSpace hG) (LieSpace hG) : LieSpace hG →ₗ[ℝ] Module.End ℝ _)) ∘ₗ
        ∑ j : (Option (Fin 4) × Option (Fin 4)) × Fin 4, hessCoeff j.1 d'.1 j.2 •
          LinearMap.proj (R := ℝ) (φ := fun _ ↦ LieSpace hG) j)
  else 0

theorem bareCurrentBracketCoeff_apply_apply (d' d : Fin 4 × Unit)
    (β : (Option (Fin 4) × Option (Fin 4)) × Fin 4 → LieSpace hG) (Y : LieSpace hG) :
    bareCurrentBracketCoeff hG d' d β Y =
      if d = d' then (2 : ℝ)⁻¹ • ⁅∑ j, hessCoeff j.1 d'.1 j.2 • β j, Y⁆ else 0 := by
  unfold bareCurrentBracketCoeff
  split_ifs <;> simp [sum_lie, smul_lie]

/-- **The linear part of the bracket family is a bond-local stencil** with no shift, the slots
`(ν, v_q)` of the stencil of `𝐇(1)`, and the coefficients `bareCurrentBracketCoeff`
(`ofLp_levelHessian_one_apply`). -/
theorem isBondLocalStencil_bareCurrentBracketLin [NeZero N] :
    IsBondLocalStencil ((AddAction.FundamentalChart.self (Site K)).prodSnd (Fin 4))
      ((AddAction.FundamentalChart.self (Site K)).prodSnd (Fin 4)) (fun _ : Unit ↦ 0)
      (fun j : (Option (Fin 4) × Option (Fin 4)) × Fin 4 ↦ j.2) (fun j ↦ hessShift j.1)
      (fun _ d' d β ↦ bareCurrentBracketCoeff hG d' d β) (bareCurrentBracketLin hG) := by
  rintro b f x ⟨μ, ⟨⟩⟩
  simp only [AddAction.FundamentalChart.prodSnd_equiv_apply,
    AddAction.FundamentalChart.self_equiv_apply, Pi.zero_apply, Int.cast_zero,
    Finset.univ_unique, Finset.sum_singleton, ofLp_bareCurrentBracketLin_apply,
    bareCurrentBracketCoeff_apply_apply, ofLp_levelHessian_one_apply, Fintype.sum_prod_type]
  simp [Prod.ext_iff, ← Pi.zero_def]

/-- The coefficients at the field `X 𝟙_j` of one slot: `½ 𝐇_{q μ ν} ⁅X, ·⁆` on the diagonal. -/
theorem coe_bareCurrentBracketCoeff_single (d' d : Fin 4 × Unit)
    (j : (Option (Fin 4) × Option (Fin 4)) × Fin 4) (X : LieSpace hG) :
    (bareCurrentBracketCoeff hG d' d (Pi.single j X) : LieSpace hG →ₗ[ℝ] LieSpace hG) =
      if d = d' then ((2 : ℝ)⁻¹ * hessCoeff j.1 d'.1 j.2) • LieAlgebra.ad ℝ (LieSpace hG) X
      else 0 := by
  ext Y
  rw [ContinuousLinearMap.coe_coe, bareCurrentBracketCoeff_apply_apply]
  split_ifs
  · simp [Pi.single_apply, smul_lie, mul_smul]
  · rfl

/-- **The symbol of first order of the linear part** (Supplement `S-prop:bare-polarisation`,
Step 2): at the plane wave `e_ν ψ_p ⊗ X` the vertex of `b ↦ ½ ⁅𝐇(1) b, ·⁆` has the symbol
`½ Σ_μ 𝐇₀(p)_{μν} ⁅X, ·⁆` on the component `μ`, `½ bondBracketSymbol (𝐇₀(p)) ν X`, whatever the
fibre `p'`: the stencil has no shift, and the slots `(ν', v_q)` carry the phases `e^{ip·v_q}` of
the scalar symbol `𝐇₀(p) = Σ_q e^{ip·v_q} 𝐇_q` (`scalarStencilSymbol`). -/
theorem bondStencilVertexSymbol_bareCurrentBracketCoeff (p' p : EuclideanSpace ℝ (Fin 4))
    (ν : Fin 4) (X : LieSpace hG) :
    bondStencilVertexSymbol (LieSpace.realForm hG) (LieSpace.realForm hG) (fun _ : Unit ↦ 0)
        (fun j : (Option (Fin 4) × Option (Fin 4)) × Fin 4 ↦ j.2) (fun j ↦ hessShift j.1)
        (fun _ d' d ↦ bareCurrentBracketCoeff hG d' d) p' p ν X =
      (2 : ℂ)⁻¹ • bondBracketSymbol hG (scalarStencilSymbol hessShift hessCoeff p) ν X := by
  refine LinearMap.ext fun u ↦ funext fun ⟨μ, ⟨⟩⟩ ↦ ?_
  simp only [bondStencilVertexSymbol, Finset.univ_unique, Finset.sum_singleton, Pi.zero_apply,
    Int.cast_zero, mul_zero, Finset.sum_const_zero, Complex.ofReal_zero, Complex.exp_zero,
    one_smul, cellOperator_apply, complexVertex_coe_clm, coe_bareCurrentBracketCoeff_single]
  rw [Fintype.sum_eq_single (μ, ()) fun d hd ↦ by simp only [hd, ↓reduceIte, map_zero]; simp]
  simp only [ite_true, map_smul, RealForm.extendHom_self, bondBracketSymbol, extendAd,
    LinearMap.smul_apply, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply,
    LinearMap.coe_single, Pi.smul_apply, Finset.sum_apply, Pi.single_apply, Prod.mk.injEq,
    and_true, smul_ite, smul_zero, Fintype.sum_prod_type, ite_mul, one_mul, zero_mul, ite_smul,
    zero_smul, Finset.sum_ite_eq', Finset.mem_univ, scalarStencilSymbol_apply,
    ← Complex.coe_smul, smul_smul, Finset.sum_smul, Finset.smul_sum]
  rw [Fintype.sum_eq_single μ fun μ' hμ' ↦ by simp [Ne.symm hμ']]
  refine Finset.sum_congr rfl fun q _ ↦ Finset.sum_congr rfl fun r _ ↦ ?_
  rw [ite_eq_left rfl]
  congr 1
  push_cast
  ring

/-- **The vertices of the linear part of the bracket family have the symbols
`bareCurrentBracketSymbols`** (Supplement `S-prop:bare-polarisation`, Step 2,
`S-eq:vertex-symbols`): it is a bond-local stencil with linear coefficients
(`isBondLocalStencil_bareCurrentBracketLin`, `hasVertexSymbols_of_isBondLocalStencil`), whose
symbol of first order is `½ bondBracketSymbol (𝐇₀(p))`
(`bondStencilVertexSymbol_bareCurrentBracketCoeff`) and of second order `0`. -/
theorem hasVertexSymbols_bareCurrentBracketLin [NeZero N]
    [TopologicalSpace (Module.End ℂ (Fin 4 × Unit → G.lieCSubmodule hG))]
    [IsModuleTopology ℂ (Module.End ℂ (Fin 4 × Unit → G.lieCSubmodule hG))] :
    HasVertexSymbols (fun K ↦ (AddAction.FundamentalChart.self (Site K)).prodSnd (Fin 4))
      (fun K ↦ (AddAction.FundamentalChart.self (Site K)).prodSnd (Fin 4))
      (fun K ↦ RealForm.piLp (fun _ : Fin 4 × Site K ↦ LieSpace.realForm hG) 2)
      (fun K ↦ RealForm.piLp (fun _ : Fin 4 × Site K ↦ LieSpace.realForm hG) 2)
      (fun K _ ↦ bareCurrentBracketLin hG (K := K)) (bareCurrentBracketSymbols hG).s₁
      (bareCurrentBracketSymbols hG).s₁' (bareCurrentBracketSymbols hG).s₂ := by
  have h := hasVertexSymbols_of_isBondLocalStencil (LieSpace.realForm hG) (LieSpace.realForm hG)
    (C := fun _ d' d ↦ bareCurrentBracketCoeff hG d' d)
    (fun K _ ↦ isBondLocalStencil_bareCurrentBracketLin hG)
    fun _ d' d ↦ (bareCurrentBracketCoeff hG d' d).contDiff.contDiffAt
  convert h using 1
  · funext p' p ν X
    rw [bondStencilVertexSymbol_bareCurrentBracketCoeff, bareCurrentBracketSymbols_s₁]
  · funext p' p μ X
    rw [bondStencilVertexSymbol_bareCurrentBracketCoeff, bareCurrentBracketSymbols_s₁']
  · funext p' p μ ν X
    simp only [bondStencilVertexSymbol₂, complexVertex₂_coe_clm, bareCurrentBracketSymbols_s₂]
    ext u d
    simp

end Linear

/-! ### The bracket family -/

section Bracket

variable {N : ℕ} {G : GaugeGroup N} (hG : G.LieInput) {K : ℕ} [NeZero K]

/-- **The bracket family `b ↦ ½ ⁅J(e^{ib}), ·⁆`** (Supplement `S-prop:bare-polarisation`, Step 2;
`S-eq:hessian-defect`): on the `1`-forms of a torus, half the bracket with the current
`J(e^{ib})` read on the `𝔤`-valued forms (`LieSpace.lieL2`).  It vanishes at `b = 0`
(`bareCurrentBracketFamily_zero`), and `𝐇 D` is its composite with `D + 2ι`
(`bareLevelHessianFamily_comp_bareCovariantDerivativeFamily_eq`). -/
def bareCurrentBracketFamily :
    (Fin 4 × Site K → LieSpace hG) →
      LieSpace.L2 hG (Fin 4 × Site K) →L[ℝ] LieSpace.L2 hG (Fin 4 × Site K) :=
  bareFamily hG fun U ↦
    (2 : ℝ)⁻¹ • LieSpace.lieL2 hG _ (LieSpace.projForm1L2 hG K (current 1 hG U))

/-- The bracket family is `½ ⁅·, ·⁆` (`LieSpace.halfLieL2`) applied to the real current
`π_𝔤 J(e^{ib})`. -/
theorem bareCurrentBracketFamily_apply (b : Fin 4 × Site K → LieSpace hG) :
    bareCurrentBracketFamily hG b =
      LieSpace.halfLieL2 hG _
        (LieSpace.projForm1L2 hG K (current 1 hG (expField hG 1 b).toConfig)) :=
  rfl

/-- **The bracket family vanishes at `b = 0`**: `J(1) = 0` (`current_one`). -/
theorem bareCurrentBracketFamily_zero :
    bareCurrentBracketFamily hG (0 : Fin 4 × Site K → LieSpace hG) = 0 := by
  rw [bareCurrentBracketFamily, bareFamily_zero, current_one, map_zero, map_zero, smul_zero,
    map_zero]

/-- **The bracket family is analytic at `b = 0`**: it is `½ ⁅·, ·⁆` applied to the real current,
which is analytic there (`analyticAt_current_expField`). -/
theorem analyticAt_bareCurrentBracketFamily :
    AnalyticAt ℝ (bareCurrentBracketFamily hG (K := K)) 0 :=
  ((LieSpace.halfLieL2 hG _).comp (LinearMap.toContinuousLinearMap
    (LieSpace.projForm1L2 hG K))).analyticAt _ |>.comp (analyticAt_current_expField 1 hG)

/-- **The derivative of the bracket family at `0` is its linear part** (Supplement
`S-prop:bare-polarisation`, Step 2: "`J₁ = 𝐇₀ b`"): the derivative of
`b ↦ ½ ⁅J(e^{ib}), ·⁆` at `b = 0` is `b ↦ ½ ⁅𝐇(1) b, ·⁆`
(`hasFDerivAt_projForm1L2_current_expField_one`). -/
theorem hasFDerivAt_bareCurrentBracketFamily_zero [NeZero N] :
    HasFDerivAt (bareCurrentBracketFamily hG (K := K)) (bareCurrentBracketLin hG) 0 :=
  (LieSpace.halfLieL2 hG (Fin 4 × Site K)).hasFDerivAt.comp _
    (hasFDerivAt_projForm1L2_current_expField_one hG (n := K))

/-- **The second derivative of the bracket family at `0` vanishes on two fields along one
direction**: it is the bracket with the second derivative of the current, which vanishes there
(`fderiv_fderiv_current_expField_smul_eq_zero`). -/
theorem fderiv_fderiv_bareCurrentBracketFamily_smul_eq_zero (X : LieSpace hG)
    (f f' : Fin 4 × Site K → ℝ) :
    fderiv ℝ (fderiv ℝ (bareCurrentBracketFamily hG (K := K))) 0 (fun c ↦ f c • X)
      (fun c ↦ f' c • X) = 0 := by
  have h := ((LieSpace.halfLieL2 hG _).comp (LinearMap.toContinuousLinearMap
    (LieSpace.projForm1L2 hG K))).fderiv_fderiv_comp_left_apply
      (f := fun b : Fin 4 × Site K → LieSpace hG ↦ current 1 hG (expField hG 1 b).toConfig)
      (analyticAt_current_expField 1 hG).contDiffAt (fun c ↦ f c • X) (fun c ↦ f' c • X)
  rw [fderiv_fderiv_current_expField_smul_eq_zero, map_zero] at h
  exact h

/-- **The vertices of the bracket family have the symbols `bareCurrentBracketSymbols`**
(Supplement `S-prop:bare-polarisation`, Step 2: "`J₁ = 𝐇₀ b`"; `S-eq:hessian-defect`,
`S-eq:vertex-symbols`; Core `lem:current-expansion`(i)): the vertices of `b ↦ ½ ⁅J(e^{ib}), ·⁆`
are those of its linear part `b ↦ ½ ⁅𝐇(1) b, ·⁆` (`HasVertexSymbolsAlong.congr_fderiv`), the two
families having the same derivative at `0` (`hasFDerivAt_bareCurrentBracketFamily_zero`) and
second derivatives `0` on the fields of one direction
(`fderiv_fderiv_bareCurrentBracketFamily_smul_eq_zero`); the symbols of the linear part are
`bareCurrentBracketSymbols` (`hasVertexSymbols_bareCurrentBracketLin`).

The vanishing of the second derivative on the fields of one direction is stronger than what the
Supplement uses, which discards the term of `J₂` after the fibre trace, since `Tr ad = 0`. -/
theorem hasVertexSymbols_bareCurrentBracketFamily [NeZero N]
    [TopologicalSpace (Module.End ℂ (Fin 4 × Unit → G.lieCSubmodule hG))]
    [IsModuleTopology ℂ (Module.End ℂ (Fin 4 × Unit → G.lieCSubmodule hG))] :
    HasVertexSymbols (fun K ↦ (AddAction.FundamentalChart.self (Site K)).prodSnd (Fin 4))
      (fun K ↦ (AddAction.FundamentalChart.self (Site K)).prodSnd (Fin 4))
      (fun K ↦ RealForm.piLp (fun _ : Fin 4 × Site K ↦ LieSpace.realForm hG) 2)
      (fun K ↦ RealForm.piLp (fun _ : Fin 4 × Site K ↦ LieSpace.realForm hG) 2)
      (fun K _ ↦ bareCurrentBracketFamily hG (K := K)) (bareCurrentBracketSymbols hG).s₁
      (bareCurrentBracketSymbols hG).s₁' (bareCurrentBracketSymbols hG).s₂ := by
  refine (hasVertexSymbols_bareCurrentBracketLin hG).congr_fderiv (fun K _ ↦ ?_)
    fun K _ X c c' ↦ ?_
  · rw [ContinuousLinearMap.fderiv, (hasFDerivAt_bareCurrentBracketFamily_zero hG (K := K)).fderiv]
  · have hc (d : Fin 4 × Site K) : (Pi.single d X : Fin 4 × Site K → LieSpace hG) =
        fun c ↦ (Pi.single d 1 : Fin 4 × Site K → ℝ) c • X := by
      funext c
      by_cases h : c = d
      · subst h
        simp
      · simp [h]
    have hL : fderiv ℝ (fderiv ℝ ⇑(bareCurrentBracketLin hG (K := K))) 0 = 0 := by
      rw [show fderiv ℝ ⇑(bareCurrentBracketLin hG (K := K)) = fun _ ↦ bareCurrentBracketLin hG
        from funext fun _ ↦ ContinuousLinearMap.fderiv _, fderiv_const_apply]
    rw [hL, hc, hc, fderiv_fderiv_bareCurrentBracketFamily_smul_eq_zero]
    rfl

end Bracket

end CoreLean.WilsonLoop
