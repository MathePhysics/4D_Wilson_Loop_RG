module

public import CoreLean.WilsonLoop.Core.VertexFamilyIntegrand
public import CoreLean.WilsonLoop.Core.VertexSymbolsOneLoopBounds
public import CoreLean.WilsonLoop.ForMathlib.Analysis.CStarAlgebra.Matrix.HilbertSchmidt

/-!
# The one-loop integrand of a vertex family as a sum of two one-loop symbols

The integrand `oneLoopSymbol s₀ s₁ s₁' s₂ (q, p)` of a one-loop integral has internal momenta `q`,
`q + p` and, through the vertices of second order, `q - p`.  In Supplement `S-prop:current-terms`(d)
"every integrand has degrees `(a, b)` at `(q, q + p)`": the terms with an internal line at `q - p`
are read at the shifted momentum, which does not change the sum over the momenta.  Here the
one-loop bounds of the vertices (`VertexSymbols.HasOneLoopDegree`) and of the propagator give the
two parts: the integrand is `ρ(q, p) + ρ'(q - p, p)`, with one-loop symbols `ρ`, `ρ'` singular at
`q` and `q + p` only, and with explicit constants.

## Main statements

* `IsOneLoopTorusSymbol.of_forall_apply`: a matrix whose entries are one-loop symbols.
* `VertexSymbols.HasOneLoopDegree.exists_oneLoopSymbol_eq_add`: **the split of the integrand**.
* `IsVertexFamilyAlong.exists_oneLoopFibreSymbol_blochFibreIntegrand_eq_add`: the split for the
  fibre summands of a vertex family on the tori, `ρ_χ + ρ'_{χ - ψ_q}` at the character `χ`.

## References

Supplement `S-prop:current-terms`(d), `S-eq:theta-trace`, `S-lem:one-loop-lipschitz`,
`S-sec:symbols` ("Symbols").
-/

@[expose] public section

open EuclideanSpace Filter Function Module Representation
open scoped Matrix.Norms.L2Operator Real

noncomputable section

namespace CoreLean.WilsonLoop

/-- **A matrix whose entries are one-loop symbols** is one, in the `L²` operator norm. -/
theorem IsOneLoopTorusSymbol.of_forall_apply {ι n : Type*} [Fintype ι] [Fintype n] [DecidableEq n]
    {D M : ℝ} {f : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι → Matrix n n ℂ} [Nonempty ι]
    (h : ∀ i j, IsOneLoopTorusSymbol D M fun q p ↦ f q p i j) :
    IsOneLoopTorusSymbol D (Fintype.card n ^ 3 * M) f := by
  rcases isEmpty_or_nonempty n with hn | ⟨⟨i₀⟩⟩
  · have : f = fun _ _ ↦ 0 := by
      funext q p
      exact Subsingleton.elim _ _
    rw [this]
    exact .zero (by simp)
  have hM := (h i₀ i₀).nonneg
  let L (i j : n) : ℂ →L[ℝ] Matrix n n ℂ :=
    ((Matrix.singleLinearMap ℝ i j : ℂ →ₗ[ℝ] Matrix n n ℂ)).toContinuousLinearMap
  have hL (i j : n) : ‖L i j‖ ≤ Fintype.card n :=
    (L i j).opNorm_le_bound (by positivity) fun z ↦
      Matrix.l2_opNorm_le_card_mul_of_norm_apply_le _ fun i' j' ↦ by
        change ‖Matrix.single i j z i' j'‖ ≤ ‖z‖
        rw [Matrix.single_apply]
        split_ifs <;> simp
  have hs := IsOneLoopTorusSymbol.finsetSum Finset.univ fun i _ ↦
    IsOneLoopTorusSymbol.finsetSum Finset.univ fun j _ ↦
      ((h i j).clm_comp (L i j)).mono (mul_le_mul_of_nonneg_right (hL i j) hM)
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hs
  convert hs using 1
  · ring
  · funext q p
    exact Matrix.matrix_eq_sum_single (f q p)

section Split

variable {E F V D : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] [AddCommGroup V]
  [Module ℂ V] [Fintype D] {e : RealForm F V}

/-- **The split of a one-loop integrand** (Supplement `S-prop:current-terms`(d)): if the vertices
have one-loop bounds with the degrees `w`, `κ` and the constant `M`, and the propagator `s₀` is a
singular factor of the degree `v ≥ 0` with the constant `K`, then the integrand is
`ρ(q, p) + ρ'(q - p, p)` with one-loop symbols `ρ`, `ρ'` of any total degree `d ≥ v + w + 2κ`,
`2v + 2w + 2κ`: `ρ` has the bubble and the vertices of second order with the intermediate momentum
`q + p`, and `ρ'` those with the intermediate momentum `q - p`. -/
theorem VertexSymbols.HasOneLoopDegree.exists_oneLoopSymbol_eq_add {s : VertexSymbols E D V D V}
    {w κ M v K d : ℝ} (hs : s.HasOneLoopDegree e e w κ M)
    {s₀ : EuclideanSpace ℝ (Fin 4) → Module.End ℂ (D → V)}
    (h₀ : IsSingularFactor v K fun q ↦ e.cellL e (s₀ q)) (hv : 0 ≤ v) (hd : v + w + 2 * κ ≤ d)
    (hd' : 2 * v + 2 * w + 2 * κ ≤ d) :
    ∃ ρ ρ' : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) → Matrix (Fin 4) (Fin 4) ℂ,
      IsOneLoopTorusSymbol d (64 * finrank ℂ (D → V) * (2 * K * M + 8 * K ^ 2 * M ^ 2)) ρ ∧
      IsOneLoopTorusSymbol d (64 * finrank ℂ (D → V) * (2 * K * M + 8 * K ^ 2 * M ^ 2)) ρ' ∧
      ∀ q p, oneLoopSymbol s₀ s.s₁ s.s₁' s.s₂ q p = ρ q p + ρ' (q - p) p := by
  have hK := h₀.nonneg
  have hM := hs.nonneg
  have hC : 0 ≤ K ^ 2 * M ^ 2 := by positivity
  have hC' : 0 ≤ (finrank ℂ (D → V) : ℝ) * (2 * K * M + 8 * K ^ 2 * M ^ 2) := by positivity
  have hX (i) : ‖stdOrthonormalBasis ℝ E i‖ ≤ 1 := ((stdOrthonormalBasis ℝ E).orthonormal.1 i).le
  choose a b ha hb hab using fun μ ν i ↦ hs.second_order μ ν (stdOrthonormalBasis ℝ E i) (hX i)
  let τ (μ ν : Fin 4) (i : Fin (finrank ℝ E)) (q p : EuclideanSpace ℝ (Fin 4)) :
      Module.End ℂ (D → V) := s₀ q ∘ₗ (e.cellL e).symm (a μ ν i q p) -
    s₀ q ∘ₗ s.s₁' (q + p) p μ (stdOrthonormalBasis ℝ E i) ∘ₗ s₀ (q + p) ∘ₗ
      s.s₁ q p ν (stdOrthonormalBasis ℝ E i)
  let τ' (μ ν : Fin 4) (i : Fin (finrank ℝ E)) (q p : EuclideanSpace ℝ (Fin 4)) :
      Module.End ℂ (D → V) := s₀ (q + p) ∘ₗ (e.cellL e).symm (b μ ν i q p)
  have hτ (μ ν i) : IsOneLoopTorusSymbol d (2 * K * M + 8 * K ^ 2 * M ^ 2)
      fun q p ↦ e.cellL e (τ μ ν i q p) := by
    have h := ((h₀.internal hv).comp (ha μ ν i)).mono_degree (D' := d) (by linarith)
    have h' := ((h₀.internal hv).comp ((hs.first_order' μ _ (hX i)).comp
      ((h₀.shifted hv).comp (hs.first_order ν _ (hX i))))).mono_degree (D' := d) (by linarith)
    simp only [τ, map_sub, RealForm.cellL_comp e e e, LinearEquiv.apply_symm_apply]
    exact (h.sub h').mono (by linarith)
  have hτ' (μ ν i) : IsOneLoopTorusSymbol d (2 * K * M + 8 * K ^ 2 * M ^ 2)
      fun q p ↦ e.cellL e (τ' μ ν i q p) := by
    have h := ((h₀.shifted hv).comp (hb μ ν i)).mono_degree (D' := d) (by linarith)
    simp only [τ', RealForm.cellL_comp e e e, LinearEquiv.apply_symm_apply]
    exact h.mono (by linarith)
  have h64 (x y : ℝ) : (Fintype.card (Fin 4) : ℝ) ^ 3 * (x * y) = 64 * x * y := by
    norm_num [mul_assoc]
  rw [← h64]
  refine ⟨_, _, .of_forall_apply (f := fun q p ↦ .of fun μ ν ↦ (finrank ℝ E : ℂ)⁻¹ *
      ∑ i, LinearMap.trace ℂ (D → V) (τ μ ν i q p)) fun μ ν ↦ .mean hC' fun i ↦ .trace e (hτ μ ν i),
    .of_forall_apply (f := fun q p ↦ .of fun μ ν ↦ (finrank ℝ E : ℂ)⁻¹ *
      ∑ i, LinearMap.trace ℂ (D → V) (τ' μ ν i q p)) fun μ ν ↦ .mean hC' fun i ↦
        .trace e (hτ' μ ν i), fun q p ↦ ?_⟩
  ext μ ν
  have hsym (i) : s.s₂ q p μ ν (stdOrthonormalBasis ℝ E i) =
      (e.cellL e).symm (a μ ν i q p) + (e.cellL e).symm (b μ ν i (q - p) p) := by
    rw [← map_add, ← hab, LinearEquiv.symm_apply_apply]
  simp only [oneLoopSymbol, Matrix.of_apply, Matrix.add_apply, ← mul_add, ← Finset.sum_add_distrib]
  refine congrArg _ (Finset.sum_congr rfl fun i _ ↦ ?_)
  simp only [τ, τ', hsym, sub_add_cancel, map_sub, Module.End.mul_eq_comp, LinearMap.comp_add,
    map_add, LinearMap.comp_assoc]
  ring

end Split

section Family

attribute [local instance] AddAction.prodSnd

variable {D E F V' : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [AddCommGroup V'] [Module ℂ V'] [FiniteDimensional ℂ V'] [Fintype D]
  [TopologicalSpace (Module.End ℂ (D → V'))] [IsModuleTopology ℂ (Module.End ℂ (D → V'))]
  {α : Type*} {l : Filter α} {K : α → ℕ} [∀ a, NeZero (K a)] {Y V : α → Type*}
  [∀ a, AddAction (Site (K a)) (Y a)] [∀ a, Finite (Y a)] [∀ a, NormedAddCommGroup (V a)]
  [∀ a, InnerProductSpace ℝ (V a)] [∀ a, FiniteDimensional ℝ (V a)]
  {c : ∀ a, AddAction.FundamentalChart (Site (K a)) D (Y a)}
  {e : ∀ a, RealForm (V a) (Y a → V')}
  {ρ : ∀ a, Representation ℝ (Multiplicative (Site (K a))) (V a)}
  {A : ∀ a, Site (K a) → (Fin 4 × Site (K a) → E) → V a →L[ℝ] V a}
  {s : VertexSymbols E D V' D V'} {e₀ : RealForm F V'}

/-- **The fibre summands of a one-loop trace as two one-loop fibre symbols** (Supplement
`S-prop:current-terms`(d), `S-eq:theta-trace`): let `A` be a vertex family whose symbols have
one-loop bounds with the degrees `w`, `κ` and the constant `M`, and let the propagators `b` commute
with the translations and have a symbol `s₀`, a singular factor of the degree `v ≥ 0` with the
constant `M₀`.  Then there are one-loop fibre symbols `τ`, `τ'` of any total degree
`d ≥ v + w + 2κ`, `2v + 2w + 2κ`, with a constant which depends on `M₀`, `M` and the dimension of
the cell only, such that on the large tori the summand at the character `χ ∉ ℤψ_q` is
`τ_χ + τ'_{χ - ψ_q}`. -/
theorem IsVertexFamilyAlong.exists_oneLoopFibreSymbol_blochFibreIntegrand_eq_add
    (h : IsVertexFamilyAlong l c c e e ρ ρ A s) {w κ M v M₀ d : ℝ}
    (hs : s.HasOneLoopDegree e₀ e₀ w κ M) {b : ∀ a, Site (K a) → V a →L[ℝ] V a}
    (hb : ∀ᶠ a in l, ∀ q, (ρ a).IsIntertwiningMap (ρ a) (b a q : V a →ₗ[ℝ] V a))
    {s₀ : EuclideanSpace ℝ (Fin 4) → Module.End ℂ (D → V')}
    (h₀ : IsTorusSymbolAlong l K {0} (fun a q' q ↦
      blochFibre (c a) (c a) (planeWave q') ((e a).extend (b a q : V a →ₗ[ℝ] V a)))
        fun p' _ ↦ s₀ p')
    (hs₀ : IsSingularFactor v M₀ fun q ↦ e₀.cellL e₀ (s₀ q)) (hv : 0 ≤ v)
    (hd : v + w + 2 * κ ≤ d) (hd' : 2 * v + 2 * w + 2 * κ ≤ d) :
    ∃ τ τ' : OneLoopFibreSymbol l K 4 (Matrix (Fin 4) (Fin 4) ℂ) d
        (64 * finrank ℂ (D → V') * (2 * M₀ * M + 8 * M₀ ^ 2 * M ^ 2)),
      ∀ᶠ a in l, ∀ q : Site (K a), q ≠ 0 → ∀ χ ∉ AddSubgroup.zmultiples (planeWave q),
        blochFibreIntegrand (translation ℂ V' (Site (K a)) (Y a)) (e a) (b a q) (A a q) q χ =
          τ.fibre a q χ + τ'.fibre a q (χ - planeWave q) := by
  obtain ⟨ρ, ρ', hρ, hρ', heq⟩ := hs.exists_oneLoopSymbol_eq_add hs₀ hv hd hd'
  refine ⟨hρ.fibreSymbol l K, hρ'.fibreSymbol l K, ?_⟩
  filter_upwards [(h.isTorusSymbolAlong_blochFibreIntegrand hb h₀).eventually_apply_torusMomentum]
    with a ha q hq χ hχ
  obtain ⟨q', rfl⟩ := planeWaveAddEquiv.surjective χ
  rw [planeWaveAddEquiv_apply] at hχ ⊢
  rw [hρ.fibreSymbol_fibre_planeWave, hρ'.fibreSymbol_fibre_sub, ← heq]
  exact (ha q q' ⟨hq, fun h ↦ hχ (planeWave_mem_zmultiples_iff.2 h)⟩).symm

end Family

end CoreLean.WilsonLoop
