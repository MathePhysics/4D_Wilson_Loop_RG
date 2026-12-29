module

public import CoreLean.WilsonLoop.Core.OneLoopVertexFamily

/-!
# The bounds of a vertex family depend only on its germs at zero

## Main statements

* `IsVertexFamilyAlong.congr_of_eventuallyEq`, `IsOneLoopVertexFamily.congr_of_eventuallyEq`: a
  vertex family may be replaced by one which agrees with it near the field `0` on each large torus,
  the neighbourhood depending on the torus and the momentum.

## References

* Supplement `S-eq:vertex-symbols`, `S-prop:current-terms`(d).
-/

@[expose] public section

open Filter Representation AddAction Topology

namespace CoreLean.WilsonLoop

attribute [local instance] AddAction.prodSnd

section Vertex

variable {D D' E V' W' : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [AddCommGroup V'] [Module ℂ V'] [AddCommGroup W'] [Module ℂ W']
  [TopologicalSpace ((D → V') →ₗ[ℂ] (D' → W'))] {α : Type*} {l : Filter α} {K : α → ℕ}
  [∀ a, NeZero (K a)] {Y Y' V W : α → Type*} [∀ a, AddAction (Site (K a)) (Y a)]
  [∀ a, AddAction (Site (K a)) (Y' a)] [∀ a, NormedAddCommGroup (V a)] [∀ a, NormedSpace ℝ (V a)]
  [∀ a, NormedAddCommGroup (W a)] [∀ a, NormedSpace ℝ (W a)]
  {c : ∀ a, FundamentalChart (Site (K a)) D (Y a)}
  {c' : ∀ a, FundamentalChart (Site (K a)) D' (Y' a)}
  {e : ∀ a, RealForm (V a) (Y a → V')} {e' : ∀ a, RealForm (W a) (Y' a → W')}
  {ρ : ∀ a, Representation ℝ (Multiplicative (Site (K a))) (V a)}
  {σ : ∀ a, Representation ℝ (Multiplicative (Site (K a))) (W a)}
  {A B : ∀ a, Site (K a) → (Fin 4 × Site (K a) → E) → V a →L[ℝ] W a}
  {s : VertexSymbols E D V' D' W'}

/-- **The data of a vertex family depend only on the germs at zero** (Supplement
`S-eq:vertex-symbols`): the translates of a field near zero are near zero as well. -/
theorem IsVertexFamilyAlong.congr_of_eventuallyEq
    (h : IsVertexFamilyAlong l c c' e e' ρ σ A s) (he : ∀ᶠ a in l, ∀ q, A a q =ᶠ[𝓝 0] B a q) :
    IsVertexFamilyAlong l c c' e e' ρ σ B s where
  isComplexification_left := h.isComplexification_left
  isComplexification_right := h.isComplexification_right
  isCovariantNear := by
    filter_upwards [h.isCovariantNear, he] with a ha heq q g
    have ht : Tendsto (translation ℝ E (Site (K a)) (Fin 4 × Site (K a)) g) (𝓝 0) (𝓝 0) := by
      have hc : Continuous (translation ℝ E (Site (K a)) (Fin 4 × Site (K a)) g) :=
        continuous_pi fun b ↦ continuous_apply _
      simpa using hc.tendsto 0
    filter_upwards [ha q g, heq q, ht.eventually (heq q)] with z hz h₀ h₁
    rw [← h₁, ← h₀, hz]
  contDiffAt := (h.contDiffAt.and he).mono fun _ ha q ↦
    (ha.1 q).congr_of_eventuallyEq (ha.2 q).symm
  symbol_zero := h.symbol_zero.congr'
    (he.mono fun a ha _ q _ ↦ by rw [(ha q).eq_of_nhds]) fun _ _ ↦ rfl
  hasVertexSymbols :=
    { vertex := fun ν X ↦ (h.hasVertexSymbols.vertex ν X).congr' (he.mono fun a ha _ q ↦ by
        rw [complexVertex, complexVertex, (ha q).fderiv_eq]) fun _ _ ↦ rfl
      vertex' := fun μ X ↦ (h.hasVertexSymbols.vertex' μ X).congr' (he.mono fun a ha _ q ↦ by
        rw [complexVertex, complexVertex, (ha q).fderiv_eq]) fun _ _ ↦ rfl
      vertex₂ := fun μ ν X ↦ (h.hasVertexSymbols.vertex₂ μ ν X).congr' (he.mono fun a ha _ q ↦ by
        rw [complexVertex₂, complexVertex₂, (ha q).fderiv.fderiv_eq]) fun _ _ ↦ rfl }

end Vertex

open scoped LinearMap.ModuleTopology

/-- **The bounds of a vertex family depend only on the germs at zero.** -/
theorem IsOneLoopVertexFamily.congr_of_eventuallyEq {D D' E E₀ E₀' V₀ V₀' : Type*} [Fintype D]
    [Fintype D'] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup E₀] [InnerProductSpace ℝ E₀] [FiniteDimensional ℝ E₀]
    [NormedAddCommGroup E₀'] [InnerProductSpace ℝ E₀'] [AddCommGroup V₀] [Module ℂ V₀]
    [AddCommGroup V₀'] [Module ℂ V₀'] {α : Type*} {l : Filter α} {K : α → ℕ} [∀ a, NeZero (K a)]
    {Y Y' : α → Type*} [∀ a, Fintype (Y a)] [∀ a, Fintype (Y' a)]
    [∀ a, AddAction (Site (K a)) (Y a)] [∀ a, AddAction (Site (K a)) (Y' a)]
    {c : ∀ a, FundamentalChart (Site (K a)) D (Y a)}
    {c' : ∀ a, FundamentalChart (Site (K a)) D' (Y' a)}
    {e₀ : RealForm E₀ V₀} {e₀' : RealForm E₀' V₀'}
    {ρ : ∀ a, Representation ℝ (Multiplicative (Site (K a))) (PiLp 2 fun _ : Y a ↦ E₀)}
    {σ : ∀ a, Representation ℝ (Multiplicative (Site (K a))) (PiLp 2 fun _ : Y' a ↦ E₀')}
    {A B : ∀ a, Site (K a) → (Fin 4 × Site (K a) → E) →
      PiLp 2 (fun _ : Y a ↦ E₀) →L[ℝ] PiLp 2 fun _ : Y' a ↦ E₀'} {w κ M : ℝ}
    (h : IsOneLoopVertexFamily l c c' e₀ e₀' ρ σ A w κ M)
    (he : ∀ᶠ a in l, ∀ q, A a q =ᶠ[𝓝 0] B a q) :
    IsOneLoopVertexFamily l c c' e₀ e₀' ρ σ B w κ M :=
  h.imp fun _ hs ↦ ⟨hs.1.congr_of_eventuallyEq he, hs.2⟩

end CoreLean.WilsonLoop
