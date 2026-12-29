module

public import CoreLean.WilsonLoop.Core.TopVertexSymbols

/-!
# Reading bounds for exact symbols on the tori

## Main statements

* `momentumDist_torusMomentum_add_zsmul_pos` gives regularity of the shifted lines.
* `IsVertexFamilyAlong.hasTopFibreBoundsAlong` reads the bounds on the tori.
* `HasTopFibreProductBoundAlong.mono` allows a common product bound.

## Implementation notes

The converse to passing the estimates of `S-eq:top-vertices` to the symbols is direct.
On a coset outside the multiples of the external label every shifted momentum is regular
and the fibres agree exactly with their symbols on sufficiently large tori.
-/

@[expose] public section

open Filter Representation

namespace CoreLean.WilsonLoop

/-- Outside the multiples of a label all integer shifts are off the periods. -/
theorem momentumDist_torusMomentum_add_zsmul_pos {ι : Type*} [Fintype ι] {K : ℕ} [NeZero K]
    {q q' : ι → ZMod K} (hq' : q' ∉ AddSubgroup.zmultiples q) (k : ℤ) :
    0 < momentumDist (torusMomentum q' + k • torusMomentum q) := by
  rw [momentumDist_pos_iff, ← sub_neg_eq_add, ← neg_smul,
    torusMomentum_sub_zsmul_mem_cubicLattice_iff]
  exact fun h ↦ hq' ⟨-k, h.symm⟩

attribute [local instance] AddAction.prodSnd

variable {D E V' : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup V'] [NormedSpace ℂ V'] [FiniteDimensional ℂ V'] [Fintype D]
  {α : Type*} {K : α → ℕ} [∀ a, NeZero (K a)] {Y V : α → Type*}
  [∀ a, AddAction (Site (K a)) (Y a)] [∀ a, NormedAddCommGroup (V a)]
  [∀ a, NormedSpace ℝ (V a)] {l : Filter α}
  {c : ∀ a, AddAction.FundamentalChart (Site (K a)) D (Y a)}
  {e : ∀ a, RealForm (V a) (Y a → V')}
  {A : ∀ a, Site (K a) → (Fin 4 × Site (K a) → E) → V a →L[ℝ] V a}
  {B C R : ℝ}

/-- A larger bound on the product works without changing either of the two factors. -/
theorem HasTopFibreProductBoundAlong.mono (h : HasTopFibreProductBoundAlong l c e A B)
    (hB : B ≤ R) : HasTopFibreProductBoundAlong l c e A R := by
  obtain ⟨b, c, hb, hc, hbc, h⟩ := h
  exact ⟨b, c, hb, hc, hbc.trans hB, h⟩

variable [TopologicalSpace (Module.End ℂ (D → V'))] [IsModuleTopology ℂ (Module.End ℂ (D → V'))]
  [∀ a, FiniteDimensional ℝ (V a)]
  {ρ : ∀ a, Representation ℝ (Multiplicative (Site (K a))) (V a)}
  {σ : VertexSymbols E D V' D V'}

/-- The propagator and vertex estimates on the regular set give the finite-volume
bounds of `S-prop:top-level` (b)–(d) with the same constants. -/
theorem IsVertexFamilyAlong.hasTopFibreBoundsAlong (h : IsVertexFamilyAlong l c c e e ρ ρ A σ)
    (hU : ∀ᶠ a in l, ∀ q, IsUnit (A a q 0)) (hs : ∀ q, 0 < momentumDist q → IsUnit (σ.f₀ q))
    (hi : ∀ q, 0 < momentumDist q →
      ‖LinearMap.toContinuousLinearMap (Ring.inverse (σ.f₀ q))‖ ≤ B * momentumDist q ^ (-2 : ℝ))
    (hv : ∀ q p, (q, p) ∈ torusSymbolRegularSet {-1, 0, 1} → σ.HasTopVertexBoundsAt C q p) :
    HasTopFibreBoundsAlong l c e A B C := by
  have reg {a : α} {q q' : Site (K a)} (hq : (2 : ℤ) • q ≠ 0)
      (hq' : q' ∉ AddSubgroup.zmultiples q) (k : ℤ) :
      (torusMomentum q' + k • torusMomentum q, torusMomentum q) ∈
        torusSymbolRegularSet {-1, 0, 1} := by
    refine ⟨momentumDist_torusMomentum_pos_iff.mpr (fun e ↦ hq (by rw [e, smul_zero])), ?_⟩
    intro i _
    simpa only [add_smul, add_assoc] using momentumDist_torusMomentum_add_zsmul_pos hq' (k + i)
  refine { toHasTopFibreVertexBoundsAlong := ⟨?_, ?_, ?_⟩, propagator := ?_ }
  · intro ν X
    filter_upwards [(h.hasVertexSymbols.vertex ν X).eventually_apply_torusMomentum]
      with a ha q hq q' hq'
    rw [← ha q q' ⟨fun e ↦ hq (by rw [e, smul_zero]), hq'⟩]
    exact (hv _ _ (by simpa using reg hq hq' 0)).vertex ν X
  · intro μ X
    filter_upwards [(h.hasVertexSymbols.vertex' μ X).eventually_apply_torusMomentum]
      with a ha q hq q' hq'
    rw [← ha q q' ⟨fun e ↦ hq (by rw [e, smul_zero]), hq'⟩]
    simpa using (hv _ _ (reg hq hq' (-1))).vertex' μ X
  · intro μ ν X
    filter_upwards [(h.hasVertexSymbols.vertex₂ μ ν X).eventually_apply_torusMomentum]
      with a ha q hq q' hq'
    rw [← ha q q' ⟨fun e ↦ hq (by rw [e, smul_zero]), hq'⟩]
    exact (hv _ _ (by simpa using reg hq hq' 0)).vertex₂ μ ν X
  · unfold HasTopFibrePropagatorBoundAlong
    have h₀ := h.isTorusSymbolAlong_blochFibre_extend_ringInverse_zero hU hs
    filter_upwards [h₀.eventually_apply_torusMomentum] with a ha q hq q' hq'
    rw [← ha q q' ⟨fun e ↦ hq (by rw [e, smul_zero]), hq'⟩]
    exact hi _ (by simpa using momentumDist_torusMomentum_add_zsmul_pos hq' 0)

end CoreLean.WilsonLoop
