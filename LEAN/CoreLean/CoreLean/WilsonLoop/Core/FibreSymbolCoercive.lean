module

public import CoreLean.WilsonLoop.Core.FibreSymbolUnique
public import CoreLean.WilsonLoop.Core.TorusFibreSymbol
public import CoreLean.WilsonLoop.ForMathlib.RepresentationTheory.BlochCoercive

/-!
# Symbols continuous on the whole torus, and the symbols of coercive operators

Supplement `S-sec:symbols` ("Symbols") and `S-lem:coercive-step`: "the forms `C^{(j)}(1)^{-1}` are
invertible on the whole torus by Lemma `S-lem:coercive-step`" (the proof of
`S-prop:one-loop-window`), and their inverses have bounded symbols.  A periodic fibre symbol
(`HasFibreSymbol`, `MomentumPeriodic`) is a symbol of the fibres on the labels of the tori, with
the singular set `S` of the labels, when it is continuous off `p ≡ 0` if `0 ∈ S`
(`HasFibreSymbol.isTorusSymbolAlong_of_continuousOn`); a continuous one has no singular point
(`HasFibreSymbol.isTorusSymbolAlong_of_continuous`, the singular set `∅`).

If the operators `T_m` of the real `ℓ²` fields of the tori are coercive uniformly in `m`,
`r ‖f‖² ≤ ⟪f, T_m f⟫`, and their complex extensions commute with the translations, then the fibres
of the extensions are coercive with the same constant
(`Representation.mul_re_sesqExtend_le_re_sesqExtend_blochFibre_extend`); coercivity is a closed
condition, so it passes to a continuous periodic symbol `s` of the extensions at every momentum
(`HasFibreSymbol.apply_mem_of_isClosed`):
`HasFibreSymbol.mul_re_sesqExtend_le_re_sesqExtend_apply`.  So `s(p)` is invertible at every
momentum, with `‖s(p)⁻¹‖ ≤ r⁻¹` (`RealForm.isUnit_of_mul_re_sesqExtend_le`,
`RealForm.sq_mul_re_sesqExtend_ringInverse_le`): this is how the symbol of the coercive form
`Γ(1)` of a step is invertible on the whole torus
(`ZeroCouplingSetting.exists_isTorusSymbolAlong_levelGammaOperator_zero`).  The symbol of the
inverses is then the inverse symbol (`HasFibreSymbol.ringInverse`, and for vertex families
`IsVertexFamilyAlong.isTorusSymbolAlong_blochFibre_extend_ringInverse_zero`).

## Main statements

* `HasFibreSymbol.isTorusSymbolAlong_of_continuousOn`: a periodic fibre symbol is a symbol on the
  labels, for any singular set.
* `HasFibreSymbol.isTorusSymbolAlong_of_continuous`: a continuous periodic fibre symbol is a
  symbol on the labels, with no singular point.
* `HasFibreSymbol.mul_re_sesqExtend_le_re_sesqExtend_apply`: the symbol of uniformly coercive
  operators is coercive at every momentum.

## References

* Supplement (`BALABAN_SUPPLEMENT.tex`) `S-sec:symbols` ("Symbols"), `S-lem:coercive-step`,
  the proof of `S-prop:one-loop-window`.
-/

@[expose] public section

open Filter Representation AddAction
open scoped Real RealInnerProductSpace

noncomputable section

namespace CoreLean.WilsonLoop

open EuclideanSpace

/-! ### Symbols with no singular point -/

section Continuous

variable {α : Type*} {l : Filter α} {d : ℕ} {K : α → ℕ} [∀ a, NeZero (K a)]
  {D D' V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  {X Y : α → Type*} [∀ a, AddAction (Fin d → ZMod (K a)) (X a)]
  [∀ a, AddAction (Fin d → ZMod (K a)) (Y a)]
  {c : ∀ a, FundamentalChart (Fin d → ZMod (K a)) D (X a)}
  {c' : ∀ a, FundamentalChart (Fin d → ZMod (K a)) D' (Y a)}

/-- **A periodic fibre symbol is a symbol on the labels**: if the fibres of `T_a` at the plane
waves are `s` at the momenta of the labels (`HasFibreSymbol`), with `s` periodic, then `s(p')` is
the symbol of their fibres at the plane waves of `q'`, with any set `S` of singular labels for
which `s` is continuous off `p' ≡ 0` when `0 ∈ S`, and everywhere when `0 ∉ S`: the regular set
of `S` lies in `{p' ≢ 0}` when `0 ∈ S` (the term `k = 0`). -/
theorem HasFibreSymbol.isTorusSymbolAlong_of_continuousOn
    [TopologicalSpace ((D → V) →ₗ[ℂ] (D' → W))] {T : ∀ a, (X a → V) →ₗ[ℂ] (Y a → W)}
    {s : EuclideanSpace ℝ (Fin d) → (D → V) →ₗ[ℂ] (D' → W)} (h : HasFibreSymbol l c c' T s)
    (hsp : MomentumPeriodic s) (S : Finset ℤ)
    (hs : ContinuousOn s {p | 0 ∈ S → 0 < momentumDist p}) :
    IsTorusSymbolAlong l K S (fun a q' _ ↦ blochFibre (c a) (c' a) (planeWave q') (T a))
      fun p' _ ↦ s p' where
  periodic_left ℓ hℓ p' _ := hsp.apply_add hℓ p'
  periodic_right _ _ _ _ := rfl
  continuousOn := hs.comp continuous_fst.continuousOn fun x hx h0 ↦ by
    simpa using hx.2 0 h0
  eventually_apply_torusMomentum := by
    filter_upwards [h] with a ha q q' _
    exact (ha q').symm

/-- **A continuous periodic fibre symbol is a symbol on the labels with no singular point**: it is
a fibre symbol (`HasFibreSymbol.isTorusFibreSymbolAlong`), hence a symbol with any singular
points. -/
theorem HasFibreSymbol.isTorusSymbolAlong_of_continuous
    [TopologicalSpace ((D → V) →ₗ[ℂ] (D' → W))] {T : ∀ a, (X a → V) →ₗ[ℂ] (Y a → W)}
    {s : EuclideanSpace ℝ (Fin d) → (D → V) →ₗ[ℂ] (D' → W)} (h : HasFibreSymbol l c c' T s)
    (hs : Continuous s) (hsp : MomentumPeriodic s) :
    IsTorusSymbolAlong l K ∅ (fun a q' _ ↦ blochFibre (c a) (c' a) (planeWave q') (T a))
      fun p' _ ↦ s p' :=
  (h.isTorusFibreSymbolAlong hs hsp).isTorusSymbolAlong ∅

end Continuous

/-! ### The symbols of coercive operators -/

section Coercive

variable {α : Type*} {l : Filter α} {d : ℕ} {K : α → ℕ} [∀ a, NeZero (K a)]
  {D E V : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [AddCommGroup V]
  [Module ℂ V] (e : RealForm E V)
  {X : α → Type*} [∀ a, Fintype (X a)] [∀ a, AddAction (Fin d → ZMod (K a)) (X a)]
  {c : ∀ a, FundamentalChart (Fin d → ZMod (K a)) D (X a)}
  [TopologicalSpace (Module.End ℂ (D → V))] [IsModuleTopology ℂ (Module.End ℂ (D → V))]
  {T : ∀ a, Module.End ℝ (PiLp 2 fun _ : X a ↦ E)}
  {s : EuclideanSpace ℝ (Fin d) → Module.End ℂ (D → V)}

/-- **The symbol of uniformly coercive operators is coercive at every momentum** (Supplement
`S-lem:coercive-step`; the proof of `S-prop:one-loop-window`: "the forms `C^{(j)}(1)^{-1}` are
invertible on the whole torus by Lemma `S-lem:coercive-step`"): if the
real operators `T_a` of `PiLp 2 (X_a → E)` are eventually coercive with the constant `r`,
`r ‖f‖² ≤ ⟪f, T_a f⟫`, their complex extensions commute with the translations, and these have the
continuous periodic symbol `s`, then `r b(v, v) ≤ Re b(s(p) v, v)` at every momentum `p` for the
extended inner product `b` of `PiLp 2 (D → E)`.  The fibres are coercive
(`Representation.mul_re_sesqExtend_le_re_sesqExtend_blochFibre_extend`), a closed condition which
passes to the symbol (`HasFibreSymbol.apply_mem_of_isClosed`). -/
theorem HasFibreSymbol.mul_re_sesqExtend_le_re_sesqExtend_apply [Fintype D] [l.NeBot]
    (hK : Tendsto K l atTop)
    (h : HasFibreSymbol l c c (fun a ↦ (RealForm.piLp (fun _ : X a ↦ e) 2).extend (T a)) s)
    (hs : Continuous s) (hsp : MomentumPeriodic s)
    (hT : ∀ᶠ a in l, (translation ℂ V (Fin d → ZMod (K a)) (X a)).IsIntertwiningMap
      (translation ℂ V (Fin d → ZMod (K a)) (X a))
      ((RealForm.piLp (fun _ : X a ↦ e) 2).extend (T a)))
    {r : ℝ} (hr : ∀ᶠ a in l, ∀ f, r * ‖f‖ ^ 2 ≤ ⟪f, T a f⟫) (p : EuclideanSpace ℝ (Fin d))
    (v : D → V) :
    r * ((RealForm.piLp (fun _ : D ↦ e) 2).sesqExtend (innerₗ (PiLp 2 fun _ : D ↦ E)) v v).re ≤
      ((RealForm.piLp (fun _ : D ↦ e) 2).sesqExtend (innerₗ (PiLp 2 fun _ : D ↦ E))
        (s p v) v).re := by
  set b := (RealForm.piLp (fun _ : D ↦ e) 2).sesqExtend (innerₗ (PiLp 2 fun _ : D ↦ E))
  -- the coercive operators of the cell, a closed set
  have hC : IsClosed {A : Module.End ℂ (D → V) | ∀ w, r * (b w w).re ≤ (b (A w) w).re} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun w ↦ isClosed_le continuous_const <| Complex.continuous_re.comp
      (IsModuleTopology.continuous_of_linearMap (b.flip w ∘ₗ LinearMap.applyₗ w))
  refine h.apply_mem_of_isClosed hK hs hsp hC ?_ p v
  filter_upwards [hT, hr] with a hTa hra q
  exact mul_re_sesqExtend_le_re_sesqExtend_blochFibre_extend (c a) e hTa hra _

end Coercive

end CoreLean.WilsonLoop
