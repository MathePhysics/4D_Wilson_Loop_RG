module

public import CoreLean.WilsonLoop.Core.TorusComparison
public import CoreLean.WilsonLoop.Core.ZeroCoupling

/-!
# The minimal configurations of a torus

The minimal configuration `U_p(W)` of a torus for a field `W` of the scale `p` (Core,
`Continuum Limit Drafts/BALABAN_CORE.tex`, `def:step-setting`(iii), `thm:minimiser`), the one of the
torus sequence `𝕋 = Ω_1 = ⋯ = Ω_p`, and the minimal configurations of its averages.

## Main definitions

* `CoreLean.WilsonLoop.GField.expChart`: the field `e^{iB}`, the data of Core `def:polarisation`.
* `CoreLean.WilsonLoop.torusBackground`: the minimal configuration `U_p(W)` of the torus for a
  field `W` of the scale `p` (the field itself at `p = 0`).

## Main statements

* `restrict_torusBackground_fieldAverage_mem_orbit`: the minimal configuration `U_j(M^j U_p(W))` of
  the averages of `U_p(W)` lies in the `𝒢_𝐁`-orbit of `U_p(W)` (Core `prop:comparison`(i),
  `thm:minimiser`(ii)).

## References

* Core `def:step-setting`, `thm:minimiser`, `prop:comparison`, `def:polarisation`.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

variable {N : ℕ}

open _root_.CoreLean.GaugeGroup

/-! ### The minimal configurations of the torus -/

/-- The field `e^{iB}` of a function `B` on the positive bonds with values in `𝔤`:
`(μ, x) ↦ e^{iB(μ, x)}`, the data `e^{iB}` of Core `def:polarisation` on one layer. -/
def GField.expChart {G : GaugeGroup N} {hG : G.LieInput} {n : ℕ}
    (B : Fin 4 × Site n → LieSpace hG) : GField G n :=
  fun μ x ↦ LieSpace.expChart (B (μ, x))

@[simp]
theorem GField.expChart_apply {G : GaugeGroup N} {hG : G.LieInput} {n : ℕ}
    (B : Fin 4 × Site n → LieSpace hG) (μ : Fin 4) (x : Site n) :
    GField.expChart B μ x = LieSpace.expChart (B (μ, x)) :=
  rfl

/-- The field `e^{iB}` of a transported field `B` is the transported field `e^{iB}`. -/
theorem GField.cast_expChart_comp_bondCastEquiv {G : GaugeGroup N} {hG : G.LieInput} {n n' : ℕ}
    (e : n = n') (B : Fin 4 × Site n' → LieSpace hG) :
    (GField.expChart (B ∘ Site.bondCastEquiv e)).cast e = GField.expChart B := by
  subst e
  rfl

section Torus

variable [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ} (hr : G.IsLogRadius r)
  (hG : G.LieInput) (S : Scales) (e : ℕ) (he : e ≤ S.mT) (R : ℕ) [NeZero R] (a₀v a₁v : ℝ)

/-- **The minimal configuration `U_p(W)` of the torus for a field `W` of the scale `p`** (Core,
`def:step-setting`(iii), `thm:minimiser`): the minimal configuration of the torus sequence
`𝕋 = Ω_1 = ⋯ = Ω_p` for the data `W` on the layer `p`, in the axial gauge of the mean rule,
with the numbers `a^v_0`, `a^v_1` of `thm:minimiser`; at `p = 0` the field itself (the background
of the terms of `ϱ₀`, as in `Label.background`). -/
def torusBackground (p : ℕ) (hp : p ≤ S.k) (W : GField G (S.cellNum p)) : GField G S.size :=
  if p = 0 then (Data.ofLayer p W).background
  else stepBackgroundField hr (DomainSeq.torus S e he R p hp) Finset.univ hG
    (TransportRule.mean S hr hG) a₀v a₁v (Data.ofLayer p W)

omit [NeZero N] [NeZero R] in
/-- At the scale `0`, `U_0(W)` is the field `W` itself. -/
theorem torusBackground_zero (hp : 0 ≤ S.k) (W : GField G (S.cellNum 0)) :
    torusBackground hr hG S e he R a₀v a₁v 0 hp W = W.cast S.cellNum_zero := by
  simp only [torusBackground, ↓reduceIte, Data.background, Data.ofLayer_same]

omit [NeZero N] [NeZero R] in
/-- At a scale `p ≥ 1`, `U_p(W)` is the minimiser of the torus sequence of the order `p`. -/
theorem torusBackground_of_ne_zero {p : ℕ} (hp : p ≤ S.k) (hp0 : p ≠ 0)
    (W : GField G (S.cellNum p)) :
    torusBackground hr hG S e he R a₀v a₁v p hp W =
      stepBackgroundField hr (DomainSeq.torus S e he R p hp) Finset.univ hG
        (TransportRule.mean S hr hG) a₀v a₁v (Data.ofLayer p W) := by
  simp only [torusBackground, hp0, ↓reduceIte]

omit [NeZero N] [NeZero R] in
/-- **`U_{n+1}(e^{iB})` is the moved minimiser at the trivial base** (`torusMovedMinimiser`). -/
theorem toConfig_torusBackground_expChart (n : ℕ) (hn : n + 1 ≤ S.k)
    (B : Fin 4 × Site (S.cellNum (n + 1)) → LieSpace hG) :
    (torusBackground hr hG S e he R a₀v a₁v (n + 1) hn (GField.expChart B)).toConfig =
      torusMovedMinimiser hr hG S e he R a₀v a₁v n hn B := by
  rw [torusBackground_of_ne_zero hr hG S e he R a₀v a₁v hn n.succ_ne_zero,
    torusMovedMinimiser_eq, Data.expLayer_eq_ofLayer]
  rfl

variable {hr hG S e he R a₀v a₁v} in
/-- **The minimal configuration of the averages of `U_p(W)` lies in the `𝒢_𝐁`-orbit of `U_p(W)`**
(Core `prop:comparison`(i) and `thm:minimiser`(ii); the argument of the Core in the proof of
`prop:r-local-terms`(i), `sec:term-pieces`): for a field `W` of the scale `p` whose data are
regular with a constant `0 ≤ ε ≤ a^v_1`, with `2 B₃ ε ≤ a^v_1`, `B₃ ε ≤ c₂` and `B₃ ≥ 0`, and for
every scale `1 ≤ j ≤ p`, the minimal configuration `U_j(M^j U_p(W))` of the averages of `U_p(W)`
lies in the orbit of `U_p(W)` under the gauge transformations `𝒢_𝐁` of the torus sequence of the
order `j`, when `thm:minimiser` holds for the torus sequences of the orders `p` and `j`
(`MinimalOrbit`): `restrict_stepBackgroundField_torus_fieldAverage_mem_orbit`. -/
theorem restrict_torusBackground_fieldAverage_mem_orbit (hRM : 2 * S.L ≤ R * S.L ^ e) {B₃ : ℝ}
    {p : ℕ} (hp : p ≤ S.k) {j : ℕ} (hjp : j ≤ p) (hj : 1 ≤ j)
    (Hp : MinimalOrbit hr (DomainSeq.torus S e he R p hp) Finset.univ hG a₀v a₁v B₃)
    (Hj : MinimalOrbit hr (DomainSeq.torus S e he R j (hjp.trans hp)) Finset.univ hG a₀v a₁v B₃)
    (hB₃ : 0 ≤ B₃) {ε : ℝ} (hε : 0 ≤ ε) (hεa : ε ≤ a₁v) (h2 : 2 * (B₃ * ε) ≤ a₁v)
    (hc : B₃ * ε ≤ regAvgSmallConst G r S.L) {W : GField G (S.cellNum p)}
    (hW : IsRegularData hr (DomainSeq.torus S e he R p hp) Finset.univ (Data.ofLayer p W) ε) :
    SupportField.restrict Finset.univ
        (torusBackground hr hG S e he R a₀v a₁v j (hjp.trans hp)
          (fieldAverage S hr j (hjp.trans hp) (torusBackground hr hG S e he R a₀v a₁v p hp W))) ∈
      MulAction.orbit ((DomainSeq.torus S e he R j (hjp.trans hp)).detGauges G)
        (SupportField.restrict Finset.univ (torusBackground hr hG S e he R a₀v a₁v p hp W)) := by
  rw [torusBackground_of_ne_zero hr hG S e he R a₀v a₁v _ (by omega : j ≠ 0),
    torusBackground_of_ne_zero hr hG S e he R a₀v a₁v _ (by omega : p ≠ 0)]
  exact restrict_stepBackgroundField_torus_fieldAverage_mem_orbit hRM Hp Hj hjp hB₃ hε hεa h2 hc hW

end Torus

end CoreLean.WilsonLoop
