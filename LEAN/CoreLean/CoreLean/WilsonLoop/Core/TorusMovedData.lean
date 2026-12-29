module

public import CoreLean.WilsonLoop.Core.TorusMovedBackground
public import CoreLean.WilsonLoop.Core.TorusRegularLevel

/-!
# The minimal configuration of the averages on the torus

A consequence of `thm:minimiser` (Core, `Continuum Limit Drafts/BALABAN_CORE.tex`) for the
minimal configurations `U_p(W)` of the torus (`torusBackground`): `U_p(W)` has the data `W`,
`M^p U_p(W) = W`, so that `U_p(W)` is the minimal configuration of its averages,
`U_p(M^p U_p(W)) = U_p(W)` (`def:minimal`, `thm:minimiser`(i)).  With the regularity of moved
data (`MinimiserConstants.exists_torusBackground_move_eq_gauge`, `thm:background-field`(iii))
this applies to the minimal configurations of the moved data `e^{iB}W`.

## Main statements

* `CoreLean.WilsonLoop.fieldAverage_torusBackground`,
  `CoreLean.WilsonLoop.torusAverageMinimiser_torusBackground`: `M^p U_p(W) = W` and
  `U_p(M^p U_p(W)) = U_p(W)` for data regular with `a^v_1`.

## References

* Core `def:minimal`, `thm:minimiser`(i).
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open _root_.CoreLean.GaugeGroup

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ}
  {hr : G.IsLogRadius r} {hG : G.LieInput} {L : ℕ}

section Average

variable {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R]

omit [NeZero N] in
/-- **`U_p(W)` has the data `W`** (Core, `def:minimal`, `thm:minimiser`(i)): if `thm:minimiser`
holds on the torus sequence of the order `p` and the data `W` are regular with `a^v_1 ≥ 0`, the
averages of `U_p(W)` are `W`: `U_p(W)` is minimal in `𝔘(a^v_0) ∩ 𝔙(W)`
(`isMinimal_torusBackground`). -/
theorem fieldAverage_torusBackground (hRM : 2 * S.L ≤ R * S.L ^ e) {a₀v a₁v B₃ : ℝ} {p : ℕ}
    (hp : p ≤ S.k)
    (H : MinimalOrbit hr (DomainSeq.torus S e he R p hp) Finset.univ hG a₀v a₁v B₃)
    (ha₁ : 0 ≤ a₁v) {W : GField G (S.cellNum p)}
    (hW : IsRegularData hr (DomainSeq.torus S e he R p hp) Finset.univ (Data.ofLayer p W) a₁v) :
    fieldAverage S hr p hp (torusBackground hr hG S e he R a₀v a₁v p hp W) = W := by
  have h := (DomainSeq.torus_mem_fieldsWithData_univ_iff hr).1
    (isMinimal_torusBackground hRM hp H ha₁ hW).1.2
  rwa [SupportField.extend_restrict_univ, Data.ofLayer_same] at h

omit [NeZero N] in
/-- **`U_p(W)` is the minimal configuration of its averages** (Core, `def:minimal`,
`thm:minimiser`(i)): `U_p(M^p U_p(W)) = U_p(W)` (`fieldAverage_torusBackground`). -/
theorem torusAverageMinimiser_torusBackground (hRM : 2 * S.L ≤ R * S.L ^ e) {a₀v a₁v B₃ : ℝ}
    {p : ℕ} (hp : p ≤ S.k)
    (H : MinimalOrbit hr (DomainSeq.torus S e he R p hp) Finset.univ hG a₀v a₁v B₃)
    (ha₁ : 0 ≤ a₁v) {W : GField G (S.cellNum p)}
    (hW : IsRegularData hr (DomainSeq.torus S e he R p hp) Finset.univ (Data.ofLayer p W) a₁v) :
    torusAverageMinimiser hr hG S e he R a₀v a₁v p hp
        (torusBackground hr hG S e he R a₀v a₁v p hp W) =
      torusBackground hr hG S e he R a₀v a₁v p hp W := by
  rw [torusAverageMinimiser, fieldAverage_torusBackground hRM hp H ha₁ hW]

end Average

end CoreLean.WilsonLoop
