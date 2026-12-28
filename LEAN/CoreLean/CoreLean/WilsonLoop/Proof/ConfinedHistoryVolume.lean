module

public import CoreLean.WilsonLoop.Core.ConnectedRefinement
public import CoreLean.WilsonLoop.Core.LabelComponents
public import CoreLean.WilsonLoop.Proof.HistoryVolume
public import CoreLean.WilsonLoop.Proof.StoppingTerms

/-!
# The attached weight of a component of a confined label

[WL] `eq:attached-weight` gives a component `X` of the region of large fields the weight
`ω_A(X) = e^{C_w P(X)}`, with the history volume `P(X) = ∑_n L⁴ |Z_n ∩ X|_n` of
`eq:history-quantities`.  In Lean the weight `Label.attachedWeight` collects the costs per cube of
side `M R_n`, with constants `C_{A,n}`, and `Label.attachedWeight_le_exp_mul_historyVolume` bounds
it by `e^{w P(X)}` if `C_{A,n} ≤ w L⁴ (M R_n)⁴`.  This file proves that for the constants
`C_{A,n} = w L⁴ (M R_n)⁴` the two weights are **equal** on the components of a label with confined
relic regions, so that a bound with the weights `e^{C_w P(X)}` of the source is a bound with the
weights of `StoppingTerms`.

The reason is that `Z_n` is a union of cubes of `𝗋_n` (`Label.ConfinedRelics.isUnion_r_Z`), and that
such a cube, which is a connected union of cubes of `π_n`, lies in one component of `Z_{ord}`: so
`Z_n ∩ X` is a union of cubes of `𝗋_n`, each with `(M R_n)⁴` points of `T^{(n)}`.

## Main statements

* `Label.ConfinedRelics.isUnion_r_Z_inter`: `Z_n ∩ X` is a union of cubes of `𝗋_n`.
* `Label.ConfinedRelics.rCubeCount_mul_eq_pointCount`: `#_n(Z_n ∩ X) (M R_n)⁴ = |Z_n ∩ X|_n`.
* `Label.ConfinedRelics.attachedWeight_eq_exp_mul_historyVolume`: `ω_A(X) = e^{w P(X)}`, and
  `StoppingTerms.attachedWeight_eq_exp_mul_historyVolume` for the terms at the stopping step.

## References

* [WL] `eq:history-quantities`, `eq:attached-weight`, `lem:term-bound`.
* Core `def:label` (the confined relic regions).
-/

@[expose] public section

open Finset

namespace CoreLean

namespace WilsonLoop

namespace CubeSystem

variable {C : CubeSystem}

/-- **A union of cubes of side `M R_n` contains `(M R_n)⁴` points of `T^{(n)}` per cube**:
`#_n(Y) (M R_n)⁴ = |Y|_n` (`rCubeCount_mul_le_pointCount` for general sets). -/
theorem rCubeCount_mul_eq_pointCount {n : ℕ} (hn : n ≤ C.k) {Y : Finset (Site C.size)}
    (hY : (C.r n hn).IsUnion Y) : C.rCubeCount n Y * (C.M * C.R n) ^ 4 = C.pointCount n Y := by
  rw [rCubeCount_of_le hn, Scales.pointCount_of_le hn, hY.card_pointsIn (cells_side_dvd_r hn),
    r_side, Scales.cells_side, Nat.mul_div_cancel _ (pow_pos C.L_pos n)]

end CubeSystem

namespace Label

variable {C : CubeSystem} {ord : ℕ} {ℓ : Label C ord}

/-- **A cube of `𝗋_n` in `Z_n` which meets a component of the region of large fields lies in it**,
`n ≤ ord`: it is a connected union of cubes of `π_n`. -/
theorem r_sites_subset_unionSites {X : Finset (C.pi ord ℓ.ord_le).Idx}
    (hX : X ∈ ℓ.largeComponents) {n : ℕ} (hn : n ≤ ord) {c : (C.r n (hn.trans ℓ.ord_le)).Idx}
    (hc : (C.r n (hn.trans ℓ.ord_le)).sites c ⊆ ℓ.Z n) {x : Site C.size}
    (hxc : x ∈ (C.r n (hn.trans ℓ.ord_le)).sites c)
    (hxX : x ∈ (C.pi ord ℓ.ord_le).unionSites X) :
    (C.r n (hn.trans ℓ.ord_le)).sites c ⊆ (C.pi ord ℓ.ord_le).unionSites X := by
  have hdvd := C.pi_side_dvd_r (hn.trans ℓ.ord_le)
  have hsites := CubeGrid.unionSites_refine hdvd {c}
  rw [CubeGrid.unionSites_singleton] at hsites
  have hconn := CubeGrid.IsConn.refine hdvd (Cubes.isConn_singleton c)
  intro y hy
  rw [← componentAt_eq_iff hX, ← (componentAt_eq_iff hX).2 hxX]
  exact componentAt_eq_of_isConn (C.pi_side_dvd_pi_of_le hn ℓ.ord_le) hconn
    (hsites.trans_subset (hc.trans (ℓ.Z_mono hn))) (hsites ▸ hy) (hsites ▸ hxc)

namespace ConfinedRelics

/-- **The trace of the region of large fields `Z_n` on a component is a union of cubes of `𝗋_n`**,
`1 ≤ n ≤ ord`, for a label with confined relic regions. -/
theorem isUnion_r_Z_inter (h : ℓ.ConfinedRelics) {X : Finset (C.pi ord ℓ.ord_le).Idx}
    (hX : X ∈ ℓ.largeComponents) {n : ℕ} (hn : n ≤ ord) (h1 : 1 ≤ n) :
    (C.r n (hn.trans ℓ.ord_le)).IsUnion (ℓ.Z n ∩ (C.pi ord ℓ.ord_le).unionSites X) := by
  intro x hx
  obtain ⟨hxZ, hxX⟩ := mem_inter.1 hx
  have hc := h.isUnion_r_Z hn h1 x hxZ
  exact subset_inter hc (r_sites_subset_unionSites hX hn hc (CubeGrid.mem_sites.2 rfl) hxX)

/-- **`#_n(Z_n ∩ X) (M R_n)⁴ = |Z_n ∩ X|_n`** for a component `X` of the region of large fields of a
label with confined relic regions and `n ≤ ord`; both sides vanish at `n = 0`, as `Z_0 = ∅`. -/
theorem rCubeCount_mul_eq_pointCount (h : ℓ.ConfinedRelics)
    {X : Finset (C.pi ord ℓ.ord_le).Idx} (hX : X ∈ ℓ.largeComponents) {n : ℕ} (hn : n ≤ ord) :
    C.rCubeCount n (ℓ.Z n ∩ (C.pi ord ℓ.ord_le).unionSites X) * (C.M * C.R n) ^ 4 =
      C.pointCount n (ℓ.Z n ∩ (C.pi ord ℓ.ord_le).unionSites X) := by
  rcases Nat.eq_zero_or_pos n with rfl | h1
  · simp
  · exact CubeSystem.rCubeCount_mul_eq_pointCount _ (h.isUnion_r_Z_inter hX hn h1)

/-- **`∑_n C_{A,n} #_n(Z_n ∩ X) = w P(X)` if `C_{A,n} = w L⁴ (M R_n)⁴`** for `n ≤ ord`, on a
component `X` of the region of large fields of a label with confined relic regions. -/
theorem attachedExponent_eq_mul_historyVolume (h : ℓ.ConfinedRelics)
    {X : Finset (C.pi ord ℓ.ord_le).Idx} (hX : X ∈ ℓ.largeComponents) {c : ℕ → ℝ} {w : ℝ}
    (hc : ∀ n ≤ ord, c n = w * (C.L ^ 4 * (C.M * C.R n) ^ 4)) :
    ℓ.attachedExponent c ((C.pi ord ℓ.ord_le).unionSites X) =
      w * ℓ.historyVolume ((C.pi ord ℓ.ord_le).unionSites X) := by
  rw [attachedExponent, historyVolume, Nat.cast_sum, mul_sum]
  refine sum_congr rfl fun n hn ↦ ?_
  have hn' := Nat.lt_succ_iff.1 (mem_range.1 hn)
  rw [hc n hn', ← h.rCubeCount_mul_eq_pointCount hX hn']
  push_cast
  ring

/-- **`ω_A(X) = e^{w P(X)}`** ([WL] `eq:attached-weight`, with `w = C_w`) if
`C_{A,n} = w L⁴ (M R_n)⁴` for `n ≤ ord`: the weight of the costs collected per cube of side `M R_n`
is the weight of the source, on every component of the region of large fields of a label with
confined relic regions. -/
theorem attachedWeight_eq_exp_mul_historyVolume (h : ℓ.ConfinedRelics)
    {X : Finset (C.pi ord ℓ.ord_le).Idx} (hX : X ∈ ℓ.largeComponents) {c : ℕ → ℝ} {w : ℝ}
    (hc : ∀ n ≤ ord, c n = w * (C.L ^ 4 * (C.M * C.R n) ^ 4)) :
    ℓ.attachedWeight c ((C.pi ord ℓ.ord_le).unionSites X) =
      Real.exp (w * ℓ.historyVolume ((C.pi ord ℓ.ord_le).unionSites X)) :=
  congrArg Real.exp (h.attachedExponent_eq_mul_historyVolume hX hc)

end ConfinedRelics

end Label

/-- **`ω_A(X) = e^{C_w P(X)}` for the terms at the stopping step** ([WL] `eq:attached-weight`), if
their costs are `C_{A,n} = C_w L⁴ (M R_n)⁴` for `n ≤ K'`. -/
theorem StoppingTerms.attachedWeight_eq_exp_mul_historyVolume {W : ℂ} {L K' : ℕ}
    (T : StoppingTerms W L K') {Cw : ℝ}
    (hc : ∀ n ≤ K', T.attachedConst n =
      Cw * (T.cubeSystem.L ^ 4 * (T.cubeSystem.M * T.cubeSystem.R n) ^ 4))
    (ℓ : T.expansion.Index) (X : T.Component ℓ) :
    T.attachedWeight ℓ X = Real.exp (Cw * T.historyVolume ℓ X) :=
  (T.confined ℓ).attachedWeight_eq_exp_mul_historyVolume X.2 hc

end WilsonLoop

end CoreLean
