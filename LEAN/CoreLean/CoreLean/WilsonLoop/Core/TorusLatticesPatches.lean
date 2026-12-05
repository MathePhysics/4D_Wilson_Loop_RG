import CoreLean.SequenceIndex
import CoreLean.WilsonLoop.Lattice.ConfigCast

/-!
# Additions to upstream's lattices of the continuum torus

Lemmas in upstream's namespaces `CoreLean.Lattices` (`CoreLean/LatticesTorus.lean`,
`CoreLean/SequencesTorus.lean`) and `CoreLean.SequenceIndex` (`CoreLean/SequenceIndex.lean`)
which upstream does not state and which our bridges to upstream's sequences of domains
(`Core/SeqDomBridge.lean`) and layer bonds (`Core/LayerBondBridge.lean`) use.  They are kept
together so that they can be offered upstream.  The file depends on our folder only through
`Lattice/ConfigCast.lean` (the transport `CoreLean.Site.cast` of a site along an equality of
sizes), itself an addition to upstream's namespaces.

## Main results

* `CoreLean.Lattices.le_setDist`: a lower bound of the distances of the points of two nonempty
  sets bounds their distance `setDist`.
* `CoreLean.Lattices.sp_eq_natCast_mul_eta`, `CoreLean.Lattices.natCast_pow_mul_sp`: the spacings
  `a_j = L^j a₀` as natural multiples of `a₀` and of each other (Core, `def:lattices`).
* `CoreLean.Lattices.emb_cast`: the point of the torus of a site does not move under
  `CoreLean.Site.cast`.
* `CoreLean.Lattices.coe_val_mul_eta`: the coordinate `u a₀` of a residue `u` modulo `N` is
  `t a₀` for any integer representative `t` of `u`.
* `CoreLean.SequenceIndex.step_eq_single`: upstream's step `a_j e_μ` is `Pi.single μ a_j`.
-/

noncomputable section

namespace CoreLean

open Lattices

namespace Lattices

variable {p : ℝ}

/-- A lower bound of the distances of the points of two nonempty sets bounds their distance
`setDist`. -/
theorem le_setDist {A B : Set (Tor p)} (hA : A.Nonempty) (hB : B.Nonempty) {d : ℝ}
    (h : ∀ x ∈ A, ∀ y ∈ B, d ≤ dist x y) : d ≤ setDist A B := by
  obtain ⟨x, hx⟩ := hA
  obtain ⟨y, hy⟩ := hB
  refine le_csInf ⟨_, x, hx, y, hy, rfl⟩ ?_
  rintro _ ⟨x, hx, y, hy, rfl⟩
  exact h x hx y hy

/-- The spacing `a_j = L^j a₀` as a natural multiple of `a₀`. -/
theorem sp_eq_natCast_mul_eta (L k j : ℕ) : sp L k j = ((L ^ j : ℕ) : ℝ) * eta L k := by
  rw [sp, Nat.cast_pow]

/-- `L^a a_j = a_{a + j}`: the additive form of upstream's `CoreLean.Lattices.sp_sub`. -/
theorem natCast_pow_mul_sp (L k a j : ℕ) : ((L ^ a : ℕ) : ℝ) * sp L k j = sp L k (a + j) := by
  rw [sp, sp, Nat.cast_pow, pow_add, mul_assoc]

/-- The point of the torus of a site does not change under the transport of the site along an
equality of sizes. -/
theorem emb_cast {N N' : ℕ} [NeZero N] [NeZero N'] (h : N = N') (L k m : ℕ) (x : Site N) :
    emb L k m (x.cast h) = emb L k m x := by
  subst h
  rfl

/-- The coordinate `u a₀` of the torus of a residue `u` modulo `N = ℓ_𝕋 / a₀` is `t a₀` for any
integer representative `t` of `u`. -/
theorem coe_val_mul_eta {N L k m : ℕ} [NeZero N] (hL : 0 < L) (hN : N = 2 * L ^ (m + k))
    {u : ZMod N} {t : ℤ} (ht : (t : ZMod N) = u) :
    (((u.val : ℝ) * eta L k : ℝ) : AddCircle (ellT L m)) =
      (((t : ℝ) * eta L k : ℝ) : AddCircle (ellT L m)) := by
  rw [← sub_eq_zero, ← AddCircle.coe_sub, ← sub_mul]
  have e : (u.val : ℝ) - t = ((u.val - t : ℤ) : ℝ) := by push_cast; ring
  rw [e, coe_mul_eq_zero_iff (eta_pos hL) (ellT_eq_N hL hN), ← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  rw [ht, ZMod.natCast_zmod_val, sub_self]

end Lattices

namespace SequenceIndex

/-- Upstream's step `a_j e_μ` is `Pi.single μ a_j`. -/
theorem step_eq_single (S : SeqDom) (j : ℕ) (μ : Fin 4) :
    step S j μ = Pi.single μ ((sp S.L S.k j : ℝ) : AddCircle (ellT S.L S.mT)) := by
  funext ν
  simp [step, Pi.single_apply]

end SequenceIndex

end CoreLean
