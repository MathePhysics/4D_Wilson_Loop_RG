module

public import CoreLean.SS7c
public import CoreLean.WilsonLoop.Core.PairFamilies
public import CoreLean.WilsonLoop.Core.RegularRealPoints

/-!
# The lemma of Schwarz on an affine line of pairs

A function which is holomorphic and bounded by `𝖬` on a set of pairs changes by at most `2η𝖬`
between the points `w = 0` and `w = 1` of a holomorphic disc `η|w| < 1` of the set. For the affine
line `w ↦ (𝐔, 𝐉 + w𝐝)` in the space `𝔘^c_j(X; α₀, α₁)` and a function invariant under the gauge
transformations with values in `G`, the point at `w = 1` may be replaced by its gauge transform.
This is the comparison of Supplement `lem:regular-real-points`(iv).

## Main statements

* `HolomorphicOnSet.norm_sub_le_of_mapsTo`: the bound along a holomorphic disc in a set.
* `HolomorphicOnSet.norm_sub_le_of_affine_pair`: the bound on an affine line of pairs, up to a
  gauge transformation.
* `HolomorphicOnSet.norm_sub_le_of_affine_pair_regularDisc`: the same with the radius
  `w_j = (a_j/a₀)^{β_Δ}/(C_cb α₁)` of the source.

## Implementation notes

* The disc is written `η|w| < 1`, which is the plane for `η = 0`; the bound then is Liouville's
  theorem.
* The pairs of the line are a hypothesis: that they lie in the space for `|w| < w_j` is
  `lem:regular-real-points`(iii), which bounds the forms of the line and is not proved here.
* The values lie in any complex normed space; the source asks for a finite dimension.

## References

Supplement `lem:regular-real-points`(iii), (iv), `eq:regular-conditions`. Core `def:pair-space`,
the paragraph before `def:pair-families`.
-/

public section

open Set
open scoped Matrix.Norms.L2Operator

namespace CoreLean.WilsonLoop

/-! ### Holomorphic discs in a set -/

section General

variable {P E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F]
  [NormedSpace ℂ F] {e : P → E} {M D : Set P} {f : P → F}

/-- **The lemma of Schwarz along a holomorphic disc in `D ∩ M`**: if `f` is holomorphic on `D` and
bounded there by `B`, and `φ` maps the disc `η|w| < 1`, `0 ≤ η < 1`, holomorphically into `D ∩ M`,
then `‖f (φ 1) - f (φ 0)‖ ≤ 2ηB`. For `η = 0` this is
`HolomorphicOnSet.apply_eq_apply_of_bounded`. -/
theorem HolomorphicOnSet.norm_sub_le_of_mapsTo (hf : HolomorphicOnSet e M D f) {η B : ℝ}
    (hη₀ : 0 ≤ η) (hη₁ : η < 1) (hB : ∀ p ∈ D, ‖f p‖ ≤ B) {φ : ℂ → P}
    (hφ : DifferentiableOn ℂ (e ∘ φ) {w | η * ‖w‖ < 1})
    (hφD : MapsTo φ {w | η * ‖w‖ < 1} (D ∩ M)) : ‖f (φ 1) - f (φ 0)‖ ≤ 2 * η * B :=
  Complex.norm_sub_le_two_mul_mul_of_differentiableOn (Φ := f ∘ φ) hη₀ hη₁.le
    (hf.differentiableOn_comp hφ hφD) (fun _ hw ↦ hB _ (hφD hw).1)
    (hB _ (hφD (by simpa using hη₁)).1)

end General

/-! ### Affine lines of pairs -/

section Pairs

open Lattices RetainedSmallField RetainedVariational
open SequenceAverages (a0 a0_pos)

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {hG : G.LieInput} {S : SeqDom}
  {X : Set (Tor (ellT S.L S.mT))}

omit [NeZero N] in
/-- The coordinates of the pair `(𝐔, 𝐉 + w𝐝)` are holomorphic in `w`. -/
theorem differentiable_pairCoords_add_smul (q : RetainedSmallField.PairOn (N := N) S X)
    (d : XBonds S X → Matrix (Fin N) (Fin N) ℂ) :
    Differentiable ℂ (pairCoords S ∘ fun w : ℂ ↦
      ((q.1, q.2 + w • d) : RetainedSmallField.PairOn (N := N) S X)) :=
  (differentiable_const (pairCoords S q).1).prodMk ((differentiable_id.smul_const d).const_add q.2)

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] {Q : PairSetting hG S} {j : ℕ}
  {α₀ α₁ B : ℝ} {q : RetainedSmallField.PairOn (N := N) S X}
  {d : XBonds S X → Matrix (Fin N) (Fin N) ℂ}
  {v : Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ}
  {f : RetainedSmallField.PairOn (N := N) S X → F}

/-- **The lemma of Schwarz on an affine line of pairs** (Supplement
`lem:regular-real-points`(iv)): let `f` be holomorphic on `𝔘^c_j(X; α₀, α₁)`, bounded there by `B`,
and invariant under the gauge transformations with values in `G` at the sites of `X`. If the pairs
`(𝐔, 𝐉 + w𝐝)` lie in the space for `η|w| < 1`, with `0 ≤ η ≤ 1/2`, the values of `f` at
`(𝐔, 𝐉)` and at the transform of `(𝐔, 𝐉 + 𝐝)` by such a gauge transformation `v` differ by at
most `2ηB`. -/
theorem HolomorphicOnSet.norm_sub_le_of_affine_pair {η : ℝ} (hGc : G.carrier ≤ G.complexified)
    (hη₀ : 0 ≤ η) (hη : η ≤ 1 / 2)
    (hq : ∀ w : ℂ, η * ‖w‖ < 1 → (q.1, q.2 + w • d) ∈ pairSpace₂ Q j X α₀ α₁)
    (hf : HolomorphicOnSet (pairCoords S) (PairManifold S G X) (pairSpace₂ Q j X α₀ α₁) f)
    (hB : ∀ p ∈ pairSpace₂ Q j X α₀ α₁, ‖f p‖ ≤ B)
    (hinv : ∀ p ∈ pairSpace₂ Q j X α₀ α₁, ∀ u, (∀ x ∈ fineSet S X, u x ∈ G.carrier) →
      f (gaugePair S u p) = f p)
    (hv : ∀ x ∈ fineSet S X, v x ∈ G.carrier) :
    ‖f (gaugePair S v (X := X) (q.1, q.2 + d)) - f q‖ ≤ 2 * η * B := by
  have hη₁ : η < 1 := by linarith
  have h1 : (q.1, q.2 + d) ∈ pairSpace₂ Q j X α₀ α₁ := by simpa using hq 1 (by simpa using hη₁)
  rw [hinv _ h1 v hv]
  simpa using hf.norm_sub_le_of_mapsTo hη₀ hη₁ hB
    (φ := fun w ↦ (q.1, q.2 + w • d)) (differentiable_pairCoords_add_smul q d).differentiableOn
    fun w hw ↦ ⟨hq w hw, pairSpace₂_manifold hGc (hq w hw)⟩

/-- **Supplement `lem:regular-real-points`(iv) on an affine line of pairs**, with the constants of
the source: if the pairs `(𝐔, 𝐉 + w𝐝)` lie in `𝔘^c_j(X; α₀, α₁)` for
`|w| < w_j = (a_j/a₀)^{β_Δ}/(C_cb α₁)`, the bound of `HolomorphicOnSet.norm_sub_le_of_affine_pair`
is `2C_cb α₁ (a₀/a_j)^{β_Δ} B`. Of `eq:regular-conditions` this uses `C_cb α₁ ≤ 1/2` only
(`RegularConditions.mul_le_half`). In the source `(𝐔, 𝐉)` is the pull-back of the point of the
family, `𝐝` the current of the forms `𝔰^Δ`, and `v` the site factors of
`lem:change-of-base`. -/
theorem HolomorphicOnSet.norm_sub_le_of_affine_pair_regularDisc {Ccb β : ℝ}
    (hGc : G.carrier ≤ G.complexified) (hC₀ : 0 ≤ Ccb * α₁) (hC : Ccb * α₁ ≤ 1 / 2) (hβ : 0 ≤ β)
    (hq : ∀ w : ℂ, Ccb * α₁ * (a0 S / sp S.L S.k j) ^ β * ‖w‖ < 1 →
      (q.1, q.2 + w • d) ∈ pairSpace₂ Q j X α₀ α₁)
    (hf : HolomorphicOnSet (pairCoords S) (PairManifold S G X) (pairSpace₂ Q j X α₀ α₁) f)
    (hB : ∀ p ∈ pairSpace₂ Q j X α₀ α₁, ‖f p‖ ≤ B)
    (hinv : ∀ p ∈ pairSpace₂ Q j X α₀ α₁, ∀ u, (∀ x ∈ fineSet S X, u x ∈ G.carrier) →
      f (gaugePair S u p) = f p)
    (hv : ∀ x ∈ fineSet S X, v x ∈ G.carrier) :
    ‖f (gaugePair S v (X := X) (q.1, q.2 + d)) - f q‖ ≤
      2 * Ccb * α₁ * (a0 S / sp S.L S.k j) ^ β * B := by
  have hsp := Lattices.sp_pos (k := S.k) S.Lpos j
  have hr₀ : 0 ≤ a0 S / sp S.L S.k j := div_nonneg (a0_pos S).le hsp.le
  have hr₁ : a0 S / sp S.L S.k j ≤ 1 := (div_le_one hsp).2 (WalkFamilies.a0_le_sp j)
  have hη : Ccb * α₁ * (a0 S / sp S.L S.k j) ^ β ≤ 1 / 2 :=
    (mul_le_of_le_one_right hC₀ (Real.rpow_le_one hr₀ hr₁ hβ)).trans hC
  simpa only [mul_assoc] using hf.norm_sub_le_of_affine_pair hGc
    (mul_nonneg hC₀ (Real.rpow_nonneg hr₀ β)) hη hq hB hinv hv

end Pairs

end CoreLean.WilsonLoop
