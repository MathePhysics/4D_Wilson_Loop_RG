module

public import CoreLean.CoverLift

@[expose] public section

/-! # The small domains of the covering torus over a small domain

BALABAN_CORE.tex (`7b1bc7ee4571`), proof of `lem:polarisation-covering`, "The sums": "A small domain `X` of `𝕋` has
exactly `N⁴` preimages `X'` which are domains of `𝕋'`, all small and mapped bijectively onto `X`, and every small
domain of `𝕋'` is one of them."

A set of `ℝ⁴/p'ℤ⁴` is *small relative to `ℓ`* if it is the image of a set in a box of a side less than `½ℓ` (`SmallIn`);
on `𝕋'` the core's small domains are those small relative to `ℓ_𝕋`, and on `𝕋` this is `SmallLift`.
* *Uniqueness* (`smallIn_unique`): two sets of `𝕋'` small relative to `ℓ`, with the same image `X` and a common point,
  are equal: representatives in the two boxes of a point and of the common point differ by less than `ℓ`, so the
  differences agree (`eq_of_coe_eq`).
* *Existence* (`exists_lift_through`): for a small domain `X ∈ 𝐃_j` of `𝕋`, a point `z ∈ X` and a preimage `w'` of
  `z`, the lift of `X` through the box translated by a deck vector to `w'` is a domain of `𝕋'` over `X`, small relative
  to `ℓ`, containing `w'` (`gdom_liftSet`, `image_liftSet`).
* `SmallIn`, `smallIn_unique`, `liftSet_shift`, `exists_lift_through`. -/

open Set

noncomputable section

namespace CoreLean
namespace Cover

open Lattices DomainGrid

/-- `X` is the image of a set in a box of a side less than `½ℓ`. -/
def SmallIn (p ℓ : ℝ) (X : Set (Tor p)) : Prop :=
  ∃ (c : Fin 4 → ℝ) (s : ℝ), s < ℓ / 2 ∧ X ⊆ projR p '' {x | ∀ μ, c μ ≤ x μ ∧ x μ ≤ c μ + s}

variable {p p' : ℝ}

/-- **Two small sets over the same set with a common point are equal.** -/
lemma smallIn_unique (hp : 0 < p) (h : p' ∈ AddSubgroup.zmultiples p) {X₁ X₂ : Set (Tor p')}
    (h₁ : SmallIn p' p X₁) (h₂ : SmallIn p' p X₂) (himg : torCovT h '' X₁ = torCovT h '' X₂) {w : Tor p'}
    (hw₁ : w ∈ X₁) (hw₂ : w ∈ X₂) : X₁ = X₂ := by
  -- one inclusion, for any two such sets
  have key : ∀ {Y₁ Y₂ : Set (Tor p')}, SmallIn p' p Y₁ → SmallIn p' p Y₂ → torCovT h '' Y₁ = torCovT h '' Y₂ →
      w ∈ Y₁ → w ∈ Y₂ → Y₁ ⊆ Y₂ := by
    intro Y₁ Y₂ hY₁ hY₂ himg' hw₁' hw₂' y hy
    obtain ⟨c₁, s₁, hs₁, hK₁⟩ := hY₁
    obtain ⟨c₂, s₂, hs₂, hK₂⟩ := hY₂
    obtain ⟨y₁, hy₁K, rfl⟩ := hK₁ hy
    obtain ⟨w₁, hw₁K, hw₁e⟩ := hK₁ hw₁'
    obtain ⟨w₂, hw₂K, hw₂e⟩ := hK₂ hw₂'
    obtain ⟨y', hy'Y, hy'e⟩ : torCovT h (projR p' y₁) ∈ torCovT h '' Y₂ := himg' ▸ ⟨_, hy, rfl⟩
    obtain ⟨y₂, hy₂K, rfl⟩ := hK₂ hy'Y
    -- `y₁ − w₁ = y₂ − w₂`
    have hd : y₁ - w₁ = y₂ - w₂ := by
      funext μ
      refine eq_of_coe_eq hp ?_ ?_
      · have e1 := congrFun hy'e μ
        have e2 := congrFun (congrArg (torCovT h) (hw₁e.trans hw₂e.symm)) μ
        simp only [torCovT_projR, projR] at e1 e2
        simp only [Pi.sub_apply, AddCircle.coe_sub, e1, e2]
      · simp only [Pi.sub_apply]
        rw [abs_lt]; constructor <;> linarith [(hy₁K μ).1, (hy₁K μ).2, (hw₁K μ).1, (hw₁K μ).2, (hy₂K μ).1,
          (hy₂K μ).2, (hw₂K μ).1, (hw₂K μ).2]
    have hy12 : projR p' y₁ = projR p' y₂ := by
      funext μ
      have e := congrFun (hw₁e.trans hw₂e.symm) μ
      have e' : y₁ μ = y₂ μ + (w₁ μ - w₂ μ) := by have := congrFun hd μ; simp only [Pi.sub_apply] at this; linarith
      simp only [projR] at e ⊢
      rw [e', AddCircle.coe_add, AddCircle.coe_sub, e, sub_self, add_zero]
    rw [hy12]; exact hy'Y
  exact Subset.antisymm (key h₁ h₂ himg hw₁ hw₂) (key h₂ h₁ himg.symm hw₂ hw₁)

/-- Translating the box by a vector `v` with `π(v) = 0` does not change its image. -/
lemma image_box_shift {c v : Fin 4 → ℝ} {s₀ : ℝ} (hv : projR p v = 0) :
    projR p '' {x | ∀ μ, (c + v) μ ≤ x μ ∧ x μ ≤ (c + v) μ + s₀} =
      projR p '' {x | ∀ μ, c μ ≤ x μ ∧ x μ ≤ c μ + s₀} := by
  have hpv : ∀ x, projR p (x + v) = projR p x := fun x => by
    funext μ; simp only [projR, Pi.add_apply, AddCircle.coe_add]
    rw [show ((v μ : ℝ) : AddCircle p) = 0 from congrFun hv μ, add_zero]
  ext z
  constructor
  · rintro ⟨x, hx, rfl⟩
    refine ⟨x - v, fun μ => ⟨?_, ?_⟩, ?_⟩
    · have := (hx μ).1; simp only [Pi.add_apply, Pi.sub_apply] at this ⊢; linarith
    · have := (hx μ).2; simp only [Pi.add_apply, Pi.sub_apply] at this ⊢; linarith
    · rw [← hpv (x - v), sub_add_cancel]
  · rintro ⟨x, hx, rfl⟩
    refine ⟨x + v, fun μ => ⟨?_, ?_⟩, hpv x⟩
    · have := (hx μ).1; simp only [Pi.add_apply] at this ⊢; linarith
    · have := (hx μ).2; simp only [Pi.add_apply] at this ⊢; linarith

/-- **A small domain of `𝕋` lifts through every preimage of each of its points.** -/
lemma exists_lift_through (hp : 0 < p) {s : ℝ} {m₀ : ℕ} (hs : 0 < s) (hpm : p = m₀ * s) {M : ℕ} (hp' : p' = M * p)
    (h : p' ∈ AddSubgroup.zmultiples p) (hss : s < p / 2) {X : Set (Tor p)} (hX : GDom p s X)
    (hsm : SmallIn p p X) {z : Tor p} (hz : z ∈ X) {w : Tor p'} (hw : torCovT h w = z) :
    ∃ X' : Set (Tor p'), GDom p' s X' ∧ SmallIn p' p X' ∧ torCovT h '' X' = X ∧ w ∈ X' := by
  obtain ⟨c, s₀, hs₀, hXK⟩ := hsm
  obtain ⟨z₀, hz₀K, rfl⟩ := hXK hz
  obtain ⟨w₀, rfl⟩ : ∃ w₀, projR p' w₀ = w := ⟨fun μ => Classical.choose (QuotientAddGroup.mk_surjective (w μ)),
    funext fun μ => Classical.choose_spec (QuotientAddGroup.mk_surjective (w μ))⟩
  have hv : projR p (w₀ - z₀) = 0 := by
    funext μ
    have e := congrFun hw μ
    simp only [torCovT_projR, projR] at e
    simp only [projR, Pi.sub_apply, AddCircle.coe_sub, e, sub_self, Pi.zero_apply]
  have hXK' : X ⊆ projR p '' {x | ∀ μ, (c + (w₀ - z₀)) μ ≤ x μ ∧ x μ ≤ (c + (w₀ - z₀)) μ + s₀} := by
    rw [image_box_shift hv]; exact hXK
  have hs₀p : s₀ < p / 2 := hs₀
  refine ⟨liftSet p p' (c + (w₀ - z₀)) s₀ X, gdom_liftSet hp hs hpm hp' hss hs₀p hX hXK',
    ⟨c + (w₀ - z₀), s₀, hs₀, liftSet_subset _ X⟩, image_liftSet h hXK', w₀, ⟨fun μ => ⟨?_, ?_⟩, ?_⟩, rfl⟩
  · have := (hz₀K μ).1; simp only [Pi.add_apply, Pi.sub_apply]; linarith
  · have := (hz₀K μ).2; simp only [Pi.add_apply, Pi.sub_apply]; linarith
  · have e : projR p w₀ = projR p z₀ := by
      funext μ
      have := congrFun hv μ
      simp only [projR, Pi.sub_apply, AddCircle.coe_sub, Pi.zero_apply, sub_eq_zero] at this
      exact this
    rw [e]; exact hz

end Cover
end CoreLean

end
