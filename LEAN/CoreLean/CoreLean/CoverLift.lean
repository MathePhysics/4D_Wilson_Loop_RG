module

public import CoreLean.CoverGeom

@[expose] public section

/-! # The lifts of a small domain

BALABAN_CORE.tex (`7b1bc7ee4571`), proof of `lem:polarisation-covering`, "The sums": "A small domain `X` of `𝕋` has
exactly `N⁴` preimages `X'` which are domains of `𝕋'`, all small and mapped bijectively onto `X`, and every small
domain of `𝕋'` is one of them."

For periods `p' = Np`, a grid of the side `s`, `p = m₀s`, `s < ½p`, a set `X` of `ℝ⁴/pℤ⁴` which is the image of a set
in a box `K` of the side `s₀ < ½p` has the lift `X̂ = π'{x ∈ K | π(x) ∈ X}` in `ℝ⁴/p'ℤ⁴` (`liftSet`). Two
representatives in `K` of one point of `X` coincide, since they differ by a multiple of `p` and by less than `p`
(`eq_of_coe_eq`). Hence:
* the lift of a domain of the grid is a domain of the grid (`gdom_liftSet`): its cubes are the lifts of the cubes of
  `X` (a lattice point within `s/2` of a lattice point is that point, `lat_eq_of_dist_le`), and a chain of cubes of
  `X` sharing walls lifts to a chain of its cubes;
* it lies over `X` (`image_liftSet`), and it is the image of a set in `K` (`liftSet_subset`).
* `coe_lat_iff`, `lat_eq_of_dist_le`, `projR`, `liftSet`, `image_liftSet`, `liftSet_subset`, `gdom_liftSet`. -/

open Set

noncomputable section

namespace CoreLean
namespace Cover

open Lattices DomainGrid

/-- The projection `ℝ⁴ → ℝ⁴/pℤ⁴`. -/
def projR (p : ℝ) (x : Fin 4 → ℝ) : Tor p := fun μ => (x μ : AddCircle p)

lemma torCovT_projR {p p' : ℝ} (h : p' ∈ AddSubgroup.zmultiples p) (x : Fin 4 → ℝ) :
    torCovT h (projR p' x) = projR p x := rfl

/-- **A representative of a lattice point is a multiple of `s`** when `p` is. -/
lemma coe_mem_latC_iff {p s r : ℝ} {m₀ : ℕ} (hpm : p = m₀ * s) :
    (r : AddCircle p) ∈ LatC p s ↔ ∃ n : ℤ, r = n * s := by
  constructor
  · rintro ⟨n, hn⟩
    rw [QuotientAddGroup.eq] at hn
    obtain ⟨k, hk⟩ := hn
    refine ⟨n - k * m₀, ?_⟩
    have hk' : (k : ℝ) * p = -r + n * s := by rw [← zsmul_eq_mul]; exact hk
    rw [hpm] at hk'
    push_cast
    linarith
  · rintro ⟨n, rfl⟩
    exact ⟨n, rfl⟩

/-- **A lattice point within `s/2` of a lattice point is that point.** -/
lemma lat_eq_of_dist_le {p s : ℝ} {m₀ : ℕ} (hs : 0 < s) (hpm : p = m₀ * s) {a b : Tor p}
    (ha : a ∈ Lat p s) (hb : b ∈ Lat p s) (hab : dist a b ≤ s / 2) : a = b := by
  funext μ
  obtain ⟨n, hn⟩ := ha μ
  obtain ⟨n', hn'⟩ := hb μ
  obtain ⟨t, ht, htn⟩ := exists_rep_near (n' * s) (a μ)
  have ht' : |t| ≤ s / 2 := by
    rw [htn, ← hn', ← dist_eq_norm]; exact (dist_le_pi_dist a b μ).trans hab
  -- `n'⋅s + t` represents `a_μ = n⋅s`, so `t` is a multiple of `s`
  have hmul : ∃ q : ℤ, t = q * s := by
    have h1 : ((n' * s + t : ℝ) : AddCircle p) ∈ LatC p s := by rw [← ht, hn]; exact ⟨n, rfl⟩
    obtain ⟨q, hq⟩ := (coe_mem_latC_iff hpm).1 h1
    exact ⟨q - n', by rw [Int.cast_sub]; linarith⟩
  obtain ⟨q, rfl⟩ := hmul
  have hq : q = 0 := by
    by_contra hq
    have h1 : (1 : ℝ) ≤ |(q : ℝ)| := by rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hq
    rw [abs_mul, abs_of_pos hs] at ht'
    nlinarith
  rw [ht, hn', hq, Int.cast_zero, zero_mul, add_zero]

variable {p p' s s₀ : ℝ} {m₀ : ℕ}

/-- **The lift of `X` through the box `K = c + [0, s₀]⁴`.** -/
def liftSet (p p' : ℝ) (c : Fin 4 → ℝ) (s₀ : ℝ) (X : Set (Tor p)) : Set (Tor p') :=
  projR p' '' {x | (∀ μ, c μ ≤ x μ ∧ x μ ≤ c μ + s₀) ∧ projR p x ∈ X}

lemma liftSet_subset (c : Fin 4 → ℝ) (X : Set (Tor p)) :
    liftSet p p' c s₀ X ⊆ projR p' '' {x | ∀ μ, c μ ≤ x μ ∧ x μ ≤ c μ + s₀} :=
  image_mono fun _ hx => hx.1

lemma image_liftSet (h : p' ∈ AddSubgroup.zmultiples p) {c : Fin 4 → ℝ} {X : Set (Tor p)}
    (hX : X ⊆ projR p '' {x | ∀ μ, c μ ≤ x μ ∧ x μ ≤ c μ + s₀}) :
    torCovT h '' liftSet p p' c s₀ X = X := by
  refine Subset.antisymm ?_ fun z hz => ?_
  · rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact hx.2
  · obtain ⟨x, hx, rfl⟩ := hX hz
    exact ⟨projR p' x, ⟨x, ⟨hx, hz⟩, rfl⟩, rfl⟩

/-- Two points of the box with the same image are equal. -/
lemma box_eq_of_proj_eq (hp : 0 < p) (hs₀ : s₀ < p) {c x y : Fin 4 → ℝ}
    (hx : ∀ μ, c μ ≤ x μ ∧ x μ ≤ c μ + s₀) (hy : ∀ μ, c μ ≤ y μ ∧ y μ ≤ c μ + s₀) (h : projR p x = projR p y) :
    x = y := by
  funext μ
  refine eq_of_coe_eq hp (congrFun h μ) ?_
  rw [abs_lt]
  constructor <;> linarith [(hx μ).1, (hx μ).2, (hy μ).1, (hy μ).2]

/-- **The lift of a domain of the grid is a domain of the grid.** -/
theorem gdom_liftSet (hp : 0 < p) (hs : 0 < s) (hpm : p = m₀ * s) {M : ℕ} (hp' : p' = M * p) (hss : s < p / 2)
    (hs₀ : s₀ < p / 2) {c : Fin 4 → ℝ} {X : Set (Tor p)} (hX : GDom p s X)
    (hXK : X ⊆ projR p '' {x | ∀ μ, c μ ≤ x μ ∧ x μ ≤ c μ + s₀}) :
    GDom p' s (liftSet p p' c s₀ X) := by
  classical
  obtain ⟨C, hC, hXC, hch⟩ := hX
  have hp'm : p' = ((M * m₀ : ℕ) : ℝ) * s := by rw [hp', hpm]; push_cast; ring
  -- the lifts of the points of `X`
  choose! lf hlf using fun z (hz : z ∈ X) => hXK hz
  -- representatives of lattice points
  have hlatR : ∀ x : Fin 4 → ℝ, projR p x ∈ Lat p s → projR p' x ∈ Lat p' s := fun x hx μ => by
    obtain ⟨n, hn⟩ := (coe_mem_latC_iff hpm).1 (hx μ)
    exact (coe_mem_latC_iff hp'm).2 ⟨n, hn⟩
  have hlatR' : ∀ x : Fin 4 → ℝ, projR p' x ∈ Lat p' s → projR p x ∈ Lat p s := fun x hx μ => by
    obtain ⟨n, hn⟩ := (coe_mem_latC_iff hp'm).1 (hx μ)
    exact (coe_mem_latC_iff hpm).2 ⟨n, hn⟩
  -- the centres of `X` are the lattice points of `X`
  have hcen : ∀ a ∈ X, a ∈ Lat p s → a ∈ C := fun a ha hal => by
    rw [hXC] at ha
    obtain ⟨b, hb, hab⟩ := mem_iUnion₂.1 ha
    rw [lat_eq_of_dist_le hs hpm hal (hC hb) (Metric.mem_closedBall.1 hab)]
    exact hb
  have hcX : ∀ a ∈ C, a ∈ X := fun a ha => by
    rw [hXC]; exact mem_iUnion₂.2 ⟨a, ha, Metric.mem_closedBall_self (by linarith)⟩
  set C' : Set (Tor p') := {c' | c' ∈ Lat p' s ∧ c' ∈ liftSet p p' c s₀ X} with hC'd
  refine ⟨C', fun _ h => h.1, ?_, ?_⟩
  · refine Subset.antisymm (fun y' hy' => ?_) (fun y' hy' => ?_)
    · obtain ⟨y, ⟨hyK, hyX⟩, rfl⟩ := hy'
      have hyX' := hyX
      rw [hXC] at hyX'
      obtain ⟨a, haC, hya⟩ := mem_iUnion₂.1 hyX'
      obtain ⟨haK, hap⟩ := hlf a (hcX a haC)
      refine mem_iUnion₂.2 ⟨projR p' (lf a), ⟨hlatR _ (by rw [hap]; exact hC haC), lf a, ⟨haK, by rw [hap]; exact hcX a haC⟩,
        rfl⟩, ?_⟩
      refine Metric.mem_closedBall.2 ((dist_pi_le_iff (by linarith)).2 fun μ => ?_)
      have hd : ‖(y μ : AddCircle p) - (lf a μ : AddCircle p)‖ ≤ s / 2 := by
        have := (dist_le_pi_dist (projR p y) a μ).trans (Metric.mem_closedBall.1 hya)
        rw [dist_eq_norm] at this
        rwa [show (lf a μ : AddCircle p) = a μ from congrFun hap μ]
      obtain ⟨t, ht, htn⟩ := exists_rep_near (lf a μ) (y μ : AddCircle p)
      rw [← htn] at hd
      have he : y μ = lf a μ + t := by
        refine eq_of_coe_eq hp ht ?_
        rw [abs_lt]; constructor <;> linarith [(hyK μ).1, (hyK μ).2, (haK μ).1, (haK μ).2, (abs_le.1 hd).1,
          (abs_le.1 hd).2]
      show dist ((y μ : ℝ) : AddCircle p') ((lf a μ : ℝ) : AddCircle p') ≤ s / 2
      rw [dist_eq_norm, ← AddCircle.coe_sub, he, add_sub_cancel_left]
      exact (norm_coe_le t).trans hd
    · obtain ⟨c', ⟨hc'L, hc'X⟩, hyc⟩ := mem_iUnion₂.1 hy'
      obtain ⟨x, ⟨hxK, hxX⟩, rfl⟩ := hc'X
      have hxC : projR p x ∈ C := hcen _ hxX (hlatR' x hc'L)
      have hnear' : ∀ μ, ∃ t : ℝ, y' μ = ((x μ + t : ℝ) : AddCircle p') ∧ |t| ≤ s / 2 := fun μ => by
        obtain ⟨t, h1, h2⟩ := exists_rep_near (x μ) (y' μ)
        refine ⟨t, h1, ?_⟩
        rw [h2, ← dist_eq_norm]
        exact (dist_le_pi_dist y' (projR p' x) μ).trans (Metric.mem_closedBall.1 hyc)
      choose t ht htn using hnear'
      have hyX : projR p (x + t) ∈ X := by
        rw [hXC]
        refine mem_iUnion₂.2 ⟨projR p x, hxC, Metric.mem_closedBall.2 ((dist_pi_le_iff (by linarith)).2 fun μ => ?_)⟩
        show dist ((x μ + t μ : ℝ) : AddCircle p) ((x μ : ℝ) : AddCircle p) ≤ s / 2
        rw [dist_eq_norm, ← AddCircle.coe_sub, add_sub_cancel_left]
        exact (norm_coe_le _).trans (htn μ)
      obtain ⟨z, hzK, hz⟩ := hXK hyX
      have hzx : z = x + t := by
        funext μ
        refine eq_of_coe_eq hp (congrFun hz μ) ?_
        show |z μ - (x μ + t μ)| < p
        rw [abs_lt]; constructor <;> linarith [(hzK μ).1, (hzK μ).2, (hxK μ).1, (hxK μ).2, (abs_le.1 (htn μ)).1,
          (abs_le.1 (htn μ)).2]
      refine ⟨z, ⟨hzK, hz ▸ hyX⟩, funext fun μ => ?_⟩
      rw [hzx]; exact (ht μ).symm
  · -- the chains
    intro c₁ hc₁ c₂ hc₂
    obtain ⟨x₁, ⟨hx₁K, hx₁X⟩, rfl⟩ := hc₁.2
    obtain ⟨x₂, ⟨hx₂K, hx₂X⟩, rfl⟩ := hc₂.2
    have h₁C := hcen _ hx₁X (hlatR' x₁ hc₁.1)
    have h₂C := hcen _ hx₂X (hlatR' x₂ hc₂.1)
    have hLf : ∀ x : Fin 4 → ℝ, (∀ μ, c μ ≤ x μ ∧ x μ ≤ c μ + s₀) → projR p x ∈ X →
        projR p' (lf (projR p x)) = projR p' x := fun x hxK hxX => by
      obtain ⟨hK, hpr⟩ := hlf _ hxX
      rw [box_eq_of_proj_eq hp (by linarith) hK hxK hpr]
    rw [← hLf x₁ hx₁K hx₁X, ← hLf x₂ hx₂K hx₂X]
    have hmemC : ∀ d ∈ C, projR p' (lf d) ∈ C' := fun d hd => by
      obtain ⟨hdK, hdp⟩ := hlf d (hcX d hd)
      exact ⟨hlatR _ (by rw [hdp]; exact hC hd), lf d, ⟨hdK, by rw [hdp]; exact hcX d hd⟩, rfl⟩
    refine (hch _ h₁C _ h₂C).lift (fun a => projR p' (lf a)) (fun a b hab => ?_)
    obtain ⟨haC, hbC, μ, hμ⟩ := hab
    obtain ⟨haK, hap⟩ := hlf a (hcX a haC)
    obtain ⟨hbK, hbp⟩ := hlf b (hcX b hbC)
    refine ⟨hmemC a haC, hmemC b hbC, μ, ?_⟩
    -- the lifts of two cubes sharing a wall share a wall
    have hwall : ∀ (u v : Fin 4 → ℝ), (∀ ν, c ν ≤ u ν ∧ u ν ≤ c ν + s₀) → (∀ ν, c ν ≤ v ν ∧ v ν ≤ c ν + s₀) →
        projR p v = projR p u + Pi.single μ ((s : ℝ) : AddCircle p) →
        projR p' v = projR p' u + Pi.single μ ((s : ℝ) : AddCircle p') := fun u v hu hv huv => by
      have he : v = u + Pi.single μ s := by
        funext ν
        have hc := congrFun huv ν
        by_cases hν : ν = μ
        · subst hν
          simp only [projR, Pi.add_apply, Pi.single_eq_same] at hc ⊢
          refine eq_of_coe_eq hp (by rw [hc, AddCircle.coe_add]) ?_
          rw [abs_lt]; constructor <;> linarith [(hu ν).1, (hu ν).2, (hv ν).1, (hv ν).2]
        · simp only [projR, Pi.add_apply, Pi.single_eq_of_ne hν, add_zero] at hc ⊢
          refine eq_of_coe_eq hp hc ?_
          rw [abs_lt]; constructor <;> linarith [(hu ν).1, (hu ν).2, (hv ν).1, (hv ν).2]
      rw [he]
      funext ν
      by_cases hν : ν = μ
      · subst hν; simp only [projR, Pi.add_apply, Pi.single_eq_same, AddCircle.coe_add]
      · simp only [projR, Pi.add_apply, Pi.single_eq_of_ne hν, add_zero]
    rcases hμ with h | h
    · left; exact hwall _ _ haK hbK (by rw [hap, hbp]; exact h)
    · right; exact hwall _ _ hbK haK (by rw [hap, hbp]; exact h)

end Cover
end CoreLean

end
