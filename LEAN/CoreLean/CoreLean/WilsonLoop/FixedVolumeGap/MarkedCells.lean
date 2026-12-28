module

public import CoreLean.WilsonLoop.FixedVolumeGap.Flux
public import CoreLean.WilsonLoop.FixedVolumeGap.TorusReflection
public import Mathlib.Data.Fintype.Prod

/-!
# Reflected placements of marked plaquettes in closed unit cells

[FV] `lem:sparse`. A cell is indexed by its lower vertex. For fixed directions `i < j` and
parity vector `t`, choose in each cell the plaquette whose base in each transverse direction
has parity `t`. This chooses a face even when every plaquette is on a cell boundary.

* `TorusSite.exists_many_plaquettes` selects distinct cells of one orientation and placement.
* `TorusSite.card_le_card_image_plaqBase_mul` accounts for multiplicity on the boundaries.
* `TorusSite.plaqBase_reflect` gives compatibility with reflection through sites.
* `TorusReflection.torusGibbsReal_forall_mem_le_rpow` gives the estimate for cell events.
-/

@[expose] public section

open Finset Chessboard MeasureTheory

noncomputable section

namespace CoreLean.WilsonLoop

variable {N d : ℕ} {G : GaugeGroup N} {n : Fin d → ℕ}

namespace TorusSite

/-- The vector of residues modulo two of the cell indices ([FV] `lem:sparse`). -/
def parity (x : TorusSite n) : Fin d → ZMod 2 := fun k ↦ (x k).cast

/-- Base of the copy in cell `x` of the plaquette of orientation `i,j` and transverse
parities `t` ([FV] `lem:sparse`). -/
def plaqBase (i j : Fin d) (t : Fin d → ZMod 2) (x : TorusSite n) : TorusSite n :=
  fun k ↦ if i = k ∨ j = k ∨ parity x k = t k then x k else x k + 1

@[simp] theorem plaqBase_parity (i j : Fin d) (x : TorusSite n) :
    plaqBase i j (parity x) x = x := by
  funext k
  simp [plaqBase]

/-- At most `2^d` copies can use a single plaquette. Its base and the parity of the cell
determine the cell, even for a side of length two ([FV] `lem:sparse`). -/
theorem card_le_card_image_plaqBase_mul (i j : Fin d) (t : Fin d → ZMod 2)
    (S : Finset (TorusSite n)) :
    #S ≤ #(S.image (plaqBase i j t)) * 2 ^ d := by
  classical
  let f (x : TorusSite n) := (plaqBase i j t x, parity x)
  have hf : Function.Injective f := by
    intro x y he
    obtain ⟨hb, hp⟩ := Prod.mk.inj he
    funext k
    have hk := congrFun hb k
    simp only [plaqBase, hp] at hk
    split_ifs at hk <;> simpa using hk
  calc
    #S ≤ #(S.image (plaqBase i j t) ×ˢ (univ : Finset (Fin d → ZMod 2))) :=
      card_le_card_of_injOn f (fun x hx ↦ mem_product.mpr
        ⟨mem_image_of_mem _ hx, mem_univ _⟩) hf.injOn
    _ = _ := by simp [ZMod.card]

/-- Group a nonempty set of plaquettes by orientation and vertex parity. The selected
plaquettes have distinct lower vertices and the same placement in their closed unit cells
([FV] `lem:sparse`). -/
theorem exists_many_plaquettes (P : Finset (Fin d × Fin d × TorusSite n)) (hne : P.Nonempty)
    (hp : ∀ p ∈ P, p.1 < p.2.1) :
    ∃ i j : Fin d, i < j ∧ ∃ t : Fin d → ZMod 2, ∃ S : Finset (TorusSite n),
      #P ≤ (d.choose 2 * 2 ^ d) * #S ∧
      ∀ x ∈ S, (i, j, plaqBase i j t x) ∈ P ∧ plaqBase i j t x = x := by
  classical
  let f (p : Fin d × Fin d × TorusSite n) := ((p.1, p.2.1), parity p.2.2)
  let T := ({p | p.1 < p.2} : Finset (Fin d × Fin d)) ×ˢ (univ : Finset (Fin d → ZMod 2))
  have hT : #T = d.choose 2 * 2 ^ d := by
    rw [card_product, Fintype.card_product_filter_lt]
    simp [ZMod.card]
  have hmap : (P : Set _).MapsTo f T := fun p h ↦ mem_product.mpr
    ⟨mem_filter.mpr ⟨mem_univ _, hp p h⟩, mem_univ _⟩
  obtain ⟨⟨⟨i, j⟩, t⟩, ht, hmax⟩ := exists_max_image T
    (fun b ↦ #{p ∈ P | f p = b}) (hne.image f |>.mono (image_subset_iff.mpr hmap))
  let Q := {p ∈ P | f p = ((i, j), t)}
  have hQ : ∀ p ∈ Q, p.1 = i ∧ p.2.1 = j ∧ parity p.2.2 = t := by
    intro p h
    simpa [f, and_assoc] using (mem_filter.mp h).2
  have hinj : Set.InjOn (fun p : Fin d × Fin d × TorusSite n ↦ p.2.2) Q := by
    intro p hp q hq he
    exact Prod.ext ((hQ p hp).1.trans (hQ q hq).1.symm)
      (Prod.ext ((hQ p hp).2.1.trans (hQ q hq).2.1.symm) he)
  refine ⟨i, j, (mem_filter.mp (mem_product.mp ht).1).2, t, Q.image (·.2.2), ?_, ?_⟩
  · rw [card_image_of_injOn hinj, ← hT]
    calc
      #P = ∑ b ∈ T, #{p ∈ P | f p = b} := card_eq_sum_card_fiberwise hmap
      _ ≤ ∑ _ ∈ T, #Q := sum_le_sum hmax
      _ = _ := by rw [sum_const, smul_eq_mul]
  · intro x hx
    obtain ⟨⟨u, v, y⟩, hy, rfl⟩ := mem_image.mp hx
    obtain ⟨rfl, rfl, rfl⟩ := hQ _ hy
    exact ⟨by simpa using (mem_filter.mp hy).1, plaqBase_parity ..⟩

private theorem parity_reflect (μ : Fin d) (a : ZMod (n μ)) (hn : Even (n μ))
    (x : TorusSite n) (u : ZMod 2) :
    parity (reflect μ (2 * a - 1) x) μ = u ↔ parity x μ ≠ u := by
  let π := ZMod.castHom (even_iff_two_dvd.mp hn) (ZMod 2)
  simp only [parity, reflect_apply, Function.update_self]
  change π (2 * a - 1 - x μ) = u ↔ π (x μ) ≠ u
  rw [map_sub, map_sub, map_one, map_mul, map_ofNat]
  exact (show ∀ v w z : ZMod 2, 2 * v - 1 - w = z ↔ w ≠ z by decide) _ _ _

/-- Reflection through sites sends the selected plaquette to the selected plaquette of
the reflected cell. In transverse directions it exchanges the two faces ([FV] `lem:sparse`). -/
theorem plaqBase_reflect (i j : Fin d) (t : Fin d → ZMod 2) (μ : Fin d) (a : ZMod (n μ))
    (hn : Even (n μ)) (x : TorusSite n) :
    plaqBase i j t (reflect μ (2 * a - 1) x) =
      reflect μ (2 * a) (plaqBase i j t x) - if i = μ ∨ j = μ then unit μ else 0 := by
  funext k
  by_cases hk : k = μ
  · subst k
    simp only [plaqBase, parity_reflect μ a hn, Pi.sub_apply, reflect_apply,
      Function.update_self]
    split_ifs <;> simp_all [unit] <;> ring
  · split <;> simp [plaqBase, parity, unit, hk] <;> rfl

end TorusSite

open TorusReflection TorusSite

/-- Covariance of a mark in a closed unit cell under any of the site reflections
([FV] `lem:sparse`). -/
theorem TorusField.isMarked_pullback_plaqBase_iff {i j : Fin d} (hij : i ≠ j)
    (t : Fin d → ZMod 2) (μ : Fin d) (a : ZMod (n μ)) (hn : Even (n μ))
    (δ : ℝ) (x : TorusSite n) (U : TorusField G n) :
    (pullback μ a U).IsMarked δ i j (plaqBase i j t (reflect μ (2 * a - 1) x)) ↔
      U.IsMarked δ i j (plaqBase i j t x) := by
  rw [IsMarked, IsMarked, wilsonTerm_plaq_pullback μ a U hij,
    ← plaqBase_reflect i j t μ a hn, reflect_reflect]

/-- The marked event in a positive cell reads only bonds of the closed half. A tangential
bond at the far plane is allowed ([FV] `lem:sparse`). -/
theorem TorusField.isMarked_plaqBase_iff_of_eqOn {i j : Fin d} (hij : i ≠ j)
    (t : Fin d → ZMod 2) {μ : Fin d} {a : ZMod (n μ)} {m : ℕ} (δ : ℝ)
    {x : TorusSite n} (hx : level μ a x < m) (U V : TorusField G n)
    (h : ∀ ν y, InHalf μ a m ν y → U ν y = V ν y) :
    U.IsMarked δ i j (plaqBase i j t x) ↔ V.IsMarked δ i j (plaqBase i j t x) := by
  have hstep : (x μ + 1 - a).val ≤ m := by
    rw [add_sub_right_comm]
    have h1 := ZMod.val_add_le (x μ - a) 1
    rw [ZMod.val_one_eq_one_mod] at h1
    unfold level at hx
    have := Nat.mod_le 1 (n μ)
    omega
  let y := plaqBase i j t x
  have hbase : level μ a y ≤ m := by
    unfold level
    simp only [y, plaqBase]
    split
    · exact hx.le
    · exact hstep
  have hb (k l : Fin d) (hkl : k ≠ l) (he : i = μ ∨ j = μ ↔ k = μ ∨ l = μ) :
      InHalf μ a m k y ∧ InHalf μ a m k (y + TorusSite.unit l) := by
    have hy (e : k = μ ∨ l = μ) : y μ = x μ := by
      rcases he.mpr e with h | h <;> simp [y, plaqBase, h]
    by_cases hk : k = μ
    · subst k
      simpa [InHalf, level, TorusSite.unit, hkl, hy (.inl rfl)] using hx
    by_cases hl : l = μ
    · subst l
      exact ⟨by simpa [InHalf, hk] using hbase, by
        simpa [InHalf, hk, level, TorusSite.unit, hy (.inr rfl)] using hstep⟩
    simpa [InHalf, hk, level, TorusSite.unit, Ne.symm hl] using hbase
  obtain ⟨hi, hi'⟩ := hb i j hij Iff.rfl
  obtain ⟨hj, hj'⟩ := hb j i hij.symm or_comm
  unfold IsMarked plaq
  rw [h _ _ hi, h _ _ hi', h _ _ hj, h _ _ hj']

variable [∀ μ, NeZero (n μ)] [CompactSpace G.carrier]

/-- **Chessboard estimate for events** ([FV] `lem:sparse`). The probability of observing
reflected copies of a cell event on `S` is bounded by the corresponding power of its
probability on the whole lattice. -/
theorem TorusReflection.torusGibbsReal_forall_mem_le_rpow (hn : ∀ μ, Even (n μ)) (β : ℝ)
    (E : TorusSite n → TorusField G n → Prop) (hm : ∀ x, MeasurableSet {U | E x U})
    (hd : ∀ x μ a, level μ a x < n μ / 2 → ∀ U V,
      (∀ ν y, InHalf μ a (n μ / 2) ν y → U ν y = V ν y) → (E x U ↔ E x V))
    (hr : ∀ x μ a U, E (reflect μ (2 * a - 1) x) (pullback μ a U) ↔ E x U)
    (S : Finset (TorusSite n)) :
    (torusGibbs G n β).real {U | ∀ x ∈ S, E x U} ≤
      ((torusGibbs G n β).real {U | ∀ x, E x U} ^ (Fintype.card (TorusSite n) : ℝ)⁻¹) ^ #S := by
  classical
  let X (b : Bool) (x : TorusSite n) (U : TorusField G n) :=
    if b = true → E x U then (1 : ℂ) else 0
  have hm' (b : Bool) (x) : MeasurableSet {U | b = true → E x U} := by
    cases b <;> simp [hm]
  have hi (p : TorusSite n → Bool) :
      ‖∫ U, ∏ x, X (p x) x U ∂torusGibbs G n β‖ =
        (torusGibbs G n β).real {U | ∀ x, p x = true → E x U} := by
    have he : (fun U ↦ ∏ x, X (p x) x U) =
        {U | ∀ x, p x = true → E x U}.indicator (fun _ ↦ (1 : ℂ)) := by
      funext U
      simp [X, Fintype.prod_boole, Set.indicator]
    have hs : MeasurableSet {U | ∀ x, p x = true → E x U} := by
      rw [Set.ofPred_forall]
      exact MeasurableSet.iInter fun x ↦ hm' _ x
    rw [he, integral_indicator_const _ hs, norm_smul, norm_one, mul_one,
      Real.norm_of_nonneg measureReal_nonneg]
  let f (x) := decide (x ∈ S)
  have hc := norm_integral_prod_le_prod_rpow hn β X
    (fun b x ↦ Measurable.ite (hm' b x) measurable_const measurable_const)
    (fun b x ↦ ⟨1, fun U ↦ by unfold X; split <;> simp⟩)
    (fun b x μ a hx U V h ↦ by simp [X, hd x μ a hx U V h])
    (fun b x μ a U ↦ by simp [X, hr]) f
  simp_rw [hi] at hc
  have he (y : TorusSite n) :
      (torusGibbs G n β).real {U | ∀ x, f y = true → E x U} ^
        (Fintype.card (TorusSite n) : ℝ)⁻¹ =
      if y ∈ S then (torusGibbs G n β).real {U | ∀ x, E x U} ^
        (Fintype.card (TorusSite n) : ℝ)⁻¹ else 1 := by
    by_cases hy : y ∈ S <;> simp [f, hy]
  simp_rw [he] at hc
  rw [prod_ite_mem, univ_inter, prod_const] at hc
  simpa [f] using hc

end CoreLean.WilsonLoop
