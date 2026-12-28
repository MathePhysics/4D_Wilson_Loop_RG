module

public import CoreLean.WilsonLoop.Core.ConstructionPairs
public import CoreLean.WilsonLoop.Core.DeepMembership

/-!
# The current of the base — restriction of the divergence bounds

## Main statements

* `exists_mem_layerOf_of_subset` compares the layers of two nested labels.
* `HasLayerDivergenceConditions.restrict` proves Core `lem:base-current`(i) for both choices
  of factors, keeping the same forms.

## Implementation notes

Only the growth of `ρ₀` from `StepRadii.IsValid` is needed.  `radiusGrowth_of_sqrt` gives it
from Core `lem:factor-field`(i).  Counting pairs by the first site permits the use of
`SecondEntryForms.IsOfSizeOn.of_forall_mem` even across layers.

## References

Core `lem:base-current`, `def:evaluation-pairs`, `eq:layer-factor-plus`.
-/

@[expose] public section

open Finset Complex

noncomputable section

namespace CoreLean.WilsonLoop

/-- A site in layer `l` lies in some layer `m ≥ l` of the containing label
(Core `lem:base-current`(i)).  We can take the greatest index containing the site. -/
theorem exists_mem_layerOf_of_subset {n : ℕ} {Ω Ω' : ℕ → Finset (Site n)}
    {X Y : Finset (Site n)} {l j g : ℕ} {x : Site n} (hXY : X ⊆ Y) (hjg : j ≤ g)
    (hΩ : ∀ i ≤ j, Ω i ⊆ Ω' i) (hl : l ≤ j) (hx : x ∈ layerOf Ω j X l) :
    ∃ m, l ≤ m ∧ m ≤ g ∧ x ∈ layerOf Ω' g Y m := by
  obtain ⟨hxX, hxΩ⟩ := mem_inter.1 (layerOf_subset_inter Ω X hl hx)
  have hx' := hΩ l hl hxΩ
  let m := Nat.findGreatest (fun i ↦ x ∈ Ω' i) g
  have hm : m ≤ g := Nat.findGreatest_le _
  have hxm : x ∈ Ω' m :=
    Nat.findGreatest_spec (P := fun i ↦ x ∈ Ω' i) (hl.trans hjg) hx'
  refine ⟨m, Nat.le_findGreatest (hl.trans hjg) hx', hm, ?_⟩
  rcases hm.lt_or_eq with h | h
  · rw [layerOf_of_lt _ _ h]
    exact mem_inter.2 ⟨hXY hxX, mem_sdiff.2 ⟨hxm,
      Nat.findGreatest_is_greatest (Nat.lt_succ_self m) h⟩⟩
  · rw [h, layerOf_self]
    exact mem_inter.2 ⟨hXY hxX, h ▸ hxm⟩

variable {N : ℕ} {C : CubeSystem} {R : EvaluationRadii} {l m j g : ℕ}

/-- Two powers of the spacing absorb the growth of the radius between distinct layers
(Core `lem:base-current`(i)). -/
theorem RadiusGrowth.sq_spacing_div_mul_le {ρ : ℕ → ℝ} (h : RadiusGrowth ρ)
    (hρ : 0 ≤ ρ l) (hL : 11 ≤ C.L) (hlm : l < m) :
    (C.spacing l / C.spacing m) ^ 2 * ρ m ≤ 1 / 16 * ρ l := by
  have hL' : (11 : ℝ) ≤ C.L := by exact_mod_cast hL
  have hp : (0 : ℝ) < C.L := by linarith
  have hpow : (12 : ℝ) * 2 ^ (m - l) ≤ ((C.L : ℝ) ^ (m - l)) ^ 2 := by
    calc
      _ ≤ (12 : ℝ) ^ (m - l) * 2 ^ (m - l) :=
        mul_le_mul_of_nonneg_right (le_self_pow₀ (by norm_num) (by omega)) (by positivity)
      _ ≤ _ := by
        rw [← mul_pow, ← pow_mul, Nat.mul_comm, pow_mul]
        exact pow_le_pow_left₀ (by norm_num) (by nlinarith) _
  rw [C.spacing_div_spacing_eq_inv_pow hlm.le, inv_pow, inv_mul_le_iff₀ (by positivity)]
  linarith only [h l m hlm, mul_le_mul_of_nonneg_right hpow hρ]

/-- The `ρ⁺` bound at the old layer gives the `θρ` bound at the new layer whenever the scale
or the layer decreases (Core `lem:base-current`(i)). -/
theorem EvaluationRadii.size_plusBounds_le_scaledBounds {β : ℝ} (hβ₀ : 0 ≤ β)
    (hβ : β ≤ 1 / 4) (hL : 11 ≤ C.L) (hR : RadiusGrowth R.ρ₀) (hl : l ≤ j)
    (hlm : l ≤ m) (hlt : j < g ∨ l < m) :
    (C.spacing l / C.spacing m) ^ 2 * (R.plusBounds β g).size m ≤
      (R.scaledBounds β j).size l := by
  unfold plusBounds scaledBounds scaledBy
  rw [LayerBounds.explicit_size, LayerBounds.explicit_size, ← mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ (zero_le_one.trans R.one_le_CJ)
  have hθ := R.θ_pos
  rcases hlm.eq_or_lt with rfl | h
  · obtain ⟨n, rfl⟩ : ∃ n, g = n + 1 := ⟨g - 1, by omega⟩
    rw [div_self (C.spacing_pos l).ne', one_pow, one_mul]
    refine mul_le_mul_of_nonneg_right ?_ (R.ρ₀_pos l).le
    exact (le_add_of_nonneg_right (by positivity)).trans
      (layer_sum_le R.half_le_θ R.θ_lt_one.le hβ₀ hβ hl (show j ≤ n by omega)).1
  · have hfac := layerFactorPlus_le_one hθ.le R.θ_lt_one.le hβ₀ (by linarith) g m
    refine (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (R.ρ₀_pos m).le hfac)
      (sq_nonneg _)).trans ?_
    refine (hR.sq_spacing_div_mul_le (R.ρ₀_pos l).le hL h).trans
      (mul_le_mul_of_nonneg_right ?_ (R.ρ₀_pos l).le)
    exact (le_add_of_nonneg_right (by positivity)).trans
      (layer_sum_le R.half_le_θ R.θ_lt_one.le hβ₀ hβ hl le_rfl).2

variable [NeZero N] {G : GaugeGroup N} {P : PairSpaceParams N C G}
  {Ω Ω' : ℕ → Finset (Site C.size)} {X Y : Finset (Site C.size)} {bd : LayerBounds}

/-- The same three forms meet all five bounds on the smaller domain
(Core `lem:base-current`(i)), including pairs whose second site lies in another layer. -/
theorem SecondEntryForms.isOfSizeOn_layerOf_subset {F : SecondEntryForms N C.size}
    {V : Config N C.size} (h : ∀ m ≤ g, F.IsOfSizeOn V Y (layerOf Ω' g Y m) m P.βd (bd.size m))
    (hd : bd = R.scaledBounds P.β g ∨ bd = R.plusBounds P.β g)
    (hβ : P.β ≤ 1 / 4) (hL : 11 ≤ C.L) (hR : RadiusGrowth R.ρ₀)
    (hXY : X ⊆ Y) (hjg : j ≤ g) (hΩ : ∀ i ≤ j, Ω i ⊆ Ω' i) (hl : l ≤ j) :
    F.IsOfSizeOn V X (layerOf Ω j X l) l P.βd
      ((if j < g then R.scaledBounds P.β j else bd).size l) := by
  refine IsOfSizeOn.of_forall_mem fun x hx ↦ ?_
  obtain ⟨m, hlm, hmg, hxm⟩ := exists_mem_layerOf_of_subset hXY hjg hΩ hl hx
  refine ⟨_, hxm, ?_⟩
  have hs := (h m hmg).mono hXY (Subset.refl _)
  by_cases hlt : j < g ∨ l < m
  · have hle := EvaluationRadii.scaledBounds_leUpTo_plusBounds (R := R) (j := g)
      P.β_pos.le P.β_lt_one.le
    have hp : bd.size m ≤ (R.plusBounds P.β g).size m := by
      rcases hd with rfl | rfl
      · exact (hle m hmg).2.1
      · exact le_rfl
    have h0 := (R.nonnegUpTo_plusBounds P.β_pos.le P.β_lt_one.le m hmg).2.1
    refine ((hs.mono_const hp).of_scale_le hlm h0 P.βd_pos.le).mono_const
      ((R.size_plusBounds_le_scaledBounds P.β_pos.le hβ hL hR hl hlm hlt).trans ?_)
    split
    · exact le_rfl
    · obtain rfl : j = g := by omega
      rcases hd with rfl | rfl
      · exact le_rfl
      · exact (hle l hl).2.1
  · obtain rfl : l = m := by omega
    rw [ite_eq_right (by omega : ¬j < g)]
    exact hs

/-- **Restriction of (E4)** (Core `lem:base-current`(i)).  At a finer scale both inputs give
`θρ`.  At the same scale the factors are unchanged.  The target scale is within the lattice
cutoff so that the Hölder transports read only the restricted gauge field. -/
theorem HasLayerDivergenceConditions.restrict {U : SupportField G Y}
    {J : bondsIn Y → Matrix (Fin N) (Fin N) ℂ}
    (h : HasLayerDivergenceConditions P Ω' bd g U J)
    (hd : bd = R.scaledBounds P.β g ∨ bd = R.plusBounds P.β g)
    (hβ : P.β ≤ 1 / 4) (hL : 11 ≤ C.L) (hR : RadiusGrowth R.ρ₀)
    (hXY : X ⊆ Y) (hjg : j ≤ g) (hj : j ≤ C.k) (hΩ : ∀ i ≤ j, Ω i ⊆ Ω' i) :
    HasLayerDivergenceConditions P Ω (if j < g then R.scaledBounds P.β j else bd) j
      (SupportField.restrict X (U.extend 1)) (fun b ↦ J ⟨b, bondsIn_mono hXY b.2⟩) := by
  obtain ⟨F, hF, hs⟩ := h
  have hU := (SupportField.eqOnBondsIn_toConfig_extend_restrict X (U.extend 1) 1).symm
  exact ⟨F, (hF.restrict hXY).congr hU, fun _ hl ↦
    (F.isOfSizeOn_layerOf_subset hs hd hβ hL hR hXY hjg hΩ hl).congr hU (hl.trans hj)⟩

end CoreLean.WilsonLoop
