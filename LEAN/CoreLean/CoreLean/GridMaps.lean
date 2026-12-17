import CoreLean.BGA7

/-! # `def:grid-maps`: grid maps between two settings

Two settings with the same numbers `L`, `k`, `n`, `M`, on the tori of the sides `ℓ_𝕋 = N₀a₀` and `ℓ_𝕋' = N₀'a₀`. A grid map
of a set `X` of fine sites (`def:grid-maps`(i)) is the identity of `X` when the tori agree, or the map
`π(x) ↦ π'(x + v)` on a lift `X̃ ⊂ ℤ⁴` (in the unit `a₀`) of `X` which lies in a box of a side `s` with
`2s < min(N₀, N₀')`, with a vector `v` whose coordinates are multiples of `Ma_{n+1}/a₀ = L^{m_M + n + 1}`.
* `GridMap`, `GridMap.injOn`. -/

noncomputable section

namespace CoreLean
namespace GridMaps

open Lattices

/-- **A grid map** of a set `X` of fine sites of the first setting into the fine sites of the second
(`def:grid-maps`(i)). The flag `isId` selects the identity of a common torus. -/
structure GridMap (S S' : SeqDom) (n : ℕ) (X : Set (Site (SequenceAverages.N0 S))) where
  map : Site (SequenceAverages.N0 S) → Site (SequenceAverages.N0 S')
  isId : Bool
  /-- the identity: the tori agree and the coordinates are kept -/
  id_spec : isId = true → SequenceAverages.N0 S = SequenceAverages.N0 S' ∧ ∀ x ∈ X, ∀ μ, (map x μ).val = (x μ).val
  /-- the translation: lifts in a box of the side `side`, and the vector `v` -/
  lift : Site (SequenceAverages.N0 S) → (Fin 4 → ℤ)
  v : Fin 4 → ℤ
  corner : Fin 4 → ℤ
  side : ℕ
  lift_spec : isId = false → ∀ x ∈ X, ∀ μ, ((lift x μ : ℤ) : ZMod (SequenceAverages.N0 S)) = x μ
  lift_box : isId = false → ∀ x ∈ X, ∀ μ, corner μ ≤ lift x μ ∧ lift x μ < corner μ + side
  side_lt : isId = false → 2 * side < SequenceAverages.N0 S ∧ 2 * side < SequenceAverages.N0 S'
  v_dvd : isId = false → ∀ μ, ((S.L ^ (S.mM + n + 1) : ℕ) : ℤ) ∣ v μ
  map_spec : isId = false → ∀ x ∈ X, ∀ μ, map x μ = ((lift x μ + v μ : ℤ) : ZMod (SequenceAverages.N0 S'))

variable {S S' : SeqDom} {n : ℕ} {X : Set (Site (SequenceAverages.N0 S))}

/-- In the translation case two sites of `X` with the same lift agree. -/
lemma GridMap.lift_injOn (τ : GridMap S S' n X) (h : τ.isId = false) {x y : Site (SequenceAverages.N0 S)} (hx : x ∈ X) (hy : y ∈ X)
    (hxy : τ.lift x = τ.lift y) : x = y := by
  funext μ
  rw [← τ.lift_spec h x hx μ, ← τ.lift_spec h y hy μ, hxy]

/-- **A grid map is injective on `X`**: in the translation case two lifts in the box which agree modulo `N₀'` differ by
less than `N₀'`, hence agree. -/
theorem GridMap.injOn (τ : GridMap S S' n X) : Set.InjOn τ.map X := by
  intro x hx y hy hxy
  cases hτ : τ.isId
  · refine τ.lift_injOn hτ hx hy (funext fun μ => ?_)
    have e := congrFun hxy μ
    rw [τ.map_spec hτ x hx μ, τ.map_spec hτ y hy μ] at e
    have hd : ((τ.lift x μ - τ.lift y μ : ℤ) : ZMod (SequenceAverages.N0 S')) = 0 := by
      have := sub_eq_zero.2 e
      push_cast at this ⊢
      linear_combination this
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at hd
    obtain ⟨k, hk⟩ := hd
    have hbx := τ.lift_box hτ x hx μ
    have hby := τ.lift_box hτ y hy μ
    have hs := (τ.side_lt hτ).2
    have hN : (0 : ℤ) < SequenceAverages.N0 S' := by
      have h : 0 < SequenceAverages.N0 S' := by
        rw [SequenceAverages.N0_eq]; have := S'.Lpos; positivity
      exact_mod_cast h
    have hlt : |τ.lift x μ - τ.lift y μ| < (SequenceAverages.N0 S' : ℤ) := by
      rw [abs_lt]; constructor <;> omega
    rw [hk, abs_mul] at hlt
    have hk0 : k = 0 := by
      by_contra hk0
      have : (1 : ℤ) ≤ |k| := Int.one_le_abs hk0
      have : |((SequenceAverages.N0 S' : ℕ) : ℤ)| = (SequenceAverages.N0 S' : ℤ) := abs_of_pos hN
      nlinarith
    rw [hk0, mul_zero] at hk
    linarith
  · obtain ⟨hN, hval⟩ := τ.id_spec hτ
    funext μ
    have e := congrArg ZMod.val (congrFun hxy μ)
    rw [hval x hx μ, hval y hy μ] at e
    exact ZMod.val_injective _ e

/-- The coordinate distance of two sites of `X` is that of their lifts in the translation case. -/
lemma GridMap.cd_sub_eq (τ : GridMap S S' n X) (h : τ.isId = false) {x y : Site (SequenceAverages.N0 S)}
    (hx : x ∈ X) (hy : y ∈ X) (μ : Fin 4) :
    Blocks.cd (x μ - y μ) = (τ.lift x μ - τ.lift y μ).natAbs ∧
      Blocks.cd (τ.map x μ - τ.map y μ) = (τ.lift x μ - τ.lift y μ).natAbs := by
  have hbx := τ.lift_box h x hx μ
  have hby := τ.lift_box h y hy μ
  obtain ⟨hs, hs'⟩ := τ.side_lt h
  have hd : 2 * (τ.lift x μ - τ.lift y μ).natAbs < 2 * τ.side := by omega
  constructor
  · rw [← τ.lift_spec h x hx μ, ← τ.lift_spec h y hy μ, ← Int.cast_sub]
    exact Blocks.cd_intCast_eq (by omega)
  · rw [τ.map_spec h x hx μ, τ.map_spec h y hy μ, ← Int.cast_sub,
      show τ.lift x μ + τ.v μ - (τ.lift y μ + τ.v μ) = τ.lift x μ - τ.lift y μ by ring]
    exact Blocks.cd_intCast_eq (by omega)

/-- **A grid map preserves the `ℓ^∞`-distances of the points of `X`.** -/
theorem GridMap.dinf_map (τ : GridMap S S' n X) {x y : Site (SequenceAverages.N0 S)} (hx : x ∈ X) (hy : y ∈ X) :
    Blocks.dinf (τ.map x) (τ.map y) = Blocks.dinf x y := by
  unfold Blocks.dinf
  refine Finset.sup_congr rfl fun μ _ => ?_
  cases hτ : τ.isId
  · rw [(τ.cd_sub_eq hτ hx hy μ).1, (τ.cd_sub_eq hτ hx hy μ).2]
  · obtain ⟨hN, hval⟩ := τ.id_spec hτ
    have e1 : τ.map x μ - τ.map y μ = (((x μ).val : ℤ) - ((y μ).val : ℤ) : ℤ) := by
      push_cast
      rw [← hval x hx μ, ← hval y hy μ, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
    have e2 : x μ - y μ = (((x μ).val : ℤ) - ((y μ).val : ℤ) : ℤ) := by
      push_cast
      rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
    rw [e1, e2]
    generalize (((x μ).val : ℤ) - ((y μ).val : ℤ)) = t
    revert hN
    generalize SequenceAverages.N0 S' = N'
    rintro rfl
    rfl

/-- **A grid map keeps the coordinates modulo a common divisor** `d` of `Ma_{n+1}/a₀ = L^{m_M+n+1}`, `N₀`, `N₀'`; so it
carries the points of the lattices `T^{(j)}`, `j ≤ n + 1`, and the cubes of the grids whose sides divide `Ma_{n+1}`. -/
theorem GridMap.val_modEq (τ : GridMap S S' n X) {d : ℕ} (hdM : d ∣ S.L ^ (S.mM + n + 1))
    (hdN : d ∣ SequenceAverages.N0 S) (hdN' : d ∣ SequenceAverages.N0 S') {x : Site (SequenceAverages.N0 S)}
    (hx : x ∈ X) (μ : Fin 4) : ((τ.map x μ).val : ℤ) ≡ ((x μ).val : ℤ) [ZMOD d] := by
  cases hτ : τ.isId
  · have h1 : ((τ.map x μ).val : ℤ) ≡ τ.lift x μ + τ.v μ [ZMOD d] := by
      rw [τ.map_spec hτ x hx μ, ZMod.val_intCast]
      exact Int.emod_emod_of_dvd _ (Int.natCast_dvd_natCast.2 hdN')
    have h2 : ((x μ).val : ℤ) ≡ τ.lift x μ [ZMOD d] := by
      rw [← τ.lift_spec hτ x hx μ, ZMod.val_intCast]
      exact Int.emod_emod_of_dvd _ (Int.natCast_dvd_natCast.2 hdN)
    have h3 : τ.lift x μ + τ.v μ ≡ τ.lift x μ [ZMOD d] := by
      have hv : (d : ℤ) ∣ τ.v μ := (Int.natCast_dvd_natCast.2 hdM).trans (τ.v_dvd hτ μ)
      calc τ.lift x μ + τ.v μ ≡ τ.lift x μ + 0 [ZMOD d] :=
            Int.ModEq.add_left _ ((Int.modEq_zero_iff_dvd).2 hv)
        _ = τ.lift x μ := add_zero _
    exact h1.trans (h3.trans h2.symm)
  · rw [(τ.id_spec hτ).2 x hx μ]

/-- **A grid map preserves the differences of the points of `X`**: in the translation case both differences are the
difference of the lifts, of a modulus less than half of either period. -/
theorem GridMap.valMinAbs_sub (τ : GridMap S S' n X) {x y : Site (SequenceAverages.N0 S)} (hx : x ∈ X) (hy : y ∈ X)
    (μ : Fin 4) : (τ.map x μ - τ.map y μ).valMinAbs = (x μ - y μ).valMinAbs := by
  cases hτ : τ.isId
  · have hbx := τ.lift_box hτ x hx μ
    have hby := τ.lift_box hτ y hy μ
    obtain ⟨hs, hs'⟩ := τ.side_lt hτ
    have e1 : τ.map x μ - τ.map y μ = ((τ.lift x μ - τ.lift y μ : ℤ) : ZMod (SequenceAverages.N0 S')) := by
      rw [τ.map_spec hτ x hx μ, τ.map_spec hτ y hy μ]; push_cast; ring
    have e2 : x μ - y μ = ((τ.lift x μ - τ.lift y μ : ℤ) : ZMod (SequenceAverages.N0 S)) := by
      rw [← τ.lift_spec hτ x hx μ, ← τ.lift_spec hτ y hy μ]; push_cast; ring
    rw [e1, e2, Blocks.valMinAbs_intCast (by omega) (by omega), Blocks.valMinAbs_intCast (by omega) (by omega)]
  · obtain ⟨hN, hval⟩ := τ.id_spec hτ
    have e1 : τ.map x μ - τ.map y μ = (((x μ).val : ℤ) - ((y μ).val : ℤ) : ℤ) := by
      push_cast
      rw [← hval x hx μ, ← hval y hy μ, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
    have e2 : x μ - y μ = (((x μ).val : ℤ) - ((y μ).val : ℤ) : ℤ) := by
      push_cast
      rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
    rw [e1, e2]
    generalize (((x μ).val : ℤ) - ((y μ).val : ℤ)) = t
    revert hN
    generalize SequenceAverages.N0 S' = N'
    rintro rfl
    rfl

end GridMaps
end CoreLean
