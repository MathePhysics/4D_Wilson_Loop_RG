module

public import CoreLean.WilsonLoop.Core.DeviationTest
public import CoreLean.WilsonLoop.Core.GaugeFixingAnalytic

/-!
# The plaquettes of two close fields, and the central bonds of a plaquette

Two facts used for the plaquettes of `V_n` near a tested cube (Core, the proof of
`lem:old-tests`(i), "The plaquettes of `V_n`", `eq:old-tests-data`).

* The plaquettes of two gauge fields `V` and `R` differ by at most the sum of the deviations
  `‖V(b) R(b)⁻¹ - 1‖` over the four bonds of the plaquette.
* At most one bond of a plaquette of `T^{(n)}` is the central bond `b_0(c)` of a bond `c` of
  `T^{(n+1)}` (`def:step-setting`(ii)): modulo `L`, the coordinates of the first end of a central
  bond are `⌊L/2⌋` in its direction and `0` in the others.

## Main statements

* `CoreLean.WilsonLoop.GField.plaqDev_le_add_sum_bondDeviation`:
  `|V(∂p) - 1| ≤ |R(∂p) - 1| + ∑_b ‖V(b) R(b)⁻¹ - 1‖`.
* `CoreLean.WilsonLoop.GField.plaqDev_le_add_of_bondDeviation_le`: so `|V(∂p) - 1|` is at most
  `|R(∂p) - 1| + 4 t` if the four deviations are at most `t`.
* `CoreLean.WilsonLoop.Scales.castHom_centralBondAt_snd`: the first end of a central bond, modulo
  `L`.
* `CoreLean.WilsonLoop.Scales.sum_plaquette_le_of_centralBondAt`: a sum over the bonds of a
  plaquette with at most one central bond.

## References

* Core, the proof of `lem:old-tests`(i), `eq:old-tests-data`; `def:step-setting`(ii), `def:group`.
-/

@[expose] public section

open Finset

open scoped ENNReal Matrix.Norms.L2Operator

namespace CoreLean

namespace WilsonLoop

open Blocks

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-- **The plaquettes of two fields** (Core, `def:group`, and `eq:old-tests-data`):
`|V(∂p) - 1| ≤ |R(∂p) - 1| + ∑_b ‖V(b) R(b)⁻¹ - 1‖`, the sum over the four bonds of `p`
(`GField.plaqDev_le_add_norm_plaq_sub`, the holonomy of a product of unitaries).  With one bound for
all bonds this is `GField.plaqDev_le_add_of_norm_sub_le`. -/
theorem GField.plaqDev_le_add_sum_bondDeviation [NeZero N] {G : GaugeGroup N} {m : ℕ}
    (V R : GField G m) (x : Site m) (μ ν : Fin 4) :
    (plaqDev V (x, μ, ν) : ℝ) ≤ plaqDev R (x, μ, ν) +
      ((bondDeviation V R (μ, x)).toReal + (bondDeviation V R (ν, x + unit m μ)).toReal +
        (bondDeviation V R (μ, x + unit m ν)).toReal + (bondDeviation V R (ν, x)).toReal) := by
  have hdev : ∀ σ y, (bondDeviation V R (σ, y)).toReal = ‖((V σ y : GLN) : Mat) - (R σ y : GLN)‖ :=
    fun σ y ↦ LatticeKappa.norm_mul_inv_sub_one'' (G.unitary _ (R σ y).2)
  have hone : ∀ (W : GField G m) (b : Bond m), ‖((W.toConfig.val b : GLN) : Mat)‖ ≤ 1 := fun W b ↦
    (CStarRing.norm_of_mem_unitary (G.unitary _ (W.val_mem b))).le
  have hinv : ∀ σ y, ‖(((V σ y : GLN)⁻¹ : GLN) : Mat) - ((R σ y : GLN)⁻¹ : GLN)‖ =
      ‖((V σ y : GLN) : Mat) - (R σ y : GLN)‖ := fun σ y ↦ by
    rw [RelativeAverage.coe_inv_eq_star_of_mem_unitaryGroup (G.unitary _ (V σ y).2),
      RelativeAverage.coe_inv_eq_star_of_mem_unitaryGroup (G.unitary _ (R σ y).2), ← star_sub,
      norm_star]
  have hhol := List.norm_prod_map_sub_prod_map_le (plaqPath μ ν x)
    (f := fun b ↦ ((V.toConfig.val b : GLN) : Mat)) (g := fun b ↦ ((R.toConfig.val b : GLN) : Mat))
    (fun b _ ↦ hone V b) (fun b _ ↦ hone R b)
  rw [← Config.coe_hol, ← Config.coe_hol] at hhol
  have hsum : ((plaqPath μ ν x).map fun b ↦
      ‖((V.toConfig.val b : GLN) : Mat) - ((R.toConfig.val b : GLN) : Mat)‖).sum =
      (bondDeviation V R (μ, x)).toReal + (bondDeviation V R (ν, x + unit m μ)).toReal +
        (bondDeviation V R (μ, x + unit m ν)).toReal + (bondDeviation V R (ν, x)).toReal := by
    have e : x + unit m μ + unit m ν - unit m μ = x + unit m ν := by abel
    simp only [plaqPath, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Config.val,
      ↓reduceIte, Bool.false_eq_true, GField.toConfig, hdev, hinv, e, add_sub_cancel_right]
    ring
  rw [hsum] at hhol
  exact (GField.plaqDev_le_add_norm_plaq_sub V R (x, μ, ν)).trans (add_le_add le_rfl hhol)

/-- **The plaquettes of two fields which are near each other** on the bonds of the plaquette:
`|V(∂p) - 1| ≤ |R(∂p) - 1| + 4 t`, if `‖V(b) R(b)⁻¹ - 1‖ ≤ t` for the bonds `b` of `p`. -/
theorem GField.plaqDev_le_add_of_bondDeviation_le [NeZero N] {G : GaugeGroup N} {m : ℕ} [NeZero m]
    {V R : GField G m} {t : ℝ} (ht : 0 ≤ t) {p : Site m × Fin 4 × Fin 4}
    (h : ∀ b ∈ bondsIn (plaqCorners p.1 p.2.1 p.2.2), bondDeviation V R b ≤ ENNReal.ofReal t) :
    (plaqDev V p : ℝ) ≤ plaqDev R p + 4 * t := by
  obtain ⟨x, μ, ν⟩ := p
  have h' (b : Fin 4 × Site m) (h₁ : b.2 ∈ plaqCorners x μ ν)
      (h₂ : b.2 + unit m b.1 ∈ plaqCorners x μ ν) : (bondDeviation V R b).toReal ≤ t :=
    (ENNReal.toReal_mono ENNReal.ofReal_ne_top (h b (mem_bondsIn.2 ⟨h₁, h₂⟩))).trans_eq
      (ENNReal.toReal_ofReal ht)
  have h₁ := h' (μ, x) (by simp [plaqCorners]) (by simp [plaqCorners])
  have h₂ := h' (ν, x + unit m μ) (by simp [plaqCorners]) (by simp [plaqCorners])
  have h₃ := h' (μ, x + unit m ν) (by simp [plaqCorners])
    (by simp [plaqCorners, add_right_comm x])
  have h₄ := h' (ν, x) (by simp [plaqCorners]) (by simp [plaqCorners])
  linarith [GField.plaqDev_le_add_sum_bondDeviation V R x μ ν]

namespace Scales

variable {S : Scales} {n : ℕ} {hn : n + 1 ≤ S.k}

/-- **The position of a central bond in its block** (Core, `def:step-setting`(ii)): modulo `L`, the
coordinates of the first end of `b_0(c)` are `⌊L/2⌋` in the direction of the bond and `0` in the
others, from the centre of the block. -/
theorem castHom_centralBondAt_snd (h : S.L ∣ S.cellNum n)
    (c : Fin 4 × Site (S.cellNum (n + 1))) (σ : Fin 4) :
    ZMod.castHom h (ZMod S.L) ((S.centralBondAt n hn c).2 σ) =
      if σ = (S.centralBondAt n hn c).1 then ((S.L / 2 : ℕ) : ZMod S.L) else 0 := by
  rw [centralBondAt_snd, map_natCast, fst_centralBondAt]
  split_ifs <;> simp

/-- **At most one bond of a plaquette is central** (Core, the proof of `lem:old-tests`(i), "The
plaquettes of `V_n`": "the central bonds of two bonds of `T^{(n+1)}` being farther apart than
`a_n`"), in the form in which it is used: if a function on the bonds of `T^{(n)}` is at most `a` at
the bonds of a plaquette in two distinct directions which are not central bonds of bonds of
`T^{(n+1)}`, and at most `K ≥ a` at the central ones, its sum over the four bonds is at most
`3 a + K`. -/
theorem sum_plaquette_le_of_centralBondAt {x : Site (S.cellNum n)} {μ ν : Fin 4} (hμν : μ ≠ ν)
    {f : Fin 4 × Site (S.cellNum n) → ℝ} {a K : ℝ} (haK : a ≤ K)
    (hf : ∀ b ∈ ({(μ, x), (ν, x + unit _ μ), (μ, x + unit _ ν), (ν, x)} :
      Finset (Fin 4 × Site (S.cellNum n))), (∀ c, S.centralBondAt n hn c ≠ b) → f b ≤ a)
    (hf' : ∀ c, S.centralBondAt n hn c ∈ ({(μ, x), (ν, x + unit _ μ), (μ, x + unit _ ν), (ν, x)} :
      Finset (Fin 4 × Site (S.cellNum n))) → f (S.centralBondAt n hn c) ≤ K) :
    f (μ, x) + f (ν, x + unit _ μ) + f (μ, x + unit _ ν) + f (ν, x) ≤ 3 * a + K := by
  have h3 := S.three_le_L
  have hdvd : S.L ∣ S.cellNum n := ⟨_, (S.L_mul_cellNum_succ (by omega)).symm⟩
  set P : Fin 4 × Site (S.cellNum n) → Prop := fun b ↦ ∃ c, S.centralBondAt n hn c = b with hP
  have key : ∀ σ y τ, P (σ, y) → ZMod.castHom hdvd (ZMod S.L) (y τ) =
      if τ = σ then ((S.L / 2 : ℕ) : ZMod S.L) else 0 := fun σ y τ h ↦ by
    obtain ⟨c, hc⟩ := h
    have := castHom_centralBondAt_snd (hn := hn) hdvd c τ
    rwa [hc] at this
  -- the numbers `1`, `⌊L/2⌋` and `⌊L/2⌋ + 1` are not `0` modulo `L`
  have hne : ∀ a : ℕ, 0 < a → a < S.L → ((a : ℕ) : ZMod S.L) ≠ 0 := fun a h₀ h₁ h ↦
    absurd (Nat.le_of_dvd h₀ ((ZMod.natCast_eq_zero_iff _ _).1 h)) (by omega)
  have h₁ : (1 : ZMod S.L) ≠ 0 := by simpa using hne 1 one_pos (by omega)
  have h₂ := hne (S.L / 2) (by omega) (by omega)
  have h₃ : ((S.L / 2 : ℕ) : ZMod S.L) + 1 ≠ 0 := by
    simpa using hne (S.L / 2 + 1) (by omega) (by omega)
  have hνμ := hμν.symm
  have h12 : P (μ, x) → ¬P (ν, x + unit _ μ) := fun h h' ↦ by
    have e := key _ _ ν h
    have e' := key _ _ ν h'
    simp_all [unit]
  have h13 : P (μ, x) → ¬P (μ, x + unit _ ν) := fun h h' ↦ by
    have e := key _ _ ν h
    have e' := key _ _ ν h'
    simp_all [unit]
  have h14 : P (μ, x) → ¬P (ν, x) := fun h h' ↦ by
    have e := key _ _ ν h
    have e' := key _ _ ν h'
    simp_all
  have h23 : P (ν, x + unit _ μ) → ¬P (μ, x + unit _ ν) := fun h h' ↦ by
    have e := key _ _ μ h
    have e' := key _ _ μ h'
    simp_all [unit]
  have h24 : P (ν, x + unit _ μ) → ¬P (ν, x) := fun h h' ↦ by
    have e := key _ _ μ h
    have e' := key _ _ μ h'
    simp_all [unit]
  have h34 : P (μ, x + unit _ ν) → ¬P (ν, x) := fun h h' ↦ by
    have e := key _ _ μ h
    have e' := key _ _ μ h'
    simp_all [unit]
  -- the bounds of the four values
  have hb : ∀ b ∈ ({(μ, x), (ν, x + unit _ μ), (μ, x + unit _ ν), (ν, x)} :
      Finset (Fin 4 × Site (S.cellNum n))), f b ≤ K ∧ (¬P b → f b ≤ a) := fun b hb ↦ by
    have h := fun h : ¬P b ↦ hf b hb fun c hc ↦ h ⟨c, hc⟩
    refine ⟨?_, h⟩
    by_cases hc : P b
    · obtain ⟨c, rfl⟩ := hc
      exact hf' c hb
    · exact (h hc).trans haK
  simp only [mem_insert, mem_singleton, forall_eq_or_imp, forall_eq] at hb
  obtain ⟨b₁, b₂, b₃, b₄⟩ := hb
  by_cases c₁ : P (μ, x)
  · linarith [b₁.1, b₂.2 (h12 c₁), b₃.2 (h13 c₁), b₄.2 (h14 c₁)]
  by_cases c₂ : P (ν, x + unit _ μ)
  · linarith [b₁.2 c₁, b₂.1, b₃.2 (h23 c₂), b₄.2 (h24 c₂)]
  by_cases c₃ : P (μ, x + unit _ ν)
  · linarith [b₁.2 c₁, b₂.2 c₂, b₃.1, b₄.2 (h34 c₃)]
  · linarith [b₁.2 c₁, b₂.2 c₂, b₃.2 c₃, b₄.1]

end Scales

end WilsonLoop

end CoreLean
