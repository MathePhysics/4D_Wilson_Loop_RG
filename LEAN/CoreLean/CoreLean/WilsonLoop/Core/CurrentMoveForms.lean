module

public import CoreLean.WilsonLoop.Core.MovedPairForms
public import CoreLean.WilsonLoop.Core.TwoMoves

/-!
# The second entry of a move of a base

Let `W₀` be a configuration with the current `J(W₀) = D^*_U K₀ + D_U ψ₀ + p₀` in divergence form
over a gauge field `U`, and `W = e^{ia₀𝔶}W₀`.  Then `J(W) = D^*_U(K₀ + K) + D_U ψ₀ + p₀ + p` with
`K = D_{W₀}𝔶` and `p = J(W) - J(W₀) - D^*_U K` (Core `eq:entry-size`), and by `lem:two-moves` the
five numbers of the forms grow by `C₂₆ν` at most, in the unit of each site (the proof of
`lem:first-frame-admissible`(i)).

## Main definitions

* `SecondEntryForms.ofMove`: the forms `(K, 0, p)` of the difference of the currents.
* `SecondEntryForms.IsOfUnitSizeOn`: the five numbers of `eq:local-divergence-size`, formed at each
  site with its own unit, in a sequence of domains.

## Main statements

* `SecondEntryForms.isFormOf_ofMove`: they are forms of `J(W) - J(W₀)`.
* `LocalisedSetting.isOfSizeOn_ofMove`, `LocalisedSetting.isOfUnitSizeOn_ofMove`: their numbers at
  one site and on a set, from `lem:two-moves`.

## References

* Core `lem:two-moves`, `lem:first-frame-admissible`(i), `def:local-divergence-form`,
  `eq:local-divergence-size`, `lem:argument-admissible`.
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks Transports LatticePaths LatticeKappa

variable {N n : ℕ} [NeZero n] {G : GaugeGroup N}

namespace SecondEntryForms

/-- **The forms of the second entry of a move** (Core `eq:entry-size` for `𝔶' = 0`): with
`K = D_W 𝔶`, `ψ = 0` and `p = J(e^{ia𝔶}W) - J(W) - D^*_U K`, the sum `D^*_U K + D_U ψ + p` is
`J(e^{ia𝔶}W) - J(W)`. -/
@[simps]
def ofMove (a : ℂ) (hG : G.LieInput) (U W : Config N n) (y : Form1 N n) : SecondEntryForms N n where
  K := D1 a W y
  ψ := 0
  p := current a hG (expMul a y W) - current a hG W - Ds2 a U (D1 a W y)

/-- **The forms of a move are forms of the difference of the currents** on a set `X`, on whose bonds
`U` and `W` have their values in `G^c` and `𝔶` in `𝔤^c`. -/
theorem isFormOf_ofMove [NeZero N] (a : ℂ) (hG : G.LieInput) {U W : Config N n} {y : Form1 N n}
    {X : Finset (Site n)} (hU : ∀ b ∈ bondsIn X, U b.1 b.2 ∈ G.complexified)
    (hW : ∀ b ∈ bondsIn X, W b.1 b.2 ∈ G.complexified) (hy : ∀ b ∈ bondsIn X, y b.1 b.2 ∈ G.lieC) :
    (ofMove a hG U W y).IsFormOf G a U X fun b ↦
      current a hG (expMul a y W) b.1.1 b.1.2 - current a hG W b.1.1 b.1.2 := by
  classical
  -- continue `U` and `W` by `1`, and `𝔶` by `0`, off the bonds of `X`
  set U' : Config N n := fun μ x ↦ if (μ, x) ∈ bondsIn X then U μ x else 1
  set W' : Config N n := fun μ x ↦ if (μ, x) ∈ bondsIn X then W μ x else 1
  set y' : Form1 N n := fun μ x ↦ if (μ, x) ∈ bondsIn X then y μ x else 0
  have eU : EqOnBondsIn X U U' := fun b hb ↦ (ite_eq_left hb).symm
  have eW : EqOnBondsIn X W W' := fun b hb ↦ (ite_eq_left hb).symm
  have ey : EqOnBondsIn X y y' := fun b hb ↦ (ite_eq_left hb).symm
  have hU' (μ : Fin 4) (x : Site n) : U' μ x ∈ G.complexified := by
    simp only [U']
    split_ifs with hb
    exacts [hU _ hb, one_mem _]
  have hW' (μ : Fin 4) (x : Site n) : W' μ x ∈ G.complexified := by
    simp only [W']
    split_ifs with hb
    exacts [hW _ hb, one_mem _]
  have hy' (μ : Fin 4) (x : Site n) : y' μ x ∈ G.lieC := by
    simp only [y']
    split_ifs with hb
    exacts [hy _ hb, (G.lieCSubmodule hG).zero_mem]
  have eK {x : Site n} {μ ν : Fin 4} (h : plaqCorners x μ ν ⊆ X) :
      D1 a W y μ ν x = D1 a W' y' μ ν x := D1_congr_of_eqOnBondsIn a eW ey h
  have eM : EqOnBondsIn X (expMul a y W) (expMul a y' W') := fun b hb ↦ by
    simp only [expMul, eW b hb, ey b hb]
  refine ⟨fun x μ ν h ↦ ?_, fun x μ ν _ ↦ ?_, fun _ _ ↦ (G.lieCSubmodule hG).zero_mem,
    fun b hb ↦ ?_, fun b hb ↦ ?_⟩
  · rw [ofMove_K, eK h]
    exact D1_mem a hG hW' hy' μ ν x
  · simp only [ofMove_K, D1, neg_sub]
  · simp only [ofMove_p, Pi.sub_apply]
    rw [current_congr_of_eqOnBondsIn a hG eM hb, current_congr_of_eqOnBondsIn a hG eW hb,
      Ds2_congr a eU _ hb, Ds2_congr_K a U' (fun x μ ν h ↦ eK (μ := μ) (ν := ν) h) hb]
    exact (G.lieCSubmodule hG).sub_mem ((G.lieCSubmodule hG).sub_mem
      (current_mem a hG (expMul_mem_complexified hG hW' hy') _ _) (current_mem a hG hW' _ _))
      (Ds2_mem a hG hU' (D1_mem a hG hW' hy') _ _)
  · have h₀ : D0 a U (0 : Form0 N n) b.1 b.2 = 0 := by simp [D0, Dfw, Ad]
    change _ = Ds2 a U (D1 a W y) b.1 b.2 + D0 a U (0 : Form0 N n) b.1 b.2 +
      (current a hG (expMul a y W) b.1 b.2 - current a hG W b.1 b.2 - Ds2 a U (D1 a W y) b.1 b.2)
    rw [h₀]
    abel

/-! ### The five numbers in the units of the sites -/

variable {S : Scales} {e R : ℕ} {he : e ≤ S.mT} {F F' : SecondEntryForms N S.size}
  {D : DomainSeq S e he R} {U U' : Config N S.size} {X X' : Finset (Site S.size)} {β γ γ' : ℝ}

/-- **The five numbers of `eq:local-divergence-size` on `X`, formed at each site with its unit**
(Core `lem:argument-admissible`: "whose five numbers, formed at each site `x` with the unit `a(x)`,
the Hölder quotients over the pairs of sites with the first site `x`, are at most `γ`"): at every
site `x` of `X` they are at most `γ` in the unit of the layer of `x` in the sequence `D`. -/
def IsOfUnitSizeOn (F : SecondEntryForms N S.size) (D : DomainSeq S e he R) (U : Config N S.size)
    (X : Finset (Site S.size)) (β γ : ℝ) : Prop :=
  ∀ x ∈ X, F.IsOfSizeOn U X {x} (D.toDomSeq.sc x) β γ

/-- The numbers on a smaller set. -/
theorem IsOfUnitSizeOn.mono (h : F.IsOfUnitSizeOn D U X β γ) (hX : X' ⊆ X) :
    F.IsOfUnitSizeOn D U X' β γ := fun x hx ↦ (h x (hX hx)).mono hX subset_rfl

/-- The numbers are bounded by every larger bound. -/
theorem IsOfUnitSizeOn.mono_const (h : F.IsOfUnitSizeOn D U X β γ) (hγ : γ ≤ γ') :
    F.IsOfUnitSizeOn D U X β γ' := fun x hx ↦ (h x hx).mono_const hγ

/-- The numbers of a sum of forms are at most the sums of the numbers. -/
theorem IsOfUnitSizeOn.add (h : F.IsOfUnitSizeOn D U X β γ) (h' : F'.IsOfUnitSizeOn D U X β γ') :
    (F + F').IsOfUnitSizeOn D U X β (γ + γ') := fun x hx ↦ (h x hx).add (h' x hx)

/-- The numbers read the configuration on the bonds of `X` only. -/
theorem IsOfUnitSizeOn.congr (h : F.IsOfUnitSizeOn D U X β γ) (hU : EqOnBondsIn X U U') :
    F.IsOfUnitSizeOn D U' X β γ := fun x hx ↦ (h x hx).congr hU (D.toDomSeq.sc_le x)

/-- The zero forms have all numbers `0`. -/
theorem isOfUnitSizeOn_zero (D : DomainSeq S e he R) (U : Config N S.size)
    (X : Finset (Site S.size)) (β : ℝ) (hγ : 0 ≤ γ) :
    (0 : SecondEntryForms N S.size).IsOfUnitSizeOn D U X β γ := fun _ _ ↦ .zero _ _ _ _ _ hγ

end SecondEntryForms

namespace LocalisedSetting

variable [NeZero N] {S : Scales} {e e' : ℕ} {he : e ≤ S.mT} {he' : e' ≤ S.mT} {R R' : ℕ}
  (𝔖 : LocalisedSetting he R he' R') {y A : Form1 N S.size} {β ν τ₀ t : ℝ} {hG : G.LieInput}
  {V : SupportField G 𝔖.X} {W : Config N S.size}

omit [NeZero N] in
/-- The number `[0]_β(x)` of the form `0` vanishes. -/
theorem unitHolder_zero {U : Config N S.size} {x : Site S.size} : 𝔖.unitHolder β U 0 x = 0 := by
  refine ((unitHolder_le_iff le_rfl).2 fun z _ γ _ _ _ ↦ ?_).antisymm unitHolder_nonneg
  rw [gradIncrement_zero, mul_zero]
  positivity

/-- **The five numbers of the forms of a move of a base at one site** (Core, the proof of
`lem:first-frame-admissible`(i), "by `eq:entry-bounds` …"): in the setting of `lem:two-moves`, for
`𝔶' = 0`, they are at most `C₂₆ν` at a site `x` of a set `X ⊆ Y'`, `C₂₆ = 5125N`, in the unit of `x`,
if `N(𝔶; x) ≤ ν` and `[𝔶]_β(x) ≤ ν`, and `N(𝐒₀; x') ≤ τ₀` at the sites `x'` within `a(x)` of `x`. -/
theorem isOfSizeOn_ofMove (hGc : G.carrier ≤ G.complexified)
    (hRM : S.L ≤ R * S.L ^ e) (ht : 0 ≤ t) (hV : V ∈ regularFields 𝔖.D 𝔖.X hG t)
    (hW : EqOnBondsIn 𝔖.X W (expMul (S.spacing 0 : ℂ) A (V.extend 1).toConfig))
    (hAc : ∀ b ∈ bondsIn 𝔖.X, A b.1 b.2 ∈ G.lieC) (hβ₀ : 0 ≤ β) (hβ₁ : β ≤ 1)
    (hsmall : 512 * (S.L : ℝ) ^ 2 * Real.sqrt N * (t + τ₀ + ν) ≤ 1)
    {X : Finset (Site S.size)} (hX : X ⊆ 𝔖.Y) {x : Site S.size} (hx : x ∈ X)
    (hA : ∀ x' ∈ 𝔖.X, d1 x x' ≤ S.L ^ 𝔖.D.toDomSeq.sc x →
      unitNorm (V.extend 1).toConfig A (𝔖.D.spacingAt x') x' ≤ τ₀)
    (hy : unitNorm (V.extend 1).toConfig y (𝔖.D.spacingAt x) x ≤ ν)
    (hh : 𝔖.unitHolder β (V.extend 1).toConfig y x ≤ ν)
    (hyc : ∀ b ∈ bondsIn X, y b.1 b.2 ∈ G.lieC) :
    (SecondEntryForms.ofMove (S.spacing 0 : ℂ) hG (V.extend 1).toConfig W y).IsOfSizeOn
      (V.extend 1).toConfig X {x} (𝔖.D.toDomSeq.sc x) β (5125 * N * ν) := by
  have hν : 0 ≤ ν := unitHolder_nonneg.trans hh
  have ha := 𝔖.D.spacingAt_pos x
  have hN : (1 : ℝ) ≤ N := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne N)
  have hC : 24 * ν ≤ 5125 * N * ν := by nlinarith
  have h0 : unitNorm (V.extend 1).toConfig 0 (𝔖.D.spacingAt x) x ≤ ν := unitNorm_zero.trans_le hν
  have h0' : 𝔖.unitHolder β (V.extend 1).toConfig 0 x ≤ ν := 𝔖.unitHolder_zero.trans_le hν
  obtain ⟨h₁, h₂, h₃⟩ := 𝔖.two_moves_bounds (y' := 0) hGc hRM ht hV hW hAc hβ₀ hβ₁ hsmall (hX hx)
    hA hy h0 hh h0' (hX.trans 𝔖.Y_subset_X) hyc
    fun _ _ ↦ (G.lieCSubmodule hG).zero_mem
  simp only [sub_zero] at h₁ h₂ h₃
  have e0 : expMul (S.spacing 0 : ℂ) (0 : Form1 N S.size) W = W := by
    ext1 μ; ext1 x
    simp [expMul]
  refine ⟨fun z hz μ κ _ ↦ ?_, fun i z z' γ hz _ hγ _ hd _ ↦ ?_, fun z _ _ ↦ ?_,
    HolderBoundOn.zero (by positivity), fun b hb hbx ↦ ?_⟩
  · rw [mem_singleton.1 hz]
    refine (mul_le_mul_of_nonneg_left (norm_le_pi_norm (fun i : Fin 4 × Fin 4 ↦
      D1 (S.spacing 0 : ℂ) W y i.1 i.2 x) (μ, κ)) (sq_nonneg _)).trans (h₂.trans ?_)
    linarith
  · obtain rfl := mem_singleton.1 hz
    rw [div_mul_eq_mul_div, le_div_iff₀' (pow_pos (S.spacing_pos _) 2)]
    refine (mul_le_mul_of_nonneg_left (norm_le_pi_norm (fun i : Fin 4 × Fin 4 ↦
      Ad ((V.extend 1).toConfig.hol γ) (D1 (S.spacing 0 : ℂ) W y i.1 i.2 z') -
        D1 (S.spacing 0 : ℂ) W y i.1 i.2 z) i) (sq_nonneg _)).trans ((h₃ z' hd γ hγ).trans ?_)
    rw [mul_right_comm]
    push_cast
    gcongr
  · simp only [SecondEntryForms.ofMove_ψ, Pi.zero_apply, norm_zero, mul_zero]
    positivity
  · obtain ⟨μ, z⟩ := b
    obtain rfl : z = x := mem_singleton.1 hbx
    have h := h₁ μ hb
    rw [e0] at h
    exact h

/-- **The five numbers of the forms of a move of a base** (Core, the proof of
`lem:first-frame-admissible`(i), "by `eq:entry-bounds` …"): in the setting of `lem:two-moves`, for
`𝔶' = 0`, they are at most `C₂₆ν` on a set `X ⊆ Y'`, `C₂₆ = 5125N`, in the units of the sites, if
`N(𝔶; x) ≤ ν` and `[𝔶]_β(x) ≤ ν` at the sites `x` of `X` and `N(𝐒₀; x') ≤ τ₀` at the sites `x'`
within `a(x)` of `X`. -/
theorem isOfUnitSizeOn_ofMove (hGc : G.carrier ≤ G.complexified)
    (hRM : S.L ≤ R * S.L ^ e) (ht : 0 ≤ t) (hV : V ∈ regularFields 𝔖.D 𝔖.X hG t)
    (hW : EqOnBondsIn 𝔖.X W (expMul (S.spacing 0 : ℂ) A (V.extend 1).toConfig))
    (hAc : ∀ b ∈ bondsIn 𝔖.X, A b.1 b.2 ∈ G.lieC) (hβ₀ : 0 ≤ β) (hβ₁ : β ≤ 1)
    (hsmall : 512 * (S.L : ℝ) ^ 2 * Real.sqrt N * (t + τ₀ + ν) ≤ 1)
    {X : Finset (Site S.size)} (hX : X ⊆ 𝔖.Y)
    (hA : ∀ x ∈ X, ∀ x' ∈ 𝔖.X, d1 x x' ≤ S.L ^ 𝔖.D.toDomSeq.sc x →
      unitNorm (V.extend 1).toConfig A (𝔖.D.spacingAt x') x' ≤ τ₀)
    (hy : ∀ x ∈ X, unitNorm (V.extend 1).toConfig y (𝔖.D.spacingAt x) x ≤ ν)
    (hh : ∀ x ∈ X, 𝔖.unitHolder β (V.extend 1).toConfig y x ≤ ν)
    (hyc : ∀ b ∈ bondsIn X, y b.1 b.2 ∈ G.lieC) :
    (SecondEntryForms.ofMove (S.spacing 0 : ℂ) hG (V.extend 1).toConfig W y).IsOfUnitSizeOn 𝔖.D
      (V.extend 1).toConfig X β (5125 * N * ν) := fun x hx ↦
  𝔖.isOfSizeOn_ofMove hGc hRM ht hV hW hAc hβ₀ hβ₁ hsmall hX hx (hA x hx) (hy x hx) (hh x hx) hyc

end LocalisedSetting

end CoreLean.WilsonLoop
