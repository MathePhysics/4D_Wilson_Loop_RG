module

public import CoreLean.WilsonLoop.Core.BondDisplacement
public import CoreLean.WilsonLoop.Core.DivergenceForm

/-!
# The local Hölder bound at a neighbour

Core (`Continuum Limit Drafts/BALABAN_CORE.tex`), the proof of `lem:membership-twist`(ii): the value
of a component `K_{νμ}` or `ψ` at a neighbour `y` of a site `x`, transported to `x`, is bounded by
the numbers `eq:local-divergence-size` of the layer of `x`, also if `y` lies in another layer, since
a pair of sites is counted in the layer of its first site (`def:evaluation-pairs`(E4)).

## Main statements

* `HolderBoundOn.norm_Ad_val_sub_le_mul_rpow`, `HolderBoundOn.norm_Ad_val_sub_le`: the Hölder bound
  for the two ends of a bond, with the factor `(1/s)^β` and without it.
* `SecondEntryForms.IsOfSizeOn.norm_Ad_val_K_sub_le`, `.norm_Ad_val_ψ_sub_le`: its cases for `K` and
  `ψ`, for any configuration.
* `SecondEntryForms.IsOfSizeOn.sq_mul_norm_K_sub_unit_le`, `.sq_mul_norm_ψ_add_unit_le`:
  `a_j² ‖K_{νμ}(x - e_ν)‖ ≤ 2 γ` and `a_j² ‖ψ(x + e_μ)‖ ≤ 2 γ` at an interior bond `(μ, x)` of `X`
  with `x ∈ T`.

## References

* Core `lem:membership-twist`, `def:local-divergence-form`, `eq:holder`, `def:evaluation-pairs`(E4).
-/

@[expose] public section

open Finset

open scoped Pointwise Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks Transports LatticePaths

variable {N n : ℕ} [NeZero n]

/-- **The Hölder bound for the two ends of a bond** (Core `eq:holder` at `|x - x'|₁ = 1`): the
transported difference is at most `c (1/s)^β` at the scale `s ≥ 1`. -/
theorem HolderBoundOn.norm_Ad_val_sub_le_mul_rpow {U : Config N n} {X T : Finset (Site n)} {s : ℕ}
    {ι : Type*} {cell : ι → Set (Fin 4 → ℤ)} {f : ι → Form0 N n} {c β : ℝ}
    (h : HolderBoundOn U X T s cell f c β) (hs : 1 ≤ s) (hn : 2 < n)
    (i : ι) (b : Bond n) (hb : b.site ∈ T) (hb' : b.plus ∈ X)
    (hX : ∀ z ∈ boxHull (cell i ∪ (displacement b.site b.plus +ᵥ cell i)), ofs b.site z ∈ X) :
    ‖Ad (U.val b) (f i b.plus) - f i b.site‖ ≤ c * (1 / s : ℝ) ^ β := by
  have h1 := d1_site_plus hn b
  have := h i b.site b.plus [b] hb hb' ⟨⟨rfl, trivial⟩, rfl, by simp [h1]⟩ (by omega) (by omega) hX
  rwa [Config.hol, List.map_singleton, List.prod_singleton, h1, Nat.cast_one] at this

/-- **The Hölder bound for the two ends of a bond, at any scale**: the transported difference is at
most the constant, for an exponent `β ≥ 0` (`HolderBoundOn.norm_Ad_val_sub_le_mul_rpow`). -/
theorem HolderBoundOn.norm_Ad_val_sub_le {U : Config N n} {X T : Finset (Site n)} {s : ℕ}
    {ι : Type*} {cell : ι → Set (Fin 4 → ℤ)} {f : ι → Form0 N n} {c β : ℝ}
    (h : HolderBoundOn U X T s cell f c β) (hβ : 0 ≤ β) (hc : 0 ≤ c) (hs : 1 ≤ s) (hn : 2 < n)
    (i : ι) (b : Bond n) (hb : b.site ∈ T) (hb' : b.plus ∈ X)
    (hX : ∀ z ∈ boxHull (cell i ∪ (displacement b.site b.plus +ᵥ cell i)), ofs b.site z ∈ X) :
    ‖Ad (U.val b) (f i b.plus) - f i b.site‖ ≤ c := by
  refine (h.norm_Ad_val_sub_le_mul_rpow hs hn i b hb hb' hX).trans
    (mul_le_of_le_one_right hc (Real.rpow_le_one (by positivity) ?_ hβ))
  exact div_le_one_of_le₀ (by exact_mod_cast hs) (by positivity)

/-- The plaquette `p_{μν}(x)` lies in `X`, if its cell at `x` does. -/
theorem plaqCorners_subset_of_plaqCell {X : Finset (Site n)} {x : Site n} {μ ν : Fin 4}
    (h : ∀ z ∈ plaqCell μ ν, ofs x z ∈ X) : plaqCorners x μ ν ⊆ X := by
  have e : ofs x (Pi.single μ 1 + Pi.single ν 1) = x + unit n μ + unit n ν := by
    rw [ofs_add_single, ← GridMaps.add_unit_eq_ofs, one_smul]
  refine plaqCorners_subset_iff.2 ⟨?_, ?_, ?_, ?_⟩
  · simpa only [LatticePaths.ofs_zero] using h 0 (by simp [plaqCell])
  · rw [GridMaps.add_unit_eq_ofs]
    exact h _ (by simp [plaqCell])
  · rw [GridMaps.add_unit_eq_ofs]
    exact h _ (by simp [plaqCell])
  · rw [← e]
    exact h _ (by simp [plaqCell])

/-- The box of the plaquettes `p_{νμ}(x)` and `p_{νμ}(x - e_ν)` lies in `X`, if they do. -/
theorem ofs_mem_of_mem_boxHull_plaqCell (hn : 2 < n) {X : Finset (Site n)} {x : Site n}
    {μ ν : Fin 4} (hνμ : ν ≠ μ) (h : plaqCorners x ν μ ⊆ X)
    (h' : plaqCorners (x - unit n ν) ν μ ⊆ X) {z : Fin 4 → ℤ}
    (hz : z ∈ boxHull (plaqCell ν μ ∪
      (displacement x (Bond.plus ⟨x, ν, false⟩) +ᵥ plaqCell ν μ))) : ofs x z ∈ X := by
  rw [displacement_site_plus hn ⟨x, ν, false⟩] at hz
  have hP : ∀ p ∈ plaqCell ν μ ∪ ((Pi.single ν (-1) : Fin 4 → ℤ) +ᵥ plaqCell ν μ),
      (-1 ≤ p ν ∧ p ν ≤ 1) ∧ (0 ≤ p μ ∧ p μ ≤ 1) ∧ ∀ κ, κ ≠ ν → κ ≠ μ → p κ = 0 := by
    intro p hp
    simp only [plaqCell, Set.mem_union, Set.mem_vadd_set, Set.mem_insert_iff,
      Set.mem_singleton_iff, vadd_eq_add] at hp
    rcases hp with (rfl | rfl | rfl | rfl) | ⟨q, rfl | rfl | rfl | rfl, rfl⟩ <;>
      refine ⟨?_, ?_, fun κ h₁ h₂ ↦ ?_⟩ <;>
      simp [hνμ.symm, *]
  have hzν : -1 ≤ z ν ∧ z ν ≤ 1 := by
    obtain ⟨p, hp, p', hp', h1, h2⟩ := hz ν
    exact ⟨(hP p hp).1.1.trans h1, h2.trans (hP p' hp').1.2⟩
  have hzμ : 0 ≤ z μ ∧ z μ ≤ 1 := by
    obtain ⟨p, hp, p', hp', h1, h2⟩ := hz μ
    exact ⟨(hP p hp).2.1.1.trans h1, h2.trans (hP p' hp').2.1.2⟩
  have hz0 (κ : Fin 4) (h₁ : κ ≠ ν) (h₂ : κ ≠ μ) : z κ = 0 := by
    obtain ⟨p, hp, p', hp', h3, h4⟩ := hz κ
    rw [(hP p hp).2.2 κ h₁ h₂] at h3
    rw [(hP p' hp').2.2 κ h₁ h₂] at h4
    exact le_antisymm h4 h3
  have e : ofs x z = x + (z ν : ZMod n) • unit n ν + (z μ : ZMod n) • unit n μ := by
    funext κ
    rcases eq_or_ne κ ν with rfl | h₁
    · simp [ofs, unit, hνμ]
    · rcases eq_or_ne κ μ with rfl | h₂
      · simp [ofs, unit, h₁]
      · simp [ofs, unit, h₁, h₂, hz0 κ h₁ h₂]
  obtain ⟨a₀, a₁, a₂, a₃⟩ := plaqCorners_subset_iff.1 h
  obtain ⟨b₀, -, b₂, -⟩ := plaqCorners_subset_iff.1 h'
  rw [e]
  have c1 : z ν = -1 ∨ z ν = 0 ∨ z ν = 1 := by omega
  have c2 : z μ = 0 ∨ z μ = 1 := by omega
  rcases c1 with c1 | c1 | c1 <;> rcases c2 with c2 | c2 <;>
    simpa [c1, c2, ← sub_eq_add_neg] using by assumption

namespace SecondEntryForms.IsOfSizeOn

variable {S : Scales} {G : GaugeGroup N} {F : SecondEntryForms N S.size} {U : Config N S.size}
  {X T : Finset (Site S.size)} {j : ℕ} {β γ : ℝ}

/-- A value at the end of a bond is at most `2 γ`, if the value at its beginning is at most `γ`
and the transported difference at most `γ / a_j²`. -/
private theorem two_mul_le (hU : LatticeKappa.IsGField G U) {b : Bond S.size}
    {f : Form0 N S.size} (h₀ : S.spacing j ^ 2 * ‖f b.site‖ ≤ γ)
    (h : ‖Ad (U.val b) (f b.plus) - f b.site‖ ≤ γ / S.spacing j ^ 2) :
    S.spacing j ^ 2 * ‖f b.plus‖ ≤ 2 * γ := by
  have hj : 0 < S.spacing j ^ 2 := pow_pos (S.spacing_pos j) 2
  have h1 := norm_le_insert' (Ad (U.val b) (f b.plus)) (f b.site)
  rw [GaugeGroup.opNorm_Ad (hU.val_mem b)] at h1
  rw [le_div_iff₀ hj] at h
  linarith [mul_le_mul_of_nonneg_left h1 hj.le]

/-- **The transported difference of the values of `K` at the two plaquettes of an interior bond**
which begins in `T` is at most `γ / a_j²`, for any configuration `U`. -/
theorem norm_Ad_val_K_sub_le (h : F.IsOfSizeOn U X T j β γ) (hβ : 0 ≤ β)
    {b : Fin 4 × Site S.size} (hb : b ∈ innerBondsIn X) (hbT : b.2 ∈ T) {ν : Fin 4}
    (hν : ν ≠ b.1) : ‖Ad (U.val ⟨b.2, ν, false⟩) (F.K ν b.1 (b.2 - unit _ ν)) - F.K ν b.1 b.2‖ ≤
      γ / S.spacing j ^ 2 := by
  have hn : 2 < S.size := by linarith [S.four_mul_pow_lt_size (Nat.zero_le S.k), pow_zero S.L]
  obtain ⟨h₁, h₂⟩ := mem_innerBondsIn.1 hb ν hν
  have hγ : 0 ≤ γ := (by positivity : (0 : ℝ) ≤ _).trans (h.K_le b.2 hbT ν b.1 h₁)
  exact h.K_holder.norm_Ad_val_sub_le hβ (by positivity) (Nat.one_le_pow _ _ S.L_pos) hn (ν, b.1)
    ⟨b.2, ν, false⟩ hbT (h₂ (mem_plaqCorners_self _ _ _))
    fun _ hz ↦ ofs_mem_of_mem_boxHull_plaqCell hn hν h₁ h₂ hz

/-- **The value of `K` at the second plaquette of an interior bond**:
`a_j² ‖K_{νμ}(x - e_ν)‖ ≤ 2 γ`, for a bond which begins in `T`, whichever layer contains `x - e_ν`.
-/
theorem sq_mul_norm_K_sub_unit_le (h : F.IsOfSizeOn U X T j β γ) (hU : LatticeKappa.IsGField G U)
    (hβ : 0 ≤ β) {b : Fin 4 × Site S.size} (hb : b ∈ innerBondsIn X) (hbT : b.2 ∈ T) {ν : Fin 4}
    (hν : ν ≠ b.1) : S.spacing j ^ 2 * ‖F.K ν b.1 (b.2 - unit _ ν)‖ ≤ 2 * γ :=
  two_mul_le (b := ⟨b.2, ν, false⟩) (f := F.K ν b.1) hU
    (h.K_le b.2 hbT ν b.1 (mem_innerBondsIn.1 hb ν hν).1) (h.norm_Ad_val_K_sub_le hβ hb hbT hν)

/-- **The transported difference of the values of `ψ` at the ends of a bond** of `X` which begins in
`T` is at most `γ / a_j²`, for any configuration `U`. -/
theorem norm_Ad_val_ψ_sub_le (h : F.IsOfSizeOn U X T j β γ) (hβ : 0 ≤ β)
    {b : Fin 4 × Site S.size} (hb : b ∈ bondsIn X) (hbT : b.2 ∈ T) :
    ‖Ad (U.val ⟨b.2, b.1, true⟩) (F.ψ (b.2 + unit _ b.1)) - F.ψ b.2‖ ≤ γ / S.spacing j ^ 2 := by
  have hn : 2 < S.size := by linarith [S.four_mul_pow_lt_size (Nat.zero_le S.k), pow_zero S.L]
  obtain ⟨h₁, h₂⟩ := mem_bondsIn.1 hb
  have hγ : 0 ≤ γ := (by positivity : (0 : ℝ) ≤ _).trans (h.ψ_le b.2 hbT h₁)
  refine h.ψ_holder.norm_Ad_val_sub_le hβ (by positivity) (Nat.one_le_pow _ _ S.L_pos) hn ()
    ⟨b.2, b.1, true⟩ hbT h₂ fun z hz ↦ ?_
  rw [siteCell, Set.vadd_set_singleton, vadd_eq_add, add_zero, Set.singleton_union, boxHull_pair,
    displacement_site_plus hn ⟨b.2, b.1, true⟩] at hz
  have e : z = Pi.single b.1 (z b.1) := by
    funext κ
    rcases eq_or_ne κ b.1 with rfl | hκ
    · rw [Pi.single_eq_same]
    · have h3 := hz.1 κ
      have h4 := hz.2 κ
      simp [hκ] at h3 h4 ⊢
      omega
  have h5 : z b.1 = 0 ∨ z b.1 = 1 := by
    have h3 := hz.1 b.1
    have h4 := hz.2 b.1
    simp at h3 h4
    omega
  rw [e]
  rcases h5 with h5 | h5 <;> rw [h5]
  · rwa [Pi.single_zero, LatticePaths.ofs_zero]
  · rwa [← GridMaps.add_unit_eq_ofs]

/-- **The value of `ψ` at the end of a bond**: `a_j² ‖ψ(x + e_μ)‖ ≤ 2 γ`, for a bond of `X` which
begins in `T`, whichever layer contains its end. -/
theorem sq_mul_norm_ψ_add_unit_le (h : F.IsOfSizeOn U X T j β γ) (hU : LatticeKappa.IsGField G U)
    (hβ : 0 ≤ β) {b : Fin 4 × Site S.size} (hb : b ∈ bondsIn X) (hbT : b.2 ∈ T) :
    S.spacing j ^ 2 * ‖F.ψ (b.2 + unit _ b.1)‖ ≤ 2 * γ :=
  two_mul_le (b := ⟨b.2, b.1, true⟩) (f := F.ψ) hU (h.ψ_le b.2 hbT (mem_bondsIn.1 hb).1)
    (h.norm_Ad_val_ψ_sub_le hβ hb hbT)

end SecondEntryForms.IsOfSizeOn

end CoreLean.WilsonLoop
