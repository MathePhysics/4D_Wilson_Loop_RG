module

public import CoreLean.WilsonLoop.Core.ChangeOfBackground
public import CoreLean.WilsonLoop.Core.CurrentMoveForms
public import CoreLean.WilsonLoop.Core.DeepMembershipPairs
public import CoreLean.WilsonLoop.Core.HolderNeighbour
public import CoreLean.WilsonLoop.Core.SiteNeighbourhood
public import CoreLean.WilsonLoop.Core.StepWordExpansion

/-!
# The forms of a second entry, multiplied by a cut-off function

If `𝐉 = D^*_U K + D_U ψ + p` and `χ` is a function of the sites, then
`χ𝐉 = D^*_U(χK) + D_U(χψ) + p'`, where `p'` is `χp` and the products of `K` and `ψ` with the first
differences of `χ` (Core, the proof of `lem:cut-source-size`: "the commutator of the cut-off with
the difference being a product of `K` and of a difference of `θ²`").  If these differences are at
most `κ/a_h`, the five numbers of the forms of `χ𝐉` are at most `(1 + 8κ)` times those of `𝐉`, in
every unit `a_j`, `j ≤ h`.

## Main definitions

* `SecondEntryForms.cutoff`: the forms of `χ𝐉`.

## Main statements

* `SecondEntryForms.IsFormOf.cutoff`: they are forms of `χ𝐉`, on a set `X` on which `χ` vanishes
  next to the complement of the set where the forms of `𝐉` are given.
* `SecondEntryForms.IsOfSizeOn.cutoff`, `SecondEntryForms.IsOfUnitSizeOn.cutoff`: their numbers.

## References

* Core `lem:cut-source-size`, `def:local-divergence-form`, `eq:local-divergence-size`.
-/

@[expose] public section

open Finset

open scoped Pointwise Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks Transports LatticePaths

variable {N : ℕ}

/-! ### The boxes of the cells of a pair of sites -/

/-- **The box of the cells of a pair of sites lies near the first site**, for cells with offsets
between `0` and `2`, as those of a site and of a plaquette. -/
theorem ofs_mem_siteNbhd_of_mem_boxHull {n : ℕ} [NeZero n] {cell : Set (Fin 4 → ℤ)}
    (hc : ∀ o ∈ cell, ∀ ν, o ν ∈ Set.Icc 0 2) {x x' : Site n} {z : Fin 4 → ℤ}
    (hz : z ∈ boxHull (cell ∪ (displacement x x' +ᵥ cell))) :
    ofs x z ∈ siteNbhd {x} (d1 x x' + 2) := by
  have hd (ν : Fin 4) : |displacement x x' ν| ≤ d1 x x' := by
    rw [Int.abs_eq_natAbs, natAbs_displacement]
    exact_mod_cast single_le_sum (f := fun ν ↦ cd (x ν - x' ν)) (fun _ _ ↦ Nat.zero_le _)
      (mem_univ ν)
  have key {p : Fin 4 → ℤ} (hp : p ∈ cell ∪ (displacement x x' +ᵥ cell)) (ν : Fin 4) :
      |p ν| ≤ d1 x x' + 2 := by
    have := abs_le.1 (hd ν)
    rcases hp with hp | ⟨o, ho, rfl⟩
    · have := hc p hp ν
      exact abs_le.2 ⟨by linarith [this.1], by linarith [this.2]⟩
    · have := hc o ho ν
      simp only [vadd_eq_add, Pi.add_apply]
      exact abs_le.2 ⟨by linarith [this.1], by linarith [this.2]⟩
  refine mem_siteNbhd.2 ⟨x, mem_singleton_self x, ?_⟩
  refine Finset.sup_le fun ν _ ↦ ?_
  have e : ofs x z ν - x ν = ((z ν : ℤ) : ZMod n) := by simp [ofs]
  rw [e]
  refine (cd_intCast_le _).trans ?_
  obtain ⟨p, hp, p', hp', h₁, h₂⟩ := hz ν
  zify
  exact abs_le.2 ⟨(abs_le.1 (key hp ν)).1.trans h₁, h₂.trans (abs_le.1 (key hp' ν)).2⟩

theorem mem_Icc_of_mem_plaqCell {μ ν : Fin 4} {o : Fin 4 → ℤ} (ho : o ∈ plaqCell μ ν) (κ : Fin 4) :
    o κ ∈ Set.Icc 0 2 := by
  simp only [plaqCell, Set.mem_insert_iff, Set.mem_singleton_iff] at ho
  rcases ho with rfl | rfl | rfl | rfl <;> refine ⟨?_, ?_⟩ <;>
    simp only [Pi.zero_apply, Pi.add_apply, Pi.single_apply] <;> (try split_ifs) <;> norm_num

theorem mem_Icc_of_mem_siteCell {o : Fin 4 → ℤ} (ho : o ∈ siteCell) (κ : Fin 4) :
    o κ ∈ Set.Icc 0 2 := by
  obtain rfl := ho
  simp

/-! ### Hölder bounds -/

/-- **The Hölder bound of a product with a cut-off function** `χ`, `0 ≤ χ ≤ 1`, whose increments are
at most `κ|x - z|₁/s'`, at a scale `s ≤ s'`: at a first site `x` the increments of `χf` are at most
`(1 + κ)c(|x - x'|₁/s)^β`, if those of `f` and `‖f(x)‖` are bounded by `c`.  The bounds of `f` are
used only if `χ` does not vanish within the distance `s` of `x`. -/
theorem HolderBoundOn.cutoff {n : ℕ} [NeZero n] {U : Config N n} {X X₀ : Finset (Site n)}
    {s s' : ℕ} {ι : Type*} {cell : ι → Set (Fin 4 → ℤ)} {f : ι → Form0 N n} {c β κ : ℝ}
    {χ : Site n → ℝ} {x : Site n} (hs : 0 < s) (hβ₁ : β ≤ 1) (hc : 0 ≤ c)
    (hκ : 0 ≤ κ) (hχ : ∀ z, χ z ∈ Set.Icc 0 1)
    (hχ' : ∀ z z', |χ z - χ z'| ≤ κ * ((d1 z z' : ℝ) / s'))
    (hcell : ∀ i, 0 ∈ cell i ∧ ∀ o ∈ cell i, ∀ ν, o ν ∈ Set.Icc 0 2)
    (hss : ∀ z, χ z ≠ 0 → d1 x z ≤ s → s ≤ s')
    (hm : ∀ z, χ z ≠ 0 → d1 x z ≤ s → siteNbhd {x} (s + 2) ⊆ X₀)
    (hf : ∀ z, χ z ≠ 0 → d1 x z ≤ s → HolderBoundOn U X₀ {x} s cell f c β)
    (hfx : ∀ z, χ z ≠ 0 → d1 x z ≤ s → ∀ i, ‖f i x‖ ≤ c) :
    HolderBoundOn U X {x} s cell (fun i z ↦ (χ z : ℂ) • f i z) ((1 + κ) * c) β := by
  intro i y x' γ hy hx' hγ h0 hd hX
  obtain rfl := mem_singleton.1 hy
  have hr : 0 ≤ ((d1 y x' : ℝ) / s) ^ β := by positivity
  by_cases h : χ y = 0 ∧ χ x' = 0
  · simp only [h.1, h.2, Complex.ofReal_zero, zero_smul, Ad, mul_zero, zero_mul, sub_zero,
      norm_zero]
    positivity
  obtain ⟨z, hz, hyz⟩ : ∃ z, χ z ≠ 0 ∧ d1 y z ≤ s := by
    rw [not_and_or] at h
    exact h.elim (fun h ↦ ⟨y, h, by simp [d1_self]⟩) fun h ↦ ⟨x', h, hd⟩
  have hsub := hm z hz hyz
  have h₁ := hf z hz hyz i y x' γ hy (hsub (by
      rw [← ofs_displacement y x']
      exact siteNbhd_mono subset_rfl (Nat.add_le_add_right hd 2)
        (ofs_mem_siteNbhd_of_mem_boxHull (hcell i).2
          (subset_boxHull _ (Or.inr ⟨0, (hcell i).1, by simp⟩))))) hγ h0 hd
    fun w hw ↦ hsub (siteNbhd_mono subset_rfl (Nat.add_le_add_right hd 2)
      (ofs_mem_siteNbhd_of_mem_boxHull (hcell i).2 hw))
  have h₂ : |χ x' - χ y| ≤ κ * ((d1 y x' : ℝ) / s) ^ β := by
    rw [abs_sub_comm]
    refine (hχ' y x').trans (mul_le_mul_of_nonneg_left ?_ hκ)
    have hs₀ : (0 : ℝ) < s := by exact_mod_cast hs
    have h₃ : (d1 y x' : ℝ) / s ≤ 1 := (div_le_one hs₀).2 (by exact_mod_cast hd)
    have hss' : (s : ℝ) ≤ s' := by exact_mod_cast hss z hz hyz
    calc (d1 y x' : ℝ) / s' ≤ d1 y x' / s := by gcongr
      _ = ((d1 y x' : ℝ) / s) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_ge (by positivity) h₃ hβ₁
  have e : Ad (U.hol γ) ((χ x' : ℂ) • f i x') - (χ y : ℂ) • f i y =
      (χ x' : ℂ) • (Ad (U.hol γ) (f i x') - f i y) + ((χ x' - χ y : ℝ) : ℂ) • f i y := by
    rw [Ad_smul, smul_sub, Complex.ofReal_sub, sub_smul]
    abel
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (hχ x').1,
    Real.norm_eq_abs]
  calc _ ≤ 1 * (c * ((d1 y x' : ℝ) / s) ^ β) + κ * ((d1 y x' : ℝ) / s) ^ β * c :=
        add_le_add (mul_le_mul (hχ x').2 h₁ (norm_nonneg _) zero_le_one)
          (mul_le_mul h₂ (hfx z hz hyz i) (norm_nonneg _) (by positivity))
    _ = _ := by ring

/-! ### The forms -/

namespace SecondEntryForms

variable {n : ℕ}

/-- **The forms of `χ𝐉`** (Core, the proof of `lem:cut-source-size`), for forms `K`, `ψ`, `p` of
`𝐉` over the configuration `U` and a function `χ` of the sites: `χK`, `χψ`, and the remainder
`p' = χ(D^*_U K + D_U ψ + p) - D^*_U(χK) - D_U(χψ)` (`cutoff_p_apply`). -/
def cutoff (F : SecondEntryForms N n) (a : ℂ) (U : Config N n) (χ : Site n → ℝ) :
    SecondEntryForms N n where
  K μ ν x := (χ x : ℂ) • F.K μ ν x
  ψ x := (χ x : ℂ) • F.ψ x
  p μ x := (χ x : ℂ) • (Ds2 a U F.K μ x + D0 a U F.ψ μ x + F.p μ x) -
    Ds2 a U (fun μ ν x ↦ (χ x : ℂ) • F.K μ ν x) μ x - D0 a U (fun x ↦ (χ x : ℂ) • F.ψ x) μ x

variable {F : SecondEntryForms N n} {a : ℂ} {U : Config N n} {χ : Site n → ℝ}

@[simp]
theorem cutoff_K_apply (μ ν : Fin 4) (x : Site n) :
    (F.cutoff a U χ).K μ ν x = (χ x : ℂ) • F.K μ ν x := rfl

@[simp]
theorem cutoff_ψ_apply (x : Site n) : (F.cutoff a U χ).ψ x = (χ x : ℂ) • F.ψ x := rfl

/-- **The commutator of the cut-off with the differences** (Core, the proof of
`lem:cut-source-size`): `p' - χp` is a sum of products of `K` and `ψ` at the neighbouring sites with
the first differences of `χ`. -/
theorem cutoff_p_apply (μ : Fin 4) (x : Site n) :
    (F.cutoff a U χ).p μ x = (χ x : ℂ) • F.p μ x -
      (∑ ν, if ν ≠ μ then ((χ (x - unit n ν) - χ x : ℝ) : ℂ) •
        (a⁻¹ • Ad (U.val ⟨x, ν, false⟩) (F.K ν μ (x - unit n ν))) else 0) -
      ((χ (x + unit n μ) - χ x : ℝ) : ℂ) • (a⁻¹ • Ad (U μ x) (F.ψ (x + unit n μ))) := by
  have h₁ : Ds2 a U (fun μ ν x ↦ (χ x : ℂ) • F.K μ ν x) μ x = (χ x : ℂ) • Ds2 a U F.K μ x +
      ∑ ν, if ν ≠ μ then ((χ (x - unit n ν) - χ x : ℝ) : ℂ) •
        (a⁻¹ • Ad (U.val ⟨x, ν, false⟩) (F.K ν μ (x - unit n ν))) else 0 := by
    simp only [Ds2, Dbw, smul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun ν _ ↦ ?_
    split_ifs
    · rw [Ad_smul, Complex.ofReal_sub]
      module
    · simp
  have h₂ : D0 a U (fun x ↦ (χ x : ℂ) • F.ψ x) μ x = (χ x : ℂ) • D0 a U F.ψ μ x +
      ((χ (x + unit n μ) - χ x : ℝ) : ℂ) • (a⁻¹ • Ad (U μ x) (F.ψ (x + unit n μ))) := by
    simp only [D0, Dfw]
    rw [Ad_smul, Complex.ofReal_sub]
    module
  simp only [cutoff, h₁, h₂]
  module

/-- The remainder vanishes where `χ` vanishes at the site and its neighbours. -/
theorem cutoff_p_eq_zero {μ : Fin 4} {x : Site n} (h₀ : χ x = 0) (h₁ : χ (x + unit n μ) = 0)
    (h₂ : ∀ ν, ν ≠ μ → χ (x - unit n ν) = 0) : (F.cutoff a U χ).p μ x = 0 := by
  rw [cutoff_p_apply, h₀, h₁, sum_eq_zero fun ν _ ↦ ?_]
  · simp
  · split_ifs with hν
    · simp [h₂ ν hν]
    · rfl

variable [NeZero n] {G : GaugeGroup N} {X X₀ : Finset (Site n)} {J : Form1 N n}

omit [NeZero n] in
/-- A bond with a neighbouring site at which `χ` does not vanish, or `χ` vanishes at all of them. -/
private theorem exists_ne_zero_or (χ : Site n → ℝ) (μ : Fin 4) (x : Site n) :
    (∃ z, χ z ≠ 0 ∧ (z = x ∨ z = x + unit n μ ∨ ∃ ν, ν ≠ μ ∧ z = x - unit n ν)) ∨
      χ x = 0 ∧ χ (x + unit n μ) = 0 ∧ ∀ ν, ν ≠ μ → χ (x - unit n ν) = 0 := by
  by_contra! h
  exact (h.2 (by_contra fun h' ↦ (h.1 _ h').1 rfl)
    (by_contra fun h' ↦ (h.1 _ h').2.1 rfl)).elim fun ν hν ↦ (h.1 _ hν.2).2.2 ν hν.1 rfl

/-- **The forms of `χ𝐉`**: if `F` are forms of `𝐉` on `X₀`, and every site of `X` at which `χ` does
not vanish has its neighbours in `X` within the distance `2` in `X₀`, then `F.cutoff a U χ` are forms of
`χ𝐉` on `X`. -/
theorem IsFormOf.cutoff (hG : G.LieInput) (hF : F.IsFormOf G a U X₀ fun b ↦ J b.1.1 b.1.2)
    (hU : ∀ b ∈ bondsIn X₀, U b.1 b.2 ∈ G.complexified)
    (hm : ∀ x ∈ X, χ x ≠ 0 → siteNbhd {x} 2 ∩ X ⊆ X₀) :
    (F.cutoff a U χ).IsFormOf G a U X fun b ↦ (χ b.1.2 : ℂ) • J b.1.1 b.1.2 := by
  have hzero : (0 : Matrix (Fin N) (Fin N) ℂ) ∈ G.lieC := (G.lieCSubmodule hG).zero_mem
  have hK {x : Site n} {μ ν : Fin 4} (hp : plaqCorners x μ ν ⊆ X) (hx : χ x ≠ 0) :
      plaqCorners x μ ν ⊆ X₀ := by
    have hs : plaqCorners x μ ν ⊆ siteNbhd {x} 2 := plaqCorners_subset_of_plaqCell fun z hz ↦ by
      have := ofs_mem_siteNbhd_of_mem_boxHull (x := x) (x' := x)
        (fun _ ho ↦ mem_Icc_of_mem_plaqCell ho) (subset_boxHull _ (Or.inl hz))
      simpa [d1_self] using this
    exact (subset_inter hs hp).trans (hm x (hp (mem_plaqCorners_self _ _ _)) hx)
  -- an interior bond of `X` is one of `X₀`, or `χ` vanishes at the site and its neighbours
  have hb₀ {b : Fin 4 × Site n} (hb : b ∈ innerBondsIn X) : b ∈ innerBondsIn X₀ ∨
      χ b.2 = 0 ∧ χ (b.2 + unit n b.1) = 0 ∧ ∀ ν, ν ≠ b.1 → χ (b.2 - unit n ν) = 0 := by
    refine (exists_ne_zero_or χ b.1 b.2).imp_left fun ⟨z, hz, h⟩ ↦ ?_
    obtain ⟨ν₀, hν₀⟩ := exists_ne b.1
    have h' : z ∈ X ∧ dinf b.2 z ≤ 1 := by
      have hbX := mem_bondsIn.1 (innerBondsIn_subset_bondsIn X hb)
      rcases h with rfl | rfl | ⟨ν, hν, rfl⟩
      · exact ⟨hbX.1, by simp⟩
      · exact ⟨hbX.2, by rw [dinf_comm]; exact dinf_add_unit _ _⟩
      · exact ⟨(mem_innerBondsIn.1 hb ν hν).2 (mem_plaqCorners_self _ _ _), by
          rw [dinf_comm]; exact dinf_sub_unit _ _⟩
    have hs : siteNbhd {b.2} 1 ∩ X ⊆ X₀ := fun w hw ↦ by
      obtain ⟨y, hy, hwy⟩ := mem_siteNbhd.1 (mem_inter.1 hw).1
      obtain rfl := mem_singleton.1 hy
      exact hm z h'.1 hz (mem_inter.2 ⟨mem_siteNbhd.2 ⟨z, mem_singleton_self z,
        (dinf_triangle _ _ _).trans (add_le_add hwy h'.2)⟩, (mem_inter.1 hw).2⟩)
    have h₁ := mem_innerBondsIn.1 (mk_mem_innerBondsIn_siteNbhd (mem_singleton_self b.2) b.1)
    have h₂ := mem_innerBondsIn.1 hb
    exact mem_innerBondsIn.2 fun ν hν ↦ ⟨(subset_inter (h₁ ν hν).1 (h₂ ν hν).1).trans hs,
      (subset_inter (h₁ ν hν).2 (h₂ ν hν).2).trans hs⟩
  have heq (b : Fin 4 × Site n) (hb : b ∈ innerBondsIn X) : (χ b.2 : ℂ) • J b.1 b.2 =
      Ds2 a U (F.cutoff a U χ).K b.1 b.2 + D0 a U (F.cutoff a U χ).ψ b.1 b.2 +
        (F.cutoff a U χ).p b.1 b.2 := by
    have e : Ds2 a U (F.cutoff a U χ).K b.1 b.2 + D0 a U (F.cutoff a U χ).ψ b.1 b.2 +
        (F.cutoff a U χ).p b.1 b.2 =
          (χ b.2 : ℂ) • (Ds2 a U F.K b.1 b.2 + D0 a U F.ψ b.1 b.2 + F.p b.1 b.2) := by
      simp only [SecondEntryForms.cutoff]
      abel
    rw [e]
    rcases hb₀ hb with h | h
    · rw [← hF.eq b h]
    · simp [h.1]
  have hK' : ∀ x μ ν, plaqCorners x μ ν ⊆ X → (F.cutoff a U χ).K μ ν x ∈ G.lieC := fun x μ ν hp ↦ by
    by_cases hx : χ x = 0
    · simpa [hx] using hzero
    · exact (G.lieCSubmodule hG).smul_mem _ (hF.K_mem x μ ν (hK hp hx))
  refine ⟨hK', fun x μ ν hp ↦ ?_, fun x hx ↦ ?_, fun b hb ↦ ?_, heq⟩
  · by_cases hx : χ x = 0
    · simp [hx]
    · rw [cutoff_K_apply, cutoff_K_apply, hF.K_antisymm x μ ν (hK hp hx), smul_neg]
  · by_cases h : χ x = 0
    · simpa [h] using hzero
    · exact (G.lieCSubmodule hG).smul_mem _
        (hF.ψ_mem x (hm x hx h (mem_inter.2 ⟨subset_siteNbhd _ _ (mem_singleton_self x), hx⟩)))
  · rcases hb₀ hb with h | h
    · have hbX := mem_bondsIn.1 (innerBondsIn_subset_bondsIn X₀ h)
      have hlie {c : ℂ} {Z} (hZ : Z ∈ G.lieC) : c • Z ∈ G.lieC :=
        (G.lieCSubmodule hG).smul_mem c hZ
      rw [cutoff_p_apply]
      refine (G.lieCSubmodule hG).sub_mem ((G.lieCSubmodule hG).sub_mem (hlie (hF.p_mem b h))
        ((G.lieCSubmodule hG).sum_mem fun ν _ ↦ ?_)) (hlie (hlie (GaugeGroup.Ad_mem_lieC hG
          (hU b (innerBondsIn_subset_bondsIn X₀ h)) (hF.ψ_mem _ hbX.2))))
      split_ifs with hν
      · have hp := (mem_innerBondsIn.1 h ν hν).2
        refine hlie (hlie (GaugeGroup.Ad_mem_lieC hG ?_ (hF.K_mem _ _ _ hp)))
        have hν' : (ν, b.2 - unit n ν) ∈ bondsIn X₀ := mem_bondsIn.2
          ⟨hp (mem_plaqCorners_self _ _ _), by
            simpa using (mem_innerBondsIn.1 h ν hν).1 (mem_plaqCorners_self _ _ _)⟩
        simpa [Config.val] using inv_mem (hU _ hν')
      · exact hzero
    · rw [cutoff_p_eq_zero h.1 h.2.1 h.2.2]
      exact hzero

/-! ### The five numbers -/

section Size

variable {S : Scales} {F : SecondEntryForms N S.size} {U : Config N S.size}
  {X X₀ : Finset (Site S.size)} {χ : Site S.size → ℝ} {β γ κ : ℝ} {h : ℕ}

/-- A term of the commutator, with a difference of `χ` along a bond. -/
private theorem pow_mul_norm_smul_smul_Ad_le {j : ℕ} (hκ : 0 ≤ κ)
    (hχ' : ∀ z z', |χ z - χ z'| ≤ κ * ((d1 z z' : ℝ) / (S.L : ℝ) ^ h)) (hjh : j ≤ h)
    {y w : Site S.size} (hw : d1 w y ≤ 1) {u : (Matrix (Fin N) (Fin N) ℂ)ˣ} (hu : u ∈ G.carrier)
    {Z : Matrix (Fin N) (Fin N) ℂ} (hZ : S.spacing j ^ 2 * ‖Z‖ ≤ 2 * γ) :
    S.spacing j ^ 3 * ‖((χ w - χ y : ℝ) : ℂ) • ((S.spacing 0 : ℂ)⁻¹ • Ad u Z)‖ ≤ 2 * κ * γ := by
  have h₀ := S.spacing_pos 0
  have hj := S.spacing_pos j
  have hL : (0 : ℝ) < (S.L : ℝ) ^ j := pow_pos (by exact_mod_cast S.L_pos) j
  have hLh : (S.L : ℝ) ^ j ≤ (S.L : ℝ) ^ h := pow_le_pow_right₀ (by exact_mod_cast S.L_pos) hjh
  have hsp : S.spacing j = S.L ^ j * S.spacing 0 := S.spacing_eq_pow_mul j
  have h₁ : |χ w - χ y| ≤ κ / (S.L : ℝ) ^ j := by
    refine (hχ' w y).trans ?_
    rw [div_eq_mul_one_div κ]
    have : (d1 w y : ℝ) ≤ 1 := by exact_mod_cast hw
    gcongr
  rw [norm_smul, norm_smul, GaugeGroup.opNorm_Ad hu, norm_inv, Complex.norm_real,
    Complex.norm_real, Real.norm_of_nonneg h₀.le, Real.norm_eq_abs]
  calc _ ≤ S.spacing j ^ 3 * (κ / (S.L : ℝ) ^ j * ((S.spacing 0)⁻¹ * ‖Z‖)) := by gcongr
    _ = κ * (S.spacing j ^ 2 * ‖Z‖) := by
      rw [hsp]
      field_simp
    _ ≤ κ * (2 * γ) := by gcongr
    _ = _ := by ring

/-- The remainder `p'` of the forms of `χ𝐉` at an interior bond of the set of the forms of `𝐉`. -/
private theorem pow_mul_norm_cutoff_p_le {y : Site S.size} {μ : Fin 4} {j : ℕ} (hβ₀ : 0 ≤ β)
    (hκ : 0 ≤ κ) (hU : LatticeKappa.IsGField G U) (hχ : ∀ z, χ z ∈ Set.Icc 0 1)
    (hχ' : ∀ z z', |χ z - χ z'| ≤ κ * ((d1 z z' : ℝ) / (S.L : ℝ) ^ h)) (hjh : j ≤ h)
    (hb : (μ, y) ∈ innerBondsIn X₀) (hF : F.IsOfSizeOn U X₀ {y} j β γ) :
    S.spacing j ^ 3 * ‖(F.cutoff (S.spacing 0 : ℂ) U χ).p μ y‖ ≤ (1 + 8 * κ) * γ := by
  have hj := S.spacing_pos j
  have hn : 2 < S.size := by linarith [S.four_mul_pow_lt_size (Nat.zero_le S.k), pow_zero S.L]
  have hy := mem_singleton_self y
  have h₁ : S.spacing j ^ 3 * ‖(χ y : ℂ) • F.p μ y‖ ≤ γ := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (hχ y).1]
    exact (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (norm_nonneg _) (hχ y).2)
      (by positivity)).trans (hF.p_le (μ, y) hb hy)
  have hK (ν : Fin 4) (hν : ν ≠ μ) := pow_mul_norm_smul_smul_Ad_le hκ hχ' hjh
    (w := y - unit _ ν) (by rw [d1_comm]; exact (d1_site_plus hn ⟨y, ν, false⟩).le)
    (hU.val_mem ⟨y, ν, false⟩) (hF.sq_mul_norm_K_sub_unit_le hU hβ₀ hb hy hν)
  have h₂ : S.spacing j ^ 3 * ‖∑ ν, if ν ≠ μ then ((χ (y - unit _ ν) - χ y : ℝ) : ℂ) •
      ((S.spacing 0 : ℂ)⁻¹ • Ad (U.val ⟨y, ν, false⟩) (F.K ν μ (y - unit _ ν))) else 0‖ ≤
        3 * (2 * κ * γ) := by
    rw [← sum_filter, filter_ne']
    refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)).trans ?_
    rw [mul_sum]
    calc _ ≤ ∑ _ν ∈ univ.erase μ, 2 * κ * γ := sum_le_sum fun ν hν ↦ hK ν (ne_of_mem_erase hν)
      _ = _ := by
        rw [sum_const, card_erase_of_mem (mem_univ μ), card_univ, Fintype.card_fin]
        norm_num
  have h₃ := pow_mul_norm_smul_smul_Ad_le hκ hχ' hjh (w := y + unit _ μ)
    (by rw [d1_comm]; exact (d1_site_plus hn ⟨y, μ, true⟩).le) (hU μ y)
    (hF.sq_mul_norm_ψ_add_unit_le hU hβ₀ (innerBondsIn_subset_bondsIn X₀ hb) hy)
  rw [cutoff_p_apply]
  refine (mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans
    (add_le_add_left (norm_sub_le _ _) _)) (by positivity)).trans ?_
  rw [mul_add, mul_add]
  linarith

/-- **The five numbers of the forms of `χ𝐉` at a site `x`** (Core, the proof of
`lem:cut-source-size`), in a unit `a_j`, `j ≤ h`, for `0 ≤ χ ≤ 1` with first differences of at most
`κ/a_h`: they are at most `(1 + 8κ)` times those of `𝐉`.  If `χ` vanishes within the distance `a_j`
of `x` nothing is asked of the forms of `𝐉`, and otherwise the sites within `a_j + 2a₀` of `x` lie
in the set `X₀` on which these numbers are formed. -/
theorem IsOfSizeOn.cutoff {x : Site S.size} {j : ℕ} (hβ₀ : 0 ≤ β) (hβ₁ : β ≤ 1) (hγ : 0 ≤ γ)
    (hκ : 0 ≤ κ) (hU : LatticeKappa.IsGField G U) (hχ : ∀ z, χ z ∈ Set.Icc 0 1)
    (hχ' : ∀ z z', |χ z - χ z'| ≤ κ * ((d1 z z' : ℝ) / (S.L : ℝ) ^ h))
    (hjh : ∀ z, χ z ≠ 0 → d1 x z ≤ S.L ^ j → j ≤ h)
    (hm : ∀ z, χ z ≠ 0 → d1 x z ≤ S.L ^ j → siteNbhd {x} (S.L ^ j + 2) ⊆ X₀)
    (hF : ∀ z, χ z ≠ 0 → d1 x z ≤ S.L ^ j → F.IsOfSizeOn U X₀ {x} j β γ) :
    (F.cutoff (S.spacing 0 : ℂ) U χ).IsOfSizeOn U X {x} j β ((1 + 8 * κ) * γ) := by
  have h₀ := S.spacing_pos 0
  have hj := S.spacing_pos j
  have hL : (0 : ℝ) < (S.L : ℝ) ^ j := pow_pos (by exact_mod_cast S.L_pos) j
  have hLj : 1 ≤ S.L ^ j := Nat.one_le_pow _ _ S.L_pos
  have hn : 2 < S.size := by linarith [S.four_mul_pow_lt_size (Nat.zero_le S.k), pow_zero S.L]
  have hc : 1 + κ ≤ 1 + 8 * κ := by linarith
  have hγ' : γ ≤ (1 + 8 * κ) * γ := le_mul_of_one_le_left hγ (by linarith)
  have hself (hx : χ x ≠ 0) := hF x hx (by simp [d1_self])
  have hcorners (h : siteNbhd {x} (S.L ^ j + 2) ⊆ X₀) (μ ν : Fin 4) : plaqCorners x μ ν ⊆ X₀ :=
    plaqCorners_subset_of_plaqCell fun z hz ↦ h (siteNbhd_mono subset_rfl (by simp [d1_self])
      (ofs_mem_siteNbhd_of_mem_boxHull (x' := x) (fun _ ho ↦ mem_Icc_of_mem_plaqCell ho)
        (subset_boxHull _ (Or.inl hz))))
  have hxX₀ (h : siteNbhd {x} (S.L ^ j + 2) ⊆ X₀) : x ∈ X₀ :=
    h (subset_siteNbhd _ _ (mem_singleton_self x))
  have hdiv {t : ℝ} (ht : S.spacing j ^ 2 * t ≤ γ) : t ≤ γ / S.spacing j ^ 2 :=
    (le_div_iff₀' (by positivity)).2 ht
  -- a product of `χ(x)` and a value which is bounded where `χ(x) ≠ 0`
  have hmul {t : ℕ} {Z : Matrix (Fin N) (Fin N) ℂ} (hZ : χ x ≠ 0 → S.spacing j ^ t * ‖Z‖ ≤ γ) :
      S.spacing j ^ t * ‖(χ x : ℂ) • Z‖ ≤ γ := by
    by_cases hx : χ x = 0
    · simpa [hx] using hγ
    · rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (hχ x).1]
      exact (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (norm_nonneg _) (hχ x).2)
        (by positivity)).trans (hZ hx)
  refine ⟨fun y hy μ ν _ ↦ ?_, ?_, fun y hy _ ↦ ?_, ?_, fun b hb hbx ↦ ?_⟩
  · obtain rfl := mem_singleton.1 hy
    exact (hmul fun hx ↦ (hself hx).K_le y hy μ ν
      (hcorners (hm y hx (by simp [d1_self])) μ ν)).trans hγ'
  · refine (HolderBoundOn.cutoff (f := fun i : Fin 4 × Fin 4 ↦ F.K i.1 i.2) (X₀ := X₀) hLj
      hβ₁ (by positivity) hκ hχ (s' := S.L ^ h) (by simpa using hχ')
      (fun i ↦ ⟨zero_mem_plaqCell _ _, fun _ ho ↦ mem_Icc_of_mem_plaqCell ho⟩)
      (fun z hz hd ↦ Nat.pow_le_pow_right S.L_pos (hjh z hz hd)) hm
      (fun z hz hd ↦ (hF z hz hd).K_holder) fun z hz hd i ↦ hdiv ((hF z hz hd).K_le x
        (mem_singleton_self x) i.1 i.2 (hcorners (hm z hz hd) _ _))).mono_const ?_
    rw [mul_div_assoc]
    gcongr
  · obtain rfl := mem_singleton.1 hy
    exact (hmul fun hx ↦ (hself hx).ψ_le y hy (hxX₀ (hm y hx (by simp [d1_self])))).trans hγ'
  · refine (HolderBoundOn.cutoff (f := fun _ : Unit ↦ F.ψ) (X₀ := X₀) hLj
      hβ₁ (by positivity) hκ hχ (s' := S.L ^ h) (by simpa using hχ')
      (fun _ ↦ ⟨zero_mem_siteCell, fun _ ho ↦ mem_Icc_of_mem_siteCell ho⟩)
      (fun z hz hd ↦ Nat.pow_le_pow_right S.L_pos (hjh z hz hd)) hm
      (fun z hz hd ↦ (hF z hz hd).ψ_holder) fun z hz hd _ ↦ hdiv ((hF z hz hd).ψ_le x
        (mem_singleton_self x) (hxX₀ (hm z hz hd)))).mono_const ?_
    rw [mul_div_assoc]
    gcongr
  · obtain ⟨μ, y⟩ := b
    obtain rfl : y = x := mem_singleton.1 hbx
    rcases exists_ne_zero_or χ μ y with ⟨z, hz, h'⟩ | h'
    swap
    · rw [cutoff_p_eq_zero h'.1 h'.2.1 h'.2.2, norm_zero, mul_zero]
      positivity
    have hd : d1 y z ≤ 1 := by
      rcases h' with rfl | rfl | ⟨ν, -, rfl⟩
      · simp [d1_self]
      · exact (d1_site_plus hn ⟨y, μ, true⟩).le
      · exact (d1_site_plus hn ⟨y, ν, false⟩).le
    have hX₀ := hm z hz (hd.trans hLj)
    have hFz := hF z hz (hd.trans hLj)
    have hb₀ : (μ, y) ∈ innerBondsIn X₀ := innerBondsIn_mono
      ((siteNbhd_mono subset_rfl (hLj.trans (Nat.le_add_right _ 2))).trans hX₀)
      (mk_mem_innerBondsIn_siteNbhd (mem_singleton_self y) μ)
    exact pow_mul_norm_cutoff_p_le hβ₀ hκ hU hχ hχ' (hjh z hz (hd.trans hLj)) hb₀ hFz

/-- **The five numbers of the forms of `χ𝐉` in the units of the sites** of a sequence `D` (Core, the
proof of `lem:cut-source-size`): if every site of `X` within its unit of a site at which `χ` does
not vanish has a unit of at most `a_h` and lies in `X₀` with the sites within `a_h + 2a₀` of it. -/
theorem IsOfUnitSizeOn.cutoff {e R : ℕ} {he : e ≤ S.mT} {D : DomainSeq S e he R} (hβ₀ : 0 ≤ β)
    (hβ₁ : β ≤ 1) (hγ : 0 ≤ γ) (hκ : 0 ≤ κ) (hU : LatticeKappa.IsGField G U)
    (hχ : ∀ z, χ z ∈ Set.Icc 0 1)
    (hχ' : ∀ z z', |χ z - χ z'| ≤ κ * ((d1 z z' : ℝ) / (S.L : ℝ) ^ h))
    (hm : ∀ x ∈ X, ∀ z, χ z ≠ 0 → d1 x z ≤ S.L ^ D.toDomSeq.sc x →
      D.toDomSeq.sc x ≤ h ∧ siteNbhd {x} (S.L ^ h + 2) ⊆ X₀)
    (hF : F.IsOfUnitSizeOn D U X₀ β γ) :
    (F.cutoff (S.spacing 0 : ℂ) U χ).IsOfUnitSizeOn D U X β ((1 + 8 * κ) * γ) := fun x hx ↦ by
  exact IsOfSizeOn.cutoff hβ₀ hβ₁ hγ hκ hU hχ hχ' (fun z hz hd ↦ (hm x hx z hz hd).1)
    (fun z hz hd ↦ (siteNbhd_mono subset_rfl (Nat.add_le_add_right
      (Nat.pow_le_pow_right S.L_pos (hm x hx z hz hd).1) 2)).trans (hm x hx z hz hd).2)
    fun z hz hd ↦ hF x ((hm x hx z hz hd).2 (subset_siteNbhd _ _ (mem_singleton_self x)))

end Size

end SecondEntryForms

end CoreLean.WilsonLoop
