module

public import CoreLean.WilsonLoop.Core.CutoffForms
public import CoreLean.WilsonLoop.Core.SegmentAnalytic

/-!
# Two representations of a second entry, glued by a cut-off function

Core, `prop:third-pair`(iv): a second entry `𝐉` has forms `F` on a set `X₁` and forms `F'` on a set `X₂`, and `χ` is a function of the sites with values in `[0, 1]` which vanishes outside the first set and equals one outside the second.  Then `χF + (1 - χ)F'`, with the products of the forms and the differences of `χ` in the third form, are forms of `𝐉` on `X₁ ∪ X₂`.  Where `χ` is
constant the forms keep their sizes, and elsewhere the size is a multiple of the sum of the two sizes.

## Main statements

* `SecondEntryForms.glue`, `SecondEntryForms.IsFormOf.glue`: the glued forms.
* `SecondEntryForms.IsOfSizeOn.glue`, `SecondEntryForms.IsOfSizeOn.glue_of_one`, `SecondEntryForms.IsOfSizeOn.glue_of_zero`: **their sizes**.
* `SecondEntryForms.IsAnalyticOn.glue`, `SecondEntryForms.IsRealOn.glue`: they are holomorphic in a parameter and real with the given forms.
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop.SecondEntryForms

open scoped Pointwise

open Blocks LatticePaths Transports

variable {N n : ℕ}

/-- **The glued forms** `χF + (1 - χ)F'` (Core, `prop:third-pair`(iv)), with the commutators of the cut-off with the differences in the third form. -/
def glue (F F' : SecondEntryForms N n) (a : ℂ) (U : Config N n) (χ : Site n → ℝ) : SecondEntryForms N n := F.cutoff a U χ + F'.cutoff a U fun x ↦ 1 - χ x

variable {F F' : SecondEntryForms N n} {a : ℂ} {U : Config N n} {χ : Site n → ℝ}

/-- The third form of a cut-off with a function which is one at a site and at its neighbours. -/
theorem cutoff_p_eq_self {μ : Fin 4} {x : Site n} (h₀ : χ x = 1) (h₁ : χ (x + unit n μ) = 1) (h₂ : ∀ ν, ν ≠ μ → χ (x - unit n ν) = 1) : (F.cutoff a U χ).p μ x = F.p μ x := by
  rw [cutoff_p_apply, h₀, h₁, sum_eq_zero fun ν _ ↦ ?_]
  · simp
  · split_ifs with hν
    · simp [h₂ ν hν]
    · rfl

/-- The two forms in the other order. -/
theorem glue_comm (F F' : SecondEntryForms N n) (a : ℂ) (U : Config N n) (χ : Site n → ℝ) : F.glue F' a U χ = F'.glue F a U fun x ↦ 1 - χ x := by
  simp only [glue, sub_sub_cancel]
  change SecondEntryForms.mk _ _ _ = SecondEntryForms.mk _ _ _
  congr 1 <;> exact add_comm _ _

section Forms

variable [NeZero n] {G : GaugeGroup N} {X X₁ X₂ : Finset (Site n)}

/-- **The glued forms are forms of the second entry** on `X`, if `F` are its forms on `X₁`, which contains the sites within the distance `2` of the sites of `X` at which `χ ≠ 0`, and `F'` are its forms on `X₂`, which contains those of the sites at which `χ ≠ 1`. -/
theorem IsFormOf.glue (hG : G.LieInput) {J : Form1 N n} (hF : F.IsFormOf G a U X₁ fun b ↦ J b.1.1 b.1.2) (hF' : F'.IsFormOf G a U X₂ fun b ↦ J b.1.1 b.1.2) (hU : ∀ μ x, U μ x ∈ G.complexified)
    (h₁ : ∀ x ∈ X, χ x ≠ 0 → siteNbhd {x} 2 ∩ X ⊆ X₁) (h₂ : ∀ x ∈ X, χ x ≠ 1 → siteNbhd {x} 2 ∩ X ⊆ X₂) : (F.glue F' a U χ).IsFormOf G a U X fun b ↦ J b.1.1 b.1.2 := by
  have k₁ := hF.cutoff hG (fun b _ ↦ hU _ _) h₁
  have k₂ := hF'.cutoff (χ := fun x ↦ 1 - χ x) hG (fun b _ ↦ hU _ _) fun x hx h ↦ h₂ x hx fun e ↦ h (by rw [e, sub_self])
  have k := k₁.add hG k₂
  have e : (fun b : bondsIn X ↦ J b.1.1 b.1.2) = (fun b : bondsIn X ↦ (χ b.1.2 : ℂ) • J b.1.1 b.1.2) + fun b : bondsIn X ↦ ((1 - χ b.1.2 : ℝ) : ℂ) • J b.1.1 b.1.2 := by
    funext b
    rw [Pi.add_apply, ← add_smul, ← Complex.ofReal_add, add_sub_cancel, Complex.ofReal_one, one_smul]
  rw [e]
  exact k

/-- The neighbours which the third form of a cut-off at an interior bond reads lie in the set of the forms, if `χ` does not vanish at the site and at all of them. -/
theorem mem_innerBondsIn_of_cutoff {b : Fin 4 × Site n} (hb : b ∈ innerBondsIn X) (h₁ : ∀ x ∈ X, χ x ≠ 0 → siteNbhd {x} 2 ∩ X ⊆ X₁) (h : ¬(χ b.2 = 0 ∧ χ (b.2 + unit n b.1) = 0 ∧ ∀ ν, ν ≠ b.1 → χ (b.2 - unit n ν) = 0)) : b ∈ innerBondsIn X₁ := by
  have hbX := mem_bondsIn.1 (innerBondsIn_subset_bondsIn X hb)
  obtain ⟨z, hz, hzX, hd⟩ : ∃ z, χ z ≠ 0 ∧ z ∈ X ∧ dinf b.2 z ≤ 1 := by
    by_contra! hc
    refine h ⟨by_contra fun h' ↦ ?_, by_contra fun h' ↦ ?_, fun ν hν ↦ by_contra fun h' ↦ ?_⟩
    · exact absurd (hc _ h' hbX.1) (by simp)
    · exact absurd (hc _ h' hbX.2) (by rw [dinf_comm]; exact not_lt.2 (dinf_add_unit _ _))
    · exact absurd (hc _ h' ((mem_innerBondsIn.1 hb ν hν).2 (mem_plaqCorners_self _ _ _))) (by rw [dinf_comm]; exact not_lt.2 (dinf_sub_unit _ _))
  have hs : siteNbhd {b.2} 1 ∩ X ⊆ X₁ := fun w hw ↦ by
    obtain ⟨y, hy, hwy⟩ := mem_siteNbhd.1 (mem_inter.1 hw).1
    obtain rfl := mem_singleton.1 hy
    exact h₁ z hzX hz (mem_inter.2 ⟨mem_siteNbhd.2 ⟨z, mem_singleton_self z, (dinf_triangle _ _ _).trans (add_le_add hwy hd)⟩, (mem_inter.1 hw).2⟩)
  have k₁ := mem_innerBondsIn.1 (mk_mem_innerBondsIn_siteNbhd (mem_singleton_self b.2) b.1)
  have k₂ := mem_innerBondsIn.1 hb
  exact mem_innerBondsIn.2 fun ν hν ↦ ⟨(subset_inter (k₁ ν hν).1 (k₂ ν hν).1).trans hs, (subset_inter (k₁ ν hν).2 (k₂ ν hν).2).trans hs⟩

/-- The corners of a plaquette at a site at which `χ` does not vanish. -/
theorem plaqCorners_subset_of_cutoff {x : Site n} {μ ν : Fin 4} (hp : plaqCorners x μ ν ⊆ X) (h₁ : ∀ x ∈ X, χ x ≠ 0 → siteNbhd {x} 2 ∩ X ⊆ X₁) (hx : χ x ≠ 0) : plaqCorners x μ ν ⊆ X₁ := by
  have hs : plaqCorners x μ ν ⊆ siteNbhd {x} 2 := plaqCorners_subset_of_plaqCell fun z hz ↦ by
    have := ofs_mem_siteNbhd_of_mem_boxHull (x := x) (x' := x) (fun _ ho ↦ mem_Icc_of_mem_plaqCell ho) (subset_boxHull _ (Or.inl hz))
    simpa [d1_self] using this
  exact (subset_inter hs hp).trans (h₁ x (hp (mem_plaqCorners_self _ _ _)) hx)

end Forms

section Size

variable {S : Scales} {F F' : SecondEntryForms N S.size} {U : Config N S.size} {G : GaugeGroup N} {X X₁ X₂ : Finset (Site S.size)} {χ : Site S.size → ℝ} {β γ γ' κ : ℝ} {h j : ℕ} {x : Site S.size}

/-- The size at a site reads the forms within the distance of the scale from it. -/
theorem IsOfSizeOn.congr_near (h : F.IsOfSizeOn U X {x} j β γ) (hK : ∀ z, d1 x z ≤ S.L ^ j → (∀ μ ν, F'.K μ ν z = F.K μ ν z) ∧ F'.ψ z = F.ψ z) (hp : ∀ μ, F'.p μ x = F.p μ x) : F'.IsOfSizeOn U X {x} j β γ := by
  have hx := hK x (by simp [d1_self])
  refine ⟨fun y hy μ ν hP ↦ ?_, fun i y y' g hy hy' hg h₀ hd hz ↦ ?_, fun y hy hX ↦ ?_, fun i y y' g hy hy' hg h₀ hd hz ↦ ?_, fun b hb hbx ↦ ?_⟩
  · obtain rfl := mem_singleton.1 hy
    rw [hx.1]
    exact h.K_le y hy μ ν hP
  · obtain rfl := mem_singleton.1 hy
    simp only [hx.1, (hK y' hd).1]
    exact h.K_holder i y y' g hy hy' hg h₀ hd hz
  · obtain rfl := mem_singleton.1 hy
    rw [hx.2]
    exact h.ψ_le y hy hX
  · obtain rfl := mem_singleton.1 hy
    simp only [hx.2, (hK y' hd).2]
    exact h.ψ_holder i y y' g hy hy' hg h₀ hd hz
  · obtain ⟨μ, y⟩ := b
    obtain rfl : y = x := mem_singleton.1 hbx
    rw [hp]
    exact h.p_le _ hb hbx

/-- **The size at a site is a local condition**: it passes to a set which lies in the given one near the site. -/
theorem IsOfSizeOn.of_local (h : F.IsOfSizeOn U X₁ {x} j β γ) (hX : ∀ y ∈ X, y ∈ siteNbhd {x} (S.L ^ j + 2) → y ∈ X₁) : F.IsOfSizeOn U X {x} j β γ := by
  have hn₂ : siteNbhd {x} 2 ⊆ siteNbhd {x} (S.L ^ j + 2) := siteNbhd_mono subset_rfl (Nat.le_add_left _ _)
  have hn₁ : siteNbhd {x} 1 ⊆ siteNbhd {x} (S.L ^ j + 2) := siteNbhd_mono subset_rfl (by omega)
  have hp {μ ν : Fin 4} (hP : plaqCorners x μ ν ⊆ X) : plaqCorners x μ ν ⊆ X₁ := fun z hz ↦ hX z (hP hz) (hn₂ ((plaqCorners_subset_of_plaqCell fun w hw ↦ by
    have := ofs_mem_siteNbhd_of_mem_boxHull (x := x) (x' := x) (fun _ ho ↦ mem_Icc_of_mem_plaqCell ho) (subset_boxHull _ (Or.inl hw))
    simpa [d1_self] using this) hz))
  have hd {y' : Site S.size} (hd : d1 x y' ≤ S.L ^ j) : y' ∈ siteNbhd {x} (S.L ^ j + 2) := mem_siteNbhd.2 ⟨x, mem_singleton_self x, by rw [dinf_comm]; exact (dinf_le_d1 _ _).trans (hd.trans (Nat.le_add_right _ _))⟩
  have hb {cell : Set (Fin 4 → ℤ)} (hc : ∀ o ∈ cell, ∀ ν, o ν ∈ Set.Icc 0 2) {y' : Site S.size} (hd : d1 x y' ≤ S.L ^ j) (hz : ∀ z ∈ boxHull (cell ∪ (displacement x y' +ᵥ cell)), ofs x z ∈ X) (z : Fin 4 → ℤ) (hz' : z ∈ boxHull (cell ∪ (displacement x y' +ᵥ cell))) : ofs x z ∈ X₁ :=
    hX _ (hz z hz') (siteNbhd_mono subset_rfl (Nat.add_le_add_right hd 2) (ofs_mem_siteNbhd_of_mem_boxHull hc hz'))
  refine ⟨fun y hy μ ν hP ↦ ?_, fun i y y' g hy hy' hg h₀ hl hz ↦ ?_, fun y hy hX' ↦ ?_, fun i y y' g hy hy' hg h₀ hl hz ↦ ?_, fun b hbX hbx ↦ ?_⟩
  · obtain rfl := mem_singleton.1 hy
    exact h.K_le y hy μ ν (hp hP)
  · obtain rfl := mem_singleton.1 hy
    exact h.K_holder i y y' g hy (hX _ hy' (hd hl)) hg h₀ hl (hb (fun _ ho ↦ mem_Icc_of_mem_plaqCell ho) hl hz)
  · obtain rfl := mem_singleton.1 hy
    exact h.ψ_le y hy (hX _ hX' (subset_siteNbhd _ _ (mem_singleton_self y)))
  · obtain rfl := mem_singleton.1 hy
    exact h.ψ_holder i y y' g hy (hX _ hy' (hd hl)) hg h₀ hl (hb (fun _ ho ↦ mem_Icc_of_mem_siteCell ho) hl hz)
  · obtain ⟨μ, y⟩ := b
    obtain rfl : y = x := mem_singleton.1 hbx
    refine h.p_le _ (mem_innerBondsIn.2 fun ν hν ↦ ?_) hbx
    have k₁ := mem_innerBondsIn.1 hbX ν hν
    have k₂ := mem_innerBondsIn.1 (mk_mem_innerBondsIn_siteNbhd (mem_singleton_self y) μ) ν hν
    exact ⟨fun z hz ↦ hX z (k₁.1 hz) (hn₁ (k₂.1 hz)), fun z hz ↦ hX z (k₁.2 hz) (hn₁ (k₂.2 hz))⟩

/-- **The size of the glued forms where `χ` is one**: near a site at which `χ` equals one within the distance `a_j` the glued forms have the size of `F`. -/
theorem IsOfSizeOn.glue_of_one (hF : F.IsOfSizeOn U X {x} j β γ) (hχ : ∀ z, d1 x z ≤ S.L ^ j → χ z = 1) : (F.glue F' (S.spacing 0 : ℂ) U χ).IsOfSizeOn U X {x} j β γ := by
  have hLj : 1 ≤ S.L ^ j := Nat.one_le_pow _ _ S.L_pos
  have hn : 2 < S.size := by linarith [S.four_mul_pow_lt_size (Nat.zero_le S.k), pow_zero S.L]
  have hp (z : Site S.size) (hz : z = x ∨ (∃ μ, z = x + unit _ μ) ∨ ∃ ν, z = x - unit _ ν) : χ z = 1 := by
    refine hχ z (le_trans ?_ hLj)
    rcases hz with rfl | ⟨μ, rfl⟩ | ⟨ν, rfl⟩
    · simp [d1_self]
    · exact (d1_site_plus hn ⟨x, μ, true⟩).le
    · exact (d1_site_plus hn ⟨x, ν, false⟩).le
  refine hF.congr_near (fun z hz ↦ ⟨fun μ ν ↦ ?_, ?_⟩) fun μ ↦ ?_
  · simp [glue, hχ z hz]
  · simp [glue, hχ z hz]
  · change (F.cutoff _ U χ).p μ x + (F'.cutoff _ U fun x ↦ 1 - χ x).p μ x = _
    rw [cutoff_p_eq_self (hp _ (.inl rfl)) (hp _ (.inr (.inl ⟨μ, rfl⟩))) fun ν _ ↦ hp _ (.inr (.inr ⟨ν, rfl⟩)), cutoff_p_eq_zero (by rw [hp _ (.inl rfl), sub_self]) (by rw [hp _ (.inr (.inl ⟨μ, rfl⟩)), sub_self]) fun ν _ ↦ by rw [hp _ (.inr (.inr ⟨ν, rfl⟩)), sub_self], add_zero]

/-- **The size of the glued forms where `χ` is zero.** -/
theorem IsOfSizeOn.glue_of_zero (hF : F'.IsOfSizeOn U X {x} j β γ) (hχ : ∀ z, d1 x z ≤ S.L ^ j → χ z = 0) : (F.glue F' (S.spacing 0 : ℂ) U χ).IsOfSizeOn U X {x} j β γ := by
  rw [glue_comm]
  exact hF.glue_of_one fun z hz ↦ by rw [hχ z hz, sub_zero]

/-- **The size of the glued forms** at a site in whose neighbourhood both forms are given: at most `(1 + 8κ)` times the sum of the two sizes, for a cut-off with first differences of at most `κ/a_h`. -/
theorem IsOfSizeOn.glue (hβ₀ : 0 ≤ β) (hβ₁ : β ≤ 1) (hκ : 0 ≤ κ) (hU : LatticeKappa.IsGField G U) (hχ : ∀ z, χ z ∈ Set.Icc 0 1) (hχ' : ∀ z z', |χ z - χ z'| ≤ κ * ((d1 z z' : ℝ) / (S.L : ℝ) ^ h)) (hjh : j ≤ h)
    (hm₁ : siteNbhd {x} (S.L ^ j + 2) ⊆ X₁) (hm₂ : siteNbhd {x} (S.L ^ j + 2) ⊆ X₂) (hF : F.IsOfSizeOn U X₁ {x} j β γ) (hF' : F'.IsOfSizeOn U X₂ {x} j β γ') : (F.glue F' (S.spacing 0 : ℂ) U χ).IsOfSizeOn U X {x} j β ((1 + 8 * κ) * (γ + γ')) := by
  have hγ : 0 ≤ γ := (by positivity : (0 : ℝ) ≤ S.spacing j ^ 2 * ‖F.ψ x‖).trans (hF.ψ_le x (mem_singleton_self x) (hm₁ (subset_siteNbhd _ _ (mem_singleton_self x))))
  have hγ' : 0 ≤ γ' := (by positivity : (0 : ℝ) ≤ S.spacing j ^ 2 * ‖F'.ψ x‖).trans (hF'.ψ_le x (mem_singleton_self x) (hm₂ (subset_siteNbhd _ _ (mem_singleton_self x))))
  rw [mul_add]
  refine (IsOfSizeOn.cutoff hβ₀ hβ₁ hγ hκ hU hχ hχ' (fun _ _ _ ↦ hjh) (fun _ _ _ ↦ hm₁) fun _ _ _ ↦ hF).add (IsOfSizeOn.cutoff hβ₀ hβ₁ hγ' hκ hU (fun z ↦ ⟨by linarith only [(hχ z).2], by linarith only [(hχ z).1]⟩) (fun z z' ↦ ?_) (fun _ _ _ ↦ hjh) (fun _ _ _ ↦ hm₂) fun _ _ _ ↦ hF')
  rw [sub_sub_sub_cancel_left, abs_sub_comm]
  exact hχ' z z'

end Size

section Family

variable [NeZero N] [NeZero n] {X X₁ X₂ : Finset (Site n)}

/-- **The forms of a cut-off are holomorphic** in a parameter if the given forms are. -/
theorem IsAnalyticOn.cutoff {F : ℂ → SecondEntryForms N n} {z : ℂ} (hF : IsAnalyticOn X₁ F z) (h₁ : ∀ x ∈ X, χ x ≠ 0 → siteNbhd {x} 2 ∩ X ⊆ X₁) : IsAnalyticOn X (fun z ↦ (F z).cutoff a U χ) z := by
  have hsm (c : ℂ) {f : ℂ → Matrix (Fin N) (Fin N) ℂ} (hf : AnalyticAt ℂ f z) : AnalyticAt ℂ (fun w ↦ c • f w) z := (analyticAt_const (v := c)).smul hf
  refine ⟨fun x μ ν hp ↦ ?_, fun x hx ↦ ?_, fun b hb ↦ ?_⟩
  · by_cases hx : χ x = 0
    · simpa [hx] using (analyticAt_const (v := (0 : Matrix (Fin N) (Fin N) ℂ)))
    · exact hsm _ (hF.K x μ ν (plaqCorners_subset_of_cutoff hp h₁ hx))
  · by_cases h : χ x = 0
    · simpa [h] using (analyticAt_const (v := (0 : Matrix (Fin N) (Fin N) ℂ)))
    · exact hsm _ (hF.ψ x (h₁ x hx h (mem_inter.2 ⟨subset_siteNbhd _ _ (mem_singleton_self x), hx⟩)))
  · by_cases h : χ b.2 = 0 ∧ χ (b.2 + unit n b.1) = 0 ∧ ∀ ν, ν ≠ b.1 → χ (b.2 - unit n ν) = 0
    · refine analyticAt_const.congr (.of_forall fun w ↦ (cutoff_p_eq_zero (F := F w) (a := a) (U := U) h.1 h.2.1 h.2.2).symm)
    · have h' := mem_innerBondsIn_of_cutoff hb h₁ h
      have hbX := mem_bondsIn.1 (innerBondsIn_subset_bondsIn X₁ h')
      simp only [cutoff_p_apply]
      refine ((hsm _ (hF.p b h')).fun_sub (Finset.analyticAt_fun_sum _ fun ν _ ↦ ?_)).fun_sub (hsm _ (hsm _ (WalkFamilies.analyticAt_Ad _ (hF.ψ _ hbX.2))))
      split_ifs with hν
      · exact hsm _ (hsm _ (WalkFamilies.analyticAt_Ad _ (hF.K _ _ _ (mem_innerBondsIn.1 h' ν hν).2)))
      · exact analyticAt_const

/-- **The glued forms are holomorphic** in a parameter if the two given forms are. -/
theorem IsAnalyticOn.glue {F F' : ℂ → SecondEntryForms N n} {z : ℂ} (hF : IsAnalyticOn X₁ F z) (hF' : IsAnalyticOn X₂ F' z) (h₁ : ∀ x ∈ X, χ x ≠ 0 → siteNbhd {x} 2 ∩ X ⊆ X₁) (h₂ : ∀ x ∈ X, χ x ≠ 1 → siteNbhd {x} 2 ∩ X ⊆ X₂) : IsAnalyticOn X (fun z ↦ (F z).glue (F' z) a U χ) z :=
  (hF.cutoff h₁).add (hF'.cutoff (χ := fun x ↦ 1 - χ x) fun x hx h ↦ h₂ x hx fun e ↦ h (by rw [e, sub_self]))

omit [NeZero N] in
/-- The forms of a cut-off are real over a gauge field if the given forms are. -/
theorem IsRealOn.cutoff {G : GaugeGroup N} (hG : G.LieInput) {a : ℝ} (hU : ∀ μ x, U μ x ∈ G.carrier) (hF : F.IsRealOn G X₁) (h₁ : ∀ x ∈ X, χ x ≠ 0 → siteNbhd {x} 2 ∩ X ⊆ X₁) : (F.cutoff (a : ℂ) U χ).IsRealOn G X := by
  have hs {c : ℝ} {Z : Matrix (Fin N) (Fin N) ℂ} (hZ : Z ∈ G.lie) : (c : ℂ) • Z ∈ G.lie := G.smul_mem_lie hZ c
  have hi {Z : Matrix (Fin N) (Fin N) ℂ} (hZ : Z ∈ G.lie) : (a : ℂ)⁻¹ • Z ∈ G.lie := by
    rw [← Complex.ofReal_inv]
    exact hs hZ
  have hsub {Y Z : Matrix (Fin N) (Fin N) ℂ} (hY : Y ∈ G.lie) (hZ : Z ∈ G.lie) : Y - Z ∈ G.lie := by
    rw [sub_eq_add_neg]
    exact hG.add_mem _ hY _ (G.neg_mem_lie hZ)
  refine ⟨fun x μ ν hp ↦ ?_, fun x hx ↦ ?_, fun b hb ↦ ?_⟩
  · by_cases hx : χ x = 0
    · simpa [hx] using G.zero_mem_lie
    · exact hs (hF.K x μ ν (plaqCorners_subset_of_cutoff hp h₁ hx))
  · by_cases h : χ x = 0
    · simpa [h] using G.zero_mem_lie
    · exact hs (hF.ψ x (h₁ x hx h (mem_inter.2 ⟨subset_siteNbhd _ _ (mem_singleton_self x), hx⟩)))
  · by_cases h : χ b.2 = 0 ∧ χ (b.2 + unit n b.1) = 0 ∧ ∀ ν, ν ≠ b.1 → χ (b.2 - unit n ν) = 0
    · rw [cutoff_p_eq_zero h.1 h.2.1 h.2.2]
      exact G.zero_mem_lie
    · have h' := mem_innerBondsIn_of_cutoff hb h₁ h
      have hbX := mem_bondsIn.1 (innerBondsIn_subset_bondsIn X₁ h')
      rw [cutoff_p_apply]
      refine hsub (hsub (hs (hF.p b h')) (Finset.sum_induction _ (· ∈ G.lie) (fun _ _ h h' ↦ hG.add_mem _ h _ h') G.zero_mem_lie fun ν _ ↦ ?_)) (hs (hi (GaugeGroup.Ad_mem_lie (hU _ _) (hF.ψ _ hbX.2))))
      split_ifs with hν
      · refine hs (hi (GaugeGroup.Ad_mem_lie ?_ (hF.K _ _ _ (mem_innerBondsIn.1 h' ν hν).2)))
        simpa [Config.val] using inv_mem (hU ν (b.2 - unit n ν))
      · exact G.zero_mem_lie

/-- **The glued forms are real** over a gauge field if the two given forms are. -/
theorem IsRealOn.glue {G : GaugeGroup N} (hG : G.LieInput) {a : ℝ} (hU : ∀ μ x, U μ x ∈ G.carrier) (hF : F.IsRealOn G X₁) (hF' : F'.IsRealOn G X₂) (h₁ : ∀ x ∈ X, χ x ≠ 0 → siteNbhd {x} 2 ∩ X ⊆ X₁) (h₂ : ∀ x ∈ X, χ x ≠ 1 → siteNbhd {x} 2 ∩ X ⊆ X₂) :
    (F.glue F' (a : ℂ) U χ).IsRealOn G X :=
  (hF.cutoff hG hU h₁).add hG (hF'.cutoff (χ := fun x ↦ 1 - χ x) hG hU fun x hx h ↦ h₂ x hx fun e ↦ h (by rw [e, sub_self]))

end Family

end CoreLean.WilsonLoop.SecondEntryForms

end
