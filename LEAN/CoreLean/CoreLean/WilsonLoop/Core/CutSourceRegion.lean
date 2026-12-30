module

public import CoreLean.CollarDomain
public import CoreLean.ParamZUniv
public import CoreLean.WilsonLoop.Core.CutoffForms
public import CoreLean.WilsonLoop.Core.SourceFormsDecay
public import CoreLean.WilsonLoop.Core.WalkParameterBound

/-!
# The source of the third field lies in the core of its domain

The source of the third field of the chain is supported on the sites of `𝒲₂` and those within
`11M_ca_h` of it.  The bound of Core `lem:cut-source-size` uses that this set lies in `Z(σ₁)` for
every `σ₁`: "a walk cube containing any of these sites has its ninth enlargement within `11M_wa_n`
of the site, hence in the centre of the third field".  This file proves it for the components in the
Dirichlet domain of the field, and gives the decay of the source term from this set.

The Core forms the third field on the torus.  Here it has the Dirichlet domain of the step on a
support, the first domain of the sequence with a collar, and sites of `W_h^{∼3}` in the layer `0` can
lie outside it, hence outside `Z(σ₁)`.  The forms of the source are cut off at `Z(σ₁)`: the source is
read there only, and where the cut meets the support of the source the sites have the unit `a₀`, so
that the jump of the forms is of the size of the forms.

## Main definitions

* `SecondEntryForms.restrictSites`: forms continued by `0` off a set of sites.
* `SecondEntryForms.cutTo`: the forms cut off at a set of sites, with the same second entry there.

## Main statements

* `SecondEntryForms.IsOfUnitSizeOn.cutTo`: the size of the forms cut off, if the cut meets them at
  sites of the layer `0` only.
* `ParameterFamilies.ef_mem_ZSigma_of_forall_dinf_le`: a site of the Dirichlet domain is in `Z(σ)`
  if the sites within `11M_wa_n` of it are in `Y(σ)`.
* `Label.IsSmallOld.distGE_oldNbhd_three_compl`: five layers of cubes separate `W_h^{∼3}` from the
  complement of `X^{∼-2}`.
* `Label.siteNbhd_chainNbhd_two_subset_cutSourceNbhd`: the sites within `11M_ca_h` of `𝒲₂` lie in
  `N_𝒲`.
* `Label.AreSmallOld.mem_cubeCore_of_mem_cutSourceNbhd`: the sites of `N_𝒲` in the Dirichlet domain
  lie in `Z(σ₁)`, on the cubes of the field.
* `DomainSeq.decaysFrom_cubeForce_of_forall_mem`: the decay of the source term for forms which
  vanish outside `𝒩₀` on the cubes of the field, `𝒩` containing the neighbours of `𝒩₀`.
* `Label.AreSmallOld.decaysFrom_cubeForce_cutSourceNbhd`: the decay of the source term of the third
  field from `N_𝒲`, for a source with bounded forms which vanish beyond `11M_ca_h` from `𝒲₂`.

## Implementation notes

* **The components outside the domain.**  The third field of a body lives on the cubes of the domain
  of one component `X`, while `𝒲₂` is a union over all treated components.  The sites of `S` at the
  others lie outside the cubes of the field.  They are not in `Z(σ₁)`, and the field does not read
  the source there, so the forms are continued by `0` from the cubes of the field.

## References

* Core `lem:cut-source-size`, `lem:reduced-regions`, `def:chain-fields`,
  `prop:parameter-field`(viii).
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks Lattices SeqDom SequenceAverages SequenceIndex WalkBridge WalkLocal WalkFamilies

variable {N : ℕ}

/-! ### Forms continued by zero off a set of sites -/

namespace SecondEntryForms

/-- **Forms continued by `0` off the sites of `X`.** -/
def restrictSites {m : ℕ} (F : SecondEntryForms N m) (X : Finset (Site m)) : SecondEntryForms N m :=
  ⟨fun μ ν x ↦ if x ∈ X then F.K μ ν x else 0, fun x ↦ if x ∈ X then F.ψ x else 0,
    fun μ x ↦ if x ∈ X then F.p μ x else 0⟩

variable {m : ℕ} {F : SecondEntryForms N m} {X : Finset (Site m)} {x : Site m}

@[simp]
theorem restrictSites_K_of_mem (hx : x ∈ X) (μ ν : Fin 4) :
    (F.restrictSites X).K μ ν x = F.K μ ν x := ite_eq_left hx

@[simp]
theorem restrictSites_ψ_of_mem (hx : x ∈ X) : (F.restrictSites X).ψ x = F.ψ x := ite_eq_left hx

@[simp]
theorem restrictSites_p_of_mem (hx : x ∈ X) (μ : Fin 4) :
    (F.restrictSites X).p μ x = F.p μ x := ite_eq_left hx

/-- The continued forms vanish off `X`, and where the forms do. -/
theorem restrictSites_eq_zero (h : x ∈ X → (∀ μ ν, F.K μ ν x = 0) ∧ F.ψ x = 0 ∧ ∀ μ, F.p μ x = 0) :
    (∀ μ ν, (F.restrictSites X).K μ ν x = 0) ∧ (F.restrictSites X).ψ x = 0 ∧
      ∀ μ, (F.restrictSites X).p μ x = 0 := by
  by_cases hx : x ∈ X
  · simpa [hx] using h hx
  · simp [restrictSites, hx]

/-- The forms continued by `0` off `X` have the same second entry at the interior bonds of `X`. -/
theorem secondEntry_restrictSites [NeZero m] {a : ℂ} {U : Config N m} {b : Fin 4 × Site m}
    (hb : b ∈ innerBondsIn X) :
    (F.restrictSites X).secondEntry a U b.1 b.2 = F.secondEntry a U b.1 b.2 := by
  obtain ⟨h₀, h₁⟩ := mem_bondsIn.1 (innerBondsIn_subset_bondsIn X hb)
  simp only [secondEntry, Pi.add_apply, restrictSites_p_of_mem h₀, D0, Dfw,
    restrictSites_ψ_of_mem h₀, restrictSites_ψ_of_mem h₁]
  rw [Ds2_congr_K a U (fun x μ ν hp ↦
    restrictSites_K_of_mem (plaqCorners_subset_iff.1 hp).1 μ ν) hb]

/-- The forms continued by `0` off `X` are forms of the same second entry on `X`. -/
theorem IsFormOf.restrictSites [NeZero m] {G : GaugeGroup N} {a : ℂ} {U : Config N m}
    {J : bondsIn X → Matrix (Fin N) (Fin N) ℂ} (h : F.IsFormOf G a U X J) :
    (F.restrictSites X).IsFormOf G a U X J := by
  have hK : ∀ x μ ν, plaqCorners x μ ν ⊆ X → (F.restrictSites X).K μ ν x = F.K μ ν x :=
    fun x μ ν hp ↦ restrictSites_K_of_mem (plaqCorners_subset_iff.1 hp).1 μ ν
  have h' := h.congr_K hK
  refine ⟨h'.K_mem, h'.K_antisymm, fun x hx ↦ ?_, fun b hb ↦ ?_, fun b hb ↦ ?_⟩
  · rw [restrictSites_ψ_of_mem hx]
    exact h.ψ_mem x hx
  · rw [restrictSites_p_of_mem (mem_bondsIn.1 (innerBondsIn_subset_bondsIn X hb)).1]
    exact h.p_mem b hb
  · exact (h.eq b hb).trans (secondEntry_restrictSites hb).symm

/-- The forms continued by `0` off `X` have the same numbers on `X`. -/
theorem IsOfUnitSizeOn.restrictSites {S : Scales} {e R : ℕ} {he : e ≤ S.mT}
    {D : DomainSeq S e he R} {F : SecondEntryForms N S.size} {U : Config N S.size}
    {X : Finset (Site S.size)} {β γ : ℝ} (h : F.IsOfUnitSizeOn D U X β γ) :
    (F.restrictSites X).IsOfUnitSizeOn D U X β γ := fun x hx ↦ by
  have h' := (h x hx).congr_K (K' := (F.restrictSites X).K) fun x μ ν hp ↦
    restrictSites_K_of_mem (plaqCorners_subset_iff.1 hp).1 μ ν
  refine ⟨h'.K_le, h'.K_holder, fun y hy hyX ↦ ?_, (h x hx).ψ_holder.congr_fun fun _ y hy ↦ ?_,
    fun b hb hbx ↦ ?_⟩
  · rw [restrictSites_ψ_of_mem hyX]
    exact (h x hx).ψ_le y hy hyX
  · exact restrictSites_ψ_of_mem (by simpa [siteCell, LatticePaths.ofs_zero] using hy)
  · rw [restrictSites_p_of_mem (mem_singleton.1 hbx ▸ hx)]
    exact (h x hx).p_le b hb hbx

/-! ### Forms cut off at a set of sites -/

section Cut

variable {a : ℂ} {U : Config N m} {Z : Finset (Site m)}

/-- **The forms cut off at `Z`**: `K` and `ψ` are continued by `0` off `Z`, and the third form is
changed at the sites of `Z` next to its complement, so that the second entry on `Z` stays the same
(`cutTo_secondEntry`). -/
def cutTo (F : SecondEntryForms N m) (a : ℂ) (U : Config N m) (Z : Finset (Site m)) :
    SecondEntryForms N m :=
  (F.cutoff a U fun x ↦ if x ∈ Z then 1 else 0).restrictSites Z

theorem cutTo_K (μ ν : Fin 4) (x : Site m) :
    (F.cutTo a U Z).K μ ν x = if x ∈ Z then F.K μ ν x else 0 := by
  by_cases hx : x ∈ Z <;> simp [cutTo, restrictSites, hx]

theorem cutTo_ψ (x : Site m) : (F.cutTo a U Z).ψ x = if x ∈ Z then F.ψ x else 0 := by
  by_cases hx : x ∈ Z <;> simp [cutTo, restrictSites, hx]

theorem cutTo_eq_zero (hx : x ∉ Z) : (∀ μ ν, (F.cutTo a U Z).K μ ν x = 0) ∧
    (F.cutTo a U Z).ψ x = 0 ∧ ∀ μ, (F.cutTo a U Z).p μ x = 0 :=
  restrictSites_eq_zero fun h ↦ absurd h hx

/-- The third form at a site of `Z`: the values of `K` and `ψ` at the neighbours off `Z` are
added. -/
theorem cutTo_p (hx : x ∈ Z) (μ : Fin 4) : (F.cutTo a U Z).p μ x = F.p μ x +
    (∑ ν, if ν ≠ μ then (if x - unit m ν ∈ Z then 0 else
      a⁻¹ • Ad (U.val ⟨x, ν, false⟩) (F.K ν μ (x - unit m ν))) else 0) +
      (if x + unit m μ ∈ Z then 0 else a⁻¹ • Ad (U μ x) (F.ψ (x + unit m μ))) := by
  rw [cutTo, restrictSites_p_of_mem hx, cutoff_p_apply, ite_eq_left hx, sub_eq_add_neg,
    sub_eq_add_neg, ← sum_neg_distrib]
  congr 1
  · congr 1
    · simp
    · refine sum_congr rfl fun ν _ ↦ ?_
      split_ifs <;> simp
  · split_ifs <;> simp

/-- **The second entry of the forms cut off is the same on `Z`.** -/
theorem cutTo_secondEntry (hx : x ∈ Z) (μ : Fin 4) :
    (F.cutTo a U Z).secondEntry a U μ x = F.secondEntry a U μ x := by
  have hK : (F.cutTo a U Z).K = (F.cutoff a U fun x ↦ if x ∈ Z then 1 else 0).K := by
    funext μ ν y
    by_cases hy : y ∈ Z <;> simp [cutTo, restrictSites, hy]
  have hψ : (F.cutTo a U Z).ψ = (F.cutoff a U fun x ↦ if x ∈ Z then 1 else 0).ψ := by
    funext y
    by_cases hy : y ∈ Z <;> simp [cutTo, restrictSites, hy]
  simp only [secondEntry, Pi.add_apply, hK, hψ]
  rw [cutTo, restrictSites_p_of_mem hx]
  simp only [cutoff, ite_eq_left hx, Complex.ofReal_one, one_smul]
  abel

/-- The transported difference of two values which are cut off. -/
private theorem norm_Ad_ite_sub_ite_le {P Q : Prop} [Decidable P] [Decidable Q]
    {u : (Matrix (Fin N) (Fin N) ℂ)ˣ} {A B : Matrix (Fin N) (Fin N) ℂ} {c : ℝ}
    (h : ‖Ad u A - B‖ ≤ c) (hB : ‖B‖ ≤ c) :
    ‖Ad u (if P then A else 0) - (if Q then B else 0)‖ ≤ 2 * c := by
  have hc : 0 ≤ c := (norm_nonneg _).trans hB
  have hA : ‖Ad u A‖ ≤ 2 * c := by
    linarith only [norm_le_insert' (Ad u A) B, h, hB]
  have h0 : Ad u (0 : Matrix (Fin N) (Fin N) ℂ) = 0 := by simp [Ad]
  split_ifs
  · linarith only [h, hc]
  · rwa [sub_zero]
  · rw [h0, zero_sub, norm_neg]
    linarith only [hB, hc]
  · rw [h0, sub_zero, norm_zero]
    linarith only [hc]

/-- **The five numbers of the forms cut off, at a site `x`** in the unit `a_j`: they are at most `9`
times those of the forms, if `j = 0` or if the forms vanish at the sites of `X` off `Z` within `a_j`
of `x`.  Nothing is asked of the configuration, whose transports occur in the Hölder quotients. -/
theorem IsOfSizeOn.cutTo {S : Scales} {F : SecondEntryForms N S.size} {U : Config N S.size}
    {X Z : Finset (Site S.size)} {x : Site S.size} {j : ℕ} {β γ : ℝ} (hβ : 0 ≤ β) (hγ : 0 ≤ γ)
    (h : F.IsOfSizeOn U X {x} j β γ)
    (hZ : j ≠ 0 → ∀ z ∈ X, d1 x z ≤ S.L ^ j → z ∉ Z → (∀ μ ν, F.K μ ν z = 0) ∧ F.ψ z = 0) :
    (F.cutTo (S.spacing 0 : ℂ) U Z).IsOfSizeOn U X {x} j β (9 * γ) := by
  have hj := S.spacing_pos j
  have h₀ := S.spacing_pos 0
  have hLj : 1 ≤ S.L ^ j := Nat.one_le_pow _ _ S.L_pos
  have hn : 2 < S.size := by linarith [S.four_mul_pow_lt_size (Nat.zero_le S.k), pow_zero S.L]
  have hdiv {t : ℝ} (ht : S.spacing j ^ 2 * t ≤ γ) : t ≤ γ / S.spacing j ^ 2 :=
    (le_div_iff₀' (by positivity)).2 ht
  have hite {P : Prop} [Decidable P] (A : Matrix (Fin N) (Fin N) ℂ) :
      ‖if P then A else 0‖ ≤ ‖A‖ := by
    split_ifs
    · exact le_rfl
    · rw [norm_zero]; exact norm_nonneg A
  -- a Hölder bound of the values which are cut off
  have hhol {ι : Type} {cell : ι → Set (Fin 4 → ℤ)} {f : ι → Form0 N S.size}
      (hcell : ∀ i, 0 ∈ cell i)
      (hf : HolderBoundOn U X {x} (S.L ^ j) cell f (γ / S.spacing j ^ 2) β)
      (hfx : ∀ i, (∀ o ∈ cell i, LatticePaths.ofs x o ∈ X) → ‖f i x‖ ≤ γ / S.spacing j ^ 2)
      (hfz : j ≠ 0 → ∀ i, ∀ z ∈ X, d1 x z ≤ S.L ^ j → z ∉ Z → f i z = 0) :
      HolderBoundOn U X {x} (S.L ^ j) cell (fun i z ↦ if z ∈ Z then f i z else 0)
        (9 * γ / S.spacing j ^ 2) β := by
    intro i y x' g hy hx' hg h0 hd hX
    obtain rfl := mem_singleton.1 hy
    have hb := hf i y x' g hy hx' hg h0 hd hX
    have hyX : ∀ o ∈ cell i, LatticePaths.ofs y o ∈ X := fun o ho ↦ hX o (subset_boxHull _ (Or.inl ho))
    have hc : 0 ≤ γ / S.spacing j ^ 2 := by positivity
    rw [mul_div_assoc]
    dsimp only
    rcases eq_or_ne j 0 with hj0 | hj0
    · have hd1 : d1 y x' = 1 := by
        have : S.L ^ j = 1 := by rw [hj0, pow_zero]
        omega
      have hr1 : ((d1 y x' : ℝ) / (S.L ^ j : ℕ)) ^ β = 1 := by
        rw [hd1, hj0, pow_zero, Nat.cast_one, div_one, Real.one_rpow]
      rw [hr1, mul_one] at hb ⊢
      exact (norm_Ad_ite_sub_ite_le hb (hfx i hyX)).trans (by linarith only [hc])
    · have e {z : Site S.size} (hz : z ∈ X) (hdz : d1 y z ≤ S.L ^ j) :
          (if z ∈ Z then f i z else 0) = f i z := by
        split_ifs with hz'
        · rfl
        · exact (hfz hj0 i z hz hdz hz').symm
      rw [e hx' hd, e (by simpa only [LatticePaths.ofs_zero] using hyX 0 (hcell i))
        (by simp [Transports.d1_self])]
      exact hb.trans (mul_le_mul_of_nonneg_right (by linarith only [hc]) (by positivity))
  -- a term of the third form
  have hterm {P : Prop} [Decidable P] {u : (Matrix (Fin N) (Fin N) ℂ)ˣ}
      {A B : Matrix (Fin N) (Fin N) ℂ} (hAB : ‖Ad u A - B‖ ≤ γ / S.spacing j ^ 2)
      (hB : S.spacing j ^ 2 * ‖B‖ ≤ γ) (hA : j ≠ 0 → ¬P → A = 0) :
      S.spacing j ^ 3 * ‖if P then 0 else (S.spacing 0 : ℂ)⁻¹ • Ad u A‖ ≤ 2 * γ := by
    have h2 : S.spacing j ^ 2 * ‖Ad u A‖ ≤ 2 * γ := by
      have h1 := norm_le_insert' (Ad u A) B
      rw [le_div_iff₀ (by positivity)] at hAB
      nlinarith only [mul_le_mul_of_nonneg_left h1 (pow_pos hj 2).le, hAB, hB]
    split_ifs with hP
    · rw [norm_zero, mul_zero]
      positivity
    · rcases eq_or_ne j 0 with hj0 | hj0
      · subst hj0
        rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg h₀.le]
        calc _ = S.spacing 0 ^ 2 * ‖Ad u A‖ := by field_simp
          _ ≤ _ := h2
      · rw [hA hj0 hP]
        simp only [Ad, mul_zero, zero_mul, smul_zero, norm_zero]
        positivity
  have hγ9 : γ ≤ 9 * γ := by linarith only [hγ]
  have hKf : (fun i : Fin 4 × Fin 4 ↦ (F.cutTo (S.spacing 0 : ℂ) U Z).K i.1 i.2) =
      fun i z ↦ if z ∈ Z then F.K i.1 i.2 z else 0 := by
    funext i z
    exact cutTo_K _ _ _
  have hψf : (fun _ : Unit ↦ (F.cutTo (S.spacing 0 : ℂ) U Z).ψ) =
      fun _ z ↦ if z ∈ Z then F.ψ z else 0 := by
    funext i z
    exact cutTo_ψ _
  refine ⟨fun y hy μ ν hp ↦ ?_, ?_, fun y hy hX ↦ ?_, ?_, fun b hb hbx ↦ ?_⟩
  · rw [cutTo_K]
    exact (mul_le_mul_of_nonneg_left (hite _) (by positivity)).trans
      ((h.K_le y hy μ ν hp).trans hγ9)
  · rw [hKf]
    exact hhol (fun i ↦ zero_mem_plaqCell _ _) h.K_holder
      (fun i hi ↦ hdiv (h.K_le x (mem_singleton_self x) i.1 i.2 (plaqCorners_subset_of_plaqCell hi)))
      fun hj0 i z hz hd hzZ ↦ (hZ hj0 z hz hd hzZ).1 i.1 i.2
  · rw [cutTo_ψ]
    exact (mul_le_mul_of_nonneg_left (hite _) (by positivity)).trans ((h.ψ_le y hy hX).trans hγ9)
  · rw [hψf]
    exact hhol (fun _ ↦ zero_mem_siteCell) h.ψ_holder
      (fun _ hi ↦ hdiv (h.ψ_le x (mem_singleton_self x)
        (by simpa only [LatticePaths.ofs_zero] using hi 0 zero_mem_siteCell)))
      fun hj0 _ z hz hd hzZ ↦ (hZ hj0 z hz hd hzZ).2
  · obtain ⟨μ, y⟩ := b
    obtain rfl : y = x := mem_singleton.1 hbx
    by_cases hy : y ∈ Z
    swap
    · rw [(cutTo_eq_zero hy).2.2 μ, norm_zero, mul_zero]
      positivity
    obtain ⟨hyX, hyX'⟩ := mem_bondsIn.1 (innerBondsIn_subset_bondsIn X hb)
    have h₁ : S.spacing j ^ 3 * ‖F.p μ y‖ ≤ γ := h.p_le (μ, y) hb hbx
    have hj3 : 0 ≤ S.spacing j ^ 3 := (pow_pos hj 3).le
    have hT : ∀ ν ∈ univ.erase μ, S.spacing j ^ 3 * ‖if y - unit _ ν ∈ Z then 0 else
        (S.spacing 0 : ℂ)⁻¹ • Ad (U.val ⟨y, ν, false⟩) (F.K ν μ (y - unit _ ν))‖ ≤ 2 * γ :=
      fun ν hν ↦ by
        have hν' : ν ≠ μ := ne_of_mem_erase hν
        obtain ⟨hp, hp'⟩ := mem_innerBondsIn.1 hb ν hν'
        exact hterm (u := U.val ⟨y, ν, false⟩) (A := F.K ν μ (y - unit _ ν)) (B := F.K ν μ y)
          (h.norm_Ad_val_K_sub_le hβ hb hbx hν') (h.K_le y hbx ν μ hp)
          fun hj0 hP ↦ (hZ hj0 _ (hp' (mem_plaqCorners_self _ _ _))
            ((d1_site_plus hn ⟨y, ν, false⟩).le.trans hLj) hP).1 ν μ
    have h₂ : S.spacing j ^ 3 * ‖∑ ν ∈ univ.erase μ, if y - unit _ ν ∈ Z then 0 else
        (S.spacing 0 : ℂ)⁻¹ • Ad (U.val ⟨y, ν, false⟩) (F.K ν μ (y - unit _ ν))‖ ≤ 6 * γ := by
      refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) hj3).trans ?_
      rw [mul_sum]
      refine (sum_le_sum hT).trans_eq ?_
      rw [sum_const, card_erase_of_mem (mem_univ μ), card_univ, Fintype.card_fin, nsmul_eq_mul]
      norm_num
      ring
    have h₃ : S.spacing j ^ 3 * ‖if y + unit _ μ ∈ Z then 0 else
        (S.spacing 0 : ℂ)⁻¹ • Ad (U μ y) (F.ψ (y + unit _ μ))‖ ≤ 2 * γ :=
      hterm (u := U μ y) (A := F.ψ (y + unit _ μ)) (B := F.ψ y)
        (h.norm_Ad_val_ψ_sub_le (b := (μ, y)) hβ (innerBondsIn_subset_bondsIn X hb) hbx)
        (h.ψ_le y hbx hyX)
        fun hj0 hP ↦ (hZ hj0 _ hyX' ((d1_site_plus hn ⟨y, μ, true⟩).le.trans hLj) hP).2
    have e := cutTo_p (F := F) (a := (S.spacing 0 : ℂ)) (U := U) hy μ
    rw [← sum_filter, filter_ne' univ μ] at e
    dsimp only
    rw [e]
    refine (mul_le_mul_of_nonneg_left (norm_add₃_le (a := F.p μ y)) hj3).trans ?_
    rw [mul_add, mul_add]
    linarith only [h₁, h₂, h₃]

/-- **The five numbers of the forms cut off, in the units of the sites** of a sequence: they are at
most `9` times those of the forms, if at every site outside the layer `0` the cut does not meet the
forms within the unit of the site. -/
theorem IsOfUnitSizeOn.cutTo {S : Scales} {e R : ℕ} {he : e ≤ S.mT} {D : DomainSeq S e he R}
    {F : SecondEntryForms N S.size} {U : Config N S.size} {X Z : Finset (Site S.size)} {β γ : ℝ}
    (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (h : F.IsOfUnitSizeOn D U X β γ)
    (hZ : ∀ x ∈ X, D.toDomSeq.sc x ≠ 0 → ∀ z ∈ X, d1 x z ≤ S.L ^ D.toDomSeq.sc x → z ∉ Z →
      (∀ μ ν, F.K μ ν z = 0) ∧ F.ψ z = 0) :
    (F.cutTo (S.spacing 0 : ℂ) U Z).IsOfUnitSizeOn D U X β (9 * γ) :=
  fun x hx ↦ (h x hx).cutTo hβ hγ (hZ x hx)

end Cut

end SecondEntryForms

/-! ### The sites of `Z(σ)` -/

variable [NeZero N] {G : GaugeGroup N}

omit [NeZero N] in
/-- **A wide Dirichlet domain contains the points within `a_j` of `Ω_j`**, `j ≥ 1`. -/
theorem _root_.CoreLean.Lattices.SeqDom.IsWide.mem_of_dist {S : SeqDom}
    {ΩD : Set (Tor (ellT S.L S.mT))} (h : S.IsWide ΩD) (hRM : S.L ≤ S.R * S.L ^ S.mM) {j : ℕ}
    (hj : 1 ≤ j) (hjk : j ≤ S.k) {z y : Tor (ellT S.L S.mT)} (hy : y ∈ S.Ω j)
    (hd : dist z y ≤ sp S.L S.k j) : z ∈ ΩD := by
  rcases h with rfl | h
  · exact Set.mem_univ z
  have h1 := Lattices.sp_pos (k := S.k) S.Lpos 1
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · exact h z ⟨y, hy, hd.trans (by linarith only [h1])⟩
  · refine h z ⟨z, mem_Ω_one_of_dist hi hjk hy (hd.trans ?_), by rw [dist_self]; positivity⟩
    rw [sp_succ]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hRM) (Lattices.sp_pos S.Lpos i).le

omit [NeZero N] in
/-- **The sites within the unit of a site outside the layer `0` lie in a wide Dirichlet domain.** -/
theorem DomainSeq.ef_mem_of_d1_le {S : Scales} {e R : ℕ} {he : e ≤ S.mT} [NeZero R]
    {D : DomainSeq S e he R} {ΩD : Set (Tor (ellT D.toSeqDom.L D.toSeqDom.mT))}
    (h : D.toSeqDom.IsWide ΩD) (hRM : S.L ≤ R * S.L ^ e) {x z : Site S.size}
    (hx : D.toDomSeq.sc x ≠ 0) (hd : d1 x z ≤ S.L ^ D.toDomSeq.sc x) :
    D.toSeqDom.ef (z.cast D.size_eq_N0) ∈ ΩD := by
  refine h.mem_of_dist hRM (Nat.one_le_iff_ne_zero.2 hx) (D.toDomSeq.sc_le x)
    (y := D.toSeqDom.ef (x.cast D.size_eq_N0)) ?_ ?_
  · rw [D.ef_mem_toSeqDom_Ω, Site.cast_cast, Site.cast_rfl]
    exact D.toDomSeq.mem_sc x
  · rw [dist_eq_norm, norm_emb_sub D.toSeqDom.Lpos (SequenceAverages.N0_eq D.toSeqDom), dinf_cast,
      dinf_comm]
    have h₁ : dinf x z ≤ S.L ^ D.toDomSeq.sc x := (dinf_le_d1 x z).trans hd
    have h₂ : (dinf x z : ℝ) ≤ (S.L : ℝ) ^ D.toDomSeq.sc x := by exact_mod_cast h₁
    exact mul_le_mul_of_nonneg_right h₂ (eta_pos (k := S.k) S.L_pos).le

/-- **A site of the Dirichlet domain is in `Z(σ)` if the sites within `11M_wa_n` of it are in
`Y(σ)`** (Core `lem:cut-source-size`), for a sequence without a domain `Ω_{n+1}`: a cube of the walks which
contains the site has the side `M_wa_j`, `j ≤ n`, and its ninth enlargement lies within `11M_wa_j`
of the site. -/
theorem ParameterFamilies.ef_mem_ZSigma_of_forall_dinf_le {hG : G.LieInput} {T : SeqDom} {m n : ℕ}
    {κ : ℝ} (E : ParameterFamilies T hG m n κ) (hΩ : T.Ω (n + 1) = ∅)
    {Yc σ : Set (Tor (ellT T.L T.mT))} {x : Site (SequenceAverages.N0 T)} (hxD : T.ef x ∈ E.ΩD)
    (hx : ∀ z, dinf z x ≤ 11 * (T.L ^ T.mM * T.L ^ n) → z ∈ YSigma (S := T) m n Yc σ) :
    T.ef x ∈ ZSigma E.hD m n Yc σ := by
  obtain ⟨q, hq, hxq⟩ := exists_inD_enl0 E.hD x hxD
  refine ⟨q, hq, fun z hz ↦ hx z ?_, x, WalkFamilies.enl_mono q (by norm_num) hxq, rfl⟩
  have hs : sM T q.1 ≤ sM T n := by
    have : (1 : ℝ) ≤ T.L := by exact_mod_cast T.Lpos
    unfold sM sp eta
    gcongr
    exact scale_le_of_inD hΩ hq
  have h₁ : dist (T.ef z) (cubeC E.hM E.hR (q := q)) ≤ ((9 : ℕ) + 1 : ℝ) * sM T q.1 := hz
  have h₂ : dist (T.ef x) (cubeC E.hM E.hR (q := q)) ≤ ((0 : ℕ) + 1 : ℝ) * sM T q.1 := hxq
  have h₃ := dist_triangle_right (T.ef z) (T.ef x) (cubeC E.hM E.hR (q := q))
  rw [dist_eq_norm (T.ef z) (T.ef x), norm_emb_sub T.Lpos (SequenceAverages.N0_eq T)] at h₃
  have he := eta_pos (k := T.k) T.Lpos
  have h₄ : (dinf z x : ℝ) * eta T.L T.k ≤ 11 * (T.L ^ T.mM * T.L ^ n) * eta T.L T.k := by
    push_cast at h₁ h₂
    calc _ ≤ 11 * sM T n := by linarith
      _ = _ := by
        unfold sM sp
        push_cast
        ring
  exact_mod_cast le_of_mul_le_mul_right h₄ he

/-- **The source term `G̃(s)𝔧` reads the source on the bonds of `Z(σ)`** (Core
`def:chain-fields`, `prop:parameter-field`(viii)): the operator acts on the forms on `Z(σ)`. -/
theorem ParameterFamilies.force_congr_source {hG : G.LieInput} {T : SeqDom} {m n : ℕ} {κ : ℝ}
    (E : ParameterFamilies T hG m n κ) {Yc : Set (Tor (ellT T.L T.mT))}
    {σ : Finset (Tor (ellT T.L T.mT))} {s : Tor (ellT T.L T.mT) → ℂ} {Φ : Quad T N}
    {𝔧 𝔧' : Form1 N (SequenceAverages.N0 T)}
    (h : ∀ μ x, T.ef x ∈ ZSigma E.hD m n Yc σ → 𝔧 μ x = 𝔧' μ x) :
    E.force Yc σ s Φ 𝔧 = E.force Yc σ s Φ 𝔧' := by
  refine congrArg (E.operators Yc σ s Φ).green (Subtype.ext (funext fun μ ↦ funext fun x ↦ ?_))
  change (SequenceOperators.bondsOf (T.ef ⁻¹' ZSigma E.hD m n Yc σ) μ).indicator
      (fun y ↦ piProj hG (𝔧 μ y)) x =
    (SequenceOperators.bondsOf (T.ef ⁻¹' ZSigma E.hD m n Yc σ) μ).indicator
      (fun y ↦ piProj hG (𝔧' μ y)) x
  by_cases hx : x ∈ SequenceOperators.bondsOf (T.ef ⁻¹' ZSigma E.hD m n Yc σ) μ
  · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, h μ x hx.1]
  · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx]

/-- The neighbours of a site of `Z(σ)` lie in the cubes of the field. -/
theorem DomainSeq.siteNbhd_subset_of_mem_cubeCore {hG : G.LieInput} {C : CubeSystem} {e R n : ℕ}
    {he : e ≤ C.mT} [NeZero R] {D : DomainSeq C.toScales e he R} {hn : n ≤ C.k} {κ : ℝ}
    {E : ParameterFamilies D.toSeqDom hG C.eM n κ} {A₀ : Finset (C.pi n hn).Idx}
    {s : (C.pi n hn).Idx → ℂ} {x : Site C.size} (hx : x ∈ cubeCore E A₀ s) :
    siteNbhd {x} 1 ⊆ (C.pi n hn).unionSites (CubeSystem.fieldCubes A₀ s) := fun z hz ↦ by
  obtain ⟨y, hy, hzx⟩ := mem_siteNbhd.1 hz
  obtain rfl := mem_singleton.1 hy
  obtain ⟨q, -, hY, x', hx', he'⟩ := mem_cubeCore.1 hx
  have h₁ : dist (D.toSeqDom.ef x') (cubeC E.hM E.hR (q := q)) ≤
      ((4 : ℕ) + 1 : ℝ) * sM D.toSeqDom q.1 := hx'
  have h₂ : dist (D.toSeqDom.ef (z.cast D.size_eq_N0)) (D.toSeqDom.ef x') ≤
      sM D.toSeqDom q.1 := by
    rw [he', dist_eq_norm, norm_emb_sub D.toSeqDom.Lpos (SequenceAverages.N0_eq D.toSeqDom),
      dinf_cast]
    have he₀ := eta_pos (k := D.toSeqDom.k) D.toSeqDom.Lpos
    have hL : (1 : ℝ) ≤ D.toSeqDom.L := by exact_mod_cast D.toSeqDom.Lpos
    have h₃ : (dinf z y : ℝ) ≤ 1 := by exact_mod_cast hzx
    have h₄ : (1 : ℝ) ≤ ((D.toSeqDom.L ^ D.toSeqDom.mM : ℕ) : ℝ) := by
      exact_mod_cast Nat.one_le_pow _ _ D.toSeqDom.Lpos
    unfold sM sp
    calc _ ≤ 1 * eta D.toSeqDom.L D.toSeqDom.k := mul_le_mul_of_nonneg_right h₃ he₀.le
      _ ≤ 1 * ((D.toSeqDom.L : ℝ) ^ q.1.val * eta D.toSeqDom.L D.toSeqDom.k) := by
        rw [one_mul, one_mul]
        exact le_mul_of_one_le_left he₀.le (one_le_pow₀ hL)
      _ ≤ _ := mul_le_mul_of_nonneg_right h₄ (by positivity)
  have hs := (dist_nonneg.trans h₂)
  have h₅ : z.cast D.size_eq_N0 ∈ enl q 9 := by
    change dist (D.toSeqDom.ef (z.cast D.size_eq_N0)) (cubeC E.hM E.hR (q := q)) ≤
      ((9 : ℕ) + 1 : ℝ) * sM D.toSeqDom q.1
    push_cast at h₁ ⊢
    linarith only [dist_triangle (D.toSeqDom.ef (z.cast D.size_eq_N0)) (D.toSeqDom.ef x')
      (cubeC E.hM E.hR (q := q)), h₁, h₂, hs]
  have h₆ := hY h₅
  rw [ySigma_torusRegion (D := D) (A₀ := A₀) (s := s)] at h₆
  simpa using h₆

/-- **The source term of a source with bounded forms, read on the cubes of the field** (Core
`lem:cut-source-size`, "The bound"): `DomainSeq.decaysFrom_cubeForce` for forms which vanish outside
`𝒩₀` on the cubes of the field, `𝒩` containing the sites within `a₀` of `𝒩₀`.  The part of `𝒩₀`
outside `Z(σ)` is allowed at a distance of more than the unit from the sites outside the layer `0`,
as it occurs at the boundary of a Dirichlet domain: the field reads the source on `Z(σ)`, and the
forms cut off there (`SecondEntryForms.cutTo`) are at most `9` times as large. -/
theorem DomainSeq.decaysFrom_cubeForce_of_forall_mem {hG : G.LieInput} {C : CubeSystem} {e R n : ℕ}
    {he : e ≤ C.mT} [NeZero R] {D : DomainSeq C.toScales e he R} {hn : n ≤ C.k} {κ : ℝ}
    {E : ParameterFamilies D.toSeqDom hG C.eM n κ} {A₀ B : Finset (C.pi n hn).Idx}
    {s : (C.pi n hn).Idx → ℂ} {F : PairFrame N C.size} {𝔧 : Form1 N C.size} (hE : E.ReadsCurrent)
    (hL : 12 ≤ C.L) (h : D.IsCubeFieldDefined E A₀ s F B) {H : SecondEntryForms N C.size} {γ' : ℝ}
    (hγ' : 0 ≤ γ') {𝒩₀ 𝒩 : Finset (Site C.size)} (h𝒩 : siteNbhd 𝒩₀ 1 ⊆ 𝒩)
    (hZ : ∀ x ∈ (C.pi n hn).unionSites (CubeSystem.fieldCubes A₀ s), D.toDomSeq.sc x ≠ 0 →
      ∀ z ∈ (C.pi n hn).unionSites (CubeSystem.fieldCubes A₀ s),
        d1 x z ≤ C.L ^ D.toDomSeq.sc x → z ∈ 𝒩₀ → z ∈ cubeCore E A₀ s)
    (hH : ∀ b ∈ innerBondsIn ((C.pi n hn).unionSites (CubeSystem.fieldCubes A₀ s)),
      AdF1 F.gauge⁻¹ 𝔧 b.1 b.2 = H.secondEntry (C.spacing 0 : ℂ) F.config b.1 b.2)
    (hs : H.IsOfUnitSizeOn D F.config ((C.pi n hn).unionSites (CubeSystem.fieldCubes A₀ s)) E.β γ')
    (h₀ : ∀ x ∈ (C.pi n hn).unionSites (CubeSystem.fieldCubes A₀ s), x ∉ 𝒩₀ →
      (∀ μ ν, H.K μ ν x = 0) ∧ H.ψ x = 0 ∧ ∀ μ, H.p μ x = 0) :
    D.DecaysFrom 𝒩 (F.config.cast D.size_eq_N0) E.β (E.θ / 2)
      (E.sourceConst * Real.exp (16 * κ) * (9 * γ')) (D.cubeForce E A₀ s F 𝔧) := by
  classical
  obtain ⟨X, hX⟩ : ∃ X, X = (C.pi n hn).unionSites (CubeSystem.fieldCubes A₀ s) := ⟨_, rfl⟩
  rw [← hX] at hZ hH hs h₀
  obtain ⟨Z, hZe⟩ : ∃ Z, Z = cubeCore E A₀ s := ⟨_, rfl⟩
  rw [← hZe] at hZ
  obtain ⟨H₁, hH₁⟩ : ∃ H₁, H₁ = H.restrictSites X := ⟨_, rfl⟩
  obtain ⟨H₂, hH₂⟩ : ∃ H₂, H₂ = H₁.cutTo (C.spacing 0 : ℂ) F.config Z := ⟨_, rfl⟩
  have h₁ : ∀ x ∉ 𝒩₀, (∀ μ ν, H₁.K μ ν x = 0) ∧ H₁.ψ x = 0 ∧ ∀ μ, H₁.p μ x = 0 := fun x hx ↦ by
    rw [hH₁]
    exact SecondEntryForms.restrictSites_eq_zero fun hxX ↦ h₀ x hxX hx
  have hinv (K : Form1 N C.size) (μ : Fin 4) (x : Site C.size) :
      AdF1 F.gauge⁻¹ (AdF1 F.gauge K) μ x = K μ x := Ad_inv_Ad (F.gauge x) (K μ x)
  -- the source is read on `Z(σ)`
  have hforce : D.cubeForce E A₀ s F 𝔧 =
      D.cubeForce E A₀ s F (AdF1 F.gauge (H₂.secondEntry (C.spacing 0 : ℂ) F.config)) := by
    have hc : ∀ μ x, D.toSeqDom.ef x ∈ ZSigma E.hD C.eM n (D.torusRegion A₀)
          (D.torusCubes (CubeSystem.parameterCubes A₀ s)) →
        AdF1 (F.toGauge D)⁻¹ (Form1.cast D.size_eq_N0 𝔧) μ x =
          AdF1 (F.toGauge D)⁻¹ (Form1.cast D.size_eq_N0
            (AdF1 F.gauge (H₂.secondEntry (C.spacing 0 : ℂ) F.config))) μ x := fun μ x hx ↦ by
      obtain ⟨x, rfl⟩ := Site.cast_surjective D.size_eq_N0 x
      have hxZ : x ∈ cubeCore E A₀ s := mem_cubeCore.2 hx
      have hb : (μ, x) ∈ innerBondsIn X := by
        rw [hX]
        exact innerBondsIn_mono (siteNbhd_subset_of_mem_cubeCore hxZ)
          (mk_mem_innerBondsIn_siteNbhd (mem_singleton_self x) μ)
      rw [← hZe] at hxZ
      have e₁ : AdF1 F.gauge⁻¹ 𝔧 μ x = H.secondEntry (C.spacing 0 : ℂ) F.config μ x :=
        hH (μ, x) hb
      have e₃ : H₁.secondEntry (C.spacing 0 : ℂ) F.config μ x =
          H.secondEntry (C.spacing 0 : ℂ) F.config μ x := by
        rw [hH₁]
        exact SecondEntryForms.secondEntry_restrictSites (F := H) (a := (C.spacing 0 : ℂ))
          (U := F.config) (b := (μ, x)) hb
      rw [← PairFrame.cast_AdF1_gauge_inv, ← PairFrame.cast_AdF1_gauge_inv, Form1.cast_apply_cast,
        Form1.cast_apply_cast, e₁, hinv, hH₂, SecondEntryForms.cutTo_secondEntry hxZ, e₃]
    unfold cubeForce
    rw [E.force_congr_source hc]
  rw [hforce]
  refine (decaysFrom_cubeForce hE hL h (H := H₂) (mul_nonneg (by norm_num) hγ')
    (𝒩 := 𝒩.filter (· ∈ Z)) (by rw [← hZe]; exact fun x hx ↦ (mem_filter.1 hx).2) (fun b _ ↦ hinv _ b.1 b.2) ?_
    fun x hx ↦ ?_).mono (filter_subset _ _)
  · have hs' : H₁.IsOfUnitSizeOn D F.config X E.β γ' := by
      rw [hH₁]
      exact hs.restrictSites
    rw [hH₂, ← hX]
    refine hs'.cutTo E.hβ hγ' fun x hx hx0 z hz hd hzZ ↦ ?_
    have := h₁ z fun hz' ↦ hzZ (hZ x hx hx0 z hz hd hz')
    exact ⟨this.1, this.2.1⟩
  · rw [hH₂]
    by_cases hxZ : x ∈ Z
    swap
    · exact SecondEntryForms.cutTo_eq_zero hxZ
    have hx𝒩 : ∀ z, dinf x z ≤ 1 → z ∉ 𝒩₀ := fun z hz hz' ↦
      hx (mem_filter.2 ⟨h𝒩 (mem_siteNbhd.2 ⟨z, hz', hz⟩), hxZ⟩)
    have hx₀ := h₁ x (hx𝒩 x (by simp))
    have hAd (u : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Ad u (0 : Matrix (Fin N) (Fin N) ℂ) = 0 := by
      simp [Ad]
    refine ⟨fun μ ν ↦ ?_, ?_, fun μ ↦ ?_⟩
    · rw [SecondEntryForms.cutTo_K, hx₀.1, ite_self]
    · rw [SecondEntryForms.cutTo_ψ, hx₀.2.1, ite_self]
    · rw [SecondEntryForms.cutTo_p hxZ, hx₀.2.2, (h₁ (x + unit _ μ) (hx𝒩 _ (by
        rw [dinf_comm]; exact dinf_add_unit x μ))).2.1, hAd, smul_zero, ite_self, zero_add,
        add_zero]
      refine sum_eq_zero fun ν _ ↦ ?_
      rw [(h₁ (x - unit _ ν) (hx𝒩 _ (by rw [dinf_comm]; exact dinf_sub_unit x ν))).1, hAd,
        smul_zero, ite_self, ite_self]

/-! ### The support of the source -/

namespace Label

variable {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : OperationParams}
  {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} {X Y : Finset (C.pi n ℓ.ord_le).Idx}

/-- **Five layers of cubes of `𝗋_n` at least separate `W_h^{∼3}` from the complement of `X^{∼-2}`**
(Core `lem:reduced-regions`): `W_h^{∼3}` lies in `W_{n-1}^{∼3}`, and `W_{n-1}^{∼8}` in `X^{∼-2}`. -/
theorem IsSmallOld.distGE_oldNbhd_three_compl (hX : ℓ.IsSmallOld P X) :
    DistGE (5 * (C.M * C.R n * C.L ^ n)) (ℓ.oldNbhd X (P.oldOrder n) 3)
      (ℓ.componentInterior X 2)ᶜ := by
  have hh := hX.oldOrder_lt
  have hn : n - 1 + 1 = n := by omega
  have h₁ := distGE_oldNbhd (ℓ := ℓ) (X := X) (j := n - 1) (by omega) 3 5
  rw [hn] at h₁
  refine h₁.mono le_rfl ?_ (compl_subset_compl.2
    (hX.oldNbhd_subset_componentInterior_two (by omega) (by omega) (by norm_num)))
  rcases (show P.oldOrder n ≤ n - 1 by omega).eq_or_lt with h | h
  · rw [← h]
  · exact (hX.oldNbhd_subset_oldNbhd le_rfl h (by omega) (by norm_num)).trans
      (oldNbhd_mono (by norm_num))

/-- **The sites within `12M_ca_h` of `𝒲₂` lie in `N_𝒲`** (Core `lem:cut-source-size`: "since
`11M_ca_h ≤ ½σ`"), for `M_c ≤ M` and `L ≥ 28`. -/
theorem siteNbhd_chainNbhd_two_subset_cutSourceNbhd (hL : 28 ≤ C.L) {eMc : ℕ} (hc : eMc ≤ C.eM) :
    siteNbhd (ℓ.chainNbhd P 𝒳 2) (12 * (C.L ^ eMc * C.L ^ P.oldOrder n)) ⊆
      ℓ.cutSourceNbhd P 𝒳 := by
  refine siteNbhd_mono Subset.rfl ((Nat.le_div_iff_mul_le two_pos).2 ?_)
  have hR : 0 < C.R (P.oldOrder n + 1) := pow_pos C.L_pos _
  have hM : C.L ^ eMc ≤ C.M := Nat.pow_le_pow_right C.L_pos hc
  calc 12 * (C.L ^ eMc * C.L ^ P.oldOrder n) * 2 = C.L ^ eMc * (24 * C.L ^ P.oldOrder n) := by ring
    _ ≤ C.M * (C.L * C.L ^ P.oldOrder n) := by
      gcongr
      omega
    _ = C.M * C.L ^ (P.oldOrder n + 1) := by ring
    _ ≤ _ := by
      gcongr
      exact Nat.le_mul_of_pos_right _ hR

namespace AreSmallOld

/-- **The sites of `W_h^{∼3}` in the Dirichlet domain lie in `Z(σ₁)`** (Core `lem:cut-source-size`),
for a component `X` in the domain `Y` of the third field and every choice of its parameters, if
`3M_w ≤ M`: the sites within
`11M_wa_n` lie in `X^{∼-2}`, hence in the centre of the field. -/
theorem mem_cubeCore_of_mem_oldNbhd_three (h𝒳 : ℓ.AreSmallOld P 𝒳) {eW : ℕ} (hw : eW ≤ C.eM)
    (hwM : 3 * C.L ^ eW ≤ C.M) {hG : G.LieInput} {κ : ℝ}
    (E : ParameterFamilies (ℓ.toDomainSeq.reblock eW hw).toSeqDom hG C.eM n κ) (hX : X ∈ 𝒳)
    (hXY : X ⊆ Y) (s : (C.pi n ℓ.ord_le).Idx → ℂ) {x : Site C.size}
    (hx : x ∈ ℓ.oldNbhd X (P.oldOrder n) 3) (hxD : (ℓ.toDomainSeq.reblock eW hw).toSeqDom.ef
      (x.cast (ℓ.toDomainSeq.reblock eW hw).size_eq_N0) ∈ E.ΩD) :
    x ∈ DomainSeq.cubeCore (hn := ℓ.ord_le) E (ℓ.labelFieldCentre 𝒳 Y) s := by
  have hsz := (ℓ.toDomainSeq.reblock eW hw).size_eq_N0
  refine DomainSeq.mem_cubeCore.2 (E.ef_mem_ZSigma_of_forall_dinf_le ?_ hxD fun z hz ↦ ?_)
  · change C.toScales.toTorus (ℓ.Ω (n + 1)) = ∅
    rw [ℓ.Ω_of_lt (n + 1) n.lt_succ_self, Scales.toTorus_empty]
  obtain ⟨z, rfl⟩ := Site.cast_surjective hsz z
  rw [Blocks.dinf_cast] at hz
  have hzX : z ∈ ℓ.componentInterior X 2 := by
    by_contra hz'
    have h₁ := (h𝒳 X hX).distGE_oldNbhd_three_compl x hx z (mem_compl.2 hz')
    rw [Blocks.dinf_comm] at h₁
    have h₂ : 11 * (C.L ^ eW * C.L ^ n) < 5 * (C.M * C.R n * C.L ^ n) := by
      have hR : 0 < C.R n := pow_pos C.L_pos _
      have hL : 0 < C.L ^ n := pow_pos C.L_pos _
      have hW : 0 < C.L ^ eW := pow_pos C.L_pos _
      calc 11 * (C.L ^ eW * C.L ^ n) < 5 * (3 * C.L ^ eW * C.L ^ n) := by nlinarith
        _ ≤ 5 * (C.M * C.L ^ n) := by gcongr
        _ ≤ _ := by
          gcongr
          exact Nat.le_mul_of_pos_right _ hR
    have h₃ : dinf z x ≤ 11 * (C.L ^ eW * C.L ^ n) := hz
    omega
  rw [DomainSeq.ySigma_torusRegion (hn := ℓ.ord_le)]
  change (z.cast hsz).cast hsz.symm ∈ (C.pi n ℓ.ord_le).unionSites _
  rw [Site.cast_cast, Site.cast_rfl]
  refine CubeGrid.mem_unionSites.2 (mem_union_left _ (mem_inter.2 ⟨hXY (CubeGrid.mem_unionSites.1
    (componentInterior_subset X hzX)), mem_biUnion.2 ⟨X, hX, ?_⟩⟩))
  exact CubeGrid.mem_meeting_iff_exists_cubeOf_eq.2
    ⟨z, mem_siteNbhd.2 ⟨z, hzX, by simp⟩, rfl⟩

/-- **The sites of `N_𝒲` in the Dirichlet domain lie in `Z(σ₁)`, on the cubes of the field** (Core `lem:cut-source-size`), if its domain
`Y` contains every component of `𝒳` which it meets, as the domains of a body do
(`Label.AreSmallOld.subset_bodyCubes`). -/
theorem mem_cubeCore_of_mem_cutSourceNbhd (h𝒳 : ℓ.AreSmallOld P 𝒳) {eW : ℕ} (hw : eW ≤ C.eM)
    (hwM : 3 * C.L ^ eW ≤ C.M) {hG : G.LieInput} {κ : ℝ}
    (E : ParameterFamilies (ℓ.toDomainSeq.reblock eW hw).toSeqDom hG C.eM n κ)
    (hY : ∀ X ∈ 𝒳, (X ∩ Y).Nonempty → X ⊆ Y) (s : (C.pi n ℓ.ord_le).Idx → ℂ) {x : Site C.size}
    (hxY : x ∈ (C.pi n ℓ.ord_le).unionSites Y) (hx : x ∈ ℓ.cutSourceNbhd P 𝒳)
    (hxD : (ℓ.toDomainSeq.reblock eW hw).toSeqDom.ef
      (x.cast (ℓ.toDomainSeq.reblock eW hw).size_eq_N0) ∈ E.ΩD) :
    x ∈ DomainSeq.cubeCore (hn := ℓ.ord_le) E (ℓ.labelFieldCentre 𝒳 Y) s := by
  obtain ⟨X, hX, hxX⟩ := h𝒳.exists_mem_of_mem_cutSourceNbhd
    (Λ := fun X ↦ ℓ.oldNbhd X (P.oldOrder n) 3) (fun _ _ ↦ Subset.rfl) hx
  have hxX' := componentInterior_subset X
    (h𝒳.oldNbhd_three_subset_componentInterior hX le_rfl hxX)
  exact h𝒳.mem_cubeCore_of_mem_oldNbhd_three hw hwM E hX (hY X hX ⟨_, mem_inter.2
    ⟨CubeGrid.mem_unionSites.1 hxX', CubeGrid.mem_unionSites.1 hxY⟩⟩) s hxX hxD

variable {F : PairFrame N C.size} {B : Finset (C.pi n ℓ.ord_le).Idx} {𝔧 : Form1 N C.size}

/-- **The bound of the source of the third field** (Core `lem:cut-source-size`, "The bound"): if the
source `𝔧`, in the frame, has forms over the configuration of the frame on the cubes of the field,
whose five numbers in the units of the sequence of the label are at most `γ'` and which vanish
beyond the distance `11M_ca_h` from `𝒲₂` there, then `‖𝔣'‖_{y,β} ≤ Ce^{16κ₁}γ'e^{-δ₅d(y, N_𝒲)}`, the form of
`eq:cut-source-supposition`.  The constant is `ParameterFamilies.sourceConst`. -/
theorem decaysFrom_cubeForce_cutSourceNbhd (h𝒳 : ℓ.AreSmallOld P 𝒳) (hL : 28 ≤ C.L) {eMc : ℕ}
    (hc : eMc ≤ C.eM) {eW : ℕ} (hw : eW ≤ C.eM) (hwM : 3 * C.L ^ eW ≤ C.M) {hG : G.LieInput} {κ : ℝ}
    {E : ParameterFamilies (ℓ.toDomainSeq.reblock eW hw).toSeqDom hG C.eM n κ} (hE : E.ReadsCurrent)
    (hY : ∀ X ∈ 𝒳, (X ∩ Y).Nonempty → X ⊆ Y) {s : (C.pi n ℓ.ord_le).Idx → ℂ} (hB : B ⊆ Y)
    (h : (ℓ.toDomainSeq.reblock eW hw).IsCubeFieldDefined (hn := ℓ.ord_le) E
      (ℓ.labelFieldCentre 𝒳 Y) s F B) {H : SecondEntryForms N C.size} {γ' : ℝ} (hγ' : 0 ≤ γ')
    (hH : ∀ b ∈ innerBondsIn ((C.pi n ℓ.ord_le).unionSites
        (CubeSystem.fieldCubes (ℓ.labelFieldCentre 𝒳 Y) s)),
      AdF1 F.gauge⁻¹ 𝔧 b.1 b.2 = H.secondEntry (C.spacing 0 : ℂ) F.config b.1 b.2)
    (hs : H.IsOfUnitSizeOn (ℓ.toDomainSeq.reblock eW hw) F.config
      ((C.pi n ℓ.ord_le).unionSites (CubeSystem.fieldCubes (ℓ.labelFieldCentre 𝒳 Y) s)) E.β γ')
    (h₀ : ∀ x ∈ (C.pi n ℓ.ord_le).unionSites (CubeSystem.fieldCubes (ℓ.labelFieldCentre 𝒳 Y) s),
      x ∉ siteNbhd (ℓ.chainNbhd P 𝒳 2) (11 * (C.L ^ eMc * C.L ^ P.oldOrder n)) → (∀ μ ν, H.K μ ν x = 0) ∧ H.ψ x = 0 ∧ ∀ μ, H.p μ x = 0) :
    (ℓ.toDomainSeq.reblock eW hw).DecaysFrom (ℓ.cutSourceNbhd P 𝒳)
      (F.config.cast (ℓ.toDomainSeq.reblock eW hw).size_eq_N0) E.β (E.θ / 2)
      (E.sourceConst * Real.exp (16 * κ) * (9 * γ'))
      ((ℓ.toDomainSeq.reblock eW hw).cubeForce E (ℓ.labelFieldCentre 𝒳 Y) s F 𝔧) := by
  have hρ : 1 ≤ C.L ^ eMc * C.L ^ P.oldOrder n :=
    Nat.mul_pos (pow_pos C.L_pos _) (pow_pos C.L_pos _)
  have hsub {r : ℕ} (hr : r ≤ 12 * (C.L ^ eMc * C.L ^ P.oldOrder n)) :
      siteNbhd (ℓ.chainNbhd P 𝒳 2) r ⊆ ℓ.cutSourceNbhd P 𝒳 :=
    (siteNbhd_mono Subset.rfl hr).trans (siteNbhd_chainNbhd_two_subset_cutSourceNbhd hL hc)
  refine DomainSeq.decaysFrom_cubeForce_of_forall_mem hE (by omega) h hγ' (fun x hx ↦ ?_)
    (fun x _ hx0 z hz hd hz' ↦ ?_) hH hs h₀
  · obtain ⟨y, hy, hxy⟩ := mem_siteNbhd.1 hx
    obtain ⟨w, hw', hyw⟩ := mem_siteNbhd.1 hy
    exact hsub le_rfl (mem_siteNbhd.2 ⟨w, hw', (dinf_triangle x y w).trans (by omega)⟩)
  · exact h𝒳.mem_cubeCore_of_mem_cutSourceNbhd hw hwM E hY s
      (CubeGrid.unionSites_mono (h.parameters.fieldCubes_subset.trans
        (union_subset inter_subset_left hB)) hz) (hsub (by omega) hz')
      (DomainSeq.ef_mem_of_d1_le E.isWide (by have := L_le_RM E.hR; exact this) hx0 hd)

end AreSmallOld

end Label

end CoreLean.WilsonLoop
