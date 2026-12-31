module

public import CoreLean.WilsonLoop.Core.GluedSecondEntry
public import CoreLean.WilsonLoop.Core.InterpolatedGauge
public import CoreLean.WilsonLoop.Core.SiteConditions

/-!
# Two representations of one pair

Core, `prop:third-pair` and `prop:membership-chain`: near the old region the pair of the third configuration has a representation over the gauge field which comes from the chain outside, and one which comes from the inside.  Here both are representations over the same gauge field `U` of the same configuration `W` with the same second entry `J`,
on two sets `X₁` and `X₂`, and in the transition zone `Z` between them both are small.  Then the pair satisfies the explicit conditions on a set `X` which the two sets cover: the form is that of the one or the other representation, and the forms of the second entry are joined by a cut-off (the fourth property after `def:local-divergence-form`).

## Main statements

* `SiteConditions.glue_of_one`, `SiteConditions.glue_of_zero`, `SiteConditions.glue`: the conditions at a site outside the zone and in it.
* `ExplicitConditions.glue`: **the explicit conditions on `X`.**
-/

@[expose] public section

open scoped Pointwise Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SeqDom SequenceAverages SequenceOperators RetainedSmallField Transports LatticePaths LatticeKappa Blocks

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

section Sites

variable {S : Scales} {X X₁ Z : Finset (Site S.size)} {x : Site S.size} {i h : ℕ} {β κ P Q γ P' Q' γ' : ℝ} {W U : Config N S.size} {J A A' : Form1 N S.size} {F F' : SecondEntryForms N S.size} {χ : Site S.size → ℝ}

theorem add_unit_mem_siteNbhd (x : Site S.size) (μ : Fin 4) : x + unit _ μ ∈ siteNbhd {x} 1 := mem_siteNbhd.2 ⟨x, Finset.mem_singleton_self x, dinf_add_unit _ _⟩

/-- The corners of a plaquette at `x` lie within the distance `2` of `x`. -/
theorem plaqCorners_subset_siteNbhd_two (x : Site S.size) (μ ν : Fin 4) : plaqCorners x μ ν ⊆ siteNbhd {x} 2 := plaqCorners_subset_of_plaqCell fun w hw ↦ by
  have := ofs_mem_siteNbhd_of_mem_boxHull (x := x) (x' := x) (fun _ ho ↦ mem_Icc_of_mem_plaqCell ho) (subset_boxHull _ (Or.inl hw))
  simpa [d1_self] using this

/-- An interior bond at `x` of a set which lies in another one near `x`. -/
theorem mem_innerBondsIn_of_local {ρ : ℕ} (hρ : 1 ≤ ρ) (hX : ∀ y ∈ X, y ∈ siteNbhd {x} ρ → y ∈ X₁) {μ : Fin 4} (hb : (μ, x) ∈ innerBondsIn X) : (μ, x) ∈ innerBondsIn X₁ := mem_innerBondsIn.2 fun ν hν ↦ by
  have k₁ := mem_innerBondsIn.1 hb ν hν
  have k₂ := mem_innerBondsIn.1 (mk_mem_innerBondsIn_siteNbhd (Finset.mem_singleton_self x) μ) ν hν
  exact ⟨fun z hz ↦ hX z (k₁.1 hz) (siteNbhd_mono subset_rfl hρ (k₂.1 hz)), fun z hz ↦ hX z (k₁.2 hz) (siteNbhd_mono subset_rfl hρ (k₂.2 hz))⟩

/-- **The conditions at a site read the set near the site only.** -/
theorem SiteConditions.of_local (k : SiteConditions S G β X₁ x i P Q γ W J U A F) (hX : ∀ y ∈ X, y ∈ siteNbhd {x} (S.L ^ i + 2) → y ∈ X₁) : SiteConditions S G β X x i P Q γ W J U A F := by
  have hb {μ : Fin 4} (hb : (μ, x) ∈ bondsIn X) : (μ, x) ∈ bondsIn X₁ := mem_bondsIn.2 ⟨hX _ (mem_bondsIn.1 hb).1 (subset_siteNbhd _ _ (Finset.mem_singleton_self x)), hX _ (mem_bondsIn.1 hb).2 (siteNbhd_mono subset_rfl (by omega) (add_unit_mem_siteNbhd x μ))⟩
  have hp {μ ν : Fin 4} (hp : plaqCorners x μ ν ⊆ X) : plaqCorners x μ ν ⊆ X₁ := fun z hz ↦ hX z (hp hz) (siteNbhd_mono subset_rfl (Nat.le_add_left _ _) (plaqCorners_subset_siteNbhd_two x μ ν hz))
  have hi {μ : Fin 4} (hb : (μ, x) ∈ innerBondsIn X) : (μ, x) ∈ innerBondsIn X₁ := mem_innerBondsIn_of_local (by omega) hX hb
  exact
    { rep := fun μ h ↦ k.rep μ (hb h)
      form_mem := fun μ h ↦ k.form_mem μ (hb h)
      plaq_real := fun μ ν hne h ↦ k.plaq_real μ ν hne (hp h)
      plaq_pair := fun μ ν hne h ↦ k.plaq_pair μ ν hne (hp h)
      form_le := fun μ h ↦ k.form_le μ (hb h)
      grad_le := fun μ ν h ↦ k.grad_le μ ν (hp h)
      K_mem := fun μ ν h ↦ k.K_mem μ ν (hp h)
      K_antisymm := fun μ ν h ↦ k.K_antisymm μ ν (hp h)
      ψ_mem := k.ψ_mem
      p_mem := fun μ h ↦ k.p_mem μ (hi h)
      second := fun μ h ↦ k.second μ (hi h)
      size := k.size.of_local hX }

/-- The conditions with larger bounds. -/
theorem SiteConditions.mono (k : SiteConditions S G β X x i P Q γ W J U A F) (hP : P ≤ P') (hQ : Q ≤ Q') (hγ : γ ≤ γ') : SiteConditions S G β X x i P' Q' γ' W J U A F :=
  { k with
    plaq_real := fun μ ν hne h ↦ (k.plaq_real μ ν hne h).trans (mul_le_mul_of_nonneg_right hP (sq_nonneg _))
    plaq_pair := fun μ ν hne h ↦ (k.plaq_pair μ ν hne h).trans (mul_le_mul_of_nonneg_right hP (sq_nonneg _))
    form_le := fun μ h ↦ (k.form_le μ h).trans hQ
    grad_le := fun μ ν h ↦ (k.grad_le μ ν h).trans hQ
    size := k.size.mono_const hγ }

/-- The sum of the three parts of the glued forms. -/
theorem SecondEntryForms.glue_second {n : ℕ} (F F' : SecondEntryForms N n) (a : ℂ) (U : Config N n) (χ : Site n → ℝ) (μ : Fin 4) (x : Site n) : Ds2 a U (F.glue F' a U χ).K μ x + D0 a U (F.glue F' a U χ).ψ μ x + (F.glue F' a U χ).p μ x =
    (χ x : ℂ) • (Ds2 a U F.K μ x + D0 a U F.ψ μ x + F.p μ x) + ((1 - χ x : ℝ) : ℂ) • (Ds2 a U F'.K μ x + D0 a U F'.ψ μ x + F'.p μ x) := by
  have e (F : SecondEntryForms N n) (χ : Site n → ℝ) : Ds2 a U (F.cutoff a U χ).K μ x + D0 a U (F.cutoff a U χ).ψ μ x + (F.cutoff a U χ).p μ x = (χ x : ℂ) • (Ds2 a U F.K μ x + D0 a U F.ψ μ x + F.p μ x) := by
    simp only [SecondEntryForms.cutoff]
    abel
  rw [← e F χ, ← e F' fun x ↦ 1 - χ x]
  simp only [SecondEntryForms.glue, SecondEntryForms.add_K, SecondEntryForms.add_ψ, SecondEntryForms.add_p, Ds2_add, D0_add, Pi.add_apply]
  abel

/-- **The conditions at a site near which the cut-off is one.** -/
theorem SiteConditions.glue_of_one (k : SiteConditions S G β X x i P Q γ W J U A F) (hχ : ∀ z, d1 x z ≤ S.L ^ i → χ z = 1) (hA : ∀ ν z, (z = x ∨ ∃ μ, z = x + unit _ μ) → (ν, z) ∈ bondsIn X → A' ν z = A ν z) : SiteConditions S G β X x i P Q γ W J U A' (F.glue F' (S.spacing 0 : ℂ) U χ) := by
  have hLi : 1 ≤ S.L ^ i := Nat.one_le_pow _ _ S.L_pos
  have hn : 2 < S.size := by linarith [S.four_mul_pow_lt_size (Nat.zero_le S.k), pow_zero S.L]
  have h₀ : χ x = 1 := hχ x (by simp [d1_self])
  have h₁ (μ : Fin 4) : χ (x + unit _ μ) = 1 := hχ _ ((d1_site_plus hn ⟨x, μ, true⟩).le.trans hLi)
  have h₂ (ν : Fin 4) : χ (x - unit _ ν) = 1 := hχ _ ((d1_site_plus hn ⟨x, ν, false⟩).le.trans hLi)
  have hK (μ ν : Fin 4) : (F.glue F' (S.spacing 0 : ℂ) U χ).K μ ν x = F.K μ ν x := by simp [SecondEntryForms.glue, h₀]
  have hψ : (F.glue F' (S.spacing 0 : ℂ) U χ).ψ x = F.ψ x := by simp [SecondEntryForms.glue, h₀]
  have hp (μ : Fin 4) : (F.glue F' (S.spacing 0 : ℂ) U χ).p μ x = F.p μ x := by
    change (F.cutoff _ U χ).p μ x + (F'.cutoff _ U fun x ↦ 1 - χ x).p μ x = _
    rw [SecondEntryForms.cutoff_p_eq_self h₀ (h₁ μ) fun ν _ ↦ h₂ ν, SecondEntryForms.cutoff_p_eq_zero (by rw [h₀, sub_self]) (by rw [h₁, sub_self]) fun ν _ ↦ by rw [h₂, sub_self], add_zero]
  have hA₀ {μ : Fin 4} (hb : (μ, x) ∈ bondsIn X) : A' μ x = A μ x := hA μ x (.inl rfl) hb
  exact
    { rep := fun μ hb ↦ by rw [k.rep μ hb, expMul, expMul, hA₀ hb]
      form_mem := fun μ hb ↦ by rw [hA₀ hb]; exact k.form_mem μ hb
      plaq_real := k.plaq_real
      plaq_pair := k.plaq_pair
      form_le := fun μ hb ↦ by rw [hA₀ hb]; exact k.form_le μ hb
      grad_le := fun μ ν hP ↦ by
        obtain ⟨c₁, c₂, c₃, c₄⟩ := plaqCorners_subset_iff.1 hP
        have e : Dfw (S.spacing 0 : ℂ) U μ (A' ν) x = Dfw (S.spacing 0 : ℂ) U μ (A ν) x := by
          rw [Dfw, Dfw, hA₀ (mem_bondsIn.2 ⟨c₁, c₃⟩), hA ν _ (.inr ⟨μ, rfl⟩) (mem_bondsIn.2 ⟨c₂, c₄⟩)]
        rw [e]
        exact k.grad_le μ ν hP
      K_mem := fun μ ν hP ↦ by rw [hK]; exact k.K_mem μ ν hP
      K_antisymm := fun μ ν hP ↦ by rw [hK, hK]; exact k.K_antisymm μ ν hP
      ψ_mem := by rw [hψ]; exact k.ψ_mem
      p_mem := fun μ hb ↦ by rw [hp]; exact k.p_mem μ hb
      second := fun μ hb ↦ by rw [SecondEntryForms.glue_second, h₀, sub_self, Complex.ofReal_one, Complex.ofReal_zero, one_smul, zero_smul, add_zero]; exact k.second μ hb
      size := k.size.glue_of_one hχ }

/-- **The conditions at a site near which the cut-off is zero.** -/
theorem SiteConditions.glue_of_zero (k : SiteConditions S G β X x i P Q γ W J U A F') (hχ : ∀ z, d1 x z ≤ S.L ^ i → χ z = 0) (hA : ∀ ν z, (z = x ∨ ∃ μ, z = x + unit _ μ) → (ν, z) ∈ bondsIn X → A' ν z = A ν z) : SiteConditions S G β X x i P Q γ W J U A' (F.glue F' (S.spacing 0 : ℂ) U χ) := by
  rw [SecondEntryForms.glue_comm]
  exact k.glue_of_one (fun z hz ↦ by rw [hχ z hz, sub_zero]) hA

/-- **The conditions at a site of the transition zone**: both forms represent the second entry in the zone `Z`, which contains the neighbourhood of the site. -/
theorem SiteConditions.glue (hG : G.LieInput) (hβ₀ : 0 ≤ β) (hβ₁ : β ≤ 1) (hκ : 0 ≤ κ) (hU : IsGField G U) (hUG : ∀ μ y, U μ y ∈ G.complexified) (hχ : ∀ z, χ z ∈ Set.Icc 0 1) (hχ' : ∀ z z', |χ z - χ z'| ≤ κ * ((d1 z z' : ℝ) / (S.L : ℝ) ^ h)) (hih : i ≤ h) (hZ : siteNbhd {x} (S.L ^ i + 2) ⊆ Z)
    (hF : F.IsFormOf G (S.spacing 0 : ℂ) U Z fun b ↦ J b.1.1 b.1.2) (hF' : F'.IsFormOf G (S.spacing 0 : ℂ) U Z fun b ↦ J b.1.1 b.1.2) (k : SiteConditions S G β Z x i P Q γ W J U A F) (k' : F'.IsOfSizeOn U Z {x} i β γ')
    (hA : ∀ ν z, (z = x ∨ ∃ μ, z = x + unit _ μ) → (ν, z) ∈ bondsIn Z → A' ν z = A ν z) : SiteConditions S G β X x i P Q ((1 + 8 * κ) * (γ + γ')) W J U A' (F.glue F' (S.spacing 0 : ℂ) U χ) := by
  have hLi : 1 ≤ S.L ^ i := Nat.one_le_pow _ _ S.L_pos
  have hUc (μ : Fin 4) (y : Site S.size) : U μ y ∈ G.complexified := hUG μ y
  -- the forms near the site
  have hY {y : Site S.size} (hy : y ∈ siteNbhd {x} 1) : siteNbhd {y} 2 ⊆ Z := fun w hw ↦ hZ (by
    obtain ⟨v, hv, h₁⟩ := mem_siteNbhd.1 hw
    obtain ⟨v', hv', h₂⟩ := mem_siteNbhd.1 hy
    obtain rfl := Finset.mem_singleton.1 hv
    obtain rfl := Finset.mem_singleton.1 hv'
    exact mem_siteNbhd.2 ⟨v', Finset.mem_singleton_self v', (dinf_triangle _ _ _).trans ((add_le_add h₁ h₂).trans (by omega))⟩)
  have hf := SecondEntryForms.IsFormOf.glue (X := siteNbhd {x} 1) (χ := χ) hG hF hF' hUc (fun y hy _ ↦ Finset.inter_subset_left.trans (hY hy)) fun y hy _ ↦ Finset.inter_subset_left.trans (hY hy)
  have hx := subset_siteNbhd {x} 1 (Finset.mem_singleton_self x)
  have hZx : siteNbhd {x} 2 ⊆ Z := hY hx
  have hPZ (μ ν : Fin 4) : plaqCorners x μ ν ⊆ Z := (plaqCorners_subset_siteNbhd_two x μ ν).trans hZx
  have hbZ (μ : Fin 4) : (μ, x) ∈ bondsIn Z := mem_bondsIn.2 ⟨hZx (subset_siteNbhd _ _ (Finset.mem_singleton_self x)), hZx (siteNbhd_mono subset_rfl one_le_two (add_unit_mem_siteNbhd x μ))⟩
  have hi (μ : Fin 4) : (μ, x) ∈ innerBondsIn (siteNbhd {x} 1) := mk_mem_innerBondsIn_siteNbhd (Finset.mem_singleton_self x) μ
  have hA₀ (μ : Fin 4) : A' μ x = A μ x := hA μ x (.inl rfl) (hbZ μ)
  exact
    { rep := fun μ _ ↦ by rw [k.rep μ (hbZ μ), expMul, expMul, hA₀]
      form_mem := fun μ _ ↦ by rw [hA₀]; exact k.form_mem μ (hbZ μ)
      plaq_real := fun μ ν hne _ ↦ k.plaq_real μ ν hne (hPZ μ ν)
      plaq_pair := fun μ ν hne _ ↦ k.plaq_pair μ ν hne (hPZ μ ν)
      form_le := fun μ _ ↦ by rw [hA₀]; exact k.form_le μ (hbZ μ)
      grad_le := fun μ ν _ ↦ by
        obtain ⟨c₁, c₂, c₃, c₄⟩ := plaqCorners_subset_iff.1 (hPZ μ ν)
        have e : Dfw (S.spacing 0 : ℂ) U μ (A' ν) x = Dfw (S.spacing 0 : ℂ) U μ (A ν) x := by
          rw [Dfw, Dfw, hA₀, hA ν _ (.inr ⟨μ, rfl⟩) (mem_bondsIn.2 ⟨c₂, c₄⟩)]
        rw [e]
        exact k.grad_le μ ν (hPZ μ ν)
      K_mem := fun μ ν _ ↦ (G.lieCSubmodule hG).add_mem ((G.lieCSubmodule hG).smul_mem _ (hF.K_mem x μ ν (hPZ μ ν))) ((G.lieCSubmodule hG).smul_mem _ (hF'.K_mem x μ ν (hPZ μ ν)))
      K_antisymm := fun μ ν _ ↦ by simp [SecondEntryForms.glue, hF.K_antisymm x μ ν (hPZ μ ν), hF'.K_antisymm x μ ν (hPZ μ ν), add_comm]
      ψ_mem := hf.ψ_mem x hx
      p_mem := fun μ _ ↦ hf.p_mem (μ, x) (hi μ)
      second := fun μ _ ↦ hf.eq (μ, x) (hi μ)
      size := k.size.glue hβ₀ hβ₁ hκ hU hχ hχ' hih hZ hZ k' }

end Sites

section Pair

variable {C : CubeSystem} {hD₀ : C.eM ≤ C.mT} {R₀ : ℕ} [NeZero R₀] (D₀ : DomainSeq C.toScales C.eM hD₀ R₀) {β κ CJ : ℝ} {d dZ ρ₀ ρ₁ : ℕ → ℝ} {h j : ℕ} {Ω : ℕ → Finset (Site C.size)} {X X₁ X₂ Z : Finset (Site C.size)} {W U : Config N C.size} {J A A₁ A₂ : Form1 N C.size} {F₁ F₂ : SecondEntryForms N C.size} {χ : Site C.size → ℝ}

omit [NeZero N] in
/-- The layer of a site does not depend on the set. -/
theorem mem_layerOf_of_mem {n : ℕ} {Ω : ℕ → Finset (Site n)} {X Y : Finset (Site n)} {j i : ℕ} {x : Site n} (h : x ∈ layerOf Ω j X i) (hx : x ∈ Y) : x ∈ layerOf Ω j Y i := by
  unfold layerOf at h ⊢
  split_ifs at h ⊢ <;> exact Finset.mem_inter.2 ⟨hx, (Finset.mem_inter.1 h).2⟩

/-- **Two representations of one pair** (Core `prop:membership-chain`): let the pair `(W, J)` satisfy the explicit conditions over the gauge field `U` with the factors `d` on `X₁`, with the form `A₁` and the forms `F₁`, and on `X₂`, with `A₂` and `F₂`, and let both hold on the transition zone `Z` with factors `d_Z` for which `2(1 + 8κ)d_Z ≤ d`.
Let the cut-off `χ` have first differences of at most `κ/a_h`, and let every site `x` of `X`, in the layer `i`, be of one of three kinds: `χ` is one within the distance `a_i` and `X` lies in `X₁` near `x`; `χ` is zero there and `X` lies in `X₂` near `x`; or the neighbourhood of `x` lies in `Z` and `i ≤ h`.  Then the pair satisfies the
explicit conditions on `X` with the factors `d`, with a form which is `A₁` where `χ ≠ 0` and `A₂` where `χ = 0`, and with the glued forms of the second entry. -/
theorem ExplicitConditions.glue (hG : G.LieInput) (hGc : G.carrier ≤ G.complexified) (hβ₀ : 0 ≤ β) (hβ₁ : β ≤ 1) (hκ : 0 ≤ κ) (hΩ : Ω 0 = Finset.univ) (hρ₁ : ∀ i ≤ j, dZ i * ρ₁ i ≤ 1 / 8) (hρ : ∀ i ≤ j, 0 ≤ ρ₀ i ∧ 0 ≤ ρ₁ i ∧ 0 ≤ ρ₀ i / CJ)
    (h₁ : ExplicitConditions D₀.toSeqDom G β (fun l ↦ C.toTorus (Ω l)) j (C.toTorus X₁) d ρ₀ ρ₁ CJ (W.cast D₀.size_eq_N0) (Form1.cast D₀.size_eq_N0 J) (U.cast D₀.size_eq_N0) (Form1.cast D₀.size_eq_N0 A₁) (F₁.cast D₀.size_eq_N0).K (F₁.cast D₀.size_eq_N0).ψ (F₁.cast D₀.size_eq_N0).p)
    (h₂ : ExplicitConditions D₀.toSeqDom G β (fun l ↦ C.toTorus (Ω l)) j (C.toTorus X₂) d ρ₀ ρ₁ CJ (W.cast D₀.size_eq_N0) (Form1.cast D₀.size_eq_N0 J) (U.cast D₀.size_eq_N0) (Form1.cast D₀.size_eq_N0 A₂) (F₂.cast D₀.size_eq_N0).K (F₂.cast D₀.size_eq_N0).ψ (F₂.cast D₀.size_eq_N0).p)
    (hZ₁ : ExplicitConditions D₀.toSeqDom G β (fun l ↦ C.toTorus (Ω l)) j (C.toTorus Z) dZ ρ₀ ρ₁ CJ (W.cast D₀.size_eq_N0) (Form1.cast D₀.size_eq_N0 J) (U.cast D₀.size_eq_N0) (Form1.cast D₀.size_eq_N0 A₁) (F₁.cast D₀.size_eq_N0).K (F₁.cast D₀.size_eq_N0).ψ (F₁.cast D₀.size_eq_N0).p)
    (hZ₂ : ExplicitConditions D₀.toSeqDom G β (fun l ↦ C.toTorus (Ω l)) j (C.toTorus Z) dZ ρ₀ ρ₁ CJ (W.cast D₀.size_eq_N0) (Form1.cast D₀.size_eq_N0 J) (U.cast D₀.size_eq_N0) (Form1.cast D₀.size_eq_N0 A₂) (F₂.cast D₀.size_eq_N0).K (F₂.cast D₀.size_eq_N0).ψ (F₂.cast D₀.size_eq_N0).p)
    (hd₀ : ∀ i ≤ j, 0 ≤ d i ∧ 0 ≤ dZ i) (hd : ∀ i ≤ j, 2 * (1 + 8 * κ) * dZ i ≤ d i) (hχ : ∀ z, χ z ∈ Set.Icc 0 1) (hχ' : ∀ z z', |χ z - χ z'| ≤ κ * ((d1 z z' : ℝ) / (C.L : ℝ) ^ h))
    (hcov : ∀ x ∈ X, ∀ i ≤ j, x ∈ layerOf Ω j X i → ((∀ z, d1 x z ≤ C.L ^ i → χ z = 1) ∧ ∀ y ∈ X, y ∈ siteNbhd {x} (C.L ^ i + 2) → y ∈ X₁) ∨ ((∀ z, d1 x z ≤ C.L ^ i → χ z = 0) ∧ ∀ y ∈ X, y ∈ siteNbhd {x} (C.L ^ i + 2) → y ∈ X₂) ∨ (i ≤ h ∧ siteNbhd {x} (C.L ^ i + 2) ⊆ Z))
    (hA₁ : ∀ x, χ x ≠ 0 → ∀ μ, A μ x = A₁ μ x) (hA₂ : ∀ x, χ x = 0 → ∀ μ, A μ x = A₂ μ x) :
    ExplicitConditions D₀.toSeqDom G β (fun l ↦ C.toTorus (Ω l)) j (C.toTorus X) d ρ₀ ρ₁ CJ (W.cast D₀.size_eq_N0) (Form1.cast D₀.size_eq_N0 J) (U.cast D₀.size_eq_N0) (Form1.cast D₀.size_eq_N0 A) ((F₁.offDiag.glue F₂.offDiag (C.spacing 0 : ℂ) U χ).cast D₀.size_eq_N0).K
      ((F₁.offDiag.glue F₂.offDiag (C.spacing 0 : ℂ) U χ).cast D₀.size_eq_N0).ψ ((F₁.offDiag.glue F₂.offDiag (C.spacing 0 : ℂ) U χ).cast D₀.size_eq_N0).p := by
  have hU : ∀ μ x, U μ x ∈ G.carrier := fun μ x ↦ by
    have := h₁.real_mem μ (x.cast D₀.size_eq_N0)
    rwa [Config.cast_apply_cast] at this
  have hW : ∀ μ x, W μ x ∈ G.complexified := fun μ x ↦ by
    have := h₁.pair_mem μ (x.cast D₀.size_eq_N0)
    rwa [Config.cast_apply_cast] at this
  have hγ : ∀ i ≤ j, 0 ≤ dZ i * (ρ₀ i / CJ) := fun i hi ↦ mul_nonneg (hd₀ i hi).2 (hρ i hi).2.2
  -- the conditions at the sites of the zone
  have hlayZ {x : Site C.size} (hx : x ∈ Z) : ∃ i ≤ j, x ∈ layerOf Ω j Z i := by
    obtain ⟨i, hi, -⟩ := exists_inLayer (S := D₀.toSeqDom) (Ω := fun l ↦ C.toTorus (Ω l)) (by rw [hΩ]; exact C.toTorus_univ) j (x.cast D₀.size_eq_N0)
    exact ⟨i, (D₀.inLayer_toTorus_iff hx).1 hi⟩
  have k₁ {x : Site C.size} (hx : x ∈ Z) {i : ℕ} (hi : i ≤ j) (hl : x ∈ layerOf Ω j Z i) := SiteConditions.of_explicitConditions D₀ hγ hZ₁ hx hi hl
  have k₂ {x : Site C.size} (hx : x ∈ Z) {i : ℕ} (hi : i ≤ j) (hl : x ∈ layerOf Ω j Z i) := SiteConditions.of_explicitConditions D₀ hγ hZ₂ hx hi hl
  -- the two forms agree on the bonds of the zone
  have hAZ {ν : Fin 4} {z : Site C.size} (hb : (ν, z) ∈ bondsIn Z) : A₁ ν z = A₂ ν z := by
    obtain ⟨i, hi, hl⟩ := hlayZ (mem_bondsIn.1 hb).1
    have c₁ := k₁ (mem_bondsIn.1 hb).1 hi hl
    have c₂ := k₂ (mem_bondsIn.1 hb).1 hi hl
    have h₀ := C.spacing_pos 0
    have hs {B : Form1 N C.size} (hB : C.spacing i * ‖B ν z‖ ≤ dZ i * ρ₁ i) : ‖(C.spacing 0 : ℂ) • B ν z‖ < 1 / 4 := by
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg h₀.le]
      exact ((mul_le_mul_of_nonneg_right (C.spacing_monotone (Nat.zero_le i)) (norm_nonneg _)).trans (hB.trans (hρ₁ i hi))).trans_lt (by norm_num)
    have e := (c₁.rep ν hb).symm.trans (c₂.rep ν hb)
    rw [expMul, expMul, mul_smul, mul_smul] at e
    exact smul_right_injective _ (by exact_mod_cast h₀.ne' : (C.spacing 0 : ℂ) ≠ 0) (eq_of_expU_I_smul_eq_of_small (hs (c₁.form_le ν hb)) (hs (c₂.form_le ν hb)) (mul_right_cancel e))
  have hF₁ : F₁.offDiag.IsFormOf G (C.spacing 0 : ℂ) U Z fun b ↦ J b.1.1 b.1.2 := by
    refine ⟨fun x μ ν hp ↦ ?_, fun x μ ν hp ↦ ?_, fun x hx ↦ ?_, fun b hb ↦ ?_, fun b hb ↦ ?_⟩
    · obtain ⟨i, hi, hl⟩ := hlayZ (hp (mem_plaqCorners_self x μ ν))
      exact (k₁ (hp (mem_plaqCorners_self x μ ν)) hi hl).K_mem μ ν hp
    · obtain ⟨i, hi, hl⟩ := hlayZ (hp (mem_plaqCorners_self x μ ν))
      exact (k₁ (hp (mem_plaqCorners_self x μ ν)) hi hl).K_antisymm μ ν hp
    · obtain ⟨i, hi, hl⟩ := hlayZ hx
      exact (k₁ hx hi hl).ψ_mem
    · have hx := (mem_bondsIn.1 (innerBondsIn_subset_bondsIn Z hb)).1
      obtain ⟨i, hi, hl⟩ := hlayZ hx
      exact (k₁ hx hi hl).p_mem b.1 hb
    · have hx := (mem_bondsIn.1 (innerBondsIn_subset_bondsIn Z hb)).1
      obtain ⟨i, hi, hl⟩ := hlayZ hx
      exact (k₁ hx hi hl).second b.1 hb
  have hF₂ : F₂.offDiag.IsFormOf G (C.spacing 0 : ℂ) U Z fun b ↦ J b.1.1 b.1.2 := by
    refine ⟨fun x μ ν hp ↦ ?_, fun x μ ν hp ↦ ?_, fun x hx ↦ ?_, fun b hb ↦ ?_, fun b hb ↦ ?_⟩
    · obtain ⟨i, hi, hl⟩ := hlayZ (hp (mem_plaqCorners_self x μ ν))
      exact (k₂ (hp (mem_plaqCorners_self x μ ν)) hi hl).K_mem μ ν hp
    · obtain ⟨i, hi, hl⟩ := hlayZ (hp (mem_plaqCorners_self x μ ν))
      exact (k₂ (hp (mem_plaqCorners_self x μ ν)) hi hl).K_antisymm μ ν hp
    · obtain ⟨i, hi, hl⟩ := hlayZ hx
      exact (k₂ hx hi hl).ψ_mem
    · have hx := (mem_bondsIn.1 (innerBondsIn_subset_bondsIn Z hb)).1
      obtain ⟨i, hi, hl⟩ := hlayZ hx
      exact (k₂ hx hi hl).p_mem b.1 hb
    · have hx := (mem_bondsIn.1 (innerBondsIn_subset_bondsIn Z hb)).1
      obtain ⟨i, hi, hl⟩ := hlayZ hx
      exact (k₂ hx hi hl).second b.1 hb
  refine ExplicitConditions.of_siteConditions D₀ hU hW (fun x hx i hi hl ↦ ?_) hΩ
  have hLi : 1 ≤ C.L ^ i := Nat.one_le_pow _ _ C.L_pos
  have hn : 2 < C.size := by linarith [C.four_mul_pow_lt_size (Nat.zero_le C.k), pow_zero C.L]
  have hγ₀ : ∀ i ≤ j, 0 ≤ d i * (ρ₀ i / CJ) := fun i hi ↦ mul_nonneg (hd₀ i hi).1 (hρ i hi).2.2
  have hnear {z : Site C.size} (hz : z = x ∨ ∃ μ, z = x + unit _ μ) : d1 x z ≤ C.L ^ i := by
    rcases hz with rfl | ⟨μ, rfl⟩
    · simp [d1_self]
    · exact (d1_site_plus hn ⟨x, μ, true⟩).le.trans hLi
  rcases hcov x hx i hi hl with ⟨c, hX⟩ | ⟨c, hX⟩ | ⟨hih, hZ⟩
  · have hx₁ : x ∈ X₁ := hX x hx (subset_siteNbhd _ _ (Finset.mem_singleton_self x))
    refine ((SiteConditions.of_explicitConditions D₀ hγ₀ h₁ hx₁ hi (mem_layerOf_of_mem hl hx₁)).of_local hX).glue_of_one c fun ν z hz _ ↦ hA₁ z ?_ ν
    rw [c z (hnear hz)]
    exact one_ne_zero
  · have hx₂ : x ∈ X₂ := hX x hx (subset_siteNbhd _ _ (Finset.mem_singleton_self x))
    exact ((SiteConditions.of_explicitConditions D₀ hγ₀ h₂ hx₂ hi (mem_layerOf_of_mem hl hx₂)).of_local hX).glue_of_zero c fun ν z hz _ ↦ hA₂ z (c z (hnear hz)) ν
  · have hxZ : x ∈ Z := hZ (subset_siteNbhd _ _ (Finset.mem_singleton_self x))
    have hl' := mem_layerOf_of_mem hl hxZ
    have hle : dZ i ≤ d i := le_trans (by linarith only [mul_nonneg hκ (hd₀ i hi).2, (hd₀ i hi).2]) (hd i hi)
    refine (SiteConditions.glue hG hβ₀ hβ₁ hκ hU (fun μ y ↦ hGc (hU μ y)) hχ hχ' hih hZ hF₁ hF₂ (k₁ hxZ hi hl') (k₂ hxZ hi hl').size fun ν z _ hb ↦ ?_).mono (mul_le_mul_of_nonneg_right hle (hρ i hi).1) (mul_le_mul_of_nonneg_right hle (hρ i hi).2.1) ?_
    · by_cases h₀ : χ z = 0
      · rw [hA₂ z h₀, hAZ hb]
      · exact hA₁ z h₀ ν
    · have := mul_le_mul_of_nonneg_right (hd i hi) (hρ i hi).2.2
      linarith only [this]

end Pair

end CoreLean.WilsonLoop

end
