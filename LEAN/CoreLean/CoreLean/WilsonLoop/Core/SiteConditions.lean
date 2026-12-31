module

public import CoreLean.WilsonLoop.Core.ChainExcess
public import CoreLean.WilsonLoop.Core.ExplicitConditionsBridge

/-!
# The explicit conditions at a site

The conditions (E1), (E3), and (E4) of `def:evaluation-pairs` are conditions at the sites of a domain `X`.  For the gluing of two representations of a pair near the old region (Core `prop:membership-chain`, the sites (a) to (c)) they are needed at one site, for configurations on the torus.  This file states them (`SiteConditions`) and shows that
the explicit conditions on `X` hold if and only if these conditions hold at the sites of `X`, in the unit of the layer of the site.

## Main statements

* `SiteConditions`: the conditions at the site `x`.
* `SiteConditions.of_explicitConditions`, `ExplicitConditions.of_siteConditions`: the two directions.
* `SiteConditions.of_local`: the conditions at `x` read the domain near `x` only.
-/

@[expose] public section

open scoped Pointwise Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SeqDom SequenceAverages SequenceOperators RetainedSmallField Transports LatticePaths LatticeKappa Blocks

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

/-- **The conditions (E1), (E3), and (E4) at the site `x` of `X`** (Core `def:evaluation-pairs`), in the unit `a_i`, for the configuration `W` with the second entry `J` over the gauge field `U`, with the form `A` and the forms `F` of the second entry: the plaquettes are at most `P(a₀/a_i)²`, the form with its first
differences at most `Q`, and the five numbers of the forms at most `γ`. -/
structure SiteConditions (S : Scales) (G : GaugeGroup N) (β : ℝ) (X : Finset (Site S.size)) (x : Site S.size) (i : ℕ) (P Q γ : ℝ) (W : Config N S.size) (J : Form1 N S.size) (U : Config N S.size) (A : Form1 N S.size) (F : SecondEntryForms N S.size) : Prop where
  rep : ∀ μ, (μ, x) ∈ bondsIn X → W μ x = expMul (S.spacing 0 : ℂ) A U μ x
  form_mem : ∀ μ, (μ, x) ∈ bondsIn X → A μ x ∈ G.lieC
  plaq_real : ∀ μ ν, μ ≠ ν → plaqCorners x μ ν ⊆ X → hs ((plaq U μ ν x : Matrix (Fin N) (Fin N) ℂ) - 1) ≤ P * (S.spacing 0 / S.spacing i) ^ 2
  plaq_pair : ∀ μ ν, μ ≠ ν → plaqCorners x μ ν ⊆ X → hs ((plaq W μ ν x : Matrix (Fin N) (Fin N) ℂ) - 1) ≤ P * (S.spacing 0 / S.spacing i) ^ 2
  form_le : ∀ μ, (μ, x) ∈ bondsIn X → S.spacing i * ‖A μ x‖ ≤ Q
  grad_le : ∀ μ ν, plaqCorners x μ ν ⊆ X → S.spacing i ^ 2 * ‖Dfw (S.spacing 0 : ℂ) U μ (A ν) x‖ ≤ Q
  K_mem : ∀ μ ν, plaqCorners x μ ν ⊆ X → F.K μ ν x ∈ G.lieC
  K_antisymm : ∀ μ ν, plaqCorners x μ ν ⊆ X → F.K ν μ x = -F.K μ ν x
  ψ_mem : F.ψ x ∈ G.lieC
  p_mem : ∀ μ, (μ, x) ∈ innerBondsIn X → F.p μ x ∈ G.lieC
  second : ∀ μ, (μ, x) ∈ innerBondsIn X → J μ x = Ds2 (S.spacing 0 : ℂ) U F.K μ x + D0 (S.spacing 0 : ℂ) U F.ψ μ x + F.p μ x
  size : F.IsOfSizeOn U X {x} i β γ

section Bridge

variable {C : CubeSystem} {hD₀ : C.eM ≤ C.mT} {R₀ : ℕ} [NeZero R₀] (D₀ : DomainSeq C.toScales C.eM hD₀ R₀) {β CJ : ℝ} {d ρ₀ ρ₁ : ℕ → ℝ} {j : ℕ} {Ω : ℕ → Finset (Site C.size)} {X : Finset (Site C.size)} {W U : Config N C.size} {J A : Form1 N C.size} {F : SecondEntryForms N C.size}

/-- **The conditions at the sites from the explicit conditions**: the diagonal of `K`, which the explicit conditions do not read, is set to zero. -/
theorem SiteConditions.of_explicitConditions (hd : ∀ i ≤ j, 0 ≤ d i * (ρ₀ i / CJ))
    (h : ExplicitConditions D₀.toSeqDom G β (fun l ↦ C.toTorus (Ω l)) j (C.toTorus X) d ρ₀ ρ₁ CJ (W.cast D₀.size_eq_N0) (Form1.cast D₀.size_eq_N0 J) (U.cast D₀.size_eq_N0) (Form1.cast D₀.size_eq_N0 A) (F.cast D₀.size_eq_N0).K (F.cast D₀.size_eq_N0).ψ (F.cast D₀.size_eq_N0).p)
    {x : Site C.size} (hx : x ∈ X) {i : ℕ} (hi : i ≤ j) (hl : x ∈ layerOf Ω j X i) : SiteConditions C.toScales G β X x i (d i * ρ₀ i) (d i * ρ₁ i) (d i * (ρ₀ i / CJ)) W J U A F.offDiag := by
  have hX := D₀.ef_preimage_toTorus X
  have hin : InLayer D₀.toSeqDom (fun l ↦ C.toTorus (Ω l)) j i (x.cast D₀.size_eq_N0) := (D₀.inLayer_toTorus_iff hx).2 ⟨hi, hl⟩
  have hfine : x.cast D₀.size_eq_N0 ∈ fineSet D₀.toSeqDom (C.toTorus X) := (Set.ext_iff.1 hX _).2 (Site.cast_mem_image_cast.2 hx)
  have hoff (μ ν : Fin 4) (y : Site C.size) : (F.cast D₀.size_eq_N0).offDiag.K μ ν (y.cast D₀.size_eq_N0) = F.offDiag.K μ ν y := by
    by_cases hμν : μ = ν
    · subst hμν
      simp
    · rw [SecondEntryForms.offDiag_K_of_ne _ hμν, SecondEntryForms.offDiag_K_of_ne _ hμν, SecondEntryForms.cast_K_apply_cast]
  have hp₂ := pow_pos (C.spacing_pos i) 2
  refine ⟨fun μ hb ↦ ?_, fun μ hb ↦ ?_, fun μ ν hne hp ↦ ?_, fun μ ν hne hp ↦ ?_, fun μ hb ↦ ?_, fun μ ν hp ↦ ?_, fun μ ν hp ↦ ?_, fun μ ν hp ↦ ?_, ?_, fun μ hb ↦ ?_, fun μ hb ↦ ?_, ⟨fun y hy μ ν hp ↦ ?_, ?_, fun y hy _ ↦ ?_, ?_, fun b hb hy ↦ ?_⟩⟩
  · have := h.rep μ _ ((cast_mem_bondsOf_fineSet_iff hX).2 hb)
    rwa [Config.cast_apply_cast, Config.cast_apply_cast, Form1.cast_apply_cast, D₀.aC_toSeqDom] at this
  · have := h.form_mem μ _ ((cast_mem_bondsOf_fineSet_iff hX).2 hb)
    rwa [Form1.cast_apply_cast] at this
  · have := h.plaq_real i _ hin μ ν hne ((plaqIn_fineSet_cast_iff hX).2 hp)
    rwa [plaq_cast, D₀.a0_toSeqDom, D₀.sp_toSeqDom] at this
  · have := h.plaq_pair i _ hin μ ν hne ((plaqIn_fineSet_cast_iff hX).2 hp)
    rwa [plaq_cast, D₀.a0_toSeqDom, D₀.sp_toSeqDom] at this
  · have := h.form_sup i _ hin μ ((cast_mem_bondsOf_fineSet_iff hX).2 hb)
    rwa [Form1.cast_apply_cast, D₀.sp_toSeqDom] at this
  · have := h.form_grad i _ hin μ ν ((plaqIn_fineSet_cast_iff hX).2 hp)
    rw [D₀.sp_toSeqDom, D₀.aC_toSeqDom] at this
    change C.spacing i ^ 2 * ‖Dfw _ _ μ (Form1.cast D₀.size_eq_N0 A ν) (x.cast D₀.size_eq_N0)‖ ≤ _ at this
    rwa [Dfw_cast] at this
  · by_cases hμν : μ = ν
    · subst hμν
      simpa using GaugeGroup.lie_subset_lieC G.zero_mem_lie
    · have := h.K_mem μ ν _ hμν ((plaqIn_fineSet_cast_iff hX).2 hp)
      rwa [SecondEntryForms.cast_K_apply_cast, ← SecondEntryForms.offDiag_K_of_ne _ hμν] at this
  · by_cases hμν : μ = ν
    · subst hμν
      simp
    · have := h.K_skew μ ν _ hμν ((plaqIn_fineSet_cast_iff hX).2 hp)
      rwa [SecondEntryForms.cast_K_apply_cast, SecondEntryForms.cast_K_apply_cast, ← SecondEntryForms.offDiag_K_of_ne _ hμν, ← SecondEntryForms.offDiag_K_of_ne _ (Ne.symm hμν)] at this
  · have := h.ψ_mem _ hfine
    rwa [SecondEntryForms.cast_ψ_apply_cast] at this
  · have := h.p_mem μ _ ((isInteriorBond_fineSet_cast_iff hX).2 hb)
    rwa [SecondEntryForms.cast_p_apply_cast] at this
  · have := h.second μ _ ((isInteriorBond_fineSet_cast_iff hX).2 hb)
    rw [Form1.cast_apply_cast, D₀.aC_toSeqDom, SecondEntryForms.Ds2_cast_apply_cast, SecondEntryForms.D0_cast_apply_cast, SecondEntryForms.cast_p_apply_cast] at this
    rw [SecondEntryForms.Ds2_offDiag, SecondEntryForms.offDiag_ψ, SecondEntryForms.offDiag_p]
    exact this
  · obtain rfl := Finset.mem_singleton.1 hy
    by_cases hμν : μ = ν
    · subst hμν
      simpa using hd i hi
    · have := h.K_sup i _ hin μ ν hμν ((plaqIn_fineSet_cast_iff hX).2 hp)
      rwa [SecondEntryForms.cast_K_apply_cast, D₀.sp_toSeqDom, ← SecondEntryForms.offDiag_K_of_ne _ hμν] at this
  · rw [plaqCell_eq_squareOffsets]
    refine (D₀.holderBoundOn_iff_holderTerm_le (O := fun q : Fin 4 × Fin 4 ↦ squareOffsets q.1 q.2) (fun q ↦ by simp [squareOffsets]) (f := fun q ↦ F.offDiag.K q.1 q.2) (g := fun q ↦ (F.cast D₀.size_eq_N0).offDiag.K q.1 q.2) (fun q y ↦ hoff q.1 q.2 y)).2 ?_
    rintro ⟨μ, ν⟩ y x' γ hy hB hne hl' hγ
    obtain rfl := Finset.mem_singleton.1 hy
    dsimp only
    by_cases hμν : μ = ν
    · subst hμν
      simpa [Ad] using div_nonneg (hd i hi) hp₂.le
    · rw [SecondEntryForms.offDiag_K_of_ne _ hμν, SecondEntryForms.offDiag_K_of_ne _ hμν]
      have := h.K_holder i _ hin μ ν (x'.cast D₀.size_eq_N0) γ hμν hB hne hl' hγ
      rwa [D₀.sp_toSeqDom, ← le_div_iff₀' hp₂] at this
  · obtain rfl := Finset.mem_singleton.1 hy
    have := h.ψ_sup i _ hin hfine
    rwa [SecondEntryForms.cast_ψ_apply_cast, D₀.sp_toSeqDom] at this
  · rw [siteCell_eq_siteOffsets]
    refine (D₀.holderBoundOn_iff_holderTerm_le (O := fun _ : Unit ↦ siteOffsets) (fun _ ↦ by simp [siteOffsets]) (f := fun _ ↦ F.offDiag.ψ) (g := fun _ ↦ (F.cast D₀.size_eq_N0).ψ) (fun _ y ↦ SecondEntryForms.cast_ψ_apply_cast D₀.size_eq_N0 F y)).2 ?_
    rintro - y x' γ hy hB hne hl' hγ
    obtain rfl := Finset.mem_singleton.1 hy
    have := h.ψ_holder i _ hin (x'.cast D₀.size_eq_N0) γ hB hne hl' hγ
    rwa [D₀.sp_toSeqDom, ← le_div_iff₀' hp₂] at this
  · obtain ⟨μ, y⟩ := b
    obtain rfl : y = x := Finset.mem_singleton.1 hy
    have := h.p_sup i _ hin μ ((isInteriorBond_fineSet_cast_iff hX).2 hb)
    rwa [SecondEntryForms.cast_p_apply_cast, D₀.sp_toSeqDom] at this

/-- **The explicit conditions from the conditions at the sites.** -/
theorem ExplicitConditions.of_siteConditions (hU : ∀ μ x, U μ x ∈ G.carrier) (hW : ∀ μ x, W μ x ∈ G.complexified) (h : ∀ x ∈ X, ∀ i ≤ j, x ∈ layerOf Ω j X i → SiteConditions C.toScales G β X x i (d i * ρ₀ i) (d i * ρ₁ i) (d i * (ρ₀ i / CJ)) W J U A F) (hΩ : Ω 0 = Finset.univ) :
    ExplicitConditions D₀.toSeqDom G β (fun l ↦ C.toTorus (Ω l)) j (C.toTorus X) d ρ₀ ρ₁ CJ (W.cast D₀.size_eq_N0) (Form1.cast D₀.size_eq_N0 J) (U.cast D₀.size_eq_N0) (Form1.cast D₀.size_eq_N0 A) (F.cast D₀.size_eq_N0).K (F.cast D₀.size_eq_N0).ψ (F.cast D₀.size_eq_N0).p := by
  have hX := D₀.ef_preimage_toTorus X
  have hp₂ (i : ℕ) := pow_pos (C.spacing_pos i) 2
  -- the layers of the sites of `X`
  have hlay {i : ℕ} {x : Site C.size} (hx : x ∈ X) (hy : InLayer D₀.toSeqDom (fun l ↦ C.toTorus (Ω l)) j i (x.cast D₀.size_eq_N0)) := h x hx i ((D₀.inLayer_toTorus_iff hx).1 hy).1 ((D₀.inLayer_toTorus_iff hx).1 hy).2
  have hex {x : Site C.size} (hx : x ∈ X) : ∃ i, SiteConditions C.toScales G β X x i (d i * ρ₀ i) (d i * ρ₁ i) (d i * (ρ₀ i / CJ)) W J U A F := by
    obtain ⟨i, hi, -⟩ := exists_inLayer (S := D₀.toSeqDom) (Ω := fun l ↦ C.toTorus (Ω l)) (by rw [hΩ]; exact C.toTorus_univ) j (x.cast D₀.size_eq_N0)
    exact ⟨i, hlay hx hi⟩
  refine
    { rep := fun μ y hy ↦ ?_
      real_mem := fun μ y ↦ ?_
      pair_mem := fun μ y ↦ ?_
      form_mem := fun μ y hy ↦ ?_
      plaq_real := fun i y hy μ ν hne hp ↦ ?_
      plaq_pair := fun i y hy μ ν hne hp ↦ ?_
      form_sup := fun i y hy μ hb ↦ ?_
      form_grad := fun i y hy μ ν hp ↦ ?_
      K_mem := fun μ ν y _ hp ↦ ?_
      ψ_mem := fun y hy ↦ ?_
      p_mem := fun μ y hy ↦ ?_
      K_skew := fun μ ν y _ hp ↦ ?_
      second := fun μ y hy ↦ ?_
      K_sup := fun i y hy μ ν _ hp ↦ ?_
      K_holder := fun i y hy μ ν y' γ hne hB hyy hd' hγ ↦ ?_
      ψ_sup := fun i y hy hyX ↦ ?_
      ψ_holder := fun i y hy y' γ hB hyy hd' hγ ↦ ?_
      p_sup := fun i y hy μ hb ↦ ?_ }
  all_goals try obtain ⟨x', rfl⟩ := Site.cast_surjective D₀.size_eq_N0 y'
  all_goals obtain ⟨x, rfl⟩ := Site.cast_surjective D₀.size_eq_N0 y
  · have hb := (cast_mem_bondsOf_fineSet_iff hX).1 hy
    obtain ⟨i, k⟩ := hex (mem_bondsIn.1 hb).1
    rw [Config.cast_apply_cast, Config.cast_apply_cast, Form1.cast_apply_cast, D₀.aC_toSeqDom]
    exact k.rep μ hb
  · rw [Config.cast_apply_cast]
    exact hU μ x
  · rw [Config.cast_apply_cast]
    exact hW μ x
  · have hb := (cast_mem_bondsOf_fineSet_iff hX).1 hy
    obtain ⟨i, k⟩ := hex (mem_bondsIn.1 hb).1
    rw [Form1.cast_apply_cast]
    exact k.form_mem μ hb
  · have hpx := (plaqIn_fineSet_cast_iff hX).1 hp
    rw [plaq_cast, D₀.a0_toSeqDom, D₀.sp_toSeqDom]
    exact (hlay (hpx (mem_plaqCorners_self x μ ν)) hy).plaq_real μ ν hne hpx
  · have hpx := (plaqIn_fineSet_cast_iff hX).1 hp
    rw [plaq_cast, D₀.a0_toSeqDom, D₀.sp_toSeqDom]
    exact (hlay (hpx (mem_plaqCorners_self x μ ν)) hy).plaq_pair μ ν hne hpx
  · have hb' := (cast_mem_bondsOf_fineSet_iff hX).1 hb
    rw [Form1.cast_apply_cast, D₀.sp_toSeqDom]
    exact (hlay (mem_bondsIn.1 hb').1 hy).form_le μ hb'
  · have hpx := (plaqIn_fineSet_cast_iff hX).1 hp
    rw [D₀.sp_toSeqDom, D₀.aC_toSeqDom]
    change C.spacing i ^ 2 * ‖Dfw _ _ μ (Form1.cast D₀.size_eq_N0 A ν) (x.cast D₀.size_eq_N0)‖ ≤ _
    rw [Dfw_cast]
    exact (hlay (hpx (mem_plaqCorners_self x μ ν)) hy).grad_le μ ν hpx
  · have hpx := (plaqIn_fineSet_cast_iff hX).1 hp
    obtain ⟨i, k⟩ := hex (hpx (mem_plaqCorners_self x μ ν))
    rw [SecondEntryForms.cast_K_apply_cast]
    exact k.K_mem μ ν hpx
  · have hx : x ∈ X := Site.cast_mem_image_cast.1 ((Set.ext_iff.1 hX _).1 hy)
    obtain ⟨i, k⟩ := hex hx
    rw [SecondEntryForms.cast_ψ_apply_cast]
    exact k.ψ_mem
  · have hb := (isInteriorBond_fineSet_cast_iff hX).1 hy
    obtain ⟨i, k⟩ := hex (mem_bondsIn.1 (innerBondsIn_subset_bondsIn X hb)).1
    rw [SecondEntryForms.cast_p_apply_cast]
    exact k.p_mem μ hb
  · have hpx := (plaqIn_fineSet_cast_iff hX).1 hp
    obtain ⟨i, k⟩ := hex (hpx (mem_plaqCorners_self x μ ν))
    rw [SecondEntryForms.cast_K_apply_cast, SecondEntryForms.cast_K_apply_cast]
    exact k.K_antisymm μ ν hpx
  · have hb := (isInteriorBond_fineSet_cast_iff hX).1 hy
    obtain ⟨i, k⟩ := hex (mem_bondsIn.1 (innerBondsIn_subset_bondsIn X hb)).1
    rw [Form1.cast_apply_cast, D₀.aC_toSeqDom, SecondEntryForms.Ds2_cast_apply_cast, SecondEntryForms.D0_cast_apply_cast, SecondEntryForms.cast_p_apply_cast]
    exact k.second μ hb
  · have hpx := (plaqIn_fineSet_cast_iff hX).1 hp
    rw [SecondEntryForms.cast_K_apply_cast, D₀.sp_toSeqDom]
    exact (hlay (hpx (mem_plaqCorners_self x μ ν)) hy).size.K_le x (Finset.mem_singleton_self x) μ ν hpx
  · have h0 (q : Fin 4 × Fin 4) : (0 : Fin 4 → ℤ) ∈ squareOffsets q.1 q.2 := by simp [squareOffsets]
    have hK := (hlay (D₀.mem_of_pairBox_subset_toTorus (h0 (μ, ν)) hB) hy).size.K_holder
    rw [plaqCell_eq_squareOffsets] at hK
    rw [D₀.sp_toSeqDom, ← le_div_iff₀' (hp₂ i)]
    exact D₀.holderTerm_le_of_holderBoundOn h0 (g := fun q ↦ (F.cast D₀.size_eq_N0).K q.1 q.2) (fun q x ↦ SecondEntryForms.cast_K_apply_cast D₀.size_eq_N0 F _ _ x) hK (μ, ν) hB (Finset.mem_singleton_self x) hyy hd' hγ
  · have hx : x ∈ X := Site.cast_mem_image_cast.1 ((Set.ext_iff.1 hX _).1 hyX)
    rw [SecondEntryForms.cast_ψ_apply_cast, D₀.sp_toSeqDom]
    exact (hlay hx hy).size.ψ_le x (Finset.mem_singleton_self x) hx
  · have h0 : (0 : Fin 4 → ℤ) ∈ siteOffsets := by simp [siteOffsets]
    have hψ := (hlay (D₀.mem_of_pairBox_subset_toTorus h0 hB) hy).size.ψ_holder
    rw [siteCell_eq_siteOffsets] at hψ
    rw [D₀.sp_toSeqDom, ← le_div_iff₀' (hp₂ i)]
    exact D₀.holderTerm_le_of_holderBoundOn (fun _ ↦ h0) (g := fun _ ↦ (F.cast D₀.size_eq_N0).ψ) (fun _ x ↦ SecondEntryForms.cast_ψ_apply_cast D₀.size_eq_N0 F x) hψ () hB (Finset.mem_singleton_self x) hyy hd' hγ
  · have hb' := (isInteriorBond_fineSet_cast_iff hX).1 hb
    rw [SecondEntryForms.cast_p_apply_cast, D₀.sp_toSeqDom]
    exact (hlay (mem_bondsIn.1 (innerBondsIn_subset_bondsIn X hb')).1 hy).size.p_le (μ, x) hb' (Finset.mem_singleton_self x)

end Bridge

end CoreLean.WilsonLoop

end
