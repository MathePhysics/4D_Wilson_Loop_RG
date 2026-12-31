module

public import CoreLean.WilsonLoop.Core.ChainMembership
public import CoreLean.WilsonLoop.Core.GluedSecondEntry
public import CoreLean.WilsonLoop.Core.InnerNumbersLayer
public import CoreLean.WilsonLoop.Core.SegmentFamily

/-!
# The outer family in the unit of the old region

Core, `prop:third-pair`(iii), `prop:membership-moves`. Near the old region the argument has the unit `a_n` of the new region, and the unit of the sequence of the label is `a_h`. In the unit `a_h` the bounds
of the argument are smaller by the factor `a_h/a_n`, and the excess is measured in this unit. So the third configuration has there bounds much smaller than the radii.

* `DomainSeq.IsExcessOn.mono_set`: the excess on a smaller set.
* `DomainSeq.IsExcessOn.nearConditions`: the explicit conditions in the one unit `a_h`.
* `DomainSeq.IsExcessOn.shellConditions`: the explicit conditions with an eighth of the radii where the output has a lower layer than the argument.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SeqDom SequenceAverages SequenceOperators RetainedSmallField Transports LatticePaths LatticeKappa Blocks PairTerms PairConcrete RetainedVariational RetainedGauge

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {C : CubeSystem} {e : ℕ} {he : e ≤ C.mT} {R : ℕ} {D : DomainSeq C.toScales e he R} {hD₀ : C.eM ≤ C.mT} {R₀ : ℕ} [NeZero R₀]

omit [NeZero N] in
theorem DomainSeq.IsExcessOn.mono_set {hG : G.LieInput} {β : ℝ} {X X' : Finset (Site C.size)} (hX : X' ⊆ X) {U Ub W₀ : Config N C.size} {ρ : Site C.size → ℝ} {𝔡 : Form1 N C.size}
    {F : SecondEntryForms N C.size} (h : D.IsExcessOn hG X β U Ub W₀ ρ 𝔡 F) : D.IsExcessOn hG X' β U Ub W₀ ρ 𝔡 F where
  form_mem b hb := h.form_mem b (bondsIn_mono hX hb)
  unitNorm_le x hx := h.unitNorm_le x (hX hx)
  isFormOf := {
    K_mem := fun x μ ν hp ↦ h.isFormOf.K_mem x μ ν (hp.trans hX)
    K_antisymm := fun x μ ν hp ↦ h.isFormOf.K_antisymm x μ ν (hp.trans hX)
    ψ_mem := fun x hx ↦ h.isFormOf.ψ_mem x (hX hx)
    p_mem := fun b hb ↦ h.isFormOf.p_mem b (innerBondsIn_mono hX hb)
    eq := fun b hb ↦ h.isFormOf.eq b (innerBondsIn_mono hX hb) }
  size_le x hx := (h.size_le x (hX hx)).of_local fun _ hy _ ↦ hX hy
  ψ_eq := h.ψ_eq

/-- **The outer pair in the unit of the old region** (`prop:third-pair`(iii)): let the argument satisfy explicit conditions on `Y`, let `X'` lie where the unit of the third link is `a_h`, and let the bounds
of the argument in this unit be at most `v₀/2`, `v₁/2` there and the excess at most `v₀/(320C_JC_α)`. Then the pair with the excess satisfies the explicit conditions in the one unit `a_h` with the numbers
`v₀`, `v₁`. The gauge field and the forms are those of `BaseForms.withExcess`. -/
theorem DomainSeq.IsExcessOn.nearConditions (D₀ : DomainSeq C.toScales C.eM hD₀ R₀) (hG : G.LieInput) {βd CJ Cα : ℝ} {d ρ₀ ρ₁ : ℕ → ℝ} {n h : ℕ} {Ω : ℕ → Set (Tor (ellT D₀.toSeqDom.L D₀.toSeqDom.mT))}
    {Y Y' : Set (Tor (ellT D₀.toSeqDom.L D₀.toSeqDom.mT))} {X X' : Finset (Site C.size)} (hX : X' ⊆ X) (hY : Y' = C.toTorus X') (hXY : C.toTorus X' ⊆ Y) (hL : 28 ≤ C.L) (hN : 4 < C.size) (hβd : 0 ≤ βd)
    (hCJ : 1 ≤ CJ) (hCα : 1 ≤ Cα) (hΩ : Ω 0 = Set.univ) {Ub U W₀ : Config N C.size} {A' 𝔢 : Form1 N C.size} {P : BaseForms N D₀.toSeqDom} (hPA : P.A = Form1.cast D₀.size_eq_N0 A')
    {Fe : SecondEntryForms N C.size} {ρ : Site C.size → ℝ}
    (hq : ExplicitConditions D₀.toSeqDom G βd Ω n Y d ρ₀ ρ₁ CJ (Ub.cast D₀.size_eq_N0) (Form1.cast D₀.size_eq_N0 (current (C.spacing 0 : ℂ) hG W₀)) (U.cast D₀.size_eq_N0) P.A P.K P.ψ P.p)
    (hF : D.IsExcessOn hG X βd U Ub W₀ ρ 𝔢 Fe) {v₀ v₁ : ℝ} (hv₀ : 0 ≤ v₀) (hv₁ : 0 ≤ v₁) (hv : v₀ ≤ Cα * v₁) (hs₀ : √N * v₀ ≤ 1 / 512) (hs₁ : v₁ ≤ 1 / 1024)
    (hunit : ∀ x ∈ X', D.toDomSeq.sc x = h ∧ 320 * CJ * Cα * ρ x ≤ v₀)
    (harg : ∀ x ∈ X', ∀ m, InLayer D₀.toSeqDom Ω n m (x.cast D₀.size_eq_N0) → h ≤ m ∧ C.spacing h / C.spacing m * (d m * ρ₀ m) ≤ v₀ / 2 ∧ C.spacing h / C.spacing m * (d m * ρ₁ m) ≤ v₁ / 2)
    {W : Config N (SequenceAverages.N0 D₀.toSeqDom)} (hW : ∀ μ x, W μ x ∈ G.complexified) (hWX : EqOnBondsIn X (W.cast D₀.size_eq_N0.symm) (expMul (C.spacing 0 : ℂ) 𝔢 Ub)) :
    ExplicitConditions D₀.toSeqDom G βd (fun _ ↦ Set.univ) h Y' (fun _ ↦ 1) (fun _ ↦ v₀) (fun _ ↦ v₁) CJ W (current (aC D₀.toSeqDom) hG W) (U.cast D₀.size_eq_N0) (P.withExcess D₀ A' 𝔢 Fe).A
      (P.withExcess D₀ A' 𝔢 Fe).K (P.withExcess D₀ A' 𝔢 Fe).ψ (P.withExcess D₀ A' 𝔢 Fe).p := by
  subst hY
  have hlayer (x : Site (SequenceAverages.N0 D₀.toSeqDom)) (i : ℕ) (hi : InLayer D₀.toSeqDom (fun _ ↦ Set.univ) h i x) : i = h := hi.le.eq_or_lt.resolve_right (fun hlt ↦ hi.notMem hlt (Set.mem_univ _))
  have hgr {v : ℝ} (hv' : 0 ≤ v) : RadiusGrowth (fun _ ↦ v) := fun i g hig ↦ by
    have h₁ : (2 : ℝ) ≤ 2 ^ (g - i) := le_self_pow₀ (by norm_num) (by omega)
    linarith only [mul_le_mul_of_nonneg_right h₁ hv', hv']
  -- the argument in the unit of the old region
  have h₁ : ExplicitConditions D₀.toSeqDom G βd (fun _ ↦ Set.univ) h (C.toTorus X') (fun m ↦ 1 / 2 * layerFactor (1 / 4) h m) (fun _ ↦ v₀) (fun _ ↦ v₁) CJ (Ub.cast D₀.size_eq_N0)
      (Form1.cast D₀.size_eq_N0 (current (C.spacing 0 : ℂ) hG W₀)) (U.cast D₀.size_eq_N0) (Form1.cast D₀.size_eq_N0 A') P.K P.ψ P.p := by
    refine ExplicitConditions.thirdZoneRestrict (D := D₀) (X := X') (j := h) (Ω' := fun _ ↦ Set.univ) (d' := fun m ↦ 1 / 2 * layerFactor (1 / 4) h m) (ρ₀ := fun _ ↦ v₀) (ρ₁ := fun _ ↦ v₁) (hPA ▸ hq) hβd hΩ
      (zero_le_one.trans hCJ) hXY fun x hx i m hi hm ↦ ?_
    obtain rfl := hlayer _ i hi
    obtain ⟨p₁, p₂, p₃⟩ := harg x hx m hm
    rw [layerFactor_self, mul_one]
    exact ⟨p₁, by linarith only [p₂], by linarith only [p₃]⟩
  have hF' : D.IsExcessOn hG X' βd U Ub W₀ ρ 𝔢 Fe := hF.mono_set hX
  have hsmall (x : Site C.size) (hx : x ∈ X') : ρ x ≤ v₀ / 320 := by
    have h₂ : 0 ≤ ρ x := (unitNorm_nonneg (D.spacingAt_pos x).le).trans (hF'.unitNorm_le x hx)
    have h₃ : 1 ≤ CJ * Cα := one_le_mul_of_one_le_of_one_le hCJ hCα
    have h₄ := mul_le_mul_of_nonneg_right h₃ h₂
    have h₅ := (hunit x hx).2
    linarith only [h₄, h₅]
  have hv₀' : v₀ ≤ 1 / 512 := by
    have hn : 1 ≤ √(N : ℝ) := Real.one_le_sqrt.2 (by exact_mod_cast NeZero.one_le)
    exact (le_mul_of_one_le_left hv₀ hn).trans hs₀
  have hW' (μ : Fin 4) (x : Site C.size) : W.cast D₀.size_eq_N0.symm μ x ∈ G.complexified := by
    rw [Config.cast_apply_eq]
    exact hW _ _
  have key := ExplicitConditions.of_isExcessOn (β := 1 / 4) (βd := βd) (θ := 1 / 2) (CJ := CJ) (Cα := Cα) (ρ₀ := fun _ ↦ v₀) (ρ₁ := fun _ ↦ v₁) (n := h) (j := h) (Ω := fun _ ↦ Set.univ) (Y := C.toTorus X')
    (Ub := Ub) (U := U) (W₀ := W₀) (J₀ := current (C.spacing 0 : ℂ) hG W₀) (A' := A') (𝔡 := 𝔢) (K := P.K) (ψ := P.ψ) (p := P.p) (X := X') (ρ := ρ) (F := Fe) (Ω' := fun _ ↦ Finset.univ)
    (V := W.cast D₀.size_eq_N0.symm) (J' := current (C.spacing 0 : ℂ) hG (W.cast D₀.size_eq_N0.symm)) D₀ hG hL hN (by norm_num) (by norm_num) (by norm_num) le_rfl hβd hCJ hCα (fun _ ↦ hv₀) (fun _ ↦ hv₁) (hgr hv₀) (hgr hv₁)
    (fun _ ↦ hv) (fun _ ↦ hs₀) (fun _ ↦ hs₁) h₁ rfl subset_rfl hF' (fun _ _ ↦ rfl) (fun x hx ↦ (hsmall x hx).trans (by linarith only [hv₀'])) le_rfl (fun x hx i hi hxi m hm ↦ ?_) hW'
    (fun b hb ↦ hWX b (bondsIn_mono hX hb)) (fun b hb ↦ current_congr_of_eqOnBondsIn (C.spacing 0 : ℂ) hG (fun a ha ↦ hWX a (bondsIn_mono hX ha)) hb)
  · have e₁ : Form1.cast D₀.size_eq_N0 (current (C.spacing 0 : ℂ) hG (W.cast D₀.size_eq_N0.symm)) = current (aC D₀.toSeqDom) hG W := by
      rw [Form1.cast_current, D₀.aC_toSeqDom, Config.cast_cast, Config.cast_rfl]
    have e₂ : (W.cast D₀.size_eq_N0.symm).cast D₀.size_eq_N0 = W := by rw [Config.cast_cast, Config.cast_rfl]
    rw [e₁, e₂] at key
    simp only [C.toScales.toTorus_univ, lt_self_iff_false, ite_false] at key
    exact key.mono (d := fun _ ↦ 1) hβd rfl (fun _ _ ↦ subset_rfl) (fun i _ ↦ layerFactorPlus_le_one (by norm_num) (by norm_num) (by norm_num) (by norm_num) h i) (fun _ ↦ hv₀) (fun _ ↦ hv₁) (zero_le_one.trans hCJ)
  · obtain rfl := hlayer _ m hm
    have hi' : i = m := by
      by_contra hne
      have hlt : i < m := lt_of_le_of_ne hi hne
      simp only [layerOf, ite_eq_left hlt, sdiff_self, Finset.inter_empty, Finset.bot_eq_empty, Finset.notMem_empty] at hxi
    subst hi'
    refine ⟨(hunit x hx).1.ge, (hunit x hx).1.le, fun _ ↦ ?_, fun hlt ↦ absurd hlt (lt_irrefl _)⟩
    have h₂ : min ((1 / 4 : ℝ) * (1 / 2) / 2) ((1 - 1 / 2) * (1 - 1 / 4)) = 1 / 16 := by norm_num
    rw [h₂, Nat.sub_self, pow_zero, mul_one]
    linarith only [(hunit x hx).2]

/-- **The layer factors in the shells** (`prop:third-pair`, `prop:membership-chain`): where the layer `i` of the output is below the layer `m` of the argument, the bound of the argument in the unit `a_i` is at most
`1/16` of the radius, so that with the room of the excess at most `1/8` of the radius is used. -/
theorem layerFactor_shell_le {S : SeqDom} (hL : 28 ≤ S.L) {θ β : ℝ} (hθ : 0 ≤ θ) (hθ₁ : θ ≤ 1) (hβ₀ : 0 ≤ β) (hβ : β ≤ 1 / 8) {n i m : ℕ} (hlt : i < m) {r : ℕ → ℝ} (hr : ∀ i, 0 ≤ r i) (hgr : RadiusGrowth r) {t : ℝ}
    (ht : t ≤ min (β * θ / 2) ((1 - θ) * (1 - β)) * r i) : sp S.L S.k i / sp S.L S.k m * (θ * layerFactor β n m * r m) + t ≤ 1 / 8 * r i := by
  have hi : 0 < sp S.L S.k i := Lattices.sp_pos (k := S.k) S.Lpos i
  have hm : 0 < sp S.L S.k m := Lattices.sp_pos (k := S.k) S.Lpos m
  obtain ⟨s, hs⟩ : ∃ s, m = i + (s + 1) := ⟨m - i - 1, by omega⟩
  have hL' : (28 : ℝ) ≤ S.L := by exact_mod_cast hL
  have esp : sp S.L S.k m = sp S.L S.k i * (S.L : ℝ) ^ (s + 1) := by
    rw [hs]; simp only [sp]; rw [pow_add]; ring
  have h₂ : r m ≤ 3 / 4 * 2 ^ (s + 1) * r i := by
    have h : r m ≤ 3 / 4 * 2 ^ (m - i) * r i := hgr i m hlt
    rwa [show m - i = s + 1 by omega] at h
  have h₃ : 14 * (2 : ℝ) ^ (s + 1) ≤ (S.L : ℝ) ^ (s + 1) := by
    have a₁ : (14 : ℝ) ^ (s + 1) * 2 ^ (s + 1) ≤ (S.L : ℝ) ^ (s + 1) := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (by norm_num) (by linarith only [hL']) _
    have a₂ : (14 : ℝ) ≤ 14 ^ (s + 1) := le_self_pow₀ (by norm_num : (1 : ℝ) ≤ 14) (by omega)
    exact (mul_le_mul_of_nonneg_right a₂ (by positivity)).trans a₁
  have h₄ : sp S.L S.k i / sp S.L S.k m * r m ≤ 1 / 16 * r i := by
    rw [esp, div_mul_cancel_left₀ hi.ne', inv_mul_le_iff₀ (by positivity : (0 : ℝ) < (S.L : ℝ) ^ (s + 1))]
    have h₅ := mul_le_mul_of_nonneg_right h₃ (hr i)
    have h₆ : 0 ≤ (2 : ℝ) ^ (s + 1) * r i := mul_nonneg (by positivity) (hr i)
    linarith only [h₂, h₅, h₆]
  have hq : 0 ≤ sp S.L S.k i / sp S.L S.k m * r m := mul_nonneg (div_pos hi hm).le (hr m)
  have hc : θ * layerFactor β n m ≤ 1 :=
    (mul_le_mul_of_nonneg_left (layerFactor_le_one hβ₀ n m) hθ).trans ((mul_one θ).le.trans hθ₁)
  have h₅ : sp S.L S.k i / sp S.L S.k m * (θ * layerFactor β n m * r m) ≤ 1 / 16 * r i :=
    calc sp S.L S.k i / sp S.L S.k m * (θ * layerFactor β n m * r m) = θ * layerFactor β n m * (sp S.L S.k i / sp S.L S.k m * r m) := by ring
      _ ≤ 1 * (sp S.L S.k i / sp S.L S.k m * r m) := mul_le_mul_of_nonneg_right hc hq
      _ ≤ 1 / 16 * r i := by rw [one_mul]; exact h₄
  have hκ : min (β * θ / 2) ((1 - θ) * (1 - β)) ≤ 1 / 16 := (min_le_left _ _).trans (by
    have h₆ : β * θ ≤ 1 / 8 * 1 := mul_le_mul hβ hθ₁ hθ (by norm_num)
    linarith only [h₆])
  have h₇ : t ≤ 1 / 16 * r i := ht.trans (mul_le_mul_of_nonneg_right hκ (hr i))
  linarith only [h₅, h₇]

/-- **The outer pair in the shells around the old region** (`prop:third-pair`, `prop:membership-chain`): on a set `X'` where every layer `i` of the output is below the layer `m` of the argument, the pair with the
excess satisfies the explicit conditions with an eighth of the radii. The gauge field and the forms are those of `BaseForms.withExcess`. -/
theorem DomainSeq.IsExcessOn.shellConditions (D₀ : DomainSeq C.toScales C.eM hD₀ R₀) (hG : G.LieInput) {β βd θ CJ Cα : ℝ} {ρ₀ ρ₁ : ℕ → ℝ} {n : ℕ} {Ω Ω' : ℕ → Set (Tor (ellT D₀.toSeqDom.L D₀.toSeqDom.mT))}
    {Λ : ℕ → Finset (Site C.size)} {Y Y' : Set (Tor (ellT D₀.toSeqDom.L D₀.toSeqDom.mT))} {X X' : Finset (Site C.size)} (hX : X' ⊆ X) (hΩ' : ∀ i, Ω' i = C.toTorus (Λ i)) (hY : Y' = C.toTorus X') (hXY : C.toTorus X' ⊆ Y)
    (hL : 28 ≤ C.L) (hN : 4 < C.size) (hθ : 0 ≤ θ) (hθ₁ : θ ≤ 1) (hβ₀ : 0 ≤ β) (hβ : β ≤ 1 / 8) (hβd : 0 ≤ βd) (hCJ : 1 ≤ CJ) (hCα : 1 ≤ Cα) (hρ₀ : ∀ i, 0 ≤ ρ₀ i) (hρ₁ : ∀ i, 0 ≤ ρ₁ i) (hgr₀ : RadiusGrowth ρ₀)
    (hgr₁ : RadiusGrowth ρ₁) (hα : ∀ i, ρ₀ i ≤ Cα * ρ₁ i) (hsm₀ : ∀ i, √N * ρ₀ i ≤ 1 / 512) (hsm₁ : ∀ i, ρ₁ i ≤ 1 / 1024) (hΩ : Ω 0 = Set.univ) {Ub U W₀ : Config N C.size} {A' 𝔢 : Form1 N C.size}
    {P : BaseForms N D₀.toSeqDom} (hPA : P.A = Form1.cast D₀.size_eq_N0 A') {Fe : SecondEntryForms N C.size} {ρ : Site C.size → ℝ}
    (hq : ExplicitConditions D₀.toSeqDom G βd Ω n Y (fun m ↦ θ * layerFactor β n m) ρ₀ ρ₁ CJ (Ub.cast D₀.size_eq_N0) (Form1.cast D₀.size_eq_N0 (current (C.spacing 0 : ℂ) hG W₀)) (U.cast D₀.size_eq_N0) P.A P.K P.ψ P.p)
    (hF : D.IsExcessOn hG X βd U Ub W₀ ρ 𝔢 Fe) (hρs : ∀ x ∈ X', ρ x ≤ 1 / 1024)
    (hlay : ∀ x ∈ X', ∀ i ≤ n, x ∈ layerOf Λ n X' i → ∀ m, InLayer D₀.toSeqDom Ω n m (x.cast D₀.size_eq_N0) → i < m ∧ i ≤ D.toDomSeq.sc x ∧ D.toDomSeq.sc x ≤ m ∧
      20 * CJ * Cα * (C.spacing i / D.spacingAt x * ρ x) ≤ min (β * θ / 2) ((1 - θ) * (1 - β)) * ρ₀ i)
    {W : Config N (SequenceAverages.N0 D₀.toSeqDom)} (hW : ∀ μ x, W μ x ∈ G.complexified) (hWX : EqOnBondsIn X (W.cast D₀.size_eq_N0.symm) (expMul (C.spacing 0 : ℂ) 𝔢 Ub)) :
    ExplicitConditions D₀.toSeqDom G βd Ω' n Y' (fun _ ↦ 1 / 8) ρ₀ ρ₁ CJ W (current (aC D₀.toSeqDom) hG W) (U.cast D₀.size_eq_N0) (P.withExcess D₀ A' 𝔢 Fe).A
      (P.withExcess D₀ A' 𝔢 Fe).K (P.withExcess D₀ A' 𝔢 Fe).ψ (P.withExcess D₀ A' 𝔢 Fe).p := by
  subst hY
  obtain rfl : Ω' = fun i ↦ C.toTorus (Λ i) := funext hΩ'
  have hW' (μ : Fin 4) (x : Site C.size) : W.cast D₀.size_eq_N0.symm μ x ∈ G.complexified := by
    rw [Config.cast_apply_eq]
    exact hW _ _
  have key := ExplicitConditions.of_isExcessOn_factor (β := β) (βd := βd) (θ := θ) (CJ := CJ) (Cα := Cα) (ρ₀ := ρ₀) (ρ₁ := ρ₁) (d := fun _ ↦ 1 / 8) (n := n) (j := n) (Ω := Ω) (Y := Y)
    (Ub := Ub) (U := U) (W₀ := W₀) (J₀ := current (C.spacing 0 : ℂ) hG W₀) (A' := A') (𝔡 := 𝔢) (K := P.K) (ψ := P.ψ) (p := P.p) (X := X') (ρ := ρ) (F := Fe) (Ω' := Λ)
    (V := W.cast D₀.size_eq_N0.symm) (J' := current (C.spacing 0 : ℂ) hG (W.cast D₀.size_eq_N0.symm)) D₀ hG hL hN hθ hθ₁ hβ₀ (hβ.trans (by norm_num)) hβd hCJ hCα hρ₀ hρ₁ hgr₀ hgr₁ hα hsm₀ hsm₁ (hPA ▸ hq) hΩ hXY
    (hF.mono_set hX) (fun _ _ ↦ rfl) hρs
    (fun {r} hr hgr {i m} hin _ hex {t} _ ht ↦ by
      obtain ⟨x, hx, hxi, hxm⟩ := hex
      have hlt : i < m := (hlay x hx i hin hxi m hxm).1
      exact layerFactor_shell_le (S := D₀.toSeqDom) (n := n) hL hθ hθ₁ hβ₀ hβ hlt hr hgr (ht hlt))
    (fun x hx i hin hxi m hxm ↦ by
      obtain ⟨hlt, h₁, h₂, h₃⟩ := hlay x hx i hin hxi m hxm
      exact ⟨h₁, h₂, fun h ↦ absurd h hlt.ne, fun _ ↦ h₃⟩)
    hW' (fun b hb ↦ hWX b (bondsIn_mono hX hb)) (fun b hb ↦ current_congr_of_eqOnBondsIn (C.spacing 0 : ℂ) hG (fun a ha ↦ hWX a (bondsIn_mono hX ha)) hb)
  have e₁ : Form1.cast D₀.size_eq_N0 (current (C.spacing 0 : ℂ) hG (W.cast D₀.size_eq_N0.symm)) = current (aC D₀.toSeqDom) hG W := by
    rw [Form1.cast_current, D₀.aC_toSeqDom, Config.cast_cast, Config.cast_rfl]
  have e₂ : (W.cast D₀.size_eq_N0.symm).cast D₀.size_eq_N0 = W := by rw [Config.cast_cast, Config.cast_rfl]
  rw [e₁, e₂] at key
  exact key

end CoreLean.WilsonLoop

end
